/*
 * taintcheck.c
 *
 * A tainted-flow checker for SQL injection in PHP code (the language of the
 * SEED SQL injection lab), with three refinements that reduce false alarms.
 * The whole project is in this one file: the analysis, a built-in benchmark
 * with ground-truth labels, and the experiment that prints the result tables.
 *
 * Build (SEED Ubuntu VM or any Linux):
 *     gcc -O2 -Wall -o taintcheck taintcheck.c
 *
 * Use:
 *     ./taintcheck                       run the built-in benchmark (all versions)
 *     ./taintcheck --show F1             print one benchmark program and its alarms
 *     ./taintcheck unsafe_home.php       check real lab files (default version V3)
 *     ./taintcheck -v 0 unsafe_home.php  check with a chosen version (0 to 3)
 *     ./taintcheck --trust-escape f.php  also trust escaping functions (off by default)
 *
 * The method follows the Static Analysis lectures:
 *   - two qualifiers, untainted < tainted
 *   - each variable gets a node (an unknown qualifier)
 *   - "x = y" creates the constraint q_y <= q_x, stored as an edge y -> x
 *   - user input is a tainted source, the SQL query string is an untainted sink
 *   - solving = searching the constraint graph for a path from the tainted
 *     source to a sink. A path means the constraints have no solution: alarm.
 *
 * Versions:
 *   V0  baseline. Flow insensitive (one node per variable). Every argument
 *       passed to a database call is treated as a sink.
 *   V1  + sink awareness. Only the SQL string of query()/prepare() is a sink.
 *       Values bound to a prepared statement travel in the data channel.
 *   V2  + sanitizer awareness. Results of trusted validators (intval, (int)
 *       casts, hashes) are untainted. Escaping functions are NOT trusted
 *       unless --trust-escape is given.
 *   V3  + flow sensitivity. Each assignment creates a new node for the
 *       variable (like SSA form), so a variable overwritten with a constant
 *       is no longer tainted. Assignments inside if/else are merged with the
 *       old value. Inside loops the analysis stays flow insensitive.
 *
 * Known limits (stated in the report as limitations):
 *   - no path sensitivity and no context sensitivity
 *   - user functions are not followed: a call returns the taint of its arguments
 *   - $_SESSION and query results are treated as untainted (no second-order
 *     injection)
 *   - the parser handles common PHP, not every construct (no heredoc, no
 *     "if: ... endif;" syntax, no variable variables)
 *   - the benchmark labels are assigned by hand in this file. Confirming them
 *     by running the attacks is a separate step done in the lab environment.
 */

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_NODES 4096
#define MAX_EDGES 16384
#define MAX_SINKS 512
#define MAX_VARS  2048
#define MAX_SET   64
#define MAX_DEPTH 64
#define NAME_LEN  96

/* ------------------------------------------------------------------ */
/* Configuration: which refinements are switched on                    */
/* ------------------------------------------------------------------ */

typedef struct {
    const char *name;
    int sink_aware;       /* V1 */
    int sanitizer_aware;  /* V2 */
    int flow_sensitive;   /* V3 */
    int trust_escape;     /* optional, off by default */
} Config;

static const Config VERSIONS[4] = {
    {"V0", 0, 0, 0, 0},
    {"V1", 1, 0, 0, 0},
    {"V2", 1, 1, 0, 0},
    {"V3", 1, 1, 1, 0},
};

/* Each refinement alone, for the ablation table. */
static const Config ALONE[3] = {
    {"sink only",      1, 0, 0, 0},
    {"sanitizer only", 0, 1, 0, 0},
    {"flow only",      0, 0, 1, 0},
};

/* ------------------------------------------------------------------ */
/* Knowledge about PHP: sources, sinks, sanitizers                     */
/* ------------------------------------------------------------------ */

/* Tainted sources: data the user controls. */
static const char *TAINTED_GLOBALS[] = {"_GET", "_POST", "_REQUEST", "_COOKIE",
                                        "_FILES", "_SERVER", NULL};
static const char *CLEAN_GLOBALS[]   = {"_SESSION", "GLOBALS", "_ENV", NULL};
static const char *SOURCE_FUNCS[]    = {"readline", "fgets", "stream_get_contents", NULL};

/* Sinks: calls that send an SQL string to the database. */
static const char *SINK_METHODS[]    = {"query", "multi_query", "real_query",
                                        "prepare", "exec", NULL};          /* SQL is argument 0 */
static const char *SINK_FUNCS_ARG1[] = {"mysqli_query", "mysqli_multi_query",
                                        "mysqli_real_query", "mysqli_prepare", NULL};
static const char *SINK_FUNCS_ARG0[] = {"mysql_query", NULL};

/* Data channel of prepared statements: values, never SQL code. */
static const char *DATA_METHODS[]    = {"bind_param", "bindParam", "bindValue", "execute", NULL};
static const char *DATA_FUNCS[]      = {"mysqli_stmt_bind_param", "mysqli_stmt_execute", NULL};

/* Trusted validators: the result cannot carry SQL commands. */
static const char *TRUSTED_FUNCS[]   = {"intval", "floatval", "doubleval", "boolval",
                                        "sha1", "md5", "hash", "crc32", "password_hash",
                                        "strlen", "count", "isset", "empty", "is_numeric",
                                        "ctype_digit", "in_array", NULL};
static const char *TRUSTED_CASTS[]   = {"int", "integer", "float", "double", "bool",
                                        "boolean", NULL};

/* Escaping is a blacklist approach. Not trusted unless --trust-escape. */
static const char *ESCAPE_FUNCS[]    = {"mysqli_real_escape_string", "mysql_real_escape_string",
                                        "real_escape_string", "addslashes", "quote", NULL};

static int in_list(const char *name, const char **list)
{
    for (; *list; list++)
        if (strcmp(name, *list) == 0) return 1;
    return 0;
}

/* ------------------------------------------------------------------ */
/* The constraint graph                                                */
/* ------------------------------------------------------------------ */

typedef struct { char name[NAME_LEN]; int line; } Node;   /* one qualifier        */
typedef struct { int from, to, line; } Edge;              /* constraint from <= to */
typedef struct { int n; int id[MAX_SET]; } Set;           /* set of node ids       */
typedef struct { Set use; int line; char call[NAME_LEN]; } Sink;
typedef struct { char name[NAME_LEN]; int node; } Var;    /* current node of a variable */

enum { B_OTHER, B_COND, B_LOOP, B_FUNC };

typedef struct {
    Config cfg;
    Node nodes[MAX_NODES]; int nn;      /* node 0 is the tainted source */
    Edge edges[MAX_EDGES]; int ne;
    Sink sinks[MAX_SINKS]; int ns;
    Var  vars[MAX_VARS];   int nv;
    int  block[MAX_DEPTH]; int depth;   /* stack of enclosing blocks */
    char saved_scope[MAX_DEPTH][NAME_LEN];
    char scope[NAME_LEN];               /* "" at top level, "func::" inside a function */
    int  reach[MAX_NODES];              /* solved: is this node tainted? */
    int  via[MAX_NODES];                /* edge that tainted it, for the report */
    int  cur_line;
} Analysis;

static void set_add(Set *s, int id)
{
    int i;
    for (i = 0; i < s->n; i++)
        if (s->id[i] == id) return;
    if (s->n < MAX_SET) s->id[s->n++] = id;
}

static int new_node(Analysis *a, const char *name, int line)
{
    if (a->nn >= MAX_NODES) { fprintf(stderr, "too many nodes\n"); exit(2); }
    snprintf(a->nodes[a->nn].name, NAME_LEN, "%s", name);
    a->nodes[a->nn].line = line;
    return a->nn++;
}

static void add_edge(Analysis *a, int from, int to)
{
    if (from == to) return;
    if (a->ne >= MAX_EDGES) { fprintf(stderr, "too many constraints\n"); exit(2); }
    a->edges[a->ne].from = from;
    a->edges[a->ne].to = to;
    a->edges[a->ne].line = a->cur_line;
    a->ne++;
}

static int var_index(Analysis *a, const char *full)
{
    int i;
    for (i = a->nv - 1; i >= 0; i--)
        if (strcmp(a->vars[i].name, full) == 0) return i;
    return -1;
}

/* Node currently standing for a variable; created on first use. */
static int var_node(Analysis *a, const char *name)
{
    char full[NAME_LEN];
    int i;
    snprintf(full, NAME_LEN, "%.40s%.50s", a->scope, name);
    i = var_index(a, full);
    if (i >= 0) return a->vars[i].node;
    if (a->nv >= MAX_VARS) { fprintf(stderr, "too many variables\n"); exit(2); }
    snprintf(a->vars[a->nv].name, NAME_LEN, "%s", full);
    a->vars[a->nv].node = new_node(a, full, a->cur_line);
    return a->vars[a->nv++].node;
}

static int inside(Analysis *a, int type)
{
    int i;
    for (i = 0; i < a->depth; i++)
        if (a->block[i] == type) return 1;
    return 0;
}

static void push_block(Analysis *a, int type, const char *func)
{
    if (a->depth >= MAX_DEPTH) return;
    a->block[a->depth] = type;
    if (type == B_FUNC) {
        snprintf(a->saved_scope[a->depth], NAME_LEN, "%s", a->scope);
        snprintf(a->scope, NAME_LEN, "%.40s::", func);
    }
    a->depth++;
}

static void pop_block(Analysis *a)
{
    if (a->depth == 0) return;
    a->depth--;
    if (a->block[a->depth] == B_FUNC)
        snprintf(a->scope, NAME_LEN, "%s", a->saved_scope[a->depth]);
}

/*
 * Assignment "var = src". This is where V3 differs from V0 to V2.
 *   flow insensitive: all assignments flow into the one node of the variable
 *   flow sensitive:   a new node per assignment. If the assignment may not
 *                     replace the old value (inside if/else, "x .= y",
 *                     "x[i] = y"), the old node also flows into the new one.
 */
static void define(Analysis *a, const char *name, const Set *src, int weak)
{
    char full[NAME_LEN];
    int i, target;

    snprintf(full, NAME_LEN, "%.40s%.50s", a->scope, name);
    if (a->cfg.flow_sensitive && !inside(a, B_LOOP)) {
        int vi = var_index(a, full);
        int old = vi >= 0 ? a->vars[vi].node : -1;
        target = new_node(a, full, a->cur_line);
        if (old >= 0 && (weak || inside(a, B_COND))) add_edge(a, old, target);
        if (vi < 0) {
            if (a->nv >= MAX_VARS) { fprintf(stderr, "too many variables\n"); exit(2); }
            vi = a->nv++;
            snprintf(a->vars[vi].name, NAME_LEN, "%s", full);
        }
        a->vars[vi].node = target;
    } else {
        target = var_node(a, name);
    }
    for (i = 0; i < src->n; i++) add_edge(a, src->id[i], target);
}

/* ------------------------------------------------------------------ */
/* A small scanner for PHP expressions                                 */
/* ------------------------------------------------------------------ */

static int ident_start(int c) { return isalpha((unsigned char)c) || c == '_'; }
static int ident_char(int c)  { return isalnum((unsigned char)c) || c == '_'; }

static const char *skip_ws(const char *p, const char *e)
{
    while (p < e && isspace((unsigned char)*p)) p++;
    return p;
}

/* p is at a quote. Returns the position after the closing quote. */
static const char *skip_str(const char *p, const char *e)
{
    char q = *p++;
    while (p < e) {
        if (*p == '\\' && p + 1 < e) { p += 2; continue; }
        if (*p == q) return p + 1;
        p++;
    }
    return e;
}

/* p is at ( [ or {. Returns the matching closer, or e if there is none. */
static const char *match_close(const char *p, const char *e)
{
    int d = 0;
    while (p < e) {
        char c = *p;
        if (c == '\'' || c == '"') { p = skip_str(p, e); continue; }
        if (c == '(' || c == '[' || c == '{') d++;
        else if (c == ')' || c == ']' || c == '}') { if (--d == 0) return p; }
        p++;
    }
    return e;
}

static const char *read_ident(const char *p, const char *e, char *out)
{
    int n = 0;
    if (p < e && ident_start(*p))
        while (p < e && ident_char(*p)) {
            if (n < NAME_LEN - 1) out[n++] = *p;
            p++;
        }
    out[n] = 0;
    return p;
}

static int keyword(const char *s, const char *e, const char *w)
{
    size_t n = strlen(w);
    return (size_t)(e - s) >= n && strncmp(s, w, n) == 0 &&
           (s + n == e || !ident_char(s[n]));
}

static void eval(Analysis *a, const char *s, const char *e, Set *out);

/* A variable is read: its current node flows into the expression. */
static void use_var(Analysis *a, const char *name, Set *out)
{
    if (in_list(name, TAINTED_GLOBALS)) set_add(out, 0);
    else if (in_list(name, CLEAN_GLOBALS)) return;
    else set_add(out, var_node(a, name));
}

/* Variables interpolated inside a double-quoted string: "... '$user' ..." */
static void scan_interpolation(Analysis *a, const char *p, const char *e, Set *out)
{
    char name[NAME_LEN];
    while (p < e) {
        if (*p == '\\' && p + 1 < e) { p += 2; continue; }
        if (*p == '$' && p + 1 < e && ident_start(p[1])) {
            p = read_ident(p + 1, e, name);
            use_var(a, name, out);
            continue;
        }
        p++;
    }
}

static void add_sink(Analysis *a, const Set *use, const char *call)
{
    if (use->n == 0 || a->ns >= MAX_SINKS) return;
    a->sinks[a->ns].use = *use;
    a->sinks[a->ns].line = a->cur_line;
    snprintf(a->sinks[a->ns].call, NAME_LEN, "%s", call);
    a->ns++;
}

/*
 * A call name(args). as..ae is the argument text.
 * This is where V1 (sinks) and V2 (sanitizers) differ from the baseline.
 */
static void eval_call(Analysis *a, const char *name, int is_method,
                      const char *as, const char *ae, Set *out)
{
    int sql_arg = -1, data = 0, k = 0;
    const char *p = as, *arg = as;

    /* V2: a trusted validator returns untainted data. */
    if (a->cfg.sanitizer_aware) {
        if (!is_method && in_list(name, TRUSTED_FUNCS)) return;
        if (a->cfg.trust_escape && in_list(name, ESCAPE_FUNCS)) return;
    }
    if (!is_method && in_list(name, SOURCE_FUNCS)) { set_add(out, 0); return; }

    if (is_method && in_list(name, SINK_METHODS)) sql_arg = 0;
    else if (!is_method && in_list(name, SINK_FUNCS_ARG1)) sql_arg = 1;
    else if (!is_method && in_list(name, SINK_FUNCS_ARG0)) sql_arg = 0;
    else if ((is_method && in_list(name, DATA_METHODS)) ||
             (!is_method && in_list(name, DATA_FUNCS))) data = 1;

    /* Unknown function: the result carries whatever the arguments carry. */
    if (sql_arg < 0 && !data) { eval(a, as, ae, out); return; }

    /* A database call. Look at each argument separately. */
    for (;;) {
        int at_end = p >= ae;
        if (!at_end && (*p == '\'' || *p == '"')) { p = skip_str(p, ae); continue; }
        if (!at_end && (*p == '(' || *p == '[' || *p == '{')) {
            p = match_close(p, ae);
            if (p < ae) p++;
            continue;
        }
        if (at_end || *p == ',') {
            Set s;
            int is_sink;
            s.n = 0;
            eval(a, arg, p, &s);
            /* V0: every argument must be untainted.
               V1: only the SQL string. Bound values are data, not code. */
            if (data) is_sink = !a->cfg.sink_aware;
            else      is_sink = !a->cfg.sink_aware || k == sql_arg;
            if (is_sink) add_sink(a, &s, name);
            if (at_end) break;
            k++;
            arg = p + 1;
        }
        p++;
    }
    /* The result of a database call is treated as untainted. */
}

/* After a cast like (int): skip the operand it applies to. */
static const char *skip_operand(const char *p, const char *e)
{
    char tmp[NAME_LEN];
    p = skip_ws(p, e);
    if (p < e && *p == '$') p = read_ident(p + 1, e, tmp);
    else if (p < e && ident_start(*p)) p = read_ident(p, e, tmp);
    else if (p < e && *p == '(') { p = match_close(p, e); return p < e ? p + 1 : e; }
    else return p;
    for (;;) {
        const char *q = skip_ws(p, e);
        if (q < e && (*q == '[' || *q == '(')) {
            p = match_close(q, e);
            if (p < e) p++;
        } else if (q + 1 < e && q[0] == '-' && q[1] == '>') {
            p = read_ident(skip_ws(q + 2, e), e, tmp);
        } else break;
    }
    return p;
}

/*
 * Evaluate the expression s..e. Every node whose value can flow into the
 * result is added to "out". Assignments and database calls found on the way
 * add constraints and sinks.
 */
static void eval(Analysis *a, const char *s, const char *e, Set *out)
{
    const char *p = s;
    char name[NAME_LEN];

    while (p < e) {
        char c = *p;

        if (c == '\'') { p = skip_str(p, e); continue; }
        if (c == '"') {
            const char *q = skip_str(p, e);
            scan_interpolation(a, p + 1, q, out);
            p = q;
            continue;
        }

        if (c == '$') {
            const char *q = read_ident(p + 1, e, name);
            const char *r = q;
            int chain = 0, is_call = 0, oplen = 0, compound = 0;
            if (!name[0]) { p++; continue; }

            /* Is this "$x = ...", "$x[..] = ...", "$x->p = ..." or "$x .= ..."? */
            for (;;) {
                r = skip_ws(r, e);
                if (r < e && *r == '[') {
                    r = match_close(r, e);
                    if (r < e) r++;
                    chain = 1;
                } else if (r + 1 < e && r[0] == '-' && r[1] == '>') {
                    char prop[NAME_LEN];
                    const char *t = read_ident(skip_ws(r + 2, e), e, prop);
                    const char *u = skip_ws(t, e);
                    if (!prop[0] || (u < e && *u == '(')) { is_call = 1; break; }
                    r = t;
                    chain = 1;
                } else break;
            }
            if (!is_call) {
                if (r < e && *r == '=' && !(r + 1 < e && (r[1] == '=' || r[1] == '>')))
                    oplen = 1;
                else if (r + 1 < e && strchr(".+-*/%|&^", *r) && r[1] == '=' &&
                         !(r + 2 < e && r[2] == '=')) { oplen = 2; compound = 1; }
                else if (r + 2 < e && r[0] == '?' && r[1] == '?' && r[2] == '=') {
                    oplen = 3; compound = 1;
                }
            }
            if (oplen) {
                Set rhs;
                rhs.n = 0;
                eval(a, r + oplen, e, &rhs);          /* right side first */
                define(a, name, &rhs, chain || compound);
                use_var(a, name, out);
                return;                               /* the rest was the right side */
            }
            use_var(a, name, out);
            p = q;
            continue;
        }

        if (ident_start(c)) {
            const char *q = read_ident(p, e, name);
            const char *u = skip_ws(q, e);
            if (u < e && *u == '(') {
                const char *close = match_close(u, e);
                const char *b = p;
                int is_method;
                while (b > s && isspace((unsigned char)b[-1])) b--;
                is_method = b - s >= 2 && ((b[-1] == '>' && b[-2] == '-') ||
                                           (b[-1] == ':' && b[-2] == ':'));
                eval_call(a, name, is_method, u + 1, close, out);
                p = close < e ? close + 1 : e;
                continue;
            }
            p = q;
            continue;
        }

        if (c == '(') {
            const char *close;
            if (a->cfg.sanitizer_aware) {             /* V2: (int)$x is untainted */
                const char *t = read_ident(skip_ws(p + 1, e), e, name);
                t = skip_ws(t, e);
                if (name[0] && t < e && *t == ')' && in_list(name, TRUSTED_CASTS)) {
                    p = skip_operand(t + 1, e);
                    continue;
                }
            }
            close = match_close(p, e);
            eval(a, p + 1, close, out);
            p = close < e ? close + 1 : e;
            continue;
        }
        p++;
    }
}

static void eval_discard(Analysis *a, const char *s, const char *e)
{
    Set tmp;
    tmp.n = 0;
    eval(a, s, e, &tmp);
}

/* ------------------------------------------------------------------ */
/* Statements and blocks                                               */
/* ------------------------------------------------------------------ */

/* foreach ($list as $k => $v): the loop variables receive the list's taint. */
static void do_foreach(Analysis *a, const char *s, const char *e)
{
    const char *p = s, *as = NULL;
    char name[NAME_LEN];
    Set src;

    while (p + 4 <= e) {
        if (*p == '\'' || *p == '"') { p = skip_str(p, e); continue; }
        if (isspace((unsigned char)p[0]) && p[1] == 'a' && p[2] == 's' &&
            isspace((unsigned char)p[3])) { as = p; break; }
        p++;
    }
    if (!as) { eval_discard(a, s, e); return; }
    src.n = 0;
    eval(a, s, as, &src);
    for (p = as + 3; p < e; p++)
        if (*p == '$') {
            read_ident(p + 1, e, name);
            if (name[0]) define(a, name, &src, 0);
        }
}

/*
 * One statement s..e. If "open" is set the statement is the header of a
 * block, e.g. "if (...)" or "function f(...)", and the block is pushed.
 */
static void process_stmt(Analysis *a, const char *s, const char *e, int open)
{
    int pushed = 0, type = B_OTHER, is_func = 0;
    char fname[NAME_LEN] = "closure";

    for (;;) {
        int t = -1;
        size_t n = 0;
        s = skip_ws(s, e);
        if (keyword(s, e, "else"))         { t = B_COND; n = 4; }
        else if (keyword(s, e, "try"))     { t = B_COND; n = 3; }
        else if (keyword(s, e, "finally")) { t = B_COND; n = 7; }
        else if (keyword(s, e, "do"))      { t = B_LOOP; n = 2; }
        if (t >= 0) {
            push_block(a, t, NULL);
            pushed++;
            if (t == B_LOOP || type != B_LOOP) type = t;
            s += n;
            continue;
        }
        if (keyword(s, e, "if"))           { t = B_COND; n = 2; }
        else if (keyword(s, e, "elseif"))  { t = B_COND; n = 6; }
        else if (keyword(s, e, "switch"))  { t = B_COND; n = 6; }
        else if (keyword(s, e, "catch"))   { t = B_COND; n = 5; }
        else if (keyword(s, e, "while"))   { t = B_LOOP; n = 5; }
        else if (keyword(s, e, "for"))     { t = B_LOOP; n = 3; }
        else if (keyword(s, e, "foreach")) { t = B_LOOP; n = 7; }
        if (t >= 0) {
            const char *u = skip_ws(s + n, e);
            if (u < e && *u == '(') {
                const char *close = match_close(u, e);
                push_block(a, t, NULL);
                pushed++;
                if (t == B_LOOP || type != B_LOOP) type = t;
                if (n == 7) {
                    do_foreach(a, u + 1, close);
                } else if (n == 3) {                       /* for (a; b; c) */
                    const char *part = u + 1, *p = u + 1;
                    while (p <= close) {
                        if (p < close && (*p == '\'' || *p == '"')) { p = skip_str(p, close); continue; }
                        if (p == close || *p == ';') { eval_discard(a, part, p); part = p + 1; }
                        p++;
                    }
                } else if (n != 5 || t != B_COND) {        /* not "catch" */
                    eval_discard(a, u + 1, close);
                }
                s = close < e ? close + 1 : e;
                continue;
            }
        }
        if (keyword(s, e, "case") || keyword(s, e, "default")) {
            const char *p = s;
            while (p < e && *p != ':') {
                if (*p == '\'' || *p == '"') { p = skip_str(p, e); continue; }
                p++;
            }
            if (p < e) { s = p + 1; continue; }
        }
        break;
    }

    if (open && !pushed) {                 /* function f(...) { */
        const char *p;
        for (p = s; p + 8 <= e; p++) {
            if (*p == '\'' || *p == '"') { p = skip_str(p, e) - 1; continue; }
            if (keyword(p, e, "function") && (p == s || !ident_char(p[-1]))) {
                char tmp[NAME_LEN];
                read_ident(skip_ws(p + 8, e), e, tmp);
                if (tmp[0]) snprintf(fname, NAME_LEN, "%s", tmp);
                is_func = 1;
                break;
            }
        }
    }
    if (!is_func) eval_discard(a, s, e);

    while (pushed-- > 0) pop_block(a);
    if (open) push_block(a, is_func ? B_FUNC : type, fname);
}

/*
 * Blank out everything that is not PHP code (HTML outside <?php ?>, comments)
 * but keep the newlines, so line numbers stay correct.
 */
static char *clean_source(const char *src)
{
    size_t n = strlen(src), i;
    char *o = malloc(n + 1);
    int has_tag = strstr(src, "<?") != NULL;
    enum { HTML, CODE, SQ, DQ, LINE_COMMENT, BLOCK_COMMENT } st = has_tag ? HTML : CODE;

    if (!o) { fprintf(stderr, "out of memory\n"); exit(2); }
    memcpy(o, src, n + 1);
    for (i = 0; i < n; i++) {
        char c = src[i], d = src[i + 1];
        switch (st) {
        case HTML:
            if (c == '<' && d == '?') {
                size_t len = 2;
                if (strncmp(src + i, "<?php", 5) == 0) len = 5;
                else if (src[i + 2] == '=') len = 3;
                memset(o + i, ' ', len);
                i += len - 1;
                st = CODE;
            } else if (c != '\n') o[i] = ' ';
            break;
        case CODE:
            if (c == '\'') st = SQ;
            else if (c == '"') st = DQ;
            else if (c == '#' || (c == '/' && d == '/')) { o[i] = ' '; st = LINE_COMMENT; }
            else if (c == '/' && d == '*') { o[i] = o[i + 1] = ' '; i++; st = BLOCK_COMMENT; }
            else if (c == '?' && d == '>' && has_tag) { o[i] = ';'; o[i + 1] = ' '; i++; st = HTML; }
            break;
        case SQ:
            if (c == '\\' && d) i++;
            else if (c == '\'') st = CODE;
            break;
        case DQ:
            if (c == '\\' && d) i++;
            else if (c == '"') st = CODE;
            break;
        case LINE_COMMENT:
            if (c == '\n') st = CODE;
            else if (c == '?' && d == '>' && has_tag) { o[i] = ';'; o[i + 1] = ' '; i++; st = HTML; }
            else o[i] = ' ';
            break;
        case BLOCK_COMMENT:
            if (c == '*' && d == '/') { o[i] = o[i + 1] = ' '; i++; st = CODE; }
            else if (c != '\n') o[i] = ' ';
            break;
        }
    }
    return o;
}

/* Split the code into statements at ; { } and generate the constraints. */
static void generate_constraints(Analysis *a, const char *code)
{
    const char *end = code + strlen(code);
    const char *p = code, *start = code;
    int line = 1, stmt_line = 0, depth = 0;

    while (p < end) {
        char c = *p;
        if (c == '\n') { line++; p++; continue; }
        if (!stmt_line && !isspace((unsigned char)c)) stmt_line = line;
        if (c == '\'' || c == '"') {
            const char *q = skip_str(p, end), *t;
            for (t = p; t < q; t++)
                if (*t == '\n') line++;
            p = q;
            continue;
        }
        if (c == '(' || c == '[') depth++;
        else if (c == ')' || c == ']') { if (depth > 0) depth--; }
        else if (depth == 0 && (c == ';' || c == '{' || c == '}')) {
            a->cur_line = stmt_line ? stmt_line : line;
            process_stmt(a, start, p, c == '{');
            if (c == '}') pop_block(a);
            start = p + 1;
            stmt_line = 0;
        }
        p++;
    }
    a->cur_line = stmt_line ? stmt_line : line;
    process_stmt(a, start, end, 0);
}

/* ------------------------------------------------------------------ */
/* Solving and reporting                                               */
/* ------------------------------------------------------------------ */

/* Mark every node reachable from the tainted source (node 0). */
static void solve(Analysis *a)
{
    int changed = 1, i;
    memset(a->reach, 0, sizeof(int) * (size_t)a->nn);
    a->reach[0] = 1;
    a->via[0] = -1;
    while (changed) {
        changed = 0;
        for (i = 0; i < a->ne; i++) {
            Edge *ed = &a->edges[i];
            if (a->reach[ed->from] && !a->reach[ed->to]) {
                a->reach[ed->to] = 1;
                a->via[ed->to] = i;
                changed = 1;
            }
        }
    }
}

static int sink_alarm(Analysis *a, const Sink *s)
{
    int i;
    for (i = 0; i < s->use.n; i++)
        if (a->reach[s->use.id[i]]) return s->use.id[i];
    return -1;
}

static void print_path(Analysis *a, int node)
{
    if (node == 0) { printf("user input"); return; }
    print_path(a, a->edges[a->via[node]].from);
    printf(" -> $%s (line %d)", a->nodes[node].name, a->edges[a->via[node]].line);
}

/* Analyse one program. Returns the number of alarms. */
static int analyse(Analysis *a, const char *src, Config cfg, const char *label, int verbose)
{
    char *code = clean_source(src);
    int i, alarms = 0;

    a->cfg = cfg;
    a->nn = a->ne = a->ns = a->nv = a->depth = 0;
    a->scope[0] = 0;
    a->cur_line = 1;
    new_node(a, "user input", 0);

    generate_constraints(a, code);
    solve(a);

    for (i = 0; i < a->ns; i++) {
        int node = sink_alarm(a, &a->sinks[i]);
        if (node < 0) continue;
        alarms++;
        if (verbose) {
            printf("%s:%d: ALARM [%s] tainted data reaches %s()\n", label,
                   a->sinks[i].line, cfg.name, a->sinks[i].call);
            printf("    flow: ");
            print_path(a, node);
            printf(" -> %s() (line %d)\n", a->sinks[i].call, a->sinks[i].line);
        }
    }
    free(code);
    return alarms;
}

/* ------------------------------------------------------------------ */
/* Built-in benchmark                                                  */
/* ------------------------------------------------------------------ */

typedef struct {
    const char *id;
    const char *what;
    int vulnerable;       /* ground truth, assigned by hand */
    const char *src;
} Case;

static const Case CASES[] = {
/* ---- Group A: vulnerable, query built from raw input ---- */
{"A1", "concatenation", 1,
 "$name = $_GET['name'];\n"
 "$sql = \"SELECT * FROM users WHERE name = '\" . $name . \"'\";\n"
 "$result = $conn->query($sql);\n"},
{"A2", "string interpolation", 1,
 "$u = $_POST['user'];\n"
 "$result = mysqli_query($conn, \"SELECT * FROM users WHERE name='$u'\");\n"},
{"A3", "sprintf", 1,
 "$sql = sprintf(\"SELECT * FROM items WHERE id = %s\", $_GET['id']);\n"
 "$result = $conn->query($sql);\n"},
{"A4", "helper variables and .=", 1,
 "$id = $_REQUEST['id'];\n"
 "$where = \"id = \" . $id;\n"
 "$sql = \"SELECT * FROM orders WHERE \";\n"
 "$sql .= $where;\n"
 "$result = mysqli_query($conn, $sql);\n"},

/* ---- Group B: safe, prepared statements ---- */
{"B1", "prepared, mysqli object", 0,
 "$name = $_GET['name'];\n"
 "$stmt = $conn->prepare(\"SELECT * FROM users WHERE name = ?\");\n"
 "$stmt->bind_param(\"s\", $name);\n"
 "$stmt->execute();\n"},
{"B2", "prepared, mysqli functions", 0,
 "$name = $_POST['name'];\n"
 "$stmt = mysqli_prepare($conn, \"SELECT * FROM users WHERE name = ?\");\n"
 "mysqli_stmt_bind_param($stmt, \"s\", $name);\n"
 "mysqli_stmt_execute($stmt);\n"},
{"B3", "prepared, PDO", 0,
 "$name = $_GET['name'];\n"
 "$stmt = $pdo->prepare('SELECT * FROM users WHERE name = ?');\n"
 "$stmt->execute([$name]);\n"},

/* ---- Group C: safe, validated input ---- */
{"C1", "intval", 0,
 "$id = intval($_GET['id']);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},
{"C2", "(int) cast", 0,
 "$id = (int)$_GET['id'];\n"
 "$sql = \"SELECT * FROM users WHERE id = \" . $id;\n"
 "$result = $conn->query($sql);\n"},
{"C3", "hashed password", 0,
 "$pwd = sha1($_POST['password']);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = 1 AND pass = '$pwd'\");\n"},
{"C4", "allowlist check", 0,
 "$col = $_GET['sort'];\n"
 "$allowed = array('name', 'age', 'email');\n"
 "if (!in_array($col, $allowed)) { die('bad column'); }\n"
 "$result = $conn->query(\"SELECT * FROM users ORDER BY $col\");\n"},

/* ---- Group D: safe, tainted variable overwritten ---- */
{"D1", "overwritten by constant", 0,
 "$x = $_GET['page'];\n"
 "echo $x;\n"
 "$x = \"SELECT COUNT(*) FROM users\";\n"
 "$result = $conn->query($x);\n"},
{"D2", "temporary reused", 0,
 "$tmp = $_GET['q'];\n"
 "$title = htmlspecialchars($tmp);\n"
 "echo $title;\n"
 "$tmp = \"SELECT name FROM products\";\n"
 "$result = $conn->query($tmp);\n"},

/* ---- Group E: vulnerable, harder to see ---- */
{"E1", "weak blacklist", 1,
 "$id = str_replace(\"'\", \"\", $_GET['id']);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},
{"E2", "escaping, unquoted number", 1,
 "$id = $conn->real_escape_string($_GET['id']);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},
{"E3", "prepare() with tainted SQL", 1,
 "$stmt = $conn->prepare(\"SELECT * FROM users ORDER BY \" . $_GET['sort']);\n"
 "$stmt->execute();\n"},
{"E4", "partial fix", 1,
 "$id = intval($_GET['id']);\n"
 "$name = $_GET['name'];\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id AND name = '$name'\");\n"},
{"E5", "tainted in one branch", 1,
 "$q = \"SELECT * FROM users\";\n"
 "if ($filter) {\n"
 "  $q = $q . \" WHERE name = '\" . $_GET['name'] . \"'\";\n"
 "}\n"
 "$result = $conn->query($q);\n"},
{"E6", "tainted inside a loop", 1,
 "$sql = \"SELECT * FROM users WHERE 1=1\";\n"
 "foreach ($_GET['filters'] as $f) {\n"
 "  $sql .= \" AND $f\";\n"
 "}\n"
 "$result = $conn->query($sql);\n"},

/* ---- Group P: safe, but only because a path is infeasible ---- */
{"P1", "infeasible path", 0,
 "$admin = isset($_SESSION['admin']);\n"
 "if ($admin) { $q = \"SELECT * FROM logs\"; } else { $q = $_GET['q']; }\n"
 "if ($admin) { $result = $conn->query($q); }\n"},

/* ---- Group F: modelled on the SEED SQL injection lab pages ---- */
{"F1", "SEED login, unsafe", 1,
 "<?php\n"
 "session_start();\n"
 "$input_uname = $_GET['username'];\n"
 "$input_pwd = $_GET['Password'];\n"
 "$hashed_pwd = sha1($input_pwd);\n"
 "$conn = getDB();\n"
 "$sql = \"SELECT id, name, eid, salary, birth, ssn, phoneNumber, address, email, nickname, Password\n"
 "        FROM credential\n"
 "        WHERE name= '$input_uname' and Password='$hashed_pwd'\";\n"
 "if (!$result = $conn->query($sql)) {\n"
 "  die('There was an error running the query');\n"
 "}\n"
 "?>\n"},
{"F2", "SEED login, prepared", 0,
 "<?php\n"
 "session_start();\n"
 "$input_uname = $_GET['username'];\n"
 "$input_pwd = $_GET['Password'];\n"
 "$hashed_pwd = sha1($input_pwd);\n"
 "$conn = getDB();\n"
 "$sql = $conn->prepare(\"SELECT id, name, eid, salary, birth, ssn, phoneNumber, address, email, nickname, Password\n"
 "        FROM credential\n"
 "        WHERE name= ? and Password= ?\");\n"
 "$sql->bind_param(\"ss\", $input_uname, $hashed_pwd);\n"
 "$sql->execute();\n"
 "$sql->bind_result($id, $name, $eid, $salary, $birth, $ssn, $phoneNumber, $address, $email, $nickname, $pwd);\n"
 "$sql->fetch();\n"
 "?>\n"},
{"F3", "SEED profile edit, unsafe", 1,
 "<?php\n"
 "session_start();\n"
 "$id = $_SESSION['id'];\n"
 "$input_nickname = $_GET['NickName'];\n"
 "$input_email = $_GET['Email'];\n"
 "$input_address = $_GET['Address'];\n"
 "$input_pwd = $_GET['Password'];\n"
 "$input_phonenumber = $_GET['PhoneNumber'];\n"
 "$conn = getDB();\n"
 "if ($input_pwd != '') {\n"
 "  $hashed_pwd = sha1($input_pwd);\n"
 "  $sql = \"UPDATE credential SET nickname='$input_nickname',email='$input_email',address='$input_address',Password='$hashed_pwd',PhoneNumber='$input_phonenumber' where ID=$id;\";\n"
 "} else {\n"
 "  $sql = \"UPDATE credential SET nickname='$input_nickname',email='$input_email',address='$input_address',PhoneNumber='$input_phonenumber' where ID=$id;\";\n"
 "}\n"
 "$conn->query($sql);\n"
 "$conn->close();\n"
 "?>\n"},
{"F4", "SEED profile edit, prepared", 0,
 "<?php\n"
 "session_start();\n"
 "$id = $_SESSION['id'];\n"
 "$input_nickname = $_GET['NickName'];\n"
 "$input_email = $_GET['Email'];\n"
 "$input_address = $_GET['Address'];\n"
 "$input_phonenumber = $_GET['PhoneNumber'];\n"
 "$conn = getDB();\n"
 "$sql = $conn->prepare(\"UPDATE credential SET nickname= ?, email= ?, address= ?, PhoneNumber= ? where ID=$id;\");\n"
 "$sql->bind_param(\"ssss\", $input_nickname, $input_email, $input_address, $input_phonenumber);\n"
 "$sql->execute();\n"
 "$conn->close();\n"
 "?>\n"},
};

#define NCASES ((int)(sizeof(CASES) / sizeof(CASES[0])))

typedef struct { int true_alarm, false_alarm, missed, silent, constraints; double usec; } Score;

static Score score_config(Analysis *a, Config cfg, int *verdict)
{
    Score sc = {0, 0, 0, 0, 0, 0.0};
    int i, rep, reps = 2000;
    clock_t t0;

    for (i = 0; i < NCASES; i++) {
        int alarm = analyse(a, CASES[i].src, cfg, CASES[i].id, 0) > 0;
        if (verdict) verdict[i] = alarm;
        sc.constraints += a->ne;
        if (CASES[i].vulnerable) { if (alarm) sc.true_alarm++; else sc.missed++; }
        else                     { if (alarm) sc.false_alarm++; else sc.silent++; }
    }
    t0 = clock();
    for (rep = 0; rep < reps; rep++)
        for (i = 0; i < NCASES; i++) analyse(a, CASES[i].src, cfg, CASES[i].id, 0);
    sc.usec = (double)(clock() - t0) / CLOCKS_PER_SEC * 1e6 / reps / NCASES;
    return sc;
}

static void print_score(const char *name, Score sc)
{
    int safe = sc.false_alarm + sc.silent, vuln = sc.true_alarm + sc.missed;
    printf("%-16s %6d %7d %7d   %5.1f%%   %5.1f%%   %7d   %6.2f\n", name,
           sc.true_alarm, sc.false_alarm, sc.missed,
           safe ? 100.0 * sc.false_alarm / safe : 0.0,
           vuln ? 100.0 * sc.missed / vuln : 0.0,
           sc.constraints, sc.usec);
}

static void run_benchmark(Analysis *a)
{
    static int verdict[4][sizeof(CASES) / sizeof(CASES[0])];
    Score sc[4], alone[3];
    int i, v, nv = 0, ns = 0;

    for (v = 0; v < 4; v++) sc[v] = score_config(a, VERSIONS[v], verdict[v]);
    for (v = 0; v < 3; v++) alone[v] = score_config(a, ALONE[v], NULL);
    for (i = 0; i < NCASES; i++) { if (CASES[i].vulnerable) nv++; else ns++; }

    printf("Benchmark: %d programs (%d vulnerable, %d safe)\n\n", NCASES, nv, ns);
    printf("%-4s %-28s %-11s %-7s %-7s %-7s %-7s\n", "ID", "Program", "Truth",
           "V0", "V1", "V2", "V3");
    printf("---------------------------------------------------------------------------\n");
    for (i = 0; i < NCASES; i++) {
        printf("%-4s %-28s %-11s", CASES[i].id, CASES[i].what,
               CASES[i].vulnerable ? "vulnerable" : "safe");
        for (v = 0; v < 4; v++) {
            const char *cell;
            if (CASES[i].vulnerable) cell = verdict[v][i] ? "alarm" : "MISSED";
            else                     cell = verdict[v][i] ? "FALSE" : "silent";
            printf(" %-7s", cell);
        }
        printf("\n");
    }
    printf("\nalarm = real bug reported, MISSED = real bug not reported,\n");
    printf("FALSE = false alarm on safe code, silent = safe code, no alarm\n\n");

    printf("%-16s %6s %7s %7s   %6s   %6s   %7s   %6s\n", "Version", "true",
           "false", "missed", "FA", "miss", "constr-", "usec/");
    printf("%-16s %6s %7s %7s   %6s   %6s   %7s   %6s\n", "", "alarms",
           "alarms", "errors", "rate", "rate", "aints", "prog");
    printf("---------------------------------------------------------------------------\n");
    print_score("V0 baseline", sc[0]);
    print_score("V1 +sink", sc[1]);
    print_score("V2 +sanitizer", sc[2]);
    print_score("V3 +flow", sc[3]);
    printf("\nEach refinement alone (ablation):\n");
    for (v = 0; v < 3; v++) print_score(ALONE[v].name, alone[v]);
    printf("\nFA rate   = false alarms / safe programs\n");
    printf("miss rate = missed errors / vulnerable programs\n");
}

static void show_case(Analysis *a, const char *id)
{
    int i, v;
    for (i = 0; i < NCASES; i++)
        if (strcmp(CASES[i].id, id) == 0) break;
    if (i == NCASES) { fprintf(stderr, "no benchmark program named %s\n", id); exit(2); }
    printf("--- %s: %s (%s) ---\n%s\n", CASES[i].id, CASES[i].what,
           CASES[i].vulnerable ? "vulnerable" : "safe", CASES[i].src);
    for (v = 0; v < 4; v++)
        if (analyse(a, CASES[i].src, VERSIONS[v], CASES[i].id, 1) == 0)
            printf("%s: [%s] no alarm\n", CASES[i].id, VERSIONS[v].name);
}

/* ------------------------------------------------------------------ */
/* Checking real files                                                 */
/* ------------------------------------------------------------------ */

static char *read_file(const char *path)
{
    FILE *f = fopen(path, "rb");
    char *buf;
    long n;
    if (!f) { perror(path); return NULL; }
    fseek(f, 0, SEEK_END);
    n = ftell(f);
    fseek(f, 0, SEEK_SET);
    buf = malloc((size_t)n + 1);
    if (!buf || fread(buf, 1, (size_t)n, f) != (size_t)n) {
        fprintf(stderr, "%s: cannot read\n", path);
        fclose(f);
        free(buf);
        return NULL;
    }
    buf[n] = 0;
    fclose(f);
    return buf;
}

static void usage(void)
{
    printf("usage: taintcheck                      run the built-in benchmark\n"
           "       taintcheck --show ID            show one benchmark program\n"
           "       taintcheck [-v 0..3] [--trust-escape] file.php ...\n");
}

int main(int argc, char **argv)
{
    Analysis *a = calloc(1, sizeof(Analysis));
    int version = 3, trust_escape = 0, files = 0, total = 0, i, v;

    if (!a) { fprintf(stderr, "out of memory\n"); return 2; }

    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) { usage(); return 0; }
        else if (strcmp(argv[i], "--show") == 0 && i + 1 < argc) { show_case(a, argv[++i]); return 0; }
        else if (strcmp(argv[i], "--trust-escape") == 0) trust_escape = 1;
        else if (strcmp(argv[i], "-v") == 0 && i + 1 < argc) {
            version = atoi(argv[++i]);
            if (version < 0 || version > 3) { usage(); return 2; }
        }
        else if (argv[i][0] == '-') { usage(); return 2; }
        else files++;
    }

    if (files == 0) { run_benchmark(a); return 0; }

    for (i = 1; i < argc; i++) {
        Config cfg = VERSIONS[version];
        char *src;
        int n;
        if (strcmp(argv[i], "-v") == 0) { i++; continue; }
        if (argv[i][0] == '-') continue;
        src = read_file(argv[i]);
        if (!src) continue;
        cfg.trust_escape = trust_escape;
        n = analyse(a, src, cfg, argv[i], 1);
        total += n;
        printf("%s: %d alarm%s with %s (", argv[i], n, n == 1 ? "" : "s", cfg.name);
        for (v = 0; v < 4; v++) {
            Config c = VERSIONS[v];
            c.trust_escape = trust_escape;
            printf("%s%s=%d", v ? ", " : "", c.name, analyse(a, src, c, argv[i], 0));
        }
        printf(")\n");
        free(src);
    }
    free(a);
    return total > 0 ? 1 : 0;
}
