/*
 * taintcheck.c  (revision 2)
 *
 * A tainted-flow checker for SQL injection in PHP code (the language of the
 * SEED SQL injection lab), with five refinements that reduce false alarms.
 * The whole project is in this one file: the analysis, a built-in benchmark
 * with ground-truth labels, and the experiment that prints the result tables.
 *
 * Build (SEED Ubuntu VM or any Linux):
 *     gcc -O2 -Wall -o taintcheck taintcheck.c
 *
 * Use:
 *     ./taintcheck                       run the built-in benchmark (all versions)
 *     ./taintcheck --show F1             print one benchmark program and its alarms
 *     ./taintcheck unsafe_home.php       check real files (default version V5)
 *     ./taintcheck -v 0 unsafe_home.php  check with a chosen version (0 to 5)
 *     ./taintcheck --taint-session f.php treat $_SESSION as attacker controlled
 *     ./taintcheck --trust-escape f.php  trust escaping everywhere (V2 to V4 only,
 *                                        unsound, kept to demonstrate the risk)
 *
 * The method follows the Static Analysis lectures:
 *   - qualifiers untainted < tainted
 *   - each variable gets a node (an unknown qualifier)
 *   - "x = y" creates the constraint q_y <= q_x, stored as an edge y -> x
 *   - user input is a tainted source, the SQL query string is an untainted sink
 *   - solving = searching the constraint graph for a path from the tainted
 *     source to a sink. A path means the constraints have no solution: alarm.
 *
 * Versions (each adds one refinement to the one before):
 *   V0  baseline. Flow insensitive (one node per variable). Every argument
 *       passed to a database call is treated as a sink.
 *   V1  + sink awareness. Only the SQL string of query()/prepare() is a sink.
 *       Values bound to a prepared statement travel in the data channel.
 *   V2  + sanitizer awareness. Results of conversions to a number (intval,
 *       casts, arithmetic, sprintf %d, numeric filters) and of hashes are
 *       untainted. Escaping functions are NOT trusted.
 *   V3  + flow sensitivity. Each assignment creates a new node for the
 *       variable (SSA form). The two sides of an if/else are analysed
 *       separately and joined with a phi node. Loops stay flow insensitive.
 *   V4  + guard awareness. A validation test in a condition (allowlist with
 *       in_array, anchored preg_match over a safe character class, is_numeric,
 *       ctype_digit, comparison with a constant) makes the tested variable
 *       untainted on the branch where the test passed.
 *   V5  + context awareness. Two taint bits are tracked: T (attacker data) and
 *       Q (may still contain an unescaped quote). An SQL-aware escaping
 *       function clears Q. A value placed inside a quoted SQL literal is safe
 *       when Q is clear. A value placed outside quotes is safe only when T is
 *       clear. So escaping is accepted where it is sufficient and rejected
 *       where it is not.
 *
 * Revision 2 also repairs the model shared by all versions, after an
 * external test suite showed that revision 1 missed most vulnerable files:
 *   - more sources: shell commands (backticks, exec, system, shell_exec,
 *     popen/fread), file reads, and optionally $_SESSION
 *   - user-defined functions and methods are followed with one summary per
 *     function name (context insensitive): arguments flow to parameters and
 *     "return" flows to the call
 *   - object properties are tracked by property name (field based)
 *
 * Known limits (stated in the report as limitations):
 *   - guards are the only path sensitivity. Correlated conditions are not
 *     understood (benchmark program P1)
 *   - function summaries are context insensitive and properties are flow
 *     insensitive, so sanitizing a property in place still raises an alarm
 *   - query results are treated as untainted (no second-order injection
 *     through the database)
 *   - the parser handles common PHP, not every construct (no heredoc, no
 *     variable variables; "if: ... endif;" falls back to flow insensitive)
 *   - the built-in benchmark labels are assigned by hand in this file
 */

#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAX_NODES  60000
#define MAX_EDGES  240000
#define MAX_SINKS  2048
#define MAX_VARS   4096
#define MAX_GNODES 4096
#define MAX_NAMES  1024
#define MAX_CONSTS 512
#define MAX_SET    256
#define MAX_ARGS   32
#define MAX_GUARDS 8
#define NAME_LEN   96

#define T_BIT 1     /* attacker-controlled data                    */
#define Q_BIT 2     /* may contain an unescaped quote or backslash */

enum { E_FLOW, E_ESCAPE, E_QUOTED, E_RAISE };

/* ------------------------------------------------------------------ */
/* Configuration: which refinements are switched on                    */
/* ------------------------------------------------------------------ */

typedef struct {
    const char *name;
    int sink_aware;       /* V1 */
    int sanitizer_aware;  /* V2 */
    int flow_sensitive;   /* V3 */
    int guard_aware;      /* V4 (needs flow sensitivity) */
    int context_aware;    /* V5 */
    int trust_escape;     /* optional, off by default, unsound */
    int taint_session;    /* optional: $_SESSION is a source */
} Config;

#define NVERSIONS 6
static const Config VERSIONS[NVERSIONS] = {
    {"V0", 0, 0, 0, 0, 0, 0, 0},
    {"V1", 1, 0, 0, 0, 0, 0, 0},
    {"V2", 1, 1, 0, 0, 0, 0, 0},
    {"V3", 1, 1, 1, 0, 0, 0, 0},
    {"V4", 1, 1, 1, 1, 0, 0, 0},
    {"V5", 1, 1, 1, 1, 1, 0, 0},
};

/* The full checker with one refinement removed, for the ablation table. */
#define NABLATIONS 5
static const Config WITHOUT[NABLATIONS] = {
    {"V5 - sink",      0, 1, 1, 1, 1, 0, 0},
    {"V5 - sanitizer", 1, 0, 1, 1, 1, 0, 0},
    {"V5 - flow",      1, 1, 0, 0, 1, 0, 0},   /* guards need flow */
    {"V5 - guard",     1, 1, 1, 0, 1, 0, 0},
    {"V5 - context",   1, 1, 1, 1, 0, 0, 0},
};

/* ------------------------------------------------------------------ */
/* Knowledge about PHP: sources, sinks, sanitizers                     */
/* ------------------------------------------------------------------ */

/* Tainted sources: data that comes from outside the program. */
static const char *TAINTED_GLOBALS[] = {"_GET", "_POST", "_REQUEST", "_COOKIE",
                                        "_FILES", "_SERVER", "HTTP_RAW_POST_DATA", NULL};
static const char *CLEAN_GLOBALS[]   = {"GLOBALS", "_ENV", "this", NULL};
static const char *SOURCE_FUNCS[]    = {"readline", "fgets", "fgetc", "fgetss", "fread", "fscanf",
                                        "file_get_contents", "file", "stream_get_contents",
                                        "shell_exec", "exec", "system", "passthru", "getenv",
                                        "apache_request_headers", "getallheaders", NULL};

/* Sinks: calls that send an SQL string to the database. */
static const char *SINK_METHODS[]    = {"query", "multi_query", "real_query", "prepare", "exec",
                                        "querySingle", "unbuffered_query", NULL};   /* SQL is argument 0 */
static const char *SINK_FUNCS_ARG1[] = {"mysqli_query", "mysqli_multi_query", "mysqli_real_query",
                                        "mysqli_prepare", "mysql_db_query", "odbc_exec",
                                        "pg_query_params", "sqlite_query", NULL};
static const char *SINK_FUNCS_ARG0[] = {"mysql_query", "mysql_unbuffered_query", NULL};
static const char *SINK_FUNCS_LAST[] = {"pg_query", NULL};       /* pg_query([$conn,] $sql) */

/* Data channel of prepared statements: values, never SQL code. */
static const char *DATA_METHODS[]    = {"bind_param", "bindParam", "bindValue", "execute", NULL};
static const char *DATA_FUNCS[]      = {"mysqli_stmt_bind_param", "mysqli_stmt_execute", NULL};

/* Trusted validators: the result cannot carry SQL commands. */
static const char *TRUSTED_FUNCS[]   = {"intval", "floatval", "doubleval", "boolval",
                                        "sha1", "md5", "hash", "crc32", "password_hash",
                                        "strlen", "count", "isset", "empty", "is_numeric",
                                        "ctype_digit", "in_array", "is_int", "is_array",
                                        "is_string", "is_null", "is_resource", "is_object",
                                        "abs", "round", "floor", "ceil", "time", "rand",
                                        "mt_rand", "uniqid", "bin2hex", "dechex", "ord",
                                        "preg_match", "strcmp", "strpos", "array_key_exists", NULL};
static const char *TRUSTED_CASTS[]   = {"int", "integer", "float", "double", "bool",
                                        "boolean", NULL};
static const char *NUMERIC_FILTERS[] = {"FILTER_SANITIZE_NUMBER_INT", "FILTER_SANITIZE_NUMBER_FLOAT",
                                        "FILTER_VALIDATE_INT", "FILTER_VALIDATE_FLOAT",
                                        "FILTER_VALIDATE_BOOLEAN", "FILTER_VALIDATE_BOOL", NULL};
static const char *VALIDATE_FILTERS[] = {"FILTER_VALIDATE_INT", "FILTER_VALIDATE_FLOAT",
                                         "FILTER_VALIDATE_BOOLEAN", "FILTER_VALIDATE_BOOL", NULL};
static const char *SETTYPE_SAFE[]    = {"int", "integer", "float", "double", "bool", "boolean", NULL};

/* SQL-aware escaping: escapes quotes AND backslashes. Clears the Q bit in V5.
   Functions that only encode or strip quotes (htmlspecialchars, str_replace)
   are deliberately absent: a trailing backslash defeats them. */
static const char *ESCAPE_FUNCS[]    = {"mysqli_real_escape_string", "mysql_real_escape_string",
                                        "mysql_escape_string", "real_escape_string", "escape_string",
                                        "addslashes", "pg_escape_string", "quote", NULL};

/* Functions that keep a string as it is for our purpose (escaped stays escaped). */
static const char *PASS_FUNCS[]      = {"trim", "ltrim", "rtrim", "strtolower", "strtoupper",
                                        "strval", "htmlspecialchars", "htmlentities", NULL};

/* $_SERVER entries that the web server sets itself. The request headers
   (HTTP_*), the query string and the URL stay tainted. */
static const char *SERVER_SAFE_KEYS[] = {"REMOTE_ADDR", "REMOTE_PORT", "SERVER_ADDR", "SERVER_PORT",
                                         "SERVER_SOFTWARE", "DOCUMENT_ROOT", "SCRIPT_FILENAME",
                                         "SCRIPT_NAME", "REQUEST_TIME", "REQUEST_TIME_FLOAT",
                                         "GATEWAY_INTERFACE", "SERVER_PROTOCOL", "HTTPS", NULL};

/* Tests that validate their argument when used as a condition (V4). */
static const char *GUARD_FUNCS[]     = {"is_numeric", "ctype_digit", "ctype_alnum", "ctype_alpha",
                                        "ctype_xdigit", "is_int", "is_integer", "is_float",
                                        "is_bool", NULL};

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
typedef struct { int from, to, line, kind; } Edge;        /* constraint from <= to */
typedef struct { int n; int id[MAX_SET]; } Set;           /* set of node ids       */
typedef struct { Set use; int line; char call[NAME_LEN]; } Sink;
typedef struct { char name[NAME_LEN]; int node; } Var;    /* current node of a variable */
typedef struct { Var *v; int n; } State;                  /* saved variable table  */
typedef struct { int q; int on; } Ctx;                    /* SQL quote state of an expression */
typedef struct { char name[NAME_LEN]; const char *s, *e; int count; } Const;
typedef struct { char name[NAME_LEN]; int positive; Set src; } Guard;

typedef struct {
    Config cfg;
    Node  nodes[MAX_NODES];   int nn;   /* node 0 is the tainted source */
    Edge  edges[MAX_EDGES];   int ne;
    Sink  sinks[MAX_SINKS];   int ns;
    Var   vars[MAX_VARS];     int nv;
    Var   gnodes[MAX_GNODES]; int ng;   /* summaries: functions, properties, globals */
    char  ufuncs[MAX_NAMES][NAME_LEN];  int nuf;   /* user-defined functions */
    char  uclasses[MAX_NAMES][NAME_LEN]; int nuc;  /* user-defined classes   */
    char  gesc[MAX_NAMES][NAME_LEN];    int nge;   /* globals used inside functions */
    Const consts[MAX_CONSTS]; int nc;   /* variables holding one string literal */
    char  scope[NAME_LEN];              /* "" at top level, "func::" inside a function */
    char  cur_fn[NAME_LEN];
    int   loop;                         /* > 0: inside a loop, stay flow insensitive */
    int   terminated;                   /* the statement just parsed ends the script */
    int   quote_ok;                     /* quote context can be tracked in this file */
    int   reach[MAX_NODES];             /* solved: taint bits of each node */
    int   via[MAX_NODES];               /* edge that tainted it, for the report */
    const char *code;                   /* cleaned source, for line numbers */
    const char *line_pos; int line_no;
    int   cur_line;
} Analysis;

static void set_add(Set *s, int id);

static int new_node(Analysis *a, const char *name, int line)
{
    if (a->nn >= MAX_NODES) { fprintf(stderr, "too many nodes\n"); exit(2); }
    snprintf(a->nodes[a->nn].name, NAME_LEN, "%s", name);
    a->nodes[a->nn].line = line;
    return a->nn++;
}

static void add_edge(Analysis *a, int from, int to, int kind)
{
    if (from == to) return;
    if (a->ne >= MAX_EDGES) { fprintf(stderr, "too many constraints\n"); exit(2); }
    a->edges[a->ne].from = from;
    a->edges[a->ne].to = to;
    a->edges[a->ne].line = a->cur_line;
    a->edges[a->ne].kind = kind;
    a->ne++;
}

static Analysis *G;      /* the analysis in progress, for set_add */

/* Add a node to a set. A full set is folded into one node, so nothing is lost. */
static void set_add(Set *s, int id)
{
    int i;
    if (!s) return;
    for (i = 0; i < s->n; i++)
        if (s->id[i] == id) return;
    if (s->n == MAX_SET) {
        int m = new_node(G, "(merge)", G->cur_line);
        for (i = 0; i < s->n; i++) add_edge(G, s->id[i], m, E_FLOW);
        s->id[0] = m;
        s->n = 1;
    }
    s->id[s->n++] = id;
}

/* A summary node that is shared by the whole file, found by its key. */
static int gnode(Analysis *a, const char *key)
{
    int i;
    for (i = 0; i < a->ng; i++)
        if (strcmp(a->gnodes[i].name, key) == 0) return a->gnodes[i].node;
    if (a->ng >= MAX_GNODES) { fprintf(stderr, "too many summaries\n"); exit(2); }
    snprintf(a->gnodes[a->ng].name, NAME_LEN, "%s", key);
    a->gnodes[a->ng].node = new_node(a, key, a->cur_line);
    return a->gnodes[a->ng++].node;
}

static int gnode2(Analysis *a, const char *prefix, const char *name, int k)
{
    char key[NAME_LEN];
    if (k >= 0) snprintf(key, NAME_LEN, "%s%.60s#p%d", prefix, name, k);
    else        snprintf(key, NAME_LEN, "%s%.60s", prefix, name);
    return gnode(a, key);
}

static int name_in(char list[][NAME_LEN], int n, const char *name)
{
    int i;
    for (i = 0; i < n; i++)
        if (strcmp(list[i], name) == 0) return 1;
    return 0;
}

static void name_add(char list[][NAME_LEN], int *n, const char *name)
{
    if (!name[0] || name_in(list, *n, name) || *n >= MAX_NAMES) return;
    snprintf(list[(*n)++], NAME_LEN, "%s", name);
}

static int flow_now(Analysis *a) { return a->cfg.flow_sensitive && a->loop == 0; }

static void full_name(Analysis *a, const char *name, char *full)
{
    snprintf(full, NAME_LEN, "%.40s%.50s", a->scope, name);
}

static int var_index(Analysis *a, const char *full)
{
    int i;
    for (i = a->nv - 1; i >= 0; i--)
        if (strcmp(a->vars[i].name, full) == 0) return i;
    return -1;
}

/* A new node for a variable. Top-level variables that some function reads
   through "global" also flow into the summary node of that global. */
static int new_var_node(Analysis *a, const char *full)
{
    int n = new_node(a, full, a->cur_line);
    if (a->nge && !strstr(full, "::") && name_in(a->gesc, a->nge, full))
        add_edge(a, n, gnode2(a, "glob:", full, -1), E_FLOW);
    return n;
}

/* Node currently standing for a variable; created on first use. */
static int var_node(Analysis *a, const char *name)
{
    char full[NAME_LEN];
    int i;
    full_name(a, name, full);
    i = var_index(a, full);
    if (i >= 0) return a->vars[i].node;
    if (a->nv >= MAX_VARS) { fprintf(stderr, "too many variables\n"); exit(2); }
    snprintf(a->vars[a->nv].name, NAME_LEN, "%s", full);
    a->vars[a->nv].node = new_var_node(a, full);
    return a->vars[a->nv++].node;
}

/*
 * Assignment "var = src". This is where V3 differs from V0 to V2.
 *   flow insensitive: all assignments flow into the one node of the variable
 *   flow sensitive:   a new node per assignment. If the assignment keeps part
 *                     of the old value ("x .= y", "x[i] = y"), the old node
 *                     also flows into the new one.
 */
static void define(Analysis *a, const char *name, const Set *src, int weak)
{
    char full[NAME_LEN];
    int i, target;

    full_name(a, name, full);
    if (flow_now(a)) {
        int vi = var_index(a, full);
        int old = vi >= 0 ? a->vars[vi].node : -1;
        target = new_var_node(a, full);
        if (old >= 0 && weak) add_edge(a, old, target, E_FLOW);
        if (vi < 0) {
            if (a->nv >= MAX_VARS) { fprintf(stderr, "too many variables\n"); exit(2); }
            vi = a->nv++;
            snprintf(a->vars[vi].name, NAME_LEN, "%s", full);
        }
        a->vars[vi].node = target;
    } else {
        target = var_node(a, name);
    }
    if (src)
        for (i = 0; i < src->n; i++) add_edge(a, src->id[i], target, E_FLOW);
}

/* ---- saved variable tables, used to analyse the two sides of a branch ---- */

static State state_save(Analysis *a)
{
    State s;
    s.n = a->nv;
    s.v = malloc(sizeof(Var) * (size_t)(s.n ? s.n : 1));
    if (!s.v) { fprintf(stderr, "out of memory\n"); exit(2); }
    memcpy(s.v, a->vars, sizeof(Var) * (size_t)s.n);
    return s;
}

static void state_restore(Analysis *a, const State *s)
{
    memcpy(a->vars, s->v, sizeof(Var) * (size_t)s->n);
    a->nv = s->n;
}

static int state_find(const State *s, const char *name)
{
    int i;
    for (i = s->n - 1; i >= 0; i--)
        if (strcmp(s->v[i].name, name) == 0) return s->v[i].node;
    return -1;
}

/* Join two branches: a variable with different nodes gets a phi node. */
static void state_merge(Analysis *a, const State *x, const State *y)
{
    int i;
    state_restore(a, x);
    for (i = 0; i < a->nv; i++) {
        int other = state_find(y, a->vars[i].name);
        if (other >= 0 && other != a->vars[i].node) {
            int phi = new_var_node(a, a->vars[i].name);
            add_edge(a, a->vars[i].node, phi, E_FLOW);
            add_edge(a, other, phi, E_FLOW);
            a->vars[i].node = phi;
        }
    }
    for (i = 0; i < y->n; i++)
        if (state_find(x, y->v[i].name) < 0) {
            if (a->nv >= MAX_VARS) { fprintf(stderr, "too many variables\n"); exit(2); }
            a->vars[a->nv++] = y->v[i];
        }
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

static const char *trim_end(const char *s, const char *e)
{
    while (e > s && isspace((unsigned char)e[-1])) e--;
    return e;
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

static int is_quote(int c) { return c == '\'' || c == '"' || c == '`'; }

/* p is at ( [ or {. Returns the matching closer, or e if there is none. */
static const char *match_close(const char *p, const char *e)
{
    int d = 0;
    while (p < e) {
        char c = *p;
        if (is_quote(c)) { p = skip_str(p, e); continue; }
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

/* End of a simple statement: the ';' at nesting depth 0, or e. */
static const char *stmt_end(const char *p, const char *e)
{
    int d = 0;
    while (p < e) {
        char c = *p;
        if (is_quote(c)) { p = skip_str(p, e); continue; }
        if (c == '(' || c == '[' || c == '{') d++;
        else if (c == ')' || c == ']' || c == '}') { if (d > 0) d--; }
        else if (c == ';' && d == 0) return p;
        p++;
    }
    return e;
}

/* Split an argument list at its top-level commas. Returns the count. */
static int split_args(const char *s, const char *e, const char **as, const char **ae)
{
    int n = 0, d = 0;
    const char *p = s, *start = s;
    if (skip_ws(s, e) >= e) return 0;
    while (p <= e && n < MAX_ARGS) {
        if (p < e && is_quote(*p)) { p = skip_str(p, e); continue; }
        if (p < e && (*p == '(' || *p == '[' || *p == '{')) d++;
        else if (p < e && (*p == ')' || *p == ']' || *p == '}')) d--;
        if (p == e || (*p == ',' && d == 0)) {
            as[n] = skip_ws(start, p);
            ae[n] = trim_end(as[n], p);
            n++;
            start = p + 1;
        }
        p++;
    }
    return n;
}

/* Is s..e exactly one variable "$name"? */
static int exact_var(const char *s, const char *e, char *name)
{
    const char *q;
    s = skip_ws(s, e); e = trim_end(s, e);
    if (s >= e || *s != '$') return 0;
    q = read_ident(s + 1, e, name);
    return name[0] && q == e;
}

/* Is s..e exactly one string literal without interpolation? */
static int exact_literal(const char *s, const char *e, const char **ls, const char **le)
{
    const char *p;
    s = skip_ws(s, e); e = trim_end(s, e);
    if (e - s < 2 || (*s != '\'' && *s != '"') || skip_str(s, e) != e || e[-1] != *s) return 0;
    if (*s == '"')
        for (p = s + 1; p + 1 < e; p++) {
            if (*p == '\\') { p++; continue; }
            if (*p == '$' && (ident_start(p[1]) || p[1] == '{')) return 0;
            if (*p == '{' && p[1] == '$') return 0;
        }
    *ls = s + 1; *le = e - 1;
    return 1;
}

static int exact_constant(const char *s, const char *e)
{
    const char *ls, *le, *p;
    s = skip_ws(s, e); e = trim_end(s, e);
    if (s >= e) return 0;
    if (exact_literal(s, e, &ls, &le)) return 1;
    for (p = s; p < e; p++)                     /* number, true, false, null, CONSTANT */
        if (!ident_char(*p) && *p != '.' && *p != '-') return 0;
    return 1;
}

static void set_line(Analysis *a, const char *p)
{
    if (!a->code) return;
    if (p < a->line_pos) { a->line_pos = a->code; a->line_no = 1; }
    while (a->line_pos < p) { if (*a->line_pos == '\n') a->line_no++; a->line_pos++; }
    a->cur_line = a->line_no;
}

/* ---- regular expressions used as validators ---- */

static int safe_class_body(const char *p, const char *e)
{
    const char *r;
    for (r = p + 1; r + 1 < e; r++)             /* [A-z] would also match \ and ` */
        if (*r == '-') {
            int lo = (unsigned char)r[-1], hi = (unsigned char)r[1];
            if (!((isdigit(lo) && isdigit(hi)) || (islower(lo) && islower(hi)) ||
                  (isupper(lo) && isupper(hi)))) return 0;
        }
    for (; p < e; p++) {
        if (*p == '\\') { if (p + 1 < e && (p[1] == 'd' || p[1] == 'w')) { p++; continue; } return 0; }
        if (!isalnum((unsigned char)*p) && *p != '_' && *p != '-') return 0;
    }
    return 1;
}

static const char *regex_body(const char *s, const char *e, const char *okflags)
{
    const char *pe, *f;
    if (e - s < 3 || isalnum((unsigned char)*s) || *s == '\\') return NULL;
    for (pe = e - 1; pe > s && *pe != *s; pe--) ;
    if (pe == s) return NULL;
    for (f = pe + 1; f < e; f++)
        if (!strchr(okflags, *f)) return NULL;
    return pe;
}

/* /^[a-z0-9]+$/ : anchored at both ends, only letters, digits, _ and - allowed. */
static int safe_match_pattern(const char *s, const char *e)
{
    const char *pe = regex_body(s, e, "iuDsx"), *p;
    if (!pe) return 0;
    p = s + 1;
    if (p >= pe || *p != '^') return 0;
    p++;
    if (pe - p >= 2 && pe[-2] == '\\' && pe[-1] == 'z') pe -= 2;
    else if (pe - p >= 1 && pe[-1] == '$') pe -= 1;
    else return 0;
    while (p < pe) {
        if (*p == '[') {
            const char *c = p + 1;
            while (c < pe && *c != ']') c++;
            if (c >= pe || p[1] == '^' || !safe_class_body(p + 1, c)) return 0;
            p = c + 1;
        } else if (*p == '\\') {
            if (p + 1 >= pe || (p[1] != 'd' && p[1] != 'w')) return 0;
            p += 2;
        } else if (*p == '{') {
            const char *c = p + 1;
            while (c < pe && (isdigit((unsigned char)*c) || *c == ',')) c++;
            if (c >= pe || *c != '}') return 0;
            p = c + 1;
        } else if (isalnum((unsigned char)*p) || *p == '_' || *p == '*' || *p == '+' || *p == '?') {
            p++;
        } else return 0;
    }
    return 1;
}

/* /[^a-z0-9]/ or /\W/ : removes every character outside a safe class. */
static int safe_strip_pattern(const char *s, const char *e)
{
    const char *pe = regex_body(s, e, "iuDsx"), *p;
    if (!pe) return 0;
    p = s + 1;
    if (pe - p >= 2 && p[0] == '\\' && (p[1] == 'W' || p[1] == 'D')) p += 2;
    else if (pe - p >= 3 && p[0] == '[' && p[1] == '^') {
        const char *c = p + 2;
        while (c < pe && *c != ']') c++;
        if (c >= pe || !safe_class_body(p + 2, c)) return 0;
        p = c + 1;
    } else return 0;
    if (p < pe && (*p == '+' || *p == '*')) p++;
    return p == pe;
}

/* ---- variables that hold one string literal, e.g. $re = "/^[0-9]*$/" ---- */

static void const_note(Analysis *a, const char *name, const char *s, const char *e)
{
    char full[NAME_LEN];
    const char *ls = NULL, *le = NULL;
    int i, lit = s && exact_literal(s, e, &ls, &le);
    full_name(a, name, full);
    for (i = 0; i < a->nc; i++)
        if (strcmp(a->consts[i].name, full) == 0) { a->consts[i].count++; return; }
    if (a->nc >= MAX_CONSTS) return;
    snprintf(a->consts[a->nc].name, NAME_LEN, "%s", full);
    a->consts[a->nc].s = lit ? ls : NULL;
    a->consts[a->nc].e = lit ? le : NULL;
    a->consts[a->nc].count = 1;
    a->nc++;
}

/* The literal text of s..e: a literal, or a variable assigned exactly once. */
static int literal_of(Analysis *a, const char *s, const char *e, const char **ls, const char **le)
{
    char name[NAME_LEN], full[NAME_LEN];
    int i;
    if (exact_literal(s, e, ls, le)) return 1;
    if (!exact_var(s, e, name)) return 0;
    full_name(a, name, full);
    for (i = 0; i < a->nc; i++)
        if (strcmp(a->consts[i].name, full) == 0) {
            if (a->consts[i].count != 1 || !a->consts[i].s) return 0;
            *ls = a->consts[i].s; *le = a->consts[i].e;
            return 1;
        }
    return 0;
}

/* ------------------------------------------------------------------ */
/* Expressions                                                         */
/* ------------------------------------------------------------------ */

static void eval(Analysis *a, const char *s, const char *e, Set *out, Ctx *cx);
static int  parse_guards(Analysis *a, const char *s, const char *e, Guard *g, int *mode);
static void apply_guards(Analysis *a, Guard *g, int n, int mode, int then_branch);

static Ctx new_ctx(Analysis *a)
{
    Ctx c;
    c.q = 0;
    c.on = a->cfg.context_aware && a->quote_ok;
    return c;
}

/* One character of SQL text: keep track of whether we are inside a quoted literal. */
static void quote_step(Ctx *cx, int ch)
{
    if (!cx || (ch != '\'' && ch != '"')) return;
    if (cx->q == 0) cx->q = ch;
    else if (cx->q == ch) cx->q = 0;
}

/* A value becomes part of the expression. V5: inside an SQL quoted literal
   the value is harmless unless it may still contain a quote (Q bit). */
static void emit(Analysis *a, Set *out, int node, Ctx *cx)
{
    if (!out) return;
    if (cx && cx->on && cx->q) {
        int t = new_node(a, "(quoted)", a->cur_line);
        add_edge(a, node, t, E_QUOTED);
        set_add(out, t);
    } else set_add(out, node);
}

static void emit_set(Analysis *a, Set *out, const Set *s, Ctx *cx)
{
    int i;
    for (i = 0; i < s->n; i++) emit(a, out, s->id[i], cx);
}

/* A variable is read: its current node flows into the expression. */
static void use_var(Analysis *a, const char *name, Set *out, Ctx *cx)
{
    if (in_list(name, TAINTED_GLOBALS)) emit(a, out, 0, cx);
    else if (strcmp(name, "_SESSION") == 0) {
        if (a->cfg.taint_session) emit(a, out, 0, cx);
        emit(a, out, gnode(a, "prop:_SESSION"), cx);
    }
    else if (in_list(name, CLEAN_GLOBALS)) return;
    else emit(a, out, var_node(a, name), cx);
}

/* Text of a string literal. dq: variables inside "..." are read. */
static void scan_string(Analysis *a, const char *p, const char *e, int dq, Set *out, Ctx *cx)
{
    char name[NAME_LEN];
    while (p < e) {
        if (*p == '\\' && p + 1 < e) {
            if (!dq && p[1] == '\'') quote_step(cx, '\'');      /* '\'' is a quote in the SQL */
            else if (dq && p[1] == '"') quote_step(cx, '"');
            p += 2;
            continue;
        }
        if (dq && *p == '$' && p + 1 < e && ident_start(p[1])) {
            p = read_ident(p + 1, e, name);
            use_var(a, name, out, cx);
            while (p + 2 < e && p[0] == '-' && p[1] == '>' && ident_start(p[2])) {
                p = read_ident(p + 2, e, name);                 /* "$obj->prop" */
                emit(a, out, gnode2(a, "prop:", name, -1), cx);
            }
            continue;
        }
        quote_step(cx, *p);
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

/* Wrap a set of values in one node reached through edges of the given kind. */
static void wrap(Analysis *a, const Set *s, int kind, const char *label, Set *res)
{
    int i, t;
    if (s->n == 0) return;
    t = new_node(a, label, a->cur_line);
    for (i = 0; i < s->n; i++) add_edge(a, s->id[i], t, kind);
    set_add(res, t);
}

/* sprintf(format, args): %d and %u give numbers (V2), '%s' is a quoted position (V5). */
static void eval_sprintf(Analysis *a, const char **as, const char **ae, int n, Set *res)
{
    const char *ls, *le, *p;
    int k = 1, i;
    Ctx fc = new_ctx(a);

    if (n == 0) return;
    if (!exact_literal(as[0], ae[0], &ls, &le)) {
        for (i = 0; i < n; i++) eval(a, as[i], ae[i], res, NULL);
        return;
    }
    for (p = ls; p < le; p++) {
        if (*p == '\\' && p + 1 < le) {
            if (as[0][0] == '\'' && p[1] == '\'') quote_step(&fc, '\'');
            else if (as[0][0] == '"' && p[1] == '"') quote_step(&fc, '"');
            p++;
            continue;
        }
        if (*p != '%') { quote_step(&fc, *p); continue; }
        p++;
        if (p < le && *p == '%') continue;
        {
            const char *d = p;
            int arg;
            Set s;
            while (d < le && isdigit((unsigned char)*d)) d++;
            if (d > p && d < le && *d == '$') { arg = atoi(p); p = d + 1; }   /* %1$s */
            else arg = k++;
            while (p < le && strchr("-+ 0", *p)) p++;
            if (p < le && *p == '\'') p += 2;                                 /* padding char */
            while (p < le && (isdigit((unsigned char)*p) || *p == '.')) p++;
            if (p >= le || arg < 1 || arg >= n) continue;
            s.n = 0;
            eval(a, as[arg], ae[arg], &s, NULL);
            if (a->cfg.sanitizer_aware && strchr("duifFeEgGxXobc", *p)) continue;
            emit_set(a, res, &s, &fc);
        }
    }
    for (i = k; i < n; i++) eval(a, as[i], ae[i], NULL, NULL);    /* unused arguments */
}

/*
 * A call name(args). as0..ae0 is the argument text.
 * This is where V1 (sinks), V2 (sanitizers) and V5 (escaping) differ from
 * the baseline.
 */
static void eval_call(Analysis *a, const char *name, int is_method,
                      const char *as0, const char *ae0, Set *out, Ctx *cx)
{
    const char *as[MAX_ARGS], *ae[MAX_ARGS], *ls, *le;
    int n = split_args(as0, ae0, as, ae), k, sql_arg = -1, data = 0;
    char v[NAME_LEN];
    Set res, s;

    res.n = 0;

    /* A user-defined function or method: arguments flow to its parameters,
       its "return" values flow back. One summary per name. */
    if (name_in(a->ufuncs, a->nuf, name) &&
        !(is_method && (in_list(name, SINK_METHODS) || in_list(name, DATA_METHODS)))) {
        for (k = 0; k < n; k++) {
            int i, pk = gnode2(a, "fn:", name, k);
            s.n = 0;
            eval(a, as[k], ae[k], &s, NULL);
            for (i = 0; i < s.n; i++) add_edge(a, s.id[i], pk, E_FLOW);
        }
        emit(a, out, gnode2(a, "fn:", name, -1), cx);
        return;
    }

    /* V2: a trusted validator returns untainted data. */
    if (a->cfg.sanitizer_aware) {
        if (!is_method && in_list(name, TRUSTED_FUNCS)) { eval(a, as0, ae0, NULL, NULL); return; }
        if (!is_method && strcmp(name, "filter_var") == 0 && n >= 2) {
            read_ident(as[1], ae[1], v);
            if (in_list(v, NUMERIC_FILTERS)) return;
        }
        if (!is_method && strcmp(name, "settype") == 0 && n == 2 &&
            exact_var(as[0], ae[0], v) && exact_literal(as[1], ae[1], &ls, &le)) {
            char t[NAME_LEN];
            snprintf(t, NAME_LEN, "%.*s", (int)(le - ls), ls);
            if (in_list(t, SETTYPE_SAFE)) { define(a, v, NULL, 0); return; }   /* converts in place */
        }
        if (!is_method && strcmp(name, "preg_replace") == 0 && n == 3 &&
            literal_of(a, as[0], ae[0], &ls, &le) && safe_strip_pattern(ls, le) &&
            exact_literal(as[1], ae[1], &ls, &le) && safe_class_body(ls, le)) {
            eval(a, as[2], ae[2], NULL, NULL);
            return;
        }
        if (a->cfg.trust_escape && !a->cfg.context_aware && in_list(name, ESCAPE_FUNCS)) return;
    }

    /* Sources that are function calls. */
    if (!is_method && in_list(name, SOURCE_FUNCS)) {
        if (strcmp(name, "exec") == 0 && n >= 2 && exact_var(as[1], ae[1], v)) {
            s.n = 0; set_add(&s, 0);
            define(a, v, &s, 1);                   /* exec($cmd, $output) fills $output */
        }
        emit(a, out, 0, cx);
        return;
    }

    if (!is_method && (strcmp(name, "sprintf") == 0 || strcmp(name, "vsprintf") == 0)) {
        eval_sprintf(a, as, ae, n, &res);
        emit_set(a, out, &res, cx);
        return;
    }

    /* V5: SQL-aware escaping clears the "may contain a quote" bit.
       filter_var($x, FILTER_SANITIZE_MAGIC_QUOTES) is addslashes under another name. */
    if (a->cfg.context_aware && !is_method && strcmp(name, "filter_var") == 0 && n >= 2) {
        read_ident(as[1], ae[1], v);
        if (!strcmp(v, "FILTER_SANITIZE_MAGIC_QUOTES") || !strcmp(v, "FILTER_SANITIZE_ADD_SLASHES")) {
            s.n = 0;
            eval(a, as[0], ae[0], &s, NULL);
            wrap(a, &s, E_ESCAPE, "(escaped)", &res);
            emit_set(a, out, &res, cx);
            return;
        }
    }
    if (a->cfg.context_aware && in_list(name, ESCAPE_FUNCS)) {
        s.n = 0;
        for (k = 0; k < n; k++) eval(a, as[k], ae[k], &s, NULL);
        wrap(a, &s, E_ESCAPE, "(escaped)", &res);
        emit_set(a, out, &res, cx);
        return;
    }

    if (is_method && in_list(name, SINK_METHODS)) sql_arg = 0;
    else if (!is_method && in_list(name, SINK_FUNCS_ARG1)) sql_arg = 1;
    else if (!is_method && in_list(name, SINK_FUNCS_ARG0)) sql_arg = 0;
    else if (!is_method && in_list(name, SINK_FUNCS_LAST)) sql_arg = n - 1;
    else if ((is_method && in_list(name, DATA_METHODS)) ||
             (!is_method && in_list(name, DATA_FUNCS))) data = 1;

    /* A database call. Look at each argument separately. */
    if (sql_arg >= 0 || data) {
        for (k = 0; k < n; k++) {
            Ctx c = new_ctx(a);
            int is_sink;
            s.n = 0;
            eval(a, as[k], ae[k], &s, &c);
            /* V0: every argument must be untainted.
               V1: only the SQL string. Bound values are data, not code. */
            if (data) is_sink = !a->cfg.sink_aware;
            else      is_sink = !a->cfg.sink_aware || k == sql_arg;
            if (is_sink) add_sink(a, &s, name);
        }
        return;        /* the result of a database call is treated as untainted */
    }

    /* Any other function: the result carries whatever the arguments carry.
       In V5 an unknown function may undo escaping, so both bits come back. */
    s.n = 0;
    for (k = 0; k < n; k++) eval(a, as[k], ae[k], &s, NULL);
    if (a->cfg.context_aware && !in_list(name, PASS_FUNCS)) wrap(a, &s, E_RAISE, "(call)", &res);
    else res = s;
    emit_set(a, out, &res, cx);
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
 * Look at the operators of s..e at nesting depth 0.
 *   numeric:  the value is a number or a boolean (arithmetic, comparison)
 *   qpos/cpos: positions of the "?" and ":" of a conditional expression
 */
typedef struct { int numeric, assign; const char *qpos, *cpos; } Shape;

static Shape shape_of(const char *s, const char *e)
{
    Shape sh = {0, 0, NULL, NULL};
    const char *p = s, *prev = NULL;       /* prev: last significant character */
    int d = 0, concat = 0, arith = 0, cmp = 0, tern = 0, other_q = 0;

    while (p < e) {
        char c = *p, nx = p + 1 < e ? p[1] : 0, pv = prev ? *prev : 0;
        if (isspace((unsigned char)c)) { p++; continue; }
        if (is_quote(c)) { p = skip_str(p, e); prev = p - 1; continue; }
        if (c == '(' || c == '[' || c == '{') {
            const char *m = match_close(p, e);
            p = m < e ? m + 1 : e;
            prev = p - 1;
            continue;
        }
        (void)d;
        if (c == '?') {
            if (nx == '?' || nx == ':' || (nx == '-' && p + 2 < e && p[2] == '>')) { other_q = 1; p += 2; prev = p - 1; continue; }
            if (!sh.qpos) sh.qpos = p;
            tern++;
        } else if (c == ':') {
            if (nx == ':') { p += 2; prev = p - 1; continue; }
            if (tern > 0 && --tern == 0 && sh.qpos && !sh.cpos) sh.cpos = p;
        } else if (!sh.qpos) {
            if (c == '.') {
                int num = isdigit((unsigned char)pv) && isdigit((unsigned char)nx);
                if (nx == '=') sh.assign = 1;
                else if (!num && nx != '.' && pv != '.') concat = 1;
            } else if (c == '=') {
                if (nx == '=' || pv == '=' || pv == '!' || pv == '<' || pv == '>') cmp = 1;
                else if (nx == '>') { p++; }
                else sh.assign = 1;
            } else if (c == '<' || c == '>') {
                if (c == '<' && nx == '?') { p++; }
                else if (c == '>' && pv == '-') { }
                else if (nx != c) cmp = 1;
            } else if (c == '!' && nx == '=') cmp = 1;
            else if (c == '*' || c == '/' || c == '%') {
                if (nx != '=') arith = 1;
            } else if (c == '-') {
                int binary = pv && (ident_char(pv) || pv == ')' || pv == ']' || is_quote(pv));
                if (binary && nx != '>' && nx != '-' && nx != '=' && pv != '-') arith = 1;
            } else if (c == '+') {
                /* "+" is also array union, so require a number next to it */
                const char *r = skip_ws(p + 1, e);
                if (nx != '+' && nx != '=' && pv != '+' &&
                    ((r < e && isdigit((unsigned char)*r)) || isdigit((unsigned char)pv))) arith = 1;
            }
        }
        prev = p;
        p++;
    }
    if (!sh.cpos) sh.qpos = NULL;
    sh.numeric = !sh.assign && !sh.qpos && !other_q && (cmp || (arith && !concat));
    return sh;
}

/* If p is at "$name", "$name[..]" or "$name->prop" followed by an assignment
   operator, describe the assignment. */
typedef struct {
    char name[NAME_LEN], prop[NAME_LEN];
    const char *after_name, *rhs;
    int chain, compound, arith, is_call;
} Lvalue;

static int parse_lvalue(const char *p, const char *e, Lvalue *lv)
{
    const char *q = read_ident(p + 1, e, lv->name), *r = q;
    int oplen = 0;

    lv->prop[0] = 0; lv->chain = lv->compound = lv->arith = lv->is_call = 0;
    lv->after_name = q; lv->rhs = NULL;
    if (!lv->name[0]) return 0;
    for (;;) {
        r = skip_ws(r, e);
        if (r < e && *r == '[') {
            r = match_close(r, e);
            if (r < e) r++;
            lv->chain = 1;
        } else if (r + 1 < e && r[0] == '-' && r[1] == '>') {
            char prop[NAME_LEN];
            const char *t = read_ident(skip_ws(r + 2, e), e, prop);
            const char *u = skip_ws(t, e);
            if (!prop[0] || (u < e && *u == '(')) { lv->is_call = 1; break; }
            snprintf(lv->prop, NAME_LEN, "%s", prop);
            r = t;
            lv->chain = 1;
        } else break;
    }
    if (lv->is_call) return 0;
    if (r < e && *r == '=' && !(r + 1 < e && (r[1] == '=' || r[1] == '>'))) oplen = 1;
    else if (r + 1 < e && strchr(".+-*/%|&^", *r) && r[1] == '=' &&
             !(r + 2 < e && r[2] == '=')) {
        oplen = 2; lv->compound = 1;
        lv->arith = strchr("+-*/%", *r) != NULL;
    } else if (r + 2 < e && r[0] == '?' && r[1] == '?' && r[2] == '=') {
        oplen = 3; lv->compound = 1;
    }
    if (!oplen) return 0;
    lv->rhs = r + oplen;
    return 1;
}

static void do_assign(Analysis *a, const Lvalue *lv, const char *e, Set *out, Ctx *cx)
{
    Set rhs;
    Ctx c = new_ctx(a);
    int i, weak = lv->chain || lv->compound;

    rhs.n = 0;
    eval(a, lv->rhs, e, &rhs, &c);                  /* right side first */
    if (lv->arith && !lv->chain && a->cfg.sanitizer_aware) {
        rhs.n = 0;                                  /* V2: "$x += 0" leaves a number */
        weak = 0;
    }
    if (strcmp(lv->name, "_SESSION") == 0) {
        int g = gnode(a, "prop:_SESSION");
        for (i = 0; i < rhs.n; i++) add_edge(a, rhs.id[i], g, E_FLOW);
    } else if (in_list(lv->name, TAINTED_GLOBALS) || in_list(lv->name, CLEAN_GLOBALS)) {
        if (lv->prop[0]) {                          /* $this->prop = ... */
            int g = gnode2(a, "prop:", lv->prop, -1);
            for (i = 0; i < rhs.n; i++) add_edge(a, rhs.id[i], g, E_FLOW);
        }
    } else {
        if (lv->prop[0]) {
            int g = gnode2(a, "prop:", lv->prop, -1);
            for (i = 0; i < rhs.n; i++) add_edge(a, rhs.id[i], g, E_FLOW);
        }
        define(a, lv->name, &rhs, weak);
        const_note(a, lv->name, weak ? NULL : lv->rhs, e);
    }
    emit_set(a, out, &rhs, cx);                     /* the value of the assignment */
}

/* cond ? x : y with V4: the condition is a test, it does not flow into the
   result, and a guard in it protects the branch it selects. */
static void eval_conditional(Analysis *a, const char *s, const Shape *sh, const char *e,
                             Set *out, Ctx *cx)
{
    Guard g[MAX_GUARDS];
    int mode = 0, ng;

    eval(a, s, sh->qpos, NULL, NULL);
    if (!flow_now(a)) {
        eval(a, sh->qpos + 1, sh->cpos, out, cx);
        eval(a, sh->cpos + 1, e, out, cx);
        return;
    }
    ng = parse_guards(a, s, sh->qpos, g, &mode);
    {
        State s0 = state_save(a), s1;
        Ctx c1 = cx ? *cx : new_ctx(a), c2 = c1;
        apply_guards(a, g, ng, mode, 1);
        eval(a, sh->qpos + 1, sh->cpos, out, cx ? &c1 : NULL);
        s1 = state_save(a);
        state_restore(a, &s0);
        apply_guards(a, g, ng, mode, 0);
        eval(a, sh->cpos + 1, e, out, cx ? &c2 : NULL);
        {
            State s2 = state_save(a);
            state_merge(a, &s1, &s2);
            free(s2.v);
        }
        free(s0.v); free(s1.v);
    }
}

/*
 * Evaluate the expression s..e. Every node whose value can flow into the
 * result is added to "out" (which may be NULL). Assignments and database
 * calls found on the way add constraints and sinks.
 */
static void eval(Analysis *a, const char *s, const char *e, Set *out, Ctx *cx)
{
    const char *p;
    char name[NAME_LEN];
    Lvalue lv;

    s = skip_ws(s, e);
    if (s >= e) return;

    /* The shape of the whole expression decides a few cases up front. */
    if (!(*s == '$' && parse_lvalue(s, e, &lv))) {
        Shape sh = shape_of(s, e);
        if (sh.qpos && !sh.assign && a->cfg.guard_aware) {
            eval_conditional(a, s, &sh, e, out, cx);
            return;
        }
        if (sh.numeric && a->cfg.sanitizer_aware) out = NULL;   /* V2: a number or a boolean */
    }

    p = s;
    while (p < e) {
        char c = *p;

        if (c == '\'') {
            const char *q = skip_str(p, e);
            scan_string(a, p + 1, q > p + 1 ? q - 1 : q, 0, out, cx);
            p = q;
            continue;
        }
        if (c == '"') {
            const char *q = skip_str(p, e);
            scan_string(a, p + 1, q > p + 1 ? q - 1 : q, 1, out, cx);
            p = q;
            continue;
        }
        if (c == '`') {                               /* `command`: shell output is a source */
            const char *q = skip_str(p, e);
            scan_string(a, p + 1, q > p + 1 ? q - 1 : q, 1, NULL, NULL);
            emit(a, out, 0, cx);
            p = q;
            continue;
        }

        if (c == '$') {
            if (parse_lvalue(p, e, &lv)) {
                do_assign(a, &lv, e, out, cx);
                return;                               /* the rest was the right side */
            }
            if (!lv.name[0]) { p++; continue; }
            if (!strcmp(lv.name, "_SERVER")) {            /* $_SERVER['REMOTE_ADDR'] is not input */
                const char *r = skip_ws(lv.after_name, e), *ls, *le;
                if (r < e && *r == '[') {
                    const char *close = match_close(r, e);
                    char key[NAME_LEN];
                    if (exact_literal(r + 1, close, &ls, &le)) {
                        snprintf(key, NAME_LEN, "%.*s", (int)(le - ls), ls);
                        if (in_list(key, SERVER_SAFE_KEYS)) { p = close < e ? close + 1 : e; continue; }
                    }
                }
            }
            use_var(a, lv.name, out, cx);
            /* "$obj->prop" reads the property; index expressions are scanned below */
            {
                const char *r = lv.after_name;
                for (;;) {
                    r = skip_ws(r, e);
                    if (r < e && *r == '[') { r = match_close(r, e); if (r < e) r++; }
                    else if (r + 1 < e && r[0] == '-' && r[1] == '>') {
                        char prop[NAME_LEN];
                        const char *t = read_ident(skip_ws(r + 2, e), e, prop);
                        const char *u = skip_ws(t, e);
                        if (!prop[0] || (u < e && *u == '(')) break;
                        emit(a, out, gnode2(a, "prop:", prop, -1), cx);
                        r = t;
                    } else break;
                }
            }
            p = lv.after_name;
            continue;
        }

        if (ident_start(c)) {
            const char *q = read_ident(p, e, name);
            const char *u = skip_ws(q, e);
            if (strcmp(name, "new") == 0 && u < e && (ident_start(*u) || *u == '\\')) {
                char cls[NAME_LEN];
                const char *t = u;
                while (t < e && (*t == '\\' || ident_char(*t))) {      /* namespaced name */
                    if (*t == '\\') { t++; continue; }
                    t = read_ident(t, e, cls);
                }
                u = skip_ws(t, e);
                if (u < e && *u == '(') {
                    const char *close = match_close(u, e);
                    int user = name_in(a->uclasses, a->nuc, cls);
                    /* new C(args): arguments go to the constructor */
                    eval_call(a, user ? "__construct" : cls, 0, u + 1, close,
                              user ? NULL : out, cx);
                    p = close < e ? close + 1 : e;
                } else p = t;
                continue;
            }
            if (u < e && *u == '(') {
                const char *close = match_close(u, e);
                const char *b = p;
                int is_method;
                while (b > s && isspace((unsigned char)b[-1])) b--;
                is_method = b - s >= 2 && ((b[-1] == '>' && b[-2] == '-') ||
                                           (b[-1] == ':' && b[-2] == ':'));
                eval_call(a, name, is_method, u + 1, close, out, cx);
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
                    const char *end = skip_operand(t + 1, e);
                    eval(a, t + 1, end, NULL, NULL);
                    p = end;
                    continue;
                }
            }
            close = match_close(p, e);
            eval(a, p + 1, close, out, cx);
            p = close < e ? close + 1 : e;
            continue;
        }
        p++;
    }
}

static void eval_stmt(Analysis *a, const char *s, const char *e)
{
    Ctx c = new_ctx(a);
    eval(a, s, e, NULL, &c);
}

/* ------------------------------------------------------------------ */
/* Guards (V4)                                                         */
/* ------------------------------------------------------------------ */

enum { G_SINGLE, G_AND, G_OR, G_MIXED };

/* Remove "!" and outer parentheses. Returns 1 if the term is negated. */
static int strip_term(const char **ps, const char **pe)
{
    const char *s = *ps, *e = *pe;
    int neg = 0;
    for (;;) {
        s = skip_ws(s, e); e = trim_end(s, e);
        if (s < e && *s == '!' && !(s + 1 < e && s[1] == '=')) { neg = !neg; s++; continue; }
        if (s < e && *s == '(' && match_close(s, e) == e - 1) { s++; e--; continue; }
        break;
    }
    *ps = s; *pe = e;
    return neg;
}

/* One term of a condition. Fills g and returns 1 if it validates a variable. */
static int parse_guard_term(Analysis *a, const char *s, const char *e, Guard *g)
{
    const char *as[MAX_ARGS], *ae[MAX_ARGS], *p, *ls, *le;
    char fn[NAME_LEN];
    int neg = strip_term(&s, &e), n, ok = 0;

    g->src.n = 0;
    g->name[0] = 0;
    if (s >= e) return 0;

    if (ident_start(*s)) {                              /* FUNC(args) [== 1] */
        const char *u = skip_ws(read_ident(s, e, fn), e), *close, *rest;
        if (u >= e || *u != '(') return 0;
        close = match_close(u, e);
        if (close >= e) return 0;
        rest = skip_ws(close + 1, e);
        if (rest < e) {                                 /* a comparison after the call */
            char op[4] = {0}, val[NAME_LEN];
            int i = 0, truthy;
            while (rest < e && strchr("=!<>", *rest) && i < 3) op[i++] = *rest++;
            rest = skip_ws(rest, e);
            snprintf(val, NAME_LEN, "%.*s", (int)(e - rest), rest);
            if (!strcmp(val, "1") || !strcmp(val, "true") || !strcmp(val, "TRUE")) truthy = 1;
            else if (!strcmp(val, "0") || !strcmp(val, "false") || !strcmp(val, "FALSE")) truthy = 0;
            else return 0;
            if (!strcmp(op, "==") || !strcmp(op, "===")) { if (!truthy) neg = !neg; }
            else if (!strcmp(op, "!=") || !strcmp(op, "!==")) { if (truthy) neg = !neg; }
            else return 0;
        }
        n = split_args(u + 1, close, as, ae);
        if (in_list(fn, GUARD_FUNCS) && n == 1) ok = exact_var(as[0], ae[0], g->name);
        else if (!strcmp(fn, "in_array") && n >= 2 && exact_var(as[0], ae[0], g->name)) {
            eval(a, as[1], ae[1], &g->src, NULL);       /* as clean as the allowlist */
            ok = 1;
        }
        else if (!strcmp(fn, "preg_match") && n >= 2 && exact_var(as[1], ae[1], g->name))
            ok = literal_of(a, as[0], ae[0], &ls, &le) && safe_match_pattern(ls, le);
        else if (!strcmp(fn, "filter_var") && n >= 2 && exact_var(as[0], ae[0], g->name)) {
            char f[NAME_LEN];
            read_ident(as[1], ae[1], f);
            ok = in_list(f, VALIDATE_FILTERS);
        }
        g->positive = !neg;
        return ok;
    }

    /* $x == constant   or   constant == $x */
    for (p = s; p < e; p++) {
        if (is_quote(*p)) { p = skip_str(p, e) - 1; continue; }
        if (*p == '(' || *p == '[') { p = match_close(p, e); continue; }
        if ((*p == '=' || *p == '!') && p + 1 < e && p[1] == '=') {
            const char *r = p + 2;
            if (r < e && *r == '=') r++;
            if (*p == '!') neg = !neg;
            if ((exact_var(s, p, g->name) && exact_constant(r, e)) ||
                (exact_var(r, e, g->name) && exact_constant(s, p))) {
                g->positive = !neg;
                return 1;
            }
            return 0;
        }
    }
    return 0;
}

/* Split a condition at && and ||. Returns the number of guards found. */
static int parse_guards(Analysis *a, const char *s, const char *e, Guard *g, int *mode)
{
    const char *p, *start;
    int n = 0, ands = 0, ors = 0;

    for (;;) {                 /* outer parentheses around the whole condition */
        s = skip_ws(s, e); e = trim_end(s, e);
        if (s < e && *s == '(' && match_close(s, e) == e - 1) { s++; e--; } else break;
    }
    for (p = start = s; p <= e; p++) {
        int len = 0;
        if (p < e && is_quote(*p)) { p = skip_str(p, e) - 1; continue; }
        if (p < e && (*p == '(' || *p == '[')) { p = match_close(p, e); continue; }
        if (p == e) len = 1;
        else if (p + 1 < e && p[0] == '&' && p[1] == '&') { len = 2; ands++; }
        else if (p + 1 < e && p[0] == '|' && p[1] == '|') { len = 2; ors++; }
        else if (keyword(p, e, "and") && p > s && !ident_char(p[-1]) && p[-1] != '$') { len = 3; ands++; }
        else if (keyword(p, e, "or") && p > s && !ident_char(p[-1]) && p[-1] != '$') { len = 2; ors++; }
        if (!len) continue;
        if (n < MAX_GUARDS && parse_guard_term(a, start, p, &g[n])) n++;
        start = p + len;
        p += len - 1;
    }
    *mode = ands && ors ? G_MIXED : ands ? G_AND : ors ? G_OR : G_SINGLE;
    return n;
}

/*
 * On the branch where a validation test passed, the tested variable is
 * untainted (or as clean as the allowlist it was found in).
 *   then-branch of  A && B : every positive guard holds
 *   else-branch of  A || B : every negated guard holds
 */
static void apply_guards(Analysis *a, Guard *g, int n, int mode, int then_branch)
{
    int i;
    if (!a->cfg.guard_aware || !flow_now(a) || mode == G_MIXED) return;
    if (then_branch && mode == G_OR) return;
    if (!then_branch && mode == G_AND) return;
    for (i = 0; i < n; i++)
        if (g[i].positive == then_branch) define(a, g[i].name, &g[i].src, 0);
}

/* ------------------------------------------------------------------ */
/* Statements and blocks                                               */
/* ------------------------------------------------------------------ */

static const char *parse_stmt(Analysis *a, const char *p, const char *e);

static int parse_block(Analysis *a, const char *p, const char *e)
{
    int term = 0;
    while (p < e) {
        p = skip_ws(p, e);
        if (p >= e) break;
        a->terminated = 0;
        p = parse_stmt(a, p, e);
        if (a->terminated) term = 1;
    }
    a->terminated = term;
    return term;
}

/* foreach ($list as $k => $v): the loop variables receive the list's taint. */
static void do_foreach(Analysis *a, const char *s, const char *e)
{
    const char *p = s, *as = NULL;
    char name[NAME_LEN];
    Set src;

    while (p + 4 <= e) {
        if (is_quote(*p)) { p = skip_str(p, e); continue; }
        if (isspace((unsigned char)p[0]) && p[1] == 'a' && p[2] == 's' &&
            isspace((unsigned char)p[3])) { as = p; break; }
        p++;
    }
    if (!as) { eval_stmt(a, s, e); return; }
    src.n = 0;
    eval(a, s, as, &src, NULL);
    for (p = as + 3; p < e; p++)
        if (*p == '$') {
            read_ident(p + 1, e, name);
            if (name[0]) define(a, name, &src, 0);
        }
}

/* p is after the keyword "if" (or after the "else" of "elseif"). */
static const char *parse_if(Analysis *a, const char *p, const char *e)
{
    const char *u = skip_ws(p, e), *close, *cs, *ce;
    Guard g[MAX_GUARDS];
    int mode = 0, ng = 0, t_then, t_else = 0, has_else = 0;

    if (u >= e || *u != '(') return stmt_end(p, e) < e ? stmt_end(p, e) + 1 : e;
    close = match_close(u, e);
    cs = u + 1; ce = close;
    eval_stmt(a, cs, ce);
    p = close < e ? close + 1 : e;
    u = skip_ws(p, e);
    if (u < e && *u == ':') {            /* "if (..): ... endif;" is not parsed: */
        a->loop += 1000;                 /* stay flow insensitive from here on   */
        return u + 1;
    }

    if (!flow_now(a)) {                  /* flow insensitive: order does not matter */
        p = parse_stmt(a, p, e);
        u = skip_ws(p, e);
        if (keyword(u, e, "elseif")) p = parse_if(a, u + 6, e);
        else if (keyword(u, e, "else")) p = parse_stmt(a, u + 4, e);
        a->terminated = 0;
        return p;
    }

    if (a->cfg.guard_aware) ng = parse_guards(a, cs, ce, g, &mode);
    {
        State s0 = state_save(a), s_then, s_else;

        apply_guards(a, g, ng, mode, 1);
        a->terminated = 0;
        p = parse_stmt(a, p, e);
        t_then = a->terminated;
        s_then = state_save(a);

        state_restore(a, &s0);
        apply_guards(a, g, ng, mode, 0);
        a->terminated = 0;
        u = skip_ws(p, e);
        if (keyword(u, e, "elseif")) { has_else = 1; p = parse_if(a, u + 6, e); t_else = a->terminated; }
        else if (keyword(u, e, "else")) { has_else = 1; p = parse_stmt(a, u + 4, e); t_else = a->terminated; }
        s_else = state_save(a);

        /* a branch that ends the script contributes nothing after the if */
        if (t_then && !t_else) state_restore(a, &s_else);
        else if (t_else && !t_then) state_restore(a, &s_then);
        else state_merge(a, &s_then, &s_else);
        a->terminated = has_else && t_then && t_else;
        free(s0.v); free(s_then.v); free(s_else.v);
    }
    return p;
}

/* switch: each case starts from the state before the switch, or falls
   through from the case above it. */
static void parse_switch_body(Analysis *a, const char *s, const char *e)
{
    const char *p = s, *seg = NULL;
    State s0, acc, prev;
    int have_prev = 0;

    if (!flow_now(a)) {
        while (p < e) {
            p = skip_ws(p, e);
            if (p >= e) break;
            p = parse_stmt(a, p, e);
        }
        a->terminated = 0;
        return;
    }
    s0 = state_save(a);
    acc = state_save(a);
    prev.v = NULL; prev.n = 0;
    for (;;) {
        const char *label = NULL;
        int d = 0;
        while (p < e) {                             /* find the next case label */
            if (is_quote(*p)) { p = skip_str(p, e); continue; }
            if (*p == '(' || *p == '[' || *p == '{') d++;
            else if (*p == ')' || *p == ']' || *p == '}') d--;
            else if (d == 0 && (keyword(p, e, "case") || keyword(p, e, "default")) &&
                     (p == s || (!ident_char(p[-1]) && p[-1] != '$' && p[-1] != '>'))) { label = p; break; }
            p++;
        }
        if (seg) {                                  /* analyse the segment before it */
            State out, m;
            if (have_prev) state_merge(a, &s0, &prev); else state_restore(a, &s0);
            parse_block(a, seg, label ? label : e);
            out = state_save(a);
            state_merge(a, &acc, &out);
            m = state_save(a);
            free(acc.v); acc = m;
            free(prev.v); prev = out; have_prev = 1;
        }
        if (!label) break;
        while (p < e && *p != ':' && *p != ';') {   /* skip "case X:" */
            if (is_quote(*p)) { p = skip_str(p, e); continue; }
            if (*p == ':' ) break;
            if (p + 1 < e && p[0] == ':' && p[1] == ':') { p += 2; continue; }
            p++;
        }
        if (p < e) p++;
        seg = p;
    }
    state_restore(a, &acc);
    free(s0.v); free(acc.v); free(prev.v);
    a->terminated = 0;
}

static const char *parse_function(Analysis *a, const char *p, const char *e)
{
    char fname[NAME_LEN], saved_scope[NAME_LEN], saved_fn[NAME_LEN];
    const char *u, *close, *as[MAX_ARGS], *ae[MAX_ARGS];
    int n, k, saved_loop = a->loop, saved_nv = a->nv;

    p = skip_ws(p, e);
    if (p < e && *p == '&') p = skip_ws(p + 1, e);
    p = read_ident(p, e, fname);
    if (!fname[0]) snprintf(fname, NAME_LEN, "closure");
    u = skip_ws(p, e);
    if (u >= e || *u != '(') return u;
    close = match_close(u, e);
    n = split_args(u + 1, close, as, ae);
    p = close < e ? close + 1 : e;
    while (p < e && *p != '{' && *p != ';') p++;            /* return type, "use (...)" */
    if (p >= e || *p == ';') return p < e ? p + 1 : e;      /* abstract method */

    snprintf(saved_scope, NAME_LEN, "%s", a->scope);
    snprintf(saved_fn, NAME_LEN, "%s", a->cur_fn);
    snprintf(a->scope, NAME_LEN, "%.40s::", fname);
    snprintf(a->cur_fn, NAME_LEN, "%s", fname);
    a->loop = 0;
    for (k = 0; k < n; k++) {                               /* parameters */
        const char *d = as[k];
        char pname[NAME_LEN];
        Set src;
        while (d < ae[k] && *d != '$') d++;
        if (d >= ae[k]) continue;
        read_ident(d + 1, ae[k], pname);
        src.n = 0;
        set_add(&src, gnode2(a, "fn:", fname, k));
        define(a, pname, &src, 0);
    }
    close = match_close(p, e);
    parse_block(a, p + 1, close);
    snprintf(a->scope, NAME_LEN, "%s", saved_scope);
    snprintf(a->cur_fn, NAME_LEN, "%s", saved_fn);
    a->loop = saved_loop;
    a->nv = saved_nv;                                       /* locals go out of scope */
    a->terminated = 0;
    return close < e ? close + 1 : e;
}

/* One statement starting at p. Returns the position after it. */
static const char *parse_stmt(Analysis *a, const char *p, const char *e)
{
    const char *u, *close, *end;
    char name[NAME_LEN];
    static const char *MODIFIERS[] = {"public", "private", "protected", "static",
                                      "abstract", "final", "var", NULL};
    int i;

    p = skip_ws(p, e);
    if (p >= e) return e;
    set_line(a, p);

    if (*p == ';') return p + 1;
    if (*p == '}' || *p == ')' || *p == ']') return p + 1;            /* stray closer */
    if (*p == '{') {
        close = match_close(p, e);
        parse_block(a, p + 1, close);
        return close < e ? close + 1 : e;
    }

    for (i = 0; MODIFIERS[i]; i++)
        if (keyword(p, e, MODIFIERS[i])) return parse_stmt(a, p + strlen(MODIFIERS[i]), e);

    if (keyword(p, e, "if")) return parse_if(a, p + 2, e);
    if (keyword(p, e, "elseif")) return parse_if(a, p + 6, e);        /* only after ":" syntax */
    if (keyword(p, e, "else")) return parse_stmt(a, p + 4, e);

    if (keyword(p, e, "while") || keyword(p, e, "for") || keyword(p, e, "foreach")) {
        int kind = keyword(p, e, "while") ? 0 : keyword(p, e, "foreach") ? 2 : 1;
        u = skip_ws(p + (kind == 0 ? 5 : kind == 1 ? 3 : 7), e);
        if (u >= e || *u != '(') return u;
        close = match_close(u, e);
        if (kind == 1) {                                              /* for (a; b; c) */
            const char *part = u + 1, *q = u + 1;
            int first = 1;
            while (q <= close) {
                if (q < close && is_quote(*q)) { q = skip_str(q, close); continue; }
                if (q == close || *q == ';') {
                    eval_stmt(a, part, q);
                    if (first) { a->loop++; first = 0; }              /* init runs once */
                    part = q + 1;
                }
                q++;
            }
            if (first) a->loop++;
        } else {
            a->loop++;
            if (kind == 2) do_foreach(a, u + 1, close);
            else eval_stmt(a, u + 1, close);
        }
        p = close < e ? close + 1 : e;
        u = skip_ws(p, e);
        if (u < e && *u == ':') { a->loop += 1000; return u + 1; }    /* "while (..): endwhile;" */
        p = parse_stmt(a, p, e);
        a->loop--;
        a->terminated = 0;
        return p;
    }
    if (keyword(p, e, "do")) {
        a->loop++;
        p = parse_stmt(a, p + 2, e);
        u = skip_ws(p, e);
        if (keyword(u, e, "while")) {
            end = stmt_end(u, e);
            eval_stmt(a, u + 5, end);
            p = end < e ? end + 1 : e;
        }
        a->loop--;
        a->terminated = 0;
        return p;
    }
    if (keyword(p, e, "switch")) {
        u = skip_ws(p + 6, e);
        if (u >= e || *u != '(') return u;
        close = match_close(u, e);
        eval_stmt(a, u + 1, close);
        u = skip_ws(close < e ? close + 1 : e, e);
        if (u >= e || *u != '{') { a->loop += 1000; return u < e ? u + 1 : e; }
        close = match_close(u, e);
        parse_switch_body(a, u + 1, close);
        return close < e ? close + 1 : e;
    }
    if (keyword(p, e, "try")) {
        /* the try block may stop anywhere: join it with the state before it */
        int flow = flow_now(a);
        State s0 = state_save(a), s1;
        p = parse_stmt(a, p + 3, e);
        if (flow) { s1 = state_save(a); state_merge(a, &s0, &s1); free(s1.v); }
        free(s0.v);
        for (;;) {
            u = skip_ws(p, e);
            if (keyword(u, e, "catch")) {
                u = skip_ws(u + 5, e);
                if (u < e && *u == '(') { close = match_close(u, e); u = close < e ? close + 1 : e; }
                if (flow && flow_now(a)) {
                    State b = state_save(a), c;
                    p = parse_stmt(a, u, e);
                    c = state_save(a);
                    state_merge(a, &b, &c);
                    free(b.v); free(c.v);
                } else p = parse_stmt(a, u, e);
            } else if (keyword(u, e, "finally")) p = parse_stmt(a, u + 7, e);
            else break;
        }
        a->terminated = 0;
        return p;
    }
    if (keyword(p, e, "function")) {
        u = skip_ws(p + 8, e);
        if (u < e && (ident_start(*u) || *u == '&')) return parse_function(a, p + 8, e);
        /* a closure used as a statement: fall through to the expression case */
    }
    if (keyword(p, e, "class") || keyword(p, e, "interface") || keyword(p, e, "trait")) {
        u = p;
        while (u < e && *u != '{' && *u != ';') u++;
        if (u >= e || *u == ';') return u < e ? u + 1 : e;
        close = match_close(u, e);
        parse_block(a, u + 1, close);
        a->terminated = 0;
        return close < e ? close + 1 : e;
    }
    if (keyword(p, e, "case") || keyword(p, e, "default")) {          /* outside a parsed switch */
        while (p < e && *p != ':' && *p != ';') {
            if (is_quote(*p)) { p = skip_str(p, e); continue; }
            p++;
        }
        return p < e ? p + 1 : e;
    }

    end = stmt_end(p, e);
    if (keyword(p, e, "return")) {
        Set s;
        Ctx c = new_ctx(a);
        s.n = 0;
        eval(a, p + 6, end, &s, &c);
        if (a->cur_fn[0]) {
            int ret = gnode2(a, "fn:", a->cur_fn, -1);
            for (i = 0; i < s.n; i++) add_edge(a, s.id[i], ret, E_FLOW);
        }
        a->terminated = 1;
    } else if (keyword(p, e, "exit") || keyword(p, e, "die")) {
        eval_stmt(a, p, end);
        a->terminated = 1;
    } else if (keyword(p, e, "global")) {
        /* global $x: the function sees every value the top-level $x ever has */
        const char *q;
        for (q = p + 6; q < end; q++)
            if (*q == '$') {
                Set src;
                int g, k;
                read_ident(q + 1, end, name);
                if (!name[0]) continue;
                g = gnode2(a, "glob:", name, -1);
                if (!name_in(a->gesc, a->nge, name)) {
                    name_add(a->gesc, &a->nge, name);
                    for (k = 1; k < a->nn; k++)
                        if (strcmp(a->nodes[k].name, name) == 0) add_edge(a, k, g, E_FLOW);
                }
                src.n = 0; set_add(&src, g);
                define(a, name, &src, 0);
            }
    } else if (keyword(p, e, "list") || *p == '[') {
        /* list($a, $b) = expr;   [$a, $b] = expr; */
        u = skip_ws(*p == '[' ? p : p + 4, end);
        close = u < end ? match_close(u, end) : end;
        if (close < end && *skip_ws(close + 1, end) == '=' && skip_ws(close + 1, end)[1] != '=') {
            Set src;
            const char *q;
            Ctx c = new_ctx(a);
            src.n = 0;
            eval(a, skip_ws(close + 1, end) + 1, end, &src, &c);
            for (q = u; q < close; q++)
                if (*q == '$') { read_ident(q + 1, close, name); if (name[0]) define(a, name, &src, 0); }
        } else eval_stmt(a, p, end);
    } else {
        static const char *PREFIX[] = {"echo", "print", "throw", "break", "continue", NULL};
        for (i = 0; PREFIX[i]; i++)
            if (keyword(p, e, PREFIX[i])) { p += strlen(PREFIX[i]); break; }
        eval_stmt(a, p, end);
    }
    return end < e ? end + 1 : e;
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
    enum { HTML, CODE, SQ, DQ, BQ, LINE_COMMENT, BLOCK_COMMENT } st = has_tag ? HTML : CODE;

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
            else if (c == '`') st = BQ;
            else if (c == '#' || (c == '/' && d == '/')) { o[i] = ' '; st = LINE_COMMENT; }
            else if (c == '/' && d == '*') { o[i] = o[i + 1] = ' '; i++; st = BLOCK_COMMENT; }
            else if (c == '?' && d == '>' && has_tag) { o[i] = ';'; o[i + 1] = ' '; i++; st = HTML; }
            else if (c == '@') o[i] = ' ';                 /* error-suppression operator */
            break;
        case SQ:
            if (c == '\\' && d) i++;
            else if (c == '\'') st = CODE;
            break;
        case DQ:
            if (c == '\\' && d) i++;
            else if (c == '"') st = CODE;
            break;
        case BQ:
            if (c == '\\' && d) i++;
            else if (c == '`') st = CODE;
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

/*
 * One pass over the file before the analysis:
 *   - collect the names of user-defined functions and classes
 *   - check that every statement's string literals have balanced SQL quotes.
 *     If one does not, a quoted literal is being built across statements and
 *     quote positions cannot be trusted, so V5 treats every position in this
 *     file as unquoted (the conservative choice).
 */
static void prescan(Analysis *a, const char *code)
{
    const char *e = code + strlen(code), *p = code;
    char name[NAME_LEN];
    Ctx c = {0, 1};

    a->quote_ok = 1;
    while (p < e) {
        if (*p == '\'' || *p == '"') {
            const char *q = skip_str(p, e), *t;
            int dq = *p == '"';
            for (t = p + 1; t + 1 < q; t++) {
                if (*t == '\\') {
                    if (!dq && t[1] == '\'') quote_step(&c, '\'');
                    else if (dq && t[1] == '"') quote_step(&c, '"');
                    t++;
                    continue;
                }
                quote_step(&c, *t);
            }
            p = q;
            continue;
        }
        if (*p == '`') { p = skip_str(p, e); continue; }
        if (*p == ';') { if (c.q) a->quote_ok = 0; c.q = 0; }
        if (ident_start(*p) && (p == code || !ident_char(p[-1]))) {
            const char *q = read_ident(p, e, name);
            if (p > code && p[-1] == '$') { p = q; continue; }
            if (!strcmp(name, "function")) {
                const char *u = skip_ws(q, e);
                if (u < e && *u == '&') u = skip_ws(u + 1, e);
                q = read_ident(u, e, name);
                name_add(a->ufuncs, &a->nuf, name);
            } else if (!strcmp(name, "class") || !strcmp(name, "trait")) {
                q = read_ident(skip_ws(q, e), e, name);
                name_add(a->uclasses, &a->nuc, name);
            }
            p = q;
            continue;
        }
        p++;
    }
    if (c.q) a->quote_ok = 0;
}

/* ------------------------------------------------------------------ */
/* Solving and reporting                                               */
/* ------------------------------------------------------------------ */

static int transfer(int kind, int bits)
{
    switch (kind) {
    case E_ESCAPE: return bits & T_BIT;                  /* quotes are escaped now      */
    case E_QUOTED: return (bits & Q_BIT) ? bits : 0;     /* harmless unless it has one  */
    case E_RAISE:  return bits ? (T_BIT | Q_BIT) : 0;    /* unknown function: assume both */
    default:       return bits;
    }
}

/* Propagate the taint bits from the source (node 0) along the edges. */
static void solve(Analysis *a)
{
    int changed = 1, i;
    memset(a->reach, 0, sizeof(int) * (size_t)a->nn);
    a->reach[0] = T_BIT | Q_BIT;
    a->via[0] = -1;
    while (changed) {
        changed = 0;
        for (i = 0; i < a->ne; i++) {
            Edge *ed = &a->edges[i];
            int nb = a->reach[ed->to] | transfer(ed->kind, a->reach[ed->from]);
            if (nb != a->reach[ed->to]) {
                if (!a->reach[ed->to]) a->via[ed->to] = i;
                a->reach[ed->to] = nb;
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
    const char *nm = a->nodes[node].name;
    if (node == 0) { printf("user input"); return; }
    print_path(a, a->edges[a->via[node]].from);
    if (nm[0] == '(') return;                            /* internal helper node */
    if (!strncmp(nm, "fn:", 3) || !strncmp(nm, "prop:", 5) || !strncmp(nm, "glob:", 5))
        printf(" -> %s", nm);
    else
        printf(" -> $%s (line %d)", nm, a->edges[a->via[node]].line);
}

/* Analyse one program. Returns the number of alarms. */
static int analyse(Analysis *a, const char *src, Config cfg, const char *label, int verbose)
{
    char *code = clean_source(src);
    int i, alarms = 0;

    G = a;
    a->cfg = cfg;
    a->nn = a->ne = a->ns = a->nv = a->ng = 0;
    a->nuf = a->nuc = a->nge = a->nc = 0;
    a->loop = a->terminated = 0;
    a->scope[0] = a->cur_fn[0] = 0;
    a->code = a->line_pos = code;
    a->line_no = a->cur_line = 1;
    new_node(a, "user input", 0);

    prescan(a, code);
    parse_block(a, code, code + strlen(code));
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
    a->code = NULL;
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

/* ==== Programs added in revision 2 ==== */

/* ---- Group G: validation guards ---- */
{"G1", "allowlist with default", 0,
 "$t = $_GET['tab'];\n"
 "$ok = array('users', 'logs');\n"
 "if (in_array($t, $ok, true)) { $t = $t; } else { $t = $ok[0]; }\n"
 "$result = $conn->query(\"SELECT * FROM $t\");\n"},
{"G2", "digits-only regex guard", 0,
 "$id = $_GET['id'];\n"
 "if (!preg_match('/^[0-9]+$/', $id)) { exit('bad id'); }\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},
{"G3", "regex guard that filters nothing", 1,
 "$id = $_GET['id'];\n"
 "if (preg_match('/^.*$/', $id)) {\n"
 "  $result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"
 "}\n"},
{"G4", "guard on the wrong variable", 1,
 "$id = $_GET['id'];\n"
 "$page = $_GET['page'];\n"
 "if (!ctype_digit($page)) { die('bad page'); }\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id LIMIT $page\");\n"},
{"G5", "conditional with constants", 0,
 "$dir = $_GET['dir'] == 'desc' ? 'DESC' : 'ASC';\n"
 "$result = $conn->query(\"SELECT * FROM users ORDER BY name $dir\");\n"},

/* ---- Group H: escaping and where the value lands ---- */
{"H1", "escaped, inside quotes", 0,
 "$n = $conn->real_escape_string($_GET['name']);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE name = '$n'\");\n"},
{"H2", "escaped, then unescaped", 1,
 "$n = stripslashes($conn->real_escape_string($_GET['name']));\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE name = '$n'\");\n"},
{"H3", "sprintf with %d", 0,
 "$sql = sprintf(\"SELECT * FROM users WHERE id = %d\", $_GET['id']);\n"
 "$result = $conn->query($sql);\n"},
{"H4", "sprintf with '%s', raw input", 1,
 "$sql = sprintf(\"SELECT * FROM users WHERE name = '%s'\", $_GET['name']);\n"
 "$result = $conn->query($sql);\n"},
{"H5", "HTML escaping, two fields", 1,
 "$a = htmlspecialchars($_GET['name'], ENT_QUOTES);\n"
 "$b = htmlspecialchars($_GET['nick'], ENT_QUOTES);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE name = '$a' AND nick = '$b'\");\n"},

/* ---- Group I: flows through functions and objects ---- */
{"I1", "input through a getter", 1,
 "class Request {\n"
 "  private $v;\n"
 "  public function __construct() { $this->v = $_POST['user']; }\n"
 "  public function get() { return $this->v; }\n"
 "}\n"
 "$r = new Request();\n"
 "$u = $r->get();\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE name = '$u'\");\n"},
{"I2", "helper that returns intval", 0,
 "function clean($x) { return intval($x); }\n"
 "$id = clean($_GET['id']);\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},
{"I3", "helper that returns raw input", 1,
 "function param($k) { return $_GET[$k]; }\n"
 "$id = param('id');\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},

/* ---- Group S: sources and conversions added to the model ---- */
{"S1", "numeric coercion", 0,
 "$id = $_GET['id'];\n"
 "$id += 0;\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE id = $id\");\n"},
{"S2", "input from a shell command", 1,
 "$name = `cat /tmp/name.txt`;\n"
 "$result = $conn->query(\"SELECT * FROM users WHERE name = '$name'\");\n"},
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
    static int verdict[NVERSIONS][sizeof(CASES) / sizeof(CASES[0])];
    Score sc[NVERSIONS], without[NABLATIONS];
    int i, v, nv = 0, ns = 0;

    for (v = 0; v < NVERSIONS; v++) sc[v] = score_config(a, VERSIONS[v], verdict[v]);
    for (v = 0; v < NABLATIONS; v++) without[v] = score_config(a, WITHOUT[v], NULL);
    for (i = 0; i < NCASES; i++) { if (CASES[i].vulnerable) nv++; else ns++; }

    printf("Benchmark: %d programs (%d vulnerable, %d safe)\n\n", NCASES, nv, ns);
    printf("%-4s %-30s %-11s", "ID", "Program", "Truth");
    for (v = 0; v < NVERSIONS; v++) printf(" %-7s", VERSIONS[v].name);
    printf("\n-----------------------------------------------------------------------------------------------\n");
    for (i = 0; i < NCASES; i++) {
        printf("%-4s %-30s %-11s", CASES[i].id, CASES[i].what,
               CASES[i].vulnerable ? "vulnerable" : "safe");
        for (v = 0; v < NVERSIONS; v++) {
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
    print_score("V4 +guard", sc[4]);
    print_score("V5 +context", sc[5]);
    printf("\nThe full checker with one refinement removed (ablation):\n");
    for (v = 0; v < NABLATIONS; v++) print_score(WITHOUT[v].name, without[v]);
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
    for (v = 0; v < NVERSIONS; v++)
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
           "       taintcheck [-v 0..5] [-q] [--taint-session] [--trust-escape] file.php ...\n"
           "         -q               print only the summary line of each file\n"
           "         --ablation       also print the V5-minus-one-refinement counts\n"
           "         --taint-session  treat $_SESSION as attacker controlled\n"
           "         --trust-escape   trust escaping everywhere (unsound; V2 to V4)\n");
}

int main(int argc, char **argv)
{
    Analysis *a = calloc(1, sizeof(Analysis));
    int version = NVERSIONS - 1, trust_escape = 0, taint_session = 0, quiet = 0, ablation = 0;
    int files = 0, total = 0, i, v;

    if (!a) { fprintf(stderr, "out of memory\n"); return 2; }

    for (i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) { usage(); return 0; }
        else if (strcmp(argv[i], "--show") == 0 && i + 1 < argc) { show_case(a, argv[++i]); return 0; }
        else if (strcmp(argv[i], "--trust-escape") == 0) trust_escape = 1;
        else if (strcmp(argv[i], "--taint-session") == 0) taint_session = 1;
        else if (strcmp(argv[i], "--ablation") == 0) ablation = 1;
        else if (strcmp(argv[i], "-q") == 0) quiet = 1;
        else if (strcmp(argv[i], "-v") == 0 && i + 1 < argc) {
            version = atoi(argv[++i]);
            if (version < 0 || version >= NVERSIONS) { usage(); return 2; }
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
        cfg.taint_session = taint_session;
        n = analyse(a, src, cfg, argv[i], !quiet);
        total += n;
        printf("%s: %d alarm%s with %s (", argv[i], n, n == 1 ? "" : "s", cfg.name);
        for (v = 0; v < NVERSIONS; v++) {
            Config c = VERSIONS[v];
            c.trust_escape = trust_escape;
            c.taint_session = taint_session;
            printf("%s%s=%d", v ? ", " : "", c.name, analyse(a, src, c, argv[i], 0));
        }
        if (ablation)
            for (v = 0; v < NABLATIONS; v++) {
                Config c = WITHOUT[v];
                static const char *TAG[NABLATIONS] = {"noSink", "noSan", "noFlow", "noGuard", "noCtx"};
                c.trust_escape = trust_escape;
                c.taint_session = taint_session;
                printf(", %s=%d", TAG[v], analyse(a, src, c, argv[i], 0));
            }
        printf(")\n");
        free(src);
    }
    free(a);
    return total > 0 ? 1 : 0;
}
