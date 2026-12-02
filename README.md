# Reducing False Alarms in Tainted-Flow Analysis for SQL Injection

A small static analyzer that finds SQL injection in PHP code, and a measurement of how much three targeted refinements reduce its false alarms.

The whole project is one C file, `taintcheck.c`. It contains the analysis, 24 test programs with known answers, and the experiment that prints the result tables. It has no dependencies beyond a C compiler.

Final project for CPSC 532 (Software Security).

## The problem

Tainted-flow analysis treats user input as *tainted* and the SQL query string as a place that must be *untainted*, then reports any flow from one to the other. The basic, flow-insensitive version of this analysis is noisy. It raises alarms on code that is already safe:

- code that uses **prepared statements**, where user input travels as data and never as SQL code
- code that **validates** its input first, for example with `intval`
- code where a tainted variable is **overwritten** with a constant before the query

A tool that flags correctly fixed code gets ignored, and then its real alarms are ignored too.

## The approach

The checker builds a constraint graph, following the textbook formulation of tainted-flow analysis:

- two qualifiers, `untainted < tainted`
- one node per variable
- an assignment `$x = $y` adds the constraint `q_y <= q_x`, stored as an edge `y -> x`
- an alarm is a path in the graph from a tainted source to a sink

Four versions share the same solver and differ only in which constraints they generate:

| Version | Adds | Effect |
|---|---|---|
| **V0** | Baseline | Flow insensitive. Every argument of a database call is a sink. |
| **V1** | Sink awareness | Only the SQL string of `query()` and `prepare()` is a sink. Values passed to `bind_param()` are data. |
| **V2** | Sanitizer awareness | Results of trusted validators (`intval`, `(int)` casts, hashes) are untainted. |
| **V3** | Flow sensitivity | Each assignment gets its own node, as in SSA form, so an overwritten variable is no longer tainted. |

Escaping functions such as `real_escape_string` are deliberately **not** trusted by default, because escaping does not protect a value placed in an unquoted position. The `--trust-escape` flag turns that trust on and demonstrates the missed bug it causes.

## Build and run

```sh
gcc -O2 -Wall -o taintcheck taintcheck.c
```

```sh
./taintcheck                        # run the built-in test programs with all versions
./taintcheck --show F1              # print one test program and its alarms
./taintcheck login.php              # check a PHP file (V3 by default)
./taintcheck -v 0 login.php         # check with a chosen version, 0 to 3
./taintcheck --trust-escape f.php   # also trust escaping functions
```

When checking a file, each alarm comes with the flow that caused it:

```
login.php:10: ALARM [V3] tainted data reaches query()
    flow: user input -> $id (line 9) -> query() (line 10)
```

The exit code is 1 if any alarm was raised, so the checker can be used in a script.

## Results

Run on the 24 built-in test programs (12 vulnerable, 12 safe):

| Version | True alarms | False alarms | Missed errors | False alarm rate |
|---|---|---|---|---|
| V0 baseline | 12 | 12 | 0 | 100.0% |
| V1 + sink awareness | 12 | 7 | 0 | 58.3% |
| V2 + sanitizer awareness | 12 | 4 | 0 | 33.3% |
| V3 + flow sensitivity | 12 | 2 | 0 | 16.7% |

Each refinement on its own:

| Refinement alone | False alarms | False alarm rate |
|---|---|---|
| Sink awareness | 7 | 58.3% |
| Sanitizer awareness | 9 | 75.0% |
| Flow sensitivity | 10 | 83.3% |

What the numbers show:

- False alarms fall from 12 to 2, and no real bug is lost at any step.
- Sink awareness removes the most false alarms on its own.
- All versions take about 3 microseconds per program, so the extra precision has no measurable cost at this size.
- The two false alarms that remain are an allowlist check and an infeasible path. Both need path sensitivity, which this checker does not have.

## Test programs

No external dataset is used. The 24 programs are built into `taintcheck.c`, each labelled vulnerable or safe from its known pattern.

| Group | Contents | Count |
|---|---|---|
| A | Vulnerable: raw input in the query (concatenation, interpolation, `sprintf`, `.=`) | 4 |
| B | Safe: prepared statements (mysqli object, mysqli functions, PDO) | 3 |
| C | Safe: validated input (`intval`, `(int)` cast, hashed password, allowlist check) | 4 |
| D | Safe: tainted variable overwritten before the query | 2 |
| E | Vulnerable, harder to see (weak blacklist, escaping, tainted `prepare()`, partial fix, branch, loop) | 6 |
| P | Safe only because a path is infeasible | 1 |
| F | Login and profile-edit pages modelled on the SEED SQL injection lab, unsafe and prepared versions | 4 |

## Limitations

- **The test set is small.** The safe programs were chosen to cover the three false-alarm patterns, so the baseline's 100% false alarm rate is by construction. The results show what each refinement fixes, not how often these patterns occur in real code.
- **Labels come from each program's known pattern.** They are not confirmed by running attacks against a live database.
- **No path or context sensitivity.** Infeasible paths still cause false alarms.
- **User functions are not followed.** A call returns the taint of its arguments.
- **Session data and query results count as untainted,** so second-order injection is missed.
- **Trusted sanitizers are assumed correct.** A wrong entry in the trusted list becomes a missed error.
- **The parser covers common PHP only.** Heredoc strings, the `if: ... endif;` syntax and variable variables are not handled.

## Possible extensions

- Context sensitivity with labelled call and return edges
- Path conditions for simple guards such as allowlist checks
- Other sinks with the same analysis: OS commands, format strings
- Evaluation on open-source web applications, with a comparison against existing tools

## Background

- U. Shankar, K. Talwar, J. S. Foster, D. Wagner, "Detecting format string vulnerabilities with type qualifiers," USENIX Security Symposium, 2001.
- V. B. Livshits and M. S. Lam, "Finding security vulnerabilities in Java applications with static analysis," USENIX Security Symposium, 2005.
- B. Chess and J. West, *Secure Programming with Static Analysis*, Addison-Wesley, 2007.
- W. Du, SEED Labs, SQL Injection Attack Lab, seedsecuritylabs.org.
