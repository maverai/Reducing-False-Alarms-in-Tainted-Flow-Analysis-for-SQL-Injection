# Reducing False Alarms in Tainted-Flow Analysis for SQL Injection

A small static analyzer that finds SQL injection in PHP code, and a measurement of how much five targeted refinements reduce its false alarms.

The analyzer, `taintcheck`, is a single C file with no dependencies beyond a C compiler. Each refinement sits behind its own switch, so its effect can be measured in isolation.

The checker builds a constraint graph, following the textbook formulation of tainted-flow analysis:

- two qualifiers, `untainted < tainted`
- an assignment `$x = $y` adds the constraint `q_y <= q_x`, stored as an edge `y -> x`
- an alarm is a path in the graph from a tainted source to a sink

Six versions share the same parser, solver and report. They differ only in which constraints and sinks they generate, and each version adds one refinement to the one before:

| Version | Adds | Effect |
|---|---|---|
| **V0** | Baseline | Flow insensitive. Every argument of every database call is a sink. |
| **V1** | Sink awareness | Only the SQL string of `query()` and `prepare()` is a sink. Values passed to `bind_param()` are data. |
| **V2** | Sanitizer awareness | Results of numeric conversions and hashes (`intval`, casts, arithmetic, `sprintf("%d")`, `md5`) are untainted. |
| **V3** | Flow sensitivity | Each assignment gets its own node, as in SSA form, with joins at branches. Loops stay flow insensitive. |
| **V4** | Guard awareness | A variable is clean on the branch where a validation test passed (`in_array`, anchored `preg_match`, `is_numeric`, `ctype_digit`). |
| **V5** | Context awareness | SQL-aware escaping is accepted only where the value lands inside a quoted literal. |

All versions share one model of the program: request data, file reads and shell output are sources, user-defined functions and methods are followed through summaries, and object properties are tracked by name.

Functions that only encode or strip quotes (`htmlspecialchars`, `str_replace`) are never trusted, because a trailing backslash can defeat them.

## Repository layout

```
src/
  taintcheck.c          the analyzer, with a built-in benchmark of 39 labelled programs
eval/
  fetch_datasets.sh     download the external test material into datasets/
  run_all.sh            build the analyzer and run every experiment
  run_suite.sh          run on the external test suite
  run_apps.sh           run on the five applications
  run_tests.sh          run the regression tests
  tally.py              result table for the external suite
  real_table.py         result table for the applications (holds the file labels)
  triage.sh             print the alarms and flows for chosen files
  tests/                six regression test files for corner cases
```

Three folders are created locally and are not part of the repository: `datasets/` (downloaded test material), `eval/bin/` (compiled analyzer) and `eval/results/` (output of the runs).

## Build and run

```sh
gcc -O2 -Wall -o taintcheck src/taintcheck.c
```

```sh
./taintcheck                          # run the built-in benchmark with all versions
./taintcheck --show F1                # print one benchmark program and its alarms
./taintcheck login.php                # check a PHP file with the full checker (V5)
./taintcheck -v 0 login.php           # check with a chosen version, 0 to 5
./taintcheck -q *.php                 # one summary line per file
./taintcheck --ablation -q *.php      # also run V5 with each refinement removed
./taintcheck --taint-session f.php    # treat $_SESSION as untrusted
./taintcheck --trust-escape f.php     # trust escaping by name in V2 to V4 (unsound, for comparison)
```

Each alarm comes with the flow that caused it, followed by a summary line for the file:

```
login.php:4: ALARM [V5] tainted data reaches query()
    flow: user input -> $id (line 3) -> query() (line 4)
login.php: 1 alarm with V5 (V0=1, V1=1, V2=1, V3=1, V4=1, V5=1)
```

## Reproducing the evaluation

The evaluation needs `gcc`, `git`, `bash` and Python 3, on Linux or WSL. Run everything from the repository root.

The **39 built-in benchmark programs** are compiled into `src/taintcheck.c` and need no extra download — just build and run:

```sh
gcc -O2 -Wall -o taintcheck src/taintcheck.c
./taintcheck        # runs all 39 programs across V0–V5
```

The **external test material** is not stored here. Clone each dataset into `datasets/` before running the full evaluation:

```sh
mkdir -p datasets/heldout && cd datasets

# PHP Vulnerability Test Suite (CWE-89, SQL injection — 9,552 files, labelled by the authors)
git clone --depth 1 https://github.com/stivalet/PHP-Vulnerability-test-suite.git stivalet

# DVWA — 38 database-calling files
git clone --depth 1 https://github.com/digininja/DVWA.git dvwa

# SEED SQL injection lab — 4 database-calling files (sparse clone, lab only)
git clone --depth 1 --filter=blob:none --sparse https://github.com/seed-labs/seed-labs.git seedlabs
(cd seedlabs && git sparse-checkout set category-web/Web_SQL_Injection)

# held-out applications (downloaded after the checker was frozen)
cd heldout
git clone --depth 1 https://github.com/Audi-1/sqli-labs.git          # 84 files
git clone --depth 1 https://github.com/OWASP/Vulnerable-Web-Application.git  # 7 files
git clone --depth 1 https://github.com/s4n7h0/xvwa.git                # 12 files
```

These applications are deliberately vulnerable. The checker only reads them as text. Do not serve them from a web server on a machine you care about.

Then run the full evaluation:

```sh
bash eval/run_all.sh              # builds, runs everything, writes eval/results/
python3 eval/tally.py suite       # table for the external suite
python3 eval/real_table.py        # table for the applications
```

`tally.py` accepts `--by sanitizer`, `--by input` or `--by construction` to break the suite results down by cause. `real_table.py --list` names every file that is missed or falsely flagged.

### Test material

| Material | Size | Labels | Role |
|---|---|---|---|
| Built-in benchmark (in repo) | 39 programs (20 vulnerable, 19 safe) | ground-truth labels | development |
| [PHP Vulnerability Test Suite](https://github.com/stivalet/PHP-Vulnerability-test-suite), SQL injection part | 9,552 files | by the suite's authors | development |
| [DVWA](https://github.com/digininja/DVWA) | 38 database-calling files | ground-truth labels | development |
| [SEED SQL injection lab](https://github.com/seed-labs/seed-labs) | 4 database-calling files | ground-truth labels | development |
| [sqli-labs](https://github.com/Audi-1/sqli-labs) | 84 database-calling files | ground-truth labels | held out |
| [OWASP Vulnerable Web Application](https://github.com/OWASP/Vulnerable-Web-Application) | 7 database-calling files | ground-truth labels | held out |
| [XVWA](https://github.com/s4n7h0/xvwa) | 12 database-calling files | ground-truth labels | held out |

"Held out" means the application was downloaded and analysed only after the checker was frozen.

## Findings

Run output is not stored in this repository. The steps above regenerate all of it. In summary:

- **The refinements remove most false alarms.** The baseline flags nearly every safe file. The full checker flags about one in twenty, on all three kinds of test material.
- **V0 to V4 miss no vulnerable file** on any of the test material.
- **V5 trades a few misses for precision.** It misses the application files that switch the database connection to the GBK character set, which defeats escaping inside quotes. V5 assumes a character set in which escaping works and does not check it.
- **The refinements are not independent.** On the external suite, sanitizer awareness does little without flow sensitivity, because the code converts values in place (`$id = intval($id)`).
- **Which refinement matters depends on the code.** Conversions and guards dominate the suite. Prepared statements and escaping dominate the applications.
- **The suite has a labelling defect.** 96 files labelled unsafe overwrite their input with an undefined variable and never use it.

## Limitations

- The analysis works on one file at a time and does not follow `include`.
- Data read back from the database is treated as clean, so stored (second-order) injection through the database is missed. Session data is covered by `--taint-session`.
- Function summaries are context insensitive and object properties are flow insensitive.
- Sinks are recognised by name, so `query()` on a non-database object is reported.
- Heredoc strings and variable variables are not parsed.
- The labels for the five applications were assigned by reading the code and were not confirmed by running attacks.
- All test applications are teaching applications. The results do not predict behaviour on production code.

## Background

- U. Shankar, K. Talwar, J. S. Foster, D. Wagner, "Detecting format string vulnerabilities with type qualifiers," USENIX Security Symposium, 2001.
- V. B. Livshits and M. S. Lam, "Finding security vulnerabilities in Java applications with static analysis," USENIX Security Symposium, 2005.
- B. Stivalet and E. Fong, "Large scale generation of complex and faulty PHP test cases," IEEE ICST, 2016.
- B. Chess and J. West, *Secure Programming with Static Analysis*, Addison-Wesley, 2007.
- W. Du, SEED Labs, SQL Injection Attack Lab, seedsecuritylabs.org.
