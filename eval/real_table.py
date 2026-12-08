"""File-level results on the five real applications.

usage: python real_table.py [--list]
Reads eval/results/apps_<tag>_<app>.txt written by run_apps.sh (tags: default, session).

Only files that call the database are scored. Each is labelled by hand:
  V  directly vulnerable: request data reaches a query unprotected
  S  second order: a value stored in the session reaches a query unprotected
  N  not vulnerable to SQL injection as written
The labels follow each application's documented design and a reading of the
code. Everything not listed under V or S is N.
"""
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
DB = re.compile(r"mysqli?_(multi_|real_|unbuffered_)?query|->(query|prepare|exec|multi_query)\s*\(|pg_query|mysqli_prepare")
LINE = re.compile(r"^(.*?): \d+ alarms? with \S+ \((.*)\)$")

APPS = {
    # name: (directory, development or held-out, V patterns, S patterns)
    "DVWA": ("datasets/dvwa", "dev", [
        r"vulnerabilities/sqli/source/(low|medium)\.php$",
        r"vulnerabilities/sqli_blind/source/(low|medium|high)\.php$",
        r"vulnerabilities/brute/source/low\.php$",
        r"vulnerabilities/authbypass/change_user_details\.php$",
        r"vulnerabilities/bac/source/(low|medium)\.php$",      # X-Forwarded-For into INSERT
    ], [r"vulnerabilities/sqli/source/high\.php$"]),
    "SEED lab": ("datasets/seedlabs/category-web/Web_SQL_Injection/Labsetup", "dev", [
        r"Code/unsafe_home\.php$", r"Code/unsafe_edit_backend\.php$", r"Code/defense/unsafe\.php$",
    ], [r"Code/unsafe_edit_frontend\.php$"]),
    "sqli-labs": ("datasets/heldout/sqli-labs", "held-out", [
        r"Less-[0-9a]+/index\.php$", r"Less-(29|30|31|42|43|44|45)/login\.php$",
    ], [r"Less-(24|40|42|43|44|45)/pass_change\.php$"]),
    "OWASP VWA": ("datasets/heldout/Vulnerable-Web-Application", "held-out", [
        r"SQL/sql[12346]\.php$",       # sql5.php puts '$number' in single quotes: a constant query
    ], []),
    "XVWA": ("datasets/heldout/xvwa", "held-out", [
        r"vulnerabilities/sqli(_blind)?/home\.php$",
    ], []),
}
TAGS = {"DVWA": "dvwa", "SEED lab": "seedlabs", "sqli-labs": "sqli-labs",
        "OWASP VWA": "Vulnerable-Web-Application", "XVWA": "xvwa"}


def load(tag, app):
    d = {}
    path = os.path.join(HERE, "results", f"apps_{tag}_{TAGS[app]}.txt")
    for line in open(path, encoding="utf-8", errors="replace"):
        m = LINE.match(line.strip())
        if m:
            d[m.group(1).replace("\\", "/")] = {k: int(v) for k, v in
                                                (kv.split("=") for kv in m.group(2).split(", "))}
    return d


def db_files(app):
    directory, _, vpat, spat = APPS[app]
    out = []
    for dp, _, fs in os.walk(os.path.join(ROOT, directory)):
        for f in fs:
            if not f.endswith(".php"):
                continue
            full = os.path.join(dp, f)
            if not DB.search(open(full, encoding="utf-8", errors="replace").read()):
                continue
            rel = os.path.relpath(full, ROOT).replace("\\", "/")
            lab = "N"
            if any(re.search(p, rel) for p in vpat): lab = "V"
            if any(re.search(p, rel) for p in spat): lab = "S"
            out.append((rel, lab))
    return sorted(out)


def score(app, tag, version):
    res = load(tag, app)
    c = {"TP": 0, "FN": 0, "FP": 0, "TN": 0, "S_hit": 0, "S_miss": 0}
    detail = []
    for rel, lab in db_files(app):
        alarm = res[rel][version] > 0
        if lab == "V":
            c["TP" if alarm else "FN"] += 1
        elif lab == "S":
            c["S_hit" if alarm else "S_miss"] += 1
        else:
            c["FP" if alarm else "TN"] += 1
        if (lab == "V" and not alarm) or (lab == "N" and alarm) or lab == "S":
            detail.append(f"      {lab} {'alarm ' if alarm else 'silent'} {rel.split('/', 2)[-1]}")
    return c, detail


def main():
    show = "--list" in sys.argv
    configs = [("default", f"V{i}", f"V{i}") for i in range(6)] + [("session", "V5", "V5 --taint-session")]
    total = {name: {"TP": 0, "FN": 0, "FP": 0, "TN": 0, "S_hit": 0, "S_miss": 0} for _, _, name in configs}
    for app in APPS:
        files = db_files(app)
        nv = sum(l == "V" for _, l in files); ns = sum(l == "S" for _, l in files)
        print(f"\n{app} ({APPS[app][1]}): {len(files)} files call the database: "
              f"{nv} vulnerable, {ns} second-order, {len(files) - nv - ns} not vulnerable")
        print(f"  {'checker':18} {'found':>6} {'missed':>7} {'false':>6} {'2nd-order found':>16}")
        for tag, ver, name in configs:
            c, detail = score(app, tag, ver)
            for k in c: total[name][k] += c[k]
            print(f"  {name:18} {c['TP']:6d} {c['FN']:7d} {c['FP']:6d} {c['S_hit']:10d} of {ns}")
            if show and (tag, ver) in (("default", "V5"), ("session", "V5")):
                print("\n".join(detail))
    print("\nAll five applications")
    print(f"  {'checker':18} {'found':>6} {'missed':>7} {'false':>6} {'FA rate':>8} {'2nd-order found':>16}")
    for _, _, name in configs:
        c = total[name]
        print(f"  {name:18} {c['TP']:6d} {c['FN']:7d} {c['FP']:6d} {100.0 * c['FP'] / (c['FP'] + c['TN']):7.1f}% "
              f"{c['S_hit']:10d} of {c['S_hit'] + c['S_miss']}")


main()
