"""Tally taintcheck results on the Stivalet CWE-89 suite.

usage: python tally.py <tag> [--by sanitizer|input|construction] [--list VERSION KIND]
Reads eval/results/<tag>_safe.txt and eval/results/<tag>_unsafe.txt (lines printed by taintcheck).
"""
import re, sys, os, collections

here = os.path.dirname(os.path.abspath(__file__))
tag = sys.argv[1]
by = sys.argv[sys.argv.index("--by") + 1] if "--by" in sys.argv else None
LINE = re.compile(r"^(.*?): \d+ alarms? with \S+ \((.*)\)$")


def parse(path):
    rows = []
    for line in open(path, encoding="utf-8", errors="replace"):
        m = LINE.match(line.strip())
        if not m:
            continue
        name = os.path.basename(m.group(1))
        vers = {k: int(v) > 0 for k, v in (p.split("=") for p in m.group(2).split(", "))}
        rows.append((name, vers))
    return rows


def parts(name):
    # CWE_89__<input>__<sanitizer>__<construction>.php
    p = name[:-4].split("__")
    return {"input": p[1], "sanitizer": p[2], "construction": p[3]}


safe = parse(os.path.join(here, "results", tag + "_safe.txt"))
unsafe = parse(os.path.join(here, "results", tag + "_unsafe.txt"))
versions = list(safe[0][1].keys())

print(f"{len(unsafe)} vulnerable, {len(safe)} safe")
print(f"{'ver':5} {'true':>6} {'missed':>7} {'false':>7} {'FA rate':>8} {'miss rate':>9} {'precision':>9}")
for v in versions:
    ta = sum(r[1][v] for r in unsafe)
    fa = sum(r[1][v] for r in safe)
    prec = 100.0 * ta / (ta + fa) if ta + fa else 0.0
    print(f"{v:5} {ta:6d} {len(unsafe)-ta:7d} {fa:7d} {100.0*fa/len(safe):7.1f}% "
          f"{100.0*(len(unsafe)-ta)/len(unsafe):8.1f}% {prec:8.1f}%")

if by:
    groups = collections.defaultdict(lambda: {"safe": 0, "unsafe": 0,
                                              **{("fa", v): 0 for v in versions},
                                              **{("miss", v): 0 for v in versions}})
    for name, vers in safe:
        g = groups[parts(name)[by]]
        g["safe"] += 1
        for v in versions:
            g[("fa", v)] += vers[v]
    for name, vers in unsafe:
        g = groups[parts(name)[by]]
        g["unsafe"] += 1
        for v in versions:
            g[("miss", v)] += not vers[v]
    print()
    print(f"{by:58} {'safe':>5} {'vuln':>5}  " + " ".join(f"FA.{v:3}" for v in versions)
          + "  " + " ".join(f"MS.{v:3}" for v in versions))
    for k in sorted(groups):
        g = groups[k]
        print(f"{k:58} {g['safe']:5d} {g['unsafe']:5d}  "
              + " ".join(f"{g[('fa', v)]:6d}" for v in versions) + "  "
              + " ".join(f"{g[('miss', v)]:6d}" for v in versions))

if "--list" in sys.argv:
    i = sys.argv.index("--list")
    v, kind = sys.argv[i + 1], sys.argv[i + 2]
    rows = [n for n, vers in (safe if kind == "fa" else unsafe) if vers[v] == (kind == "fa")]
    for n in rows:
        print(n)
