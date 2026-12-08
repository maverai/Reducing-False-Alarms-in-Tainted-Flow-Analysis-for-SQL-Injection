#!/bin/bash
# Run a taintcheck binary on the Stivalet CWE-89 suite (9,552 labelled files).
# usage: run_suite.sh <binary> <tag> [extra taintcheck flags]     (run from the repository root)
BIN=$(realpath "$1"); TAG=$2; shift 2
OUT=$(realpath eval/results)
cd datasets/stivalet/Injection/CWE_89 || exit 1
for d in safe unsafe; do
  find $d -name "*.php" -print0 | sort -z | xargs -0 "$BIN" -q "$@" | grep -E "alarms? with" > "$OUT/${TAG}_$d.txt"
  wc -l < "$OUT/${TAG}_$d.txt"
done
