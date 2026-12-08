#!/bin/bash
# Run a taintcheck binary on every PHP file of the five real applications.
# usage: run_apps.sh <binary> <tag> [taintcheck flags]      (run from the repository root)
BIN=$(realpath "$1"); TAG=$2; shift 2
for app in dvwa seedlabs heldout/sqli-labs heldout/Vulnerable-Web-Application heldout/xvwa; do
  name=$(basename "$app")
  dir="datasets/$app"
  [ "$name" = seedlabs ] && dir="datasets/seedlabs/category-web/Web_SQL_Injection/Labsetup"
  find "$dir" -name "*.php" -print0 | sort -z | xargs -0 -n 50 timeout 120 "$BIN" -q "$@" 2> "eval/results/apps_${TAG}_$name.err" | grep -E "alarms? with" > "eval/results/apps_${TAG}_$name.txt"
  echo "$name: $(wc -l < eval/results/apps_${TAG}_$name.txt) files analysed, $(wc -l < eval/results/apps_${TAG}_$name.err) error lines"
  [ -s "eval/results/apps_${TAG}_$name.err" ] || rm -f "eval/results/apps_${TAG}_$name.err"
done
