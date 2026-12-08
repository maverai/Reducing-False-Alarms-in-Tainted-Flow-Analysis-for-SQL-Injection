#!/bin/bash
# Reproduce every experiment. Run from the repository root inside Linux or WSL,
# after eval/fetch_datasets.sh has downloaded the test material.
set -e
mkdir -p eval/bin eval/results
gcc -O2 -Wall -o eval/bin/taintcheck src/taintcheck.c

echo "== built-in benchmark"
eval/bin/taintcheck > eval/results/benchmark_output.txt
tail -n 14 eval/results/benchmark_output.txt

echo "== external suite (safe files, unsafe files)"
bash eval/run_suite.sh eval/bin/taintcheck suite --ablation --taint-session

echo "== real applications, default model"
bash eval/run_apps.sh eval/bin/taintcheck default

echo "== real applications, session data tainted"
bash eval/run_apps.sh eval/bin/taintcheck session --taint-session

echo "== regression tests"
bash eval/run_tests.sh

echo
echo "Tables: python3 eval/tally.py suite    and    python3 eval/real_table.py"
