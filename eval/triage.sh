#!/bin/bash
# Print the alarms (with flows) for the given files, with and without --taint-session.
# usage: triage.sh <binary> file...
BIN=$(realpath "$1"); shift
for f in "$@"; do
  echo "### $f"
  "$BIN" --taint-session "$f" | grep -v '^$' | cut -c1-360
  echo "    without --taint-session: $("$BIN" -q "$f" | sed 's/.* with //')"
done
