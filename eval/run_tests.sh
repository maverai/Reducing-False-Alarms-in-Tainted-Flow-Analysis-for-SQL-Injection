#!/bin/bash
# Small regression tests for corner cases. Expected verdict at V5 is in the file name comment.
BIN=eval/bin/taintcheck
for f in eval/tests/*.php; do
  printf "%-32s %s   | %s\n" "$(basename $f)" "$($BIN -q $f | sed 's/.* with //')" "$(sed -n 2p $f | cut -c4-60)"
done
echo "E2 with --trust-escape at V4: $($BIN -q -v 4 --trust-escape eval/tests/t3_trust_escape_e2.php | sed 's/.* with //')"
