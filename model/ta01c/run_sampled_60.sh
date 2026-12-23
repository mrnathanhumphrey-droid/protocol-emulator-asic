#!/usr/bin/env bash
# SPEC P1 band re-synthesis AT 60 MHz (recert-60 step 2). SCRIPT FILE, never
# `bash -lc`. Runs in THIS directory (the caller cds), one instance per arg:
#   bash run_sampled_60.sh uart_sampled_60_dj12
set -uo pipefail
IMITATOR="${IMITATOR:-/opt/ta/bin/imitator}"
cd "$(dirname "$0")"
M="$1"
rm -f "$M.res"
"$IMITATOR" "$M.imi" "$M.imiprop" > "$M.stdout" 2>&1
RC=$?
if [ "$RC" != 0 ] || [ ! -f "$M.res" ]; then
    echo "*** imitator rc=$RC, .res present: $([ -f "$M.res" ] && echo yes || echo no)"
    sed -n '1,40p' "$M.stdout"
    exit 1
fi
echo "=== $M: synthesized constraint ==="
sed -n '/BEGIN CONSTRAINT/,/END CONSTRAINT/p' "$M.res"
echo "=== soundness / termination / nature ==="
grep -E "Constraint soundness|Termination|Constraint nature" "$M.res"
