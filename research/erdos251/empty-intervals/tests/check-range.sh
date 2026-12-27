#!/bin/sh
# Regenerates the large arithmetic survey. All intermediate data,
# including the binary stream of coefficients, stay in a scratch folder.
set -eu
cd "$(dirname -- "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
cxx=${CXX:-c++}
set -- -std=c++17 -Wall -Wextra -O3
if [ -n "${GMP_PREFIX:-}" ]; then
    set -- "$@" -isystem "$GMP_PREFIX/include" "-L$GMP_PREFIX/lib"
fi
"$cxx" "$@" generate.cpp -lgmpxx -lgmp -o "$d/generate"
"$cxx" "$@" verify.cpp -lgmp -o "$d/verify"
"$d/generate" 22 "$d/coeff.bin" > "$d/producer.csv"
cmp range.csv "$d/producer.csv"
"${PYTHON:-python3}" replay.py "$d/coeff.bin"
"$d/verify" 22 "$d/coeff.bin" > "$d/verifier.csv"
cmp range.csv "$d/verifier.csv"
"${PYTHON:-python3}" - "$d/changed.bin" <<'PY'
from pathlib import Path
import sys
Path(sys.argv[1]).write_bytes((1).to_bytes(358, 'little'))
PY
if "$d/verify" 4 "$d/changed.bin" > "$d/control.log" 2>&1; then
    echo "Unexpected success with a changed first multiplier" >&2
    exit 1
fi
grep -q 'Rejected row 48' "$d/control.log"
tail -1 "$d/verifier.csv"
echo 'All 57 integer bounds reproduced. The changed multiplier was rejected.'
