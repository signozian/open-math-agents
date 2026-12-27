#!/bin/sh
# Full regeneration. Set GMP_PREFIX if the C++ compiler requires
# explicit search paths. This script writes only a temporary directory.
set -eu
cd "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
cxx=${CXX:-c++}
set -- -O3 -std=c++17 -Wall -Wextra
if [ -n "${GMP_PREFIX:-}" ]; then
    set -- "$@" -isystem "$GMP_PREFIX/include" "-L$GMP_PREFIX/lib"
fi
"$cxx" "$@" cover.cpp -lgmpxx -lgmp -o "$work/make"
"$cxx" -O3 -std=c++17 -Wall -Wextra check_cover.cpp -o "$work/read"
"$work/make" 262144 "$work/data.bin" > "$work/first.csv"
cmp cover.csv "$work/first.csv"
"${PYTHON:-python3}" test_survey.py "$work/data.bin"
"$work/read" 262144 "$work/data.bin" > "$work/second.csv"
cmp cover.csv "$work/second.csv"
"${PYTHON:-python3}" - "$work/changed.bin" <<'PY'
import sys
from pathlib import Path
Path(sys.argv[1]).write_bytes((1).to_bytes(912, 'little'))
PY
if "$work/read" 1 "$work/changed.bin" >"$work/negative.log" 2>&1; then
    echo "The negative control was accepted" >&2
    exit 1
fi
grep -q 'Failed at block 1' "$work/negative.log"
tail -1 "$work/second.csv"
echo "Both surveys agree. The changed multiplier was rejected."
