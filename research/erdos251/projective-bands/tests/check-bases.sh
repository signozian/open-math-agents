#!/bin/sh
# Full witness stream and independent integer bounds at every index.
set -eu
cd "$(dirname -- "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
cxx=${CXX:-c++}
set -- -std=c++17 -Wall -Wextra -O3
if [ -n "${GMP_PREFIX:-}" ]; then
    set -- "$@" -isystem "$GMP_PREFIX/include" "-L$GMP_PREFIX/lib"
fi
for src in bases verify_bases arcs; do
    "$cxx" "$@" "$src.cpp" -lgmpxx -lgmp -o "$d/$src"
done
"$d/arcs" > "$d/arcs.csv"
cmp arcs.csv "$d/arcs.csv"
"$d/bases" 24 "$d/stream" > "$d/bases.csv"
cmp bases.csv "$d/bases.csv"
"${PYTHON:-python3}" -B small.py "$d/stream"
"$d/verify_bases" 24 "$d/stream" > "$d/independent.csv"
cmp bases.csv "$d/independent.csv"
"${PYTHON:-python3}" -B margins.py
"${PYTHON:-python3}" - "$d/stream" "$d/zero" <<'PY'
import hashlib
from pathlib import Path
import sys
h = hashlib.sha256()
size = 0
with Path(sys.argv[1]).open('rb') as f:
    while True:
        buf = f.read(1048576)
        if not buf:
            break
        size += len(buf)
        h.update(buf)
print(size, 'bytes, SHA-256', h.hexdigest())
Path(sys.argv[2]).write_bytes(bytes(4))
PY
if "$d/verify_bases" 6 "$d/zero" > "$d/negative" 2>&1; then
    echo 'Unexpected acceptance of the zero matrix' >&2
    exit 1
fi
grep -q 'Rejected at step 1: nonunimodular matrix' "$d/negative"
tail -1 "$d/independent.csv"
echo 'Every basis passed. The zero matrix was rejected.'
"$d/bases" 24 "$d/least.bin" --least > "$d/first.csv"
cmp least.csv "$d/first.csv"
"$d/verify_bases" 24 "$d/least.bin" --least "$d/limits.csv" > "$d/second.csv"
cmp limits.csv "$d/limits.csv"
cmp least.csv "$d/second.csv"
tail -1 "$d/second.csv"
echo 'Both least-multiplier comparisons passed.'
