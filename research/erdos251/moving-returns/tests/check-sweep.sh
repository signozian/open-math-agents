#!/bin/sh
# Full reproduction uses both directions. Pass --small for scalar controls.
set -eu
cd "$(dirname -- "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx="${CXX:-c++}"
python="${PYTHON:-python3}"
mode=${1:-full}
file="$tmp/input"
if [ "$mode" = "--word" ]; then file=${2:?pass an existing prefix file}; fi
set -- -std=c++17 -O3 -Wall -Wextra
if [ -n "${GMP_PREFIX:-}" ]; then
    set -- "$@" -isystem "$GMP_PREFIX/include" "-L$GMP_PREFIX/lib"
fi
for name in frontier reversed; do
    "$cxx" "$@" "$name.cpp" -lgmpxx -lgmp -o "$tmp/$name"
done
case "$mode" in
    --small) "$python" -B check-counts.py "$tmp"; exit 0 ;;
    --word) test -f "$file" ;;
    full)
        "$cxx" "$@" ../../principal-quotients/tests/backward.cpp -o "$tmp/backward"
        "$tmp/backward" 31 104484808427 "$file" 2>"$tmp/log"
        grep -q '^Primes counted 4294967552, high part 3$' "$tmp/log"
        ;;
    *) echo 'Expected --small, no arguments, or --word FILE' >&2; exit 2 ;;
esac
"$python" - "$file" <<'PY'
import hashlib, sys
from pathlib import Path
word = Path(sys.argv[1])
assert word.stat().st_size == 536870944
digest = hashlib.sha256()
with word.open('rb') as f:
    for block in iter(lambda: f.read(1 << 20), b''):
        digest.update(block)
assert digest.hexdigest() == '2684c78da8cf7d2892c14a2fde5ca492a62e259f1134a75b13e9da37da10272d'
PY
"$python" -B check-counts.py "$tmp" "$file"
"$tmp/frontier" "$file" 32 16 32 >"$tmp/optimum.csv"
cmp optimum.csv "$tmp/optimum.csv"
"$tmp/reversed" "$file" 32 16 32 >"$tmp/reverse.csv"
cmp reverse.csv "$tmp/reverse.csv"
test "$(tail -1 optimum.csv | cut -d, -f1-5)" = "$(tail -1 reverse.csv | cut -d, -f1-5)"
echo 'Both full passes agree at the final rank.'
