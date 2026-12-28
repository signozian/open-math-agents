#!/bin/sh
# Reproduce the streams from the original primes and check them independently.
set -eu
cd "$(dirname -- "$0")"
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT HUP INT TERM
cxx="${CXX:-c++}"
python="${PYTHON:-python3}"
set -- -std=c++17 -O3 -Wall -Wextra
if [ -n "${GMP_PREFIX:-}" ]; then
    set -- "$@" -isystem "$GMP_PREFIX/include" "-L$GMP_PREFIX/lib"
fi
for src in backward quotients continuants scan direct_return; do
    "$cxx" "$@" "$src.cpp" -lgmpxx -lgmp -o "$d/$src"
done
# The small case exercises both normalizations and negative controls.
"$d/backward" 20 34140329 "$d/small.W"
if "$d/backward" 20 34140328 "$d/bad.W" 2>"$d/bad"; then
    echo 'Unexpected composite endpoint' >&2
    exit 1
fi
grep -q 'Composite endpoint' "$d/bad"
for f in test twice; do
    if [ "$f" = twice ]; then set -- --twice; else set --; fi
    "$d/quotients" 20 "$d/small.bin" "$@" >"$d/expect"
    "$d/continuants" 20 "$d/small.W" "$d/small.bin" "$@" >"$d/actual" 2>"$d/env"
    cmp "$d/expect" "$d/actual"
    "$python" - "$d/small.bin" "$d/alt" <<'PY'
from pathlib import Path
import sys
b=bytearray(Path(sys.argv[1]).read_bytes())
if b[0] not in (1,2):
    raise ValueError('Unexpected first quotient')
b[0]=3-b[0]
Path(sys.argv[2]).write_bytes(b)
PY
    if "$d/continuants" 20 "$d/small.W" "$d/alt" "$@" >"$d/log" 2>"$d/reject"; then
        echo 'A changed initial digit passed' >&2
        exit 1
    fi
    grep -q 'Rejected endpoint inequalities' "$d/reject"
done
echo 'Both small examples passed. The two altered quotients and the wrong prime were rejected.'
if [ "${DEMO_ONLY:-0}" = 1 ]; then exit 0; fi

"$d/backward" 31 104484808427 "$d/prefix" 2>"$d/back"
grep -q '^Primes counted 4294967552, high part 3$' "$d/back"
for f in first second; do
    if [ "$f" = second ]; then set -- --twice; pre=double-; else set --; pre=; fi
    "$d/quotients" 31 "$d/$f.bin" "$@" >"$d/$f.csv" 2>"$d/$f.log"
    cmp "${pre}quotients.csv" "$d/$f.csv"
    grep -q '^Count 4294967552 final prime 104484808427$' "$d/$f.log"
    "$d/continuants" 31 "$d/prefix" "$d/$f.bin" "$@" "--return=$d/$f.ret" \
        >"$d/check" 2>"$d/$f-verify.log"
    cmp "$d/$f.csv" "$d/check"
    sed '/^Certified/,$d' "$d/$f-verify.log" >"$d/count"
    cmp "${pre}envelope.csv" "$d/count"
    "$d/scan" "$d/$f.bin" >"$d/scan.csv"
    cmp "${pre}profile.csv" "$d/scan.csv"
    tail -n 3 "$d/$f-verify.log"
done
cmp "$d/first.ret" "$d/second.ret"
"$python" -B arithmetic.py "$d"
"$python" -B prefixprice.py "$d/first.bin" "$d/second.bin"
"$python" -B peak.py "$d/first.bin" "$d/second.bin"
"$d/direct_return" "$d/prefix" "$d/first.ret" >"$d/direct.txt"
cmp direct.txt "$d/direct.txt"
cat "$d/direct.txt"
echo 'Both full surveys and the separate return check passed.'
