#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
python="${PYTHON:-python3}"
"$python" -c 'import sys; sys.exit(0 if __debug__ else "Python assertions must be enabled.")'
"$python" -B moves.py
"$python" -B segments.py
"$python" -B check-separation.py
"$python" -B build_routes.py
./check-sweep.sh --small
echo 'All moving-return checks passed.'
