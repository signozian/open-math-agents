#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 exact.py
python3 local.py
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror runs.cpp -o "$tmp/runs"
"$tmp/runs" >"$tmp/runs.txt"
cmp "$tmp/runs.txt" runs.txt
cat "$tmp/runs.txt"
printf '%s\n' 'All finite checks passed.'
