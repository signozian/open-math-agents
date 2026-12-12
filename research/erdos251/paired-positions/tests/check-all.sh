#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 paired.py
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror branches.cpp -o "$tmp/branches"
"$tmp/branches" 26 >"$tmp/branches.csv"
cmp "$tmp/branches.csv" branches.csv
python3 audit.py
printf '%s\n' 'All finite tests passed. Neither count is an asymptotic estimate.'
