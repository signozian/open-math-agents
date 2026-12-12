#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 finite.py
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror height.cpp -o "$tmp/height"
"$tmp/height" 31 >"$tmp/tails.csv"
cmp tails.csv "$tmp/tails.csv"
python3 direct.py
printf '%s\n' 'All finite tests passed. The asymptotic arguments are in the paper.'
