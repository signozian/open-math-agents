#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 clock.py
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror stream.cpp -o "$tmp/scan"
"$tmp/scan" 28 "$tmp/one-gap.csv" "$tmp/score-counts.txt"
cmp one-gap.csv "$tmp/one-gap.csv"
cmp score-counts.txt "$tmp/score-counts.txt"
python3 scores.py >"$tmp/scores.csv"
cmp scores.csv "$tmp/scores.csv"
python3 direct.py --through 18
printf '%s\n' 'All finite tables reproduced. The last band ends at rank 2^29.'
