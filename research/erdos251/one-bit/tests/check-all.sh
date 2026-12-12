#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror stream.cpp -o "$tmp/stream"
"$tmp/stream" 28 >"$tmp/samples.csv"
cmp samples.csv "$tmp/samples.csv"
python3 compare.py >"$tmp/differences.csv"
cmp differences.csv "$tmp/differences.csv"
python3 direct.py
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror prefix.cpp -o "$tmp/prefix"
"$tmp/prefix" "$tmp/samples.csv" >"$tmp/prefix.csv"
cmp prefix.csv "$tmp/prefix.csv"
python3 check_prefix.py
printf '%s\n' 'All finite tests passed. No finite band proves the cofinal condition.'
