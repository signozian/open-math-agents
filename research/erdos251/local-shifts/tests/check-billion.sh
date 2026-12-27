#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
temp=$(mktemp -d)
trap 'rm -rf "$temp"' EXIT
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra billion.cpp -o "$temp/reverse"
"${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra forward.cpp -o "$temp/forward"
"$temp/reverse" >"$temp/reverse.csv"
cmp billion.csv "$temp/reverse.csv"
first=$(tail -n 1 "$temp/reverse.csv" | cut -d, -f3)
anchor=$(sed -n '2p' "$temp/reverse.csv" | cut -d, -f7)
"$temp/forward" "$first" "$anchor" >"$temp/forward.csv"
cmp billion.csv "$temp/forward.csv"
printf 'Both full sieves reproduced all 1,000,000,000 comparisons.\n'
