#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra prime.cpp -o "$work/scan"
"$work/scan" > "$work/prime.csv"
cmp prime.csv "$work/prime.csv"
printf '%s\n' 'All prime-modulus records reproduced.'
