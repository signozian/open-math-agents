#!/bin/sh
# Optional. The main verification does not rely on an exact rank.
set -eu
cd "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
"${CXX:-c++}" -std=c++17 -Wall -Wextra -O3 local-ranks.cpp -o "$work/count"
"$work/count" > "$work/check.csv"
cmp ranks.csv "$work/check.csv"
cat "$work/check.csv"
printf '%s\n' 'The independent rank offset check passed.'
