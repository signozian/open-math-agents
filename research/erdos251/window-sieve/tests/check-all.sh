#!/bin/sh
# The direct Python cross-checks rebuild their own prime sequences.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
for prog in check_local_model check_words check_ms check_packets check_pair check_matrix
do
    python3 "$prog.py"
done
cd windows
cxx=${CXX:-c++}
"$cxx" -std=c++20 -O3 -Wall -Wextra -Werror histogram.cpp -o "$tmp/stream"
"$tmp/stream" 27 "$tmp/forecast.txt" >"$tmp/histogram.txt" 2>"$tmp/forward.txt"
for table in histogram forward forecast
do
    cmp "$table.txt" "$tmp/$table.txt"
done
python3 short_check.py --last 20 >"$tmp/short_sieve.csv"
python3 score.py "$tmp/histogram.txt" >"$tmp/sums.csv"
python3 response.py --verify-through 20 >"$tmp/response.csv"
python3 forecast.py --verify-through 20 >"$tmp/forecast.csv"
python3 adaptive.py --last 20 >"$tmp/adaptive.csv"
for table in short_sieve sums response forecast adaptive
do
    cmp "$table.csv" "$tmp/$table.csv"
done
printf '%s\n' 'All finite tables reproduced, including 20 bands of the streaming sieve.'
