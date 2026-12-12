#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 moments.py
python3 bands.py > "$tmp/bands.csv"
cmp bands.csv "$tmp/bands.csv"
printf '%s\n' 'All finite tests passed. No finite band proves an asymptotic estimate.'
