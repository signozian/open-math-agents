#!/bin/sh
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$src"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 ledger.py
python3 countdown.py > "$tmp/countdown.csv"
cmp countdown.csv "$tmp/countdown.csv"
printf '%s\n' 'All finite tests passed. The table uses illustrative cell lengths only.'
