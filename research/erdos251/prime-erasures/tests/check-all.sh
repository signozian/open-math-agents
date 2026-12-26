#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
python3 -B verify.py
python3 -B pivots.py
printf 'All finite tests passed.\n'
