#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
python3 -B model.py
python3 -B tree.py
python3 -B verify.py
printf 'All finite tests passed.\n'
