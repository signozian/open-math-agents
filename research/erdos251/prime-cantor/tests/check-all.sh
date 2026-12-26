#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
python3 model.py
python3 verify.py
printf 'All finite tests passed.\n'
