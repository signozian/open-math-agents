#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
python3 constants.py
python3 verify.py
printf 'All finite tests passed.
'
