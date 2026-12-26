#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
python3 -B calibration.py
python3 -B weights.py
python3 -B strips.py
python3 -B verify.py
printf 'All finite tests passed.\n'
