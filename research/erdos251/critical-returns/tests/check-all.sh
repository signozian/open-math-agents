#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
for name in critical envelopes farey jump_digits precision probe transition; do
    "${PYTHON:-python3}" -B "$name.py"
done
echo 'All critical-return checks passed.'
