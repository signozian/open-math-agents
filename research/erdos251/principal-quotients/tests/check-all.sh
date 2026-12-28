#!/bin/sh
# Standard library only. Keep assertions enabled.
set -eu
cd "$(dirname -- "$0")"
for program in build_word build_prefix build_panels arithmetic prefixprice peak witness maximum rotation oscillation; do
    "${PYTHON:-python3}" -B "$program.py"
done
echo 'All small arithmetic checks passed.'
