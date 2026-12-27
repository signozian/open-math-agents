#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
"${PYTHON:-python3}" gaps.py
"${PYTHON:-python3}" check_words.py
"${PYTHON:-python3}" witness.py
"${PYTHON:-python3}" prefix.py
echo 'Small checks passed. Run check-range.sh for the full integer survey.'
