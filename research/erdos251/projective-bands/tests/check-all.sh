#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
"${PYTHON:-python3}" -B margins.py
"${PYTHON:-python3}" -B least.py
"${PYTHON:-python3}" -B rows.py
"${PYTHON:-python3}" -B check_positive.py
echo 'All small arithmetic tests passed.'
