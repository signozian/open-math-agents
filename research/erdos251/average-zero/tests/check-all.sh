#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
"${PYTHON:-python3}" -B verify.py
"${PYTHON:-python3}" -B local_independent.py
