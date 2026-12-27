#!/bin/sh
set -eu
cd "$(dirname -- "$0")"
"${PYTHON:-python3}" chart.py
pdflatex -interaction=nonstopmode -halt-on-error main.tex >compile-1.log 2>&1
pdflatex -interaction=nonstopmode -halt-on-error main.tex >compile-2.log 2>&1
