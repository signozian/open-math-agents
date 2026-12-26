"""Shared data and checks. Run with assertions enabled."""
import csv
import io
import sys
from pathlib import Path


def primes(n):
    values = []
    z = 2
    while len(values) < n:
        if all(z % d for d in values if d*d <= z):
            values.append(z)
        z += 1
    return values


def table(name, header, rows):
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(header.split())
    w.writerows(rows)
    p = Path(__file__).with_name(name)
    if sys.argv[1:] == ['--write']:
        p.write_text(out.getvalue())
    assert p.read_text() == out.getvalue(), name
