"""Verify positive hits by literal deletion, without searching for fractions."""
import csv
from pathlib import Path
from math import isqrt

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def true_primes():
    size = 1_600_000
    flags = bytearray(b'\x01')*size
    for p in range(2, isqrt(size)+1):
        if flags[p]:
            flags[p*p::p] = bytes(1+(size-p*p-1)//p)
    return [p for p in range(2,size) if flags[p]]


def fold(labels):
    z = 0
    for i in range(0, len(labels), 256):
        v = 0
        data = labels[i:i+256]
        for p in data:
            v = 2*v + p
        z = (z << len(data))+v
    return z


def main():
    p = true_primes()
    with Path(__file__).with_name('prefix.csv').open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 28
    previous = 0
    for row in rows:
        n, s, k = (int(row[j]) for j in ('n', 's', 'k'))
        assert previous < n and 4*n <= len(p)
        previous = n
        assert s == (n*n-1).bit_length() and k == (19*s)//25
        omitted = set(map(int, row['omitted_ranks'].split()))
        assert omitted <= set(range(s)) and len(omitted) == s-k > 0
        m = int(row['odd_multiplier_hex'], 16)
        width = fold(p[2*n:4*n])
        assert m > 0 and (m&1)
        assert 12*m*width >= 2**(3*n) and 32*m*width <= 3*2**(3*n)
        labels = [p[i] for i in range(2*n) if i not in omitted]
        modulus = 1 << len(labels)
        r = m*fold(labels) % modulus
        r = min(r, modulus-r)
        assert r.bit_length() == int(row['error_bits']) and (r << (n+3)) <= modulus
        # The same multiplier necessarily fails on the original list.
        whole = 1 << (2*n)
        r0 = m*fold(p[:2*n]) % whole
        assert (min(r0, whole-r0) << (n+3)) > whole
    print('Verified 28 literal positive-order witnesses, up to n=27878.')


if __name__ == '__main__':
    main()
