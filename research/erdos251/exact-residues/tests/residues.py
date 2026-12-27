"""Exact residue counts and an independent enumeration on small prime lists."""
from pathlib import Path
from itertools import combinations
from math import isqrt, comb
from io import StringIO
from collections import Counter
import csv
import sys


def table(file, rows):
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    stream = StringIO()
    csv.writer(stream, lineterminator='\n').writerows(rows)
    path = Path(__file__).with_name(file)
    data = stream.getvalue().encode()
    if sys.argv[1:] == ['--write']:
        path.write_bytes(data)
    else:
        assert not sys.argv[1:] and path.read_bytes() == data, file
    print(f'{file} verified, {len(rows)-1:,} records')


def primes(n):
    sieve = bytearray([1])*(n+1)
    sieve[:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    return [i for i, ok in enumerate(sieve) if ok]


def word(labels):
    z = 0
    for p in labels:
        z = z*2+p
    return z


def counts(labels, m, bits=None):
    """Each input can be skipped or appended. High bits never carry down."""
    keep = (1 << bits)-1 if bits is not None else -1
    a = [Counter({0: 1})] + [Counter() for _ in range(m)]
    n = len(labels)
    for i, p in enumerate(labels, 1):
        for j in range(min(i, m), max(0, m-n+i-1), -1):
            row = a[j]
            for z, mult in a[j-1].items():
                row[(2*z+p) & keep] += mult
    assert sum(a[m].values()) == comb(n, m)
    return a[m]


def direct(labels, m, bits=None):
    mod = 2**bits if bits is not None else None
    result = Counter()
    for seq in combinations(labels, m):
        code = sum(x << (m-1-i) for i, x in enumerate(seq))
        result[code if mod is None else code % mod] += 1
    return result


def main():
    p = primes(500)
    rows = [['input_count','retained','bits','masks','occupied','odd_capacity',
             'minimum','maximum','reference_residue','at_reference','early_masks']]
    for n in [8, 12, 16, 20, 24, 28, 32, 36, 40]:
        y = p[:n]
        W = word(y)
        for m in range(2, min(18, n)+1):
            raw = counts(y, m, m)
            if n <= 16:
                assert raw == direct(y, m, m)
            for bits in sorted({m, (m+1)//2, max(1, m-3)}):
                mod = 2**bits
                v = Counter()
                for z, mult in raw.items():
                    v[z % mod] += mult
                assert all(x%2 == 1 for x in v)
                assert len(v) <= min(mod//2, comb(n-m+bits, bits))
                primary = comb(n-bits, n-m)
                assert v[W % mod] >= primary
                lo = min(v.values()) if len(v) == mod//2 else 0
                rows.append([n,m,bits,sum(v.values()),len(v),mod//2,lo,max(v.values()),
                             W % mod,v[W % mod],primary])
    table('residues.csv', rows)


if __name__ == '__main__':
    main()
