"""Exact tests of punctured windows. All phase comparisons use integers."""
from pathlib import Path
from itertools import combinations
from math import isqrt
from io import StringIO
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
    sieve[0:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n-p*p)//p + 1)
    return [i for i, v in enumerate(sieve) if v]


def horner(seq):
    value = 0
    for x in seq:
        value = 2*value + x
    return value


def passes(seq, x, d, budget):
    r = (d*horner(v-x for v in seq)) % (1 << len(seq))
    return min(r, (1 << len(seq))-r) <= d*budget


def slot(left, right, m, d, H):
    """Generate the accepted centers with their omission sets in one open gap."""
    lo = max(left[-1]+1, right[-1]-H)
    hi = min(right[0]-1, left[0]+H)
    if lo > hi:
        return
    a = len(left)
    seq = left + [0] + right
    n = len(seq)
    eligible = list(range(a)) + list(range(a+1, n))
    pref = [0]
    for y in seq:
        pref.append(2*pref[-1]+y)
    for t in range(m+1):
        size = n-t
        mod = 1 << size
        for omit in combinations(eligible, t):
            cursor = base = 0
            for k in omit+(n,):
                base = ((base-pref[cursor]) << (k-cursor)) + pref[k]
                cursor = k+1
            j = a-sum(i < a for i in omit)
            # The recentering contributes +x modulo the word modulus.
            slope = d*((1 << (size-j-1))+1)
            b, delta = d*base, 4*d*H
            first = -((delta-b-slope*lo)//mod)
            last = (b+slope*hi+delta)//mod
            for z in range(first, last+1):
                L = max(lo, -((delta+b-z*mod)//slope))
                R = min(hi, (z*mod+delta-b)//slope)
                for x in range(L, R+1):
                    data = [x if i == a else v for i, v in enumerate(seq) if i not in omit]
                    assert passes(data, x, d, 4*H)
                    yield x, omit


def scan(p, X, a, b, m, d, H):
    primes_tested = retained = outside = accepted = pairs = 0
    for i in range(a, len(p)-b):
        if X < p[i] <= 2*X and max(p[i]-p[i-a], p[i+b]-p[i]) <= H:
            primes_tested += 1
            retained += passes(p[i-a:i+b+1], p[i], d, 4*H)
        if X < p[i-1] and p[i] <= 2*X:
            L, R = p[i-a:i], p[i:i+b]
            count = min(R[0]-1, L[0]+H) - max(L[-1]+1, R[-1]-H) + 1
            outside += max(0, count)
            hits = set(slot(L, R, m, d, H))
            pairs += len(hits)
            accepted += len({x for x, _ in hits})
    return [X, a, b, m, d, H, primes_tested, retained, outside, accepted, pairs]


def main():
    rows = [['X','left','right','max_omissions','multiplier','H',
             'prime_centers','prime_passes_no_drops','outside_centers',
             'outside_passes','outside_pairs']]
    X = 65536
    p = primes(150000)
    for L in range(8, 23):
        rows.append(scan(p, X, L, L, 0, 1, 2695))
    for d, m in [(1, 2), (3, 1), (5, 1)]:
        row = scan(p, X, 30, 30, m, d, 2695)
        assert row[8:11] == [59826, 0, 0]
        rows.append(row)
    table('windows.csv', rows)


if __name__ == '__main__':
    main()
