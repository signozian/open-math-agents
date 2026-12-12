"""Finite tests for fixed depths, guarded extensions and actual digits."""
import csv
from fractions import Fraction as Q
import io
from itertools import product
from math import isqrt, log, sqrt
from pathlib import Path
import sys


def sieve(limit):
    flag = bytearray(b'\x01')*(limit + 1)
    flag[:2] = b'\0\0'
    for p in range(2, isqrt(limit) + 1):
        if flag[p]:
            flag[p*p::p] = b'\0'*((limit - p*p)//p + 1)
    return [j for j, v in enumerate(flag) if v]


def prime_count(n):
    # Sieve the distinct quotient values in decreasing order.
    z = isqrt(n)
    values = [n//i for i in range(1, z+1)]
    values.extend(range(values[-1]-1, 0, -1))
    table = {v: v-1 for v in values}
    for p in range(2, z+1):
        base = table[p-1]
        if table[p] == base:
            continue
        for v in values:
            if v < p*p:
                break
            table[v] -= table[v//p] - base
    return table[n]


def interval(start, span):
    # Every composite in this segment has a divisor at most sqrt(end).
    end = start + span
    base = sieve(isqrt(end))
    return [n for n in range(start, end+1) if all(n % p for p in base)]


def fold(P, n, k):
    acc = 0
    for i in range(n, n+k):
        acc = 2*acc + P[i+1]-P[i]
    # Check the telescoping expansion in prime positions independently.
    assert acc == P[n+k] + sum(P[n+i] << (k-1-i) for i in range(1, k)) - (P[n] << (k-1))
    return acc


def cap(P, local, rank):
    length = 32 + 4*((rank+8).bit_length()-1)
    return max(Q((j+1)*(j+2)*(P[local+j+1]-P[local+j]), 1 << (j+1))
               for j in range(length))


def guarded(P, n, b, t, r):
    # Read a candidate from the first truncation. Test every extension.
    w = fold(P, n, b) % (1 << b)
    h = w >> (b-r)
    for j in range(t+1):
        k = b+j
        w = fold(P, n, k) % (1 << k)
        if not (4*h+1)*(1 << k) <= w*(1 << (r+2)) <= (4*h+3)*(1 << k):
            return None
    return h


def pivots():
    for n, start, h, expected in [(26375452, 500391523, 1, Q(119, 8)),
                                  (64682218, 1288533707, 0, Q(15))]:
        assert prime_count(start) == n+1
        P = interval(start, 6000)
        assert P[0] == start
        H = P[5]
        assert all((p-H+(4*h+2)*2) % 16 == 0 for p in P[:4])
        assert P[4] + 2 >= H
        assert guarded(P, 0, 4, 1, 1) == h
        assert cap(P, 5, n+5) == expected
        print('Pivot', n, 'primes', P[:6], 'word', h, 'cap', expected)
        if h == 0:
            assert 2*expected < 32


def groups():
    # The pivot is determined by the cumulative count. Representatives
    # are increasing integers with the required classes.
    total = 0
    for m, r in [(3, 2), (4, 1), (5, 1)]:
        b = m*r+1
        q = 1 << b
        for y in product(range(b+3), repeat=m):
            for h in range(1 << r):
                P = [(1 + len_prefix*q + h*(1 << (b-(j+1)*r)))
                     for j in range(m) for len_prefix in range(sum(y[:j]), sum(y[:j+1]))]
                j = next((i for i in range(m) if sum(y[:i]) >= b and y[i] > (i+1)*r), None)
                if j is None:
                    assert len(P) <= b + max(y) + m*m*r
                    continue
                e = sum(y[:j]) + j*r
                assert P == sorted(set(P))
                assert fold(P, e-b, b) % q == h*(1 << (b-r))
                assert all((P[a+1]-P[a]) % q == 0 for a in range(e, e+r))
                assert fold(P, e+r-b, b) % q == 0
                total += 1
    print('Checked', total, 'selected groups including empty intermediate groups.')


def table(name, rows):
    stream = io.StringIO()
    csv.writer(stream, lineterminator='\n').writerows(rows)
    file = Path(__file__).with_name(name)
    if sys.argv[1:] == ['--write']:
        file.write_text(stream.getvalue())
    assert file.read_text() == stream.getvalue()


def checkpoints():
    P = sieve(500000)
    assert prime_count(P[-1]) == len(P)
    r, b, t = 8, 17, 7
    seen = {}
    for n in range(8192, len(P)-220):
        h = guarded(P, n, b, t, r)
        if h is None or h in seen:
            continue
        k = b + t
        bound = cap(P, n+k, n+k)
        if bound*(1 << (r+2)) >= 1 << k:
            continue
        # A separate enclosure by a longer fold and the quadratic bound.
        length = 160
        exact = fold(P, n, length)
        scale = 1 << (length-r)
        assert exact//scale % (1 << r) == h
        assert exact//scale == (exact + 100*(P[n+length]+8)**2)//scale
        seen[h] = (n, P[n], b, t, bound.numerator, bound.denominator)
        if len(seen) == 1 << r:
            break
    assert len(seen) == 1 << r
    rows = [('code', 'rank', 'start_prime', 'initial_width', 'extensions',
             'cap_numerator', 'cap_denominator')]
    rows += [(format(h, '08b'), *seen[h]) for h in sorted(seen)]
    table('checkpoints.csv', rows)
    print('Certified all 256 eight-bit words between starting ranks',
          min(v[0] for v in seen.values()), 'and', max(v[0] for v in seen.values()))


def parameters():
    rows = [('beta', 'gamma', 'groups', 'eta', 'sigma', 'LHS', 'RHS')]
    for beta, gamma, m, eta in [(.01, 5e-5, 15, .115), (.05, 2e-6, 65, .176),
                                (.10, 1e-8, 711, .220), (.14, 2e-14, 199024, .246),
                                (.147, 1e-23, 1547060464, .249)]:
        alpha, sigma, c = .9997-beta, .2499-eta, 1.0001
        left = beta + m*m*gamma
        right = eta*alpha*log(2)/c*(1-1/sqrt(sigma*m))
        assert m*gamma < beta and left < right
        rows.append((beta, gamma, m, eta, f'{sigma:.4f}', f'{left:.11f}', f'{right:.11f}'))
    table('parameters.csv', rows)
    assert .225*(1-.04)**2 > .207
    assert 1/.225 < 4.47
    assert 1/8000/log(2) < .04*.0245*.95/(5*1.001)
    for j in range(1, 5):
        nu = Q(4, 5*10000**(j-1))
        assert nu/10000 < nu/8000-Q(1, 10**17)
    print('Checked the displayed parameter inequalities.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    parameters()
    groups()
    pivots()
    checkpoints()
    print('All finite tests passed.')
