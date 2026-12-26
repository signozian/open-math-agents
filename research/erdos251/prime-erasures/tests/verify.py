"""Certify the entropy threshold by rational bounds on logarithms.
Rebuild every binary numerator and every decoding message separately.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import combinations
from math import comb
from integers import table, primes


def ln(x):
    assert x > 0
    if x < 1:
        l, h = ln(1/x)
        return -h, -l
    if x > 2:
        l, h = ln(x/2)
        a, b = ln(Q(2))
        return a+l, b+h
    z = (x-1)/(x+1)
    s = sum(2*z**(2*k+1)/(2*k+1) for k in range(26))
    return s, s+2*z**53/(53*(1-z*z))


def cost(x, beta):
    l, h = ln(1/x)
    u, v = ln(1/(1-x))
    a, b = ln(beta)
    return x*(l-b)+(1-x)*u, x*(h-a)+(1-x)*v


def roots():
    for beta in map(Q, ('5/4', '3/2', '2', '3', '4', '10')):
        left, right = 0, 10**15
        while right-left > 1:
            i = (left+right)//2
            lo, hi = cost(Q(i, 10**15), beta)
            if lo > 0:
                left = i
            elif hi < 0:
                right = i
            else:
                assert beta == 4 and i == 5*10**14
                left, right = i-1, i+1
                break
        assert cost(Q(left, 10**15), beta)[0] > 0
        assert cost(Q(right, 10**15), beta)[1] < 0
        yield beta, '0.%015d' % left, '0.%015d' % right


def trials(n):
    p = primes(n)
    # Integer terminal for this finite experiment, shared by all masks.
    terminal = p[-1]+2
    origins = [terminal]*(n+1)
    for i in reversed(range(n)):
        origins[i] = origins[i+1] + (p[i] << (n-i-1))
    for m in range(1, n+1):
        counts = Counter()
        codes = set()
        for indices in combinations(range(n), m):
            removed = set(indices)
            w = 0
            for i in range(n):
                if i not in removed:
                    w = 2*w+p[i]
            value = (w+terminal) << m
            code = []
            for i in range(n):
                gap = value-origins[i]
                if i in removed:
                    assert gap > 0
                    z = gap.bit_length()-1-(n-i)
                    code.append(0 if i-1 in removed else
                                (2*abs(z) if z < 0 else 2*z+1))
                    value //= 2
                else:
                    value -= p[i] << (n-i-1)
            assert value == terminal
            key = w, tuple(code)
            assert key not in codes
            codes.add(key)
            counts[w] += 1
        assert len(codes) == comb(n, m)
        yield n, m, len(codes), len(counts), max(counts.values()), sum(
            c == 1 for c in counts.values())


if __name__ == '__main__':
    rr = list(roots())
    table('separation.csv', 'base lower upper', rr)
    rows = [r for n in (10, 14, 18) for r in trials(n)]
    table('fibers.csv', 'length omitted masks numerators largest unique', rows)
    print('Certified', len(rr), 'threshold intervals.')
    print('Reconstructed', sum(r[2] for r in rows), 'masks from unique numerator-message pairs.')
