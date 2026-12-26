"""Integer lower bounds on scores for consecutive prime windows."""
from bisect import bisect_right
import csv
from io import StringIO
from math import isqrt
from pathlib import Path
import sys

X, COUNT = 1 << 20, 4096
H, WIDTH, U = 1280, 10, 11
K = 40
P = 1 << K
MULTIPLIERS = (1, 2, 3, 5, 7, 19, 127, 255)
ORDERS = range(1, 7)


def flags(limit, cutoff):
    """True at integers greater than one having no *proper* divisor up to cutoff."""
    a = bytearray([1])*limit
    a[:2] = b'\0\0'
    for i in range(2, cutoff+1):
        if a[i]:
            a[2*i::i] = bytes((limit-1)//i-1)
    return a


def weight(j):
    return max(1, P >> (j+1))


def row(v, primes, prime, rough):
    n = bisect_right(primes, v)
    assert primes[n+K] <= v+H
    z = primes[n:n+K+1]
    base = 0
    free = []
    for j, x in enumerate(z):
        c = v+1 + ((x-v-1)//WIDTH)*WIDTH
        anchor = x
        if prime.count(1, c, c+WIDTH) == 1:
            a = rough.find(1, c, c+WIDTH)
            b = rough.rfind(1, c, c+WIDTH)
            assert U < a <= x <= b and rough[x]
            anchor = (a+b)//2
            if j == 0:
                anchor = a  # The phase is constant on the odd lattice.
            elif a != b:
                free.append((j, x-anchor, b-anchor))
        base += anchor*(-(P//2) if j == 0 else weight(j))
    # Check the formula using the actual sequence of gaps.
    W = 0
    for x, y in zip(z, z[1:]):
        W = 2*W+y-x
    assert (base+sum(y*weight(j) for j, y, _ in free)-W) % P == 0
    return base, free


def dist(x):
    return min(x % P, (-x) % P)


def scores(base, free, d, q):
    B = free[:q]
    A = free[q:2*q]
    tail = sum(d*r*weight(j) for j, _, r in free[2*q:])
    x = sum(d*y*weight(j) for j, y, _ in A)
    y = d*base + sum(d*z*weight(j) for j, z, _ in B)
    # Bounds on real parts give P^2 times a lower bound for the score.
    lower = 8*dist(y)**2 - 20*dist(x)**2
    return lower, 7*P*tail


def table():
    limit = 5*X
    prime = flags(limit, isqrt(limit))
    primes = [i for i in range(limit) if prime[i]]
    rough = flags(limit, U)
    rows = [row(v, primes, prime, rough) for v in range(X, X+COUNT)]
    R = bisect_right(primes, X+COUNT+H)
    assert 2*R < len(primes) and 100*(primes[2*R]+8)**2 < 2**R
    assert all(len(free) >= 2*max(ORDERS) for _, free in rows)
    for d in MULTIPLIERS:
        cost = 7*d*H*(primes[2*R]+1)*P
        for q in ORDERS:
            lower, trunc = map(sum, zip(*(scores(*sample, d, q) for sample in rows)))
            yield (d, q, len(rows), R, primes[2*R], lower, trunc, cost, lower-trunc-cost)


def main():
    out = StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow('d q windows rank_cap last_prime lower tail terminal margin'.split())
    data = list(table())
    w.writerows(data)
    p = Path(__file__).with_name('scores.csv')
    if sys.argv[1:] == ['--write']:
        p.write_text(out.getvalue())
    assert out.getvalue() == p.read_text()
    winners = [(d, min(q for dd, q, *rest in data if dd == d and rest[-1] > 0))
               for d in MULTIPLIERS]
    print(f'{len(data)} comparisons on {COUNT} windows. '
          f'{sum(r[-1] > 0 for r in data)} strict margins.')
    print(f'First passing orders among those tested: {winners}')


if __name__ == '__main__':
    main()
