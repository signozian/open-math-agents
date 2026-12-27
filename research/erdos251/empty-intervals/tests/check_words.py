"""Terminal congruences, independent of the per-mask convergent search."""
from pathlib import Path
from functools import lru_cache
from csv import DictReader
from math import isqrt

if not __debug__:
    raise SystemExit("Keep assertions enabled")


def first_primes(limit=800):
    sieve = [True]*(limit+1)
    for i in range(2, isqrt(limit)+1):
        if sieve[i]:
            for j in range(i*i, limit+1, i):
                sieve[j] = False
    return [p for p in range(2, limit+1) if sieve[p]]


P = first_primes()


def largest_gap(values, lo, hi):
    previous = [lo-1] + [v for v in values if lo <= v <= hi] + [hi+1]
    return max([0] + [y-x-1 for x, y in zip(previous, previous[1:])])


def verify(n, row):
    # All possible residues for k retained labels. Decisions at one rank
    # touch only the immediately preceding length.
    res = [{0}] + [set() for _ in range(n)]
    for i, p in enumerate(P[:n]):
        for k in range(i+1, 0, -1):
            res[k].update((2*w+p) & ((1 << k)-1) for w in res[k-1])

    @lru_cache(None)
    def project(k, a):
        if a == 0:
            return res[k]
        return {w % (1 << (k-a)) for w in res[k]}

    V = sum(p << j for j, p in enumerate(reversed(P[n:2*n])))
    T = sum(p << j for j, p in enumerate(reversed(P[2*n:4*n])))
    lo = (2**(3*n)+12*T-1)//(12*T)
    hi = 2**(3*n)//(9*T)
    order = (n+2)//3
    chosen = n-order
    whole, edited, many, odds, possible = [], 0, 0, 0, 0
    for m in range(1, 1 << n):
        product = m*V
        z = (product+2**(n-1)) >> n
        d = abs(product - (z << n))
        k0 = (d-1).bit_length()+3
        if k0 > n:
            continue
        a = (m & -m).bit_length()-1
        assert k0 >= a+3
        if (z & -z) != 1 << a:
            continue
        if a == 0 and k0 <= chosen:
            possible += 1
        w = -(z >> a) * pow(m >> a, -1, 1 << (n-a))
        for k in range(k0, n+1):
            if (w & ((1 << (k-a))-1)) in project(k, a):
                whole.append(m)
                edited += k < n
                many += k <= chosen
                odds += k <= chosen and a == 0
                break
    values = [n, 2**n, edited, len(whole), largest_gap(whole, 1, 2**n-1),
              sum(m >= 2**(n-1) for m in whole), largest_gap(whole, 2**(n-1), 2**n-1),
              lo, hi, sum(lo <= m <= hi for m in whole), largest_gap(whole, lo, hi),
              order, len(res[chosen]), many, odds, possible]
    assert values == list(map(int, row.values())), (n, values, row)
    project.cache_clear()


def main():
    with Path(__file__).with_name('gaps.csv').open() as f:
        rows = list(DictReader(f))
    assert len(rows) == 17
    for n, row in enumerate(rows, 6):
        verify(n, row)
    print('All support and gap counts match the terminal congruence calculation.')


if __name__ == '__main__':
    main()
