"""Verify finite edit prices and distances to prescribed rational grids."""
import csv
from io import StringIO
from model import primes, fold, cover, verify

DIVISORS = (1, 2, 3, 5, 7, 19, 127, 255, 4093, 65537)
BANDS = (10, 13, 16, 18)


def index(i):
    # Remove original ranks 127, 255, ... from the zero-indexed prime list.
    return i+i//127


def prices(p, j):
    N = 1 << j
    width = 2*j+56
    P = 1 << width
    a = [p[index(i)] for i in range(N+width)]
    assert all(a[i] < a[i+1] for i in range(len(a)-1))
    assert all(index(i) <= 2*i+2 for i in range(N+width))
    value = fold(a[:width])
    tail = cover(N+width)
    hits = dict.fromkeys(DIVISORS, 0)
    for i in range(N):
        if i % 1009 == 0:
            assert value == fold(a[i:i+width])
        for d in DIVISORS:
            rem = d*value % P
            if 8*min(rem, P-rem) > P+8*d*tail:
                hits[d] += 1
        value = 2*value-P*a[i]+a[i+width]
    assert value == fold(a[N:])
    # log(N+2) <= log(2^(j+1)) < j+1. The terminal cap is below one.
    assert N+2 <= 1 << (j+1) and cover(3*N) <= 1 << N
    A = 336*(N+2)*(j+1)+1
    for d in DIVISORS:
        r = 22+d.bit_length()
        assert r <= N
        omitted = index(N+r)-(N+r)
        broken = sum(index(i+r) != index(i)+r for i in range(N))
        assert broken <= r*omitted
        # Positive margin implies d times the ORIGINAL binary sum is nonintegral.
        margin = ((hits[d]-r*omitted) << r) - 8*d*A
        yield j, N, width, d, r, omitted, broken, hits[d], A, margin


def main():
    p = primes(5_000_000)
    rows = [row for j in BANDS for row in prices(p, j)]
    out = StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(('band N digits multiplier window omitted interrupted '
                     'certified_away price_upper margin').split())
    writer.writerows(rows)
    verify('prices.csv', out.getvalue())
    successes = sum(row[-1] > 0 for row in rows)
    print(f'Checked {len(rows)} finite prices on {sum(1<<j for j in BANDS)} starts '
          f'counted by band. Strict margins: {successes}.')


if __name__ == '__main__':
    main()
