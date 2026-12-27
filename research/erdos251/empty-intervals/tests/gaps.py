"""Enumerate the simultaneous support using one convergent per mask."""
import csv
import sys
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Keep assertions enabled")

header = ['n', 'masks', 'edited_size', 'union_size', 'union_gap', 'upper_size',
          'upper_gap', 'band_lo', 'band_hi', 'band_size', 'band_gap',
          'order', 'covered_odd', 'high_size', 'high_odd', 'terminal_odd']


def primes(total):
    p, out = 2, []
    while len(out) < total:
        if all(p % q for q in range(2, isqrt(p)+1)):
            out.append(p)
        p += 1
    return out


def hits(h, k, n):
    # The reduced fraction attached to m is unique across a mask.
    # Its distance from the finite value is < 1/(2b^2), where b|m.
    # Hence it occurs in the ordinary continued fraction.
    if k < 3:
        return range(0)
    cap = 1 << (k-3)
    limit = (1 << n)-1
    x, y = 1 << (n+k), h
    a, b = 0, 1
    while y > cap and b <= limit:
        q, r = divmod(x, y)
        x, y, a, b = y, r, b, a+q*b
    if b > limit or not y:
        assert y or b > limit
        return range(0)
    return range(b, min(limit, b*(cap//y))+1, b)


def longest(support, lo, hi):
    last, best = lo-1, 0
    for m in sorted(support):
        if lo <= m <= hi:
            best = max(best, m-last-1)
            last = m
    return max(best, hi-last)


def horner(labels):
    total = 0
    for p in labels:
        total = 2*total+p
    return total


def record(n):
    p = primes(4*n)
    V = horner(p[n:2*n])
    V2 = horner(p[2*n:4*n])
    band_lo = -(-(1 << (3*n)) // (12*V2))
    band_hi = (1 << (3*n)) // (9*V2)
    upper = 1 << (n-1)
    order = (n+2)//3
    kept = n-order
    edited, union, high, targets = set(), set(), set(), set()

    def choose(i, k, w):
        if i < n:
            choose(i+1, k+1, 2*w+p[i])
            choose(i+1, k, w)
            return
        if k == kept:
            targets.add(w % (1 << k))
        tick = hits((w << n)+V, k, n)
        union.update(tick)
        if k < n:
            edited.update(tick)
        if k <= kept:
            high.update(tick)

    choose(0, 0, 0)
    assert all(m % 2 for m in targets)
    top = {m for m in union if m >= upper}
    middle = {m for m in union if band_lo <= m <= band_hi}
    odd = {m for m in high if m % 2}
    terminal = {m for m in range(1, 1 << n, 2)
                if abs(m*V % (2 << n) - (1 << n)) <= (1 << (kept-3))}
    assert odd <= terminal and len(terminal) == 1 << (kept-4)
    if len(targets) == (1 << (kept-1)):
        assert odd == terminal
    return [n, 1 << n, len(edited), len(union), longest(union, 1, (1 << n)-1),
            len(top), longest(top, upper, (1 << n)-1),
            band_lo, band_hi, len(middle), longest(middle, band_lo, band_hi),
            order, len(targets), len(high), len(odd), len(terminal)]


def main():
    dest = Path(__file__).with_name('gaps.csv')
    rows = [record(n) for n in range(6, 23)]
    if sys.argv[1:] == ['--write']:
        with dest.open('w', newline='') as f:
            csv.writer(f, lineterminator='\n').writerows([header, *rows])
        return
    with dest.open() as f:
        values = csv.reader(f)
        assert next(values) == header and rows == [list(map(int, row)) for row in values]
    print('All 17 finite support rows matched, including 4194304 masks at n=22.')


if __name__ == '__main__':
    main()
