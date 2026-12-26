"""Exact checks for the dimension-free correction and Hamming cells."""
from fractions import Fraction as F
from math import comb
from pathlib import Path
from io import StringIO
import csv
import sys


def solve(a):
    """Eliminate a square augmented system over the rationals."""
    a = [[F(x) for x in row] for row in a]
    n = len(a)
    for i in range(n):
        j = next(j for j in range(i, n) if a[j][i])
        a[i], a[j] = a[j], a[i]
        a[i] = [x/a[i][i] for x in a[i]]
        for j in range(n):
            if i != j:
                a[j] = [x-a[j][i]*y for x, y in zip(a[j], a[i])]
    assert all(a[i][j] == int(i == j) for i in range(n) for j in range(n))
    return [row[-1] for row in a]


def chebyshev(q):
    a, b = 1, 3
    for _ in range(q):
        a, b = b, 6*b-a
    assert 0 < a <= 6**q
    return a


def check_correction(m, q):
    # Each letter is one of three values. Only the last has sign -1.
    # l is the number of minus signs. Work in unnormalized masses.
    u = [comb(m, l) * 2**(m-l) for l in range(m+1)]
    assert sum(u) == 3**m
    a = [[comb(l, j) for j in range(q+1)] for l in range(m+1)]
    rows = []
    for j in range(q+1):
        lhs = [sum(2*u[l]*a[l][j]*a[l][k] for l in range(1, m+1, 2))
               for k in range(q+1)]
        rhs = sum(u[l]*a[l][j]*(-1)**l for l in range(m+1))
        rows.append(lhs+[rhs])
    coef = solve(rows)
    change = [sum(x*y for x, y in zip(line, coef)) for line in a]
    w = [2*u[l]*(1+change[l]) if l % 2 else F(0) for l in range(m+1)]
    assert sum(w) == sum(u) and all(w[l] > 0 for l in range(1, m+1, 2))
    err = max(abs(x) for x in change[1::2])
    # exp(-m/6) <= (6/7)^m. This rational relaxation is conservative.
    bound = 2*6**(3*q)*F(6, 7)**m
    assert 0 < err <= bound < 1
    # For r inspected letters require k specified minus signs and
    # r-k specified positive letters, including their exact colors.
    for r in range(q+1):
        for k in range(r+1):
            numerator = sum(x*comb(l, k)*comb(m-l, r-k) for l, x in enumerate(w))
            denom = comb(m, r)*comb(r, k)*2**(r-k)
            assert numerator == 3**(m-r)*denom
    return [m, q, chebyshev(q), floor_bits(1/bound), floor_bits(1/err),
            sum(3**r for r in range(q+1))]


def floor_bits(x):
    k = x.numerator.bit_length()-x.denominator.bit_length()
    assert k >= 0
    return k - (x < (1 << k))


def syndrome(x):
    t = 0
    while x:
        low = x & -x
        t ^= low.bit_length()
        x -= low
    return t


def correct(x, target=0):
    j = syndrome(x) ^ target
    return (x ^ (1 << (j-1)) if j else x), j


def packets(b, target):
    n = 2**b-1
    cells = {}
    for x in range(2**n):
        z, j = correct(x, target)
        assert syndrome(z) == target and (z ^ x).bit_count() <= 1
        assert j not in cells.setdefault(z, set())
        cells[z].add(j)
    assert len(cells) == 2**(n-b)
    assert all(letters == set(range(n+1)) for letters in cells.values())
    return len(cells)


def main():
    count = sum(packets(b, z) for b in range(1, 5) for z in range(2**b))
    out = StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow('m q chebyshev guaranteed_bits verified_bits tests_per_set'.split())
    for m, q in [(48, 1), (96, 2), (160, 4), (256, 6), (384, 9), (512, 12)]:
        writer.writerow(check_correction(m, q))
    path = Path(__file__).with_name('costs.csv')
    if sys.argv[1:] == ['--write']:
        path.write_text(out.getvalue())
    assert out.getvalue() == path.read_text()
    print(f'Checked {count} Hamming cells and six exact corrections over three letters.')


if __name__ == '__main__':
    main()
