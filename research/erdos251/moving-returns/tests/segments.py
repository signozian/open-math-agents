"""Exact rational arithmetic for the supplementary 5/11 proof."""
from fractions import Fraction as F
from itertools import product

P = F(25, 29), F(26, 29)
Q = F(1), F(6, 7)
R = F(3, 7), F(1)
S = F(1, 2), F(27, 28)
P0 = F(9, 11), F(10, 11)
LIMIT = F(11, 5)


def step(x, b=2, c=2):
    u, v = x
    return v / b, u / (2*c) + (1 - F(1, 2*b*c)) * v


def pair(x, y):
    return x[0] * y[0] + 2*x[1] * y[1]


def power(x, n):
    for _ in range(n):
        x = step(x)
    return x


def run():
    for b, c, x, y in product((1, 2), (1, 2), (P, Q, R, S), (P0, Q)):
        assert pair(step(x, b, c), y) == pair(x, step(y, c, b))
    assert max(pair(x, y) for x in (R, S) for y in (P0, Q)) == F(167, 77)
    assert max(pair(power(x, n), y) for x in (R, S) for y in (P0, Q)
               for n in (1, 2)) == F(169, 77)
    for n, expected in enumerate([F(1833, 841), F(1851, 841), F(255, 116),
                                  F(59169, 26912)], 1):
        maximum = max(pair(power(x, n), y) for x in (P, Q) for y in (P, Q))
        assert maximum == expected
        assert (maximum > LIMIT) == (n == 2)
    assert max(pair(power(x, 2), Q) for x in (P, Q)) == F(445, 203)
    assert power(P, 2) == (F(1, 2), F(229, 232))
    assert F(1, 2) + F(229, 116)*F(31, 36) == F(9187, 4176) < LIMIT
    lo = 2*LIMIT - F(229, 58)*P[1]
    assert lo == F(3617, 4205)
    assert (2*lo - P[1])/128 > F(3, 500)
    assert (2 - F(17, 10)*116/229)/128 < F(9, 1000)
    low, high = F(40, 9) + F(1, 250), F(129, 29) + F(3, 250)
    assert F(129, 29) < low < high < F(67, 15)
    assert (5*low - 4*F(9, 4000))/9 > F(17, 7)
    assert max((3*high + 2)/7, (high + 2)/3) < LIMIT
    print('The rational bounds for the 5/11 supplement passed.')


if __name__ == '__main__':
    run()
