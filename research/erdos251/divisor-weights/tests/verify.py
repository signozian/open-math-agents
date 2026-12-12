"""Finite checks for the divisor-weight argument. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import product
from math import prod, log, exp
from pathlib import Path
import csv
import io
import sys


def kernel(k, p):
    b = Q(1, p)
    rows = list(product((0, 1), repeat=k))
    prior = {y: b ** sum(y) * (1 - b) ** (k - sum(y)) for y in rows}
    M = [{y: prior[y] * (1 - sum(y)) / (1 - k * b) for y in rows}]
    M += [{y: prior[y] * y[i] / b for y in rows} for i in range(k)]
    for y in rows:
        assert (1 - k * b) * M[0][y] + b * sum(r[y] for r in M[1:]) == prior[y]
    for j, r in enumerate(M):
        assert sum(r.values()) == 1
        assert sum(map(abs, r.values())) <= (1 if j else 1 + (k * b)**2 / (1 - k * b))
        for i in range(k):
            miss = sum(w for y, w in r.items() if not y[i])
            if not j:
                assert miss == 1 + (k - 1) * b**2 / (1 - k * b)
            else:
                assert miss == (0 if j == i + 1 else 1 - b)
    return M


def tensor_check():
    k = 2
    P = [5, 7, 11]
    kernels = [kernel(k, p) for p in P]
    rows = list(product((0, 1), repeat=k))
    for labels in product(range(k + 1), repeat=len(P)):
        clean = [Q(0)] * k
        mass = var = Q(0)
        for bits in product(rows, repeat=len(P)):
            w = prod(M[j][y] for M, j, y in zip(kernels, labels, bits))
            mass += w
            var += abs(w)
            for i in range(k):
                clean[i] += w * all(not y[i] for y in bits)
        assert mass == 1
        assert var == prod(sum(map(abs, M[j].values())) for M, j in zip(kernels, labels))
        for i in range(k):
            expected = prod(1 + Q(k - 1, p * (p - k)) if j == 0 else
                            0 if j == i + 1 else 1 - Q(1, p) for p, j in zip(P, labels))
            assert clean[i] == expected


def profile(m):
    return [Q(0)] + [Q(m, (m - 1)*j) for j in range(1, m)] + [Q(-1)]


def positive_coefficients(h, D):
    m = len(h) - 1
    beta = [Q(0)] * (m + 1)
    for j in range(m, 0, -1):
        beta[j] = D * (h[j] - sum(h[i-j] * beta[i] for i in range(j+1, m+1)))
    return beta


def check_profile(m):
    h = profile(m)
    assert sum(i * x for i, x in enumerate(h)) == 0
    C = sum(Q(min(i, j), m)*x*y for i, x in enumerate(h) for j, y in enumerate(h))
    qterm = [Q(0)] + [-sum(h[i] * h[i-j] for i in range(j+1, m+1))
                       for j in range(1, m+1)]
    assert C == sum(Q(j, m)*v for j, v in enumerate(qterm))
    assert C == sum(Q(m*(2*j-1), (m-1)**2*j) for j in range(1, m))-1
    assert C == sum((sum(h[i:]))**2 for i in range(1, m+1)) / m
    for D in [Q(1, 100000), Q(1, 400000)]:
        beta = positive_coefficients(h, D)
        assert beta[m] == -D
        assert all(x > 0 for x in beta[1:m])
        for j in range(1, m+1):
            # Extract the positive coefficients after multiplication by F(1/z).
            assert beta[j] + D*sum(beta[i] * h[i-j] for i in range(j+1, m+1)) == D*h[j]
        assert sum(beta[1:m]) + 3*D < 1
    J = sum(log(m/j) for j in range(1, m)) / (m-1)
    return m, J, float(C), float(C)/J**2, 0.5*exp(0.5772156649015329)*float(C)/J**2


def exact_cancellation(depth):
    # A finite analogue. The first-success times are 2^(-j), with
    # probability 2^j times the probability of an empty label.
    D = Q(1, 100)
    coeff = {Q(1): D}
    for j in range(depth):
        t = Q(1, 2**j)
        b = positive_coefficients(profile(2), D)
        assert b[1] == 2*D + 2*D**2
        if j == depth-1:
            b[1] = 0
            assert D <= Q(1, 9)
        for i in (1, 2):
            f = i*t/2
            coeff[f] = coeff.get(f, Q(0)) + b[i] / t
        D += D**2
    assert not any(coeff.values())


def bottom_check():
    for j in range(1, 100):
        D = Q(j, 900)
        for r in range(-50, 51):
            c = Q(r, 50)
            norm2 = (1-D*(1-c))**2 + (3*D)**2 * (1-c*c)
            assert norm2 <= 1


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    for k in range(1, 8):
        for p in (11, 13, 23):
            kernel(k, p)
    tensor_check()
    bottom_check()
    for depth in range(1, 11):
        exact_cancellation(depth)
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    w.writerow(['m', 'J', 'C', 'C_over_J_squared', 'coefficient_at_half'])
    for m in (2, 3, 4, 5, 8, 10, 16, 20, 32, 50, 64):
        _, *values = check_profile(m)
        w.writerow([m, *(f'{x:.8f}' for x in values)])
    path = Path(__file__).with_name('constants.csv')
    if sys.argv[1:] == ['--write']:
        path.write_text(out.getvalue())
    assert path.read_text() == out.getvalue()
    print('Checked 21 one-prime kernels and every tensor row at three primes.')
    print('Checked 9,999 rational boundary values and 10 exact cancellation recursions.')
    print('Checked 11 frequency profiles and the numerical table.')
    print('All finite tests passed.')


if __name__ == '__main__':
    main()
