"""Finite exact checks and an illustrative table of the limiting constants."""
from fractions import Fraction as Q
from itertools import product
from math import exp, log, prod
from pathlib import Path
import csv
import io
import sys


def solve(A, b):
    # Positive definite systems in these tests have positive leading pivots.
    d = len(b)
    rows = [r[:] + [x] for r, x in zip(A, b)]
    for j in range(d):
        pivot = rows[j][j]
        assert pivot > 0
        rows[j] = [v / pivot for v in rows[j]]
        for k in range(d):
            if k != j and rows[k][j]:
                rows[k] = [v - rows[k][j]*u for v, u in zip(rows[k], rows[j])]
    return [r[-1] for r in rows]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def tails(x):
    return [sum(x[i:]) for i in range(len(x))]


def interpolation(b, delta):
    d = len(b)
    B = tails(b)
    H = [[b[i+j] if i+j < d else Q(0) for j in range(d)] for i in range(d)]
    rho = sum(map(abs, b))
    assert rho < 1  # A stronger, small-example sufficient condition.
    phi = solve([[x+int(i == j) for j, x in enumerate(r)] for i, r in enumerate(H)], B)
    assert [v+dot(r, phi) for v, r in zip(phi, H)] == B
    p = [1-phi[0]] + [phi[i]-phi[i+1] for i in range(d-1)] + [phi[-1]]
    assert sum(p) == 1
    assert [dot(r, p[:-1]) for r in H] == p[1:]
    # This implies the positive Laurent terms by convolution with P(1/z).
    linear = sum((i+1)*v for i, v in enumerate(b))
    assert sum(B) == linear
    assert dot(range(1, d+1), p[1:]) == sum(phi) == linear-dot(B, phi)
    assert sum(phi) >= linear-dot(B, B)/(1-rho)
    return 2*delta*sum(phi)


def bands(q, m):
    N = len(q)
    t = [prod(q[i:]) for i in range(N)]
    a = t + [Q(1)]
    delta = t[0]/3
    d = int(sum(t)/delta)
    u = [Q(1, 5*N+2*(j+1)) for j in range(N)]
    paths = list(product((0, 1), repeat=N))
    prob = {x: prod(z if v else 1-z for z, v in zip(q, x)) for x in paths}
    assert sum(prob.values()) == 1
    coeff, expenses, predicted, slopes = {}, {}, {}, {}
    for x in paths:
        b = [Q(0)]*d
        corr = [Q(0)]*d
        expenses[x], predicted[x] = [], []
        for j in range(N):
            h = max(0, j-m)
            flag = int(all(x[:h]))
            pieces = [Q(0)]*d
            mean = Q(0)
            for D in product((0, 1), repeat=j-h):
                freq = int((t[j]+dot(t[h:j], D))/delta)
                weight = prod((1-z if chosen else z) for z, chosen in zip(q[h:j], D))
                A = flag*a[j+1]*(x[j]-q[j])
                for i, chosen in enumerate(D, h):
                    A *= x[i]-q[i] if chosen else q[i]
                pieces[freq-1] += u[j]*A/(delta*freq)
                mean += flag*a[h]*u[j]**2*(1-q[j])/q[j]*weight*t[j]/(delta*freq)
            P = tails(pieces)
            cost = delta*(dot(P, P)+2*dot(P, tails(b)))
            expenses[x].append(cost)
            predicted[x].append(mean)
            fr = int(t[h]/delta)
            corr[fr-1] += (cost-mean)/(delta*fr)
            b = [v+w for v, w in zip(b, pieces)]
        assert sum(expenses[x]) == delta*dot(tails(b), tails(b))
        Z = [z*int(all(x[:j])) for j, z in enumerate(a)]
        first = delta*dot(range(1, d+1), b)
        assert first == sum(u[j]*(Z[j+1]-Z[j]) for j in range(N))
        assert first == u[-1]*Z[-1]-u[0]*Z[0]+sum(
            (u[j]-u[j+1])*Z[j+1] for j in range(N-1))
        coeff[x] = [v+w for v, w in zip(b, corr)]
        assert delta*dot(range(1, d+1), coeff[x]) == first+sum(expenses[x])-sum(predicted[x])
        slopes[x] = interpolation(coeff[x], delta)
    # Exhaust every conditioned prefix and every possible set of forced hits.
    for j in range(N):
        h = max(0, j-m)
        for prefix in product((0, 1), repeat=h):
            assert sum(prob[x]*(expenses[x][j]-predicted[x][j])
                       for x in paths if x[:h] == prefix) == 0
    for marks in paths:
        rows = [x for x in paths if not dot(x, marks)]
        budget = int(dot(t, marks)/delta)
        for k in range(budget, d):
            assert sum(prob[x]*coeff[x][k] for x in rows) == 0
    assert slopes[(1,)*N] > 0
    assert sum(prob[x]*slopes[x] for x in paths) <= 0
    return len(paths)


def laplace(q, m):
    # Simpson quadrature, used only to illustrate the formula in the paper.
    powers = [q**i for i in range(1, m+1)]
    def f(u):
        return exp(-u)*prod(q+(1-q)*exp(-a*u) for a in powers)
    n = 4096
    step = 32/n
    total = f(0)+f(32)
    total += sum((2 if i % 2 == 0 else 4)*f(i*step) for i in range(1, n))
    return total*step/3


def limit_examples():
    for m in range(1, 8):
        q = .75
        value = sum(q**(m-sum(J))*(1-q)**sum(J) /
                    (1+sum(v*q**i for i, v in enumerate(J, 1)))
                    for J in product((0, 1), repeat=m))
        assert abs(laplace(q, m)-value) < 1e-8
    buf = io.StringIO()
    table = csv.writer(buf, lineterminator='\n')
    table.writerow(['q', 'm', 'kappa_over_log_ratio', 'prime_coefficient_per_theta'])
    euler = .57721566490153286061
    for q, m in [(.5, 24), (.75, 64), (.9, 180), (.95, 360), (.98, 900), (.99, 1800)]:
        k = (1-q)/q*laplace(q, m)/log(1/q)
        table.writerow([q, m, f'{k:.7f}', f'{exp(euler)*k/2:.7f}'])
    target = Path(__file__).with_name('limits.csv')
    if sys.argv[1:] == ['--write']:
        target.write_text(buf.getvalue())
    assert target.read_text() == buf.getvalue()
    print('Quadrature agrees with seven direct expectations. Checked six rows of limits.csv.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    count = bands([Q(1, 2)]*4, 2)
    count += bands([Q(2, 3), Q(3, 5), Q(7, 10), Q(4, 7)], 3)
    count += bands([Q(3, 4)]*5, 2)
    print('Exact arithmetic passed on', count, 'columns across three band models.')
    limit_examples()
    print('All finite tests passed.')
