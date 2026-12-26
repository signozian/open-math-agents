"""Greedy determinant witnesses for finite ordered sublists, in exact arithmetic."""
from fractions import Fraction as Q
from itertools import combinations
from integers import table, primes


def det(matrix):
    a = [list(row) for row in matrix]
    out = Q(1)
    for k in range(len(a)):
        j = next((j for j in range(k, len(a)) if a[j][k]), None)
        if j is None:
            return Q(0)
        if j != k:
            a[k], a[j] = a[j], a[k]
            out *= -1
        out *= a[k][k]
        for j in range(k+1, len(a)):
            t = a[j][k]/a[k][k]
            for l in range(k, len(a)):
                a[j][l] -= t*a[k][l]
    return out


def witness(base, n, keep):
    rows = []
    for ids in combinations(range(n), keep):
        row = [Q(0)]*n
        for j, i in enumerate(ids):
            row[i] = base**(-j-1)
        rows.append(row)
    p = primes(n)
    vals = [sum(x*y for x, y in zip(p, row)) for row in rows]
    reference = rows[0]
    chosen = []
    pivots = []

    def minor(vs, cs):
        return abs(det([[row[i]-reference[i] for i in cs] for row in vs]))

    cur = Q(1)
    while True:
        seen = {}
        for row in rows:
            key = tuple(row[i] for i in pivots)
            if key in seen:
                other = seen[key]
                break
            seen[key] = row
        else:
            break
        j = next(i for i in range(n) if bool(row[i]) != bool(other[i]))
        assert j not in pivots
        pivots.append(j)
        pair = (row, other)
        best = max(pair, key=lambda x: minor(chosen+[x], pivots))
        chosen.append(best)
        scale = minor(chosen, pivots)
        assert scale >= cur*base**(-n)/2
        cur = scale
    return base, n, keep, len(rows), len(set(vals)), len(chosen), cur


if __name__ == '__main__':
    data = [witness(b, n, k) for b in map(Q, ('3/2', '2', '3', '5/2'))
            for n in (6, 8, 10) for k in (2, n//2, n-2)]
    table('minors.csv', 'base length retained masks outputs pivots abs_determinant', data)
    print('Verified', sum(r[-2] for r in data), 'pivot steps in', len(data), 'families.')
