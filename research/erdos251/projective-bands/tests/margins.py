"""Verify the two routes to the relative error 2^(-26)."""
from pathlib import Path
from math import isqrt
from csv import reader

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root = Path(__file__).parent


def rows(name):
    with (root/name).open() as f:
        values = reader(f)
        next(values)
        return [tuple(map(int, row)) for row in values]


def direct(p, n, h):
    z = 0
    for i in range(2*n):
        z = 2*z+p[i]
    a, b = 1 << (2*n-1), z % (1 << (2*n-1))
    u, v = 0, 1
    k = (1 << (n-1))*h**4
    assert b % 2 == 1 and 0 < k < a
    den = []
    while v <= k:
        den.append(v)
        m, r = divmod(a, b)
        a, b, u, v = b, r, v, u+m*v
    blocks = 0
    for q in den[::-1]:
        j, k = divmod(k, q)
        blocks += j
    assert k == 0
    return blocks


def primes():
    limit = 400_000
    ok = bytearray(b'\x01')*limit
    for p in range(2, isqrt(limit)+1):
        if ok[p]:
            ok[p*p::p] = bytes(1+(limit-1-p*p)//p)
    return [i for i in range(2, limit) if ok[i]]


def main():
    arc = rows('arcs.csv')
    base = rows('bases.csv')
    p = primes()
    worst_a, worst_b = [], []
    assert len(arc) == 2**14-63
    for j, (n, h, k) in enumerate(arc, 64):
        assert n == j and h == p[2*n+6] and k > 0 and h**4 < 2**n
        assert k * 16 * 2**26 < h**4
        worst_a.append((h**4//(16*k), n))
        if n <= 256 or n in [512, 1024, 2048, 4096, 8192, 16384]:
            assert k == direct(p, n, h)
    assert len(base) == 19
    prev, last_h = 63, 0
    for level, (n, h, num, ppm, i) in enumerate(base, 6):
        assert n == 1 << level and num == n-prev
        assert prev < i <= n and 1 <= ppm <= 1_000_000 and h > last_h
        if n <= 2**14:
            assert h == p[2*n+6]
        else:
            v = 1_000_000*last_h
            assert 338_000_000*ppm < v
            error = 5*ppm*v+4*ppm**2
            assert error*2**26 < v*v
            worst_b.append((v*v//error, level))
        prev, last_h = n, h
    print('Minimum reciprocal error floors:', min(worst_a), min(worst_b))
    print('Uniform relative error below 2^-26 for 16,777,153 ranks.')


if __name__ == '__main__':
    main()
