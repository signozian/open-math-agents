"""Direct exact reconstruction of the first 8192 unrounded bases."""
from pathlib import Path
import sys
from margins import primes


def coefficient(f):
    code = f.read(1)[0]
    size = code % 128
    buf = f.read(size)
    assert len(buf) == size and size <= 63 and code != 128
    return int.from_bytes(buf, 'little') * (-1 if code >= 128 else 1)


def check(f):
    P = primes()
    q, w, r, z = 1, 0, 0, 1
    word = 0
    for n in range(1, 8193):
        word = 4*word+2*P[2*n-2]+P[2*n-1]
        a, b, c, d = [coefficient(f) for _ in range(4)]
        assert abs(a*d-b*c) == 1
        q, w, r, z = q*a+w*c, q*b+w*d, r*a+z*c, r*b+z*d
        if n < 64:
            continue
        R = 2**n
        H = P[2*n+6]
        U, V = q*word+r*R*R, w*word+z*R*R
        assert abs(q*V-w*U) == R*R
        assert 4*max(abs(q), abs(w)) <= H**3*R
        assert 4*H*max(abs(U), abs(V)) <= R
    print('Direct integer check passed for every basis from 64 to 8192.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    with Path(sys.argv[1]).open('rb') as data:
        check(data)
