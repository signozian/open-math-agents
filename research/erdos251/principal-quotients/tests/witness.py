"""Sharpness witness for the logarithmic lower bound on the true sum."""
from math import isqrt
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def prefix(N):
    size = max(1_000_000,14*N)
    ok = bytearray(b'\x01')*size
    for p in range(2, isqrt(size)+1):
        if ok[p]:
            ok[p*p::p] = bytes((size-1-p*p)//p+1)
    labels = [j for j in range(2, size) if ok[j]][:N]
    assert len(labels) == N
    P = 0
    for j in labels:
        P = 2*P+j
    return P


def main():
    N = 65536
    value = prefix(N)
    F = 2**N
    x, y = F, value%F
    a, b = 0, 1
    for _ in range(16441):
        v, z = divmod(x, y)
        x, y = y, z
        a, b = b, a+v*b
    assert x//y == 973919 and b.bit_length() == 28306
    file = Path(__file__).with_name('witness.hex')
    if sys.argv[1:] == ['--write']:
        file.write_text(hex(b)+'\n')
    assert file.read_text() == hex(b)+'\n'
    num = (b*value+F//2)//F
    gap = abs(num*F-b*value)
    margin = b*100*(N+2)**2
    assert 34*b.bit_length()*b*(gap+margin) < F
    assert 35*b.bit_length()*b*(gap-margin) > F
    print('Verified the 28,306-bit witness by direct prime enumeration.')
    print('The integer coefficient 34 fails already at this multiplier.')


if __name__ == '__main__':
    main()
