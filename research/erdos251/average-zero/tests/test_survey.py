"""Audit the released survey summary and the regenerated witness stream."""
from array import array
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

L = 14720
K = 7296
SCALE = 2 ** 20
BLOCKS = 262144
V = 2 ** L
STREAM_HASH = 'bf1fd2a731f761f3e0a011da0148a1c9d7b4bd0411e64fef11e386aa7cc6bf29'


def summary():
    assert __debug__
    rows = Path(__file__).with_name('cover.csv').read_text().splitlines()
    assert len(rows) == 16
    prev = 0
    for j, row in enumerate(rows, start=1):
        seen, valid, end, p, charge, floor = map(int, row.split(','))
        assert seen == valid == 16384*j and end == seen*L
        assert end < p < 2**37
        assert charge//SCALE == floor and 0 < charge-prev <= 16384*SCALE//16
        prev = charge
    assert (end,p,prev) == (3858759680,93441173473,11849671670)
    assert prev-300*(SCALE//16) > 10752*SCALE
    assert 300*L >= 2**22 and end+13 < 2**32
    assert 45056*(2*45056+256) < 2**32
    print('Verified the 16 cumulative rows and the clipped cost after the initial exclusion.')


def labels(count):
    limit = 6000000
    sieve = bytearray([1])*limit
    for t in range(2,isqrt(limit)+1):
        if sieve[t]:
            sieve[t*t::t] = bytes(1+(limit-1-t*t)//t)
    result = array('I')
    for n in range(2,limit):
        if sieve[n]:
            result.append(n)
            if len(result) == count:
                return result
    raise ValueError("Not enough primes for the independent prefix check")


def fold(seq):
    if len(seq)<64:
        ans = 0
        for n in seq:
            ans = 2*ans+n
        return ans
    r = len(seq)//2
    return (fold(seq[:r]) << (len(seq)-r)) + fold(seq[r:])


def check(data):
    assert data.stat().st_size == BLOCKS*(K//8)
    digest = sha256()
    with data.open('rb') as f:
        for part in iter(lambda:f.read(1<<20),b''):
            digest.update(part)
    assert digest.hexdigest() == STREAM_HASH
    first = 20
    p = labels(first*L+13)
    with data.open('rb') as f:
        for j in range(first):
            c = int.from_bytes(f.read(K//8),'little')
            assert 0<c<2**K
            word = fold(p[j*L:(j+1)*L])
            u = (c*word+V//2)//V
            dist = abs(c*word-V*u)
            assert c*2**80 < dist and 2**K*(dist+c*2**80)<V
    print(f'Checked the complete stream digest and {first} full unreduced Horner words.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    summary()
    if len(sys.argv)>1:
        check(Path(sys.argv[1]))
