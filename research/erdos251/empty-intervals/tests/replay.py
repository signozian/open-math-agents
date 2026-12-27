"""A third check on the first fifteen rows, using standard Python only.

The generating and verifying C++ programs deliberately use different
assemblies of short groups. Here the word is built by combining complete
1024-term pieces with arbitrary-precision arithmetic.
"""
from pathlib import Path
from math import isqrt
from csv import reader
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def small_primes(limit):
    flags = bytearray(b'\1') * limit
    flags[:2] = b'\0\0'
    for p in range(2, isqrt(limit-1)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-1-p*p)//p+1)
    return [i for i in range(limit) if flags[i]]


def word(primes):
    total = 0
    for start in range(0, len(primes), 1024):
        block = primes[start:start+1024]
        total = (total << len(block)) + sum(q << i for i, q in enumerate(reversed(block)))
    return total


def test(w, c, length, k):
    modulus = 2**length
    r = w*c % modulus
    gap = min(r, modulus-r)
    valid = c > 0 and c*2**88 < gap and (gap+c*2**88)*2**k < modulus
    return valid, gap.bit_length()


def main():
    rows = list(reader(Path(__file__).with_name('range.csv').open()))
    primes = small_primes(8_000_000)
    cursor = 1
    with Path(sys.argv[1]).open('rb') as stream:
        for j in range(4, 9):
            for a in [3, 4, 5]:
                row = [int(item) for item in rows[cursor]]
                u = a*2**j
                k, start, length = 57*u, 251*u, 114*u+256
                data = stream.read(k//8+16)
                assert len(data) == k//8+16
                c = int.from_bytes(data, 'little')
                labels = primes[start:start+length]
                assert len(labels) == length
                value = word(labels)
                ok, bits = test(value, c, length, k)
                assert ok and row == [u, k, start, length, labels[0], labels[-1], c.bit_length(), bits]
                assert not test(value, 0, length, k)[0]
                assert not test(value, 1, length, k)[0]
                assert not test(value+2**(length//2), c, length, k)[0]
                cursor += 1
    print('15 rows reproduced using Python integers, with three negative controls each.')


if __name__ == '__main__':
    main()
