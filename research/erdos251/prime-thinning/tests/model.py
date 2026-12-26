"""Integer arithmetic shared by the finite checks."""
from math import isqrt
from pathlib import Path
import sys


def primes(limit):
    table = bytearray([1])*(limit+1)
    table[:2] = b'\0\0'
    for i in range(2, isqrt(limit)+1):
        if table[i]:
            table[i*i::i] = bytes((limit-i*i)//i+1)
    return [i for i, flag in enumerate(table) if flag]


def fold(a, b=2):
    u = 0
    for x in a:
        u = b*u+x
    return u


def cover(k):
    return 68*((k+2)**2+2*(k+2)+3)


def verify(name, text):
    path = Path(__file__).with_name(name)
    if sys.argv[1:] == ['--write']:
        path.write_text(text)
    assert path.read_text() == text, f'Failed to reproduce {name}'


def main():
    p = primes(200_000)
    count = 0
    for base in (2, 3, 6, 10):
        for size in range(2, 15):
            for start in (0, 31, 100, 257, 1000, 4000, 10000):
                a = p[start:start+size]
                values = [fold(a[:u]+a[u+1:], base) for u in range(size)]
                for j in range(size):
                    for k in range(j+1, size):
                        word = fold([a[i+1]-a[i] for i in range(j, k)], base)
                        assert values[j]-values[k] == word*base**(size-1-k)
                        assert word % base == (a[k]-a[k-1]) % base
                        count += 1
    print(f'Checked {count} omission pairs in four coefficient bases.')


if __name__ == '__main__':
    main()
