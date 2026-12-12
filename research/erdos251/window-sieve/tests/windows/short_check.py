"""Reproduce the two sums in R3.H1.R1 using direct finite arithmetic."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt
from collections import Counter


def primes_count(count):
    # The bound only sizes the candidate sieve. Double on demand.
    cap = count * count.bit_length()
    while True:
        sieve = bytearray([1])*((cap+1)//2)
        sieve[0]=0
        for p in range(3,isqrt(cap)+1,2):
            if sieve[p//2]:
                start=p*p//2
                sieve[start::p]=bytes(1+(len(sieve)-1-start)//p)
        if sieve.count(1)+1 >= count:
            break
        cap *= 2
    primes = [2]
    for i, flag in enumerate(sieve):
        if flag:
            primes.append(2*i+1)
            if len(primes) == count:
                return primes


def measure(primes, j):
    N = 1 << j
    k = (j.bit_length()-1) + (j.bit_length().bit_length()-1) + 4
    Q = 1 << k
    B = primes[4*N]-primes[N]+1
    counts = Counter()
    for n in range(N,2*N):
        w = sum((primes[n+i+1]-primes[n+i]) << (k-1-i) for i in range(k))
        counts[Q - w%Q] += 1
    assert sum(counts.values())==N
    total = sum(r*c for r,c in counts.items())
    reciprocal = sum(Fraction(c*Q,N*r+B) for r,c in counts.items())
    return j, k, N, Q, B, total, (reciprocal.numerator * 10**12) // reciprocal.denominator


if __name__ == '__main__':
    ap=ArgumentParser()
    ap.add_argument('--last', default=19,type=int)
    args=ap.parse_args()
    primes=primes_count(4*2**args.last+1)
    print('j,k,N,Q,B,sum_r,floor_1e12_reciprocal')
    for j in range(8,args.last+1):
        print(*measure(primes,j),sep=',')
