"""Certified integer enclosures for the *normalized* signed excess.
A streaming pass gives the histogram of R and the sum of floors of phi(F).
Optionally check both quantities by rebuilding the words from a direct sieve.
"""
import argparse
from pathlib import Path
from short_check import primes_count

scale = 10**17
unit = 10**12
here=Path(__file__).parent


def multiplier(j):
    f=1
    i=2
    while (f*i)**2<=j.bit_length():
        f*=i
        i+=1
    return f


def direct(p,j,k,Q):
    N=1<<j
    total=0
    count=[0]*Q
    for n in range(N,2*N):
        w,f=0,0
        for i in range(k):
            w=2*w+p[n+i+1]-p[n+i]
            f=2*f+p[n+k+i+1]-p[n+k+i]
        count[Q-w%Q-1]+=1
        total+=scale*f//(Q*j+f)
    return count,total


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--verify-through',default=0,type=int)
    args=parser.parse_args()
    words=(here/'histogram.txt').read_text().splitlines()
    forward=(here/'forward.txt').read_text().splitlines()
    assert len(words)==len(forward)
    primes=primes_count(4*2**args.verify_through+1) if args.verify_through else []
    print('j,k,d,schedule,lower_1e12,upper_1e12')
    for idx,(left,right) in enumerate(zip(words,forward),8):
        j,k,first,last,*v=map(int,left.split())
        rj,N,floorF=map(int,right.split())
        Q=1<<k
        B=last-first+1
        assert j==rj==idx and N==1<<j and len(v)==Q and sum(v)==N
        if j<=args.verify_through:
            assert primes[N]==first and primes[4*N]==last
            assert direct(primes,j,k,Q)==(v,floorF)
        dj=multiplier(j)
        for d in sorted({1,2,3,7,9,13,31,dj}):
            floorU=0
            for r,count in enumerate(v,1):
                u=Q-((Q-r)*d)%Q
                floorU+=count*(scale*u//(d*j+u))
            approx = floorU-floorF-scale*B//(Q*j)
            # Each truncated nonnegative summand has error in [0,1).
            lower=(approx-N-1)*unit//(N*scale)
            upper=-((-(approx+N)*unit)//(N*scale))
            assert 0<upper-lower<=2
            print(j,k,d,int(d==dj),lower,upper,sep=',')


if __name__=='__main__':
    main()
