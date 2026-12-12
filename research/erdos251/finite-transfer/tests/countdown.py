"""Finite samples of the past-only residue rule, with illustrative lengths."""
import sys, csv
from math import isqrt


def primes(y):
    f=bytearray([1])*(y+1)
    f[:2]=bytes(2)
    for k in range(2,isqrt(y)+1):
        if f[k]:f[k*k::k]=bytes((y-k*k)//k+1)
    return [k for k,b in enumerate(f) if b]


def sample(P,e,j):
    X=1<<j
    k=j.bit_length()+j.bit_length().bit_length()+2
    q=1<<k
    d=2
    step=0
    for i in range(e-k,e):
        step=2*step+(P[i+1]-P[i])
    step%=q
    counts=[0,0,0]
    tests=0
    for y in range(X+1,2*X+1):
        if y>=P[e+1]:
            e+=1
            step=(2*step+P[e]-P[e-1])%q
        assert P[e]<=y<P[e+1]
        r=q-d*(2*step+y-P[e])%q
        if y< X+2000 or y%257==0:
            # Equivalent expression in the preceding prime positions.
            alt=(y+sum(P[e-i]<<i for i in range(k)))%q
            assert r==q-d*alt%q
            tests+=1
        counts[0]+=r<=6
        counts[1]+=r<=18
        counts[2]+=r<=42
    return e,[j,X,k,*counts,tests]


def main():
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["j","origins","k","low_h1","low_h3","low_h7","identity_checks"])
    prime=primes((1<<23)+10000)
    e=0
    while prime[e+1]<=1<<10:
        e+=1
    for j in range(10,23):
        e,row=sample(prime,e,j)
        out.writerow(row)


if __name__=="__main__":main()
