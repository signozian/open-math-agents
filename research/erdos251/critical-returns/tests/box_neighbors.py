"""Compute adjacent fractions whose first mediant meets the tail interval."""
from pathlib import Path
from math import gcd

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root=Path(__file__).resolve().parents[1]
N=1<<20
Q=1<<82025


def word():
    flags=bytearray(b'\1')*N
    for t in range(2,1025):
        for m in range(2*t,N,t):
            flags[m]=0
    W=k=0
    for t in range(2,N):
        if flags[t]:
            W=2*W+t
            k+=1
    assert k==82025
    return W


def neighbors(W,H):
    a,b,c,d=W//Q,1,W//Q+1,1
    A,C=W-Q*a,Q*c-W
    count=0
    while True:
        if A>C:
            j=(A-1)//C
            a+=j*c
            b+=j*d
            A-=j*C
        elif C-A>(b+d)*H:
            j=(C-d*H-1)//(A+b*H)
            c+=j*a
            d+=j*b
            C-=j*A
        else:
            break
        assert j>=1
        count+=1
    assert b*c-a*d==1 and Q*a<W*b and (W+H)*d<Q*c
    assert W*(b+d)<=Q*(a+c)<=(W+H)*(b+d)
    assert gcd(a+c,b+d)==1
    print(count,'moves, denominator bits',(b+d).bit_length(),b.bit_length(),d.bit_length())
    print('Scaled by 10^30 relative to 2^40993, rounded down', ((b+d)*10**30)>>40993)
    return a,b,c,d


if __name__=='__main__':
    P=word()
    for m in (1,2):
        a,b,c,d=neighbors(m*P,m<<38)
        print('Mediant tail floor',(a+c)*Q//(b+d)-m*P)
