"""Ordinary integer arithmetic for the zero and parity tests."""
from math import isqrt
from itertools import islice
from collections import Counter

if not __debug__:
    raise RuntimeError('Enable assertions.')

def primes(n):
    end=24*n
    mask=bytearray([1])*(end+1)
    mask[:2]=bytes(2)
    for p in range(2,isqrt(end)+1):
        if mask[p]:mask[p*p::p]=bytes((end-p*p)//p+1)
    ps=list(islice((v for v in range(end+1) if mask[v]),n))
    assert len(ps)==n and ps[0]==2
    return ps

def gaps(ps):
    return [b-a for a,b in zip(ps,ps[1:])]

def factor(Q):
    a,k=1,1
    while a*(k+1)<=Q.bit_length():
        k+=1
        a*=k
    return a

def word(g,i,k):
    assert 0<=i<=i+k<=len(g)
    return sum(g[i+j]<<(k-1-j) for j in range(k))

def center(x,v):
    return (x+v//2)%v-v//2

def read(x,v):
    return (4*x+v)//(2*v)

def direct(g,Q,a,i,t):
    K=6*Q
    v=1<<K
    m=a*t
    w=word(g,i,K)
    z=word(g,i+1,K)
    assert z==2*w+g[i+K]-v*g[i]
    C0=2*m*w-v*read(m*w,v)
    C1=2*m*z-v*read(m*z,v)
    assert C0==center(2*m*w,v) and C1==center(2*m*z,v)
    D=C1-2*C0
    carry=(2*m*g[i+K]-D)//v
    assert abs(carry)<=1 and (abs(carry)==1)==bool(read(m*z,v)%2)
    return D

def floor_sum(n,v,u,b):
    """Sum floor((u*i+b)/v) for 0 <= i < n by transposition."""
    ans=0
    while True:
        a,u=divmod(u,v)
        c,b=divmod(b,v)
        ans+=a*n*(n-1)//2+c*n
        y=u*n+b
        if y<v:return ans
        n,b=divmod(y,v)
        v,u=u,v

def odd_count(T,v,u):
    """The exact number of odd nearest integers at 1 <= t <= T."""
    b=4*u+v
    return floor_sum(T,2*v,4*u,b)-2*floor_sum(T,4*v,4*u,b)

def check():
    for v in range(1,40):
        for u in range(80):
            for T in (1,3,7,20):
                expected=sum(read(t*u,v)%2 for t in range(1,T+1))
                assert odd_count(T,v,u)==expected
    Q=32
    ps=primes(23*Q)
    g=gaps(ps)
    found=False
    for seq in (g,[2]*len(g)):
        for a in (1,factor(Q),373,2**(3*Q)):
            for i in (0,45,97,16*Q-1):
                for t in (1,2,9,23,4*2**Q):
                    val=direct(seq,Q,a,i,t)
                    V=2**(6*Q)
                    w=word(seq,i+1,6*Q)
                    bit=read(t*a*w,V)%2
                    if seq is g:found|=bool(bit)
                    else:assert bit==0
                    for j in range(16*Q):
                        hit=val==2*t*a*seq[j+6*Q]
                        assert hit==(not bit and seq[j+6*Q]==seq[i+6*Q])
    assert found
    print('Exact rounding, floor sums and signed zero identities passed.')

if __name__=='__main__':check()
