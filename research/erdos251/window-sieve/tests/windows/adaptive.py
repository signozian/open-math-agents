"""Exact postselected tests of Dichotomy251.single_trial_iff on finite bands.
The selected width uses an upper bound from LATER primes. This is separate
from the fixed-width test in forecast.py, which is chosen before observation.
"""
from argparse import ArgumentParser
from fractions import Fraction
from response import multiplier
from short_check import primes_count


def state_word(P,n,k):
    return sum((P[n+i+1]-P[n+i]) << (k-1-i) for i in range(k))


def potential(t):
    if t<=0:
        return Fraction(0)
    if 3*t<=2:
        return t
    if t<=2:
        return Fraction(4,3)-Fraction(3,8)*(2-t)**2
    return Fraction(4,3)


def measure(P,j,full_checks):
    N=1<<j
    c=2*j+16
    m=multiplier(j)
    next_m=multiplier(j+1)
    Qc=1<<c
    def upper():
        w=state_word(P,N,c)
        for e in range(N,2*N+2*j+32):
            yield w+100*(e+c+8)**2
            w=2*w+P[e+c+1]-P[e+c]-(P[e+1]-P[e])*Qc
    caps=list(upper())
    high=zeros=total_k=max_k=0
    for i in range(N):
        n=N+i
        m2=next_m if i==N-1 else m
        bound=64*m*m2
        k,w,Q=0,0,1
        while bound*caps[i+k] > Q*Qc:
            w=2*w + P[n+k+1]-P[n+k]
            k+=1
            Q*=2
        e=n+k
        g=P[e+1]-P[e]
        R=Q-(m*w)%Q
        # The argument v of predict is (2*R-m*g)/m, a=Q/(16*m*m2).
        # A valid width bounds the true height. The forecast itself can still vanish.
        v=2*R-m*g
        if v<=0 or 8*m2*(v-m)>=Q:
            zeros+=1
        if 8*m2*R>Q:
            high+=1
        total_k+=k
        max_k=max(max_k,k)
        if i<full_checks:
            assert w==state_word(P,n,k)
            for trial in range(k+1):
                e0=n+trial
                exact=Fraction(state_word(P,e0,c)+100*(e0+c+8)**2,Qc)
                assert (4*exact<=Fraction(1<<trial,16*m*m2))==(k==trial)
            a=Fraction(Q,16*m*m2)
            v1=Fraction(v,m)
            value=a*(potential(v1/a)-potential((v1-1)/a))
            assert 0<=value<=1
            assert (value==0)==(v<=0 or 8*m2*(v-m)>=Q)
            if 8*m2*R>Q:
                assert value==0
    assert high<=zeros<=N
    return j,c,N,total_k,max_k,zeros,high


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--last',default=20,type=int)
    ap.add_argument('--full-checks',default=24,type=int)
    args=ap.parse_args()
    P=primes_count(4*2**args.last+1)
    print('j,c,N,total_width,max_width,zero_at_next_prime,above_one_eighth')
    for j in range(8,args.last+1):
        print(*measure(P,j,args.full_checks),sep=',',flush=True)
