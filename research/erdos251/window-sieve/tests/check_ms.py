"""Finite tests of the exact identities in the one-extra-shift argument.
No estimates on asymptotic prime correlations are assumed or tested here.
"""
from cmath import exp
from fractions import Fraction as F
from math import gcd, pi, prod, isqrt

P = (2,3,5,7)
period = prod(P)


def root(n,q):
    return exp(2j*pi*(n%q)/q)


def units(q,B):
    return [v for v in range(q) if all(gcd(v+h,q)==1 for h in B)]


def factors(q):
    return [p for p in P if q%p==0]


def close(a,b):
    assert abs(a-b)<2e-10,(a,b)


def local(B,h,p):
    residues={b%p for b in B}
    return F(p,p-1)*(1-F(int(h%p not in residues),p-len(residues)))


def crt():
    count=0
    for B in [(0,), (0,2), (0,2,6), (0,6,12,18,30,36)]:
        allowed=units(period,B)
        right=units(period,(0,))
        R=[]
        for h in range(period):
            actual=F(period*sum(gcd(v+h,period)==1 for v in allowed),len(right)*len(allowed))
            expected=prod(local(B,h,p) for p in P)
            assert actual==expected
            R.append(expected)
            count+=1
        assert sum(R)==period
        for q in range(1,period+1):
            if period%q: continue
            left=units(q,B)
            right=units(q,(0,))
            for a in range(q):
                if gcd(a,q)!=1: continue
                u=sum(root(a*v,q) for v in right)/len(right)
                close(u,F((-1)**len(factors(q)),len(right)))
                b=sum(root(a*v,q) for v in left)/len(left)
                ref=sum(y*root(a*h,q) for h,y in enumerate(R))/period
                close(ref,b.conjugate()*u)
                count+=1
    print('CRT reference laws and Fourier means:',count)


def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))


def sliding():
    cases=0
    for X,Y in [(31,7),(79,19),(127,16)]:
        I=range(X+1,2*X+1)
        T=range(X+1-Y,2*X)
        B=(0,2)
        pr={n:int(prime(n)) for n in I}
        scale=F(X,sum(pr.values()))
        A={n:17*int(all(prime(n+b) for b in B)) for n in I}
        W={n:scale*p for n,p in pr.items()}
        assert sum(W.values())==X
        for q in range(1,min(22,X)):
            if period%q: continue
            prim=units(q,(0,))
            allowed=units(q,B)
            mu=(-1)**len(factors(q))
            U=F(mu,len(prim))
            errors=[]
            recover=[0j]*q
            for a in range(q):
                def local_sum(f,t):
                    return sum(f.get(n,0)*root(n*a,q) for n in range(t+1,t+Y+1))/Y
                As=[local_sum(A,t) for t in T]
                Ps=[local_sum(W,t) for t in T]
                close(sum(As)/X,sum(A[n]*root(n*a,q) for n in I)/X)
                bc=sum(root(n*a,q) for n in allowed)/len(allowed)
                for residue in range(q):
                    recover[residue]+=(sum(As)/X-bc)*root(-residue*a,q)/q
                if gcd(a,q)!=1: continue
                left=sum(v.conjugate()*p for v,p in zip(As,Ps))/X
                right=sum((Y-abs(h))*root(h*a,q)*
                    sum(A[n]*W.get(n+h,0) for n in I) for h in range(1-Y,Y))/(Y*Y*X)
                close(left,right)
                energy=sum(abs(p-U)**2 for p in Ps)/X
                err=sum(abs(p)**2 for p in Ps)/X
                errors.append((Ps,energy,err))
                # Test the inversion inequality at the actual finite sample.
                c=F(sum((Y-abs(h))*(X-abs(h)) for h in range(1-Y,Y)),Y*Y*X)
                rhs=abs(left-c*bc.conjugate()*U)+sum(abs(v)*abs(p-U)
                    for v,p in zip(As,Ps))/X
                assert abs(sum(As)/X-c*bc)/q <= rhs+2e-10
                cases+=1
            for i,t in enumerate(T):
                close(sum(s[i] for s,_,_ in errors),mu*sum(W.get(n,0)
                    for n in range(t+1,t+Y+1))/Y)
            close(sum(v for _,v,_ in errors),sum(e for _,_,e in errors)
                  -2*U*mu+len(prim)*U*U*F(len(T),X))
            for r in range(q):
                expected=F(sum(A[n] for n in I if n%q==r),X)-F(int(r in allowed),len(allowed))
                close(recover[r],expected)
    print('sliding Fourier, projection and progression tests:',cases)


if __name__=='__main__':
    crt()
    sliding()
