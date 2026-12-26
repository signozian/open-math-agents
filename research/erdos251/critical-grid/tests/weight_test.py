"""Full mask checks on translated lattices, with no floating-point tests."""
from fractions import Fraction as Q
from math import prod
from profile import weights,report,ppm
from collections import defaultdict
import sys


def data(p,n):
    w,b=weights(p,n)
    alt=[]
    for i,x in enumerate(w):
        r=b[i+1]/(2*b[i])
        f=9/(3+2*r)**2-9*r*r/(1+4*r)**2
        assert f>=(1+r/4)*x
        assert (x+Q(3,4))**8*(2*r)**3<=1-(2*r-1)**2/6561
        assert (x+Q(1,2))**2*(2*r)<=(Q(3,4))**2
        alt.append(f)
    q=prod(z.denominator for z in w)
    s=prod(z.denominator for z in alt)
    tail=0
    for v in p[n:2*n]:tail=2*tail+v
    def go(i,horner,hits,k,l):
        if i==n:
            yield (((horner<<n)+tail)<<hits,hits,k,l)
            return
        yield from go(i+1,horner*2+p[i],hits,k*w[i].denominator,l*alt[i].denominator)
        yield from go(i+1,horner,hits+1,k*w[i].numerator,l*alt[i].numerator)
    a=list(go(0,0,0,1,1))
    assert len(a)==1<<n
    assert sum(t[2] for t in a)==prod(u.numerator+u.denominator for u in w)
    return a,b[0],q,s


def scan(p,n,kind):
    words,b,q,s=data(p,n)
    mod=1<<(2*n)
    rad=1<<(n-3)
    # Every listed phase is tested on a closed circular arc. The
    # arithmetic progression of phase starts includes each possible
    # finite-window maximizer by sliding to the first occupied site.
    inv=pow(words[1][0]>>words[1][1],-1,mod)
    for d in [1,3,24,37,2**(n//2),inv]:
        unit=d&(-d)
        a=sorted(((d*x)%mod,x,e,j,k) for x,e,j,k in words)
        count=0
        zero=0
        split=defaultdict(set)
        for t,x,e,j,k in a:
            if e and min(t,mod-t)<=rad:
                count+=1
                zero+=j
                split[e].add(unit*x%mod)
        assert all(len(k)==1 for k in split.values())
        if d==inv:assert count>0
        length=len(a)
        a=a+[(t+mod,x,e,j,k) for t,x,e,j,k in a]
        r=live=alt=best=boost=0
        by={}
        for i in range(length):
            while r<i+length and a[r][0]-a[i][0]<=2*rad:
                t,x,e,j,k=a[r]
                live+=j
                alt+=k
                h,m=by.get(e,(unit*x%mod,0))
                assert h==unit*x%mod
                by[e]=h,m+1
                r+=1
            best=max(best,live)
            boost=max(boost,alt)
            t,x,e,j,k=a[i]
            live-=j
            alt-=k
            h,m=by[e]
            if m==1:del by[e]
            else:by[e]=h,m-1
        assert Q(best,q)<=Q(boost,s)<=1+4*d*b
        yield [kind,n,d,unit,count,zero==0,ppm(Q(zero,q)),ppm(Q(best,q)),ppm(Q(boost,s))]


def run():
    primes=[i for i in range(2,200) if all(i%j for j in range(2,i))]
    odd=list(range(1,81,2))
    rows=[]
    for n in [6,8,10,12,14,16]:
        for p,name in [(primes,'prime'),(odd,'odd')]:rows.extend(scan(p,n,name))
    report('weights.csv','input n d dyadic_part zero_nonempty_count empty_hit_set zero_mass_floor max_all_floor max_boost_floor',rows)
    assert any(row[5] for row in rows) and any(not row[5] for row in rows)
    print('72 exact shifted-grid scans passed.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
