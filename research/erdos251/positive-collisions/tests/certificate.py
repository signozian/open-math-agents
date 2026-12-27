"""Check one concrete positive collision, including the local prime enumerations."""
from math import gcd,prod
from fractions import Fraction as F
from pathlib import Path
import json

if not __debug__:
    raise RuntimeError('Enable assertions.')

def primes_checked(data):
    good={2}
    for key in sorted(data,key=int):
        p=int(key)
        a,fac=data[key]
        assert p>2 and 1<a<p and p not in good
        assert all(q in good and 0<k<=64 for q,k in fac)
        assert prod(q**k for q,k in fac)==p-1
        assert pow(a,p-1,p)==1
        for q,k in fac:
            assert gcd(pow(a,(p-1)//q,p)-1,p)==1
        good.add(p)
    return good


def check_block(values,good):
    assert len(values)==256
    assert all(x in good for x in values)
    assert all(x<y for x,y in zip(values,values[1:]))
    seen=set(values)
    small=fermat=0
    for v in range(values[0],values[-1]+1):
        if v in seen:continue
        if any(v%q==0 for q in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47)):
            small+=1
        else:
            assert any(pow(a,v-1,v)!=1 for a in range(2,80)),v
            fermat+=1
    print('Consecutive labels',values[0],values[-1],len(values),small,fermat)
    return small+fermat


def logs(x):
    y=F(x-1,x+1)
    lo=sum(2*y**j/j for j in range(1,202,2))
    return lo,lo+2*y**203/(203*(1-y*y))


def word(a):
    return sum(p<<(len(a)-i-1) for i,p in enumerate(a))


def verify(file,b,short):
    data=json.loads(Path(__file__).with_name(file).read_text())
    primes=primes_checked(data['certificates'])
    x,y,z=(data[k] for k in ('first','second','single'))
    assert {x,y,z}<=primes
    left,right=data['left'],data['right']
    bad=check_block(left,primes)+check_block(right,primes)
    X=10**18
    hi=X+46*10**9
    assert X<left[0]<left[-1]<right[0]<right[-1]<hi
    nprime=right[0]
    # The factorial lower bound and the iterated binomial upper bound.
    N=X-10
    assert N%30==0 and all(i-i//2-i//3-i//5+i//30 in (0,1) for i in range(30))
    a=sum(logs(k)[0]/k for k in (2,3,5))-logs(30)[1]/30
    upperlog=18*logs(10)[1]
    nlo=22*10**15
    assert a*N-1-3*upperlog>nlo*upperlog
    v=hi
    upper=0
    while v>1:
        upper+=v
        v=(v+1)//2
    nhi=2**50+upper//50
    assert 2**114<=nlo*nprime<=nhi*nprime<2**115
    assert b in (105,113)
    assert right[0]-left[0]<=nlo//64
    # Each auxiliary prime has rank at least b-2 and precedes the two blocks.
    assert sum(1 for p in primes if p<z)>=b-2
    assert 79*nprime<100*x<81*nprime
    assert 91*nprime<100*y<93*nprime
    assert 18*nprime<100*z<70*nprime
    D=(word(left[:b])-2*word(right[:b-1]))%(2**b)
    assert D==data['score']==2*x+y-2*z
    assert 6*nprime<=5*D and 10*D<=21*nprime
    # The deleted coordinates elsewhere need not be enumerated.
    assert (word(left[:b])-2*word(right[:b-1])-(2*x+y-2*z))%2**b==0
    # Independently enclose the fractional part of (2^e-2^f) S.
    scale=2**256
    t=(word(left)-word(right))%scale
    error=100*(hi+2)**2
    assert error<2**127 and error<t<scale-error
    low,high=F(t-error,scale),F(t+error,scale)
    print('Primality certificates',len(primes)-1,'composite witnesses',bad)
    print('Rank interval',nlo,nhi,'word lengths',b,b-1)
    print('Shifted window residue',D,'exact triple',x,y,z)
    print('Normalized positive displacement enclosed in',float(low),float(high))
    print('Certified denominator lower bound',high.denominator//high.numerator)
    if short:
        # The rank bound leaves only two possible values of floor(log2 n).
        assert nlo.bit_length()==55 and nhi.bit_length()==56
        for width in [220,224]:
            diff=(word(left[:width])-word(right[:width]))%(1<<width)
            assert (1<<width) <= 2*nlo*diff <= 2*nhi*diff <= 9*(1<<width)
            print('Formal window',width,'residue',diff)
        assert nlo*low>=1 and nhi*high<=4
        print('True scaled difference',float(nlo*low),float(nhi*high))
    return D


if __name__=='__main__':
    verify('witness.json',105,False)
    verify('second.json',113,True)
