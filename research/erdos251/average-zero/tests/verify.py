"""Cross-check the two exact scans, the archive summaries and the local bands."""
from fractions import Fraction
from pathlib import Path
from random import Random
import os
import sys

import averages as av
import short
import local
import test_survey

root = Path(__file__).resolve().parent


def compare(name,series):
    lines = (root/name).read_text().splitlines()
    other = list(series)
    assert len(other) == len(lines), (name,len(lines),len(other))
    for i,(expected,actual) in enumerate(zip(lines,other),1):
        assert actual == expected,(name,i,expected,actual)
    print(f'Confirmed {name} with {len(lines)-1} rows.',flush=True)


def check_first():
    rng = Random(251)
    for j in range(6000):
        q = 1<<rng.randrange(7,22)
        z = rng.randrange(1,q,2)
        eps = rng.randint(1,min(q//16,1<<10))
        D = rng.randint(1,min(q//(2*eps)-1,3000))
        ans = av.first_hit(z,q,eps,D)
        obs = [] if ans is None else list(range(ans[0],ans[0]*ans[1]+1,ans[0]))
        target = [m for m in range(1,D+1) if min(z*m%q,-z*m%q)<=eps]
        assert target == obs
    print('Confirmed 6,000 Euclidean searches against direct enumeration.',flush=True)


def crosscheck():
    assert short.validate()
    print('Matched every mask and multiplier for all four inputs at lengths 16 to 20.',flush=True)
    n = 23
    p = av.prime_data(2*n+1)
    D = av.data(p,n)[0]
    all_pairs = set(av.members(p,n))
    back_pairs = {(A,m) for m,e,As in short.search(p,n,1,D,True) for A in As}
    assert all_pairs == back_pairs and len(all_pairs)==2
    assert all(m==331 and A.bit_count()==4 for A,m in all_pairs)
    assert av.data(p,n)[2:] == short.factors(p,n)
    print('Matched the two nonempty prime-list hits at length 23.',flush=True)
    for mode in ('P','A','B','C'):
        for n in range(10,14):
            p = av.examples(mode,n)
            assert av.data(p,n)[2:] == short.factors(p,n)
            expected=set()
            for A in range(1<<n):
                labels=[v for i,v in enumerate(p[:2*n]) if i>=n or not (A>>i)&1]
                z=av.word(labels)
                q=1<<len(labels)
                for m in range(1,64):
                    if min(m*z%q,-m*z%q)*(8<<n)<=q:
                        expected.add((A,m))
            observed={(A,m) for m,e,As in short.search(p,n,1,63,True) for A in As}
            assert observed==expected,(mode,n,len(observed),len(expected))
    print('Checked the backward scan by direct products over 16 small instances.',flush=True)


def margins():
    assert 4**12 < 32*3**12
    assert Fraction(2,3)**12 * 2**7 < 1
    assert Fraction(8,9)**6 * 2 < 1
    assert Fraction(101,100)**4 * Fraction(8,9) < Fraction(15,16)
    assert 15500 * 6931471808 < 10752*10**10
    assert (2**14)*8*2**(7400-7235)+32 < 2**(7400-7200)
    assert (2**12)*6+32 < 2**(1053-1024)
    assert 14720*262143 == 3858744960
    for i in range(1,10000):
        r=Fraction(i,10000)
        w=(1-r)/(1+2*r)
        b=9*((3+2*r)**(-2)-r*r*(1+4*r)**(-2))
        assert w <= (1-min(r,Fraction(1,16)))*b
    print('Checked the numerical margins and 9,999 clipped profile values.',flush=True)


if __name__ == '__main__':
    if not __debug__:
        sys.exit('Python assertions must be enabled')
    os.chdir(root)
    test_survey.summary()
    margins()
    check_first()
    compare('averages.csv',av.rows())
    compare('short.csv',short.rows(range(16,34)))
    compare('local.csv',local.rows())
    crosscheck()
    print('All standard checks passed. The large survey has a separate runner.')
