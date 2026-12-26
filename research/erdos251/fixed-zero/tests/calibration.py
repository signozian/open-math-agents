"""Small direct counts and an integral control with persistent early hits."""
from fractions import Fraction
from itertools import combinations
from math import comb, isqrt
from pathlib import Path
from csv import writer
from io import StringIO
import sys


def exact(label, n, k, d):
    size = 2*n-k
    scale = 8 << n
    modulus = 1 << size
    mm = tuple(range(2*n))
    counts = [0]*(k+1)
    for omitted in combinations(mm,k):
        early = sum(i<n for i in omitted)
        if not early:
            continue
        keep = [label[i] for i in mm if i not in omitted]
        w = 0
        for x in keep:
            w = 2*w+x
        a = d*w % modulus
        b = scale*min(a,modulus-a)<=modulus
        # Second evaluation, this time as a weighted sum of Fractions.
        val = sum(Fraction(x,2<<j) for j,x in enumerate(keep))*d
        assert b == (abs(val-round(val)) <= Fraction(1,scale))
        counts[early] += int(b)
    return counts


def check_csv(filename, rows):
    out = StringIO()
    writer(out,lineterminator='\n').writerows(rows)
    file = Path(__file__).with_name(filename)
    if sys.argv[1:]==['--write']:
        file.write_text(out.getvalue())
    assert file.read_text()==out.getvalue()


def run():
    primes = [i for i in range(2,100)
              if all(i%j for j in range(2,isqrt(i)+1))]
    rows = [['input','n','k','d','eligible','hits','one_early','higher']]
    for n in (4,5,7,10):
        for k in (1,2,3):
            for d in (1,3,17,1 << (2*n-k)):
                c = exact(primes,n,k,d)
                num = comb(2*n,k)-comb(n,k)
                if d==(1 << (2*n-k)):
                    assert sum(c)==num
                rows.append(['primes',n,k,d,num,sum(c),c[1],sum(c[2:])])
    assert any(row[5]==0 for row in rows[1:])
    assert any(0<row[5]<row[4] for row in rows[1:])
    check_csv('counts.csv',rows)
    # Control p_i=2i+1, so S=3, G_i=2. Only i=0,1 give integral
    # infinite values after one omission. Check the actual finite test.
    rows = [['n','k','one_early','reference','first_site','second_site']]
    for n in (8,12,18,30,60):
        label=[2*i+1 for i in range(2*n)]
        for k in (1,2,3):
            by_site=[0]*n
            for late in combinations(range(n,2*n),k-1):
                suffix=0
                for i in range(n,2*n):
                    if i not in late: suffix=2*suffix+label[i]
                # Closed formula for the first n labels with i omitted.
                # The infinite remainder at n is 2n+3.
                for i in range(n):
                    prefix=(3 << (n-1)) + (1 << (n-i)) - (2*n+3)
                    total=(prefix << (n+1-k))+suffix
                    mod=1 << (2*n-k)
                    hit = (8 << n)*min(total%mod,(-total)%mod)<=mod
                    by_site[i]+=int(hit)
                    if n<=12:
                        a=0
                        for j,x in enumerate(label):
                            if j!=i and j not in late:a=2*a+x
                        assert a==total
            if n>=12:
                assert not any(by_site[2:])
                assert by_site[0]>0 and by_site[0]==by_site[1]
            rows.append([n,k,sum(by_site),comb(n,k-1),by_site[0],by_site[1]])
    check_csv('control.csv',rows)
    print('48 finite prime tests and 15 integral controls passed.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
