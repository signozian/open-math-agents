"""An exact interval scan, using a common denominator for the whole tree."""
import csv
import io
import sys
from fractions import Fraction
from math import prod
from pathlib import Path


def masks(labels,n):
    den=1 << (2*n)
    # Compute all unedited finite heights exactly.
    t=[Fraction(0)]*(2*n+1)
    for i in reversed(range(2*n)):
        t[i]=(labels[i]+t[i+1])/2
    b=[t[i]-labels[i] for i in range(n+1)]
    assert b[n]>=Fraction(1,4)
    weights=[(2*x-y)/(2*(x+y)) for x,y in zip(b,b[1:])]
    for i,w in enumerate(weights):
        g=labels[i+1]-labels[i]
        assert 0<w<1 and w==g/(g+3*b[i+1])
    assert all(isinstance(w,Fraction) for w in weights)
    scale=prod(w.denominator for w in weights)
    tail=int(t[n]*(1<<n))
    assert Fraction(tail,1<<n)==t[n]
    def visit(i,z,m,e):
        if i==n:
            a=((z << n)+tail)<<e
            yield a,m,e
            return
        yield from visit(i+1,2*z+labels[i],m*weights[i].denominator,e)
        yield from visit(i+1,z,m*weights[i].numerator,e+1)
    values=sorted(visit(0,0,1,0))
    assert len(values)==1<<n
    assert values[0]==(t[0]*den,scale,0)
    assert sum(m for _,m,_ in values)==prod(w.numerator+w.denominator for w in weights)
    return values,scale,weights


def scan(labels,n,kind):
    values,scale,w=masks(labels,n)
    left=amount=best=0
    outside=0
    width=1<<(n-2)
    for a,m,e in values:
        amount+=m
        while a-values[left][0]>width:
            amount-=values[left][1]
            left+=1
        best=max(best,amount)
        outside=max(outside,amount-(0 if left else scale))
    assert best==scale
    # Weighted hits at all integer centers for theta=1/2.
    z=0
    den=1<<(2*n)
    for a,m,e in values[1:]:
        if (8 << n)*min(a%den,(-a)%den)<=den:
            z+=m<<(n-e)
    if kind=='prime':assert z==0
    if kind=='odd' and n>=12:
        assert Fraction(z,scale<<n)>=(w[0]+w[1])/2
    ppm=10**6
    return [kind,n,len(values),ppm,ppm*outside//scale,ppm*z//(scale<<n),
            int(ppm*sum(u/(2+u) for u in w)/n)]


def run():
    report=io.StringIO()
    f=csv.writer(report,lineterminator='\n')
    f.writerow(['input','n','masks','max_mass_ppm','max_nonempty_ppm_floor',
                'grid_mass_ppm_floor','mean_deleted_fraction_ppm_floor'])
    primes=[i for i in range(2,200) if all(i%j for j in range(2,i))]
    for n in (6,8,10,12,14,16,18):
        for label,kind in [(primes,'prime'),(list(range(1,4*n,2)),'odd')]:
            f.writerow(scan(label,n,kind))
    file=Path(__file__).with_name('weights.csv')
    if sys.argv[1:]==['--write']:file.write_text(report.getvalue())
    assert file.read_text()==report.getvalue()
    print('Exact interval maxima and grid weights passed for 14 full trees.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
