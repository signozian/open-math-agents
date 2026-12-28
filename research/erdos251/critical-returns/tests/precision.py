"""Independently confirm the decimal floors using rational enclosures."""
from fractions import Fraction
from pathlib import Path
from box_neighbors import word, neighbors
import hashlib
import csv
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root=Path(__file__).parent


def main():
    Q=1<<82025
    W=word()
    radius=(1<<38)
    M=1<<40988
    scale=10**3800
    info=[['normalization','lower_bits','upper_bits','sum_bits',
           'ceil_tail_multiplier','mediant_tail_floor','denominator_sha256','certified_digit_count']]
    data=[]
    for step,name in [(1,'standard'),(2,'pinned')]:
        lo=Fraction(step*W,Q)
        hi=Fraction(step*(W+radius),Q)
        approximation=lo.limit_denominator((1<<28306)-1)
        p,q=approximation.as_integer_ratio()
        assert q.bit_length()==28306 and hi<approximation
        delta_lo,delta_hi=p-q*hi,p-q*lo
        assert 0<delta_lo<=delta_hi and 2*q*delta_hi<1
        assert q+M<=1<<(40991-step)
        lower=Fraction(1,q)/(2*delta_hi)
        upper=Fraction(1,q)/(2*delta_lo-Fraction(2,M))
        assert 0<lower<upper
        n=int((root/(name+'.txt')).read_text().strip().replace('.',''))
        assert n==int(lower*scale)==int(upper*scale)
        assert not n+1<=lower*scale
        # Compute how many initial decimals the two intervals actually share.
        j=3800
        while int(lower*10**(j+1))==int(upper*10**(j+1)):
            j+=1
        a,b,c,d=neighbors(step*W,step*radius)
        assert 1<<40993 < b+d < 1<<40994
        middle=Fraction(a+c,b+d)
        assert lo<=middle<=hi and middle.denominator==b+d
        raw=(b+d).to_bytes(((b+d).bit_length()+7)//8,'little')
        info.append([step,b.bit_length(),d.bit_length(),(b+d).bit_length(),
                     (step*radius),int(Q*middle-step*W),hashlib.sha256(raw).hexdigest(),j])
        data.append([p,q,a+c,b+d])
        print(name,'floors match at 3800 places. Common prefix length',j)
    assert data[0][1::2]==data[1][1::2]
    assert [2*x for x in data[0][::2]]==data[1][::2]
    out=root/'bounds.csv'
    if sys.argv[1:]==['--write']:
        with out.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(info)
    with out.open() as f:
        assert list(csv.reader(f))==[list(map(str,r)) for r in info]
    print('Both mediants are reduced and agree after rescaling.')


if __name__=='__main__':
    main()
