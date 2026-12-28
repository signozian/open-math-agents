"""Classify all maximizing lengths without using the predicted first return."""
import csv
from math import gcd
from pathlib import Path
import sys


def hits(a,d,k):
    # Directly compute every maximizing length in one period.
    n=0
    best=0
    width=1
    ids=[]
    for m in range(1,d+1):
        n+=min(a*m%d,-a*m%d)<k
        if n*width>m*best:
            best,width,ids=n,m,[m]
        elif n*width==m*best:
            ids.append(m)
    return best,width,ids


def main():
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    total=0
    terminal=0
    data=[]
    multi=0
    for d in range(3,235):
        for a in range(1,d):
            if gcd(a,d)!=1:
                continue
            inverse=pow(a,-1,d)
            shared=set()
            for q in range(1,d//2+1):
                p,k=divmod(a*q,d)
                if not 0<2*q*k<d or gcd(p,q)>1:
                    continue
                n,width,ids=hits(a,d,k)
                if k==1:
                    assert (n,width,ids)==(1,d,[d])
                    terminal+=1
                    continue
                s=inverse
                assert 2*q<s and s+q<d
                assert ids==list(range(s,d,s))
                assert n*d*s==width*(2*k*s-2*q)
                shared.add(width)
                total+=1
                if d in (43,67,113,157,223) and (q>=3 or len(ids)>=10):
                    data.append((a,d,p,q,k,s,n,len(ids)))
            assert len(shared)<=1
            multi+=len(shared)
    assert total+terminal==28168
    path=Path(__file__).with_name('maxima.csv')
    table=[['step_num','step_den','p','q','k','first_time','first_count','ties']]+[list(map(str,r)) for r in data]
    if sys.argv[1:]==['--write']:
        with path.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(table)
    with path.open() as f:
        assert table==list(csv.reader(f))
    print('Verified',total,'nonterminal profiles and',terminal,'terminal profiles.')
    print('Nonterminal slopes',multi,'sample rows',len(data))


if __name__=='__main__':
    main()
