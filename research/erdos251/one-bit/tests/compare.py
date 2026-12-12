"""Validate all count relationships and report exact signed differences."""
from fractions import Fraction as Q
import csv
import sys


def compare(r,true=False,sieve="adaptive"):
    k1 = "true_"+sieve if true else sieve+"_yes"
    k2 = "true_all" if true else "all_yes"
    return Q(r[k1],r[sieve+"_size"]) - Q(r[k2],r["p_end"]-r["p_start"])


def validate(r):
    N,delta = r['ranks'], r['p_end']-r['p_start']
    assert N==1<<r['j'] and 2*r['adaptive_size']<=3*N
    assert r['fixed_cut']==1<<(2*r['j']//5)
    assert r['width']%2==0 and delta>0
    for t in (False,True):
        keys = ['true_'+x if t else x+'_yes' for x in ('all','adaptive','fixed','prime')]
        all_, s, rfix, p = [r[k] for k in keys]
        assert 0<=p<=N and p<=s<=r['adaptive_size'] and p<=rfix<=r['fixed_size']
        assert s<=all_<=delta and rfix<=all_
        if t:
            assert 2*all_<= r['width']*(p+2)
    assert 0<=r['misses']<=N


def tent(a,m,b):
    return max(0,2*a-m)-max(0,2*a-b)


def check_constants():
    for a in range(1,151):
        for m in range(18*a+2):
            for b in (2*m,2*m+1):
                def score(t):
                    return 8*a*int(m<2*t*a)-tent(t*a,m,b)
                assert max(0,14*a-m)<=7*(score(7)+1)
                assert max(0,18*a-m)<=3*(score(6)+score(9)+2)
    assert Q(129,1000)*(Q(2,3)-Q(117,200))-Q(2,3*10000)-Q(117,200)*Q(4,10000)>Q(1,100)
    for t,den,loss,margin in [(14,7,37,Q(1,50)),(18,3,78,Q(4,25))]:
        remain=t*Q(9999,10000)-Q(121,10)-Q(1,10000)
        assert remain/den-Q(loss,10000)>margin*Q(121,10)


if __name__=="__main__":
    check_constants()
    sets={}
    with open('samples.csv') as f:
        for record in csv.DictReader(f):
            mode=record.pop('mode')
            r={k:int(v) for k,v in record.items()}
            validate(r)
            sets.setdefault(r['j'],{})[mode]=r
    assert sorted(sets)==list(range(8,29))
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow(['j','scale','sample','single_1e12','pair_1e12',
                  'true_single_1e12','true_pair_1e12'])
    for j,rows in sets.items():
        assert len(rows)==8
        for name,sieve in [('unit','adaptive'),('prior','fixed')]:
            if rows[name+'_7']['width']==0:
                continue
            row = [j,name,sieve]
            for t in [False,True]:
                def read(i):
                    return compare(rows[name+'_'+str(i)],t,sieve)
                row.extend([read(7)*10**12//1, (read(6)+read(9))*10**12//2])
            out.writerow(row)
