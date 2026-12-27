"""Standard-library checks for the integer data, including independent rows."""
from control import *
import csv
import os
from pathlib import Path
import subprocess
import sys

base=Path(__file__).resolve().parent
os.chdir(base)

def modword(g,i,p,L):
    v=0
    # Form the powers from right to left, independently of the forward updates.
    a=1
    for h in reversed(g[i:i+p-1]):
        v+=a*h
        a=2*a%p
    assert a==1
    return center(L*v,p)

def audit():
    ps=primes((1<<16)*20+8)
    g=gaps(ps)
    with open('prime.csv') as f:
        data=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f)]
    assert len(data)==11687
    assert sum(x['starts'] for x in data)==7633317287
    for k in range(12,17):
        Q=1<<k
        L=2*factor(Q)
        rows=[row for row in data if row['scale']==Q]
        assert [x['prime'] for x in rows]==[p for p in ps if Q<p<=2*Q]
        gap_count=Counter(g[Q:16*Q+1])
        R=sum(n*n for n in gap_count.values())
        height=max(g[Q:18*Q+1])
        assert 2*height*L<Q
        for row in rows:
            assert row['multiplier']==L and row['max_gap']==height
            assert row['reference']==R and row['starts']==15*Q+1
            assert row['positive']+row['negative']==row['odd_next']
            assert 0<row['odd_next']<row['starts']
            assert 0<row['hits']<R
        for row in (rows[0],rows[len(rows)//2],rows[-1]):
            p=row['prime']
            y=modword(g,Q,p,L)
            hits=odd=plus=minus=0
            for i in range(Q,16*Q+1):
                v=center(2*y+L*(g[i+p-1]-g[i]),p)
                m=2*y-v+L*g[i+p-1]
                if m%L==0:
                    hits+=gap_count[m//L]
                odd+=v%2
                plus+=m-L*g[i]>0
                minus+=m-L*g[i]<0
                y=v
            assert y==modword(g,16*Q+1,p,L)
            assert (hits,odd,plus,minus)==tuple(row[k] for k in ('hits','odd_next','positive','negative'))
        print('Audited prime moduli',Q,len(rows),'reference',R,flush=True)

if __name__=='__main__':
    check()
    audit()
    for name in ('anchor.py','scales.py'):
        subprocess.run([sys.executable,'-B',str(base/name)],check=True)
    print('All finite tests passed.')
