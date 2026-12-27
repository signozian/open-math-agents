"""Optional reproduction of the long local prime run using SymPy."""
from pathlib import Path
import json
from sympy import factorint,primerange,nextprime
from math import gcd
from itertools import count

base=Path(__file__).resolve().parent

def load(name):
    return json.loads((base/(name+'.json')).read_text())

known={2}
for file in ('second','witness'):
    known.update(int(p) for p in load(file)['certificates'])
known.update(int(p) for p in load('additional'))
proofs={}

def certify(p):
    if p in known:return
    fac=[(int(q),int(k)) for q,k in sorted(factorint(p-1).items())]
    for q,k in fac:certify(q)
    for a in count(2):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,k in fac):
            proofs[p]=[a,fac]
            known.add(p)
            return

def fill(xs):
    l,r=xs[0],xs[-1]
    ds=[0]*(r-l+1)
    for p in primerange(2,200000):
        for j in range((-l)%p,len(ds),p):
            if not ds[j]:ds[j]=int(p)
    held=set(xs)
    for j in range(len(ds)):
        n=l+j
        if n not in held and not ds[j]:ds[j]=int(min(factorint(n)))
        if n not in held:
            d=ds[j]
            assert 1<d<n and n%d==0
        else:assert ds[j]==0
    print('Length, primes, largest divisor',len(ds),ds.count(0),max(ds),flush=True)
    return ds

if __name__=='__main__':
    seq=[load('second')['left'][-1]]
    while len(seq)<2049:seq.append(int(nextprime(seq[-1])))
    for v in seq:certify(v)
    print('New Lucas trees',len(proofs),flush=True)
    d=dict(labels=seq,certificates=proofs,divisors=fill(seq))
    (base/'extension.json').write_text(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n')
