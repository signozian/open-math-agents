"""Optional generator for the local certificate. Verification uses only Python."""
from pathlib import Path
from math import gcd
from itertools import count
import json
from sympy import factorint, isprime, nextprime

def consecutive(p,n):
    assert isprime(p)
    a=[p]
    while len(a)<n:a.append(int(nextprime(a[-1])))
    return a

def word(a):
    w=0
    for i in a:w=2*w+i
    return w

X=10**18
import sys
assert len(sys.argv)==2 and sys.argv[1] in ("short","middle")
if sys.argv[1]=="short":
    start=(1000000045694617081,1000000045724493337,105,"witness.json")
else:
    start=(1000000029292284271,1000000029978558881,113,"second.json")
a0,b0,b,file=start
e=consecutive(a0,256)
f=consecutive(b0,256)
D=(word(e[:b])-2*word(f[:b-1]))%(2**b)
print('Integer at zero',D,'ratio',D/X,flush=True)
assert 6*f[0]<5*D and 10*D<21*f[0]

x=int(nextprime(80*X//100))
y=92*X//100
while True:
    y=int(nextprime(y))
    z=(2*x+y-D)//2
    if isprime(z):break
assert 2*x+y-2*z==D
print('Prime triple',x,y,z,flush=True)
proofs={}
def certify(p):
    if p==2 or p in proofs:return
    fac=[(int(q),int(k)) for q,k in sorted(factorint(p-1).items())]
    for q,k in fac:certify(q)
    for a in count(2):
        if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,k in fac):
            proofs[p]=[a,fac]
            return

for v in [x,y,z]+e+f:certify(v)
print('Certificates',len(proofs))
d=dict(left=e,right=f,first=x,second=y,single=z,score=D,certificates=proofs)
Path(__file__).with_name(file).write_text(json.dumps(d,sort_keys=True,separators=(',',':'))+'\n')
