"""Construct and verify a one-sided certificate using ordinary integer arithmetic."""
import json
from pathlib import Path
from certificate import primes_checked,word

def convergent(W,Q,H,B):
    u,v=W,Q
    a,b,c,d=0,1,1,0
    while v:
        h,r=divmod(u,v)
        a,b,c,d=c,d,h*c+a,h*d+b
        u,v=v,r
        if d*(W+H)<c*Q and B*(c*Q-d*W)<Q:
            return d,c
    raise AssertionError('No certificate')

base=Path(__file__).resolve().parent

def load(file):
    return json.loads((base/(file+'.json')).read_text())

def context():
    trees={}
    for collection in (load('witness')['certificates'],load('second')['certificates'],
                       load('additional'),load('extension')['certificates']):
        assert all(k not in trees or trees[k]==v for k,v in collection.items())
        trees.update(collection)
    ps=primes_checked(trees)
    assert len(ps)==13342
    data=load('extension')
    vs,ds=data['labels'],data['divisors']
    assert len(vs)==2049 and len(ds)==83801 and vs[0]==load('second')['left'][-1]
    assert all(x<y for x,y in zip(vs,vs[1:]))
    listed=set(vs)
    assert listed<=ps and len(ds)==vs[-1]-vs[0]+1
    for i,d in enumerate(ds):
        v=vs[0]+i
        if v in listed:
            assert d==0
        else:assert 1<d<v and v%d==0
    run=load('second')['left']+vs[1:]
    assert len(run)==2304 and run[-1]==1000000029292378643
    W,Q,H,B=word(run),1<<2304,1<<63,1<<1120
    k=42*10**15
    assert 41125901746842624+2304+64<=k
    assert 2**62>62*(k+2)+1
    assert (2**64-1)*2**62+100*(k+2)**2 <= 2**64*H
    d,c=convergent(W,Q,H,B)
    assert 0<Q*c-d*(W+H)<Q*c-d*W and B*(Q*c-d*W)<Q
    return d,c,W

if __name__=='__main__':
    d,c,W=context()
    print('New consecutive prime labels',2048,'new proper divisors',83801-2049)
    print('Distinct certified primes above two',13341)
    print('Word length',2304,'continuation ceiling 2^63')
    print('Multiplier',d)
    print('Upper integer',c)
    print('After multiplying by 2^1120 the positive displacement remains below one.')
    print('Excluded denominators through',1<<1120)
