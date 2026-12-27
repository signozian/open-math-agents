"""Exact circular range counts. There is no floating-point comparison."""
from itertools import islice
from math import isqrt
import sys
from pathlib import Path

def primes(n):
    last=24*n
    a=bytearray([1])*(last+1)
    a[:2]=bytes(2)
    for i in range(2,isqrt(last)+1):
        if a[i]:a[i*i::i]=bytes((last-i*i)//i+1)
    ps=list(islice((i for i,v in enumerate(a) if v),n))
    assert len(ps)==n and ps[0]==2
    return ps

def word(ps,i,w):
    a=0
    for p in ps[i:i+w]:a=2*a+p
    return a

def residues(ps,R):
    w=4*R.bit_length()
    Q=1<<w
    # R <= n < 2R. Both words start at ranks between R/2 and 2R-1.
    z=[0]*(2*R)
    a=0
    for i in range(2*R-1,R//2-1,-1):
        # To step backwards, keep the full word until after the division.
        if i==2*R-1:a=word(ps,i,w)
        else:a=(a-ps[i+w])//2+(ps[i]<<(w-1))
        z[i]=a%Q
        if i%991==0:assert z[i]==word(ps,i,w)%Q
    return Q,z

def slow(ps,R):
    w=4*R.bit_length()
    Q=1<<w
    z=[word(ps,i,w)%Q for i in range(2*R)]
    out=[0]*R
    forward=0
    for n in range(R,2*R):
        for i in range((n+1)//2,n):
            if Q<=2*n*((z[i]-z[n])%Q)<=9*Q:
                out[n-R]+=1
                forward+=1
            if Q<=2*n*((z[n]-z[i])%Q)<=9*Q:
                out[n-R]+=1
    return out,forward

def circular(ps,R):
    Q,z=residues(ps,R)
    indices=sorted(range(R//2,2*R),key=z.__getitem__)
    out=[0]*R
    forward=0
    L=len(indices)
    indices+=indices
    for start in range(L):
        j=indices[start]
        for a in range(start+1,start+L):
            i=indices[a]
            delta=z[i]-z[j]+(Q if a>=L else 0)
            if 2*R*delta>9*Q:break
            n=max(i,j)
            if n<R or 2*min(i,j)<n:continue
            if Q<=2*n*delta<=9*Q:
                out[n-R]+=1
                forward+=i<j
    return out,forward

def validate(large):
    R=512
    for a in (large,[2*j+1 for j in range(3*R)],[2*j*j+1 for j in range(3*R)]):
        assert circular(a,R)==slow(a,R)
    assert sum(circular(large,R)[0])>R
    assert not sum(circular([2*j+1 for j in range(3*R)],R)[0])

def compute(last=19):
    ps=primes(2**(last+1)+128)
    validate(ps)
    yield 'lower_rank,upper_exclusive,word_length,active_ranks,ordered_pairs,earlier_positive,later_positive,most_at_one_rank'
    for k in range(10,last+1):
        R=1<<k
        out,forward=circular(ps,R)
        total=sum(out)
        assert total>0 and total>forward>0
        yield ','.join(map(str,(R,2*R,4*(k+1),sum(bool(x) for x in out),
                 total,forward,total-forward,max(out))))

if __name__=='__main__':
    rows=[]
    for row in compute():
        print(row,flush=True)
        rows.append(row)
    data='\n'.join(rows)+'\n'
    dst=Path(__file__).with_name('distribution.csv')
    if '--write' in sys.argv:dst.write_text(data)
    else:assert data==dst.read_text()
