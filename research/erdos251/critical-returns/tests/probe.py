"""Recover the reciprocal denominator from a rational lower endpoint."""
from math import gcd,isqrt
from pathlib import Path
import csv
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root=Path(__file__).parent


def higher(t,w,h):
    # Adjacent fractions with an open interval around t/w. The
    # denominator sum strictly exceeds the prescribed order h.
    u,v=t//w,1
    m,k=u+1,1
    a,c=t-u*w,m*w-t
    assert a and c
    while v+k<=h:
        if a>c:
            j=min((a-1)//c,(h-v)//k)
            u+=m*j
            v+=k*j
            a-=c*j
        else:
            j=min((c-1)//a,(h-k)//v)
            m+=u*j
            k+=v*j
            c-=a*j
        assert j>0
    assert m*v-k*u==1
    assert u*w<t*v and m*w>t*k
    assert m*w-t*k==c and 0<c*v<w
    assert k<=h and v<=h and k+v>h
    return m,k,u,v,c


def probe(W,Q,A,P,literal=False):
    H=P*P
    m,k,u,v,c=higher(P*Q,W,H)
    assert P*Q>2*W
    assert W//gcd(P*Q,W)>H
    if literal:
        expected=0
        jbest=0
        hits=0
        for t in range(1,(P*Q*H+W-1)//W+1):
            hits+=min(W*t%(P*Q),-W*t%(P*Q))<W
            if not jbest or hits*jbest>expected*t:
                expected,jbest=hits,t
        assert (m,2*k)==(jbest,expected)
    return m,k,u,v,c,min(H,(Q+c+m*A-1)//(c+m*A))


def primes(n):
    ok=bytearray(b'\1')*(n+1)
    for i in range(2,isqrt(n)+1):
        if ok[i]:
            ok[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i in range(2,n+1) if ok[i]]


def controls():
    count=0
    for d in range(2,21):
        for a in range(1,12*d):
            if gcd(a,d)>1:
                continue
            for P in (257,509,1021):
                Q=1<<(5*P.bit_length())
                W=(a*Q-1)//d
                if not W%2:
                    W-=1
                m,k,u,v,c,b=probe(W,Q,2,P)
                assert (u,v)==(d*P,a)
                assert a*m-d*P*k==1 and b==d
                count+=1
    print('Rational controls recovered the exact denominator in',count,'cases.')


def main():
    controls()
    data=primes(1<<20)
    summary=[]
    for j in range(1,3):
        words=[0]
        for p in data[:128]:
            words.append(2*words[-1]+p)
        rows=[]
        for P in data:
            if P<=16:
                continue
            L=P.bit_length()*5
            Q=1<<L
            A=j*(34*(L+2)**2+34*(L+2)+51)
            m,k,u,v,c,b=probe(j*words[L],Q,A,P,P<51)
            rows.append((P,L,m,k,c,v,b))
        for bits in range(5,21):
            sample=[s for s in rows if s[0].bit_length()==bits]
            if not sample:
                continue
            pairs=[(max(s[-1],t[-1]),s[0],t[0]) for s,t in zip(sample,sample[1:])]
            minimum=min(pairs)
            best=max(sample,key=lambda s:s[-1])
            summary.append([j,bits,len(sample),*minimum,best[0],best[-1]])
        print('Probe',j,'tested',len(rows),'prime labels. Largest observed certified lower bound',
              max(x[-1] for x in rows))
    dest=root/'probes.csv'
    table=[['series','bits','labels','minimum_pair_bound','first','second','best_label','best_bound']]
    table.extend([list(map(str,row)) for row in summary])
    if sys.argv[1:]==['--write']:
        with dest.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(table)
    with dest.open() as f:
        assert table==list(csv.reader(f))
    print('Both consecutive-prime tables agree.')


if __name__=='__main__':
    main()
