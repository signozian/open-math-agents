"""The two orientations on full prime dyads, with variable Farey order."""
import sys
import csv
from math import gcd
from pathlib import Path
from probe import primes,higher

root=Path(__file__).parent
if not __debug__:
    raise SystemExit('Keep assertions enabled')


def sample(P,W,Q,eta,h):
    H=P**h
    assert 0<2*W<P*Q and W//gcd(W,P*Q)>H
    m,k,u,v,c=higher(P*Q,W,H)
    width=c+m*eta
    return min(H,(Q+width-1)//width)


def main():
    data=primes(1<<20)
    words=[0]
    for p in data[:180]:
        words.append(2*words[-1]+p)
    fields=['order','log2_start','prime_count','start','standard_max','reflected_max',
            'combined','min_consensus','median_consensus','maximum_consensus']
    rows=[]
    for h in (1,2,3,4):
        for j in range(5,20):
            labels=[p for p in data if p.bit_length()==j+1]
            L=(2*h+1)*(j+1)
            W,Q=words[L],1<<L
            margin=100*(L+2)**2
            A=4*Q-W-margin
            assert 0<A<Q and W%2==1 and A%2==1
            Y=[sample(p,W,Q,margin,h) for p in labels]
            Z=[sample(p,A,Q,margin,h) for p in labels]
            both=sorted(min(y,z) for y,z in zip(Y,Z))
            value=min(max(Y),max(Z))
            rows.append([h,j,len(labels),1<<j,max(Y),max(Z),value,both[0],
                         both[len(both)//2],both[-1]])
        print('Order',h,'last dyad record',rows[-1][6],'joint median',rows[-1][8])
    output=root/'transition.csv'
    lines=[fields]+[list(map(str,row)) for row in rows]
    if sys.argv[1:]==['--write']:
        with output.open('w',newline='') as f:
            csv.writer(f,lineterminator='\n').writerows(lines)
    with output.open() as f:
        assert lines==list(csv.reader(f))
    print('Checked',len(rows),'whole-dyad rows for both orientations.')


if __name__=='__main__':
    main()
