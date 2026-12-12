"""Exact checks for the finite constants and the ordered residue transition."""
from fractions import Fraction as Q
from itertools import product

def constants():
    # Allow u>=190M, M>=1. Divide the second-moment estimates by u^2.
    numerator=(Q(99,100)-Q(1,190))**2
    denominator=Q(101,100)/190+Q(425,100)*Q(102,100)
    assert numerator/denominator>Q(22,100)
    lower=(5*Q(22,100)-1)/4-5*Q(1,10000)-Q(1,1000)
    assert lower>Q(1,100)
    assert 4*Q(1,1000)+2*Q(24,100)<Q(1,2)
    assert 8*Q(1,1000)<1
    print("Group probability lower certificate",numerator/denominator)
    print("Cell success lower certificate",lower)

def palette():
    colors=(0,8,2,4,6)
    states=set()
    for c in colors:
        assert c not in states
        states|={c}
        for _ in range(4):
            states|={(2*y-c)%16 for y in states}
        print("Reachable residues after",c,sorted(states))
    assert states==set(range(0,16,2))
    trials=0
    for b in range(4,10):
        q=2**b
        for i,j in [(i,j) for i in range(5) for j in range(i+1,5)]:
            for lengths in product(range(b+1),repeat=j-i-1):
                state=0
                prior=colors[i]
                for c,length in zip(colors[i+1:j],lengths):
                    for _ in range(length):
                        state=(2*state+c-prior)%q
                        prior=c
                state=(2*state+colors[j]-prior)%q
                assert state%16
                path=[(state<<h)%q for h in range(b+1)]
                k=path.index(0)-1
                assert 0<=k<b and path[k]==q//2
                trials+=1
    print("Intermediate group sizes tested",trials)

def recurrence():
    cases=0
    for gaps in product(range(4),repeat=7):
        heights=[Q(9)]
        for t in reversed(gaps):
            heights.append((heights[-1]+t)/2)
        heights.reverse()
        top=sum(gaps)
        assert sum(heights[:-1])==top+heights[-1]-heights[0]
        for m in (1,2,3):
            y=sorted(heights[:-1],reverse=True)[2*m-1]
            assert heights[-1]>=2**m*(m*y-top)
        for k in range(1,len(gaps)+1):
            lo=Q(gaps[k-1],1<<k)
            hi=sum(gaps[:k-1])+Q(sum(gaps[k-1:]),1<<k)+heights[-1]/2**len(gaps)
            assert lo<=heights[0]<=hi
        cases+=1
    print("Finite chains tested",cases)

def mixtures():
    # Independent parity choices for several disjoint cells.
    for sizes in product(range(1,5),repeat=3):
        value=Q(0)
        for residues in product(range(2),repeat=len(sizes)):
            classes=len(set(residues))
            value+=(1-Q(classes,2))*2**sum(sizes)/2**len(sizes)
        assert value==2**sum(n-1 for n in sizes)
    # The grouped square has the same local factor for every allowed
    # choice of the joint residue. Check several odd primes as well.
    for p in (3,5,7,11):
        for a,b in product(range(1,5),repeat=2):
            expected=Q(0)
            for x,y in product(range(p),repeat=2):
                count=1+(x!=y)
                expected+=Q(p-count,p)*(Q(p,p-1)**(a+b))/(p*p)
            assert expected==Q(p,p-1)**(a+b-2)
    print("Products of the averaged local factors checked.")

if __name__=="__main__":
    constants()
    palette()
    recurrence()
    mixtures()
