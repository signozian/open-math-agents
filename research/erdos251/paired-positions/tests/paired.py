"""Exact finite tests for paired locations, mask coding, and numerical constants."""
from collections import Counter
from decimal import Decimal as D, localcontext
from itertools import product
from fractions import Fraction


def entropy(probability):
    if probability in (0,1):
        return D(0)
    return -(probability*probability.ln()+(1-probability)*(1-probability).ln())/D(2).ln()


def check_thresholds():
    with localcontext() as ctx:
        ctx.prec=55
        assert entropy(D("0.77290780478"))>D("0.77290780478")
        assert entropy(D("0.77290780479"))<D("0.77290780479")
        for a,k,t in [("0.45",16,"0.881"),("0.49",16,"0.337"),("0.499",32,"0.073")]:
            alpha=D(a)
            delta=1/(1+((1-alpha)/alpha).ln())
            boundary=1-delta+entropy(delta)+D(1)/k
            assert D(t)-D("0.001")<boundary<D(t)
            print("alpha",a,"retained",format(delta,".10f"),"threshold",format(boundary,".10f"))


def check_paired():
    # Order is preserved and every pair has opposite odd residues modulo four.
    pairs=[(8*i+1,8*i+(3 if i%2 else 7)) for i in range(10)]
    edit=[(-1)**i*(i+3) for i in range(len(pairs))]
    trials=0
    for mask in product((False,True),repeat=len(pairs)):
        kept=[i for i,b in enumerate(mask) if b]
        r=len(kept)
        outputs=Counter()
        for bits in product((0,1),repeat=r):
            x=[pairs[i][b] for i,b in zip(kept,bits)]
            y=[pairs[i][b]+edit[i] for i,b in zip(kept,bits)]
            word=sum(a<<(r-1-j) for j,a in enumerate(y))
            outputs[word%(1<<r),bits[:1]]+=1
            if r and r<=3:
                v=901
                tail=Fraction(5575,6)
                value=sum(Fraction(v+a,1<<(j+1)) for j,a in enumerate(y))+tail/(1<<r)
                d=(value%1)*(1<<r)//1
                assert d==(word+(tail-v)//1)%(1<<r)
            assert all(u<v for u,v in zip(x,x[1:]))
            trials+=1
        assert len(outputs)==1<<r and max(outputs.values())==1
    assert trials==3**len(pairs)
    print("Paired rows tested",trials,"including all masks on ten ordered pairs.")


def check_bonferroni():
    # Inclusion and exclusion for a product of ranges of sieving primes.
    from math import comb
    for sizes in product(range(7),repeat=4):
        for d in (2,4,6):
            def partial(n,k):
                return sum((-1)**i*comb(n,i) for i in range(k+1))
            U=[partial(n,d) for n in sizes]
            delta=[a-partial(n,d-1) for a,n in zip(U,sizes)]
            def multiply(nums):
                v=1
                for a in nums:v*=a
                return v
            hi=multiply(U)
            lo=hi-sum(delta[i]*multiply(U[:i]+U[i+1:]) for i in range(4))
            assert lo<=int(sum(sizes)==0)<=hi
    print("Bonferroni product inequalities checked on 7203 inputs.")


if __name__=="__main__":
    check_thresholds()
    check_paired()
    check_bonferroni()
