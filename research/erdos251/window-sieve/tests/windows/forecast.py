"""Cross-check a causal prediction over prime and integer samples.
The integrals of the score are evaluated by exact trapezoids between breakpoints.
"""
from argparse import ArgumentParser
from decimal import Decimal as D, ROUND_CEILING, getcontext
from fractions import Fraction as F
from pathlib import Path
from short_check import primes_count
getcontext().prec=60
here=Path(__file__).parent


def direct_ballot(z,a):
    # The countdown z is integral in this test since d=2.
    if z<=0:
        return F()
    def f(t):
        return min(1,max(0,F(3,4)*(2-t)))
    pts=sorted({F(z-1,a),F(z,a)}|{x for x in (F(2,3),F(2)) if z-1<a*x<z})
    return sum(a*(r-l)*(f(l)+f(r))/2 for l,r in zip(pts,pts[1:]))


def verify(p,j,k,a):
    N=1<<j
    Q=1<<k
    cells=[direct_ballot(z,a)*24*a*a for z in range(Q+1)]
    assert all(v.denominator==1 and 0<=v<=24*a*a for v in cells)
    cells=list(map(int,cells))
    primes=total=0
    for e in range(N+k,2*N+k):
        w=sum((p[e-i]-p[e-i-1])<<i for i in range(k))
        level=Q-2*w%Q
        g=p[e+1]-p[e]
        for h in range(1,g+1):
            cell=cells[max(0,level-h)]
            total+=cell
        primes+=cell
    return primes,total


def main():
    parser=ArgumentParser()
    parser.add_argument('--verify-through',default=0,type=int)
    args=parser.parse_args()
    p=primes_count(4*2**args.verify_through+1) if args.verify_through else []
    print('j,k,a,prime_1e12,all_1e12,difference_1e12,adjusted_1e12,required_1e12,below_threshold')
    for idx,line in enumerate((here/'forecast.txt').read_text().splitlines(),8):
        j,k,a,first,last,cap,prime,total=map(int,line.split())
        N=1<<j
        c=4*j+32
        assert j==idx and 14*a*2<=1<<k
        assert a==int((D(j)*D(2).ln()+D(j).ln()).to_integral_value(rounding=ROUND_CEILING))
        if j<=args.verify_through:
            assert [p[N+k],p[2*N+k],p[2*N+k+c]]==[first,last,cap]
            assert verify(p,j,k,a)==(prime,total)
        cost=24*a*a
        pr=F(prime,N*cost)
        allints=F(total,(last-first)*cost)
        score=pr-F(total,N*a*cost)
        bound=cap-first+F(100*(cap+8)**2,1<<c)
        required=(2*N-bound/a)/3/N-F(1,a)-F(7,3*N)
        assert 0<=pr<=1 and 0<=allints<=1
        print(j,k,a,*[int((v*10**12)//1) for v in (pr,allints,pr-allints,score,required)],
              int(score<required),sep=',')


if __name__=='__main__':
    main()
