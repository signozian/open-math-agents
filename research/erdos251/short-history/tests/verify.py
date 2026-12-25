"""Finite checks for the prime clock, the integer model and sparse observation formulas."""
from fractions import Fraction as F
from cmath import exp
from math import ceil, comb, floor, isqrt, log2, pi, prod
from itertools import combinations, product
from pathlib import Path
from random import Random
import csv

if not __debug__:
    raise RuntimeError('Assertions must be enabled.')

base = Path(__file__).parent


def rot(x):
    return exp(2j*pi*(x%1))


def word(gaps, n, k):
    # The last k complete gaps before the prime of rank n.
    out = 0
    for j in range(n-k,n):
        out = 2*out+gaps[j]
    return out


def constants(G, a, k):
    z, C = 1, 0
    for j in range(1,k+1):
        f = G*(1-rot(-a/2**j))
        q = 1/(1-f)
        z *= q
        C = (C+abs(f))*abs(q)
    return z, C


def boundary(gaps,n,G,a,k):
    z = 0
    for j in range(1,k+1):
        f = G*(1-rot(-a/2**j))
        z = (z+rot(a*word(gaps,n,j-1)/2**(j-1)))/(1-f)
    return z


def direct(gaps,n,G,d,k):
    a=d/2**k
    A=G*(rot(a)-1)

    def value(h):
        def transfer(v):
            z=0
            for j in range(1,k+1):
                f=G*(1-rot(-v/2**j))
                local=rot(v*(2*word(gaps,n,j-1)+h)/2**j)
                z=(z-f*local)/(1-f)
            return z

        past=rot(-a*(2*word(gaps,n,k-1)+h))
        return A*past-(1+A)*transfer(a)+transfer(2*a)
    g=gaps[n]
    return value(g)-sum(value(h) for h in range(1,g+1))/G


def band(gaps,start,end,d,k,G):
    """Equivalent endpoint computation, with the exact finite boundary corrections."""
    a=d/2**k
    A=G*(rot(a)-1)
    n=end-start
    forward=forward2=past=past2=0j
    mod=1<<(2*k)
    phase=[rot(d*j/mod) for j in range(mod)] if k<=8 else None
    code=word(gaps,start,k)%mod
    for i in range(start,end):
        past2+=rot(-2*a*code)
        code=(2*code+gaps[i]-(gaps[i-k]<<k))%mod
        past+=rot(-a*code)
        z=phase[code] if phase is not None else rot(d*code/mod)
        forward+=z
        forward2+=z*z
    u,_=constants(G,a,k)
    v,_=constants(G,2*a,k)
    delta=lambda x: boundary(gaps,start,G,x,k)-boundary(gaps,end,G,x,k)
    signal=(1+A)*u-v
    amount=(1+A)*past-past2-(1+A)*(forward-n*u-delta(a))+forward2-n*v-delta(2*a)
    return amount/n,signal


def test_path():
    rng=Random(251)
    h=[0]*141
    h[-1]=9
    g=[0]*140
    for i in reversed(range(140)):
        h[i]=h[i+1]//2+1+rng.randrange(16)
        g[i]=2*h[i]-h[i+1]
        assert g[i]>0
    tried=0
    for d,k in product((1,2,5),range(1,10)):
        start,end=12,134
        n=end-start
        G=sum(g[start:end])/n
        a=d/2**k
        A=G*(rot(a)-1)
        m,z=band(g,start,end,d,k,G)
        expected=sum(direct(g,i,G,d,k) for i in range(start,end))/n
        assert abs(m-expected)<2e-9
        assert all((h[i]+word(g,i,k))%2**k==0 for i in range(start,end+1))
        fixed=(abs(1+A)+1)*2*k+1
        bound=2*fixed/n+(abs(1+A)+2)*2*pi*a/2**k*sum(h[start+1:end+1])/n
        assert abs(m-z)<=bound+1e-9
        tried+=1
    print(f'Checked {tried} integer paths and direct clock averages.')


def primes_through(n):
    a=bytearray([1])*(n+1)
    a[0:2]=bytes(2)
    for i in range(2,isqrt(n)+1):
        if a[i]:
            a[i*i::i]=bytes((n-i*i)//i+1)
    return [i for i,yes in enumerate(a) if yes]


def observations():
    primes=primes_through(6_000_000)
    rows=[]
    for lattice in [1,2]:
        g=[(y-x)//lattice for x,y in zip(primes,primes[1:])]
        for j in (10,12,14,16,17):
            N=1<<j
            G=(primes[2*N]-primes[N])/(lattice*N)
            for s in (-1,0,1,3):
                k=max(1,floor(log2(G))+s)
                m,z=band(g,N,2*N,1,k,G)
                ratio=m/z
                rows.append((lattice,j,k,G,abs(z),ratio.real,ratio.imag,abs(ratio)))
    return rows


def data():
    with (base/'prime-bands.csv').open() as file:
        saved=list(csv.reader(file))[1:]
    obs=observations()
    assert len(obs)==len(saved)
    for current,ref in zip(obs,saved):
        assert current[:3]==tuple(map(int,ref[:3]))
        for x,y in zip(current[3:],ref[3:]):
            assert abs(x-float(y))<=2e-8*(1+abs(x))
    print(f'Checked {len(obs)} numerical observations of prime-gap bands.')

def limits():
    # Dimensionless rigorous bounds assuming N >= G^3 and heightBudget <= 3 N G.
    # The assertions use pi < 22/7, sin(pi/Q) >= 2/Q, and integer arithmetic.
    rows=[]
    for m in range(4,17):
        L=m*m
        G=1<<L
        k=L-m
        Q=1<<k
        t=F(G,Q)
        w=F(44,7)*t
        sq=prod(1/(1+(w/2**j)**2) for j in range(1,k+1))
        den=1<<1024
        approx=F(isqrt(sq.numerator*den**2//sq.denominator),den)
        assert approx**2<=sq<(approx+F(1,den))**2
        lower=(1-(2+w/Q)/(4*t))*approx
        error=2*((1+2/(4*t))*2*k+1/(4*t))/G**3 + (1+3/(4*t))*3*w/Q
        assert lower>0 and error>0
        rows.append((L,k,m,lower,error,lower>2*error))
    return rows


def exact_bounds():
    with (base/'limits.csv').open() as f:
        saved=list(csv.DictReader(f))
    rows=limits()
    assert len(rows)==len(saved)
    for (L,k,m,lo,err,yes),row in zip(rows,saved):
        assert (L,k,m)==tuple(map(int,(row['log2G'],row['k'],row['saving'])))
        assert F(row['lower_signal'])<=lo and F(row['upper_error'])>=err
        assert (F(row['lower_signal'])>2*F(row['upper_error']))==yes
        assert yes==(row['twice_error']=='yes')
    print('Exact scale checks passed. First separated row has log2 G =',
          next(L for L,k,m,lo,err,yes in rows if yes))


def model():
    # Exact finite inputs with a fixed terminal residue distribution.
    rng=Random(8949)
    checks=0
    for k in range(1,6):
        q=2**k
        weights=[F(2*x+1,q*q) for x in range(q)]
        inputs=[F(1,2),F(1,3),F(1,6)]
        probabilities={}
        for y in range(q):
            for w in product(range(len(inputs)),repeat=k):
                u=y+q
                g=[]
                for a in reversed(w):
                    prev=u//2+1+a
                    g.append(2*prev-u)
                    u=prev
                g=tuple(reversed(g))
                p=weights[y]*prod(inputs[a] for a in w)
                probabilities[g]=probabilities.get(g,0)+p
        assert sum(probabilities.values())==1
        assert len(probabilities)==6**k
        for a,val in probabilities.items():
            u=(-word(a,k,k))%q
            assert val == weights[u]*prod(inputs[(b-1)//2] for b in a)
            checks+=1
    for k in range(1,12):
        for _ in range(100):
            w=[rng.randrange(100) for _ in range(k)]
            h=sum(F(1+x,1<<i) for i,x in enumerate(w))
            high=sum(x>>i for i,x in enumerate(w))
            low=sum(F(1+(x%(1<<i)),1<<i) for i,x in enumerate(w))
            assert floor(h)==high+floor(low)
    print('Exact reverse transitions and probabilities checked on',checks,'words.')


def clock():
    # A periodic payoff, with the conditional geometric expectation computed by summing a period.
    for p,period in product([F(1,2),F(1,7),F(1,23)],(2,5,9)):
        weights=[p*(1-p)**(j-1)/(1-(1-p)**period) for j in range(1,period+1)]
        def f(n):
            return F((n*n+n+2)%period,period)
        def cont(h):
            return sum(w*f(h+j) for j,w in enumerate(weights,1))
        c=0
        for g in range(1,30):
            a=f(g)-cont(g)
            c+=a
            assert a-p*c==f(g)-cont(0)
    print('All 261 geometric clock identities passed.')


def sparse():
    checks=0
    for j in range(1,10):
        u=[rot(F(3*i+1,2**(i+5)))-1 for i in range(j)]
        exact=prod(1+z for z in u)
        for r in range(j+1):
            low=sum(prod(b) for n in range(r+1) for b in combinations(u,n))
            t=2**r
            bound=prod(1+t*abs(z) for z in u)/t**(r+1)
            assert abs(exact-low) <= bound+2e-12
            checks+=1
    print('Sparse expansion checked at',checks,'cutoffs.')


if __name__=='__main__':
    test_path()
    model()
    clock()
    sparse()
    exact_bounds()
    data()
    print('All finite tests passed.')
