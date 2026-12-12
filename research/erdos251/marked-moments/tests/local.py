"""Finite product space checks. Exact rational arithmetic throughout."""
from fractions import Fraction as F
from itertools import product,combinations
from math import gcd,prod,isqrt


def primitive():
    # A nonnegative periodic weight with signs in its expansion.
    powers=[3,5,7]
    P=prod(powers)
    linear=[(1,0,1),(3,2,-9),(5,1,7),(7,3,-4),(15,14,5)]
    def f(n):
        return sum(c for m,a,c in linear if n%m==a)
    # Expand the square and include all moduli dividing P.
    terms={}
    for (m,a,c),(d,e,t) in product(linear,repeat=2):
        mod=m*d//gcd(m,d)
        for i in range(mod):
            if i%m==a and i%d==e:
                terms[mod,i]=terms.get((mod,i),0)+c*t
    for v in range(P):
        assert f(v)**2==sum(c for (m,a),c in terms.items() if v%m==a)
    tests=0
    units=[a for a in range(P) if gcd(a,P)==1]
    for small in range(10):
        for factors in [(3,),(5,),(7,),(3,5),(3,7),(5,7),(3,5,7)]:
            d=prod(factors)
            def chi(n):
                return prod(int(pow(n%p,(p-1)//2,p)==1)*2-1 for p in factors)
            exact=F(sum(f(a-small)**2*chi(a) for a in units),len(units))
            grouped=F(0)
            for (m,a),c in terms.items():
                if m%d==0 and gcd(a+small,m)==1:
                    phi=sum(gcd(i,m)==1 for i in range(m))
                    grouped+=F(c*chi(a+small),phi)
            assert grouped==exact
            assert abs(grouped)<=F(sum(f(a-small)**2 for a in units),len(units))
            tests+=1
    print('primitive regroupings',tests)


def local_embed():
    checks=0
    for p,K in [(11,4),(17,5),(29,6)]:
        for k in range(1,K+1):
            b=F(1,p-K+1)
            a=b/(1-b)
            theta=(1-b)**k+k*b*(1-b)**(k-1)
            assert b*(1-b)**(k-1)/theta==F(1,p-(K-k))
            for basis in range(k+1):
                f=[F(i==basis) for i in range(k+1)]
                for degree in range(k+1):
                    for A in combinations(range(k),degree):
                        # Strip the common sqrt(theta) and a^(degree/2)
                        # from both sides of the Walsh coefficient formula.
                        direct=F(0)
                        for bits in product(range(2),repeat=k):
                            cnt=sum(bits)
                            if cnt>1: continue
                            label=bits.index(1)+1 if cnt else 0
                            direct+=b**cnt*(1-b)**(k-cnt)*f[label]*prod(
                                (-1/a if bits[i] else 1) for i in A)
                        calc=(1-b)**k*(f[0]-sum(f[i+1] for i in A)
                              +a*sum(f[i+1] for i in range(k) if i not in A))
                        assert direct==calc
                        checks+=1
    print('categorical embedding coefficients',checks)


def cholesky():
    checks=0
    for v in [[F(1,4),F(-1,6),F(2,7)],[F((i%3)+1,17) for i in range(9)]]:
        # Check the rank-one inverse formula for every leading block.
        for r in range(1,len(v)+1):
            u=v[:r]
            p=sum(x*x for x in u)
            assert p<1
            X=[[F(i==j)-x*y for j,y in enumerate(u)] for i,x in enumerate(u)]
            Y=[[F(i==j)+x*y/(1-p) for j,y in enumerate(u)] for i,x in enumerate(u)]
            for i,j in product(range(r),repeat=2):
                assert sum(X[i][k]*Y[k][j] for k in range(r))==int(i==j)
                checks+=1
            assert sum(u[i]*Y[i][j]*u[j] for i,j in product(range(r),repeat=2))==p/(1-p)
    print('rank one inverse entries',checks)


def primes(m):
    flags=bytearray([1])*(m+1)
    flags[:2]=bytes(2)
    for i in range(2,isqrt(m)+1):
        if flags[i]:
            flags[i*i::i]=bytes(1+(m-i*i)//i)
    return [i for i in range(m+1) if flags[i]]


def run_witness():
    P=primes(14_400_000)
    def gap(n): return P[n+1]-P[n]
    for r in (3,2,1):
        Q=2**r
        for n in range(2*r,len(P)-1):
            i=n-2*r
            j=i+r
            M=P[n]-P[i]
            if gap(n)<4*M: continue
            if any(gap(k)%Q for k in range(i,n)): continue
            t=(max(i,j)+2*r+1).bit_length()
            A=(Q**13-1)//(t+1)
            assert max(i,j)+2*r+2<=2**t and A*(t+1)<Q**13
            assert all((gap(i+k)-gap(j+k))%2**(k+1)==0 for k in range(r))
            assert all(gap(i+r+k)<=M for k in range(r)) and 4*M<=gap(j+r)
            print('actual prime run',P[i:n+1],'next',P[n+1])
            print('i j r t M A13',i,j,r,t,M,A)
            return
    raise AssertionError('no witness')


if __name__=='__main__':
    primitive()
    local_embed()
    cholesky()
    run_witness()
