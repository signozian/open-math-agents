"""Finite tests for the marked-moment cap. Python 3.10+, standard library.
Every equality and positivity comparison below is in rational arithmetic.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod, ceil


def falling(n,j):
    return prod(range(n-j+1,n+1))


def multiply(a,b):
    c=[F()]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j]+=x*y
    return c


def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
            for i in range(max(len(a),len(b)))]


def derivative(a):
    return [i*x for i,x in enumerate(a) if i]


def integral(a,h):
    return sum(x*h**(i+1)/(i+1) for i,x in enumerate(a))


def check_factors():
    total=0
    for h in (F(1,8),F(2,7),F(1,2),F(8,9)):
        family=[]
        for i in range(7):
            B=[F()]*i+[h,F(-1)]
            A=multiply([1,-1],B)
            f=[-x for x in derivative(A)]
            Tf=add(f,[-x for x in B])
            g=[-x for x in derivative(B)]
            # J(Tf) is integral of g, with Tf=(1-x)*g.
            assert Tf==multiply([1,-1],g)
            assert integral(g,h)==integral(f,h)
            family.append((f,Tf))
        for (f,Tf),(g,Tg) in product(family,repeat=2):
            assert integral(multiply(Tf,Tg),h)==integral(multiply(f,g),h)-integral(f,h)*integral(g,h)
            total+=1
    print('triangular inner products',total)


def bound(q,lam):
    # Smallest integer R >= q and >= B(q-1,lambda).
    r=q-1
    if r>=2*lam:
        return max(q,ceil(r+2*lam))
    R=q
    while R<lam+F(r,2) or (R-lam-F(r,2))**2<2*r*lam:
        R+=1
    return R


def grid(q,lam,R):
    # It suffices to check polynomials vanishing at q distinct nodes.
    # Touchard moments computed from E[X^(i+1)]=lambda*E[(1+X)^i].
    means=[F(1)]
    for i in range(q):
        means.append(lam*sum(comb(i,j)*means[j] for j in range(i+1)))
    count=0
    for zeros in combinations(range(R+1),q):
        vals=[prod(k-j for j in zeros) for k in range(R+1)]
        if min(vals)<0<max(vals):
            continue
        p=[F(-1 if min(vals)<0 else 1)]
        for j in zeros:
            p=multiply(p,[-j,1])
        if sum(x*y for x,y in zip(p,means))<0:
            return False,count
        count+=1
    return True,count


def check_grid():
    total=0
    for q,lam in product(range(1,10),(F(1,4),F(1),F(3,2),F(9,4),F(4))):
        R=bound(q,lam)
        ok,n=grid(q,lam,R)
        assert ok,(q,lam,R)
        total+=n
    print('grid extreme rays',total)


def kraw(M,p,j,y):
    return sum(F(comb(y,i)*comb(M-y,j-i))*(1-p)**i*(-p)**(j-i) for i in range(j+1))


def check_binomial():
    total=0
    for M,p in [(8,F(1,13)),(17,F(3,7)),(14,F(5,11))]:
        dist=[comb(M,y)*p**y*(1-p)**(M-y) for y in range(M+1)]
        norm=[comb(M,j)*(p*(1-p))**j for j in range(M+1)]
        pol=[[kraw(M,p,j,y) for y in range(M+1)] for j in range(M+1)]
        for i,j in product(range(M+1),repeat=2):
            vals=[prob*pol[i][y]*pol[j][y] for y,prob in enumerate(dist)]
            assert sum(vals)==int(i==j)*norm[i]
            first=sum(y*x for y,x in enumerate(vals))
            lo=min(i,j)
            if i==j:
                assert first==norm[i]*(M*p+i*(1-2*p))
            elif abs(i-j)==1:
                assert first>0
                assert first**2==norm[i]*norm[j]*(M-lo)*(lo+1)*p*(1-p)
            else:
                assert first==0
            total+=1
    print('binomial matrix entries',total)


def coeff(nodes,j,t):
    return prod(F(t-a,j-a) for a in nodes if a!=j) if j in nodes else F()


def allocation(K,q,R,lam):
    w=[lam**j/factorial(j) for j in range(K+1)]
    def test(rows):
        return all(sum(w[t]*max(0,-rows[t][j]) for t in rows)<=w[j] for j in range(R+1))
    candidates=[]
    for nodes in combinations(range(R+1),q+1):
        a={t:[coeff(nodes,j,t) for j in range(R+1)] for t in range(R+1,K+1)}
        if test(a):
            break
        candidates.append(a)
    else:
        for A,B in combinations(candidates,2):
            for m in range(1,32):
                a={t:[(m*x+(32-m)*y)/32 for x,y in zip(A[t],B[t])] for t in A}
                if test(a):
                    break
            else:
                continue
            break
        else:
            raise ValueError('no simple interpolation found for this test instance')
    for t in a:
        for h in range(q+1):
            assert sum(a[t][j]*falling(j,h) for j in range(R+1))==falling(t,h)
    assert test(a)
    return a


def psd(mat):
    # Exact symmetric elimination for a positive semidefinite matrix.
    n=len(mat)
    z=[list(row) for row in mat]
    assert all(z[i][j]==z[j][i] for i in range(n) for j in range(i))
    for k in range(n):
        diag=z[k][k]
        assert diag>=0
        if not diag:
            assert all(z[i][k]==0 for i in range(k+1,n))
            continue
        for i in range(k+1,n):
            x=z[i][k]/diag
            for j in range(k+1,n):
                z[i][j]-=x*z[k][j]


def check_completion():
    # Normalized indicator functions of small disjoint cubes in the simplex.
    K=7
    side=F(1,17)
    assert (K+2)*side<1
    cells=[x for x in product(range(2),repeat=K) if sum(x)<=2]
    # The uncompressed pair of projections at each coordinate is exactly
    # (side * all-ones matrix, I - side * all-ones matrix).
    lam=2*K*side/(1-2*side)
    samples=0
    for q in (2,3,4):
        R=bound(q,lam)
        assert R<K
        a=allocation(K,q,R,lam)
        def entry(S,x,y):
            j=len(S)
            d=sum(x[i]!=y[i] for i in range(K) if i not in S)
            # Sum all D_T(x,y) with fixed size t and T containing S.
            def total(t):
                return side**t*sum(comb(d,r)*comb(K-j-d,t-j-r)*(-side)**(d-r)*
                    (1-side)**(K-d-t+r) for r in range(min(d,t-j)+1) if t-j-r<=K-j-d)
            if j>R: return F()
            return total(j)+sum(a[t][j]*total(t)/comb(t,j) for t in a)
        # Coordinate permutations reduce positivity to one group per size.
        for j in range(R+1):
            S=range(j)
            mat=[[entry(S,x,y) for y in cells] for x in cells]
            psd(mat)
            samples+=len(cells)**2
        # Independently sum every marginal on the smaller subspace.
        for h in range(q+1):
            J=frozenset(range(h))
            for x,y in product(cells[:4],repeat=2):
                value=sum(entry(J|frozenset(A),x,y)
                    for n in range(R-h+1) for A in combinations(range(h,K),n))
                expected=side**h*int(all(x[i]==y[i] for i in range(h,K)))
                assert value==expected
                samples+=1
        print('finite completion: K, order, support limit',K,q,R)
    print('completion entries and marginals',samples)


if __name__=='__main__':
    check_factors()
    check_grid()
    check_binomial()
    check_completion()
