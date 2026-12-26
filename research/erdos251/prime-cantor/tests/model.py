"""Small exact checks for the signed terms, the truncation and the path count."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod


def centered(p, v, site):
    return Q(1-p*int((v+site)%p == 0),p-1)


def coordinates():
    checks = 0
    for p in (5, 7, 11, 13):
        for i in range(4):
            u = [centered(p, v, i) for v in range(p)]
            assert sum(u) == 0 and sum(x*x for x in u) == Q(p,p-1)
            for j in range(4):
                if i == j:
                    continue
                v = [centered(p, r, j) for r in range(p)]
                assert sum(a*b for a,b in zip(u,v))/p == -Q(1,(p-1)**2)
                one = [t for t in range(p) if (t+i)%p]
                assert all(u[t] == Q(1,p-1) for t in one)
                assert sum(v[t] for t in one)/(p-1) == -Q(1,(p-1)**2)
                checks += 1
    print(f'Checked {checks} ordered pairs of distinct residues.')


def independence():
    # Empty label, followed by three labels of increasing cost.
    slots = (0,1,2,3)
    coeff = (1,Q(2,5),Q(1,4),Q(1,6))
    volume = (1,Q(1,2),Q(1,4),Q(1,8))
    V = Q(1,3)
    events = 0
    for H in range(2,6):
        for R,limit in [(1,2),(2,4),(3,4)]:
            words = [x for x in product(slots,repeat=H)
                     if sum(x) <= limit and sum(bool(i) for i in x) <= R]
            def mass(x):
                return prod(coeff[j]**2*volume[j]*V for j in x if j)
            B = sum(map(mass,words))
            for site in range(H):
                pool = {}
                for x in words:
                    key = x[:site]+x[site+1:]
                    pool[key] = pool.get(key,0)+coeff[x[site]]*volume[x[site]]
                forced = sum(mass(x)*c*c for x,c in pool.items())
                absent = sum(mass(x) for x in words if not x[site])
                one_side = 0
                for x in words:
                    if x[site]:
                        continue
                    for j in slots[1:]:
                        if sum(x)+j <= limit and sum(bool(h) for h in x) < R:
                            one_side += mass(x)*coeff[j]*volume[j]
                assert absent >= (1-Q(R,H))*B
                assert forced >= absent+2*one_side
                events += 1
    print(f'Checked {events} insertions with both size and support restrictions.')


def states():
    checked = 0
    for B in range(2,8):
        for d in range(1,9):
            for gaps in product(range(2,9,2),repeat=3):
                W = 0
                for x in gaps:
                    W = B*W+x
                start = (d*W+B**3-1)//B**3
                for y0 in (start,start+1):
                    y,r = y0,y0%d
                    for x in gaps:
                        assert y%d == r
                        yp = B*y-d*x
                        assert yp >= 0
                        assert yp//d+x == B*(y//d)+(B*r)//d
                        r,y = B*r%d,yp
                    assert y+d*W == B**3*y0
                    assert y >= (-d*W)%B**3
                    checked += 1
    print(f'Checked {checked} integer paths for ratios two through seven.')


def sieve_square():
    # On this tiny complete period every combination can be checked exactly.
    ps = (5,7,11,13)
    shifts = (0,1,2)
    D = 70
    divs = [t for r in range(len(ps)+1) for t in combinations(ps,r) if prod(t) <= D]
    w = {t:prod(Q(len(shifts),p-len(shifts)) for p in t) for t in divs}
    norm = sum(w.values())
    avg = 0
    for n in range(prod(ps)):
        bad = [p for p in ps if any((n+x)%p == 0 for x in shifts)]
        value = sum(prod(Q(len(shifts)-p*int(p in bad),p-len(shifts)) for p in t)
                    for t in divs)/norm
        if not bad:
            assert value == 1
        avg += value*value
    assert avg/prod(ps) == 1/norm
    print(f'Checked the upper square on all {prod(ps)} residues.')


def interpolate():
    """Check the finite interpolation and the exact quadratic charge."""
    checks = 0
    for x in product(range(2), repeat=4):
        p = {0:Q(1)}
        n = len(x)
        mesh = Q(1,2**n)
        b = {}
        for j in range(n):
            J = tuple(range(max(0,j-2),j))
            for size in range(len(J)+1):
                for T in combinations(J,size):
                    s = 2**j+sum(2**t for t in T)
                    lead = Q(1,2**(n-j-1))*prod(x[:max(0,j-2)])*(x[j]-Q(1,2))
                    A = lead*prod(x[t]-Q(1,2) if t in T else Q(1,2) for t in J)
                    b[s] = b.get(s,0) + A/(s*mesh)
        assert sum(j*mesh*a for j,a in b.items()) == prod(x)-mesh
        L = max(b)
        u = Q(1,100)
        assert u*sum(abs(a) for a in b.values()) < Q(1,4)
        # Solve c_j = u sum_l b_(j+l) c_l with c_0 = 1.
        arr = [[Q(int(j==t))-u*b.get(j+t,0) for t in range(1,L+1)]
                +[u*b.get(j,0)] for j in range(1,L+1)]
        for i in range(L):
            assert arr[i][i]
            arr[i] = [val/arr[i][i] for val in arr[i]]
            for j in range(L):
                if j != i and arr[j][i]:
                    arr[j] = [a-arr[j][i]*c for a,c in zip(arr[j],arr[i])]
        p.update({j+1:v[-1] for j,v in enumerate(arr)})
        assert sum(abs(p[j]) for j in range(1,L+1)) < 1
        for j in range(1,L+1):
            assert p[j] == u*sum(p[l]*b.get(j+l,0) for l in p)
        deriv = sum(j*mesh*p[j] for j in p)/sum(p.values())
        err = sum(min(i,j)*mesh*b[i]*p[j] for i in b for j in p)
        assert deriv == u*(prod(x)-mesh)-u*err/sum(p.values())
        checks += 1
    print(f'Checked all {checks} bit patterns in the four-band interpolation.')


def mixing():
    """Integrate the signed high-prime transition, including the zero label."""
    for p in (5,7,11,13):
        for K in range(1,5):
            x = Q(1,p)
            vals = list(product(range(2),repeat=K))
            ps = [x**sum(t)*(1-x)**(K-sum(t)) for t in vals]
            rows = [[a*(1-sum(t))/(1-K*x) for t,a in zip(vals,ps)]]
            for i in range(K):
                rows.append([a*t[i]/x for t,a in zip(vals,ps)])
            assert all(sum(r)==1 for r in rows)
            for j,b in enumerate(ps):
                assert sum(r[j]*(x if i else 1-K*x) for i,r in enumerate(rows)) == b
            for i in range(K):
                assert not sum(u for u,t in zip(rows[i+1],vals) if not t[i])
                assert sum(u for u,t in zip(rows[0],vals) if not t[i]) == 1+(K-1)*x*x/(1-K*x)
    print('Checked the signed mixtures for four primes and up to four sites.')


if __name__ == '__main__':
    coordinates()
    independence()
    states()
    sieve_square()
    interpolate()
    mixing()
