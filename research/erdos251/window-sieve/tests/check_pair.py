"""Finite conditional averaging, Selberg and two-mark Gram calculations.
Independent enumeration at small primes, including collisions of outside sites.
"""
from decimal import Decimal as D, getcontext
from itertools import product, combinations
from math import prod
from check_local_model import y

getcontext().prec=60
tol=D('1e-48')


def norm(m):
    return sum(m,D())/len(m)


def q0(n,d):
    return D(n)/D(d)


def test_extension():
    primes=(5,7,11)
    k=3
    # Tables of x_i at each position. The last index k denotes a constant.
    tab=[[[y(p,k,i,s)/D(p).sqrt() for i in range(k)]+[D(1)]
          for s in range(p)] for p in primes]
    # Include the constant and many monomials of different supports.
    coeff={t:q0(5+3*t[0]-t[1]+4*t[2],19)
           for t in product(range(k+1),repeat=len(primes))
           if prod(p for p,r in zip(primes,t) if r!=k)<=77}
    def value(rows):
        return sum(a*prod(row[r] for row,r in zip(rows,t)) for t,a in coeff.items())
    plain={s:value([table[res] for table,res in zip(tab,s)])
           for s in product(*(range(p) for p in primes))}
    sets=[A for j in range(len(primes)+1)
          for A in combinations(range(len(primes)),j)
          if prod(primes[a] for a in A)<=55]
    J=sum(prod(q0(1,primes[a]-2) for a in A) for A in sets)
    n=0
    for i,j in product(range(k),repeat=2):
        if i==j: continue
        masks=product((False,True),repeat=len(primes))
        avg=[[norm([table[s][r] for s in range(p) if s not in (i,j)])
                for r in range(k+1)] for p,table in zip(primes,tab)]
        both=norm([v*v for s,v in plain.items() if i not in s and j not in s])
        full=[]
        selberg=[]
        for mask in masks:
            DJ=sum(prod(q0(1-(primes[a]-1)*mask[a],primes[a]-2)
                        for a in A) for A in sets)/J
            vals=[]
            for s in product(*[([j] if yes else [a for a in range(p) if a not in (i,j)])
                               for yes,p in zip(mask,primes)]):
                star=value([avg[b] if r==j else tab[b][r] for b,r in enumerate(s)])
                if j not in s:
                    assert abs(DJ-1)<tol and abs(star-plain[s])<tol
                vals.append(star*star)
                selberg.append(DJ*DJ)
                full.append(star*star*DJ*DJ)
                n+=1
            assert norm(vals) <= both+tol
        assert abs(norm(selberg)-1/J)<tol and norm(full)<=both/J+tol
    return n


def test_local():
    total=0
    for p,A,U in [(11,(0,2),(4,6,8)),(13,(0,2,6),(4,8,10)),(17,(),(6,8,10))]:
        k=len(U)
        d=p-len(A)
        others=sorted(set(range(p))-set(A)-set(U))
        tags=list(U)+others
        tab=[[D(1)]+[y(d,k,i,s)/D(p).sqrt() for i in range(k)] for s in range(d)]
        for r in range(k+1):
            for E in combinations(U,r):
                for H in [(),(2*p+U[0],),(3*p+U[1],5*p+U[1]),(2*p,4*p+7)]:
                    denied={h%p for h in E+H}-set(A)
                    f=q0(p,p-1)**(r+len(H))
                    for i,j in product(range(k+1),repeat=2):
                        main=(D(1) if i==j==0 else q0(int(i==j),p))
                        left=f*(main-sum((row[i]*row[j] for t,row in zip(tags,tab) if t in denied),D())/d)
                        right=f*q0(d-len(denied),d)*norm([row[i]*row[j] for t,row in zip(tags,tab)
                                                          if t not in denied])
                        assert abs(left-right)<tol
                        total+=1
    return total


if __name__=='__main__':
    print('Selberg and conditional averaging states:',test_extension())
    print('restricted Gram entries including collisions:',test_local())
    mu=.08*.45/(30*1.02)
    assert 2/(10000*D(2).ln()) < D(str(mu))/4
    assert D(30)*D('.08')*D('.75')**2>D('1.3')
