"""Exclude all masks by reading only their last retained labels.

The output is an exact test of a whole interval at each input length.
The proof of absence uses a necessary condition, so it does not stop
with a claim of success if a branch survives the chosen depth.
"""
from functools import lru_cache
from math import isqrt


def initial(n):
    limit = 40*n+100
    odd = bytearray([1]) * ((limit+1)//2)
    odd[0]=0
    for p in range(3,isqrt(limit)+1,2):
        if odd[p//2]:
            q = (p*p)//2
            odd[q::p] = bytes(1+(len(odd)-1-q)//p)
    return ([2]+[2*j+1 for j,c in enumerate(odd) if c])[:2*n+1]


def local(n,exponent,depth):
    p = initial(n)
    assert len(p)==2*n+1
    D = (1<<(n-3))//p[-1]
    jump = 1<<exponent
    origin = ((7*D//10)//jump)*jump
    assert 3*origin>2*D and 4*(origin+jump)<3*D
    F = 0
    for x in p[n:2*n]:
        F=2*F+x
    den=1<<n
    power=1<<depth
    mask=den*power-1

    @lru_cache(None)
    def viable(i,j,y,allow):
        if j==0:
            return True
        if i<j or allow<0:
            return False
        if (y-p[i-1])%2==0 and viable(i-1,j-1,((y-p[i-1])>>1)%(1<<(j-1)),allow):
            return True
        return allow>0 and viable(i-1,j,y,allow-1)

    attempted =0
    maxe=-1
    for a in range(exponent):
        h=(origin>>a)+1
        pre=(h*F+den//2)&mask
        delta=(2*F)&mask
        for _ in range(1<<(exponent-a-1)):
            gap=abs((pre&(den-1))-den//2)
            assert gap>0
            e=n-a-3-(gap-1).bit_length()
            if e>=0:
                assert n-e-a>=depth
                z=pre>>n
                residue=(-z*pow(h%power,-1,power))%power
                attempted+=1
                maxe=max(maxe,e)
                if viable(n,depth,residue,e):
                    raise ArithmeticError(('Unresolved suffix',n,(h<<a)-origin,e))
                if viable.cache_info().currsize>150000:
                    viable.cache_clear()
            pre=(pre+delta)&mask
            h+=2
    viable.cache_clear()
    return ','.join(map(str,(n,exponent,jump-1,depth,attempted,maxe,0)))


def rows(end=12):
    yield 'n,bits,length,depth,terminal_candidates,max_omissions,surviving_candidates'
    for b in range(7,end+1):
        yield local(1<<b,(8*b+4)//5,min(160,1<<(b-1)))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    for row in rows():
        print(row,flush=True)
