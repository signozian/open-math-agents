"""Exact finite multiplier means by exhaustive masks and Euclidean division."""
from fractions import Fraction
from math import gcd, prod


def prime_data(count):
    primes = []
    for x in range(2,10000):
        if all(x%p for p in primes if p*p<=x):
            primes.append(x)
            if len(primes) == count:
                return primes
    raise ValueError('The example cutoff is too large')


def examples(mode,n):
    labels = {
        'P': lambda: prime_data(2*n+1),
        'A': lambda: [2*i+3 for i in range(2*n+1)],
        'B': lambda: [4*i+3+2*(i%2) for i in range(2*n+1)],
        'C': lambda: [4*i+3+2*(i==3) for i in range(2*n+1)],
    }
    return labels[mode]()


def word(p):
    s = 0
    for x in p:
        s = 2*s+x
    return s


def first_hit(z,q,eps,limit):
    # q is the exact denominator. eps is the tolerance in the numerator.
    # The first return among these m is a convergent. Every other hit is a
    # multiple at the same rational center because 2*limit*eps < q.
    x,y = q,z%q
    a,b = 0,1
    while y>eps and b<=limit:
        h,r = divmod(x,y)
        x,y = y,r
        a,b = b,a+b*h
    if b>limit:
        return None
    assert y and y==min((b*z)%q,(-b*z)%q)
    return b,min(limit//b,eps//y)


def data(p,n):
    assert len(p)>2*n and all(x<y for x,y in zip(p,p[1:]))
    V = word(p[n:2*n])
    W = V
    numer,denom = [0]*n,[0]*n
    for i in reversed(range(n)):
        B = W - (p[i+1]<<(2*n-1-i))
        assert B>0
        gap = (p[i+1]-p[i])<<(2*n-1-i)
        c = gcd(gap,3*B)
        numer[i],denom[i] = gap//c,(gap+3*B)//c
        W += p[i]<<(2*n-1-i)
    D = (1<<(n-3))//p[2*n]
    assert D>=1
    return D,V,numer,denom


def members(p,n):
    # Emit (mask, multiplier); sorted later for comparison to a reverse scan.
    D,V,c,d = data(p,n)
    def walk(i,k,z,A):
        if i<n:
            yield from walk(i+1,k+1,(z<<1)+p[i],A)
            yield from walk(i+1,k,z,A|(1<<i))
        elif k>=3:
            q = 1<<(n+k)
            ans = first_hit((z<<n)+V,q,1<<(k-3),D)
            if ans:
                b,t = ans
                for j in range(1,t+1):
                    yield A,j*b
    return walk(0,0,0,0)


def weight_num(c,d,A):
    return prod(a if A>>i & 1 else b for i,(a,b) in enumerate(zip(c,d)))


def round_down(x,places=16):
    z = x.numerator*10**places//x.denominator
    s = str(z).zfill(places+1)
    return s[:-places]+'.'+s[-places:]


def sample(mode,n):
    p = examples(mode,n)
    D,V,c,d = data(p,n)
    counts,sums = [0]*3,[0]*3
    seen = set()
    for A,m in members(p,n):
        seen.add(A)
        k = n-A.bit_count()
        z = (word(x for i,x in enumerate(p[:n]) if not(A>>i&1))<<n)+V
        q = 1<<(n+k)
        assert min(z*m%q,(-z*m)%q)<=1<<(k-3)
        j = 0 if m<=D//4 else 1 if m<=D//2 else 2
        counts[j]+=1
        sums[j]+=weight_num(c,d,A)
    den = prod(d)
    mean = Fraction(sum(sums),den*D)
    upper = Fraction(sums[2],den*(D-D//2))
    if mode in ['A','B','C']:
        b = {'A':1,'B':3,'C':8}[mode]
        # The missing infinite tail at the cut is explicit.
        last = {'A':Fraction(4*n+5), 'B':Fraction(8*n+7)+Fraction(2,3),
                'C':Fraction(8*n+7)}[mode]
        end = int(Fraction(1<<(n-3))/last)
        assert upper >= Fraction(max(0,end//b-(D//2)//b),D-D//2)
    return ','.join(map(str,[mode,n,D,len(seen),*counts,round_down(mean),round_down(upper)]))


def rows():
    yield 'input,n,D,masks,first_quarter_pairs,second_quarter_pairs,upper_half_pairs,M,upper_half_mean'
    for n in (16,17,18,19,20):
        for mode in ('P','A','B','C'):
            yield sample(mode,n)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    for row in rows():
        print(row,flush=True)
