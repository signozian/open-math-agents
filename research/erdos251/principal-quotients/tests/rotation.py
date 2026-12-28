"""Exercise the centered identity at all phases on small rational grids."""
from math import gcd


if not __debug__:
    raise SystemExit('Keep assertions enabled')


def saw(q,a):
    return a%q - (-a)%q


def pulse(q,a,t,n):
    return sum(saw(q,i*a+t) for i in range(1,n+1))


def centered(q,a):
    # Test 8 times the odd saw, including integral arguments.
    u=0
    for t in range(-1,q+1):
        k=(2*t+a)//(2*q)
        va=(2*(t-k*q)+a-q)**2
        s=0
        for n in range(2*q+1):
            d=t+n*a
            j=(2*d+a)//(2*q)
            vb=(2*(d-j*q)+a-q)**2
            if n:
                s+=saw(q,d)
            v=pulse(a,q%a,k*q-t,j-k)
            assert 4*(a*s+q*v)==vb-va
            assert abs(vb-va)<=q*q
            assert (j-k)*q<n*a+q
            u+=1
    return u


def fractions(q,a):
    x,y=q,a
    j,W,u,v=0,0,0,1
    while y:
        digit,r=divmod(x,y)
        W+=digit
        u,v=v,digit*v+u
        j+=1
        if r:
            d=[a*i%q for i in range(v)]
            assert len(set(d))==v
            # Rerun the inverse argument for a finite initial segment.
            H,L=0,0
            a1,b1=y,r
            col=[]
            p,t=q,a
            for _ in range(j):
                c,e=divmod(p,t)
                col.append(c)
                p,t=t,e
            for c in col[::-1]:
                H,L=(c*L+((2*L+1)*b1)//(2*a1),
                     c*H+((2*H+1)*b1)//(2*a1)+c//2)
                a1,b1=c*a1+b1,a1
            assert (a1,b1)==(q,a) and H+L+1<=v
            delta=4*(pulse(q,a,0,H)-pulse(q,a,0,L))
            assert delta>=(W-2*j)*q
            for M in range(u,v):
                for s in range(q):
                    assert 4*abs(pulse(q,a,s,M))<=(W+j+16)*q
        x,y=y,r


def maxima(q,a):
    # The next multiple misses, and earlier points are separated.
    if gcd(a,q)!=1:
        return 0
    tested=0
    for t in range(1,q//4+1):
        ids=[i for i in range(1,2*q+1) if min(i*a%q,-i*a%q)<=t]
        y=ids[0]
        e=min(y*a%q,-y*a%q)
        if e and all(min(i*a%q,-i*a%q)>2*t for i in range(1,y)):
            k=t//e
            hits=0
            for M in range(1,2*q+1):
                hits+=int(M in ids)
                assert hits*y<=M
                assert (hits*y==M)==(M%y==0 and M//y<=k)
            tested+=1
    return tested


def endpoints():
    tested=0
    for q in range(2,76):
        for a in range(q):
            for r in range(q//2+1):
                t=min(a,q-a)
                n=4*r+saw(q,a-r)-saw(q,a+r)
                assert 2*q*(t<r)<=n<=2*q*(t<=r)
                tested+=1
    return tested


def main():
    n=m=0
    for q in range(2,35):
        for a in range(1,q):
            n+=centered(q,a)
            fractions(q,a)
            m+=maxima(q,a)
    print('Centered rational checks',n,'maximizer checks',m,'endpoint checks',endpoints())


if __name__ == '__main__':
    main()
