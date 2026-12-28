"""Check ordered pairs, boundary counts and the first excess by enumeration."""
from math import gcd


def check(a,d,q,error):
    k=min(error,d-error)
    # Orient both the fraction and the real step toward a positive error.
    a=a if error==k else d-a
    p=(a*q-k)//d
    assert gcd(p,q)==1 and q*a-p*d==k
    c=pow(p,-1,q) if q>1 else 0
    opened=closed=half=0
    actual=[]
    for m in range(1,3*d+q+1):
        y=(a*m)%d
        opened+=min(y,d-y)<k
        closed+=min(y,d-y)<=k
        half+=y<k or y>=d-k
        if min(y,d-y)<=k:
            actual.append(m)
        value=2*m*k//d
        assert value-half in (0,1)
        assert closed==half+(m+d-q)//d
        assert opened==half-(m+q)//d
        if m<d+q:
            assert closed-value in (0,1)
        if m==d+q:
            assert closed-value==2
        assert opened*d<2*m*k
    groups=[q]
    for h in range(1,4*k+1):
        numerator=(d+c*k)*h
        m=q*(numerator//(q*k))-h*c
        if numerator%(q*k)==0:
            assert h%k==0
            groups.append(m-q)
        groups.extend([m,m+q])
    assert groups[:len(actual)]==actual
    return 3*d+q


def main():
    if not __debug__:
        raise SystemExit('Keep assertions enabled')
    steps=profiles=0
    for d in range(3,127):
        for a in range(1,d):
            if gcd(a,d)!=1:
                continue
            best=d
            for q in range(1,d):
                error=a*q%d
                k=min(error,d-error)
                if k>=best:
                    continue
                best=k
                if 2*q*k<d:
                    steps+=check(a,d,q,error)
                    profiles+=1
    assert (profiles,steps)==(14484,3915422)
    # A strict distance record need not satisfy the half-area bound.
    a,d,q=6,23,3
    k=min(a*q%d,-a*q%d)
    assert all(min(a*s%d,-a*s%d)>k for s in range(1,q))
    count=sum(min(a*j%d,-a*j%d)<k for j in range(1,17))
    assert (k,count)==(5,7) and count*d>32*k
    print('Checked',profiles,'critical arcs and',steps,'prefixes.')
    print('The supercritical control gives an open frequency strictly above the mean.')


if __name__=='__main__':
    main()
