"""Check the shared denominator relation at the small power by integer arithmetic."""
from pathlib import Path
from math import gcd
import hashlib
from witness import prefix

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root = Path(__file__).parent


def one(W, Q, m, n):
    x,y = Q,m*W % Q
    u,v = (1,0),(m*W//Q,1)
    for _ in range(n):
        a,r = divmod(x,y)
        x,y = y,r
        u,v = v,(u[0]+a*v[0],u[1]+a*v[1])
    B=1<<40992
    H=1<<38
    assert 34*(82025+2)**2+34*(82025+2)+51 <= H
    assert abs(u[0]*v[1]-u[1]*v[0])==1
    q = v[1]
    assert 2*Q+B*u[1]*m*(W+H) < B*Q*u[0]
    assert Q+3*B*Q*v[0] < 3*B*q*m*W
    assert 2*B*q*m*(W+H) <= Q+2*B*Q*v[0]
    assert gcd(v[0],q)==1
    e = q*m*W - v[0]*Q
    assert Q < 3*B*e and 2*B*(e+q*m*H) < Q
    assert all(k*B*(e+q*m*H) <= Q for k in (1,2))
    assert 3*B*e > Q
    print(n,'digits, first return bits',q.bit_length(),'and exact maximizing lengths q and 2q.')
    print('SHA-256 of the minimal little-endian denominator bytes:',
          hashlib.sha256(q.to_bytes((q.bit_length()+7)//8,'little')).hexdigest())
    return q


if __name__ == '__main__':
    W = prefix(82025)
    Q = 1<<82025
    a = one(W,Q,1,23938)
    b = one(W,Q,2,23738)
    assert 1<<40989 < b < 1<<40990 and a == 2*b
