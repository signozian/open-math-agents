"""A finite exact arc witness for the failure of coefficient ten."""
from pathlib import Path
from witness import prefix
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def floors(n, q, a, b):
    v = 0
    while n:
        h, a = divmod(a,q)
        k, b = divmod(b,q)
        v += n*(n-1)//2*h + n*k
        n, b = divmod(n*a+b,q)
        a, q = q, a
    return v


def twice_scaled(n, den, step):
    return n*(n+1)*step - den*(n+2*floors(n, den, step, step))


def construct(den, step, j, size, cost):
    x, y = den, step
    partial = []
    for _ in range(j):
        m, r = divmod(x,y)
        partial.append(m)
        x, y = y, r
    assert partial[-1] == size and sum(partial) == cost
    n, t = 0, 0
    for i in range(len(partial)-1, -1, -1):
        x, y = partial[i]*x+y, x
        def walk(m, positive):
            r = ((2*m*x + y-1)//(2*y) if positive else (2*m+1)*x//(2*y))
            assert r >= 0 and (2*r+1)*y//(2*x) == m
            return r
        n = walk(n, i%2==0)
        t = walk(t, i%2==1)
    assert (x, y) == (den, step)
    return n, t


def check(m,j,size,cost,d):
    L = 65536
    den = 1 << L
    step = m*prefix(L) % den
    data = Path(__file__).with_name(('double-' if m==2 else '')+'oscillation.hex')
    if sys.argv[1:] == ['--write']:
        p, q = construct(den,step,j,size,cost)
        data.write_text(hex(p)+'\n'+hex(q)+'\n')
    a, b = (int(s,16) for s in data.read_text().split())
    M = a+b+1
    assert 0 <= min(a, b) and M < den//m
    jump = abs(twice_scaled(a,den,step)-twice_scaled(b,den,step))
    margin = 2*M*M*m*100*(L+2)**2
    assert jump-margin > d*M.bit_length()*den
    print('Normalization',m,'length in bits',M.bit_length(),
          'excess exceeds', (jump-margin)//den, 'competing bound', d*M.bit_length())


if __name__ == '__main__':
    check(1,16442,973919,1225736,10)
    check(2,16396,486959,720374,6)
