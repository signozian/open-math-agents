"""Check broad families of omissions and all denominators through one bound."""
from pathlib import Path
from math import isqrt
from array import array
import io,sys,csv
if hasattr(sys,'set_int_max_str_digits'):
    sys.set_int_max_str_digits(0)


def primes(n):
    limit=1<<26
    odds=bytearray([1])*(limit//2)
    odds[0]=0
    for i in range(3,isqrt(limit)+1,2):
        if odds[i//2]:
            lo=i*i//2
            odds[lo::i]=bytes(1+(len(odds)-1-lo)//i)
    z=array('I',[2])
    for idx,good in enumerate(odds):
        if good:
            z.append(2*idx+1)
            if len(z)==n:
                return z
    raise ValueError("Sieve limit too small")


def fold(a):
    n=len(a)
    if n<=250:
        z=0
        for x in a:z=2*z+x
        return z
    m=n//2
    return (fold(a[:m])<<(n-m))+fold(a[m:])


def farey(x,den,bound):
    a,b,c,d=0,1,1,0
    while den:
        q,r=divmod(x,den)
        if b+q*d>bound:break
        a,b,c,d=c,d,a+q*c,b+q*d
        x,den=den,r
    if not den:return None
    q=(bound-b)//d
    a+=q*c
    b+=q*d
    if a*d>b*c:a,b,c,d=c,d,a,b
    return a,b,c,d


def certificate(z,m,P):
    Q=1<<m
    left=z-1
    right=z+P+1
    bound=isqrt(Q//(P+2))
    while bound:
        t=farey(left+right,2*Q,bound)
        if t is not None:
            a,b,c,d=t
            if a*Q<b*left and d*right<c*Q:
                assert b*c-a*d==1 and 0<b and 0<d
                return b+d
        bound//=2
    return 1


def run():
    n=1<<20
    p=primes(2*n)
    report=io.StringIO()
    f=csv.writer(report,lineterminator='\n')
    f.writerow('half_length block_count block_length allowed_deletions lower_power_of_ten worst_block last_label'.split())
    for j in [7,8,9,10,11,12,13,14,15,16]:
        m=1<<j
        lower=[]
        for start in range(0,n,m):
            a=p[start:start+m]
            z=fold(a)
            if start==0 or m<=1024:
                check=0
                for x in a:check=2*check+x
                assert z==check
            lower.append(certificate(z,m,p[-1]))
        A=min(lower)
        t=len(str(A-1))-1
        assert 10**t<A and 10**(t+1)>=A
        line=[n,len(lower),m,len(lower)-1,t,lower.index(A),p[-1]]
        f.writerow(line)
        print(*line,flush=True)
    path=Path(__file__).with_name('strips.csv')
    if sys.argv[1:]==['--write']:path.write_text(report.getvalue())
    assert path.read_text()==report.getvalue()


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
