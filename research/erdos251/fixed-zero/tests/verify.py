"""Verify the variable stopping certificate by two independent directions."""
from pathlib import Path
import csv
import os
import shlex
import subprocess
import tempfile

folder=Path(__file__).parent.resolve()


def compile_source(tmp, stem):
    binary=Path(tmp)/stem
    command=shlex.split(os.environ.get('CXX','c++'))
    subprocess.run([*command,'-std=c++17','-O3',str(folder/(stem+'.cpp')),'-o',str(binary)],check=True)
    return binary


def invoke(exe,*args):
    out=subprocess.check_output([exe,*map(str,args)],text=True)
    return [tuple(map(int,line.split(','))) for line in out.splitlines()]


def check_small(back):
    # Independent integer recurrence. Explicitly enumerate destinations,
    # including the full ranges at the saturated column.
    p=[i for i in range(2,300) if all(i%j for j in range(2,i))]
    tested=0
    for n,d,L,c in [(8,1,7,23),(8,27,40,1),(19,3,5,5),(24,5,37,123),(30,1,96,252)]:
        rows=invoke(back,n,d,L,c,*range(n))
        assert len(rows)==n
        for k,out in enumerate(rows):
            state=[0]*(L+1)
            for t in range(n+k-1,-1,-1):
                u=d*(p[t+1]-p[t])
                new=[]
                for x in range(L+1):
                    vals=[(n+k-t)*c if t>=n else 2**60]
                    for gain,cost in [(1,c),(2,x)]:
                        y=gain*x-u
                        if x==L:
                            for v in range(L+1):
                                if v==L or v>=y: vals.append(cost+state[v])
                        elif y>=0:
                            vals.append(cost+state[min(L,y)])
                    new.append(min(vals))
                state=new
            b=d*p[2*n-1]+c*k
            assert out==(n,d,L,c,k,min(state),b,min(state)-b)
            tested+=1
    print(tested,'independent small tables passed.',flush=True)


def verify_one(back,fwd,row):
    n,d,L,c,upper,v0,k,r,next_r=row
    assert n==2**20 and upper==d*34136029 and L==1024*d and c==3*L
    assert 0<k<n-1 and 8*d*100*(2*n+2)**2 <= (1 << (n-k))
    assert 0<r and next_r<=0
    assert invoke(fwd,n,d,L,c)==[row]
    rows=invoke(back,n,d,L,c,0,k,k+1)
    assert len(rows)==3
    for j,margin,actual in zip([0,k,k+1],[v0-upper,r,next_r],rows):
        b=upper+c*j
        assert actual==(n,d,L,c,j,b+margin,b,margin)
    print(f'd={d}   k={k}   fixed cost={v0}   margin={r}   next={next_r}',flush=True)


def run():
    with (folder/'pressure.csv').open() as f:
        data=list(csv.reader(f))
    results=[tuple(map(int,row)) for row in data[1:]]
    assert [a[1] for a in results]==[1,2,3,5,7,11,31]
    with tempfile.TemporaryDirectory() as tmp:
        back=compile_source(tmp,'pressure')
        fwd=compile_source(tmp,'forward')
        check_small(back)
        for row in results:verify_one(back,fwd,row)
    print('Forward and backward costs agree on every listed denominator.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
