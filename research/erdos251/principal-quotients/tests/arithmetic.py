"""Cross-check all report endpoints and, if provided, the actual byte streams."""
import csv
import hashlib
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit('Keep assertions enabled')
root = Path(__file__).parent
K = 2**31
digests = {
    'prefix': (536870944,'2684c78da8cf7d2892c14a2fde5ca492a62e259f1134a75b13e9da37da10272d'),
    'first.bin': (1268653221,'ce9f92a8530f5063f60eed50fc8f84a26dbb8b856879aace171e2f565600fb15'),
    'second.bin': (1268676189,'009d7d16f6be70268bf26a6c18e73d99342352cda0659c16fa32205a8b87bcfe'),
    'first.ret': (268435456,'a0fe73571eacdb9fc4343b568bdb0ae77d8accf950b3b2293efe5316b8bf6755')
}
digests['second.ret'] = digests['first.ret']


def verify(directory):
    for name,(length,expected) in digests.items():
        f = directory/name
        assert f.stat().st_size == length
        h = hashlib.sha256()
        with f.open('rb') as stream:
            while buf := stream.read(1<<20):
                h.update(buf)
        assert h.hexdigest() == expected
        print(name,length,expected)


def table(path):
    with (root/path).open() as f:
        return [list(map(int,r)) for r in list(csv.reader(f))[1:]]


def check(t, directory):
    m,size,full,first,second,cut,u,v,a,b,height,mark,bits = t
    assert m in (1,2)
    prefix,name = ('','first') if m==1 else ('double-','second')
    q = table(prefix+'quotients.csv')
    e = table(prefix+'envelope.csv')
    s, = table(prefix+'profile.csv')
    assert len(q)==len(e)==32 and q[-1][0]==e[-1][0]==size
    assert full>=e[-1][1] and K<full<min(first,second)+1
    assert K+1 < v <= K+56 and u<=v and min(a,b)>v+height
    assert a>=b and height==87+m and cut%2==0
    assert s[2]+180<cut and s[7]+180<cut
    assert 0<size-cut<512 and size-512<mark<cut and mark%2==1
    assert bits==K-3 and q[-1][1] < 2**32
    assert [r[0] for r in e] == [r[0] for r in q]
    for l,h in zip(q,q[1:]):
        assert l[1] <= h[1] and l[3]<=h[3]
        assert 1 <= h[2] <= h[0] and 1<=h[4]<=h[0]
    for l,h in zip(e,e[1:]):
        assert all(l[j]<=h[j] for j in [1,2,3,5])
        assert h[0]-l[0] <= h[2]-l[2]
    if directory is not None:
        data=(directory/(name+'-verify.log')).read_text().splitlines()
        lines=[r for r in data if r.startswith(('Certified ','Tail-safe ','Shared '))]
        assert len(lines)==3
        numbers=[int(n) for line in lines for n in re.findall(r'\d+',line)]
        assert numbers==t[2:]
        rows=[list(map(int,r.split(','))) for r in data[1:33]]
        assert rows==e
    print('Endpoint tables passed for normalization',m,'through step',cut)


def main():
    path=Path(sys.argv[1]) if len(sys.argv)==2 else None
    if path is not None:
        verify(path)
    a,b=table('endpoints.csv')
    assert a[0]==1 and b[0]==2
    check(a,path)
    check(b,path)


if __name__=='__main__':
    main()
