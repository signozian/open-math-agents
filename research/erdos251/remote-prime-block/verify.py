"""Verify a local prime block and the resulting denominator bound for Erdős 251.

Usage: python verify.py [--jobs 6] [--backend flint|pari] [--gp /path/to/gp]
FLINT requires python-flint. PARI requires gp. Both use rigorous primality tests.
All interval, composite, rank and Farey checks use integer arithmetic.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import json
import re
import subprocess


def require(ok, message):
    if not ok:
        raise ValueError(message)


def has_composite_witness(n):
    # One failed Fermat test or a nontrivial square root of 1 proves compositeness.
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        t=n-1
        while t%2==0:
            t//=2
        y=pow(a,t,n)
        if y==1 or y==n-1:
            continue
        while t<(n-1)//2:
            t*=2
            y=y*y%n
            if y==n-1:
                break
        else:
            return True
    return False


def check_chunk(args):
    start, primes, backend, gp = args
    end = primes[-1]
    mask=bytearray(b'\x01')*(end-start+1)
    # Multiples have explicit proper factors, even if the divisor is composite.
    for div in range(2,4097):
        offset=(-start)%div
        if offset<len(mask):
            mask[offset::div]=bytes(1+(len(mask)-1-offset)//div)
    for prime in primes:
        require(mask[prime-start], f'small divisor of {prime}')
        mask[prime-start]=0
    for pos,flag in enumerate(mask):
        if flag:
            n=start+pos
            require(has_composite_witness(n),f'missing prime or witness for {n}')
    if backend=='flint':
        from flint import fmpz
        for prime in primes:
            require(fmpz(prime).is_prime(),f'composite listed as prime: {prime}')
    else:
        # GP uses isprime, not ispseudoprime. A single checked expression
        # prevents an error in one candidate from being masked by a later print.
        values=','.join(map(str,primes))
        command='v=['+values+']; print(sum(i=1,#v,isprime(v[i])))\n'
        r=subprocess.run([gp,'-q','-f'],input=command,text=True,capture_output=True,check=True)
        require(not r.stderr and r.stdout.strip()==str(len(primes)),
                'PARI primality check failed: '+r.stderr[-300:])
    return len(primes)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',type=int,default=4)
    ap.add_argument('--backend',choices=['flint','pari'],default='flint')
    ap.add_argument('--gp',default='gp')
    args=ap.parse_args()
    require(args.jobs>0,'jobs must be positive')
    data=Path(__file__).with_name('block.json').read_bytes()
    j=json.loads(data)
    require(j['anchor_bits']==256,'wrong anchor')
    x=2**256
    require(type(j['first_offset']) is int and j['first_offset']>0,'invalid first prime')
    gaps=j['gaps']
    require(len(gaps)==12288 and all(type(g) is int and g>0 for g in gaps),'invalid gaps')
    primes=[x+j['first_offset']]
    A=0
    for g in gaps:
        primes.append(primes[-1]+g)
        A=A*2+g
    Q=primes[-1]
    E=100*(Q+8)**2
    scale=1<<len(gaps)
    a,b=map(int,j['left'])
    c,d=map(int,j['right'])
    source=Path(__file__).with_name('RemoteBlock.lean').read_text()
    constants={'endpoint':Q,'gapWord':A,'a':a,'b':b,'c':c,'f':d}
    for name, value in constants.items():
        pattern=rf'^(?:private )?def {name} : ℕ := ([0-9]+)$'
        matches=re.findall(pattern,source,re.MULTILINE)
        require(matches==[str(value)],f'Lean constant differs from block data: {name}')
    require(min(b,d)>0 and b*c-a*d==1,'Farey determinant')
    require(a*scale < A*b and (A+E)*d < c*scale,'tail enclosure')
    require(b+d>10**1771,'odd-denominator bound')
    # At x=2^256: 256*pi(x) >= x-log2(x+1) > x-257.
    # Since x/256 is integral, pi(x) >= x/256-1.
    require(x//256-1>10**74,'rank lower bound')
    chunks=[]
    begin=x
    for pos in range(0,len(primes),160):
        group=primes[pos:pos+160]
        chunks.append((begin,group,args.backend,args.gp))
        begin=group[-1]+1
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        count=sum(pool.map(check_chunk,chunks))
    require(count==12289,'prime count')
    print(f'{count} consecutive primes verified by {args.backend}')
    print(f'Interval [2^256, 2^256+{Q-x}], first prime offset {primes[0]-x}')
    print(f'Farey determinant 1, denominator sum has {len(str(b+d))} decimal digits')
    print('For S=a/(2^v d) in lowest terms with d odd: v>10^74 or d>10^1771.')
    print('block.json sha256',sha256(data).hexdigest())


if __name__=='__main__':
    main()
