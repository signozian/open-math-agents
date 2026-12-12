"""Evaluate the streamed residue histograms as exact rational numbers."""
import sys
from fractions import Fraction
from pathlib import Path
w=Path(__file__).parent
rows=['j,k,N,Q,B,sum_r,floor_1e12_reciprocal']
for line in Path(sys.argv[1]).read_text().splitlines():
    j,k,first,last,*v=map(int,line.split())
    assert j==7+len(rows)
    N=2**j
    Q=2**k
    assert sum(v)==N and len(v)==Q
    B=last-first+1
    raw=sum(i*count for i,count in enumerate(v,1))
    value=sum(Fraction(count*Q,N*i+B) for i,count in enumerate(v,1))
    rows.append(','.join(map(str,[j,k,N,Q,B,raw,(value.numerator*10**12)//value.denominator])))
old=(w/'short_sieve.csv').read_text().splitlines()
assert rows[:len(old)]==old, 'independent exact results differ'
print(*rows,sep='\n')
