"""Exact geometric scores and their prime/all-integer ratios."""
from fractions import Fraction
from pathlib import Path
import csv, sys

HERE=Path(__file__).parent
SCALE=10**12

def measure(j,width,span,counts):
    n=2**j
    q=1<<width
    assert width==j.bit_length()+j.bit_length().bit_length()+2
    assert len(counts)==3*(q+1)
    final,paid,start=(counts[i::3] for i in range(3))
    assert sum(final)<=n and sum(start)==sum(paid)==n
    # r = j/(j+c) is exactly exp(-t) at t = log(1+c/j).
    for c in (1,2,4,8):
        den=(j+c)**q
        x=den
        P=M=0
        for v in range(q+1):
            P+=x*final[v]
            M+=x*(paid[v]-start[v])
            if v<q:
                x,rem=divmod(x*j,j+c)
                assert rem==0
        rate=Fraction(c,j+c)
        pr=Fraction(P,den*n)
        allints=Fraction(M,den*span)/rate
        assert 0<pr<=1 and 0<allints<=1
        excess=Fraction(P-M,den*n)
        assert excess==pr-rate*Fraction(span,n)*allints
        yield [j,c,width,span,*(int(y*SCALE//1) for y in (pr,allints,pr/allints,excess))]

def main():
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["j","c","k","span","prime_1e12","all_1e12","ratio_1e12","contrast_1e12"])
    for idx,line in enumerate((HERE/"score-counts.txt").read_text().splitlines(),8):
        j,k,span,*counts=map(int,line.split())
        assert j==idx
        out.writerows(measure(j,k,span,counts))

if __name__=="__main__":
    main()
