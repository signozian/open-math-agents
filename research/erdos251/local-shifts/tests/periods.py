"""Separate local prime tails modulo one and check the remote summaries."""
from pathlib import Path
from fractions import Fraction as F
from csv import reader
from shifts import table, word, primes

N = 1<<64
guard = 256


def log_bounds(x):
    t=F(x-1,x+1)
    lo=sum(2*t**i/i for i in range(1,202,2))
    return lo,lo+2*t**203/(203*(1-t*t))


def rank_bound():
    # Every prime power has coefficient zero or one in the factorial ratio.
    assert all(i-i//2-i//3-i//5+i//30 in (0,1) for i in range(30))
    n=10**18-10
    assert n%30==0
    alpha=sum(log_bounds(p)[0]/p for p in (2,3,5))-log_bounds(30)[1]/30
    log_n=18*log_bounds(10)[1]
    assert alpha>F(921,1000) and log_n<F(4145,100)
    assert alpha*n-1-3*log_n>22*10**15*log_n


def empty_band():
    high=10**18+46*10**9
    y=high
    cost=steps=0
    while y>1:
        cost+=y
        y=(y+1)//2
        steps+=1
    assert steps<=60 and cost<=2*high+60
    upper=42*10**15
    lower=22*10**15
    assert 50*2**50+2*high+60<50*upper
    first,last=5*10**15+1,10**16
    most=2*10**15
    assert 2*last+most<=lower and most<=first
    assert 100*(11*last+2)**2<2**127 and 127<first
    assert 1+upper-9*first < -32


def remote():
    path = Path(__file__).with_name('billion.csv')
    with path.open() as src:
        it=reader(src)
        assert next(it)==['start','stop','terminal_prime','minimum_units',
                          'order_at_minimum','prime_at_minimum','word_at_minimum']
        anchor=list(map(int,next(it)))
        rows=[list(map(int,line)) for line in it]
    assert len(rows)==100
    assert anchor==[0,0,1000000045999989649,0,0,1000000045999989649,18019621658896602057]
    x=anchor[-1]
    prior=anchor[2]
    for j,(begin,end,stop,d,k,p,y) in enumerate(rows):
        assert begin==j*10**7+1 and end==begin+10**7-1
        assert begin<=k<=end and 10**18<stop<=p<prior
        assert d==min((x-y)%N,(y-x)%N) and d-2>2**32
        prior=stop
    assert prior==1000000004553641197
    best=min(rows,key=lambda r:r[3])
    assert best[3:5]==[5019824456,242619236]
    assert 100*(10**18+46*10**9+2)**2 < 2**127
    print('Remote summaries consistent. Use check-billion.sh for both full sieves.')


def main():
    rank_bound()
    empty_band()
    remote()
    n=2**20
    ps=primes(17000000)
    assert len(ps)>=n+guard and 100*(n+guard+2)**2 < 2**127
    ps=ps[:n+guard]
    x=0
    codes=[0]*(n+1)
    for j in range(len(ps)-1,-1,-1):
        x=(x+(ps[j]<<64))//2
        if j<=n: codes[j]=x%N
    for j in [0,1,2,17,128,500,n-1,n]:
        end=min(j+512,len(ps))
        a=word(ps[j:end])
        y=(a>>(end-j-64))%N
        assert (codes[j]-y)%N<=1
    rows=[['last_rank','last_prime','pairs','first','second','first_word',
           'second_word','minimum_units','lower_units']]
    for exponent in range(4,21):
        last=2**exponent
        order=sorted(range(last+1),key=codes.__getitem__)
        minimum,i,j=min(((codes[b]-codes[a])%N,a,b)
                        for a,b in zip(order,order[1:]+order[:1]))
        assert minimum>2
        assert all(codes[a]<codes[b] for a,b in zip(order,order[1:]))
        rows.append([last,ps[last],last*(last+1)//2,i,j,codes[i],codes[j],minimum,minimum-2])
    table('periods.csv',rows)


if __name__=='__main__':
    main()
