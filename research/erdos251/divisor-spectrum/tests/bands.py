"""Integer computations for the divisor test on bands of actual primes."""
import csv
import sys
from math import isqrt
from moments import coefficients


def prime_list(y):
    f=bytearray([1])*(y+1)
    f[:2]=bytes(2)
    for i in range(2,isqrt(y)+1):
        if f[i]:
            f[i*i::i]=bytes((y-i*i)//i+1)
    return [i for i,v in enumerate(f) if v]


def width(j):
    u=j.bit_length()-1
    return u+(u+1).bit_length()-1+4


def power_fold(p,e,k):
    total=0
    for i in range(e-k,e):
        total=2*total+p[i+1]-p[i]
    return total%(1<<k)


def experiment(p,j,J,M,w):
    N=1<<j
    k=width(j)
    q=1<<k
    d=2
    assert 4<=j.bit_length()<36
    start=p[N]
    stop=p[2*N]
    # The short example uses a=1, D=256 and k=width(j).
    wave=[w[1]]*(stop-start)
    for x,coef in enumerate(w[2:],2):
        if not coef:
            continue
        for n in range((start//x+1)*x,stop+1,x):
            wave[n-start-1]+=coef
    full=end=miss=seed=signed=0
    left=power_fold(p,N,k)
    for e in range(N,2*N):
        gap=p[e+1]-p[e]
        deadline=2*(q-(d*left)%q)//d
        seed+=1<<(q-deadline)
        for h in range(1,min(gap,deadline)+1):
            n=p[e]+h
            idx=n-start-1
            if j<=10 or n%997==0:
                assert wave[idx]==sum(v for x,v in enumerate(w) if x and n%x==0)
            bit=q-deadline+h
            full+=1<<bit
            signed+=(wave[idx]**2-M)<<bit
        assert wave[p[e+1]-start-1]==J
        if gap<=deadline:
            end+=1<<(q-deadline+gap)
        else:
            miss+=1
        left=(2*left+gap)%q
        if e%137==0:
            assert left==power_fold(p,e+1,k)
    assert 2*end-full==2*(seed-(miss<<q))
    assert 2*signed>=J**2*(2*end-full)
    scale=10**12
    # In a second run use exactly the parameters of SmallBias.
    # Bound every score by the largest one using a single comparison
    # of exponents. The powers in the scores would be too big to store.
    m=60*j
    k_full=k+2*m+5
    extra=["","",""]
    if k_full<=N and j>=16:
        big_q=1<<k_full
        word=power_fold(p,N,k_full)
        small=big_q
        for e in range(N,2*N):
            g=p[e+1]-p[e]
            slack=big_q-(2*word)%big_q-g
            small=min(small,slack)
            word=(2*word+g)%big_q
        assert stop-start<=30*N*j
        # The absolute centered test is at most 2*D^4.
        assert small>2*m+34+(30*j).bit_length()
        extra=[m,k_full,small.bit_length()]
    return [j,N,k,stop-start,miss,(full*scale)//((stop-start)<<q),
            (end*scale)//(N<<q),(signed*scale)//((J**2*N)<<q),*extra]


def main():
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["j","ranks","k_short","integers","missed","mean_all_1e12",
                  "mean_primes_1e12","bias_1e12","m_long","k_long","min_slack_bits"])
    p=prime_list(4500000)
    _,J,M,w=coefficients(256)
    assert len(p)>(1<<18)
    for j in range(8,18):
        out.writerow(experiment(p,j,J,M,w))


if __name__=="__main__":main()
