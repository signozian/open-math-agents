// Stream the primes once for both the one-gap comparison and the exponential score.
// The odd segmented sieve follows window-sieve/tests/windows/histogram.cpp.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
constexpr U headroom=256;
constexpr U ring_size=512;
constexpr U cut=20;
constexpr U gap_limit=4096;
constexpr U unit=U{1}<<cut;
static_assert((cut+1)*(cut+2)*gap_limit < 2*unit);

unsigned lg(U x){ if(!x) throw std::runtime_error("log of zero"); return std::bit_width(x)-1; }
U factor(U e){
    // For all ranks used by this run, 2! is the largest possible factor.
    if(e>(U{1}<<32)) throw std::runtime_error("outside factorial lookup");
    return e>=256 ? 2 : 1;
}

struct Samples{
    U n=0,first=0,last=0;
    U one_miss=0,strong_miss=0,simultaneous=0;
    U sum_depth=0,sum_lag=0,sum_argmax=0,max_depth=0,max_lag=0,max_argmax=0;
    U past=0;
    unsigned level=8;
    unsigned width=0;
    U q=0;
    std::array<U,ring_size> primes{},gaps{};
    std::array<U,cut> coeff{};
    std::vector<U> final_at,paid_at,start_at;
    std::ofstream out,hist;
    explicit Samples(const char *table,const char *freq):out(table),hist(freq){
        if(!out||!hist) throw std::runtime_error("cannot open output");
        out<<"j,count,p_min,p_end,d,miss,strict_miss,all_divisors_miss,sum_depth,max_depth,sum_r,max_r,sum_h,max_h\n";
        for(U h=0;h<cut;++h) coeff[h]=((h+1)*(h+2))<<(cut-h-1);
        reset();
    }
    void reset(){
        n=first=last=one_miss=strong_miss=simultaneous=0;
        sum_depth=sum_lag=sum_argmax=max_depth=max_lag=max_argmax=0;
        width=lg(level)+lg(lg(level)+1)+4;
        q=U{1}<<width;
        final_at.assign(q+1,0); paid_at.assign(q+1,0); start_at.assign(q+1,0);
    }
    U g(U rank)const{return gaps[rank%(ring_size)];}
    void observe(U rank,U p,U gap){
        if(!gap || gap>=gap_limit) throw std::runtime_error("revisit finite cutoff");
        primes[rank%ring_size]=p;
        gaps[(rank-1)%ring_size]=gap;
        if(rank<=headroom) return;
        const U e=rank-headroom;
        // The low k bits of this unsigned recurrence always suffice when k<64.
        past=2*past+g(e-1);
        if(e<256) return;
        const U d=factor(e/2);
        const U C=8*factor(e)*factor(e)*factor(e+1);
        const U a=g(e-1);
        // No r>=24 can pass. The last inequality would imply 2^r<4096(r+2)(r+3),
        // and the ratio of the two sides increases from r=1.
        static_assert((U{1}<<24) > 4096*26*27);
        U limit=0,rmax=0,seen=0;
        for(U r=0;r<24;++r){
            seen=std::max(seen,g(e-1-r)<<r);
            const U bound=(r+2)*(r+3)*a;
            if(seen<=bound){limit=bound;rmax=r;}
            if(seen>25*26*a)break;
        }
        const unsigned k=lg(C*limit);
        if(k>=35 || k>e) throw std::runtime_error("depth overflow");
        const U Q=U{1}<<k;
        U B=0,hmax=0;
        // For h>=cut the charge is <1, by the globally checked gap bound.
        for(U h=0;h<cut;++h){
            const U v=coeff[h]*g(e+h);
            if(v>B){B=v;hmax=h;}
        }
        if(B<unit)throw std::runtime_error("invalid cap");
        const U R=Q-((d*past)&(Q-1));
        one_miss+=R*unit>d*B;
        strong_miss+=R*unit>d*d*B;
        simultaneous+=(R*unit>d*d*B)&&((Q-(past&(Q-1)))*unit>d*B);
        sum_depth+=k;sum_lag+=rmax;sum_argmax+=hmax;
        max_depth=std::max(max_depth,U{k});
        max_lag=std::max(max_lag,rmax);
        max_argmax=std::max(max_argmax,hmax);
        // The fixed-width score uses d_j=2. Its integer coordinate at the
        // next prime may be negative. F(v)=1 when v is nonpositive.
        const U y=q-((2*past)&(q-1)), gap_after=g(e);
        ++start_at[y];
        ++paid_at[y>=gap_after?y-gap_after:0];
        if(y>=gap_after)++final_at[y-gap_after];
        if(!n)first=primes[e%ring_size];
        last=primes[(e+1)%ring_size];
        ++n;
        if(e+1==(U{2}<<level)){
            if(n!=(U{1}<<level)) throw std::runtime_error("incomplete sample");
            out<<level<<','<<n<<','<<first<<','<<last<<','<<d<<','<<one_miss<<','
               <<strong_miss<<','<<simultaneous<<','<<sum_depth<<','<<max_depth<<','
               <<sum_lag<<','<<max_lag<<','<<sum_argmax<<','<<max_argmax<<'\n'<<std::flush;
            hist<<level<<' '<<width<<' '<<last-first;
            for(U i=0;i<=q;++i)hist<<' '<<final_at[i]<<' '<<paid_at[i]<<' '<<start_at[i];
            hist<<'\n'<<std::flush;
            if(!hist||!out)throw std::runtime_error("output error");
            ++level;
            reset();
        }
    }
};

int main(int argc,char **argv){
    if(argc!=4)return 2;
    const unsigned max_level=std::stoul(argv[1]);
    if(max_level<8 || max_level>29)return 2;
    Samples sample(argv[2],argv[3]);
    const U target=(U{2}<<max_level)-1+headroom;
    const U limit=36*(target+2);
    unsigned cutoff=1;
    while(U{cutoff}*cutoff<limit)++cutoff;
    std::vector<bool> base(cutoff+1,true);
    std::vector<unsigned> divisors;
    for(unsigned p=3;p<=cutoff;p+=2){
        if(!base[p])continue;
        divisors.push_back(p);
        for(U i=U{p}*p;i<=cutoff;i+=2*p)base[i]=false;
    }
    const U block=1u<<18;
    std::vector<std::uint8_t> sieve(block);
    U rank=0,last=2;
    for(U lo=3;lo<limit;lo+=2*block){
        std::fill(sieve.begin(),sieve.end(),1);
        const U hi=std::min(limit,lo+2*block);
        for(unsigned p:divisors){
            const U square=U{p}*p;
            if(square>=hi)break;
            U hit=std::max(square,lo+(p-lo%p)%p);
            if(!(hit&1))hit+=p;
            for(U i=(hit-lo)/2;i<block;i+=p)sieve[i]=0;
        }
        for(U i=0;i<block;++i){
            if(lo+2*i>=hi)break;
            if(!sieve[i])continue;
            const U p=lo+2*i;
            ++rank;
            sample.observe(rank,p,p-last);
            if(rank==target){
                std::cout<<"Primes read "<<rank+1<<", last prime "<<p<<'\n';
                return 0;
            }
            last=p;
        }
    }
    throw std::runtime_error("increase the sieve limit");
}
