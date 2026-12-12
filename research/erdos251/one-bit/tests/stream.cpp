// Read primes by an odd segmented sieve, retain small least factors,
// and compare the earlier-gap forecast with the true-height version.
// The 112-gap enclosure uses the quadratic bound in Remote.lean.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using U = std::uint64_t;
using Wide = unsigned __int128;
using F = std::uint16_t;
constexpr U depth=112;
constexpr Wide unit=Wide{1}<<depth;
constexpr U mask=(1u<<19)-1;
constexpr F cap=8193;
constexpr U slots=64;
using Counts=std::array<U,slots>;

struct Band {
    unsigned level=8;
    U start=0, end=0, primes=0, missed=0;
    std::array<U,cap+1> counts{};
    std::vector<Counts> earlier,truth;
    Band():earlier(cap+1),truth(cap+1){}
    void reset(U p){
        counts.fill(0);
        std::fill(earlier.begin(),earlier.end(),Counts{});
        std::fill(truth.begin(),truth.end(),Counts{});
        start=p;
        primes=missed=0;
    }
    void add(U next,U g,U deadline,U floor_tail,const std::vector<F>& least){
        ++primes;
        end=next;
        if(g>deadline)++missed;
        // Examine n=next-i for i=0,...,g-1. The endpoint still uses
        // the earlier word until it has itself been scored.
        const U diff=deadline-g;
        for(U i=0;i<g;++i){
            const F f=(i&1)?2:least[((next-i)>>1)&mask];
            ++counts[f];
            // Unsigned subtraction places negative slack above the cutoff.
            if(diff+i<slots)++earlier[f][diff+i];
            if(floor_tail+i<slots)++truth[f][floor_tail+i];
        }
    }
    void emit() const {
        const U N=U{1}<<level, length=end-start;
        if(primes!=N || counts[0]!=N)throw std::runtime_error("rank mismatch");
        U cut=0, survivors=length;
        while(2*survivors>3*N){
            if(++cut>=cap)throw std::runtime_error("increase factor cap");
            survivors-=counts[cut];
        }
        const U preset=U{1}<<(2*level/5);
        if(preset>=cap)throw std::runtime_error("preset factor too large");
        U prescribed=length;
        for(U i=1;i<=preset;++i)prescribed-=counts[i];
        const U a=length/(12*N), b=23*level/400;
        const std::pair<const char*,U> modes[]={
            {"calibrated",2*(7*length/(12*N)+1)},{"fixed",2*(2*level/5)},
            {"unit_6",12*a},{"unit_7",14*a},{"unit_9",18*a},
            {"prior_6",12*b},{"prior_7",14*b},{"prior_9",18*b}
        };
        for(auto [name,H]:modes){
            if(H>slots)throw std::runtime_error("increase histogram range");
            U totals[2][4]{};
            for(unsigned t=0;t<2;++t){
                const auto& hist=t==0?earlier:truth;
                for(U f=0;f<=cap;++f){
                    U num=0;
                    for(U k=0;k<H;++k)num+=hist[f][k];
                    totals[t][0]+=num;
                    if(!f || f>cut)totals[t][1]+=num;
                    if(!f || f>preset)totals[t][2]+=num;
                    if(!f)totals[t][3]+=num;
                }
            }
            std::cout<<level<<','<<N<<','<<start<<','<<end<<','<<missed<<','
                     <<cut<<','<<survivors<<','<<preset<<','<<prescribed<<','
                     <<name<<','<<H;
            for(const auto& row:totals)for(U x:row)std::cout<<','<<x;
            std::cout<<'\n';
        }
        std::cout.flush();
    }
};

struct Memory {
    U rank=0,prev=2;
    std::array<U,256> p{},g{},fold{};
    std::vector<F> least;
    Band band;
    Wide acc=0;
    explicit Memory():least(mask+1){p[0]=2;}
    bool prime(U next,unsigned lastLevel){
        const U gap=next-prev;
        if(gap==0 || gap>=4096)throw std::runtime_error("gap limit exceeded");
        g[rank%256]=gap;
        // The low k bits of the accumulated word suffice, with k<=10.
        fold[(rank+1)%256]=2*fold[rank%256]+gap;
        p[(++rank)%256]=next;
        prev=next;
        acc=2*acc+gap;
        if(rank>depth)acc-=unit*g[(rank-depth-1)%256];
        if(acc>=4096*unit)throw std::runtime_error("height range exceeded");
        if(rank<=depth+256)return false;
        U e=rank-depth-1;
        U endpoint=p[(e+1)%256], old=p[e%256];
        if(next-old>=2*(mask+1))throw std::runtime_error("least factor ring too small");
        if(e==(U{1}<<band.level))band.reset(old);
        Wide v=rank+2;
        Wide error=17*v*v+34*v+51;
        U floor_tail=static_cast<U>(acc>>depth);
        if((acc+error)>>depth!=floor_tail)throw std::runtime_error("ambiguous tail");
        const unsigned u=std::bit_width(band.level)-1;
        const auto k=u+std::bit_width(u+1)-1+4;
        if(u<3 || u+1>=36 || k>10)throw std::runtime_error("outside multiplier lookup");
        const U Q=U{1}<<k;
        const U deadline=Q-(2*fold[e%256])%Q; // d=2
        band.add(endpoint,endpoint-old,deadline,floor_tail,least);
        if(e+1==(U{2}<<band.level)){
            band.emit();
            if(band.level==lastLevel)return true;
            ++band.level;
        }
        return false;
    }
};

int main(int argc,char** argv){
    const unsigned j=argc>1?std::stoul(argv[1]):28;
    if(j<8 || j>28)return 2;
    const U limit=36*((U{2}<<j)+depth+2);
    unsigned root=2;
    while(U{root}*root<limit)++root;
    std::vector<bool> live(root+1,true);
    std::vector<unsigned> small;
    for(unsigned q=3;q<=root;q+=2){
        if(!live[q])continue;
        small.push_back(q);
        for(U i=U{q}*q;i<=root;i+=2*q)live[i]=false;
    }
    std::reverse(small.begin(),small.end());
    const U half=1u<<18;
    std::vector<F> marks(half);
    Memory m;
    std::cout<<"j,ranks,p_start,p_end,misses,stop,adaptive_size,fixed_cut,fixed_size,"
               "mode,width,all_yes,adaptive_yes,fixed_yes,prime_yes,"
               "true_all,true_adaptive,true_fixed,true_prime\n";
    for(U lo=3;lo<limit;lo+=2*half){
        const U hi=std::min(limit,lo+2*half);
        std::fill(marks.begin(),marks.end(),0);
        for(unsigned q:small){
            U square=U{q}*q;
            if(square>=hi)continue;
            U n=std::max(square,lo+(q-lo%q)%q);
            if(!(n&1))n+=q;
            const F value=static_cast<F>(std::min<unsigned>(cap,q));
            // Smaller prime divisors overwrite larger ones.
            for(U i=(n-lo)/2;i<half;i+=q)marks[i]=value;
        }
        for(U i=0;i<half;++i){
            const U n=lo+2*i;
            if(n>=hi)break;
            m.least[(n>>1)&mask]=marks[i];
            if(marks[i]==0 && m.prime(n,j))return 0;
        }
    }
    throw std::runtime_error("increase streaming limit");
}
