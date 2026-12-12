// Exact enclosures for prime-gap tails in physical dyads.
// The odd segmented sieve follows the earlier window-sieve study.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=std::uint64_t;
using Wide=unsigned __int128;
constexpr unsigned depth=104;
constexpr Wide scale=Wide{1}<<depth;
constexpr U ln2lo=12486629536330718ULL; // floor(2^54 log(2))
constexpr U ln2hi=ln2lo+1;
constexpr unsigned splits[]={1,2,4,8,12,16,24}; // denominator 4

struct Row{
    U n=0,ambiguous=0,near=0,marked=0,small=0;
    std::array<U,8> bins{};
    void add(unsigned j,Wide lower,Wide upper,U last,U g0,U g1,U w){
        ++n;
        auto edge=[&](unsigned num,bool right){
            return (Wide{j}*(right?ln2hi:ln2lo)*num)<<(depth-56);
        };
        bool settled=true;
        unsigned bin=0;
        for(auto c:splits){
            if(upper<edge(c,false))break;
            if(lower<=edge(c,true)){
                ++ambiguous;
                settled=false;
                break;
            }
            ++bin;
        }
        if(settled)++bins[bin];
        bool local=last%4==0 && g0%4==0 && g1%4==0 &&
            Wide{std::max({last,g0,g1})}*scale<edge(4,false);
        if(local && lower>edge(2,true) && upper<edge(4,false))++near;
        if(w==8 && g0%16==0 && upper<edge(4,false))++marked;
        if(upper<edge(1,false))++small;
    }
    void show(unsigned j) const {
        std::cout<<j<<','<<n;
        U total=ambiguous;
        for(U a:bins){std::cout<<','<<a;total+=a;}
        if(total!=n)throw std::runtime_error("incomplete classification");
        std::cout<<','<<ambiguous<<','<<near<<','<<marked<<','<<small<<'\n';
    }
};

struct State{
    std::array<U,256> p{},g{};
    std::array<Row,32> by{};
    unsigned maxLevel;
    Wide acc=0;
    U rank=0,prev=2,past=0;
    explicit State(unsigned hi):maxLevel(hi){p[0]=2;}
    bool add(U next){
        if(next<=prev || next-prev>=4096)throw std::runtime_error("gap range");
        const U diff=next-prev;
        g[rank%256]=diff;
        prev=next;
        p[(++rank)%256]=next;
        acc=2*acc+diff;
        if(rank>depth)acc-=scale*g[(rank-depth-1)%256];
        if(acc>=4096*scale)throw std::runtime_error("word range");
        if(rank<=depth)return false;
        U e=rank-depth;
        past=(2*past+g[(e-1)%256])%16;
        U prime=p[e%256];
        unsigned j=std::bit_width(prime)-1;
        if(j>maxLevel)return true;
        if(j>=14){
            // Remote251.G_le_poly at e + depth.
            Wide v=rank+2;
            Wide err=17*v*v+34*v+51;
            by[j].add(j,acc,acc+err,g[(e-1)%256],g[e%256],g[(e+1)%256],past);
        }
        return false;
    }
};

int main(int argc,char **argv){
    unsigned level=argc>1?std::stoul(argv[1]):31;
    if(level<14||level>31)return 2;
    U limit=(U{2}<<level)+(1<<22);
    unsigned root=1;
    while(U{root}*root<limit)++root;
    std::vector<bool> flags(root+1,true);
    std::vector<unsigned> divisors;
    for(unsigned p=3;p<=root;p+=2){
        if(!flags[p])continue;
        divisors.push_back(p);
        for(U i=U{p}*p;i<=root;i+=2*p)flags[i]=false;
    }
    State s(level);
    const U block=1u<<18;
    std::vector<unsigned char> sieve(block);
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
            if(sieve[i] && s.add(lo+2*i)){
                std::cout<<"j,n,lt_025,025_to_05,05_to_1,1_to_2,2_to_3,3_to_4,4_to_6,gt_6,ambiguous,congruent4,bit4,small_confirmed\n";
                for(unsigned j=14;j<=level;++j)s.by[j].show(j);
                std::cerr<<"Primes read "<<s.rank+1<<", last prime "<<s.prev<<'\n';
                return 0;
            }
        }
    }
    throw std::runtime_error("insufficient guard interval");
}
