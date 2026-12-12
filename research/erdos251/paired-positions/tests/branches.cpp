// Maximum family with opposite half-gap parity at the first difference.
// Sieve layout adapted from the sibling one-gap study.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using U=std::uint64_t;
using Id=std::uint32_t;
constexpr unsigned depth=11, cap=20;
constexpr unsigned ring=256, cutoff=20;
constexpr unsigned periods[]={1,12,60,420,2520,27720,360360};
static_assert((cutoff+1)*(cutoff+2)*4096 < (1u<<(cutoff+1)));

struct GapRow{
    Id end;
    std::array<std::uint16_t,depth> key;
    bool operator<(const GapRow &b)const{
        return key==b.key?end<b.end:key<b.key;
    }
};
using It=std::vector<GapRow>::const_iterator;
using Certificate=std::vector<Id>;

Certificate optimal(It a, It b,unsigned at=0){
    if(a==b)return {};
    if(b-a==1 || at==depth)return {a->end};
    std::array<Certificate,2> best;
    while(a!=b){
        auto v=a->key[at];
        auto stop=a+1;
        while(stop!=b && stop->key[at]==v)++stop;
        auto found=optimal(a,stop,at+1);
        auto &slot=best[(v/2)&1];
        if(found.size()>slot.size())slot=std::move(found);
        a=stop;
    }
    best[0].insert(best[0].end(),best[1].begin(),best[1].end());
    return std::move(best[0]);
}

struct Fetch{
    std::vector<GapRow> data;
    std::array<std::uint16_t,ring> g{};
    std::uint16_t gap(U i)const{return g[i%ring];}
    void finish(unsigned j,U p){
        std::sort(data.begin(),data.end());
        for(unsigned t:periods){
            std::vector<GapRow> rows;
            for(auto &row:data)if(row.end%t==0)rows.push_back(row);
            auto proof=optimal(rows.begin(),rows.end());
            std::sort(proof.begin(),proof.end());
            std::cout<<j<<','<<p<<','<<t<<','<<rows.size()<<','<<proof.size()<<',';
            for(size_t i=0;i<proof.size();++i){
                if(i)std::cout<<' ';
                std::cout<<proof[i];
            }
            std::cout<<'\n';
        }
        std::cout<<std::flush;
        data.clear();
    }
    void add(U rank,U p,U v){
        if(!v || v>=4096)throw std::runtime_error("invalid truncation bound");
        g[(rank-1)%ring]=v;
        // The extra 192 gaps cover the entire finite horizon.
        if(rank<192+(1u<<15))return;
        const U e=rank-192;
        bool good=true;
        for(unsigned h=0;h<cutoff;++h){
            if((h+1)*(h+2)*gap(e+h)>cap*(1u<<(h+1))){
                good=false;
                break;
            }
        }
        if(good){
            GapRow entry{static_cast<Id>(e),{}};
            for(unsigned k=0;k<depth;++k)entry.key[k]=gap(e-1-k);
            data.push_back(entry);
        }
        if(std::has_single_bit(e+1))finish(std::bit_width(e)-1,p);
    }
};

int main(int argc,char **argv){
    unsigned level=argc>1?std::stoul(argv[1]):26;
    if(level<15||level>28)return 2;
    const U target=(U{2}<<level)+191;
    const U limit=36*(target+2);
    unsigned root=1;
    while(U{root}*root<limit)++root;
    std::vector<bool> flags(root+1,true);
    std::vector<unsigned> divisors;
    for(unsigned p=3;p<=root;p+=2){
        if(!flags[p])continue;
        divisors.push_back(p);
        for(U i=U{p}*p;i<=root;i+=2*p)flags[i]=false;
    }
    Fetch data;
    std::cout<<"j,last_prime_read,period,eligible,maximum,end_ranks\n";
    const U block=1u<<18;
    std::vector<unsigned char> sieve(block);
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
            data.add(++rank,p,p-last);
            if(rank==target)return 0;
            last=p;
        }
    }
    throw std::runtime_error("sieve limit too small");
}
