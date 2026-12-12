// Run and jump examples with known zero-based indices, using a segmented sieve.
#include <algorithm>
#include <array>
#include <string>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using U64 = std::uint64_t;
int main() {
    U64 limit=15000000000ULL;
    unsigned cutoff=1;
    while(U64{cutoff}*cutoff<limit) ++cutoff;
    std::vector<bool> base(cutoff+1,true);
    std::vector<unsigned> divisors;
    for(unsigned p=3;p<=cutoff;p+=2) {
        if(!base[p]) continue;
        divisors.push_back(p);
        for(U64 i=U64{p}*p;i<=cutoff;i+=2*p) base[i]=false;
    }
    const U64 block=1u<<18;
    std::vector<std::uint8_t> sieve(block);
    U64 rank=0;
    std::array<U64,64> previous{};
    previous[0]=2;
    std::array<bool,10> found{};
    std::array<bool,10> weak{};
    unsigned howmany=0;
    for(U64 lo=3;lo<limit;lo+=2*block) {
        std::fill(sieve.begin(),sieve.end(),1);
        U64 hi=std::min(limit,lo+2*block);
        for(unsigned p:divisors) {
            U64 square=U64{p}*p;
            if(square>=hi) break;
            U64 hit=std::max(square,lo+(p-lo%p)%p);
            if(!(hit&1)) hit+=p;
            for(U64 i=(hit-lo)/2;i<block;i+=p) sieve[i]=0;
        }
        for(U64 i=0;i<block;++i) {
            if(lo+2*i>=hi) break;
            if(!sieve[i]) continue;
            const U64 prime=lo+2*i;
            ++rank;
            previous[rank%64]=prime;
            auto p=[&](unsigned i){return previous[(rank-i)%64];};
            auto g=[&](unsigned i){return p(i)-p(i+1);};
            if(g(0)<16) continue;
            for(unsigned r=2;r<=6 && 2*r+1<=rank;++r) {
                if(found[r] && weak[r]) continue;
                U64 step=1ULL<<r;
                if(g(0)<4*step) break;
                U64 maxgap=0;
                bool ok=true;
                for(unsigned j=1;j<=2*r;++j) {
                    if(g(j)%step) {ok=false;break;}
                    if(j<=r) maxgap=std::max(maxgap,g(j));
                }
                if(!ok || 4*maxgap>g(0))continue;
                U64 span=p(1)-p(2*r+1);
                bool big=4*span<=g(0);
                if((big && !found[r]) || !weak[r]) {
                    std::cout<<"r "<<r<<" rank "<<rank-2*r-1<<" span "<<span<<" max "<<maxgap<<" jump "<<g(0)<<" full "<<big<<" :";
                    for(int j=2*r+1;j>=0;--j)std::cout<<' '<<p(j);
                    std::cout<<std::endl;
                    if(big)found[r]=true;
                    weak[r]=true;
                    ++howmany;
                }
            }
        }
    }
    std::cout<<"checked "<<rank+1<<" primes"<<std::endl;
    return howmany?0:1;
}
