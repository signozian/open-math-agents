// Optional rank offsets from 10^18. The main certificates need no global table.
// The four reference values are listed in increasing order.
#ifdef NDEBUG
#error Enable assertions to verify the scan
#endif
#include <cstdint>
#include <cassert>
#include <vector>
#include <algorithm>
#include <iostream>

using U = std::uint64_t;
using I = std::uint32_t;
constexpr U low = 1000000000000000000ULL;
constexpr U labels[] = {1000000029292284271ULL,1000000029978558881ULL,
                         1000000045694617081ULL,1000000045724493337ULL};
constexpr U root=1000000100;
constexpr U span=1ULL<<25;
static_assert(root*root>labels[3]);
struct Prime { I p, next; };

std::vector<Prime> bases() {
    std::vector<bool> prime(root/2+1,true);
    std::vector<Prime> out;
    out.reserve(51000000);
    for (U p=3;p<=root;p+=2) {
        if (!prime[p/2]) continue;
        for (U t=p*p;t<=root;t+=2*p) prime[t/2]=false;
        U dist=(p-(low+1)%p)%p;
        if (dist&1) dist+=p;
        assert((low+1+dist)%p==0 && dist/2<p);
        out.push_back({I(p),I(dist/2)});
    }
    return out;
}

int main() {
    auto ps=bases();
    std::vector<U> a(span/64);
    U pos=0,count=0;
    std::cout << "prime,earlier_primes_above_base\n";
    for (U p=low+1;p<=labels[3];p+=span*2) {
        std::fill(a.begin(),a.end(),~U(0));
        for (auto& t:ps) {
            U u=t.next;
            for (;u<span;u+=t.p) a[u/64]&=~(U(1)<<(u%64));
            t.next=I(u-span);
        }
        U used=0;
        while(pos<4 && labels[pos]<p+2*span) {
            U k=(labels[pos]-p)/2;
            for(;used<k/64;++used) count+=__builtin_popcountll(a[used]);
            U bit=U(1)<<(k%64);
            assert((a[k/64]&bit)!=0);
            U add=__builtin_popcountll(a[k/64]&(bit-1));
            std::cout << labels[pos] << ',' << count+add << std::endl;
            ++pos;
        }
        for (;used<a.size();++used) count+=__builtin_popcountll(a[used]);
    }
    assert(pos==4);
}
