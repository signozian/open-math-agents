// Exact minimum number of separated positions along any nondecreasing height path.
// Read the independent little-endian word written by principal-quotients/tests/backward.cpp.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <vector>

using U = unsigned long;
static_assert(sizeof(U)==8);
using V = __uint128_t;
constexpr V Q = V(1) << 127;
constexpr V half = Q/2;
struct Interval { U a,b; };
struct Counts {
    U lo,hi;
    V margin;
    std::map<U,U> markers;
    U bad=0, steps=0, updates=0, extra=0;
    Counts(U l,U h):lo(l),hi(h),margin(V(2)*h*h){}
    void add(U a,U b){
        auto it=markers.upper_bound(b);
        if(it==markers.end()) ++bad;
        else if(!--it->second) markers.erase(it);
        ++markers[a];
        ++updates;
    }
    // An entire row can be recomputed at 191 bits when even one integer
    // height is too close to its threshold at working precision.
    void precise(V x,U low){
        ++extra;
        const mpz_class top=mpz_class(1)<<191;
        const mpz_class cut=top/2;
        const mpz_class guard=mpz_class(2)*hi*hi;
        mpz_class y=U(x>>64);
        y=(y<<64)+U(x);
        y=(y<<64)+low;
        mpz_class d=top,e=y;
        if(2*y>top)e=top-y;
        U p=0,q=1;
        std::vector<Interval> ranges;
        while(q<=hi){
            mpz_class k=hi+1;
            if(e>0)k=d/e;
            mpz_class r=p+k*q;
            const U b=std::min(hi, r>hi ? hi : U(r.get_ui()-1));
            const U a=std::max(q,lo);
            if(a<=b){
                U z=b;
                if(e*b>cut){
                    mpz_class floor=cut/e;
                    z=floor.get_ui();
                }
                if(z>=a){
                    assert(e*z<cut-guard);
                    ranges.push_back({a,z});
                }
                if(z<b)assert(e*std::max(a,z+1)>cut+guard);
            }
            if(r>hi)break;
            mpz_class f=d-k*e;
            d=e;e=f;p=q;q=r.get_ui();
        }
        for(auto it=ranges.rbegin();it!=ranges.rend();++it)add(it->a,it->b);
    }
    void row(V x,U low){
        std::array<Interval,96> intervals;
        unsigned used=0;
        V prev=Q,e=std::min(x,Q-x);
        U p=0,q=1;
        while(q<=hi){
            ++steps;
            const V k=e?prev/e:V(hi)+1;
            const U r=U(std::min(V(hi)+1,V(p)+k*q));
            assert(q<r);
            if(r>lo){
                const U a=std::max(q,lo),b=r-1;
                // The consecutive-residue identity gives b*e < Q.
                if(V(a)*e<=half){
                    U z=V(b)*e<=half ? b : U(half/e);
                    if(V(z)*e>=half-margin || (z<b && V(z+1)*e<=half+margin)){
                        precise(x,low);
                        return;
                    }
                    assert(used<intervals.size() && a<=z);
                    intervals[used++]={a,z};
                }else if(V(a)*e<=half+margin){
                    precise(x,low);
                    return;
                }
            }
            if(r>hi)break;
            const V rem=prev-k*e;
            prev=e;e=rem;p=q;q=r;
        }
        while(used){
            auto [a,b]=intervals[--used];
            add(a,b);
        }
    }
    void dump(U n)const{
        std::cout<<n<<','<<lo<<','<<hi<<','<<n-bad<<','<<bad<<','<<steps<<','<<updates<<','<<markers.size()<<','<<extra<<'\n'<<std::flush;
    }
};
int main(int argc,char**argv){
    if(argc!=5)return 2;
    const unsigned j=std::stoul(argv[2]),l=std::stoul(argv[3]),h=std::stoul(argv[4]);
    if(j<1||j>32||h>36||h<l)return 2;
    const U N=U(1)<<j;
    std::ifstream file(argv[1],std::ios::binary|std::ios::ate);
    if(!file)return 2;
    U bytes=U(file.tellg());
    if(bytes%8||bytes<(N+7)/8+32)return 2;
    U words=(N+63)/64+4;
    if(bytes<8*words)return 2;
    std::vector<U> buf(words);
    file.seekg(bytes-8*words);
    if(!file.read(reinterpret_cast<char*>(buf.data()),8*words))return 2;
    const std::uint16_t endian=1;
    assert(*reinterpret_cast<const unsigned char*>(&endian)==1);
    Counts res(U(1)<<l,U(1)<<h);
    std::cout<<"ranks,lower,upper,guaranteed,bad,euclidean_steps,changes,distinct,refined_rows\n";
    for(U n=1;n<=N;++n){
        const U bit=words*64-n-127,i=bit/64,d=bit%64;
        V x=V(buf[i])+(V(buf[i+1])<<64);
        if(d)x=(x>>d)|(V(buf[i+2])<<(128-d));
        U low=buf[i-1]>>d;
        if(d)low|=buf[i]<<(64-d);
        res.row(x&(Q-1),low);
        if((n&(n-1))==0)res.dump(n);
    }
}
