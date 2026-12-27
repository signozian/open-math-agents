// Certify consecutive input blocks against every denominator up to 2^7296.
// All decisions use integers. This program produces a stream of multipliers
// for a second checker. Use '-' to discard this stream during a quick run.
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
using W = std::uint32_t;
constexpr W length = 14720;
constexpr W shift = 7296;
constexpr W terminal = 80;
constexpr W guard = 12;
constexpr W slots = 1 << 20;
constexpr W scale = 1 << 20;
constexpr U ceiling = U(1) << 37;
constexpr W root = 400000;
static_assert(U(root)*root > ceiling);
static_assert(GMP_NUMB_BITS == 64);
constexpr W certificateBytes = shift / 8;
static_assert(8*certificateBytes == shift);
const mpz_class mod = mpz_class(1)<<length;
const mpz_class cutoff = mpz_class(1)<<(length-shift);

struct Sieve {
    std::vector<W> primes;
    std::vector<U> next;
    std::vector<std::uint8_t> composite;
    U origin = 0;
    W cursor = slots;
    bool first = true;
    Sieve() : composite(slots) {
        std::vector<bool> marked(root+1,false);
        for (W p=3;p<=root;p+=2) if (!marked[p]) {
            primes.push_back(p);
            next.push_back((U(p)*p)>>1);
            if (U(p)*p<=root)
                for(W n=p*p;n<=root;n+=p+p) marked[n]=true;
        }
    }
    void refresh() {
        std::fill(composite.begin(),composite.end(),0);
        U end=origin+slots;
        assert(2*end<=ceiling);
        if (!origin) composite[0]=1;
        for (std::size_t j=0;j<primes.size();++j) {
            W p=primes[j];
            if (U(p)*p>=2*end) break;
            U x=next[j];
            assert(x>=origin);
            for (;x<end;x+=p) composite[x-origin]=1;
            next[j]=x;
        }
        cursor=0;
    }
    U pop() {
        if (first) { first=false; return 2; }
        while(true){
            if(cursor==slots)refresh();
            while(cursor<slots && composite[cursor]) ++cursor;
            if(cursor<slots) {
                U answer=2*(origin+cursor)+1;
                if(++cursor==slots) origin+=slots;
                return answer;
            }
            origin+=slots;
        }
    }
};

// Fold from low to high using 16-bit groups. Only residues modulo 2^length
// affect whether a separating integer exists.
using Labels = std::array<U,length+guard+1>;
mpz_class fold(const Labels& p) {
    std::array<std::uint16_t,length/16> a{};
    U carry=0;
    for (W j=0;j<length;++j) {
        carry += p[length-1-j]<<(j%16);
        if ((j%16)==15) {
            a[j/16]=static_cast<std::uint16_t>(carry);
            carry>>=16;
        }
    }
    mpz_class z;
    mpz_import(z.get_mpz_t(),a.size(),-1,2,0,0,a.data());
    return z;
}

// Find the first convergent with residual below 2^(length-shift).
// The independent verification needs only the unsigned denominator.
mpz_class witness(const mpz_class& z) {
    mpz_class x=mod,y=z,a=0,b=1,q;
    while(y>=cutoff) {
        mpz_fdiv_qr(q.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
        x.swap(y);
        mpz_addmul(a.get_mpz_t(),q.get_mpz_t(),b.get_mpz_t());
        a.swap(b);
    }
    assert(b>0 && b<(mpz_class(1)<<shift));
    mpz_class margin=b<<terminal;
    if (y<=margin || y+margin>=cutoff) return 0;
    mpz_class check=(b*z)&(mod-1);
    assert(check==y || check+y==mod);
    return b;
}

// The fixed cut n is at least 2^32. The following 12 retained reference
// gaps always contribute a lower bound to the finite height B_(i+1).
W price(const Labels& p) {
    W result=scale/16;
    for(W i=0;i<length;++i) {
        U h=0;
        for(W j=1;j<=guard;++j) h=2*h+(p[i+j+1]-p[i+j]);
        U g=(p[i+1]-p[i])<<guard;
        assert(h>0 && h<(U(1)<<40) && g>0);
        result=std::min(result,static_cast<W>((h*scale)/(h+g)));
    }
    return result;
}
}
int main(int argc,char**argv) {
    if(argc!=3) return 2;
    const U blocks=std::stoull(argv[1]);
    assert(blocks>0 && blocks<=(U(1)<<32)/length-128);
    FILE* f=std::string(argv[2])=="-"?nullptr:std::fopen(argv[2],"wb");
    assert(f || std::string(argv[2])=="-");
    Sieve sieve;
    Labels ps;
    for(auto& p:ps) p=sieve.pop();
    U total=0,good=0;
    for(U j=1;j<=blocks;++j) {
        mpz_class b=witness(fold(ps));
        if (b!=0) { ++good; total+=price(ps); }
        if(f) {
            std::uint8_t out[certificateBytes]={};
            std::size_t count=0;
            mpz_export(out,&count,-1,1,0,0,b.get_mpz_t());
            assert(count<=sizeof(out));
            assert(std::fwrite(out,1,sizeof(out),f)==sizeof(out));
        }
        if (j%16384==0 || j==blocks)
            std::cout<<j<<","<<good<<","<<j*length<<","<<ps[length-1]<<","<<total<<","<<total/scale<<std::endl;
        if(j==blocks) break;
        for(W i=0;i<=guard;++i) ps[i]=ps[length+i];
        for(W i=guard+1;i<ps.size();++i) ps[i]=sieve.pop();
    }
    if(f) assert(!std::fclose(f));
}
