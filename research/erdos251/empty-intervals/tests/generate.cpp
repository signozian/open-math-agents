// Build separating integers for 57 overlapping prime blocks.
// Usage: generate LAST_LOG OUTPUT_FILE, with LAST_LOG from 4 to 22.
// The full run uses 22 and writes a temporary binary witness stream.
// Each row on stdout is reproduced by an independent verifier.
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {
using U = std::uint64_t;
using W = std::uint32_t;
constexpr W slots = 1 << 20;
constexpr U ceiling = U(1) << 38;
constexpr W root = 530000;
static_assert(U(root)*root > ceiling);
static_assert(GMP_NUMB_BITS == 64);

// Odd-only segmented sieve, with the start of the next progression
// carried between segments as in the preceding multiplier study.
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

// Find a continued-fraction denominator by halving the required
// reduction in bit length. Leading bits accelerate the search. No
// specific quotient sequence is assumed in the proof. The final
// check of the two strict inequalities is mandatory.
using Z=mpz_class;
using Size=std::uint64_t;
Size bits(const Z& x){return x==0?0:mpz_sizeinbase(x.get_mpz_t(),2);}

struct Mat {
    Z a=1,b=0,c=0,d=1;
    void step(const Z& q) {
        mpz_submul(a.get_mpz_t(),q.get_mpz_t(),c.get_mpz_t());
        mpz_submul(b.get_mpz_t(),q.get_mpz_t(),d.get_mpz_t());
        a.swap(c); b.swap(d);
    }
    void run(Z& x,Z& y)const{
        Z p=a*x+b*y; y=c*x+d*y; x.swap(p);
    }
};
Mat combine(const Mat& x,const Mat& y){
    return {x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
            x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d};
}
Mat reduce(Z x,Z y,Size target);
Mat trial(const Z& x,const Z& y,Size target){
    Size n=bits(x);
    Size shift=2*target>n+128?2*target-n-128:0;
    return reduce(x>>shift,y>>shift,target-shift);
}
Mat reduce(Z x,Z y,Size target){
    Mat m;
    Z q;
    if(bits(y)<=target)return m;
    Size n=bits(x);
    if(n<=target+768){
        while(bits(y)>target){
            mpz_tdiv_qr(q.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
            m.step(q); x.swap(y);
        }
        return m;
    }
    Size middle=target+(n-target)/2;
    m=trial(x,y,middle);
    m.run(x,y);
    assert(x>y && y>=0);
    if(bits(y)<=target)return m;
    mpz_tdiv_qr(q.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
    m.step(q);x.swap(y);
    assert(bits(x)<n);
    if(bits(y)<=target)return m;
    return combine(trial(x,y,target),m);
}
Z solve(const Z& x,Size k,Size& distance){
    Size L=2*k+256;
    Z P=Z(1)<<L;
    auto M=reduce(P,x,L-k-16);
    Z c=abs(M.d);
    Z y=(c*x)&(P-1);
    if(mpz_tstbit(y.get_mpz_t(),L-1))y=P-y;
    Z h=c<<88;

    assert(c>0 && y>h && ((y+h)<<k)<P);
    distance=bits(y);
    return c;
}

struct Row {
    U u, k, start, length;
    U first=0, last=0;
    std::vector<std::uint16_t> word;
    explicit Row(U n) : u(n), k(57*n), start(251*n), length(2*k+256) {
        assert(start%16==0 && length%16==0);
    }
    // Store the word modulo 2^length, most significant limb first.
    // The contribution of a group of 16 primes is less than 2^54.
    void append(U rank,U folded,U p,U q) {
        if(rank==start) { first=p; word.reserve(length/16); }
        last=q;
        word.push_back(0);
        for(Size i=word.size();i>0 && folded!=0;){
            --i;
            folded+=word[i];
            word[i]=static_cast<std::uint16_t>(folded);
            folded>>=16;
        }
    }
    void emit(FILE* f) {
        Z x;
        assert(word.size()*16==length && first>1 && last>first);
        mpz_import(x.get_mpz_t(),word.size(),1,2,0,0,word.data());
        std::vector<std::uint16_t>().swap(word);
        assert(mpz_odd_p(x.get_mpz_t()));
        Size residual=0;
        Z c=solve(x,k,residual);
        assert(bits(c)<=k+128);
        std::vector<unsigned char> out((k+128)/8);
        std::size_t used=0;
        mpz_export(out.data(),&used,-1,1,0,0,c.get_mpz_t());
        assert(used<=out.size());
        if(std::fwrite(out.data(),1,out.size(),f)!=out.size() || std::fflush(f)) std::abort();
        std::cout<<u<<","<<k<<","<<start<<","<<length<<","<<first<<","<<last
                 <<","<<bits(c)<<","<<residual<<std::endl;
    }
};
} // namespace

int main(int argc,char** argv) {
    if(argc!=3)return 2;
    const int end=std::stoi(argv[1]);
    if(end<4 || end>22)return 2;
    FILE* f=std::fopen(argv[2],"wb");
    if(!f)return 2;
    Sieve s;
    std::vector<Row> rows;
    for(int j=4;j<=end;++j)for(U a:{3,4,5})rows.emplace_back(a<<j);
    U last=rows.back().start+rows.back().length;
    std::size_t lo=0, hi=0;
    std::cout<<"upper,k,start,length,first_prime,last_prime,multiplier_bits,residual_bits"<<std::endl;
    for(U i=0;i<last;i+=16){
        U p=s.pop(),q=p,g=p;
        for(int j=1;j<16;++j){q=s.pop(); g=2*g+q;}
        while(hi<rows.size() && rows[hi].start<=i)++hi;
        for(std::size_t j=lo;j<hi;++j)rows[j].append(i,g,p,q);
        if(lo<hi && rows[lo].start+rows[lo].length==i+16)rows[lo++].emit(f);
    }
    assert(lo==rows.size());
    return std::fclose(f)!=0;
}
