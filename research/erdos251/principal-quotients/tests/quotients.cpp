// Complete partial quotients for one unrevised prefix of the prime series.
// The positive Euclidean stream is rechecked by the inverse transformations.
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


FILE* stream=nullptr;
U steps=0, biggest=0, where=0, score=0, first=0;
void report(){
    std::cout<<steps<<","<<biggest<<","<<where<<","<<score<<","<<first<<std::endl;
    if(std::fflush(stream))std::abort();
}
void emit(const mpz_class& a){
    assert(a>0 && mpz_sizeinbase(a.get_mpz_t(),2)<=60);
    U t=a.get_ui();
    const U price=1+steps/2;
    const U w=(t+2+price-1)/price;
    ++steps;
    if(t>biggest){biggest=t;where=steps;}
    if(w>score){score=w;first=steps;}
    while(t>=128){
        if(std::fputc((t&127)|128,stream)==EOF)std::abort();
        t>>=7;
    }
    if(std::fputc(t,stream)==EOF)std::abort();
    if((steps&(steps-1))==0)report();
}

// Quotients are selected in batches using leading bits. The final
// test of the complete transformation certifies that every step in
// the stream is a genuine division with nonnegative remainder.
using Z=mpz_class;
using Size=std::uint64_t;
Size bits(const Z& x){return x==0?0:mpz_sizeinbase(x.get_mpz_t(),2);}

struct Mat {
    Z a=1,b=0,c=0,d=1;
    void step(const Z& q) {
        emit(q);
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

Z numerator(U length){
    Sieve s;
    std::vector<std::uint16_t> word(length/16);
    U last=0;
    for(U i=0;i<length/16;++i){
        U w=0;
        for(int a=0;a<16;++a){ last=s.pop();w=2*w+last; }
        for(U j=i+1;w && j>0;) {
            --j;
            w+=word[j];
            word[j]=std::uint16_t(w);
            w>>=16;
        }
        if((i+1)%(U(1)<<25)==0)
            std::cerr<<"Count "<<16*(i+1)<<" final prime "<<last<<std::endl;
    }
    std::cerr<<"Count "<<length<<" final prime "<<last<<std::endl;
    Z x;
    mpz_import(x.get_mpz_t(),word.size(),1,2,0,0,word.data());
    return x;
}
} // namespace

int main(int argc,char** argv){
    if(argc!=3 && argc!=4)return 2;
    bool twice=argc==4;
    if(twice && std::string(argv[3])!="--twice")return 2;
    const U exponent=std::stoul(argv[1]);
    if(exponent<8 || exponent>31)return 2;
    const U K=U(1)<<exponent;
    const U length=2*K+256;
    stream=std::fopen(argv[2],"wb");
    if(!stream)return 2;
    Z Y=numerator(length);
    assert(mpz_odd_p(Y.get_mpz_t()));
    Z X=Z(1)<<(length-unsigned(twice));
    if(twice) {
        assert(Y>X && Y<2*X);
        Y-=X;
    }
    std::cout<<"steps,largest_quotient,at_step,ceiling,first_step"<<std::endl;
    Mat transform=reduce(X,Y,K+128);
    transform.run(X,Y);
    assert(X>Y && Y>0);
    assert(abs(transform.d)>(Z(1)<<K));
    assert(abs(transform.a*transform.d-transform.b*transform.c)==1);
    if((steps&(steps-1))!=0)report();
    std::cerr<<"Verified endpoint, denominator bits "<<bits(transform.d)
        <<", remainders "<<bits(X)<<" and "<<bits(Y)<<std::endl;
    return std::fclose(stream)!=0;
}
