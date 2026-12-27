// Independent reader for the prime-block witness stream. No continued
// fractions are used. A new sieve enumerates all integers (including
// even ones) and the positional word is accumulated from low to high.
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
#include <gmp.h>
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <iostream>
#include <string>
#include <vector>

namespace {
using Word=std::uint64_t;
constexpr Word width=4194304;
constexpr Word limit=Word(1)<<38;
static_assert(width*width>limit);

struct AllPrimes {
    std::vector<Word> base;
    std::vector<bool> take;
    Word begin=0, pos=0;
    AllPrimes():take(width,true) {
        take[0]=take[1]=false;
        for(Word a=2;a*a<width;++a)
            if(take[a])
                for(Word i=a*a;i<width;i+=a) take[i]=false;
        for(Word a=2;a*a<limit;++a) if(take[a]) base.push_back(a);
    }
    Word read() {
        for(;;) {
            while(pos<width) { ++pos; if(take[pos-1]) return begin+pos-1; }
            pos=0;begin+=width;
            assert(begin+width<=limit);
            std::fill(take.begin(),take.end(),true);
            for(Word a:base) {
                if(a*a>=begin+width)break;
                Word first=(begin+a-1)/a*a;
                for(Word i=first-begin;i<width;i+=a) take[i]=false;
            }
        }
    }
};

struct Check {
    Word end, bits, start, length, first=0;
    explicit Check(Word u):end(u),bits(57*u),start(251*u),length(114*u+256){}
};

struct Words {
    AllPrimes src;
    std::vector<Word> sums;
    Word left=0, past=0, previous=0;
    std::size_t next=0;
    // The next start may lie inside the already buffered interval.
    // Record its prime at the first visit, before any overlap is discarded.
    void ensure(const Check& row,std::vector<Check>& all) {
        Word drop=(row.start-left)/16;
        assert(row.start>=left && (row.start-left)%16==0);
        if(drop<sums.size()){
            auto n=sums.size()-drop;
            std::memmove(sums.data(),sums.data()+drop,n*sizeof(Word));
            sums.resize(n);
        }else sums.clear();
        while(past<row.start) {previous=src.read();++past;}
        left=row.start;
        assert(left+16*sums.size()==past);
        sums.reserve(row.length/16);
        while(past<row.start+row.length) {
            Word s=0;
            for(int i=15;i>=0;--i) {
                previous=src.read();
                if(next<all.size() && past==all[next].start)all[next++].first=previous;
                s+=previous<<i;
                ++past;
            }
            sums.push_back(s);
        }
        assert(past==row.start+row.length && sums.size()*16==row.length);
        assert(row.first>0);
    }
    void value(mpz_t out)const {
        std::vector<std::uint16_t> limbs(sums.size());
        Word carry=0;
        for(std::size_t i=0;i<limbs.size();++i){
            carry+=sums[sums.size()-1-i];
            limbs[i]=std::uint16_t(carry&65535);
            carry/=65536;
        }
        // Include the high carry. Unlike the producer, this is the
        // complete integer word, not just its residue modulo 2^length.
        while(carry) {limbs.push_back(std::uint16_t(carry));carry>>=16;}
        mpz_import(out,limbs.size(),-1,2,0,0,limbs.data());
    }
};

bool read_check(FILE* input,const Check& row,const Words& words) {
    std::vector<unsigned char> bytes(row.bits/8+16);
    if(std::fread(bytes.data(),1,bytes.size(),input)!=bytes.size())return false;
    mpz_t c,w,r,d,u;
    mpz_inits(c,w,r,d,u,nullptr);
    mpz_import(c,bytes.size(),-1,1,0,0,bytes.data());
    words.value(w);
    mpz_mul(r,w,c);
    mpz_fdiv_r_2exp(d,r,row.length);
    if(mpz_tstbit(d,row.length-1)) {
        mpz_set_ui(u,0);
        mpz_setbit(u,row.length);
        mpz_sub(d,u,d);
    }
    mpz_mul_2exp(u,c,88);
    bool ok=mpz_sgn(c)>0 && mpz_cmp(d,u)>0;
    mpz_add(u,u,d);
    // Bit length <= L-k is the strict inequality d+c*2^88 < 2^(L-k).
    ok=ok && mpz_sizeinbase(u,2)<=row.length-row.bits;
    if(ok)std::cout<<row.end<<","<<row.bits<<","<<row.start<<","<<row.length
        <<","<<row.first<<","<<words.previous<<","<<mpz_sizeinbase(c,2)
        <<","<<mpz_sizeinbase(d,2)<<std::endl;
    mpz_clears(c,w,r,d,u,nullptr);
    return ok;
}
} // namespace

int main(int argc,char** argv){
    if(argc!=3)return 2;
    int levels=std::stoi(argv[1]);
    if(levels<4 || levels>22)return 2;
    FILE* f=std::fopen(argv[2],"rb");
    if(!f)return 2;
    std::vector<Check> all;
    for(Word n=16;n<=(Word(1)<<levels);n*=2)
        for(Word i=3*n;i<=5*n;i+=n)all.emplace_back(i);
    Words words;
    std::cout<<"upper,k,start,length,first_prime,last_prime,multiplier_bits,residual_bits"<<std::endl;
    for(const Check& row:all){
        words.ensure(row,all);
        if(!read_check(f,row,words)){
            std::cerr<<"Rejected row "<<row.end<<std::endl;
            std::fclose(f);return 1;
        }
    }
    if(std::fgetc(f)!=EOF || std::ferror(f) || std::fclose(f))return 1;
    return 0;
}
