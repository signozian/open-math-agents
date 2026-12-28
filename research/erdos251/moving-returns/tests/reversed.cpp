// Cross-check using rational lower and upper neighbors, in reverse rank order.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <cassert>
#include <cstdio>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <gmpxx.h>

using Z=unsigned long;
static_assert(sizeof(Z)==8);
using T=__uint128_t;

struct Word {
    std::vector<unsigned char> data;
    Z a=0,b=0,c=0;
    Z bit(Z pos)const{return (data.at(data.size()-1-pos/8)>>(7-pos%8))&1;}
    Word(const char* name,Z n):data((n+188+7)/8){
        std::ifstream stream(name,std::ios::binary);
        stream.seekg(0,std::ios_base::end);
        if(!stream || Z(stream.tellg())<(n+7)/8+32)std::abort();
        stream.seekg(-std::streamoff(data.size()),std::ios_base::end);
        if(!stream.read(reinterpret_cast<char*>(data.data()),data.size()))std::abort();
        for(int j=187;j>=0;--j)precede(n+j);
    }
    void precede(Z n){
        a=(a>>1)|(b<<63);
        b=(b>>1)|(c<<63);
        c=(c>>1)|(bit(n)<<59);
    }
};
Z number(T n){return Z(n);}
Z number(const mpz_class& n){return n.get_ui();}

struct Table {
    Z lo,hi,len=0,fallback=0;
    std::vector<std::pair<Z,Z>> bands;
    std::map<Z,Z> limits;
    Table(Z l,Z h):lo(l),hi(h){bands.reserve(100);}
    template<class Big>
    bool neighbors(const Big& center,const Big& scale){
        bands.clear();
        Z lower=1,upper=1;
        Big left=center,right=scale-center;
        const Big radius=scale/2;
        const Big slack=Big(hi)*hi;
        assert(left>0 && right>0);
        while(true){
            const bool fromLeft=left<=right;
            const Big& near=fromLeft?left:right;
            Big& far=fromLeft?right:left;
            const Z keep=fromLeft?lower:upper;
            Z& move=fromLeft?upper:lower;
            Z begin=std::max(lo,keep);
            if(near==0){
                if(begin<=hi)bands.emplace_back(begin,hi);
                break;
            }
            const Big copies=far/near;
            const Big next=move+copies*keep;
            Z stop=next>hi ? hi : number(next)-1;
            if(begin<=stop){
                const Big low=near*begin;
                const Big high=near*stop;
                if(low<=radius+slack){
                    if(high<radius-slack)bands.emplace_back(begin,stop);
                    else{
                        const Big limit=(radius-slack-1)/near;
                        const Z bound=number(limit);
                        if(bound>=begin)bands.emplace_back(begin,bound);
                        if(bound<stop && near*std::max(begin,bound+1)<=radius+slack)
                            return false;
                    }
                }
            }
            if(next>hi)break;
            move=number(next);
            far-=near*copies;
        }
        return true;
    }
    void process(const Word& w){
        if(!neighbors<T>(((T(w.c)<<64)|w.b)+1,T(1)<<124)){
            ++fallback;
            mpz_class value=w.c;
            value=(value<<64)+w.b;
            value=(value<<64)+w.a;
            value+=1;
            if(!neighbors<mpz_class>(value,mpz_class(1)<<188)){
                std::cerr<<"Insufficient separation\n";std::abort();
            }
        }
        for(auto [x,y]:bands){
            assert(lo<=x && x<=y && y<=hi);
            auto p=limits.lower_bound(x);
            if(p==limits.begin())++len;
            else{
                --p;
                if(--p->second==0)limits.erase(p);
            }
            ++limits[y];
        }
    }
};
int main(int argc,char** argv){
    if(argc!=5)return 2;
    unsigned p=std::stoul(argv[2]),u=std::stoul(argv[3]),v=std::stoul(argv[4]);
    if(p<1||p>32||v>36||u>v)return 2;
    Z n=Z(1)<<p;
    Word word(argv[1],n);
    Table t(Z(1)<<u,Z(1)<<v);
    std::cout<<"ranks,lower,upper,guaranteed,bad,distinct,refined_rows\n";
    for(Z j=1;j<=n;++j){
        t.process(word);
        if(j<n)word.precede(n-j);
        if(!(j&(j-1)))
            std::cout<<j<<','<<t.lo<<','<<t.hi<<','<<j-t.len<<','<<t.len<<','
                     <<t.limits.size()<<','<<t.fallback<<std::endl;
    }
}
