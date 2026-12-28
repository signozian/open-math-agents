// Rebuild the exact lower bits of the prefix numerator independently.
// The input endpoint is a proposed final prime. Confirm its primality
// and the total number of primes by scanning every integer down to 2.
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <string>

int main(int argc,char** argv){
    if(argc!=4)return 2;
    using U=std::uint64_t;
    using Wide=__uint128_t;
    const U width=1<<20;
    const unsigned k=std::stoul(argv[1]);
    const U end=std::stoull(argv[2]);
    if(k<8 || k>31 || end<2 || end>=(U(1)<<38))return 2;
    const U expected=(U(2)<<k)+256;
    std::vector<std::uint8_t> base(width,1),take(width);
    base[0]=base[1]=0;
    for(U q=2;q*q<width;++q)if(base[q])
        for(U x=q*q;x<width;x+=q)base[x]=0;
    std::vector<std::uint32_t> primes;
    for(U q=2;q*q<=end;++q)if(base[q])primes.push_back(q);
    FILE* f=std::fopen(argv[3],"wb");
    if(!f)return 2;
    U n=0;
    Wide carry=0;
    U upper=end+1;
    while(upper>2){
        const U start=upper<width+2?2:upper-width;
        std::fill(take.begin(),take.end(),1);
        for(U q:primes){
            if(q*q>=upper)break;
            U p=std::max(q*q,((start+q-1)/q)*q);
            for(;p<upper;p+=q)take[p-start]=0;
        }
        if(upper==end+1 && !take[end-start]){
            std::cerr<<"Composite endpoint\n";return 1;
        }
        for(U i=upper-start;i>0;){
            --i;
            if(!take[i])continue;
            U label=start+i;
            carry+=Wide(label)<<(n%64);
            if(++n%64==0){
                U limb=U(carry);
                for(int j=0;j<8;++j){
                    if(std::fputc(int(limb&255),f)==EOF)std::abort();
                    limb>>=8;
                }
                carry>>=64;
            }
        }
        upper=start;
    }
    if(std::fclose(f))return 1;
    std::cerr<<"Primes counted "<<n<<", high part "<<U(carry)<<"\n";
    if(n!=expected){
        std::cerr<<"Endpoint rank mismatch\n";return 1;
    }
    return 0;
}
