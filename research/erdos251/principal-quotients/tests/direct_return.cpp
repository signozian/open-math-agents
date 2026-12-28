// Independent of continued fractions and their stream. Read only the
// true low bits of the prime prefix and one candidate denominator.
// Test the endpoint inequalities for the entire infinite-tail interval.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <gmpxx.h>

namespace {
using Z=mpz_class;
using U=unsigned long;
static_assert(sizeof(U)==8);

Z unpack(const char* path, U length){
    FILE* f=std::fopen(path,"rb");
    if(!f)std::abort();
    std::vector<unsigned char> data(length);
    if(std::fread(data.data(),1,length,f)!=length || std::fgetc(f)!=EOF ||
       std::ferror(f) || std::fclose(f))std::abort();
    Z x;
    mpz_import(x.get_mpz_t(),data.size(),-1,1,0,0,data.data());
    return x;
}
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    const U K=U(1)<<31, L=2*K+256;
    Z q=unpack(argv[2],K/8);
    if(!mpz_odd_p(q.get_mpz_t()) || 14*q>=(Z(1)<<K) || 15*q<=(Z(1)<<K)){
        std::cerr<<"Rejected denominator range or parity\n";
        return 1;
    }
    Z num=unpack(argv[1],L/8);
    if(!mpz_odd_p(num.get_mpz_t()))return 1;
    num*=q;
    Z p=(num>>L)+1;
    // p is the numerator with the integer part omitted.
    // Adding 3q back changes neither the error nor the gcd.
    Z d=(p<<L)-num;
    Z().swap(num);
    Z R=Z(1)<<(L-K);
    if(37*d>=R || 38*(d-(q<<88))<=R){
        std::cerr<<"Rejected first return margins\n";
        return 1;
    }
    std::cout<<"q bits "<<mpz_sizeinbase(q.get_mpz_t(),2)<<"\n";
    Z power;
    mpz_ui_pow_ui(power.get_mpz_t(),10,50);
    std::cout<<"floor(10^50 q / B) "<<((q*power)>>K)<<"\n";
    Z lo=(power*(d-(q<<88)))>>(L-K), hi=power*d>>(L-K);
    assert(lo==hi);
    std::cout<<"floor(10^50 B delta) "<<lo<<std::endl;
    Z g;
    mpz_gcd(g.get_mpz_t(),p.get_mpz_t(),q.get_mpz_t());
    if(g!=1){
        std::cerr<<"Fraction is reducible\n";
        return 1;
    }
    std::cout<<"Shared primitive return verified for both normalizations.\n";
    return 0;
}
