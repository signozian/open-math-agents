// Direct rotation check for small ranks. Count the number of complete
// convergent grids needed at the exact horizon in either parity.
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <vector>

using Z=mpz_class;
using U=unsigned long;
constexpr unsigned nmax=16384;
constexpr unsigned high=500000;
int main(){
    std::vector<bool> omit(high);
    std::vector<U> primes;
    for(U p=2;p<high;++p){
        if(omit[p])continue;
        primes.push_back(p);
        for(U k=2*p;k<high;k+=p)omit[k]=true;
    }
    assert(primes.size()>=2*nmax+7);
    Z word=0;
    std::vector<Z> denominators;
    std::cout<<"index,height,blocks"<<std::endl;
    for(U n=1;n<=nmax;++n){
        word=4*word+2*primes[2*n-2]+primes[2*n-1];
        if(n<64)continue;
        U h=primes[2*n+6];
        Z H=(Z(h)*h*h*h)<<(n-1);
        Z x=Z(1)<<(2*n-1);
        Z y=word&(x-1);
        assert(H<x && mpz_odd_p(y.get_mpz_t()));
        Z a=0,b=1,q;
        denominators.clear();
        while(b<=H){
            denominators.push_back(b);
            assert(y>0);
            mpz_fdiv_qr(q.get_mpz_t(),x.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
            x.swap(y);
            mpz_addmul(a.get_mpz_t(),q.get_mpz_t(),b.get_mpz_t());
            a.swap(b);
        }
        Z count=0;
        for(auto it=denominators.rbegin();it!=denominators.rend();++it){
            if(H<*it)continue;
            mpz_fdiv_qr(q.get_mpz_t(),H.get_mpz_t(),H.get_mpz_t(),it->get_mpz_t());
            count+=q;
        }
        assert(H==0);
        std::cout<<n<<","<<h<<","<<count<<"\n";
        if(n%1024==0)std::cout.flush();
    }
}
