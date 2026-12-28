// Independent inverse check. Positive continued-fraction digits yield
// convergents by multiplication of positive two-by-two matrices. A single
// endpoint test certifies the entire sequence of Euclidean divisions.
#ifdef NDEBUG
#error Assertions required
#endif
#include <gmpxx.h>
#include <cassert>
#include <array>
#include <cstdlib>
#include <cstdio>
#include <iostream>
#include <algorithm>
#include <vector>
#include <string>

namespace {
using Z=mpz_class;
using U=unsigned long;
using V=__uint128_t;
static_assert(sizeof(U)==8);
unsigned digits(U x){assert(x);return 64-__builtin_clzl(x);}
unsigned digits(V x){U a=U(x>>64);return a?64+digits(a):digits(U(x));}
U bits(const Z& x){return x==0?0:mpz_sizeinbase(x.get_mpz_t(),2);}
struct Matrix{
    Z a=1,b=0,c=0,d=1;
    void append(U w){
        mpz_addmul_ui(a.get_mpz_t(),b.get_mpz_t(),w);
        mpz_addmul_ui(c.get_mpz_t(),d.get_mpz_t(),w);
        a.swap(b); c.swap(d);
    }
};
Matrix multiply(const Matrix& left,const Matrix& right){
    return {left.a*right.a+left.b*right.c,left.a*right.b+left.b*right.d,
            left.c*right.a+left.d*right.c,left.c*right.b+left.d*right.d};
}
struct Envelope {
    // The represented pair (a,b) times 2^lost is coordinatewise
    // at most the exact pair of consecutive denominators.
    U a=0,b=1,lost=0;
    U n=0,peak=0,location=0,price=0,start=0;
    U sum=0,rate=0,rate_index=0,coeff=0,coeff_index=0;
    void add(U w){
        assert(w>0 && w<(U(1)<<60));
        U weight=1+n/2, minbits=lost+digits(b);
        ++n;
        if(w>peak){peak=w;location=n;}
        U raw=(w+2+weight-1)/weight;
        if(raw>price){price=raw;start=n;}
        assert(sum<(U(1)<<62)); sum+=w;
        U current=(sum+minbits-1)/minbits;
        if(current>rate){rate=current;rate_index=n;}
        U alpha=(w+3+minbits-1)/minbits;
        if(alpha>coeff){coeff=alpha;coeff_index=n;}
        V next=V(a)+V(w)*b;
        unsigned extra=digits(next);
        extra=extra>62?extra-62:0;
        a=b>>extra;
        b=U(next>>extra);
        lost+=extra;
    }
    void print() const {
        std::cout<<n<<","<<peak<<","<<location<<","<<price<<","<<start<<std::endl;
        std::cerr<<n<<","<<lost+digits(b)<<","<<sum<<","<<rate<<","<<rate_index
                 <<","<<coeff<<","<<coeff_index<<std::endl;
    }
};
bool get(FILE* f,U& w){
    int c=std::fgetc(f);
    if(c==EOF)return false;
    w=0;
    for(unsigned j=0;j<=56;j+=7){
        assert(c>=0);
        w|=U(c&127)<<j;
        if(c<128){
            assert(c!=0);
            return true;
        }
        c=std::fgetc(f);
    }
    std::abort();
}
// Only the final 512 quotients are needed to move the endpoint inwards
// until both signs and their strict ordering survive the infinite tail.
std::array<U,512> last{};
U count=0;
Matrix reconstruct(FILE* f){
    std::vector<Matrix> tree;
    Envelope e;
    U groups=0;
    std::cout<<"steps,largest_quotient,at_step,ceiling,first_step"<<std::endl;
    std::cerr<<"steps,minimum_bits,sum,sum_rate,sum_index,coefficient_rate,coefficient_index"<<std::endl;
    for(;;) {
        Matrix x;
        U w,j=0;
        while(j<384 && get(f,w)) {
            last[count%last.size()]=w;
            ++count;
            e.add(w);
            x.append(w);
            ++j;
            if((e.n&(e.n-1))==0)e.print();
        }
        if(!j)break;
        for(U n=++groups;!(n&1);n>>=1){
            x=multiply(tree.back(),x);
            tree.pop_back();
        }
        tree.emplace_back(std::move(x));
    }
    assert(!std::ferror(f) && !tree.empty());
    if((e.n&(e.n-1))!=0)e.print();
    Matrix x=std::move(tree.back());
    tree.pop_back();
    while(!tree.empty()){
        x=multiply(tree.back(),x);
        tree.pop_back();
    }
    assert(bits(x.d)>=e.lost+digits(e.b));
    return x;
}
} // namespace

int main(int argc,char** argv){
    if(argc<4 || argc>6)return 2;
    bool twice=false;
    std::string output;
    for(int arg=4;arg<argc;++arg) {
        std::string tag=argv[arg];
        if(tag=="--twice")twice=true;
        else if(tag.find("--return=")==0)output=tag.substr(9);
        else return 2;
    }
    unsigned exponent=std::stoul(argv[1]);
    if(exponent<8 || exponent>31)return 2;
    U K=U(1)<<exponent;
    U L=2*K+256;
    FILE* input=std::fopen(argv[3],"rb");
    if(!input)return 2;
    Matrix m=reconstruct(input);
    if(std::fclose(input))return 1;
    if(m.d<=(Z(1)<<K) || abs(m.a*m.d-m.b*m.c)!=1){
        std::cerr<<"Rejected continuant range or determinant\n";return 1;
    }
    FILE* f=std::fopen(argv[2],"rb");
    if(!f)return 2;
    Z y;
    {
        std::vector<unsigned char> raw(L/8);
        if(std::fread(raw.data(),1,raw.size(),f)!=raw.size() ||
           std::fgetc(f)!=EOF || std::ferror(f) || std::fclose(f))return 1;
        mpz_import(y.get_mpz_t(),raw.size(),-1,1,0,0,raw.data());
    }
    if(!mpz_odd_p(y.get_mpz_t()))return 1;
    if(twice) {
        y*=2;
        if(bits(y)!=L+1)return 1;
        mpz_clrbit(y.get_mpz_t(),L);
    }
    // The two final errors must have opposite signs and strictly
    // decreasing positive absolute values. Since all quotients are
    // positive this certifies the Euclidean prefix in reverse order.
    Z e=m.c*y-(m.a<<L);
    Z r=m.d*y-(m.b<<L);
    if(sgn(e)*sgn(r)!=-1 || abs(e)<=abs(r)){
        std::cerr<<"Rejected endpoint inequalities\n";return 1;
    }
    std::cerr<<"Certified denominator bits "<<bits(m.d)
             <<", residual bits "<<bits(e)<<" and "<<bits(r)<<std::endl;
    const U height=88+unsigned(twice);
    U used=count;
    auto previous = [&](){
        if(used==0 || count-used>=last.size())return false;
        U w=last[(--used)%last.size()];
        m.b-=w*m.a; m.d-=w*m.c; r-=w*e;
        m.a.swap(m.b);m.c.swap(m.d);e.swap(r);
        return true;
    };
    for(;;){
        // K+1 bits alone would still allow equality to 2^K.
        if(bits(m.d)<=K || (bits(m.d)==K+1 && mpz_popcount(m.d.get_mpz_t())==1))return 1;
        if(used%2==0 && bits(m.d)<=K+56 && r>0 &&
                e+r+((m.c+m.d)<<height)<0)break;
        if(!previous())return 1;
    }
    std::cerr<<"Tail-safe cut "<<used<<", denominator bits "<<bits(m.c)
             <<" and "<<bits(m.d)<<", residual bits "<<bits(e)
             <<" and "<<bits(r)<<", height exponent "<<height<<std::endl;
    if(!output.empty()){
        if(exponent!=31)return 2;
        // Both searches must give the same first return. Only output
        // the denominator, for a direct reader with no digit stream.
        // Search for the last denominator strictly below the limit.
        while(bits(m.d)>K)if(!previous())return 1;
        Z B=Z(1)<<K;
        if(r>=0 || !mpz_odd_p(m.d.get_mpz_t()) || 14*m.d>=B || 15*m.d<=B)
            return 1;
        Z T=Z(1)<<(L-K+unsigned(twice));
        if(37*(-r)>=T || 38*(-r-(m.d<<height))<=T)return 1;
        std::vector<unsigned char> out(K/8);
        std::size_t len=0;
        mpz_export(out.data(),&len,-1,1,0,0,m.d.get_mpz_t());
        if(len!=out.size())return 1;
        FILE* file=std::fopen(output.c_str(),"wb");
        if(!file || std::fwrite(out.data(),1,len,file)!=len || std::fclose(file))return 1;
        std::cerr<<"Shared first return at "<<used<<" with "<<bits(m.d)<<" bits"<<std::endl;
    }
    return 0;
}
