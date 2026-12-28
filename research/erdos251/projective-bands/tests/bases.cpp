// Construct integer changes of basis for all consecutive prefix lattices.
// The verifier checks the changes independently of this reduction rule.
#ifdef NDEBUG
#error Assertions must remain enabled
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

namespace {
using Z=mpz_class;
using U=unsigned long;
static_assert(sizeof(U)>=8);

std::vector<U> labels;
std::vector<U> primes(U n){
    // The bound is checked by counting the actual primes found.
    const U top=32*n+1024;
    std::vector<bool> composite(top/2+1);
    for(U p=3;p*p<top;p+=2)if(!composite[p/2])
        for(U k=p*p;k<top;k+=2*p)composite[k/2]=true;
    std::vector<U> out;out.reserve(n);
    out.push_back(2);
    for(U p=3;p<top && out.size()<n;p+=2)
        if(!composite[p/2])out.push_back(p);
    assert(out.size()==n);
    return out;
}

struct Mat {
    Z a=1,b=0,c=0,d=1;
    Z maxabs() const {
        Z x=abs(a);
        if(abs(b)>x)x=abs(b);
        if(abs(c)>x)x=abs(c);
        if(abs(d)>x)x=abs(d);
        return x;
    }
    void flip(){a.swap(b);c.swap(d);}
    void shear(const Z& q){
        mpz_submul(b.get_mpz_t(),q.get_mpz_t(),a.get_mpz_t());
        mpz_submul(d.get_mpz_t(),q.get_mpz_t(),c.get_mpz_t());
    }
    Mat rounded(U shift) const {
        Z t=Z(1)<<(shift-1);
        return {(a+t)>>shift,(b+t)>>shift,(c+t)>>shift,(d+t)>>shift};
    }
};
Mat operator*(const Mat& x,const Mat& y){
    return {x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,
            x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d};
}
struct Product{Mat left,right;};
FILE* stream=nullptr;
bool least=false;
void encode(const Z& x){
    unsigned char bytes[64]={};
    assert(mpz_sizeinbase(x.get_mpz_t(),2)<=8*63);
    std::size_t count=0;
    mpz_export(bytes+1,&count,-1,1,0,0,x.get_mpz_t());
    bytes[0]=static_cast<unsigned char>(count+(x<0?128:0));
    assert(std::fwrite(bytes,1,count+1,stream)==count+1);
}

// A Euclidean reduction in the weighted coordinates. Either orientation
// of a basis is allowed. Only the ensuing integer bounds matter.
Mat choose(Mat b,U h){
    Mat v;
    Z weight=Z(h)*h*h*h; b.c*=weight; b.d*=weight;
    Z x=b.a*b.a+b.c*b.c,y=b.b*b.b+b.d*b.d,z=b.a*b.b+b.c*b.d;
    for(unsigned step=0;step<10000;++step){
        if(x>y){x.swap(y);v.flip();}
        assert(x>0);
        if(2*abs(z)<=x)return v;
        Z q;
        Z numerator=z+(x>>1);
        mpz_fdiv_q(q.get_mpz_t(),numerator.get_mpz_t(),x.get_mpz_t());
        assert(q!=0);
        v.shear(q);
        Z old=z;
        z-=x*q;
        y-=(old+z)*q;
    }
    std::abort();
}

struct Stats{
    U count=0, worst=0, where=0, wins=0, fails=0;
};
std::array<Stats,32> results;
void test(const Mat& entry,const Z& err,U n,U depth){
    if(n<64)return;
    const U h=labels[2*n+6];
    const Z unit=Z(1)<<depth;
    if(least){
        U j=0;for(U k=n-1;k;k>>=1)++j;
        U lower=0,upper=0,loose=0;
        while(2*(lower+1)*(lower+1)*(lower+1)<=9*(j-1)*(j-1))++lower;
        while(2*upper*upper*upper<9*j*j)++upper;
        while((loose+1)*(loose+1)*(loose+1)<=216*(j-1)*(j-1))++loose;
        Z ax=abs(entry.a),ay=abs(entry.c);
        assert(ax+err<=2*unit && ay+err<=2*unit && lower>=3);
        auto hit = [&](U k){
            if((ax+err)*(Z(1)<<k)<=unit && 8*(ay+err)<=unit)return true;
            if((ax-err)*(Z(1)<<k)>unit || 8*(ay-err)>unit)return false;
            std::cerr<<"Boundary unresolved at "<<n<<std::endl;
            std::abort();
        };
        auto& v=results[j];
        ++v.count;
        v.wins+=!hit(lower);
        v.fails+=hit(upper);
        assert(!hit(loose));
        if(!(n&(n-1))){
            std::cout<<n<<","<<lower<<","<<upper<<","<<loose<<","<<v.count
                     <<","<<v.wins<<","<<v.fails<<std::endl;
            assert(std::fflush(stream)==0);
        }
        return;
    }
    const Z h3=Z(h)*h*h;
    const Z xmax=std::max(abs(entry.a),abs(entry.b))+err;
    const Z ymax=std::max(abs(entry.c),abs(entry.d))+err;
    if(4*xmax>h3*unit || 4*h*ymax>unit){
        std::cerr<<"Basis outside rectangle at "<<n<<" h="<<h<<std::endl;
        std::abort();
    }
    // Round up the relative use of the two allowed widths, in millionths.
    Z xu=(4000000*xmax+h3*unit-1)/(h3*unit);
    Z yu=(4000000*h*ymax+unit-1)/unit;
    U loss=std::max(xu.get_ui(),yu.get_ui());
    U slot=0;
    for(U r=n-1;r;r>>=1)++slot;
    auto& v=results[slot];
    ++v.count;
    if(loss>v.worst){v.worst=loss;v.where=n;}
    if(!(n&(n-1))){
        std::cout<<n<<","<<h<<","<<v.count<<","<<v.worst<<","<<v.where<<std::endl;
        assert(std::fflush(stream)==0);
    }
}

Product walk(U l,U m,const Mat& C){
    if(m==1){
        Mat u{1,0,2*labels[2*l]+labels[2*l+1],4};
        Mat left=u*C;
        Mat v=choose(left,least?1:labels[2*l+8]);
        assert(abs(v.a*v.d-v.b*v.c)==1);
        test(left*v,4*u.maxabs()*v.maxabs(),l+1,259);
        encode(v.a);encode(v.b);encode(v.c);encode(v.d);
        return {u,v};
    }
    U s=m/2,shift=m+256;
    auto first=walk(l,s,C.rounded(shift));
    Z bound=8*first.left.maxabs()*first.right.maxabs();
    assert(bound<=Z(1)<<(s+shift));
    Mat start=(first.left*C*first.right).rounded(s+shift);
    auto last=walk(l+s,s,start);
    return {last.left*first.left,first.right*last.right};
}
} // namespace

int main(int argc,char** argv){
    if(argc==4 && std::string(argv[3])=="--least")least=true;
    else if(argc!=3)return 2;
    unsigned power=std::stoul(argv[1]);
    if(power<6 || power>24)return 2;
    U n=U(1)<<power;
    labels=primes(2*n+7);
    stream=std::fopen(argv[2],"wb");
    if(!stream)return 2;
    if(least)std::cout<<"last_index,lower,upper,loose,num,proved_above,proved_below_or_equal"<<std::endl;
    else std::cout<<"last_index,height,level_size,upper_ppm,index_at_max"<<std::endl;
    Z scale=Z(1)<<(2*n+256*(power+1));
    auto all=walk(0,n,{scale,0,0,scale});
    assert(abs(all.right.a*all.right.d-all.right.b*all.right.c)==1);
    return std::fclose(stream)!=0;
}
