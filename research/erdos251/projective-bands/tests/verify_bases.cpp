// Read unimodular column operations independently. Use a segmented sieve,
// different split points, integer lower rounding, and two units of slack.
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
#include <fstream>
#include <string>
#include <vector>

namespace {
using Big=mpz_class;
using Word=unsigned long;
static_assert(sizeof(Word)>=8);
FILE* src=nullptr;
bool least=false;
std::ofstream detail;
Word index=0, final_index=0;
[[noreturn]] void reject(const char* why) {
    std::cerr<<"Rejected at step "<<index<<": "<<why<<std::endl;
    std::exit(1);
}

// Sequential all-integer sieve. The initial segment contains all
// trial factors needed throughout the calculation.
class Reader {
    static constexpr Word step=1<<19;
    std::vector<unsigned char> use;
    std::vector<unsigned> factors;
    Word left=0,cur=0;
public:
    Reader(): use(step,1){
        use[0]=use[1]=0;
        for(Word i=2;i*i<step;++i)if(use[i])
            for(Word j=i*i;j<step;j+=i)use[j]=0;
        for(unsigned i=2;i<=65536;++i)if(use[i])factors.push_back(i);
    }
    Word next(){
        for(;;){
            while(cur<step){
                const Word k=cur++;
                if(use[k])return left+k;
            }
            left+=step;cur=0;
            assert(left+step<=Word(1)<<32);
            std::fill(use.begin(),use.end(),1);
            for(Word p:factors){
                if(p*p>=left+step)break;
                for(Word j=((left+p-1)/p)*p-left;j<step;j+=p)use[j]=0;
            }
        }
    }
};
Reader input;
std::array<Word,9> window;

Big get(){
    int code=std::fgetc(src);
    if(code<0 || (code&127)>63 || code==128)reject("coefficient header");
    int length=code&127;
    Big r=0;
    int byte=0;
    for(int j=0;j<length;++j) {
        byte=std::fgetc(src);
        if(byte<0)reject("coefficient end");
        r+=Big(byte)<<(8*j);
    }
    if(length>0 && byte==0)reject("leading zero");
    return code>=128?-r:r;
}

struct Vec { Big x,y; };
struct Basis { Vec first,second; };
struct Batch { Big shift; Basis change; };
Vec linear(const Basis& a,const Vec& b){
    return {a.first.x*b.x+a.second.x*b.y, a.first.y*b.x+a.second.y*b.y};
}
Vec advance(const Vec& a,const Big& t,Word s){
    return {a.x,t*a.x+(a.y<<(2*s))};
}
Basis combined(const Basis& a,const Basis& b) {
    return {linear(a,b.first),linear(a,b.second)};
}
Vec shrink(const Vec& a,Word shift){return {a.x>>shift,a.y>>shift};}
Big total(const Vec& a){return abs(a.x)+abs(a.y);}
Word precision(Word m) {
    Word b=3*m+320;
    while(m>1){m=2*m/3;b+=320;}
    return b;
}
Big error(const Batch& data,Word count) {
    Big bound=total(data.change.first);
    Big other=total(data.change.second);
    if(other>bound)bound=other;
    return 2*bound*(data.shift+(Big(1)<<(2*count)));
}

Word level=64, seen=0, maxloss=0, worst=0;
void record(const Basis& v,Word shift,const Big& e){
    if(index<64)return;
    const Word h=window.back();
    Big upper=0,den=Big(1)<<shift;
    if(least){
        static Word j=6, wins=0, fails=0;
        Word lower=1,upper=1,loose=1;
        for(Word k=2;k<=64;++k){
            Word cube=k*k*k;
            if(cube<=(9*(j-1)*(j-1))/2)lower=k;
            if(cube<(9*j*j+1)/2)upper=k;
            if(cube<=216*(j-1)*(j-1))loose=k;
        }
        ++upper;
        Big x=abs(v.first.x),y=abs(v.first.y);
        if(x+e>den*2 || y+e>den*2 || lower<3)reject("wide first column");
        auto passes=[&](Word k) {
            Big qmax=den>>k;
            Big rmax=den>>3;
            if(x>qmax+e || y>rmax+e)return false;
            if(x+e<=qmax && y+e<=rmax)return true;
            reject("undecided threshold");
        };
        bool first=passes(lower), last=passes(upper);
        wins+=!first;
        fails+=last;
        if(first && !last && detail.is_open()){
            // Keep a rigorous interval for the horizontal coordinate
            // on the few rows between the two cubic thresholds.
            Big a=(x-e)>>(shift-96);
            Big b=((x+e)+(Big(1)<<(shift-96))-1)>>(shift-96);
            if(a<=0 || b<a || b>=(Big(1)<<96))reject("coordinate interval");
            detail<<index<<","<<a<<","<<b<<"\n";
        }
        if(passes(loose))reject("loose bound failed");
        ++seen;
        if(index==level){
            std::cout<<index<<","<<lower<<","<<upper<<","<<loose<<","<<seen
                     <<","<<wins<<","<<fails<<std::endl;
            ++j;level*=2;seen=wins=fails=0;
        }
        return;
    }
    for(const Vec* p:{&v.first,&v.second}){
        Big u=4*(abs(p->x)+e);
        Big w=4*h*(abs(p->y)+e);
        Big large=den*h*h*h;
        if(u>large || w>den)reject("basis outside rectangle");
        Big a=(u*1000000+large-1)/large,b=(w*1000000+den-1)/den;
        if(a>upper)upper=a;
        if(b>upper)upper=b;
    }
    if(upper>maxloss){maxloss=upper.get_ui();worst=index;}
    ++seen;
    if(index==level){
        std::cout<<level<<","<<h<<","<<seen<<","<<maxloss<<","<<worst<<std::endl;
        level*=2;seen=maxloss=worst=0;
    }
}

Batch verify(Word m,const Basis& c) {
    const Word d=precision(m);
    if(m==1) {
        ++index;
        Big t=2*window[0]+window[1];
        const Big a=get(),b=get(),s=get(),r=get();
        Batch data{t,{{a,s},{b,r}}};
        if(abs(a*r-b*s)!=1)reject("nonunimodular matrix");
        Basis after=combined(c,data.change);
        record({advance(after.first,t,1),advance(after.second,t,1)},d+1,error(data,1));
        if(index<final_index){
            std::move(window.begin()+2,window.end(),window.begin());
            window[7]=input.next();window[8]=input.next();
        }
        return data;
    }
    const Word u=(m+2)/3,v=m-u;
    const Word drop=d-precision(u);
    assert(drop>=1);
    auto l=verify(u,{shrink(c.first,drop),shrink(c.second,drop)});
    const Word shift=d+u-precision(v);
    if(error(l,u)>(Big(1)<<shift))reject("insufficient precision");
    Basis middle=combined(c,l.change);
    Basis next{shrink(advance(middle.first,l.shift,u),shift),
               shrink(advance(middle.second,l.shift,u),shift)};
    auto r=verify(v,next);
    return {r.shift+(l.shift<<(2*v)),combined(l.change,r.change)};
}
} // namespace

int main(int argc,char** argv){
    if((argc==4 || argc==5) && std::string(argv[3])=="--least"){
        least=true;
        if(argc==5) {
            detail.open(argv[4]);
            if(!detail)return 2;
            detail<<"n,lower_times_2pow96,upper_times_2pow96\n";
        }
    }
    else if(argc!=3)return 2;
    unsigned power=std::stoul(argv[1]);
    if(power<6 || power>24)return 2;
    src=std::fopen(argv[2],"rb");
    if(!src)return 2;
    for(Word& x:window)x=input.next();
    if(least)std::cout<<"last_index,lower,upper,loose,num,proved_above,proved_below_or_equal"<<std::endl;
    else std::cout<<"last_index,height,level_size,upper_ppm,index_at_max"<<std::endl;
    Word n=Word(1)<<power;
    final_index=n;
    Big unit=Big(1)<<precision(n);
    verify(n,{{unit,0},{0,unit}});
    if(std::fgetc(src)!=EOF || std::ferror(src))reject("trailing data");
    return std::fclose(src)!=0;
}
