// Evaluate the two leading-bit and three leading-bit rules on each
// integer. Read the band endpoints for calibration, then verify every
// endpoint against an independent pass through the prime positions.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using U=std::uint64_t;
struct Record{
    U n=0;
    U win[4]{};
    void add(U x,U q,U s,U t){
        ++n;
        const U l=0-s*x,r=0-t*x;
        win[0]+=(l&(q-1))<q/4;
        win[1]+=(l&(2*q-1))<q/4;
        win[2]+=(r&(q-1))<q/4;
        win[3]+=(r&(2*q-1))<q/4;
    }
};

struct Row{
    U lo=0,hi=0;
    unsigned level=0, k=0;
    U q=0,adj=0,pre=0;
    std::vector<Record> counts;
    void start(unsigned j,unsigned size){
        level=j;
        counts.assign(size+1,Record{});
        const U n=U{1}<<j, span=hi-lo;
        if(!lo || hi<=lo || j<8 || j>28)throw std::runtime_error("invalid band");
        const unsigned u=std::bit_width(j)-1;
        k=u+std::bit_width(u+1)-1+4;
        q=U{1}<<k;
        adj=2*(50*q*n/(219*span*2));
        pre=2*std::max<U>(1,25*q/(76*j*2));
        if(!adj)throw std::runtime_error("zero multiplier");
    }
    void emit() const{
        const U N=U{1}<<level;
        if(counts[0].n!=N)throw std::runtime_error("prime count");
        for(unsigned a=0;a<4;++a){
            U all=0,total=0;
            for(const auto& item:counts){
                all+=item.win[a];
                total+=item.n;
            }
            if(total!=hi-lo)throw std::runtime_error("incomplete coverage");
            const U cap=a%2?141:109;
            U cut=0,yes=all,num=total;
            const U fixed=U{1}<<(a%2?2*level/5:12*level/25);
            while(a<2 ? (100*num>cap*N) : (cut<fixed)){
                if(++cut>=counts.size())throw std::runtime_error("increase factor range");
                yes-=counts[cut].win[a];
                num-=counts[cut].n;
            }
            if(a<2 && 100*(num+counts[cut].n)<=cap*N)
                throw std::runtime_error("nonminimal adaptive cutoff");
            if(yes<counts[0].win[a] || num<N)throw std::runtime_error("lost a prime");
            std::cout<<level<<','<<N<<','<<total<<','<<k+(a%2)<<','
                     <<(a<2?"adaptive":"preset")<<','<<(2+(a%2))<<','
                     <<(a<2?adj:pre)<<','<<cut<<','<<num<<','<<all<<','
                     <<yes<<','<<counts[0].win[a]<<'\n';
        }
        std::cout.flush();
    }
};

int main(int argc,char **argv){
    if(argc!=2)return 2;
    std::ifstream input(argv[1]);
    std::string line;
    std::getline(input,line);
    std::array<Row,29> bands;
    while(std::getline(input,line)){
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream data(line);
        unsigned j;
        U N,lo,hi;
        if(!(data>>j>>N>>lo>>hi) || j<8 || j>28 || N!=(U{1}<<j))
            throw std::runtime_error("input format");
        bands[j].lo=lo;
        bands[j].hi=hi;
    }
    const U top=bands[28].hi;
    if(top!=11891268407ULL)throw std::runtime_error("incorrect table endpoint");
    unsigned root=2;
    while(U{root}*root<top)++root;
    std::vector<unsigned> small;
    std::vector<bool> live(root+1,true);
    for(unsigned q=3;q<=root;q+=2){
        if(!live[q])continue;
        small.push_back(q);
        for(U i=U{q}*q;i<=root;i+=2*q)live[i]=false;
    }
    std::reverse(small.begin(),small.end());
    constexpr unsigned size=1u<<17;
    std::vector<unsigned> marks(size);
    unsigned level=8;
    U rank=0,last=2,word=0;
    Row *row=&bands[level];
    row->start(level,root);
    std::cout<<"j,ranks,integers,k,schedule,bits,multiplier,cutoff,survivors,"
               "all_yes,survivor_yes,prime_yes\n";
    for(U lo=3;lo<=top;lo+=2*size){
        const U hi=std::min(top+1,lo+2*size);
        std::fill(marks.begin(),marks.end(),0);
        for(unsigned p:small){
            const U square=U{p}*p;
            if(square>=hi)continue;
            U n=std::max(square,lo+(p-lo%p)%p);
            if(!(n&1))n+=p;
            for(U pos=(n-lo)/2;pos<size;pos+=p)marks[pos]=p;
        }
        for(unsigned i=0;i<size;++i){
            const U n=lo+2*i;
            if(n>=hi)break;
            if(rank>=256){
                // The even predecessor and n both refer to the same previous prime.
                const U x=2*word+n-last;
                row->counts[2].add(x-1,row->q,row->adj,row->pre);
                row->counts[marks[i]].add(x,row->q,row->adj,row->pre);
            }
            if(marks[i])continue;
            word=2*word+n-last;
            last=n;
            ++rank;
            if(rank==(U{1}<<level) && n!=row->lo)throw std::runtime_error("start");
            if(rank==(U{2}<<level)){
                if(n!=row->hi)throw std::runtime_error("end");
                row->emit();
                row->counts.clear();
                row->counts.shrink_to_fit();
                if(level==28)return 0;
                row=&bands[++level];
                if(n!=row->lo)throw std::runtime_error("nonconsecutive bands");
                row->start(level,root);
            }
        }
    }
    throw std::runtime_error("rank limit not reached");
}
