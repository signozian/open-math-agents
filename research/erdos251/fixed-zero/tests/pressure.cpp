// Backward construction of a finite lower-bound table, one row at a time.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <stdexcept>

static std::vector<int> labels(int n) {
    const int size=1<<26;
    std::vector<bool> composite(size);
    std::vector<int> p;
    p.reserve(n);
    for (int i=2; i<size; ++i) {
        if (composite[i]) continue;
        p.push_back(i);
        if (int(p.size())==n) return p;
        if (i<=size/i) for (int j=i*i;j<size;j+=i) composite[j]=true;
    }
    throw std::runtime_error("Insufficient prime range");
}

// The large column represents every height >= L. At each row i>=n
// stopping costs C*(n+k-i). Invalid moves give no upper constraint.
// A finite substitute for infinity is safe in a lower-bound table.
static int64_t pressure(const std::vector<int>& p,int n,int d,int L,int C,int k){
    using Z=int64_t;
    constexpr Z inf=Z(1)<<60;
    std::vector<Z> v(2*L+1,0), w(2*L+1,0);
    for (int i=n+k-1; i>=0; --i) {
        const Z g=Z(d)*(p[i+1]-p[i]);
        const Z stop=i>=n ? Z(C)*(n+k-i) : inf;
        Z high=std::min(stop,v[L]+std::min(C,L));
        for (int y=int(std::max<Z>(0,L-g));y<L;++y)
            high=std::min(high,v[y]+C);
        for (int y=int(std::max<Z>(0,2*L-g));y<L;++y)
            high=std::min(high,v[y]+L);
        int x=int(std::min<Z>((g+1)/2,L));
        std::fill(w.begin(),w.begin()+x,stop);
        for (;x<L && x<g;++x)
            w[x]=std::min(stop,x+v[2*x-g]);
        for (;x<L;++x)
            w[x]=std::min(stop,std::min(x+v[2*x-g],C+v[x-g]));
        // Copies allow a direct lookup for clipped destinations.
        std::fill(w.begin()+L,w.end(),high);
        w.swap(v);
    }
    return *std::min_element(v.begin(),v.begin()+L+1);
}

int main(int argc,char**argv){
    if (argc<6) return 1;
    int n=std::atoi(argv[1]),d=std::atoi(argv[2]);
    int L=std::atoi(argv[3]),C=std::atoi(argv[4]);
    if (n<8 || n>1048576 || d<1 || d>1000000) return 1;
    if (L<1 || L>500000 || C<1 || C>10000000) return 1;
    auto p=labels(2*n);
    for (int i=5;i<argc;++i){
        const int k=std::atoi(argv[i]);
        if (k<0 || k>=n) return 1;
        const int64_t a=pressure(p,n,d,L,C,k);
        const int64_t b=int64_t(d)*p.back()+int64_t(C)*k;
        std::cout<<n<<","<<d<<","<<L<<","<<C<<","<<k<<","<<a<<","<<b<<","<<a-b<<std::endl;
    }
}
