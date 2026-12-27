// Uncorrected odd-prime moduli. All ranks and all moduli on each dyad.
// The direct method evaluates the first word from scratch. A recurrence
// computes the later words, with signed carries checked at every step.
#ifdef NDEBUG
#error Enable assertions.
#endif
#include <cassert>
#include <algorithm>
#include <iostream>
#include <vector>
#include <cstdint>
#include <limits>
using I = std::int64_t;

std::vector<int> primes(int need) {
    const int n=24*need;
    std::vector<bool> ok(n+1,true);
    for (I p=2;p*p<=n;++p) if (ok[p]) {
        for (I v=p*p;v<=n;v+=p) ok[v]=false;
    }
    std::vector<int> ps;
    for (int v=2;v<=n && int(ps.size())<need;++v) if (ok[v]) ps.push_back(v);
    assert(int(ps.size())==need && ps[0]==2);
    return ps;
}

int factor(int Q) {
    int width=0;
    for (int t=Q;t;t/=2) ++width;
    int a=1;
    for (int k=2;a*k<=width;++k) a*=k;
    return a;
}

int direct(const std::vector<int>& gs,int L,int i,int p) {
    int y=0;
    for (int j=i;j<i+p-1;++j) y=(2*y+L*gs[j])%p;
    return y>p/2 ? y-p : y;
}

void one(int Q,const std::vector<int>& ps,const std::vector<int>& g) {
    const int L=2*factor(Q);
    const int cap=*std::max_element(g.begin()+Q,g.begin()+18*Q+1);
    assert(2*L*cap<Q);
    std::vector<int> count(cap+1);
    for(int i=Q;i<=16*Q;++i) ++count[g[i]];
    I R=0;
    for(I c:count) R+=c*c;
    for(int p:ps) {
        if(p<=Q) continue;
        if(p>2*Q) break;
        int y=direct(g,L,Q,p);
        I odds=0,zero=0,plus=0,minus=0;
        const int half=p/2;
        for(int i=Q;i<=16*Q;++i) {
            int t=2*y+L*(g[i+p-1]-g[i]);
            int k=int(t>half)-int(t< -half);
            int u=t-p*k;
            assert(-half<=u && u<=half);
            int z=2*y-u+L*g[i+p-1];
            assert(z==L*g[i]+p*k);
            assert((u%2!=0)==(k!=0));
            if(k) {
                ++odds;
                plus+=k>0;
                minus+=k<0;
                assert(z%2!=0);
            } else zero+=count[g[i]];
            y=u;
        }
        assert(y==direct(g,L,16*Q+1,p));
        assert(odds==plus+minus);
        assert((zero<R)==(odds>0));
        std::cout<<Q<<','<<p<<','<<L<<','<<cap<<','<<15*Q+1<<','<<odds<<','
                 <<plus<<','<<minus<<','<<R<<','<<zero<<'\n';
    }
}

int main() {
    const int size=20*(1<<16)+8;
    auto ps=primes(size);
    std::vector<int> g(size-1);
    for(int i=0;i<size-1;++i) g[i]=ps[i+1]-ps[i];
    std::cout<<"scale,prime,multiplier,max_gap,starts,odd_next,positive,negative,reference,hits\n";
    for(int k=12;k<=16;++k) {
        one(1<<k,ps,g);
        std::cout.flush();
    }
}
