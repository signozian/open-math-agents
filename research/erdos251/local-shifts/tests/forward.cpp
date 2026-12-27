// Independent verification. Traverse both unit classes modulo six in
// ascending order and evaluate overlapping batches with a 128-bit limb.
#ifdef NDEBUG
#error Enable assertions for this calculation
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using N = std::uint64_t;
using I = std::uint32_t;
constexpr N endExclusive = 1000000046000000000ULL;
constexpr N length = 1000000000;
constexpr N rowSize = 10000000;
constexpr N segment = N(1) << 24;
constexpr N batch = N(1) << 18;
constexpr N overlap = 255;

struct Summary {
    N start=0, gap=~N(0), index=0, prime=0, fraction=0;
};
struct Scan {
    std::vector<N> buf;
    std::array<Summary,101> row{};
    N seen=0, reference;
    explicit Scan(N reference) : reference(reference) { buf.reserve(batch+overlap); }
    void flush() {
        const N n=buf.size();
        assert(n>=overlap);
        const N take=n-overlap;
        __uint128_t x=0;
        for (N i=n; i-->0;) {
            x=((__uint128_t(buf[i])<<64)+x)/2;
            if (i>=take) continue;
            assert(seen+i<=length);
            N e=length-seen-i, f=N(x);
            if (!e) {
                assert(f==reference);
                row[0]={buf[i],0,0,buf[i],f};
                continue;
            }
            auto& r=row[(e-1)/rowSize+1];
            if (e%rowSize==0) r.start=buf[i];
            N diff=f<reference?reference-f:f-reference;
            N dist=diff>(N(1)<<63)?N((__uint128_t(1)<<64)-diff):diff;
            assert(dist>2);
            if (dist<r.gap || (dist==r.gap && e<r.index)) {
                r.gap=dist; r.index=e; r.prime=buf[i]; r.fraction=f;
            }
        }
        seen+=take;
        buf.erase(buf.begin(),buf.begin()+take);
    }
    void push(N val) {
        if (!buf.empty()) assert(buf.back()<val);
        buf.push_back(val);
        if (buf.size()==batch+overlap) flush();
    }
    void output() {
        flush();
        assert(seen==length+1);
        std::cout << "start,stop,terminal_prime,minimum_units,order_at_minimum,"
                     "prime_at_minimum,word_at_minimum\n";
        for (N i=0;i<row.size();++i) {
            const auto& r=row[i];
            assert(r.start!=0);
            std::cout << (i?(i-1)*rowSize+1:0) << ',' << i*rowSize << ',' << r.start
                      << ',' << r.gap << ',' << r.index << ',' << r.prime << ','
                      << r.fraction << '\n';
        }
    }
};

struct Strikes { I prime, first, second; };

std::vector<Strikes> basePrimes(N a) {
    // A separate segmented sieve, with one byte for each integer.
    constexpr N limit=1000000050, chunk=1<<20;
    static_assert(limit*limit>endExclusive);
    std::vector<N> small;
    for (N n=2;n*n<=limit;++n) {
        bool prime=true;
        for (N p:small) {
            if (p*p>n) break;
            if (n%p==0) { prime=false; break; }
        }
        if (prime) small.push_back(n);
    }
    std::vector<Strikes> res;
    res.reserve(51000000);
    std::vector<char> ok(chunk);
    for (N l=5;l<=limit;l+=chunk) {
        const N stop=std::min(limit+1,l+chunk);
        std::fill(ok.begin(),ok.end(),1);
        for (N p:small) {
            if (p*p>=stop) break;
            for (N v=std::max(p*p,((l+p-1)/p)*p); v<stop; v+=p) ok[v-l]=0;
        }
        for (N p=l;p<stop;++p) if (ok[p-l]) {
            auto first=[=](N r) -> I {
                // p equals its own inverse modulo six.
                const N k0=(a+r+p-1)/p, t=(r*p+6-k0%6)%6;
                const N diff=p*(k0+t)-(a+r);
                assert(diff%6==0 && diff/6<p);
                return I(diff/6);
            };
            res.push_back({I(p),first(1),first(5)});
        }
    }
    return res;
}

int main(int argc, char** argv) {
    assert(argc==3);
    const N start=std::stoull(argv[1]), anchor=std::stoull(argv[2]);
    assert(start>1000000000000000000ULL && start<endExclusive);
    const N base=start-start%6;
    auto ps=basePrimes(base);
    std::cerr << "Forward verification from " << start << " with " << ps.size()
              << " base primes greater than three.\n";
    Scan s(anchor);
    std::vector<N> flags(segment/32);
    for (N a=base;a<endExclusive;a+=6*segment) {
        std::fill(flags.begin(),flags.end(),~N(0));
        for (auto& v:ps) {
            auto cross=[&](I& k,N parity) {
                N j=k;
                for (;j<segment;j+=v.prime) {
                    const N bit=2*j+parity;
                    flags[bit/64]&=~(N(1)<<(bit%64));
                }
                k=I(j-segment);
            };
            cross(v.first,0);
            cross(v.second,1);
        }
        for (N j=0;j<flags.size();++j) {
            N u=flags[j];
            while (u) {
                N b=j*64+__builtin_ctzll(u);
                N v=a+6*(b/2)+(b%2?5:1);
                if (start<=v && v<endExclusive) {
                    if (s.buf.empty()) assert(v==start);
                    s.push(v);
                }
                u&=u-1;
            }
        }
    }
    s.output();
}
