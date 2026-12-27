// Compare one prime tail with each of its billion predecessors.
// Only integer arithmetic is used. Compile as C++17 without NDEBUG.
#ifdef NDEBUG
#error Enable assertions for this calculation
#endif
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

using U = std::uint64_t;
using W = std::uint32_t;
constexpr U low = 1000000000000000000ULL;
constexpr U high = low + 46000000000ULL;
constexpr W root = 1000000100U;
constexpr U target = 1000000000ULL;
constexpr U reporting = 10000000ULL;
constexpr U guard = 256;
constexpr U block = 1ULL << 25;
constexpr U smallBlock = 1ULL << 19;
static_assert(U(root)*root > high && high+2 < (U(1)<<60));
static_assert(high%2==0 && low%2==0);
static_assert(block % smallBlock == 0 && (high-low)%2 == 0);
static_assert(std::numeric_limits<U>::digits == 64);

struct Prime {
    W p;
    W next;
};

inline void mark(std::vector<U>& a, U n) {
    a[n>>6] |= U(1)<<(n&63);
}
inline bool marked(const std::vector<U>& a, U n) {
    return (a[n>>6]>>(n&63))&U(1);
}

std::vector<Prime> factors() {
    // Bit i stands for 2i+1. The first strike is at p squared.
    std::vector<U> a((U(root)/2+64)/64);
    std::vector<Prime> out;
    out.reserve(51000000);
    for (U p=3; p<=root; p+=2) {
        if (marked(a,p/2)) continue;
        if (p*p<=root) {
            for (U i=p*p/2; i<=root/2; i+=p) mark(a,i);
        }
        // Candidate i in the descending scan is high-1-2i.
        U r=(high-1)%p;
        if (r&1) r+=p;
        assert(r/2<p && (high-1-r)%p==0);
        out.push_back({W(p),W(r/2)});
    }
    std::cerr << "Sieving primes through " << root << " found " << out.size()
              << " odd factors. Largest " << out.back().p << ".\n";
    return out;
}

// For each prime store the next hit relative to the start of the
// pending range. After marking, subtract the length actually sieved.
inline void strike(std::vector<U>& a, Prime& f, U start, U len) {
    U i=f.next;
    for (; i<len; i+=f.p) mark(a,start+i);
    f.next=W(i-len);
}

struct Record {
    U count=0, anchor=0, whole=0, phase=0, lastPrime=0, from=0;
    U best=~U(0), loc=0, label=0, word=0;
    void push(U p) {
        assert(!lastPrime || p<lastPrime);
        lastPrime=p;
        // floor(2^64 times the finite tail), in two limbs.
        const U t=whole+p;
        phase=(phase>>1) | ((t&1)<<63);
        whole=t>>1;
        ++count;
        if (count<guard) return;
        if (count==guard) {
            anchor=phase;
            std::cout << "start,stop,terminal_prime,minimum_units,order_at_minimum,"
                         "prime_at_minimum,word_at_minimum\n";
            std::cout << "0,0," << p << ",0,0," << p << "," << anchor << "\n";
            return;
        }
        const U k=count-guard;
        // The two unsigned differences are the two circular arcs.
        const U d=std::min(phase-anchor,anchor-phase);
        if (d<best) {best=d; loc=k; label=p; word=phase;}
        if (k%reporting==0 || k==target) {
            assert(best>2);
            std::cout << from+1 << ',' << k << ',' << p << ',' << best << ','
                      << loc << ',' << label << ',' << word << std::endl;
            if (k%(10*reporting)==0) std::cerr << k << " predecessors checked.\n";
            best=~U(0);
            from=k;
        }
    }
};

int main() {
    auto primes=factors();
    std::size_t firstLarge=0;
    while (firstLarge<primes.size() && primes[firstLarge].p<8192) ++firstLarge;
    Record record;
    std::vector<U> composite(block/64);
    for (U base=0; base<(high-low)/2 && record.count<target+guard; base+=block) {
        const U len=std::min(block,(high-low)/2-base);
        std::fill(composite.begin(),composite.end(),0);
        for (U start=0; start<len; start+=smallBlock) {
            const U take=std::min(smallBlock,len-start);
            for (std::size_t j=0; j<firstLarge; ++j)
                strike(composite,primes[j],start,take);
        }
        for (std::size_t j=firstLarge; j<primes.size(); ++j)
            strike(composite,primes[j],0,len);
        for (U j=0; j<(len+63)/64; ++j) {
            U bits=~composite[j];
            while (bits!=0 && record.count<target+guard) {
                const U k=64*j+__builtin_ctzll(bits);
                if (k>=len) break;
                record.push(high-1-2*(base+k));
                bits &= bits-1;
            }
        }
    }
    assert(record.count==target+guard && record.from==target && record.lastPrime>low);
    std::cerr << "All comparisons passed.\n";
}
