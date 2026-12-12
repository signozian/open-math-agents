// Stream the actual primes. Each interval reads the last k gaps at its endpoint.
#include <algorithm>
#include <array>
#include <string>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>

using U64 = std::uint64_t;
using U128 = __uint128_t;
constexpr U64 SCALE = 100000000000000000ULL;

std::string decimal(U128 x) {
    std::string s;
    do {
        s.push_back('0'+x%10);
        x/=10;
    } while(x);
    std::reverse(s.begin(),s.end());
    return s;
}

// Exact tabulation of ceil(j log 2 + log j) for this finite range.
constexpr U64 prices[31]={0,0,0,0,0,0,0,0,8,9,10,11,11,12,13,14,14,15,16,17,17,18,19,20,20,21,22,23,23,24,25};
std::ofstream forecast;

struct Band {
    unsigned level;
    unsigned width;
    U64 first;
    U64 modulus;
    U64 start_prime = 0;
    U64 past = 0;
    U64 forward = 0;
    U64 prime_total = 0, integer_total = 0, starts = 0, stops = 0, end_cap = 0;
    U64 forward_samples = 0;
    std::array<U64,64> gaps{};
    std::vector<U64> word_count;
    U64 samples = 0;
    std::vector<U64> count;

    explicit Band(unsigned j)
        : level(j), width(std::bit_width(j)-1 + std::bit_width(static_cast<unsigned>(std::bit_width(j)))-1 + 4),
          first(U64{1} << j), modulus(U64{1} << width), count(modulus+1) {}

    // Return 24*a^2*F((value-h)/a) in integer arithmetic.
    U64 potential(U64 value, U64 h) const {
        if(value<=h) return 0;
        U64 a=prices[level], z=value-h;
        if(3*z <= 2*a) return 24*a*z;
        if(z>=2*a) return 32*a*a;
        return 32*a*a - 9*(2*a-z)*(2*a-z);
    }

    void observe(U64 rank, U64 p, U64 gap) {
        if(rank==first+width) starts=p;
        if(rank==2*first+width) stops=p;
        if(rank==2*first+width+4*level+32) end_cap=p;
        if(rank>first+width && rank<=2*first+width) {
            // Throughout levels 8..30 the prescribed multiplier is two.
            U64 value=modulus-((2*past)%modulus);
            U64 last=potential(value,gap+1);
            prime_total+=prices[level]*(potential(value,gap)-last);
            integer_total+=prices[level]*(potential(value,1)-last);
        }
        if(rank == first) start_prime=p;
        if(rank > first && rank < 2*first+width) {
            past=(2*past + gap) % modulus;
            if(rank >= first+width) {
                ++count[modulus-past];
                ++samples;
            }
        }
        // The second length-k word starts at rank n+k and ends at n+2k.
        if(rank > first+width && rank < 2*first+2*width) {
            U64 slot=(rank-first-width-1) % width;
            U64 value=2*forward+gap;
            if(value < modulus*gaps[slot]) throw std::runtime_error("invalid word");
            forward=value-modulus*gaps[slot];
            gaps[slot]=gap;
            if(rank >= first+2*width) {
                if(word_count.size() <= forward) word_count.resize(2*forward+1);
                ++word_count[forward];
                ++forward_samples;
            }
        }
        if(rank == 4*first) {
            if(!starts || !stops || !end_cap) throw std::runtime_error("incomplete prediction");
            if(forecast.is_open()) {
                forecast << level << ' ' << width << ' ' << prices[level] << ' '
                         << starts << ' ' << stops << ' ' << end_cap << ' ' << prime_total
                         << ' ' << integer_total << '\n';
                if(!forecast) throw std::runtime_error("cannot save prediction");
            }
            if(forward_samples != first) throw std::runtime_error("incomplete second word");
            U128 floors=0;
            for(U64 word=0;word<word_count.size();++word)
                if(word_count[word]) floors+=(U128{word}*SCALE/(modulus*level+word))*word_count[word];
            std::cerr << level << ' ' << first << ' ' << decimal(floors) << '\n';
            if(samples != first || !start_prime) throw std::runtime_error("incomplete dyadic band");
            std::cout << level << ' ' << width << ' ' << start_prime << ' ' << p;
            for(U64 i=1;i<=modulus;++i) std::cout << ' ' << count[i];
            std::cout << '\n' << std::flush;
        }
    }
};

int main(int argc, char **argv) {
    if(argc>3) return 2;
    if(argc==3) {
        forecast.open(argv[2]);
        if(!forecast) throw std::runtime_error("cannot open prediction output");
    }
    unsigned max_level = argc>=2 ? std::stoul(argv[1]) : 24;
    if(max_level < 8 || max_level > 30) return 2;
    std::vector<Band> bands;
    for(unsigned j=8;j<=max_level;++j) bands.emplace_back(j);
    U64 target=4*bands.back().first;
    U64 limit=36*(target+2);
    unsigned cutoff=1;
    while(U64{cutoff}*cutoff<limit) ++cutoff;
    std::vector<bool> base(cutoff+1,true);
    std::vector<unsigned> divisors;
    for(unsigned p=3;p<=cutoff;p+=2) {
        if(!base[p]) continue;
        divisors.push_back(p);
        for(U64 i=U64{p}*p;i<=cutoff;i+=2*p) base[i]=false;
    }
    const U64 block=1u<<18;
    std::vector<std::uint8_t> sieve(block);
    U64 rank=0, last=2;
    size_t active=0;
    for(U64 lo=3;lo<limit;lo+=2*block) {
        std::fill(sieve.begin(),sieve.end(),1);
        U64 hi=std::min(limit,lo+2*block);
        for(unsigned p:divisors) {
            U64 square=U64{p}*p;
            if(square>=hi) break;
            U64 hit=std::max(square,lo+(p-lo%p)%p);
            if(!(hit&1)) hit+=p;
            for(U64 i=(hit-lo)/2;i<block;i+=p) sieve[i]=0;
        }
        for(U64 i=0;i<block;++i) {
            if(lo+2*i>=hi) break;
            if(!sieve[i]) continue;
            const U64 prime=lo+2*i;
            ++rank;
            for(size_t t=active;t<bands.size() && bands[t].first<=rank;++t)
                bands[t].observe(rank,prime,prime-last);
            if(rank==4*bands[active].first) ++active;
            if(rank==target) return 0;
            last=prime;
        }
    }
    throw std::runtime_error("increase the sieve limit");
}
