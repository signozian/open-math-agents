// Independent check of pressure.cpp, with an odd-only sieve and forward
// relaxation. The initial cost is zero at all states. Record every
// minimum starting at row n until the first nonpositive margin.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

static std::vector<int> prime_list(int count) {
    const int limit = 1 << 25;
    std::vector<unsigned char> odd(limit, 1);
    for (int a = 3; a*a < 2*limit; a += 2)
        if (odd[a/2])
            for (int j = a*a/2; j < limit; j += a)
                odd[j] = 0;
    std::vector<int> p{2};
    for (int j = 1; j < limit && int(p.size()) < count; ++j)
        if (odd[j]) p.push_back(2*j+1);
    if (int(p.size()) != count) throw std::runtime_error("Increase the sieve limit");
    return p;
}

// Return the last consecutive deletion allowance and the smallest
// strict improvement over the budget on all certified rows.
static void prefix_test(const std::vector<int>& p, int n, int d, int L, int C) {
    using Cost = int64_t;
    constexpr Cost inf = Cost(1) << 60;
    const Cost upper = Cost(d)*p.back();
    std::vector<Cost> here(L+1), next(L+1);
    Cost least = inf, plain = -1;
    for (int i = 0; i < 2*n-1; ++i) {
        const Cost gap = Cost(d)*(p[i+1]-p[i]);
        std::fill(next.begin(), next.end(), inf);
        // For a height >= L use a lower bound on the next height.
        // The clipped destination L is always available.
        for (int y=std::max<Cost>(0,L-gap); y<=L; ++y)
            next[y] = here[L]+C;
        for (int y=std::min<Cost>(L,std::max<Cost>(0,2*L-gap)); y<=L; ++y)
            next[y] = std::min(next[y], here[L]+L);
        for (int x = 0; x < L; ++x) {
            if (x >= gap) next[x-gap] = std::min(next[x-gap], here[x]+C);
            if (2*x >= gap) {
                const int y = std::min<Cost>(L, 2*x-gap);
                next[y] = std::min(next[y], here[x]+x);
            }
        }
        here.swap(next);
        if (i+1<n) continue;
        const int j=i+1-n;
        const Cost best=*std::min_element(here.begin(),here.end());
        const Cost margin=best-upper-Cost(C)*j;
        if (!j) plain=best;
        if (margin<=0) {
            // At j=0 no row has passed. Otherwise j-1 is certified.
            std::cout << n << "," << d << "," << L << "," << C << "," << upper
                      << "," << plain << "," << (j-1) << "," << (j ? least : 0)
                      << "," << margin << std::endl;
            return;
        }
        least=std::min(least,margin);
    }
    throw std::runtime_error("No strict crossing was encountered");
}

int main(int argc, char **argv) {
    if (argc != 5) return 1;
    const int n = std::atoi(argv[1]), d = std::atoi(argv[2]);
    const int L = std::atoi(argv[3]), C = std::atoi(argv[4]);
    if (n < 8 || n > 1048576 || d < 1 || d > 1000000) return 1;
    if (L < 1 || L > 500000 || C < 1 || C > 10000000) return 1;
    prefix_test(prime_list(2*n),n,d,L,C);
}
