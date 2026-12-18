// Valid-input binary product pass. Framing and exact search are shared.
#include "../word/search.hpp"

namespace wordsat {
static Phase product(std::string_view data) {
    static_assert(std::numeric_limits<I>::digits <= 64);
    I i = 0, g = 0;
    const I n = data.size();
    auto code = [&]() -> U {
        U x = read(data, i);
        if (x != 1) return x;
        U value = 0;
        for (unsigned shift = 0; shift < 64; shift += 31) {
            U chunk = read(data, i);
            U payload = chunk & 0x7fffffffU;
            if (payload > (U(n) >> shift)) return 1; // guaranteed mismatch
            value |= payload << shift;
            if (!(chunk >> 31)) return value;
        }
        return 1;
    };
    while (i < n) {
        I p = i;
        U x = code();
        if (x != 8*g+2) {
            if (!g || x < 3 || x > 9 || !(x & 1U)) return Phase::search;
            i = p;
            break;
        }
        if (code() != 8*g+4 || code() != 8*g+6 || code() != 8*g+8 || code())
            return Phase::search;
        ++g;
    }
    if (i == n) return Phase::sat;
    if (2*g >= std::numeric_limits<I>::digits || ((n-i) >> (2*g)) < (i/4-g+4)) {
        while (i < n) {
            for (I j = 0; j < g; ++j) {
                U d = code() - (8*j+3);
                if (d & ~U{6}) return Phase::search;
            }
            if (code()) return Phase::search;
        }
        return Phase::sat;
    }
    std::vector<unsigned char> digits(g);
    while (i < n) {
        for (I j = 0; j < g; ++j)
            if (code() != 8*j+3+2U*digits[j]) return Phase::search;
        if (code()) return Phase::search;
        I j = g;
        while (j && digits[j-1] == 3) digits[--j] = 0;
        if (!j) return Phase::unsat;
        ++digits[j-1];
    }
    return Phase::search;
}
} // namespace wordsat

int main(int argc, char** argv) {
    return wordsat::cli(argc, argv, wordsat::product);
}
