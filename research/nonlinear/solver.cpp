#include "../word/search.hpp"

namespace wordsat {
static void order(std::vector<U>& keys) {
    const I n = keys.size();
    std::vector<U> aux(n);
    if (n < 4096) {
        for (I width = 1; width < n; width *= 2) {
            for (I l = 0; l < n; l += 2 * width) {
                I end = std::min(l + 2 * width, n);
                I mid = std::min(l + width, n);
                I i = l, j = mid;
                for (I k = l; k < end; ++k) {
                    if (i == mid || (j < end && keys[j] <= keys[i])) {
                        aux[k] = keys[j++];
                    } else {
                        aux[k] = keys[i++];
                    }
                }
            }
            aux.swap(keys);
        }
    } else {
        for (unsigned shift = 0; shift < 60; shift += 10) {
            std::array<I, 1024> counts{};
            for (auto key : keys) ++counts[(key >> shift) & 1023];
            I sum = 0;
            for (auto& slot : counts) {
                I old = slot;
                slot = sum;
                sum += old;
            }
            for (auto key : keys) aux[counts[(key >> shift) & 1023]++] = key;
            aux.swap(keys);
        }
    }
}

static Phase ring(std::string_view data) {
    if (data.empty()) return Phase::sat;
    const I n = data.size(), g = n >> 8;
    if ((n & 255u) || g < 2) return Phase::search;
    std::vector<unsigned char> bits(g);
    std::vector<U> keys(g);
    unsigned bias = 0;
    I offset = 0, odd = 0;
    for (I i = 0; i < g; ++i) {
        U l = 8 * i + 2;
        U r = i + 1 == g ? 2 : l + 8;
        I pos = offset;
        const U a = read(data, pos);
        if ((a & ~U{1}) != l || read(data, pos) != r) return Phase::search;
        const U t = read(data, pos), p = read(data, pos);
        pos += 16;
        const U q = read(data, pos);
        if ((t & 7) != 6 || t / 8 >= g || p == 0 || p >= q || ((p | q) & 3))
            return Phase::search;
        auto& bit = bits[t >> 3];
        odd -= bit;
        bit ^= 1;
        odd += bit;
        bias ^= (a & 1u) == 0;
        keys[i] = (p >> 2) << 30 | (q >> 2);
        for (unsigned j = 0; j < 4; ++j) {
            U sign = (a & 1u) ^ (j & 1u) ^ (j >> 1);
            for (unsigned mode = 0; mode < 3; ++mode) {
                if (read(data, offset) != l + (sign ^ (mode == 2)) ||
                    read(data, offset) != r + (j >> 1) ||
                    read(data, offset) != t + (j & 1u))
                    return Phase::search;
                if (mode == 2) {
                    if (read(data, offset) != p + 1 || read(data, offset) != q + 1)
                        return Phase::search;
                } else if (read(data, offset) != (mode ? q : p)) {
                    return Phase::search;
                }
                if (read(data, offset) != 0) return Phase::search;
            }
        }
    }
    if (!bias || odd) return Phase::sat;
    order(keys);
    for (I i = 0; i < g; i += 2)
        if (keys[i] != keys[i+1]) return Phase::sat;
    return Phase::unsat;
}

// Keep the old direct word test on misses. Its bit masks are supplied by
// the shared header. The shared CLI invokes the trie and full search next.
static Phase direct(std::string_view input) {
    auto phase = ring(input);
    if (phase != Phase::search) return phase;
    U live = ALL, clause = 0;
    I at = 0;
    while (at < input.size()) {
        auto x = read(input, at);
        if (x == 0) {
            live &= clause;
            if (!live) return Phase::unsat;
            clause = 0;
        } else if (x == 1) {
            return Phase::search;
        } else if (x < masks.size()) {
            clause |= masks[x];
        } else {
            clause |= UP | masks[10 + (x & 1u)];
        }
    }
    return (live & LOW) ? Phase::sat : Phase::search;
}
}  // namespace wordsat

int main(int argc, char** argv) {
    return wordsat::cli(argc, argv, wordsat::direct);
}
