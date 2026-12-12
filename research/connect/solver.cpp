#include "../word/search.hpp"

namespace wordsat {
constexpr auto window_masks() {
    std::array<U, 12> result{};
    for (unsigned i = 0; i < 64; ++i)
        for (unsigned d = 0; d < 12; ++d)
            if (((i >> (5u - d / 2u)) ^ d) & 1u) result[d] |= U{1} << i;
    return result;
}

constexpr auto window = window_masks();

static U project(U models) {
    U keep = (models | (models >> 32)) & LOW;
    for (unsigned step = 16; step; step >>= 1)
        keep = (keep | (keep << step)) & (ALL / ((U{1} << step) + 1));
    return keep | (keep << 1);
}

static Phase fast(std::string_view data) {
    if (data.size() < 336) {
        U models = ALL, clause = 0;
        I i = 0;
        for (;;) {
            if (i == data.size()) return Phase::sat;
            auto x = read(data, i);
            if (x == 1 || x >= 14) break;
            if (x) {
                clause |= window[x - 2];
            } else {
                models &= clause;
                if (!models) return Phase::unsat;
                clause = 0;
            }
        }
    }
    constexpr U digit_mask = 0x7fffffffu;
    I offset = 0;
    const U first = read(data, offset);
    U base = (first == 1) ? (U{1} << 32) : (first < 14 ? 2 : first & ~U{1});
    U models = ALL, clause = 0;
    bool empty = true;
    offset = 0;
    while (offset < data.size()) {
        U x = read(data, offset);
        if (!x) {
            if (empty) return Phase::unsat;
            models &= clause;
            clause = 0;
            empty = true;
            continue;
        }
        U d = x - base;
        if (x == 1) {
            d = (read(data, offset) - base) & digit_mask;
            if (d >= 14) return Phase::search;
            U expected = (base + d) >> 31;
            do {
                x = read(data, offset);
                if ((x - expected) & digit_mask) return Phase::search;
                expected >>= 31;
            } while (x >> 31);
            if (expected) return Phase::search;
        }
        if (d >= 14) return Phase::search;
        if (d >= 12) {
            base += 2;
            d -= 2;
            if (!empty) clause = project(models & clause);
            models = project(models);
        }
        clause |= window[static_cast<std::size_t>(d)];
        empty = false;
    }
    return models ? Phase::sat : Phase::unsat;
}
}  // namespace wordsat

int main(int argc, char** argv) {
    return wordsat::cli(argc, argv, wordsat::fast);
}
