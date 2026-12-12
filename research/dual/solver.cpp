#include "../word/search.hpp"

namespace wordsat {
constexpr auto columns() {
    std::array<U, 14> c{};
    for (unsigned j = 0; j < 64; ++j)
        for (unsigned v = 1; v <= 6; ++v)
            c[2 * v + (1u ^ ((j >> (v - 1)) & 1u))] |= U{1} << j;
    return c;
}

static Phase dual(std::string_view data) {
    constexpr auto table = columns();
    U lower = ALL, upper = ALL, clause = 0;
    bool mixed = false;
    I offset = 0;
    while (offset < data.size()) {
        auto x = read(data, offset);
        if (!x) {
            lower &= clause;
            if (!mixed) upper &= clause;
            clause = 0;
            mixed = false;
        } else {
            if (x == 1) {
                x = read(data, offset);
                mixed = true;
                while (read(data, offset) >> 31) {}
                x = 12 + (x & 1u);
            } else if (x >= table.size()) {
                mixed = true;
                x = 12 + (x & 1u);
            }
            clause |= table[x];
        }
    }
    if (lower) return Phase::sat;
    return upper ? Phase::search : Phase::unsat;
}
}  // namespace wordsat

int main(int argc, char** argv) {
    return wordsat::cli(argc, argv, wordsat::dual);
}
