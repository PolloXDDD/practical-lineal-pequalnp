#include "search.hpp"

namespace wordsat {
static Phase fast(std::string_view data) {
    U live = ALL, clause = 0;
    I offset = 0;
    while (offset < data.size()) {
        auto x = read(data, offset);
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
    return wordsat::cli(argc, argv, wordsat::fast);
}
