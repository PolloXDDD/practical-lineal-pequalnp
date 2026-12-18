#include "../word/search.hpp"

namespace wordsat {
static Phase paired(std::string_view data) {
    if (data.empty()) return Phase::sat;
    I pos = 0;
    bool odd = false;
    for (U w = 2;; w += 4) {
        U z = w + 2;
        I saved = 0;
        std::uint32_t base = 0, first = 0;
        bool extended = false;
        for (unsigned row = 0; row < 8; ++row) {
            if (pos == data.size()) return Phase::search;
            if (row == 4) z += 4;
            for (unsigned col = 0; col < 2; ++col) {
                U want = col ? z + (row & 1u) : w + ((row >> 1) & 1u);
                const auto code = read(data, pos);
                if (row == 4 && col == 1 && code == 4) {
                    z = 4;
                } else if (code == 1) {
                    for (;;) {
                        const auto digit = read(data, pos);
                        if ((digit & 0x7fffffffu) != (want & 0x7fffffffu))
                            return Phase::search;
                        want >>= 31;
                        if (!(digit >> 31)) break;
                    }
                    if (want) return Phase::search;
                } else if (code != want) {
                    return Phase::search;
                }
            }
            auto head = read(data, pos);
            if (row == 0) {
                if (!head) return Phase::search;
                extended = head == 1;
                if (extended) {
                    head = read(data, pos);
                    saved = pos;
                    while (read(data, pos) >> 31) {}
                }
                if (head & 2u) return Phase::search;
                base = head & ~1u;
            } else if (extended) {
                if (head != 1) return Phase::search;
                head = read(data, pos);
                I ref = saved;
                for (;;) {
                    const auto digit = read(data, pos);
                    if (digit != read(data, ref)) return Phase::search;
                    if (!(digit >> 31)) break;
                }
            }
            if (row % 4 == 0) {
                if ((head & ~1u) != base) return Phase::search;
                first = head;
                odd ^= (head & 1u) != 0;
            } else {
                const unsigned sign = (row & 1u) ^ ((row >> 1) & 1u);
                if (head != (first ^ sign)) return Phase::search;
            }
            if (read(data, pos)) return Phase::search;
        }
        if (z == 4) {
            if (pos != data.size()) return Phase::search;
            return odd ? Phase::unsat : Phase::sat;
        }
    }
}
}  // namespace wordsat

int main(int argc, char** argv) {
    return wordsat::cli(argc, argv, wordsat::paired);
}
