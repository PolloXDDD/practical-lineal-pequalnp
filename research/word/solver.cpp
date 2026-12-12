// Valid-input decision kernel plus a separate checking and framing adapter.
#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace wordsat {
using U = std::uint64_t;
using I = std::size_t;
constexpr U ALL = ~U{0};
constexpr U LOW = 0xffffffffu;
constexpr U UP = ~LOW;

// Derive masks from assignments independently of the Python constants.
constexpr auto make_masks() {
    std::array<U, 12> m{};
    for (unsigned j = 0; j < 64; ++j)
        for (unsigned i = 1; i <= 5; ++i) {
            unsigned sign = 1u ^ ((j >> (i - 1)) & 1u);
            m[2 * i + sign] |= U{1} << j;
        }
    return m;
}
constexpr auto masks = make_masks();

static std::uint32_t read(std::string_view data, I &i) {
    if (data.size() - i < 4) throw std::invalid_argument("incomplete word");
    std::uint32_t result = 0;
    for (unsigned b = 0; b < 32; b += 8)
        result |= std::uint32_t(static_cast<unsigned char>(data[i++])) << b;
    return result;
}

static void validate(std::string_view data) {
    bool closed = true;
    I offset = 0;
    while (offset < data.size()) {
        auto x = read(data, offset);
        closed = x == 0;
        if (x != 1) continue;
        I count = 0;
        do {
            x = read(data, offset);
            ++count;
        } while (x >> 31);
        if (!x || count < 2 || (count == 2 && x < 2))
            throw std::invalid_argument("noncanonical code");
    }
    if (!closed) throw std::invalid_argument("unterminated clause");
}

enum class Phase { sat, unsat, search };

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

struct Tape {
    std::vector<I> words;
    I used = 0;
};

static Tape normalize(std::string_view data) {
    using Node = std::array<I, 3>;
    std::vector<Node> trie(1, Node{});
    Tape result;
    I offset = 0;
    while (offset < data.size()) {
        auto x = read(data, offset);
        if (x == 0) {
            result.words.push_back(0);
            continue;
        }
        const bool extended = x == 1;
        if (extended) x = read(data, offset);
        auto sign = x & 1u;
        x -= sign;
        I node = 0;
        for (;;) {
            const bool more = extended && (x >> 31);
            for (unsigned j = 0; j < 32; ++j) {
                const auto bit = x & 1u;
                if (!trie[node][bit]) {
                    trie[node][bit] = trie.size();
                    trie.push_back({});
                }
                node = trie[node][bit];
                x >>= 1;
            }
            if (!more) break;
            x = read(data, offset);
        }
        if (!trie[node][2]) trie[node][2] = ++result.used;
        result.words.push_back(2 * trie[node][2] + sign);
    }
    return result;
}

static bool solve(std::string_view input) {
    auto phase = fast(input);
    if (phase != Phase::search) return phase == Phase::sat;
    auto f = normalize(input);
    std::vector<unsigned char> bits(std::max(I{5}, f.used) + 1);
    I d = 5;
    for (;;) {
        U live = ALL, clause = 0;
        for (I x : f.words) {
            if (!x) {
                live &= clause;
                if (!live) break;
                clause = 0;
            } else if (x < masks.size()) {
                clause |= masks[x];
            } else if ((x >> 1) > d) {
                clause |= (x & 1u) ? UP : ALL;
            } else if (bits[x >> 1] != (x & 1u)) {
                clause = ALL;
            }
        }
        if (live & LOW) return true;
        if (live) {
            bits.at(++d) = 0;
        } else {
            while (d > 5 && bits[d]) --d;
            if (d == 5) return false;
            bits[d] = 1;
        }
    }
}
}  // namespace wordsat

int main(int argc, char** argv) try {
    if (argc == 1) {
        const std::string data(std::istreambuf_iterator<char>(std::cin), {});
        if (std::cin.bad()) throw std::runtime_error("input error");
        wordsat::validate(data);
        std::cout << (wordsat::solve(data) ? "SAT" : "UNSAT") << '\n';
    } else if (argc == 2 && std::string_view(argv[1]) == "--batch") {
        std::size_t n;
        while (std::cin >> n) {
            if (std::cin.get() != '\n' ||
                n > static_cast<std::size_t>(std::numeric_limits<std::streamsize>::max()))
                throw std::runtime_error("invalid framing");
            std::string data(n, ' ');
            if (!std::cin.read(data.data(), static_cast<std::streamsize>(n)))
                throw std::runtime_error("short record");
            try {
                wordsat::validate(data);
                auto result = wordsat::solve(data);
                auto direct = wordsat::fast(data) != wordsat::Phase::search;
                std::cout << (result ? "SAT" : "UNSAT") << (direct ? " D\n" : " S\n");
            } catch (const std::invalid_argument&) {
                std::cout << "INVALID\n";
            }
        }
        if (!std::cin.eof()) throw std::runtime_error("invalid framing");
    } else {
        throw std::invalid_argument("usage: word-sat [--batch]");
    }
    return 0;
} catch (const std::invalid_argument& e) {
    std::cerr << e.what() << '\n';
    return 2;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 3;
}
