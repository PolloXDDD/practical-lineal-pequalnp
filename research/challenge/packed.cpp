// Test adapter for the promise described in README.md. Input framing and
// construction of resident cells are separate from the abstract machine.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

static std::uint64_t word(std::string_view x, std::size_t index) {
    const auto first = index * 8;
    if (first + 8 > x.size()) throw std::out_of_range("incomplete word");
    std::uint64_t result = 0;
    for (unsigned j = 0; j < 8; ++j) {
        const auto byte = static_cast<unsigned char>(x[first + j]);
        result |= static_cast<std::uint64_t>(byte) << (8 * j);
    }
    return result;
}

static bool promised(std::string_view x) {
    if (x.size() < 19) throw std::invalid_argument("outside the promise");
    const auto odd = x.size() % 2;
    const auto first = odd ? UINT64_C(0x203120310a322031) : UINT64_C(0x3120310a32203131);
    const auto pattern = odd ? UINT64_C(0x2031203120312031) : UINT64_C(0x3120312031203120);
    const auto stop = x.size() - 7;
    const auto last = (stop - 1) / 8;
    const auto mask = UINT64_MAX >> (8 * (7 - (stop - 1) % 8));
    for (auto i = last; i > 0; --i) {
        const auto diff = word(x, i) ^ (i == 1 ? first : pattern);
        if (i == last ? (diff & mask) != 0 : diff != 0) return true;
    }
    return false;
}

int main() {
    std::size_t n;
    while (std::cin >> n) {
        if (std::cin.get() != '\n') return 2;
        std::string data(n, ' ');
        if (!std::cin.read(data.data(), static_cast<std::streamsize>(n))) return 2;
        std::cout << (promised(data) ? "SAT\n" : "UNSAT\n");
    }
    return std::cin.eof() ? 0 : 2;
}
