// Independent implementation for the promised input family in README.md.
// This is a test adapter. Only program.py's abstract instructions are counted.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <string_view>

static std::uint64_t cell(std::string_view file, std::size_t index) {
    std::uint64_t x = 0;
    const auto start = index * 8;
    for (unsigned lane = 0; lane < 8; ++lane) {
        const auto b = (lane < file.size() - start)
            ? static_cast<unsigned char>(file[start + lane]) : 0xffu;
        x |= static_cast<std::uint64_t>(b) << (8 * lane);
    }
    return x;
}

static bool promised(std::string_view file) {
    if (file.size() < 17) throw std::invalid_argument("outside promise");
    const auto last = file.size() - 1;
    auto i = last >> 3;
    const auto shift = (7 - (last & 7)) << 3;
    auto x = cell(file, i) << shift;
    std::uint64_t seen = 0;
    for (;;) {
        const auto bits = x & (x >> 4) & UINT64_C(0x0202020202020202);
        if (bits & seen) return true;
        seen |= bits;
        if (--i == 0) return (seen & (seen - 1)) != 0;
        x = cell(file, i);
    }
}

int main() {
    // Framing is for tests. Each record starts with its byte count and LF.
    std::size_t n;
    while (std::cin >> n) {
        if (std::cin.get() != '\n') return 2;
        std::string data(n, ' ');
        if (!std::cin.read(data.data(), static_cast<std::streamsize>(n))) return 2;
        std::cout << (promised(data) ? "SAT\n" : "UNSAT\n");
    }
    return std::cin.eof() ? 0 : 2;
}
