// Test adapter. Read a decimal byte count, LF, then exactly that many bytes.
// Report the entire parse result and the five fields from the counted run.
#include "prefix.hpp"
#include <iostream>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

int main() {
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1) return 3;
#endif
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::size_t n;
    reference::Counts counts;
    while (std::cin >> n) {
        if (std::cin.get() != '\n') return 3;
        std::string bytes(n, '\0');
        if (!std::cin.read(bytes.data(), static_cast<std::streamsize>(n))) return 3;
        try {
            auto f = reference::parse(bytes);
            bool answer = reference::solve(f, &counts);
            if (reference::solve(f) != answer) return 4;
            std::cout << f.variables;
            for (const auto& c : f.clauses) {
                for (auto lit : c) std::cout << ' ' << lit;
                std::cout << " 0";
            }
            std::cout << (answer ? "\tSAT " : "\tUNSAT ") << counts.text() << '\n';
        } catch (const std::invalid_argument&) {
            std::cout << "INVALID\n";
        }
    }
    return std::cin.eof() ? 0 : 3;
}
