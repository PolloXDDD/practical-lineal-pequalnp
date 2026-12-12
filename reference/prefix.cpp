#include "prefix.hpp"
#include <iostream>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

static std::string read_input() {
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1)
        throw std::runtime_error("cannot set binary input mode");
#endif
    std::string data;
    char buffer[16384];
    do {
        std::cin.read(buffer, sizeof buffer);
        data.append(buffer, static_cast<std::size_t>(std::cin.gcount()));
    } while (std::cin);
    if (std::cin.bad() || !std::cin.eof())
        throw std::runtime_error("error reading input");
    return data;
}

int main(int argc, char** argv) try {
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--counts")) {
        std::cerr << "usage: prefix [--counts] < input.cnf\n";
        return 2;
    }
    const auto formula = reference::parse(read_input());
    reference::Counts counts;
    bool sat = reference::solve(formula, argc == 2 ? &counts : nullptr);
    std::cout << (sat ? "SAT" : "UNSAT");
    if (argc == 2) std::cout << " " << counts.text();
    std::cout << '\n';
    return 0;
} catch (const std::invalid_argument& e) {
    std::cerr << "invalid input: " << e.what() << '\n';
    return 2;
} catch (const std::exception& e) {
    std::cerr << "cannot complete search: " << e.what() << '\n';
    return 3;
}
