#include "paths.hpp"
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <string>
#include <string_view>

static void run(std::string_view input, bool stats) {
    paths::Stats s;
    paths::Projection solver(reference::parse(input), stats ? &s : nullptr);
    const bool sat = solver.decide();
    if (!stats) {
        std::cout << (sat ? "SAT\n" : "UNSAT\n");
        return;
    }
    std::cout << "{\"sat\":" << (sat ? "true" : "false")
              << ",\"roots\":" << s.roots << ",\"contested\":" << s.contested
              << ",\"components\":" << s.components << ",\"nodes\":" << s.nodes.text()
              << ",\"branches\":" << s.branches.text() << ",\"forced\":" << s.forced.text()
              << ",\"binary\":" << s.binary.text() << ",\"walks\":" << s.walks.text()
              << ",\"walk_literals\":" << s.walk_literals.text() << ",\"depth\":" << s.depth
              << ",\"resource_sat\":" << s.resource_sat
              << ",\"resource_unsat\":" << s.resource_unsat
              << ",\"resource_open\":" << s.resource_open
              << ",\"match_literals\":" << s.match_literals.text()
              << ",\"dag_literals\":" << s.dag_literals.text()
              << ",\"climbs\":" << s.climbs.text() << "}\n";
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    try {
        std::string_view mode = argc == 2 ? argv[1] : "";
        if (argc > 2 || (argc == 2 && mode != "--batch" && mode != "--stats"))
            throw std::invalid_argument("usage: paths [--stats | --batch]");
        if (mode == "--batch") {
            std::streamsize n;
            while (std::cin >> n) {
                if (n < 0 || std::cin.get() != '\n')
                    throw std::invalid_argument("bad frame");
                std::string input(static_cast<std::size_t>(n), '\0');
                if (!std::cin.read(input.data(), n))
                    throw std::invalid_argument("short frame");
                run(input, true);
            }
            if (!std::cin.eof()) throw std::invalid_argument("bad length");
        } else {
            const std::string input(std::istreambuf_iterator<char>(std::cin), {});
            if (std::cin.bad()) throw std::runtime_error("input failure");
            run(input, mode == "--stats");
        }
        if (!std::cout) throw std::runtime_error("output failure");
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
