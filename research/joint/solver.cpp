// Read strict DIMACS on stdin. --batch uses the reference harness framing.
#include "solver.hpp"
#include <iostream>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

int main(int argc, char** argv) {
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1) return 3;
#endif
    bool batch = false, approximate = false, recognize = true, show = false, recognize_only = false;
    for (int i = 1; i < argc; ++i) {
        std::string_view flag(argv[i]);
        if (flag == "--batch") batch = true;
        else if (flag == "--approximate") approximate = true;
        else if (flag == "--no-flow") recognize = false;
        else if (flag == "--stats") show = true;
        else if (flag == "--flow-only") recognize_only = true;
        else return 2;
    }
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    do {
        std::string data;
        if (batch) {
            std::size_t n;
            if (!(std::cin >> n)) return std::cin.eof() ? 0 : 3;
            if (std::cin.get() != '\n') return 3;
            data.resize(n);
            if (!std::cin.read(data.data(), static_cast<std::streamsize>(n))) return 3;
        } else {
            data.assign(std::istreambuf_iterator<char>(std::cin), {});
            if (std::cin.bad()) return 3;
        }
        try {
            if (recognize_only) {
                auto answer = joint::flow(reference::parse(data).clauses);
                std::cout << (!answer ? "OTHER" : *answer ? "SAT" : "UNSAT") << '\n';
                continue;
            }
            joint::Stats stats;
            auto answer = joint::solve(reference::parse(data), stats, approximate, recognize);
            std::cout << (answer ? "SAT" : "UNSAT");
            if (show) std::cout << ' ' << stats.text();
            std::cout << '\n';
        } catch (const std::invalid_argument& e) {
            if (!batch) {
                std::cerr << e.what() << '\n';
                return 2;
            }
            std::cout << "INVALID\n";
        }
    } while (batch);
}
