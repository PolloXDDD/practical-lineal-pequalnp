#pragma once
// Counterpart of labels.py, storing the implication arcs explicitly.
#include "blocks.hpp"
#include <numeric>

namespace joint {

using Permutation = std::array<unsigned, 4>;
struct Relation {
    Index x, y;
    Permutation pi;
};

inline std::optional<std::vector<unsigned>> choose(Index n, const std::vector<Relation>& rel) {
    const Permutation id{0, 1, 2, 3};
    std::vector<Index> root(n);
    std::iota(root.begin(), root.end(), Index{0});
    std::vector<Permutation> maps(n, id);
    std::vector<unsigned> allowed(n, 14);  // bit positions 1, 2 and 3
    for (const auto& [x, y, pi] : rel) {
        auto a = root[x], b = root[y];
        if (pi[1] == pi[2] && pi[2] == pi[3]) {
            allowed[b] &= 1U << maps[y][pi[1]];
        } else if (pi[1] && pi[2] && pi[3]) {
            Permutation transform{};
            for (unsigned j = 1; j <= 3; ++j)
                transform[maps[x][j]] = maps[y][pi[j]];
            unsigned mask = 0;
            for (unsigned j = 1; j <= 3; ++j)
                if ((allowed[a] & (1U << j)) && (a != b || transform[j] == j))
                    mask |= 1U << transform[j];
            allowed[b] &= mask;
            if (a != b)
                for (Index k = 0; k < n; ++k)
                    if (root[k] == a) {
                        root[k] = b;
                        for (auto& t : maps[k]) t = transform[t];
                    }
        }
        if (!allowed[b]) return {};
    }

    struct Arc { unsigned a; Index y; unsigned b; };
    std::vector<std::vector<Arc>> arcs(n);
    for (const auto& [x, y, pi] : rel) {
        for (unsigned k = 1; k <= 3; ++k) {
            if (pi[k]) continue;
            unsigned a = maps[x][k], b = maps[y][*std::max_element(pi.begin(), pi.end())];
            arcs[root[x]].push_back({a, root[y], b});
            arcs[root[y]].push_back({b, root[x], a});
        }
    }
    std::vector<unsigned> values(n);
    for (Index v = 0; v < n; ++v) {
        if (root[v] != v || values[v]) continue;
        for (unsigned t = 1; t <= 3; ++t) {
            if (!(allowed[v] & (1U << t))) continue;
            auto trial = values;
            trial[v] = t;
            std::vector<Index> stack{v};
            bool consistent = true;
            while (!stack.empty() && consistent) {
                auto x = stack.back();
                stack.pop_back();
                for (const auto& [a, y, b] : arcs[x]) {
                    if (trial[x] == a) continue;
                    if ((trial[y] && trial[y] != b) || !(allowed[y] & (1U << b))) {
                        consistent = false;
                        break;
                    }
                    if (!trial[y]) {
                        trial[y] = b;
                        stack.push_back(y);
                    }
                }
            }
            if (consistent) {
                values.swap(trial);
                break;
            }
        }
        if (!values[v]) return {};
    }
    std::vector<unsigned> result(n);
    for (Index i = 0; i < n; ++i)
        for (unsigned j = 1; j <= 3; ++j)
            if (maps[i][j] == values[root[i]]) result[i] = j;
    return result;
}

}  // namespace joint
