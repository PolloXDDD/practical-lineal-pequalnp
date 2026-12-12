#pragma once
// Ordered signed-gate blocks and a strict recognizer for flow.py.
#include "../../reference/dimacs.hpp"
#include <array>
#include <optional>

namespace joint {

using reference::Clause;
using reference::Formula;
using reference::Literal;
using Clauses = std::vector<Clause>;
using Index = std::size_t;

inline Clauses and_block(Literal a, Literal b, Literal z) {
    return {{-z, a}, {-z, b}, {z, -a, -b}};
}

inline Clauses xor_block(Literal a, Literal b, Literal z) {
    return {{a, b, -z}, {-a, -b, -z}, {a, -b, z}, {-a, b, z}};
}

inline bool matches(const Clauses& cs, Index at, const Clauses& block) {
    if (at > cs.size() || cs.size() - at < block.size()) return false;
    for (Index i = 0; i < block.size(); ++i)
        if (cs[i + at] != block[i]) return false;
    return true;
}

inline Literal positive(Literal x) { return x < 0 ? -x : x; }

// Return no value on an unrecognized formula. Callers must use the fallback.
inline std::optional<bool> flow(const Clauses& cs) {
    using Wire = std::pair<Literal, Literal>;
    const auto n = cs.size();
    Index i = 0, m = 0;
    Literal last = 0;
    while (n - i >= 5) {
        const auto a = last + 1;
        if (cs[i] != Clause{a, a + 1}) break;
        if (!matches(cs, i + 1, xor_block(a, a + 1, a + 2))) return {};
        i += 5;
        ++m;
        last += 3;
    }
    if (!m) return {};
    std::vector<Index> sources(m, n), targets(m, n);
    std::vector<unsigned> charges;
    auto incident = [&](Wire w) {
        auto [a, b] = w;
        if (b <= 0 || b % 3 != 2 || static_cast<Index>(b) > 3 * m ||
            (a != b - 1 && a != b + 1)) return false;
        auto& v = (a < b ? sources : targets)[static_cast<Index>(b / 3)];
        if (v != n) return false;
        v = charges.size();
        return true;
    };
    auto gate = [&](bool product, Literal a, Literal b) -> Literal {
        ++last;
        auto block = product ? and_block(a, b, last) : xor_block(a, b, last);
        if (!matches(cs, i, block)) return 0;
        i += block.size();
        return last;
    };
    while (i < n) {
        Wire acc{0, 0};
        while (i < n && cs[i].size() == 2) {
            if (n - i < 25 || cs[i+1].size() != 2 || cs[i+3].size() != 2 ||
                cs[i+4].size() != 2) return {};
            Wire x{cs[i][1], cs[i+3][1]}, y{cs[i+1][1], cs[i+4][1]};
            if ((acc.first ? acc != x : !incident(x)) || !incident(y)) return {};
            auto p = gate(true, x.first, y.first);
            auto q = gate(true, x.second, y.second);
            auto a = gate(false, x.first, x.second);
            auto b = gate(false, y.first, y.second);
            auto r = gate(true, a, b);
            auto u = gate(false, p, q);
            auto v = gate(false, p, r);
            if (!p || !q || !a || !b || !r || !u || !v) return {};
            acc = {u, v};
        }
        if (n - i < 2 || cs[i].size() != 1 || cs[i+1].size() != 1) return {};
        Literal a = cs[i][0], b = cs[i+1][0];
        Wire out{positive(a), positive(b)};
        if (acc.first ? acc != out : !incident(out)) return {};
        if (a < 0 && b < 0) return {};
        charges.push_back(a < 0 ? 1U : b < 0 ? 0U : 2U);
        i += 2;
    }
    std::vector<std::vector<Index>> neighbors(charges.size());
    for (Index e = 0; e < m; ++e) {
        Index u = sources[e], v = targets[e];
        if (u == n || v == n || u == v) return {};
        neighbors[u].push_back(v);
        neighbors[v].push_back(u);
    }
    std::vector<bool> seen(charges.size(), false);
    for (Index root = 0; root < charges.size(); ++root) {
        if (seen[root]) continue;
        seen[root] = true;
        std::vector<Index> stack{root};
        unsigned total = 0;
        while (!stack.empty()) {
            auto u = stack.back();
            stack.pop_back();
            total = (total + charges[u]) % 3;
            for (auto v : neighbors[u]) {
                if (seen[v]) continue;
                stack.push_back(v);
                seen[v] = true;
            }
        }
        if (total) return false;
    }
    return true;
}

}  // namespace joint
