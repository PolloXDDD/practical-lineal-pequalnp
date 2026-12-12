#pragma once
// Exact SAT by affine consequences and covers, with potentially dense rows.
// This version stores sorted index lists, not bounded-precision bit masks.
#include "labels.hpp"
#include <cassert>
#include <iterator>
#include <map>

namespace joint {

using Row = std::vector<Index>;
using Gate = std::array<Row, 3>;
using Gates = std::vector<Gate>;
using Plane = std::array<Row, 2>;
using Packing = std::vector<Plane>;
using Basis = std::vector<Row>;
inline const Row one{0}, zero{};

inline Row operator^(const Row& a, const Row& b) {
    Row r;
    r.reserve(a.size() + b.size());
    std::set_symmetric_difference(a.begin(), a.end(), b.begin(), b.end(), std::back_inserter(r));
    return r;
}

inline Row lit(Literal x) {
    auto v = static_cast<Index>(positive(x));
    return x < 0 ? Row{0, v} : Row{v};
}

struct Counter {
    // Digits in reverse order, used for diagnostics alone.
    std::string digits = "0";
    void increment() {
        for (auto& d : digits) {
            if (d < '9') { ++d; return; }
            d = '0';
        }
        digits.push_back('1');
    }
    std::string text() const { return {digits.rbegin(), digits.rend()}; }
};

struct Stats {
    bool recognized = false;
    Index products = 0, single = 0, pair = 0, packing = 0;
    Counter cover_nodes, tight_checks;
    Index dimension = 0;
    Counter cells;

    std::string text() const {
        return std::to_string(recognized) + " " + std::to_string(products) + " " +
               std::to_string(single) + " " + std::to_string(pair) + " " +
               std::to_string(packing) + " " + cover_nodes.text() + " " +
               tight_checks.text() + " " + std::to_string(dimension) + " " + cells.text();
    }
};

class Space {
    Basis rows;
    std::vector<Index> trail;

    void reduce(Row& row) const {
        while (!row.empty() && !rows[row.back()].empty())
            row = row ^ rows[row.back()];
    }

public:
    explicit Space(Index n) : rows(n + 1) {}

    bool contains(Row row) const { reduce(row); return row.empty(); }

    bool add(Row row) {
        reduce(row);
        if (row.empty()) return false;
        auto i = row.back();
        trail.push_back(i);
        rows[i] = std::move(row);
        return true;
    }

    void pop() {
        rows[trail.back()].clear();
        trail.pop_back();
    }

    Row direction(Row row) const {
        Row free;
        while (!row.empty()) {
            reduce(row);
            if (row.empty() || !row.back()) break;
            free.push_back(row.back());
            row.pop_back();
        }
        std::reverse(free.begin(), free.end());
        return free;
    }

    std::optional<bool> truth(Row row) const {
        reduce(row);
        if (row.empty()) return false;
        if (row == one) return true;
        return {};
    }

    std::optional<Row> affine(const Row& u, const Row& v) const {
        if (auto a = truth(u)) return *a ? v : zero;
        if (auto b = truth(v)) return *b ? u : zero;
        if (auto c = truth(u ^ v)) return *c ? zero : u;
        return {};
    }
};

inline std::pair<Space, Gates> compile_system(const Formula& f) {
    Index k = f.variables, upper = k;
    const auto& cs = f.clauses;
    for (const auto& clause : cs)
        if (clause.size() > 2) upper += clause.size() - 2;
    Space space(upper);
    Gates gates;
    Index i = 0;
    while (i < cs.size()) {
        const auto& c = cs[i];
        if (c.size() == 3 && matches(cs, i, xor_block(c[0], c[1], -c[2]))) {
            space.add(lit(c[0]) ^ lit(c[1]) ^ lit(-c[2]));
            i += 4;
            continue;
        }
        if (c.size() == 2 && i + 1 < cs.size() && cs[i+1].size() == 2 &&
            matches(cs, i, and_block(c[1], cs[i+1][1], -c[0]))) {
            gates.push_back({lit(c[1]), lit(cs[i+1][1]), lit(-c[0])});
            i += 3;
            continue;
        }
        ++i;
        if (c.empty()) space.add(one);
        else if (c.size() == 1) space.add(lit(-c[0]));
        else {
            Row tail = lit(-c.front());
            for (Index j = 1; j + 1 < c.size(); ++j) {
                ++k;
                gates.push_back({tail, lit(-c[j]), Row{k}});
                tail = Row{k};
            }
            gates.push_back({tail, lit(-c.back()), zero});
        }
    }
    return {std::move(space), std::move(gates)};
}

inline Gate lines(const Row& u, const Row& v) { return {u, v, u ^ v}; }

// The two products have independent inputs on the same plane.
// Expand (a u + b v + c)(d u + e v + f) with u^2=u and v^2=v.
inline Row cancel(const Space& space, const Gate& first, const Gate& second) {
    const auto& [u, v, z] = first;
    const auto& [s, t, w] = second;
    auto coordinates = [&](const Row& x) -> std::array<bool, 3> {
        if (auto c = space.truth(x ^ u)) return {true, false, *c};
        if (auto c = space.truth(x ^ v)) return {false, true, *c};
        return {true, true, space.truth(x ^ u ^ v).value()};
    };
    auto [a, b, c] = coordinates(s);
    auto [d, e, f] = coordinates(t);
    assert((a & e) ^ (b & d));
    Row out = z ^ w;
    if ((a & d) ^ (a & f) ^ (c & d)) out = out ^ u;
    if ((b & e) ^ (b & f) ^ (c & e)) out = out ^ v;
    if (c && f) out = out ^ one;
    return out;
}

inline bool saturate(Space& space, const Gates& gates, Stats& stats) {
    while (!space.contains(one)) {
        std::map<Gate, const Gate*> seen;
        bool changed = false;
        for (const auto& g : gates) {
            const auto& [u, v, z] = g;
            if (auto a = space.affine(u, v)) {
                if (!space.add(z ^ *a)) continue;
                ++stats.single;
            } else {
                auto key = lines(space.direction(u), space.direction(v));
                std::sort(key.begin(), key.end());
                auto [it, fresh] = seen.emplace(std::move(key), &g);
                if (fresh || !space.add(cancel(space, *it->second, g))) continue;
                ++stats.pair;
            }
            changed = true;
            break;
        }
        if (!changed) return true;
    }
    return false;
}

inline Packing packing(Space space, const Gates& gates) {
    Packing packed;
    for (const auto& [u, v, z] : gates)
        if (!space.affine(u, v)) {
            packed.push_back({u, v});
            space.add(u);
            space.add(v);
        }
    return packed;
}

inline std::optional<Basis> tight_cover(const Space& space, const Gates& gates,
                                        const Packing& packed) {
    auto full = space;
    for (const auto& [u, v] : packed) {
        full.add(u);
        full.add(v);
    }
    std::vector<Basis> inside(gates.size());
    for (Index j = 0; j < gates.size(); ++j) {
        const auto& [u, v, z] = gates[j];
        if (!space.affine(u, v))
            for (const auto& row : lines(u, v))
                if (full.truth(row)) inside[j].push_back(row);
    }

    std::vector<Relation> rel;
    for (Index i = 0; i < packed.size(); ++i) {
        auto others = space;
        for (Index k = 0; k < packed.size(); ++k)
            if (i != k)
                for (const auto& row : packed[k]) others.add(row);
        auto reps = lines(packed[i][0], packed[i][1]);
        auto index = [&](const Row& row) -> unsigned {
            if (others.truth(row)) return 0;
            for (unsigned t = 1; t <= 3; ++t)
                if (others.truth(row ^ reps[t - 1])) return t;
            throw std::logic_error("packed-span projection failed");
        };
        for (Index j = 0; j < gates.size(); ++j) {
            if (inside[j].empty()) continue;
            auto a = index(inside[j][0]);
            if (inside[j].size() == 1) {
                if (a) rel.push_back({packed.size() + j, i, {0, a, a, a}});
            } else {
                auto b = index(inside[j][1]);
                if (a || b) rel.push_back({packed.size() + j, i, {0, a, b, a ^ b}});
            }
        }
    }
    auto labels = choose(packed.size() + gates.size(), rel);
    if (!labels) return {};
    Basis basis;
    for (Index i = 0; i < packed.size(); ++i)
        basis.push_back(lines(packed[i][0], packed[i][1])[labels->at(i) - 1]);
    return basis;
}

inline Basis cover(Space work, const Gates& gates, Stats& stats, bool approximate) {
    auto root = packing(work, gates);
    stats.packing = root.size();
    Basis fallback;
    for (const auto& block : root)
        fallback.insert(fallback.end(), block.begin(), block.end());
    if (approximate) return fallback;

    std::vector<std::pair<Gate, unsigned>> stack;
    auto finish = [&](const Basis& tail) {
        Basis result;
        for (const auto& [choices, index] : stack) result.push_back(choices[index]);
        result.insert(result.end(), tail.begin(), tail.end());
        return result;
    };
    for (Index limit = root.size(); limit < fallback.size(); ++limit) {
        while (true) {
            stats.cover_nodes.increment();
            auto packed = stack.empty() ? root : packing(work, gates);
            Index lower = stack.size() + packed.size();
            if (!packed.size()) return finish({});
            if (lower == limit) {
                stats.tight_checks.increment();
                if (auto tail = tight_cover(work, gates, packed)) return finish(*tail);
            } else if (lower < limit) {
                stack.emplace_back(lines(packed[0][0], packed[0][1]), 0U);
                work.add(stack.back().first[0]);
                continue;
            }
            while (!stack.empty()) {
                work.pop();
                auto& [choices, j] = stack.back();
                if (j < 2) {
                    work.add(choices[++j]);
                    break;
                }
                stack.pop_back();
            }
            if (stack.empty()) break;
        }
    }
    return fallback;
}

inline bool solve(const Formula& f, Stats& stats, bool approximate = false, bool recognize = true) {
    stats = {};
    if (recognize)
        if (auto answer = flow(f.clauses)) {
            stats.recognized = true;
            return *answer;
        }
    auto [space, gates] = compile_system(f);
    stats.products = gates.size();
    if (!saturate(space, gates, stats)) return false;
    auto basis = cover(space, gates, stats, approximate);
    stats.dimension = basis.size();
    std::vector<bool> bits(basis.size(), false);
    while (true) {
        stats.cells.increment();
        auto current = space;
        for (Index j = 0; j < bits.size(); ++j)
            current.add(bits[j] ? basis[j] ^ one : basis[j]);
        bool consistent = true;
        for (const auto& [u, v, z] : gates) {
            current.add(z ^ current.affine(u, v).value());
            if (current.contains(one)) {
                consistent = false;
                break;
            }
        }
        if (consistent) return true;
        auto i = bits.size();
        while (i && bits[i-1]) bits[--i] = false;
        if (!i) return false;
        bits[i-1] = true;
    }
}

}  // namespace joint
