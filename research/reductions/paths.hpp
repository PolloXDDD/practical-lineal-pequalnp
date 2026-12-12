#pragma once
// Exact decision by negative reachability from unmatched clauses.
// Build with the repository root on the include path. See README.md.

#include "reference/prefix.hpp"  // DIMACS reader and exact diagnostic counters
#include <algorithm>
#include <cassert>
#include <cstddef>
#include <limits>
#include <numeric>
#include <optional>
#include <utility>
#include <vector>

namespace paths {

using reference::Clause;
using reference::Formula;
using reference::Literal;
using Index = std::size_t;
using Indices = std::vector<Index>;
using Flags = std::vector<unsigned char>;
using Pins = std::vector<signed char>;
using Graph = std::vector<Indices>;
inline constexpr auto absent = std::numeric_limits<Index>::max();

// Parsed names are dense, nonzero and below the signed host bound.
inline Index variable(Literal x) { return static_cast<Index>(x < 0 ? -x : x); }

struct Stats {
    Index roots = 0, contested = 0, components = 0, depth = 0;
    Index resource_sat = 0, resource_unsat = 0, resource_open = 0;
    reference::Counter nodes, branches, forced, binary, walks, walk_literals;
    reference::Counter match_literals, dag_literals, climbs;
};

struct Matching {
    Clause pivot;
    Indices owner;

    explicit Matching(const Formula& f, Stats* stats = nullptr)
        : pivot(f.clauses.size()), owner(f.variables + 1, absent) {
        Index count = 0;
        Indices parent(f.variables + 1, absent), mark(f.variables + 1, absent);
        Clause incoming(f.variables + 1);
        for (Index start = 0; start < f.clauses.size() && count < f.variables; ++start) {
            Indices queue{start};
            Index end = 0;
            for (Index head = 0; head < queue.size() && !end; ++head) {
                const Index c = queue[head];
                for (Literal lit : f.clauses[c]) {
                    if (stats) stats->match_literals.increment();
                    const Index x = variable(lit);
                    if (mark[x] == start) continue;
                    mark[x] = start;
                    parent[x] = c;
                    incoming[x] = lit;
                    if (owner[x] == absent) {
                        end = x;
                        break;
                    }
                    queue.push_back(owner[x]);
                }
            }
            if (end) {
                ++count;
                while (end) {
                    const Index c = parent[end];
                    const Literal old = pivot[c];
                    pivot[c] = incoming[end];
                    owner[end] = c;
                    end = variable(old);
                }
            }
        }
    }
};

inline bool consistent(const Graph& g, const Graph& reverse) {
    // Iterative Kosaraju on a 2-SAT implication graph.
    Flags seen(g.size());
    Indices order;
    for (Index start = 0; start < g.size(); ++start) {
        if (seen[start]) continue;
        seen[start] = 1;
        std::vector<std::pair<Index, Index>> stack{{start, 0}};
        while (!stack.empty()) {
            const auto [x, i] = stack.back();
            if (i == g[x].size()) {
                order.push_back(x);
                stack.pop_back();
            } else {
                const Index y = g[x][i];
                ++stack.back().second;
                if (!seen[y]) {
                    seen[y] = 1;
                    stack.emplace_back(y, 0);
                }
            }
        }
    }
    Indices label(g.size(), absent);
    for (auto it = order.rbegin(); it != order.rend(); ++it) {
        const Index start = *it;
        if (label[start] != absent) continue;
        label[start] = start;
        Indices todo{start};
        while (!todo.empty()) {
            const Index x = todo.back();
            todo.pop_back();
            for (Index y : reverse[x]) {
                if (label[y] == absent) {
                    label[y] = start;
                    todo.push_back(y);
                }
            }
        }
    }
    for (Index i = 0; i < g.size(); i += 2)
        if (label[i] == label[i + 1]) return false;
    return true;
}

class Projection {
    struct Entry {
        Index x;
        bool neg, pos;
    };
    struct Walk {
        std::vector<Entry> entries;
        bool cycle = false;
    };
    struct Query {
        bool ok;
        Indices options;
        Index width;
    };

    Index k;
    Stats* stats;
    Matching match;
    Indices roots;
    Pins pin;
    std::vector<Clause> clauses;
    Flags shared, seen, pos;
    Graph groups;
    // Vertex zero is the current root of the dominator tree.
    Indices dom_parent, jump, depth;

    Index lca(Index x, Index y) {
        if (depth[x] < depth[y]) std::swap(x, y);
        while (depth[x] > depth[y]) {
            x = depth[jump[x]] >= depth[y] ? jump[x] : dom_parent[x];
            if (stats) stats->climbs.increment();
        }
        while (x != y) {
            const auto& up = jump[x] != jump[y] ? jump : dom_parent;
            x = up[x];
            y = up[y];
            if (stats) stats->climbs.increment();
        }
        return x;
    }

    // Discard a positive exit x if every path to it follows a negative edge to x.
    void filter_exits(const Indices& order) {
        for (Index c : order) {
            const Index x = variable(match.pivot[c]);
            if (x) {
                dom_parent[x] = absent;
                pos[x] = 0;
            }
        }
        for (auto it = order.rbegin(); it != order.rend(); ++it) {
            const Index c = *it, u = variable(match.pivot[c]);
            if (u) {
                const Index p = dom_parent[u];
                assert(p != absent);
                depth[u] = 1 + depth[p];
                const Index a = jump[p], b = jump[a];
                jump[u] = depth[p] - depth[a] == depth[a] - depth[b] ? b : p;
                seen[u] = 3;  // finished in topological order
            }
            for (Literal lit : clauses[c]) {
                if (stats) stats->dag_literals.increment();
                const Index x = variable(lit);
                if (lit < 0) {
                    if (seen[x]) {
                        auto& parent = dom_parent[x];
                        parent = parent == absent ? u : lca(parent, u);
                    }
                } else if (seen[x] && x != u && !pos[x]) {
                    if (seen[x] != 3 || lca(x, u) != x) pos[x] = 1;
                }
            }
        }
    }

    Walk walk(Index r, bool exits = false) {
        Walk w;
        Indices touched, order;
        std::vector<std::pair<Index, Index>> stack{{r, 0}};
        while (!stack.empty()) {
            const auto [c, i] = stack.back();
            if (i == clauses[c].size()) {
                if (exits) order.push_back(c);
                if (c != r) seen[variable(match.pivot[c])] = 2;
                stack.pop_back();
                continue;
            }
            if (stats) stats->walk_literals.increment();
            const Literal lit = clauses[c][i];
            const Index x = variable(lit);
            ++stack.back().second;
            if (lit > 0) {
                if (match.owner[x] != c && !pos[x]) {
                    if (!seen[x]) touched.push_back(x);
                    pos[x] = 1;
                }
            } else if (pin[x] <= 0) {
                if (seen[x] == 1) w.cycle = true;
                else if (!seen[x]) {
                    assert(match.owner[x] != absent);
                    if (!pos[x]) touched.push_back(x);
                    seen[x] = 1;
                    stack.emplace_back(match.owner[x], 0);
                }
            }
        }
        if (stats) stats->walks.increment();
        if (exits && !w.cycle &&
            std::any_of(touched.begin(), touched.end(),
                        [&](Index x) { return seen[x] && pos[x]; }))
            filter_exits(order);
        for (Index x : touched) {
            w.entries.push_back({x, seen[x] != 0, pos[x] != 0});
            pos[x] = seen[x] = 0;
        }
        return w;
    }

    void contested() {
        Indices neg_root(k + 1, absent), pos_root(k + 1, absent);
        for (Index r : roots) {
            const auto w = walk(r);
            for (const auto& e : w.entries) {
                const Index x = e.x;
                if ((e.neg && pos_root[x] != absent) ||
                    (e.pos && neg_root[x] != absent)) shared[x] = 1;
                if (e.neg) neg_root[x] = r;
                if (e.pos) pos_root[x] = r;
            }
        }
        if (stats)
            stats->contested = static_cast<Index>(std::count(shared.begin(), shared.end(), 1));
    }

    Indices scope(const Walk& w) const {
        Indices vars;
        for (const auto& e : w.entries)
            if (shared[e.x] && !pin[e.x]) vars.push_back(e.x);
        return vars;
    }

    void group_roots() {
        Indices parent(roots.size()), first(k + 1, absent), size(roots.size(), 1);
        std::iota(parent.begin(), parent.end(), Index{0});
        auto find = [&parent](Index i) {
            while (parent[i] != i) {
                parent[i] = parent[parent[i]];
                i = parent[i];
            }
            return i;
        };
        for (Index i = 0; i < roots.size(); ++i) {
            for (Index x : scope(walk(roots[i]))) {
                if (first[x] == absent) first[x] = i;
                else {
                    Index a = find(i), b = find(first[x]);
                    if (a != b) {
                        if (size[a] > size[b]) std::swap(a, b);
                        parent[a] = b;
                        size[b] += size[a];
                    }
                }
            }
        }
        Graph parts(roots.size());
        for (Index i = 0; i < roots.size(); ++i)
            parts[find(i)].push_back(roots[i]);
        for (auto& part : parts)
            if (!part.empty()) groups.push_back(std::move(part));
        if (stats) stats->components = groups.size();
    }

    Query query(Index r) {
        const auto w = walk(r, true);
        const auto width = scope(w).size();
        if (w.cycle) return {true, {}, width};
        Indices options;
        for (const auto& e : w.entries) {
            const Index x = e.x;
            if (!e.pos || pin[x] < 0) continue;
            if (pin[x] > 0 || !shared[x]) return {true, {}, width};
            options.push_back(x);
        }
        return {false, std::move(options), width};
    }

    bool binary(const Indices& part) {
        if (stats) stats->binary.increment();
        Graph g(2 * (k + 1)), reverse(g.size());
        for (Index r : part) {
            const auto free = scope(walk(r));
            assert(free.size() <= 2);
            for (Index mask = 0; mask < (Index{1} << free.size()); ++mask) {
                Indices forbidden;
                for (Index i = 0; i < free.size(); ++i) {
                    const Index x = free[i], bit = (mask >> i) & 1;
                    pin[x] = bit ? 1 : -1;
                    forbidden.push_back(2 * x + bit);
                }
                const bool ok = query(r).ok;
                for (Index x : free) pin[x] = 0;
                if (!ok) {
                    if (free.empty()) return false;
                    for (Index src : forbidden) {
                        const Index other = (src == forbidden.front())
                                            ? forbidden.back() : forbidden.front();
                        const Index dst = other ^ 1;
                        g[src].push_back(dst);
                        reverse[dst].push_back(src);
                    }
                }
            }
        }
        return consistent(g, reverse);
    }

    // Try to match disjoint positive rows subject to binary exclusions.
    std::optional<bool> resources(const Indices& part) {
        if (part.size() < 2) return {};
        Flags owned(k + 1);
        Graph choices;
        std::vector<std::pair<Index, Index>> edges;
        for (Index r : part) {
            auto q = query(r);
            if (q.ok) {
                if (q.width != 2) return {};
                const auto free = scope(walk(r));
                const Index x = free[0], y = free[1];
                for (Index mask = 1; mask < 4; ++mask) {
                    pin[x] = (mask & 1) != 0;
                    pin[y] = (mask & 2) != 0;
                    const bool valid = query(r).ok;
                    pin[x] = pin[y] = 0;
                    if (valid == (mask == 3)) return {};
                }
                edges.emplace_back(std::min(x, y), std::max(x, y));
            } else {
                if (q.options.empty() ||
                    std::any_of(q.options.begin(), q.options.end(),
                                [&](Index x) { return owned[x]; }))
                    return {};
                const auto free = scope(walk(r));
                for (Index x : free) pin[x] = 1;
                const auto w = walk(r, true);
                assert(!w.cycle);
                Index guaranteed = 0;
                for (const auto& e : w.entries)
                    if (e.pos && pin[e.x] > 0) ++guaranteed;
                for (Index x : free) pin[x] = 0;
                if (guaranteed != q.options.size()) return {};
                for (Index x : q.options) owned[x] = 1;
                choices.push_back(std::move(q.options));
            }
        }
        if (choices.empty() || edges.empty()) return {};

        auto cover = [&](const Indices& labels, Index count) {
            if (count < choices.size()) return false;
            Formula f{count, {}};
            for (const auto& row : choices) {
                f.clauses.emplace_back();
                for (Index x : row)
                    f.clauses.back().push_back(static_cast<Literal>(labels[x]));
            }
            const Matching assignment(f, stats);
            return std::none_of(assignment.pivot.begin(), assignment.pivot.end(),
                                [](Literal x) { return !x; });
        };

        Graph g(k + 1);
        std::sort(edges.begin(), edges.end());
        edges.erase(std::unique(edges.begin(), edges.end()), edges.end());
        for (const auto& [x, y] : edges) {
            if (owned[x] && owned[y]) {
                g[x].push_back(y);
                g[y].push_back(x);
            }
        }

        // At most one representative per connected component is sufficient.
        Indices labels(k + 1);
        Index count = 0;
        for (Index x = 1; x <= k; ++x) {
            if (!owned[x] || labels[x]) continue;
            labels[x] = ++count;
            Indices todo{x};
            while (!todo.empty()) {
                const Index u = todo.back();
                todo.pop_back();
                for (Index y : g[u]) {
                    if (!labels[y]) {
                        labels[y] = count;
                        todo.push_back(y);
                    }
                }
            }
        }
        if (cover(labels, count)) {
            if (stats) ++stats->resource_sat;
            return true;
        }

        // At most one per clique is necessary. Greedily partition into cliques.
        std::fill(labels.begin(), labels.end(), 0);
        Indices hits(k + 1);
        count = 0;
        for (Index x = 1; x <= k; ++x) {
            if (!owned[x] || labels[x]) continue;
            labels[x] = ++count;
            Index size = 1;
            for (Index y : g[x]) hits[y] = 1;
            for (Index y : g[x]) {
                if (!labels[y] && hits[y] == size) {
                    labels[y] = count;
                    ++size;
                    for (Index z : g[y]) ++hits[z];
                }
            }
        }
        if (!cover(labels, count)) {
            if (stats) ++stats->resource_unsat;
            return false;
        }
        if (stats) ++stats->resource_open;
        return {};
    }

    bool component(const Indices& part) {
        std::vector<std::pair<Index, bool>> trail;
        auto success = [&]() {
            for (auto step : trail) pin[step.first] = 0;
            return true;
        };
        Index chosen = 0;
        while (true) {
            if (stats) {
                stats->nodes.increment();
                stats->depth = std::max(stats->depth, trail.size());
            }
            Indices best;
            bool supported = true;
            Index max_width = 0;
            for (Index r : part) {
                auto q = query(r);
                max_width = std::max(max_width, q.width);
                if (!q.ok && (supported || q.options.size() < best.size())) {
                    supported = false;
                    best = std::move(q.options);
                    if (best.empty()) break;
                }
            }
            if (supported) return success();
            if (!best.empty() && chosen < part.size()) {
                const bool branch = best.size() > 1;
                if (branch && max_width <= 2) {
                    if (binary(part)) return success();
                } else {
                    const Index x = best.front();
                    pin[x] = 1;
                    trail.emplace_back(x, branch);
                    ++chosen;
                    if (stats) (branch ? stats->branches : stats->forced).increment();
                    continue;
                }
            }
            bool retry = false;
            while (!trail.empty()) {
                const auto [x, second] = trail.back();
                trail.pop_back();
                if (pin[x] > 0) --chosen;
                pin[x] = 0;
                if (second) {
                    pin[x] = -1;
                    trail.emplace_back(x, false);
                    retry = true;
                    break;
                }
            }
            if (!retry) return false;
        }
    }

public:
    explicit Projection(const Formula& f, Stats* diagnostics = nullptr)
        : k(f.variables), stats(diagnostics), match(f, diagnostics), pin(k + 1),
          clauses(f.clauses), shared(k + 1), seen(k + 1), pos(k + 1),
          dom_parent(k + 1), jump(k + 1), depth(k + 1) {
        for (Index c = 0; c < clauses.size(); ++c) {
            if (!match.pivot[c]) roots.push_back(c);
            for (auto& lit : clauses[c]) {
                const Index owner = match.owner[variable(lit)];
                if (owner != absent && match.pivot[owner] < 0) lit = -lit;
            }
        }
        if (stats) stats->roots = roots.size();
        contested();
        group_roots();
    }

    bool decide() {
        for (const auto& part : groups) {
            const auto answer = resources(part);
            if (!(answer.has_value() ? *answer : component(part))) return false;
        }
        return true;
    }
};

inline bool solve(const Formula& f) { return Projection(f).decide(); }

}  // namespace paths
