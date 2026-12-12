// Paired implementation of solver.py. Build and run instructions in README.md.
#include "../../reference/dimacs.hpp"
#include <cassert>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <optional>
#include <tuple>

namespace eliminate {
using Lit = reference::Literal;
using Clause = reference::Clause;
using Formula = reference::Formula;
using Index = std::size_t;
using Marks = std::vector<unsigned char>;
using Indices = std::vector<Index>;
using Graph = std::vector<Clause>;
using Count = std::uint64_t;

Index var(Lit p) { return static_cast<Index>(p < 0 ? -p : p); }
Index slot(Lit p) { return 2 * var(p) - (p < 0); }

void tick(Count& c) {
    if (c != std::numeric_limits<Count>::max()) ++c;
}

struct Stats {
    Index guards = 0, depth = 0;
    bool matching = false;
    Count nodes = 0, trials = 0, replays = 0, tests = 0, merges = 0, splits = 0;

    void report(bool sat) const {
        std::cout << std::boolalpha << "{\"depth\": " << depth << ", \"guards\": " << guards
                  << ", \"matching\": " << matching << ", \"merges\": " << merges
                  << ", \"nodes\": " << nodes << ", \"replays\": " << replays << ", \"sat\": " << sat
                  << ", \"splits\": " << splits << ", \"tests\": " << tests
                  << ", \"trials\": " << trials << "}\n";
    }
};

Formula normalize(const Formula& input) {
    Formula out{input.variables, {}};
    Indices seen(2 * input.variables + 1);
    Index i = 0;
    for (const auto& c : input.clauses) {
        ++i;
        Clause row;
        bool taut = false;
        for (Lit p : c) {
            if (seen[slot(-p)] == i) {
                taut = true;
                break;
            }
            if (seen[slot(p)] != i) {
                seen[slot(p)] = i;
                row.push_back(p);
            }
        }
        if (!taut) out.clauses.push_back(std::move(row));
    }
    return out;
}

Marks binary_interior(const Formula& f) {
    std::vector<Indices> by_var(f.variables + 1);
    for (Index i = 0; i < f.clauses.size(); ++i)
        for (Lit p : f.clauses[i]) by_var[var(p)].push_back(i);
    Indices used(f.clauses.size());
    Marks inside(f.variables + 1);
    for (Index x = 1; x < by_var.size(); ++x) {
        if (std::all_of(by_var[x].begin(), by_var[x].end(), [&](Index i) { return used[i] < 2; })) {
            inside[x] = 1;
            for (Index i : by_var[x]) ++used[i];
        }
    }
    return inside;
}

bool exclusion(const Clause& c) {
    return c.size() == 2 && c[0] < 0 && c[1] < 0;
}

std::pair<Marks, Indices> matching_interior(const Formula& f) {
    Index k = f.variables;
    Indices pos(k + 1), color(k + 1), mark(k + 1);
    std::vector<Indices> graph(k + 1);
    for (const auto& c : f.clauses) {
        for (Lit p : c) if (p > 0) ++pos[var(p)];
        if (exclusion(c)) {
            graph[var(c[0])].push_back(var(c[1]));
            graph[var(c[1])].push_back(var(c[0]));
        }
    }
    Marks allowed(k + 1);
    for (Index x = 1; x <= k; ++x) allowed[x] = pos[x] <= 1;
    for (Index start = 1; start <= k; ++start) {
        if (color[start] || !allowed[start]) continue;
        color[start] = start;
        Indices group{start};
        Index edges = 0;
        for (Index i = 0; i < group.size(); ++i) {
            Index x = group[i];
            for (Index y : graph[x]) {
                if (!allowed[y] || mark[y] == x) continue;
                mark[y] = x;
                ++edges;
                if (!color[y]) {
                    color[y] = start;
                    group.push_back(y);
                }
            }
        }
        if (edges / group.size() != group.size() - 1 || edges % group.size())
            for (Index x : group) allowed[x] = 0;
    }
    for (const auto& c : f.clauses) {
        if (exclusion(c)) continue;
        Clause row;
        for (Lit p : c) if (allowed[var(p)]) row.push_back(p);
        if (row.size() >= 2 && *std::min_element(row.begin(), row.end()) < 0)
            for (Lit p : row) allowed[var(p)] = 0;
    }
    return {std::move(allowed), std::move(color)};
}

bool match(const std::vector<Indices>& demands, Index colors) {
    Index nil = demands.size();
    Indices assigned(nil), owner(colors + 1, nil), parent(colors + 1), stamp(colors + 1, nil);
    for (Index start = 0; start < nil; ++start) {
        Indices queue{start};
        Index end = 0;
        for (Index i = 0; i < queue.size() && !end; ++i) {
            Index d = queue[i];
            for (Index color : demands[d]) {
                if (stamp[color] == start) continue;
                stamp[color] = start;
                parent[color] = d;
                if (owner[color] == nil) {
                    end = color;
                    break;
                }
                queue.push_back(owner[color]);
            }
        }
        if (!end) return false;
        while (end) {
            Index d = parent[end];
            owner[end] = d;
            std::swap(assigned[d], end);
        }
    }
    return true;
}

// The callback returns the next adjacent literal, or zero at the end.
template<class Next>
std::optional<Clause> two_sat(Index k, const Clause& vars, Next next) {
    Marks seen(2 * k + 1);
    Clause finish;
    std::vector<std::pair<Lit, Index>> stack;
    for (Lit x : vars) for (Lit p : {-x, x}) {
        if (seen[slot(p)]) continue;
        seen[slot(p)] = 1;
        stack.emplace_back(p, 0);
        while (!stack.empty()) {
            auto& [v, i] = stack.back();
            Lit q = next(v, i);
            if (!q) {
                finish.push_back(v);
                stack.pop_back();
            } else if (!seen[slot(q)]) {
                seen[slot(q)] = 1;
                stack.emplace_back(q, 0);
            }
        }
    }
    Indices comp(seen.size());
    Index i = 0;
    Clause todo;
    while (!finish.empty()) {
        Lit p = finish.back();
        finish.pop_back();
        ++i;
        if (comp[slot(p)]) continue;
        comp[slot(p)] = i;
        todo.push_back(p);
        while (!todo.empty()) {
            Lit v = -todo.back();
            todo.pop_back();
            Index cursor = 0;
            while (Lit q = next(v, cursor)) {
                if (comp[slot(-q)]) continue;
                comp[slot(-q)] = i;
                todo.push_back(-q);
            }
        }
    }
    Clause pins;
    for (Lit x : vars) {
        if (comp[slot(x)] == comp[slot(-x)]) return std::nullopt;
        pins.push_back(comp[slot(x)] > comp[slot(-x)] ? x : -x);
    }
    return pins;
}

struct Row { Clause guard, inside; };
enum class Kind { sat, unsat, split, swap };
struct Step { Kind kind; Lit a = 0, b = 0; };
using History = std::vector<std::pair<Lit, Lit>>;

void exchange(Clause& high, Lit a, Lit b) {
    auto i = std::find(high.begin(), high.end(), a);
    auto j = std::find(high.begin(), high.end(), b);
    assert(i != high.end() && j != high.end());
    *i = -b;
    *j = -a;
}

struct Projection {
    Index k, limit;
    Indices colors;
    Clause guards, interior, path;
    std::vector<Row> rows;
    Stats stats;

    Projection(const Formula& input, bool matching, bool replay) : k(input.variables), limit(1 + k) {
        Formula f = normalize(input);
        Marks inside = binary_interior(f);
        if (matching) {
            auto [other, labels] = matching_interior(f);
            if (std::count(other.begin(), other.end(), 1) > std::count(inside.begin(), inside.end(), 1)) {
                inside = std::move(other);
                colors = std::move(labels);
            }
        }
        for (Index x = 1; x <= k; ++x)
            (inside[x] ? interior : guards).push_back(static_cast<Lit>(x));
        for (const auto& c : f.clauses) {
            Row row;
            for (Lit p : c) (inside[var(p)] ? row.inside : row.guard).push_back(p);
            if (colors.empty()) assert(row.inside.size() <= 2);
            rows.push_back(std::move(row));
            limit += c.size();
        }
        if (replay) limit = 0;
        stats.guards = guards.size();
        stats.matching = !colors.empty();
    }

    bool feasible(const Clause& pins, Lit p = 0, Lit q = 0) {
        tick(stats.tests);
        Marks assigned(2 * k + 1);
        for (Lit x : path) assigned[slot(x)] = 1;
        for (Lit x : pins) assigned[slot(x)] = 1;
        assigned[slot(p)] = assigned[slot(q)] = 1;
        auto active = [&](const Clause& c) {
            return std::all_of(c.begin(), c.end(), [&](Lit x) { return assigned[slot(-x)]; });
        };
        if (colors.empty()) {
            Graph edges(assigned.size());
            for (const auto& [guard, row] : rows) if (active(guard)) {
                if (row.empty()) return false;
                edges[slot(-row.front())].push_back(row.back());
                if (row.size() == 2) edges[slot(-row.back())].push_back(row.front());
            }
            return two_sat(k, interior, [&](Lit v, Index& i) -> Lit {
                auto& list = edges[slot(v)];
                return i == list.size() ? 0 : list[i++];
            }).has_value();
        }
        Marks bans(k + 1);
        std::vector<const Clause*> requests;
        for (const auto& [guard, row] : rows) if (active(guard)) {
            if (row.empty()) return false;
            if (row[0] > 0) requests.push_back(&row);
            else if (row.size() == 1) bans[var(row[0])] = 1;
        }
        std::vector<Indices> demands;
        for (auto row : requests) {
            demands.emplace_back();
            for (Lit x : *row) if (!bans[var(x)]) demands.back().push_back(colors[var(x)]);
        }
        return match(demands, k);
    }

    Step trial(const Clause& free, const Clause& ids, const Clause& high) {
        tick(stats.trials);
        Marks top(2 * k + 1);
        for (Lit b : high) top[slot(b)] = 1;
        Clause forced, rest, neutral;
        for (Lit x : free) {
            if (ids[var(x)]) rest.push_back(top[slot(ids[var(x)])] ? x : -x);
            else neutral.push_back(x);
        }
        while (true) {
            if (!feasible(forced)) return {Kind::unsat};
            Clause todo;
            for (Lit p : rest) {
                if (feasible(forced, p)) todo.push_back(p);
                else forced.push_back(-p);
            }
            if (todo.size() == rest.size()) break;
            rest = std::move(todo);
        }
        auto binary = two_sat(k, neutral, [&](Lit p, Index& i) -> Lit {
            while (i < 2 * neutral.size()) {
                Lit q = neutral[i / 2];
                if (i % 2 == 0) q = -q;
                ++i;
                if (p != q && !feasible(forced, p, p == -q ? 0 : -q)) return q;
            }
            return 0;
        });
        if (!binary) return {Kind::unsat};
        Clause picked(k + 1), bad;
        for (Lit p : forced) picked[var(p)] = p;
        for (Lit p : rest) picked[var(p)] = p;
        for (Lit p : *binary) picked[var(p)] = p;
        for (Lit x : free) bad.push_back(picked[var(x)]);
        if (feasible(bad)) return {Kind::sat};
        for (Index i = bad.size(); i > 0; --i) {
            Clause test = bad;
            test.erase(test.begin() + static_cast<Lit>(i - 1));
            if (!feasible(test)) bad = std::move(test);
        }
        Clause positive, half;
        for (Lit p : bad) {
            Lit b = p > 0 ? ids[var(p)] : -ids[var(p)];
            if (top[slot(b)]) positive.push_back(b);
            if (!b) half.push_back(static_cast<Lit>(var(p)));
        }
        if (positive.empty()) {
            assert(half.size() >= 3);
            return {Kind::split, half[0]};
        }
        assert(positive.size() > 1 || !half.empty());
        return {Kind::swap, positive[0], positive.size() > 1 ? positive[1] : positive[0]};
    }

    Clause cycle(const Clause& start, const Clause& free, const Clause& ids, const History* history) {
        Marks live(2 * k + 1);
        Clause vertices;
        for (Lit b : start) for (Lit v : {b, -b}) {
            live[slot(v)] = 1;
            vertices.push_back(v);
        }
        while (!vertices.empty()) {
            Clause parent(live.size());
            auto record = [&](Lit a, Lit b) {
                if (live[slot(a)] && live[slot(-b)]) parent[slot(-b)] = a;
                if (live[slot(b)] && live[slot(-a)]) parent[slot(-a)] = b;
            };
            if (history) {
                for (auto [a, b] : *history) record(a, b);
            } else {
                tick(stats.replays);
                Clause high = start;
                for (Index i = 0; i < 2 * high.size(); ++i) for (Index j = 0; j < high.size(); ++j) {
                    auto [kind, a, b] = trial(free, ids, high);
                    assert(kind == Kind::swap);
                    record(a, b);
                    exchange(high, a, b);
                }
            }
            Clause remain;
            for (Lit v : vertices) if (parent[slot(v)]) remain.push_back(v);
            if (remain.size() == vertices.size()) {
                Lit v = remain[0];
                while (live[slot(v)]) {
                    live[slot(v)] = 0;
                    v = parent[slot(v)];
                }
                Clause found{v};
                while (parent[slot(found.back())] != v)
                    found.push_back(parent[slot(found.back())]);
                return found;
            }
            for (Lit v : vertices) live[slot(v)] = parent[slot(v)] != 0;
            vertices = std::move(remain);
        }
        return {};
    }

    Step phase() {
        Marks pinned(k + 1);
        for (Lit p : path) pinned[var(p)] = 1;
        Clause free, ids(k + 1);
        for (Lit x : guards) if (!pinned[var(x)]) {
            free.push_back(x);
            ids[var(x)] = x;
        }
        while (true) {
            Clause start;
            for (Lit x : free) if (var(ids[var(x)]) == var(x)) start.push_back(-x);
            Clause high = start;
            if (high.empty()) return trial(free, ids, high);
            History history;
            Clause found;
            for (Index i = 0; i < 2 * high.size() && found.empty(); ++i) {
                for (Index j = 0; j < high.size(); ++j) {
                    Step step = trial(free, ids, high);
                    if (step.kind != Kind::swap) return step;
                    exchange(high, step.a, step.b);
                    if (history.size() < limit) {
                        history.emplace_back(step.a, step.b);
                        Index h = history.size();
                        if (!(h & (h - 1))) {
                            found = cycle(start, free, ids, &history);
                            if (!found.empty()) break;
                        }
                    }
                }
            }
            if (found.empty()) found = cycle(start, free, ids, nullptr);
            assert(!found.empty());
            tick(stats.merges);
            Marks member(2 * k + 1);
            for (Lit v : found) member[slot(v)] = 1;
            Lit rep = found[0];
            for (Lit v : found) if (member[slot(-v)]) rep = 0;
            for (Lit x : free) {
                if (member[slot(ids[var(x)])]) ids[var(x)] = rep;
                else if (member[slot(-ids[var(x)])]) ids[var(x)] = -rep;
            }
        }
    }

    bool decide() {
        while (true) {
            tick(stats.nodes);
            stats.depth = std::max(stats.depth, path.size());
            Step step = phase();
            if (step.kind == Kind::sat) {
                path.clear();
                return true;
            }
            if (step.kind == Kind::split) {
                tick(stats.splits);
                path.push_back(-step.a);
                continue;
            }
            assert(step.kind == Kind::unsat);
            while (!path.empty() && path.back() > 0) path.pop_back();
            if (path.empty()) return false;
            path.back() = -path.back();
        }
    }
};

} // namespace eliminate

int main(int argc, char** argv) {
    bool matching = true, replay = false, stats = false, batch = false;
    for (int i = 1; i < argc; ++i) {
        std::string_view arg = argv[i];
        if (arg == "--no-matching") matching = false;
        else if (arg == "--replay") replay = true;
        else if (arg == "--stats") stats = true;
        else if (arg == "--batch") batch = true;
        else return 2;
    }
    auto run = [&](const std::string& data) {
        eliminate::Projection instance(reference::parse(data), matching, replay);
        bool sat = instance.decide();
        if (stats) instance.stats.report(sat);
        else std::cout << (sat ? "SAT\n" : "UNSAT\n");
    };
    try {
        if (batch) {
            // Test harness only. Valid inputs are ASCII, hence the delimiter.
            std::string data;
            while (std::getline(std::cin, data, static_cast<char>(255))) run(data);
        } else {
            run(std::string(std::istreambuf_iterator<char>(std::cin), {}));
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 2;
    }
}
