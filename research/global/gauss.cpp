// Binary quadratic sums on compressed DIMACS names. C++20, no solver libraries.
#include "../../reference/dimacs.hpp"

#include <bit>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <map>
#include <set>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

namespace gauss {

using reference::Clause;
using reference::Formula;
using reference::Literal;
using Index = std::size_t;
using Word = std::uint64_t;

Index name(Literal x) { return static_cast<Index>(x < 0 ? -x : x); }

struct Gate { Literal a, b, z; };
struct System {
    std::vector<std::pair<Clause, bool>> rows;
    std::vector<Gate> gates;
    std::vector<Clause> rest;
};

Clause pair(Literal a, Literal b) {
    return name(a) < name(b) ? Clause{a, b} : Clause{b, a};
}

System extract(const Formula& f) {
    System s;
    std::set<Clause> clauses;
    for (const auto& raw : f.clauses) {
        std::set<Literal> literals(raw.begin(), raw.end());
        if (std::any_of(literals.begin(), literals.end(),
                        [&](Literal x){ return literals.contains(-x); })) continue;
        Clause c(literals.begin(), literals.end());
        std::sort(c.begin(), c.end(), [](Literal a, Literal b){ return name(a) < name(b); });
        clauses.insert(std::move(c));
    }
    std::map<std::pair<Clause, bool>, std::vector<Clause>> families;
    for (const auto& c : clauses) {
        if (c.size() > 3) continue;
        Clause names;
        bool parity = false;
        for (Literal x : c) {
            names.push_back(x < 0 ? -x : x);
            parity ^= x < 0;
        }
        families[{names, parity}].push_back(c);
    }
    for (const auto& [key, group] : families) {
        const auto& [names, parity] = key;
        if (names.empty() || group.size() == (Index(1) << (names.size() - 1))) {
            s.rows.emplace_back(names, !parity);
            for (const auto& c : group) clauses.erase(c);
        }
    }
    // Iterate over a stable copy. Only complete triples consume binaries.
    std::vector<Clause> candidates;
    for (const auto& c : clauses) if (c.size() == 3) candidates.push_back(c);
    for (const auto& c : candidates) {
        for (Index i = 0; i < 3; ++i) {
            Literal z = c[i], a = -c[i == 0 ? 1 : 0], b = -c[i == 2 ? 1 : 2];
            auto left = pair(a, -z), right = pair(b, -z);
            if (clauses.contains(left) && clauses.contains(right)) {
                s.gates.push_back({a, b, z});
                clauses.erase(c);
                clauses.erase(left);
                clauses.erase(right);
                break;
            }
        }
    }
    s.rest.assign(clauses.begin(), clauses.end());
    return s;
}

// The default-constructed vector is a sentinel for a missing pivot.
// All other vectors can store indices 0 through high inclusive.
class Bits {
    std::vector<Word> data;
public:
    Bits() = default;
    explicit Bits(Index high) : data(high / 64 + 1) {}
    bool missing() const { return data.empty(); }
    bool test(Index i) const { return (data[i / 64] >> (i % 64)) & 1U; }
    void flip(Index i) { data[i / 64] ^= Word(1) << (i % 64); }
    void clear() { std::fill(data.begin(), data.end(), 0); }
    Bits& operator^=(const Bits& v) {
        for (Index j = 0; j < data.size(); ++j) data[j] ^= v.data[j];
        return *this;
    }
    Index high() const {  // Returns zero for either constant.
        for (Index j = data.size(); j > 0; --j)
            if (Word w = data[j - 1])
                return 64 * (j - 1) + 63 - static_cast<Index>(std::countl_zero(w));
        return 0;
    }
    bool any() const {
        return std::any_of(data.begin(), data.end(), [](Word w){return w != 0;});
    }
    bool dot(const Bits& v) const {
        Word w = 0;
        for (Index j = 0; j < data.size(); ++j) w ^= data[j] & v.data[j];
        return (std::popcount(w) & 1) != 0;
    }
    template <typename F> void each(F visit) const {
        for (Index j = 0; j < data.size(); ++j) {
            for (Word w = data[j]; w; w &= w - 1)
                visit(64 * j + static_cast<Index>(std::countr_zero(w)));
        }
    }
    bool advance(Index n, Index start = 0) {
        for (Index j = start; j < start + n; ++j) {
            flip(j);
            if (test(j)) return true;
        }
        return false;
    }
};

struct Space {
    Index k, free;
    std::vector<Bits> pivots;
    explicit Space(Index names) : k(names), free(names), pivots(names + 1) {}
    bool insert(Bits row) {
        while (Index i = row.high()) {
            if (pivots[i].missing()) {
                pivots[i] = std::move(row);
                --free;
                return true;
            }
            row ^= pivots[i];
        }
        return !row.test(0);
    }
    std::vector<Bits> forms() const {
        std::vector<Bits> out(k + 1, Bits(free));
        Index j = 0;
        for (Index i = 1; i <= k; ++i) {
            if (pivots[i].missing()) out[i].flip(++j);
            else pivots[i].each([&](Index t){
                if (!t) out[i].flip(0);
                else if (t < i) out[i] ^= out[t];
            });
        }
        return out;
    }
};

std::vector<Bits> masks(const System& s, Index k) {
    const Index g = s.gates.size();
    std::vector<Bits> rows(k + 1), tags(k + 1), basis;
    auto push = [&](Bits row, Bits tag) {
        while (Index i = row.high()) {
            if (rows[i].missing()) {
                rows[i] = std::move(row);
                tags[i] = std::move(tag);
                return;
            }
            row ^= rows[i];
            tag ^= tags[i];
        }
        if (tag.any()) basis.push_back(std::move(tag));
    };
    auto singleton = [&](Literal x) {
        Bits row(k);
        row.flip(name(x));
        return row;
    };
    for (const auto& [names, rhs] : s.rows) {
        Bits row(k);
        for (Literal x : names) row.flip(name(x));
        push(std::move(row), Bits(g));
    }
    for (const auto& gate : s.gates) {
        push(singleton(gate.a), Bits(g));
        push(singleton(gate.b), Bits(g));
    }
    for (const auto& c : s.rest)
        for (Literal x : c) push(singleton(x), Bits(g));
    for (Index i = 0; i < g; ++i) {
        Bits tag(g);
        tag.flip(i);
        push(singleton(s.gates[i].z), std::move(tag));
    }
    return basis;
}

// Keep positive and negative powers of two separately. Vectors grow only
// with the bit length of the sum. No limit on the number of terms.
class Sum {
    using Natural = std::vector<unsigned char>;
    Natural positive, negative;
public:
    void add(bool minus, Index power) {
        auto& n = minus ? negative : positive;
        while (power < n.size() && n[power]) n[power++] = 0;
        if (power >= n.size()) n.resize(power + 1);
        n[power] = 1;
    }

    std::string divide(Index shift) const {
        Natural bits(positive);
        bool borrow = false;
        for (Index i = 0; i < bits.size(); ++i) {
            int digit = bits[i] - static_cast<int>(i < negative.size() && negative[i])
                         - static_cast<int>(borrow);
            borrow = digit < 0;
            bits[i] = static_cast<unsigned char>(borrow ? digit + 2 : digit);
            if (i < shift && bits[i]) throw std::logic_error("nonintegral count");
        }
        if (borrow || negative.size() > bits.size()) throw std::logic_error("negative count");
        std::string hex;
        for (Index j = shift; j < bits.size(); j += 4) {
            unsigned digit = 0;
            for (Index i = 0; i < 4 && j + i < bits.size(); ++i)
                digit |= static_cast<unsigned>(bits[j+i]) << i;
            hex += "0123456789abcdef"[digit];
        }
        while (!hex.empty() && hex.back() == '0') hex.pop_back();
        std::reverse(hex.begin(), hex.end());
        return hex.empty() ? "0x0" : "0x" + hex;
    }
};

struct Quadratic {
    Index d;
    Bits linear;
    std::vector<Bits> rows;
    explicit Quadratic(Index free) : d(free), linear(free), rows(free + 1, Bits(free)) {}

    void product(const Bits& a, const Bits& b) {
        a.each([&](Index i){
            b.each([&](Index j){
                if (i == j || !i || !j) linear.flip(std::max(i,j));
                else rows[std::max(i,j)].flip(std::min(i,j));
            });
        });
    }

    void evaluate(Sum& total, bool minus) {
        Index exponent = d;
        for (Index i = d; i; --i) {
            Index j = rows[i].high();
            if (!j) {
                if (linear.test(i)) return;
                continue;
            }
            // q = x_i*x_j + x_i*a + x_j*b + rest. Replace by a*b + rest.
            Bits a(rows[i]), b(rows[j]);
            a.flip(j);
            if (linear.test(i)) { a.flip(0); linear.flip(i); }
            if (linear.test(j)) { b.flip(0); linear.flip(j); }
            for (Index h = j + 1; h < i; ++h) {
                if (rows[h].test(j)) { b.flip(h); rows[h].flip(j); }
            }
            rows[i].clear();
            rows[j].clear();
            product(a,b);
            --exponent;
        }
        total.add(minus != linear.test(0), exponent);
    }
};

void sum_masks(const Space& space, const System& s, const std::vector<Bits>& basis,
               Sum& total, bool minus) {
    total.add(minus, space.free);  // zero mask
    if (basis.empty()) return;
    auto forms = space.forms();
    auto literal = [&](Literal lit){
        Bits out(forms[name(lit)]);
        if (lit < 0) out.flip(0);
        return out;
    };
    Bits selected(basis.size());
    while (selected.advance(basis.size())) {
        Bits mask(s.gates.size());
        selected.each([&](Index j){ mask ^= basis[j]; });
        Quadratic q(space.free);
        mask.each([&](Index j){
            const auto& gate = s.gates[j];
            q.linear ^= literal(gate.z);
            q.product(literal(gate.a), literal(gate.b));
        });
        q.evaluate(total, minus);
    }
}

std::string direct(const Space& space, const System& s) {
    Sum total;
    auto forms = space.forms();
    Bits t(space.free);
    t.flip(0);
    auto value = [&](Literal x){ return forms[name(x)].dot(t) != (x < 0); };
    do {
        bool ok = true;
        for (const auto& [a,b,z] : s.gates) {
            if (value(z) != (value(a) && value(b))) { ok = false; break; }
        }
        if (ok) {
            for (const auto& c : s.rest)
                if (std::none_of(c.begin(), c.end(), value)) { ok = false; break; }
        }
        if (ok) total.add(false, 0);
    } while (t.advance(space.free, 1));
    return total.divide(0);
}

struct Result {
    Index rows, gates, residual, free, dimension;
    std::string method, models;
    void print(bool stats) const {
        std::cout << (models == "0x0" ? "UNSAT" : "SAT");
        if (stats) std::cout << ' ' << rows << ' ' << gates << ' ' << residual << ' '
                             << free << ' ' << dimension << ' ' << method << ' ' << models;
        std::cout << '\n';
    }
};

Result count(const Formula& f) {
    auto s = extract(f);
    Index k = f.variables, p = s.rows.size(), g = s.gates.size(), c = s.rest.size();
    Space base(k);
    for (const auto& [names, rhs] : s.rows) {
        Bits row(k);
        for (Literal x : names) row.flip(name(x));
        if (rhs) row.flip(0);
        if (!base.insert(std::move(row))) return {p, g, c, 0, 0, "conflict", "0x0"};
    }
    auto basis = masks(s,k);
    Index h = basis.size();
    std::map<Clause, std::vector<Index>> by_support;
    for (Index i = 0; i < c; ++i) {
        Clause names;
        for (Literal x : s.rest[i]) names.push_back(x < 0 ? -x : x);
        by_support[names].push_back(i);
    }
    std::vector<std::vector<Index>> groups;
    Index budget = h;
    for (auto& [names, group] : by_support) {
        budget += static_cast<Index>(std::bit_width(group.size()));
        groups.push_back(std::move(group));
    }
    if (base.free < budget) return {p, g, c, base.free, h, "direct", direct(base,s)};
    Sum total;
    std::vector<Index> choice(groups.size(), 0);
    while (true) {
        Space space(base);
        bool minus = false, ok = true;
        for (Index i = 0; ok && i < groups.size(); ++i) {
            if (!choice[i]) continue;
            minus = !minus;
            for (Literal lit : s.rest[groups[i][choice[i]-1]]) {
                Bits row(k);
                row.flip(name(lit));
                if (lit < 0) row.flip(0);
                if (!space.insert(std::move(row))) { ok = false; break; }
            }
        }
        if (ok) sum_masks(space, s, basis, total, minus);
        Index j = 0;
        while (j < groups.size() && ++choice[j] > groups[j].size()) choice[j++] = 0;
        if (j == groups.size()) break;
    }
    return {p, g, c, base.free, h, "gauss", total.divide(g)};
}

}  // namespace gauss

int main(int argc, char** argv) {
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1) return 3;
#endif
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    const bool batch = argc == 2 && std::string_view(argv[1]) == "--batch";
    const bool stats = argc == 2 && std::string_view(argv[1]) == "--stats";
    if (argc != 1 && !batch && !stats) return 2;
    if (batch) {
        std::size_t n;
        while (std::cin >> n) {
            if (std::cin.get() != '\n') return 3;
            std::string bytes(n, '\0');
            if (!std::cin.read(bytes.data(), static_cast<std::streamsize>(n))) return 3;
            try {
                gauss::count(reference::parse(bytes)).print(true);
            } catch (const std::invalid_argument&) { std::cout << "INVALID\n"; }
        }
        return std::cin.eof() ? 0 : 3;
    }
    try {
        std::string bytes(std::istreambuf_iterator<char>(std::cin), {});
        gauss::count(reference::parse(bytes)).print(stats);
    } catch (const std::invalid_argument& exc) {
        std::cerr << "invalid input: " << exc.what() << '\n';
        return 2;
    }
}
