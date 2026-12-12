// Exact conditional minimum in the quotient by indistinguishable characters.
#include "../word/search.hpp"
#include <utility>

namespace walsh {
using wordsat::I;
using Z = std::int64_t;
using Mask = std::vector<I>;
using Term = std::pair<Mask,Z>;
constexpr I width = 3, rank_cap = 4, slots = I{1} << rank_cap;

struct Report {
    Z modulus = 128;
    I pivots = 0, peak = 0, generated = 0, contexts = 0;
    const char* reason = "projected";
    Z minimum = -1;
    Report stop(const char* why) {
        reason = why;
        return *this;
    }
};

Mask sym(const Mask& x, const Mask& y) {
    Mask out;
    std::set_symmetric_difference(x.begin(), x.end(), y.begin(), y.end(),
                                  std::back_inserter(out));
    return out;
}

Z sign(I bits) {
    Z u = 1;
    while (bits) {
        u = -u;
        bits &= bits - 1;
    }
    return u;
}

Z mod(Z x, Z m) {
    Z r = x % m;
    return r < 0 ? r + m : r;
}

Report project(std::string_view data) {
    Report r;
    auto f = wordsat::normalize(data);
    // Includes room for signed sums of 16 terms and diagnostic counters.
    if (f.words.size() > static_cast<I>(std::numeric_limits<Z>::max() / 1024))
        return r.stop("host-range");
    std::vector<Mask> clauses;
    std::vector<Z> pos(f.used + 1), neg(f.used + 1);
    bool taut = false;
    Mask c;
    for (I lit : f.words) {
        if (!lit) {
            if (!taut) {
                clauses.push_back(c);
                for (I x : c) ++((x & 1u) ? neg : pos)[x >> 1];
            }
            c.clear();
            taut = false;
        } else if (!taut) {
            if (std::find(c.begin(), c.end(), lit) != c.end()) continue;
            if (std::find(c.begin(), c.end(), lit ^ 1u) != c.end()) taut = true;
            else if (c.size() >= width) return r.stop("input-width");
            else c.push_back(lit);
        }
    }
    std::vector<Mask> degrees(clauses.size() + 1);
    for (I v = 1; v <= f.used; ++v) {
        const Z d = pos[v] + neg[v];
        degrees[static_cast<I>(d)].push_back(v);
        while (4 * d >= r.modulus) r.modulus *= 2;
    }
    Mask order, index(f.used + 1);
    for (auto& group : degrees) for (I v : group) {
        index[v] = order.size();
        order.push_back(v);
    }
    std::vector<std::vector<Term>> buckets(f.used);
    Z constant = 0;
    auto add = [&](Mask key, Z value) {
        if (!value) return;
        if (key.empty()) constant += value;
        else {
            const auto v = key.front();
            key.erase(key.begin());
            buckets[v].emplace_back(std::move(key), mod(value, r.modulus));
        }
        ++r.generated;
    };
    for (const Mask& clause : clauses) {
        for (I s = 0; s < (I{1} << clause.size()); ++s) {
            Z coeff = Z{8} >> clause.size();
            Mask mask;
            for (I bit = 0; bit < clause.size(); ++bit) if ((s >> bit) & 1u) {
                const I lit = clause[bit];
                mask.push_back(index[lit >> 1]);
                if (lit & 1u) coeff = -coeff;
            }
            std::sort(mask.begin(),mask.end());
            add(std::move(mask),coeff);
        }
    }
    for (I i = 0; i < f.used; ++i) {
        const I v = order[i];
        std::vector<Term> terms;
        for (auto& t : buckets[i]) {
            auto found = std::find_if(terms.begin(),terms.end(),[&](const Term& u) {
                return u.first == t.first;
            });
            if (found == terms.end()) {
                if (terms.size() == slots) return r.stop("distinct");
                if (t.second) terms.push_back(t);
            } else {
                found->second = mod(found->second + t.second, r.modulus);
                if (!found->second) terms.erase(found);
            }
        }
        buckets[i].clear();
        if (terms.empty()) {
            ++r.pivots;
            continue;
        }
        const Mask& anchor = terms.front().first;
        std::vector<Mask> span(1);
        Mask coords;
        I rank = 0;
        for (auto& t : terms) {
            Mask delta = sym(anchor,t.first);
            auto it = std::find(span.begin(),span.end(),delta);
            if (it == span.end()) {
                if (rank == rank_cap) return r.stop("rank");
                ++rank;
                const I size = span.size();
                coords.push_back(size);
                for (I j = 0; j < size; ++j) span.push_back(sym(span[j],delta));
            } else coords.push_back(static_cast<I>(it - span.begin()));
        }
        const I q = span.size();
        auto it = std::find(span.begin(),span.end(),anchor);
        I phase = it == span.end() ? 0 : static_cast<I>(it - span.begin());
        r.peak = std::max(rank,r.peak);
        r.contexts += q;
        // Independent direct sums rather than the Python butterfly schedule.
        std::array<Z, slots> magnitude{};
        for (I context = 0; context < q; ++context) {
            Z x = 0;
            for (I j = 0; j < terms.size(); ++j)
                x += sign(context & (coords[j] ^ phase)) * terms[j].second;
            x = mod(x + 4*neg[v], r.modulus) - 4*neg[v];
            if (x > 4*pos[v] || x % 4 != 0) throw std::logic_error("sensitivity");
            magnitude[context] = x < 0 ? -x : x;
        }
        for (I j = 0; j < q; ++j) {
            Z sum = 0;
            for (I y = 0; y < q; ++y) sum += sign(j & y)*magnitude[y];
            if (!sum) continue;
            if (span[j].size() > width) return r.stop("output-width");
            if (sum % static_cast<Z>(q) != 0) return r.stop("precision");
            add(span[j], -(sum / static_cast<Z>(q)));
        }
        ++r.pivots;
    }
    if (constant < 0 || constant > 8 * static_cast<Z>(clauses.size()) || constant % 8 != 0)
        throw std::logic_error("bad minimum");
    r.minimum = constant / 8;
    return r;
}

void run(std::string_view bytes, bool batch) {
    wordsat::validate(bytes);
    const Report r = project(bytes);
    bool sat = r.minimum < 0 ? wordsat::continuation(bytes) : r.minimum == 0;
    std::cout << (sat ? "SAT" : "UNSAT") << (batch ? ' ' : '\n');
    auto& out = batch ? std::cout : std::cerr;
    out << r.reason << ' ' << r.minimum << ' ' << r.modulus << ' ' << r.pivots
        << ' ' << r.peak << ' ' << r.generated << ' ' << r.contexts << '\n';
}
}  // namespace walsh

int main(int argc, char** argv) try {
    std::ios_base::sync_with_stdio(false);
    if (argc == 1) {
        const std::string data(std::istreambuf_iterator<char>(std::cin), {});
        if (std::cin.bad()) throw std::runtime_error("input error");
        walsh::run(data,false);
    } else if (argc == 2 && std::string_view(argv[1]) == "--batch") {
        std::streamsize n;
        while (std::cin >> n) {
            if (n < 0 || std::cin.get() != '\n') throw std::runtime_error("invalid framing");
            std::string data(static_cast<std::size_t>(n), ' ');
            if (!std::cin.read(data.data(), n)) throw std::runtime_error("short record");
            try { walsh::run(data,true); }
            catch (const std::invalid_argument&) { std::cout << "INVALID\n"; }
        }
        if (!std::cin.eof()) throw std::runtime_error("bad length");
    } else return 2;
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
