#pragma once
// Iterative counterpart of formal/Search.lean. Exponential in the worst case.
#include "dimacs.hpp"

namespace reference {

// Exact counters for diagnostics. Decimal digits, least significant first.
// They never determine a branch of the decision algorithm.
class Counter {
    std::vector<unsigned char> digits{0};

public:
    void increment() {
        for (auto& digit : digits) {
            if (++digit < 10) return;
            digit = 0;
        }
        digits.push_back(1);
    }

    std::string text() const {
        std::string s;
        s.reserve(digits.size());
        for (auto p = digits.rbegin(); p != digits.rend(); ++p)
            s.push_back(static_cast<char>('0' + *p));
        return s;
    }
};

struct Counts {
    Counter nodes, clauses, literals, flips;

    std::string text() const {
        return nodes.text() + " " + clauses.text() + " " +
               literals.text() + " " + flips.text();
    }
};

// The precondition is a Formula in the format produced by parse().
inline bool solve(const Formula& formula, Counts* counts = nullptr) {
    if (counts) *counts = {};
    std::vector<unsigned char> values(formula.variables, 0);
    std::size_t depth = 0;
    while (true) {
        if (counts) counts->nodes.increment();
        bool pending = false, conflict = false;
        for (const auto& clause : formula.clauses) {
            if (counts) counts->clauses.increment();
            bool unknown = false, satisfied = false;
            for (Literal lit : clause) {
                if (counts) counts->literals.increment();
                auto index = static_cast<std::size_t>((lit < 0 ? -lit : lit) - 1);
                if (index >= depth) {
                    unknown = true;
                } else if (values[index] == (lit > 0)) {
                    satisfied = true;
                    break;
                }
            }
            if (!satisfied) {
                if (!unknown) {
                    conflict = true;
                    break;
                }
                pending = true;
            }
        }

        if (conflict) {
            // Pop exhausted right subtrees. A zero bit marks an untried right child.
            while (depth && values[depth - 1]) --depth;
            if (!depth) return false;
            values[depth - 1] = 1;
            if (counts) counts->flips.increment();
        } else if (!pending) {
            return true;
        } else {
            values[depth++] = 0;
        }
    }
}

}  // namespace reference
