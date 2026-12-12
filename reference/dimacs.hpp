#pragma once
// Strict ASCII profile from MODEL.md. Names are strings of decimal digits.
#include <algorithm>
#include <cstddef>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace reference {

using Literal = std::ptrdiff_t;
using Clause = std::vector<Literal>;

struct Formula {
    std::size_t variables = 0;
    std::vector<Clause> clauses;
};

namespace detail {

// Root is at index 0. For each parent, the sibling chain contains at most
// ten distinct digits. Use indices so that vector growth invalidates no links.
class Names {
    struct Node {
        char digit = '\0';
        std::size_t sibling = 0, child = 0;
        Literal identifier = 0;
    };
    std::vector<Node> nodes{Node{}};
    Literal count_ = 0;

public:
    Literal intern(std::string_view digits) {
        std::size_t parent = 0;
        for (char digit : digits) {
            auto child = nodes[parent].child;
            while (child && nodes[child].digit != digit)
                child = nodes[child].sibling;
            if (!child) {
                child = nodes.size();
                nodes.push_back(Node{digit, nodes[parent].child});
                nodes[parent].child = child;
            }
            parent = child;
        }
        if (!nodes[parent].identifier) nodes[parent].identifier = ++count_;
        return nodes[parent].identifier;
    }

    std::size_t count() const { return static_cast<std::size_t>(count_); }
};

inline bool decimal(std::string_view s) {
    return !s.empty() && std::all_of(s.begin(), s.end(), [](char c) {
        return '0' <= c && c <= '9';
    });
}

inline std::string_view number(std::string_view s) {
    if (!decimal(s))
        throw std::invalid_argument("expected nonnegative decimal header field");
    while (s.size() > 1 && s.front() == '0') s.remove_prefix(1);
    return s;
}

inline std::string_view take_word(std::string_view& line) {
    constexpr std::string_view space = " \t\v\f\r";
    auto start = line.find_first_not_of(space);
    if (start == std::string_view::npos) {
        line = {};
        return {};
    }
    line.remove_prefix(start);
    auto token = line.substr(0, line.find_first_of(space));
    line.remove_prefix(token.size());
    return token;
}

}  // namespace detail

// Each literal is ±(first-occurrence index + 1).
inline Formula parse(std::string_view data) {
    if (data.size() > static_cast<std::size_t>(std::numeric_limits<Literal>::max()))
        throw std::length_error("input exceeds host index range");
    for (char c : data)
        if (static_cast<unsigned char>(c) > 127)
            throw std::invalid_argument("expected ASCII input");

    Formula result;
    detail::Names names;
    std::string_view bound, expected;
    Clause clause;
    while (!data.empty()) {
        auto line = data.substr(0, data.find('\n'));
        data.remove_prefix(line.size());
        if (!data.empty()) data.remove_prefix(1);
        auto word = detail::take_word(line);
        if (word.empty() || word.front() == 'c') continue;
        if (bound.empty()) {
            if (word != "p" || detail::take_word(line) != "cnf")
                throw std::invalid_argument("expected p cnf V M");
            bound = detail::number(detail::take_word(line));
            expected = detail::number(detail::take_word(line));
            if (!detail::take_word(line).empty())
                throw std::invalid_argument("extra header fields");
            continue;
        }
        for (; !word.empty(); word = detail::take_word(line)) {
            if (word == "0") {
                result.clauses.push_back(std::move(clause));
                clause.clear();
                continue;
            }
            bool negative = word.front() == '-';
            if (negative) word.remove_prefix(1);
            if (!detail::decimal(word) || word.front() == '0')
                throw std::invalid_argument("invalid literal");
            if (word.size() > bound.size() || (word.size() == bound.size() && word > bound))
                throw std::invalid_argument("variable exceeds declared bound");
            Literal identifier = names.intern(word);
            clause.push_back(negative ? -identifier : identifier);
        }
    }
    if (bound.empty()) throw std::invalid_argument("missing header");
    if (!clause.empty() || std::to_string(result.clauses.size()) != expected)
        throw std::invalid_argument("unterminated clause or incorrect clause count");
    result.variables = names.count();
    return result;
}

}  // namespace reference
