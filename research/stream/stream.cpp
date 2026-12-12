// AVX-512F + AVX-512BW host counterpart of stream.ram. Valid inputs only.
#include "../../reference/prefix.hpp"
#include <immintrin.h>

#include <cstdint>
#include <iostream>
#include <iterator>
#include <string>
#include <string_view>

namespace {
using Word = std::uint64_t;

struct Group {
    __m512i carry{}, full{}, core{};

    void process(__m512i stop, __m512i restricted, __m512i hit) {
        const auto diff = _mm512_sub_epi64(_mm512_sub_epi64(stop, hit), carry);
        carry = _mm512_maskz_srli_epi64(0xff, diff, 63);
        full = _mm512_or_si512(full, _mm512_and_si512(stop, diff));
        core = _mm512_or_si512(core, _mm512_and_si512(restricted, diff));
    }
};

struct Result {
    bool answer;
    std::uint32_t full, core;  // Lane diagnostics for the batch comparison only.
};

__m512i broadcast(Word x) {
    // Every such x fits in 63 bits.
    return _mm512_set1_epi64(static_cast<long long>(x));
}

Result run(std::string_view data) {
    constexpr Word low = (Word{1} << 63) - 1;
    Word hidden = 0, other = 0;
    Group g[4];
    for (std::size_t pos = 0; pos < data.size() - 1; pos += 62) {
        const auto left = data.size() - pos;
        const auto x = left >= 64 ? _mm512_loadu_si512(data.data() + pos)
            : _mm512_maskz_loadu_epi8((Word{1} << left) - 1, data.data() + pos);
        auto equal = [x](char c) -> Word {
            return _mm512_cmpeq_epi8_mask(x, _mm512_set1_epi8(c));
        };
        auto at_least = [x](char c) -> Word {
            return _mm512_cmpge_epu8_mask(x, _mm512_set1_epi8(c));
        };
        const Word begin = at_least('c') & low, end = equal('\n') & low;
        const Word skip = end - begin - hidden;
        hidden = skip > low;
        const Word digits = at_least('0');
        const Word marked = digits & (low - 1) & ~(begin | skip | (digits << 1));
        const Word stops = marked & equal('0'), lits = marked ^ stops;
        const Word neg = lits & (equal('-') << 1);
        const Word single = lits & ~(digits >> 1);
        const Word a = equal('1') & single, b = equal('2') & single;
        const Word c = equal('3') & single, d = equal('4') & single;
        const Word rest = lits ^ a ^ b ^ c ^ d;
        const Word outside = rest ^ (equal('5') & single);
        const Word diff = stops - outside - other;
        other = diff > low;
        const auto stop = broadcast(stops), restricted = broadcast(diff & stops);
        auto hit = broadcast(neg);
        hit = _mm512_mask_xor_epi64(hit, 0xaa, hit, broadcast(a));
        hit = _mm512_mask_xor_epi64(hit, 0xcc, hit, broadcast(b));
        hit = _mm512_mask_xor_epi64(hit, 0xf0, hit, broadcast(c));
        g[0].process(stop, restricted, hit);
        hit = _mm512_xor_si512(hit, broadcast(d));
        g[1].process(stop, restricted, hit);
        hit = _mm512_xor_si512(hit, broadcast(rest));
        g[2].process(stop, restricted, hit);
        hit = _mm512_xor_si512(hit, broadcast(d));
        g[3].process(stop, restricted, hit);
    }

    // Collect all 64 diagnostic bits, even on routes where stream.ram
    // returns after checking fewer groups.
    std::uint32_t full = 0, core = 0;
    for (unsigned i = 0; i < 4; ++i) {
        const auto zero = _mm512_setzero_si512();
        full |= std::uint32_t{_mm512_cmpeq_epi64_mask(g[i].full, zero)} << (8*i);
        core |= std::uint32_t{_mm512_cmpeq_epi64_mask(g[i].core, zero)} << (8*i);
    }
    if (full) return {true, full, core};
    if (!core) return {false, full, core};
    return {reference::solve(reference::parse(data)), full, core};
}
}  // namespace

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    if (argc == 1) {
        const std::string data(std::istreambuf_iterator<char>(std::cin), {});
        if (data.size() < 9) return 2;
        std::cout << (run(data).answer ? "SAT\n" : "UNSAT\n");
    } else if (argc == 2 && std::string_view(argv[1]) == "--batch") {
        std::streamsize n = 0;
        while (std::cin >> n) {
            if (n < 9 || std::cin.get() != '\n') return 2;
            std::string data(static_cast<std::size_t>(n), '\0');
            if (!std::cin.read(data.data(), n)) return 2;
            const auto r = run(data);
            std::cout << r.answer << ' ' << r.full << ' ' << r.core << '\n';
        }
    } else {
        return 2;
    }
}
