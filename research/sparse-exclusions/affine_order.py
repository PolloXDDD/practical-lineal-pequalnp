"""A DIMACS order pair exhibiting quadratic sparse elimination at width 3."""
from collections import Counter
from itertools import product

from affine_core import solve_affine
from dimacs_core import decide, normalize, print_dimacs
from leaf_core import leaf_core, profile, two_sat_core


def encoding(n, units_first, flipped):
    assert n >= 3
    # Register the same internal IDs in both orders. These clauses are
    # tautologies and contribute no constraints after normalization.
    prefix = [[(v, 0), (v, 1)] for v in range(n + 1)]
    path = [[(0, bits[0]), (i - 1, bits[1]), (i, bits[2])]
            for i in range(2, n + 1)
            for bits in product((0, 1), repeat=3) if sum(bits) % 2]
    units = [[(i, int(flipped and i == n))] for i in range(1, n + 1)]
    clauses = prefix + (units + path if units_first else path + units)
    ids = [str(v + 1).encode() for v in range(n + 1)]
    return print_dimacs(ids, clauses, comments=False), clauses


def check():
    print("n status raw_bytes path_first_xors units_first_xors peak_width")
    for n in (3, 4, 5, 16, 64, 256, 1024):
        for flipped in (False, True):
            readings = []
            for units_first in (False, True):
                raw, clauses = encoding(n, units_first, flipped)
                width, normalized = normalize(raw)
                core, _ = leaf_core(width, normalized)
                assert profile(core) == profile(normalized)
                assert two_sat_core(width, core) is None
                meter = Counter()
                assert solve_affine(core, meter) is (not flipped)
                assert decide(raw) is (not flipped)
                if n <= 5:
                    brute = any(all(any(a[v] != neg for v, neg in c) for c in clauses)
                                for a in product((0, 1), repeat=n+1))
                    assert brute is (not flipped)
                readings.append((meter, len(raw), Counter(map(tuple, clauses))))
            (path, size, clauses), (units, other_size, other_clauses) = readings
            assert (size, clauses) == (other_size, other_clauses)
            assert path["xors"] == n*(n+1)//2 + n//2 - 2
            assert units["xors"] == 3*n - 4
            assert path["max_width"] == units["max_width"] == 3
            print(n, "UNSAT" if flipped else "SAT", size,
                  path["xors"], units["xors"], path["max_width"])


if __name__ == "__main__":
    check()
