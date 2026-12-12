"""Reproduce the finite tests in flow.md. Run from the repository root."""
from hashlib import sha256
from itertools import product

from reference.dimacs import parse
from .cnf import Builder, and_block, xor_block
from .flow import encode, flow_labels, graph, POWERS
from .recognize import decide_flow, recover


def test_blocks() -> None:
    count = 0
    for a, b, z in product((-3, -2, -1, 1, 2, 3), repeat=3):
        formulas = [Builder(3, fn(a, b, z)) for fn in (and_block, xor_block)]
        for values in product(range(2), repeat=3):
            x, y, out = (values[abs(t) - 1] ^ (t < 0) for t in (a, b, z))
            for g, expected in zip(formulas, ((x & y) == out, (x ^ y) == out)):
                assert g.accepts([0, *values]) == expected
                count += 1
    print("signed gate truth-table cases", count)


def check_small() -> None:
    tests = [
        (2, [(0, 1)]),
        (2, [(0, 1), (1, 0)]),
        (3, [(0, 1), (2, 1)]),
        (3, [(0, 1), (1, 2), (2, 0)]),
        (4, [(0, 1), (2, 3)]),
        (4, [(0, 1), (2, 1), (0, 2), (1, 3)]),
    ]
    formulas = yes = full = primary = 0
    for n, edges in tests:
        for charges in product(range(3), repeat=n):
            m = len(edges)
            g = encode(edges, list(charges))
            assert g.nvars == 17 * m - 7 * n
            assert len(g.clauses) == 55 * m - 23 * n
            assert sum(map(len, g.clauses)) == 152 * m - 67 * n
            f = parse(g.dimacs())
            assert recover(f.clauses) == (edges, list(charges))
            labels = flow_labels(edges, list(charges))
            if labels is not None:
                bits = [b for exp in labels for b in POWERS[exp]]
                assert g.accepts(g.extend(bits))
            satisfiable = False
            for pairs in product(range(4), repeat=m):
                bits = [b for j in pairs for b in (*POWERS, (0, 0))[j]]
                balances = [0] * n
                for (u, v), j in zip(edges, pairs):
                    balances[u] += j
                    balances[v] -= j
                expected = 3 not in pairs and tuple(b % 3 for b in balances) == charges
                assert g.accepts(g.extend(bits)) == expected
                satisfiable |= expected
                primary += 1
            if g.nvars <= 14:
                explicit = False
                for bits in product(range(2), repeat=g.nvars):
                    explicit |= g.accepts([0, *bits])
                    full += 1
                assert explicit == satisfiable
            assert satisfiable == (labels is not None) == decide_flow(f.clauses)
            formulas += 1
            yes += satisfiable
    print("small formulas", formulas, "sat", yes, "unsat", formulas - yes)
    print("all primary assignments", primary, "all-wire assignments", full)


def test_recognition() -> None:
    g = encode([(0, 1), (1, 2)], [0, 1, 1])
    clauses = parse(g.dimacs()).clauses

    def exhaustive() -> bool:
        return any(Builder(g.nvars, clauses).accepts([0, *bits])
                   for bits in product(range(2), repeat=g.nvars))

    total = matches = 0
    for i in range(len(clauses)):
        for j in range(len(clauses[i])):
            old = clauses[i][j]
            for literal in range(-g.nvars, g.nvars + 1):
                if not literal or literal == old:
                    continue
                clauses[i][j] = literal
                total += 1
                result = decide_flow(clauses)
                if result is not None:
                    matches += 1
                    assert result == exhaustive()
            clauses[i][j] = old
        assert recover(clauses[:i]) is None
    print("mutations", total, "recognized and exhaustively checked", matches)


def trace_gap(n: int, edges: list[tuple[int, int]], d: int, s: int) -> tuple[int, int]:
    """Exact trace(A^(2s)) - d^(2s) and (d/2)^(2s), with rows packed as integers."""
    assert d % 2 == 0 and s > 0
    lists: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        lists[u].append(v)
        lists[v].append(u)
    for i, row in enumerate(lists):
        assert len(row) <= d
        row.extend([i] * (d - len(row)))
    width = (d ** (2 * s)).bit_length()
    rows = [1 << (i * width) for i in range(n)]
    for _ in range(2 * s):
        rows = [sum(rows[i] for i in row) for row in lists]
    mask = (1 << width) - 1
    trace = sum((value >> (i * width)) & mask for i, value in enumerate(rows))
    return trace - d ** (2 * s), (d // 2) ** (2 * s)


def fixed_certificate() -> None:
    n, rounds, seed, s = 480, 21, 17, 8
    edges = graph(n, rounds, seed)
    d = 2 * (rounds + 1)
    a, b = trace_gap(n, edges, d, s)
    print("vertices", n, "edges", len(edges), "degree with loops", d)
    print(f"trace(A^{2*s}) - {d}^{2*s} =", a, "<", b, f"= {d//2}^{2*s}")
    assert 0 <= a < b
    for charge in (0, 1):
        charges = [charge] + [0] * (n - 1)
        g = encode(edges, charges)
        data = g.dimacs()
        f = parse(data)
        assert recover(f.clauses) == (edges, charges)
        sat = decide_flow(f.clauses)
        assert sat == (charge == 0)
        labels = flow_labels(edges, charges)
        if sat:
            assert labels is not None
            assert g.accepts(g.extend([b for exp in labels for b in POWERS[exp]]))
        print("SAT" if sat else "UNSAT", "vars", g.nvars, "clauses", len(g.clauses),
              "bytes", len(data), "sha256", sha256(data).hexdigest())
        if not sat:
            limit = 2 * len(data) + 10
            print("parity leaves with degree 3", 2 ** (n // 12 - 3), "budget", limit)
            assert 2 ** (n // 12 - 3) > limit
        del f, g, data


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    test_blocks()
    check_small()
    test_recognition()
    fixed_certificate()
