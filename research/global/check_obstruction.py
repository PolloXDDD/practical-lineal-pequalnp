"""Finite cross-checks of obstruction.md and family.py using the standard library."""

from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product

if __package__:
    from .family import Code, Instance, Network, echelon, parity, reduce_row, sample_instance
else:
    from family import Code, Instance, Network, echelon, parity, reduce_row, sample_instance

SEED = 20261212


def constants() -> None:
    assert 88**2 * Q(9, 31)**9 < Q(1, 4)
    assert Q(15, 16)**68 < Q(1, 64)
    assert Q(1, 4) + Q(3, 2) * (Q(1, 64) + Q(1, 4096)) < Q(28, 100)
    assert Q(16, 25)**14 < Q(1, 512)
    print("exact rational inequalities passed")


def rank_mod(rows: list[list[int]], prime: int) -> int:
    pivots = {}
    for row in rows:
        row = row.copy()
        for j in range(len(row)):
            if row[j]:
                if j in pivots:
                    row = [(x - row[j] * y) % prime for x, y in zip(row, pivots[j])]
                else:
                    inv = pow(row[j], -1, prime)
                    pivots[j] = [(inv * x) % prime for x in row]
                    break
    return len(pivots)


def small_charts() -> None:
    # S is the graph of the two-bit AND in three dimensions. Translations
    # just permute rows and columns. Every singleton cut is balanced.
    graph = [0, 1, 2, 7]
    maps = 0
    tests = Counter()
    for basis in permutations(range(1, 8), 3):
        if len(echelon(basis)) != 3:
            continue
        maps += 1
        points = [sum(parity(x & row) << i for i, row in enumerate(basis)) for x in graph]
        assert len(set(points)) == 4
        for cut in [1, 2, 4]:
            for p in [2, 3]:
                for weights in product(range(p), repeat=4):
                    matrix = [[0] * 8 for _ in range(2)]
                    edges = []
                    for x, w in zip(points, weights):
                        i, j = int(bool(x & cut)), x & ~cut
                        matrix[i][j] = w
                        if w:
                            edges.append((i, j))
                    pairs = sum(bool(matrix[i][b] and matrix[a][j])
                                for i, j in edges for a, b in edges)
                    rank = rank_mod(matrix, p)
                    assert rank**2 * pairs >= len(edges)**2
                    tests[p] += 1
    assert maps == 168
    print(f"all GL(3,2) maps={maps}, weighted supports x singleton cuts "
          f"GF(2)={tests[2]}, GF(3)={tests[3]}")


def columns(k: int) -> list[int]:
    """Full truth columns for 2^k assignments, with one-based IDs."""
    if k < 3:
        raise ValueError("at least three inputs expected")
    count = 1 << (k - 3)
    data = [0]
    for i in range(k):
        if i < 3:
            pattern = bytes([0xAA, 0xCC, 0xF0][i:i+1])
        else:
            width = 1 << (i - 3)
            pattern = bytes(width) + bytes([255]) * width
        data.append(int.from_bytes(pattern * (count // len(pattern)), "little"))
    return data


def violated(clause: tuple[int, ...], wires: list[int], universe: int) -> int:
    failure = universe
    for lit in clause:
        failure &= ~wires[lit] if lit > 0 else wires[-lit]
    return failure


def direct_exhaustion(net: Network) -> int:
    """Inspect all truth assignments to *all* variables, using only CNF."""
    if net.size > 24:
        raise ValueError("truth table outside this test domain")
    wires = columns(net.size)
    universe = (1 << (1 << net.size)) - 1
    clean, one_bad = universe, 0
    for clause in net.clauses:
        failed = violated(clause, wires, universe)
        one_bad = (one_bad & ~failed) | (clean & failed)
        clean &= ~failed
    assert not clean
    return one_bad.bit_count()


def products(mask: int, x: list[int], forms: tuple[tuple[int, int], ...]) -> list[int]:
    def linear(form: int) -> int:
        value = 0
        for j in range(form.bit_length()):
            if form >> j & 1:
                value ^= x[j + 1]
        return mask & value
    return [linear(a) & linear(b) for a, b in forms]


def check_deletions(net: Network, direct: bool) -> list[int]:
    """Exhaust inputs, guards, and every single-gate fault with packed truth columns."""
    code = net.instance.code
    k = code.size + 3
    if k > 15:
        raise ValueError("fault domain too large for this test")
    inputs = columns(k)
    universe = (1 << (1 << k)) - 1
    y = products(universe, inputs, net.instance.forms)
    syndrome = [sum(parity(j & r) << i for i, r in enumerate(code.rows))
                for j in range(1 << code.size)]
    low = (1 << (1 << code.size)) - 1
    allowed_syndrome = {}
    for tag in set(g.syndrome for g in net.gates):
        block = sum(1 << i for i, v in enumerate(syndrome) if v == tag)
        allowed_syndrome[tag] = sum(block << (j << code.size) for j in range(8))

    sizes = []
    groups = Counter()
    slices = 0
    for fault, gate in enumerate(net.gates):
        wires = inputs.copy()
        for gi, current in enumerate(net.gates):
            if current.out is None:
                continue
            assert current.out == len(wires)
            left, right = wires[current.a], wires[current.b]
            value = left ^ right if current.op == "xor" else left & right
            wires.append(value ^ universe if gi == fault else value)
        errors = [violated(c, wires, universe) for c in net.clauses]
        outside = 0
        affected = []
        for i, owner in enumerate(net.owner):
            if owner == fault:
                affected.append(i)
            else:
                outside |= errors[i]
        for c in affected:
            ok = errors[c] & ~outside
            for d in affected:
                if c != d:
                    ok &= ~errors[d]
            assert not ok & ~allowed_syndrome[gate.syndrome]
            count = ok.bit_count()
            assert count >= 1 << code.dim  # 1/8 of this coset times 8 guards
            assert c == len(sizes)
            sizes.append(count)
            groups[gate.group] += 1
            for seed in range(8):
                mask = ok & (low << (seed << code.size))
                if not mask:
                    continue
                # For these fixed guards, compare the two affine function
                # spaces on *all* surviving inputs, including every wire.
                desc = [mask] + [w & mask for w in inputs[1:code.size+1] + y]
                span = echelon(desc)
                actual = [mask] + [w & mask for w in wires[1:]]
                assert all(not reduce_row(w, span) for w in actual)
                assert len(span) == len(echelon(actual))
                slices += 1

    assert len(sizes) == len(net.clauses)
    # Different inputs, or a different sole violation, make distinct models.
    # For the two tiny networks compare their count to the CNF-only scan.
    if direct:
        assert sum(sizes) == direct_exhaustion(net)
    scope = f"all {1 << net.size} assignments" if direct else f"all {1 << k} inputs x faults"
    print(f"deletions vars={net.size} clauses={len(net.clauses)} {scope} "
          f"models min={min(sizes)} max={max(sizes)} total={sum(sizes)} "
          f"nonempty guard slices={slices} clause groups={dict(sorted(groups.items()))}")

    return sizes


def graph_rank(graph: list[int], m: int) -> int:
    # Rows indexed by u, each containing a single 1. Rank equals the
    # number of distinct columns attained. No claim about the best tree.
    return len({point >> m for point in graph})


def generated(length: int) -> None:
    test = sample_instance(length, SEED)
    code = test.code
    words = code.words()
    assert len(set(words)) == 1 << code.dim
    assert code.dim >= length // 10 - 1
    assert all(length < 32 * x.bit_count() < 31 * length for x in words if x)
    for row in code.rows:
        assert 2 <= row.bit_count() <= 10 and not any(parity(x & row) for x in words)
        frequencies = Counter(x & row for x in words)
        assert len(frequencies) == 1 << (row.bit_count() - 1)
        assert len(set(frequencies.values())) == 1
    graph = test.graph()
    quads = test.proper_quads()
    assert quads**8 <= 1 << (15 * code.dim)
    if code.dim <= 9:
        sums = Counter(a ^ b for a in graph for b in graph)
        assert quads == sum(n*n for n in sums.values()) - 3*len(graph)**2 + 2*len(graph)
    net = Network(test)
    print(f"ell={length} m={code.dim} M={len(test.forms)} proper={quads} "
          f"graph rank u|Y={graph_rank(graph,code.dim)} vars={net.size} "
          f"clauses={len(net.clauses)} bytes={len(net.dimacs())}")
    if length == 10:
        check_deletions(net, False)


def main() -> None:
    if not __debug__:
        raise RuntimeError("assertions are required")
    print(f"seed={SEED}")
    constants()
    small_charts()
    check_deletions(Network(Instance(Code.make(2, [3]), ((1, 2), (2, 1)))), True)
    check_deletions(Network(Instance(Code.make(3, [7]), ((1, 2),))), True)
    for length in [10, 20, 30, 40, 60]:
        generated(length)
    print("passed")


if __name__ == "__main__":
    main()
