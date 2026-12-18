"""Exact existential leaf projection and a 2-SAT residual, normalized tables."""
from collections import Counter, deque


def leaf_core(width, factors):
    """Keep original block IDs; return nonempty factors and a work ledger."""
    table = {}
    incident = [set() for _ in width]
    meters = Counter()
    for f, (scope, rows) in enumerate(factors):
        cols = [i for i, x in enumerate(scope) if width[x] != 0]
        active = tuple(scope[i] for i in cols)
        rows = {tuple(row[i] for i in cols) for row in rows}
        if rows:
            table[f] = (active, rows)
            for x in active:
                incident[x].add(f)
    queue = deque(dict.fromkeys(next(iter(a)) for a in incident if len(a) == 1))
    queued = set(queue)
    while queue:
        f = queue.popleft()
        queued.remove(f)
        if f not in table:
            continue
        scope, rows = table[f]
        leaves = [x for x in scope if len(incident[x]) == 1]
        if not leaves:
            continue
        meters["projections"] += 1
        meters["row_cells_read"] += len(scope) * len(rows)
        remaining = [i for i, x in enumerate(scope) if len(incident[x]) > 1]
        # Eliminated domain product is 2**sum(width). Saturate before
        # adding whenever the exponent has already crossed the threshold.
        bits = 0
        threshold = len(rows).bit_length()
        for x in leaves:
            bits = min(threshold, bits + min(threshold, width[x]))
        if bits >= threshold:
            projected = set()
        else:
            k = 1 << bits
            counts = Counter(tuple(r[i] for i in remaining) for r in rows)
            projected = {row for row, multiplicity in counts.items() if multiplicity == k}
        if projected:
            table[f] = (tuple(scope[i] for i in remaining), projected)
            removed = leaves
        else:
            del table[f]
            removed = scope
        for x in removed:
            links = incident[x]
            links.remove(f)
            if len(links) == 1:
                neighbor = next(iter(links))
                if neighbor not in queued:
                    queue.append(neighbor)
                    queued.add(neighbor)
    return list(table.values()), meters


def two_sat_core(width, factors):
    """Return None outside Boolean unary/binary residuals; otherwise exact."""
    if any(not scope and rows for scope, rows in factors):
        return False
    if any(len(scope) > 2 or any(width[x] != 1 for x in scope)
           for scope, rows in factors if rows):
        return None
    n = 2 * len(width)
    g, reverse = [[] for _ in range(n)], [[] for _ in range(n)]

    def edge(a, b):
        g[a].append(b)
        reverse[b].append(a)

    for scope, rows in factors:
        for row in rows:
            lits = [2 * v + (value ^ 1) for v, value in zip(scope, row)]
            a, b = lits[0], lits[-1]
            edge(a ^ 1, b)
            edge(b ^ 1, a)

    # Iterative Kosaraju: enter node, then visit all descendants before exit.
    seen, finish = set(), []
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(g[root]))]
        while stack:
            u, edges = stack[-1]
            v = next(edges, None)
            if v is None:
                stack.pop()
                finish.append(u)
            elif v not in seen:
                seen.add(v)
                stack.append((v, iter(g[v])))

    color = [-1] * n
    for root in reversed(finish):
        if color[root] >= 0:
            continue
        color[root] = root
        stack = [root]
        while stack:
            for v in reverse[stack.pop()]:
                if color[v] < 0:
                    color[v] = root
                    stack.append(v)
    return all(color[2 * x] != color[2 * x + 1] for x in range(len(width)))


def profile(factors):
    return (len({x for scope, _ in factors for x in scope}), len(factors),
            sum(len(scope) for scope, _ in factors), sum(len(set(rows)) for _, rows in factors))


def lifted_cycle(n, k):
    """Hide each edge's two forbidden equal labels behind k private bits."""
    from itertools import product
    return [
        ((i, (i + 1) % n, *(n + i*k + j for j in range(k))),
         [row for a in (0, 1) for r in product(range(2), repeat=k) for row in [(a, a, *r)]])
        for i in range(n)
    ]


def main():
    from random import Random
    from itertools import product
    from check import brute, solve

    rng = Random(20261218)
    decided = 0
    for _ in range(10000):
        width = [rng.randrange(3) for _ in range(6)]
        raw = []
        for _ in range(rng.randrange(1, 9)):
            scope = tuple(rng.sample(range(6), rng.randrange(5)))
            rows = [tuple(rng.randrange(1 << width[x]) for x in scope)
                    for _ in range(rng.randrange(13))]
            raw.append((scope, rows + rows[:2]))
        kernel, meter = leaf_core(width, raw)
        exact = brute(width, raw)
        assert exact == brute(width, kernel)
        assert meter["row_cells_read"] <= 2 * sum(len(s) * len(set(r)) for s, r in raw)
        out = two_sat_core(width, kernel)
        if out is not None:
            assert out == exact
            decided += 1

    # Exhaustive binary factors with fixed scopes and unary restrictions.
    pairs = tuple(product((0, 1), repeat=2))
    masks = [[r for i, r in enumerate(pairs) if m >> i & 1] for m in range(16)]
    for a, b, c in product(masks, repeat=3):
        f = [((0, 1), a), ((1, 2), b), ((2, 0), c)]
        assert two_sat_core([1]*3, f) == brute([1]*3, f)
    assert two_sat_core([1], [((0,), {(0,)}), ((0,), {(1,)})]) is False

    print(f"10000 random exact projections; {decided} residuals decided by 2-SAT; 4096 exhaustive binary cycles")
    for n in (32, 33, 128, 129):
        k = 4
        width = [1]*(n*(k+1))
        raw = lifted_cycle(n, k)
        for _, rows in raw:
            rng.shuffle(rows)
            rows.append(rows[0])
        assert solve(width, raw, fibers=True) is None
        kernel, meter = leaf_core(width, raw)
        assert all(len(scope) == 2 and rows == {(0, 0), (1, 1)} for scope, rows in kernel)
        assert two_sat_core(width, kernel) == (n % 2 == 0)
        print(n, profile(raw), "->", profile(kernel), two_sat_core(width, kernel),
              meter["row_cells_read"])
    assert leaf_core([100000, 1], [((0, 1), [(0, 0)])])[0] == []
    assert leaf_core([0], [((0,), [(0,)])])[0] == [((), {()})]


if __name__ == "__main__":
    main()
