"""Experimental exact decision on normalized negative-table instances.

Domain of block i: the integers in [0, 2**width[i]). Rows forbid a full
tuple over a factor's scope. Factors/scopes are already supplied. This is
not a DIMACS parser, a 2n+10 instruction count, or a general SAT solver.

solve(...) returns None if its reduced incidence graph still has a cycle.
Run python3 sat_forest_exclusions.py to compare against exhaustive search.
"""
from collections import Counter, deque
from itertools import product
from random import Random


def domain_gt(width, bound):
    """Compare 2**width to a small nonnegative integer without expanding it."""
    return width >= bound.bit_length()


def capped_live(width, blocked, cap):
    bound = blocked + cap
    if domain_gt(width, bound):
        return cap
    return min(cap, (1 << width) - blocked)


def capped_product(counts, cap):
    if 0 in counts:
        return 0
    p = 1
    for c in counts:
        base = p
        # Monotone across all iterations: at most cap-1 successful
        # positive increments overall, plus one pass over the children.
        while c > 1 and p < cap:
            p = min(cap, p + base)
            c -= 1
    return p


def maximum_fibers(rows, arity):
    """Compute all omitted-column fiber maxima in O(tuple cells) hash ops.

    Interning gives an exact integer ID to a chain of labels. The pair
    (prefix before i, reversed suffix after i) identifies the fiber at i.
    A hash collision does not change identity; dict checks key equality.
    """
    interned = {}

    def intern(head, label):
        key = (head, label)
        if key not in interned:
            interned[key] = len(interned) + 1
        return interned[key]

    counts = [Counter() for _ in range(arity)]
    maxima = [0] * arity
    for row in rows:
        prefix = [0]
        for label in row:
            prefix.append(intern(prefix[-1], label))
        suffix = 0
        for i in reversed(range(arity)):
            key = (prefix[i], suffix)
            counts[i][key] += 1
            maxima[i] = max(maxima[i], counts[i][key])
            suffix = intern(suffix, row[i])
    return maxima


def solve(width, factors, *, peel=True, fibers=False):
    """Caller supplies valid nonnegative widths, scopes, and encoded tuples."""
    factors = [(tuple(scope), frozenset(map(tuple, rows))) for scope, rows in factors]
    if any(not scope and rows for scope, rows in factors):
        return False
    n = len(width)
    adj = [[] for _ in range(n)]
    cost = [0] * n
    weights = [{} for _ in factors]
    alive = [bool(scope and rows) for scope, rows in factors]
    for f, (scope, rows) in enumerate(factors):
        if alive[f]:
            maxima = maximum_fibers(rows, len(scope)) if peel and fibers else None
            for i, x in enumerate(scope):
                adj[x].append(f)
                weights[f][x] = maxima[i] if maxima is not None else len(rows)
                cost[x] += weights[f][x]

    if peel:
        q = deque(x for x, w in enumerate(width) if domain_gt(w, cost[x]))
        queued = set(q)
        while q:
            x = q.popleft()
            for f in adj[x]:
                if not alive[f]:
                    continue
                alive[f] = False
                scope, _ = factors[f]
                for y in scope:
                    cost[y] -= weights[f][y]
                    if y not in queued and domain_gt(width[y], cost[y]):
                        queued.add(y)
                        q.append(y)

    # Root each residual incidence component at a block and record a
    # postorder. A repeated edge across visited nodes signals a cycle.
    g = [[] for _ in range(n + len(factors))]
    for f, (scope, _) in enumerate(factors):
        if alive[f]:
            for x in scope:
                g[x].append(n + f)
                g[n + f].append(x)
    parent = {}
    order = []
    for x in range(n):
        if x in parent:
            continue
        parent[x] = None
        stack = [x]
        while stack:
            u = stack.pop()
            order.append(u)
            for v in g[u]:
                if v == parent[u]:
                    continue
                if v in parent:
                    return None
                parent[v] = u
                stack.append(v)

    bad = {}
    for u in reversed(order):
        if u < n:
            bad[u] = set().union(*(bad[v] for v in g[u] if parent[v] == u))
            if not domain_gt(width[u], len(bad[u])):
                # This subtree has no global extension, regardless of its parent.
                return False
            continue

        scope, rows = factors[u - n]
        p = parent[u]
        cap = len(rows) + 1
        children = [(i, x) for i, x in enumerate(scope) if x != p]
        total = capped_product([capped_live(width[x], len(bad[x]), cap)
                                for _, x in children], cap)
        if total == cap:
            bad[u] = set()
            continue
        parent_col = scope.index(p)
        viable = Counter(row[parent_col]
                         for row in rows if all(row[i] not in bad[x] for i, x in children))
        bad[u] = {value for value, count in viable.items() if count == total}
    return True


def brute(width, factors):
    forb = [(scope, set(rows)) for scope, rows in factors]
    return any(all(tuple(a[x] for x in scope) not in rows for scope, rows in forb)
               for a in product(*(range(1 << w) for w in width)))


def check():
    pairs = list(product(range(2), repeat=2))
    masks = [[r for i, r in enumerate(pairs) if m >> i & 1] for m in range(16)]
    unaries = [[(i,) for i in range(2) if m >> i & 1] for m in range(4)]
    tree_cases = 0
    for a, b, u, v, w in product(masks, masks, unaries, unaries, unaries):
        f = [((0, 1), a), ((1, 2), b), ((0,), u), ((1,), v), ((2,), w)]
        expected = brute([1, 1, 1], f)
        assert solve([1, 1, 1], f, peel=False) == expected
        assert solve([1, 1, 1], f) == expected
        tree_cases += 1

    rng = Random(20261218)
    random_cases = 0
    kernel_cases = 0
    fiber_cases = 0
    for _ in range(5000):
        width = [rng.randrange(3) for _ in range(5)]
        f = []
        for _ in range(rng.randrange(1, 8)):
            scope = tuple(rng.sample(range(5), rng.randrange(1, 5)))
            rows = [tuple(rng.randrange(1 << width[x]) for x in scope)
                    for _ in range(rng.randrange(12))]
            distinct = set(rows)
            expected_fibers = [max(Counter(row[:i] + row[i+1:] for row in distinct)
                                    .values(), default=0) for i in range(len(scope))]
            assert maximum_fibers(distinct, len(scope)) == expected_fibers
            f.append((scope, rows + rows[:2]))
        ans = solve(width, f)
        refined = solve(width, f, fibers=True)
        if ans is not None or refined is not None:
            exact = brute(width, f)
            if ans is not None:
                assert ans == exact
                kernel_cases += 1
            if refined is not None:
                assert refined == exact
                fiber_cases += 1
        random_cases += 1

    # Single wide factor over independent child subtrees; duplicate rows.
    for arity in range(2, 8):
        domain = list(product(range(2), repeat=arity))
        f = [(tuple(range(arity)), domain + domain[:3])]
        assert solve([1] * arity, f, peel=False) is False
        del f[0][1][4 % len(domain)]
        # Remove all copies of the omitted assignment.
        omitted = domain[4 % len(domain)]
        f = [(f[0][0], [r for r in f[0][1] if r != omitted])]
        assert solve([1] * arity, f, peel=False) is True

    assert solve([100000, 1], [((0, 1), [(0, 0), (1, 1)])], peel=False) is True
    assert solve([], [((), [()])]) is False
    assert solve([0, 1], [((0,), [(0,)])], peel=False) is False
    # Odd Boolean inequality cycle: local supports exist, but the kernel
    # must decline rather than return SAT.
    same = [(0, 0), (1, 1)]
    cycle = [((0, 1), same), ((1, 2), same), ((2, 0), same)]
    assert solve([1, 1, 1], cycle) is None
    assert brute([1, 1, 1], cycle) is False
    # Strictness: 2 blocked choices can cover a two-value domain.
    assert solve([1], [((0,), [(0,)]), ((0,), [(1,)])]) is False
    # Dense cyclic graph, yet every block can be peeled.
    dense = [((i, j), [(0, 0)]) for i in range(20) for j in range(i)]
    assert solve([5]*20, dense, peel=False) is None
    assert solve([5]*20, dense) is True
    diagonal = [(a, a) for a in range(32)]
    clique = [((i, j), diagonal) for i in range(32) for j in range(i)]
    assert solve([5]*32, clique) is None
    assert solve([5]*32, clique, fibers=True) is True
    print(f"{tree_cases} exhaustive tree cases; {random_cases} seeded cases, "
          f"{kernel_cases} coarse and {fiber_cases} refined decisions compared "
          "to brute force; edge cases passed.")


if __name__ == "__main__":
    check()
