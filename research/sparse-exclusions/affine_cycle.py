"""Recover and solve the fixed (0,1,4,10) circulant XOR family."""
from collections import defaultdict, deque
from itertools import combinations

OFFSETS = (0, 1, 4, 10)
SIGNATURE = [(4, 4), (4, 4), (4, 6), (4, 6)]


def recover(rows, meter):
    """Return (ordered variables, ordered RHS), or None unless certified."""
    n = len(rows)
    if n < 31 or any(len(scope) != 4 for scope, _ in rows):
        return None
    rhs = {}
    graph = defaultdict(set)
    for scope, b in rows:
        key = frozenset(scope)
        if key in rhs:
            return None
        rhs[key] = b
        for u, v in combinations(scope, 2):
            graph[u].add(v)
            graph[v].add(u)
            if len(graph[u]) > 12 or len(graph[v]) > 12:
                return None
    if len(graph) != n or any(len(vs) != 12 for vs in graph.values()):
        return None

    def common(u, v):
        return graph[u] & graph[v]

    triangles = {}
    for u, vs in graph.items():
        for v in vs:
            t = len(common(u, v))
            triangles[u, v] = t
            meter["edge_tags"] += 1
    links = {}
    for u, vs in graph.items():
        links[u] = [v for v in vs if triangles[u, v] == 4 and
                    sorted(tuple(sorted((triangles[u, w], triangles[v, w])))
                           for w in common(u, v)) == SIGNATURE]
        if len(links[u]) != 2:
            return None

    root = next(iter(graph))
    for first in links[root]:
        order = [root, first]
        seen = set(order)
        while len(order) < n:
            prev, last = order[-2:]
            a, b = links[last]
            if prev not in (a, b):
                return None
            nxt = b if a == prev else a
            if nxt in seen:
                return None
            seen.add(nxt)
            order.append(nxt)
        if root not in links[order[-1]]:
            return None
        keys = {frozenset(order[(i+d) % n] for d in OFFSETS): i for i in range(n)}
        if keys.keys() == rhs.keys():
            bits = [0]*n
            for scope, i in keys.items():
                bits[i] = rhs[scope]
            return order, bits
    return None


def seed(rhs, meter):
    """Solve ten wraparound equations; return seed bitmask or None."""
    top = 1 << 10
    state = deque((1 << i for i in range(10)), maxlen=10)
    for b in rhs:
        state.append(state[0] ^ state[1] ^ state[4] ^ (b << 10))
        meter["recurrence_steps"] += 1
    pivots = {}
    bad = False
    for i, v in enumerate(state):
        coeff, b = (v & (top-1)) ^ (1 << i), v >> 10
        while coeff:
            p = coeff.bit_length()-1
            if p not in pivots:
                pivots[p] = coeff, b
                break
            old, bit = pivots[p]
            coeff ^= old
            b ^= bit
        else:
            bad |= bool(b)
    meter["wrap_rank"] = len(pivots)
    if bad:
        return None
    solution = 0
    for p, (coeff, b) in sorted(pivots.items()):
        solution |= (b ^ ((solution & coeff).bit_count() % 2)) << p
    return solution


def witness(order, rhs, solution):
    values = [(solution >> i) & 1 for i in range(10)]
    for i, b in enumerate(rhs):
        values.append(values[i] ^ values[i+1] ^ values[i+4] ^ b)
    assert values[-10:] == values[:10]
    return dict(zip(order, values))
