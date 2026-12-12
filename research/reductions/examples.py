"""Deterministic finite domains and structured CNF families used in checks."""
from itertools import product


def encode(clauses, variables=None) -> bytes:
    if variables is None:
        variables = max((abs(x) for c in clauses for x in c), default=0)
    lines = [f"p cnf {variables} {len(clauses)}\n"]
    lines.extend(" ".join(map(str, c)) + (" " if c else "") + "0\n" for c in clauses)
    return "".join(lines).encode("ascii")


def embed(k, g):
    """Force a particular matching while reproducing a CNF on the root bits."""
    a, b, c = k + 1, k + 2, k + 3
    return ([(x, -a, -b) for x in range(1, k + 1)] +
            [(a, -b, -c), (b, -c, -a), (c, -a, -b)] + g)


def delayed(p, *, sat=False, early=False):
    """Order-sensitive width-three examples, hard for both decisions."""
    assert p >= 0
    u, v, w = 3 * p + 1, 3 * p + 2, 3 * p + 3
    choices = [(i, i + 1, i + 2) for i in range(1, u, 3)]
    links = [(-u, -v if x % 3 else -w, -x) for x in range(1, u)]
    core = [(i * u, j * v, h * w) for i, j, h in product((1, -1), repeat=3)]
    if sat:
        core.remove((-u, -v, w))  # u, v true and w false. Only the last choices work.
    return embed(w, (core + choices if early else choices + core) + links)


def delayed_nodes(p, *, sat=False, early=False):
    if p and early:
        return 5 * p if sat else 11
    return (9 * 3**p - 3) // 2 - int(sat)


def padded_binary(p, *, sat=False):
    """Replace each binary clause by two ternaries using a private variable."""
    assert p >= 2
    # Either x1 = x2 = ... = xp and x1 != xp, or just the equalities.
    binary = [(i, -(i + 1)) for i in range(1, p)]
    binary += [(-i, i + 1) for i in range(1, p)]
    binary += [(1, p)]
    if not sat:
        binary.append((-1, -p))
    # A private pair (z,a,b),(-z,a,b) expresses the old clause (a,b).
    # Auxiliary variables p+1 to p+3 are used by embed().
    matched = [(p + 3 + i, a, b) for i, (a, b) in enumerate(binary, 1)]
    roots = [(-z, a, b) for z, a, b in matched]
    return embed(p, matched + roots)


def chain(k, *, sat=False):
    """One unmatched root and a path of k negative edges to a sink."""
    assert k >= 1
    c = [(i, -(i + 1)) for i in range(1, k)]
    c += [(k, -1) if sat else (k,), (-1,)]
    return c


def blocked(k, *, sat=False):
    """Positive back references on a path. A shortcut can bypass a dominator."""
    assert k >= 2
    clauses = []
    for x in range(1, k + 1):
        out = [-x - 1] if x < k else []
        if x > 1:
            out.append(x // 2)
        clauses.append((x, *out))
    clauses.append((-1, -k) if sat else (-1,))
    return clauses


def conflicts(rows, edges):
    """Disjoint positive rows, pairwise exclusions encoded by private pivots."""
    k = max(max(row) for row in rows)
    matched = [(k + 4 + i, -x, -y) for i, (x, y) in enumerate(edges)]
    bans = [(-z, a, b) for z, a, b in matched]
    return embed(k, matched + rows + bans)


def holes(b, *, sat=False):
    """2b holes. Each ordinary pigeon can use its own pair or one hole ahead."""
    assert b >= 2
    slots = [[] for _ in range(2 * b)]
    rows = []
    for i in range(2 * b + int(not sat)):
        x = 3 * i + 1
        row = (x, x + 1, x + 2)
        rows.append(row)
        home = (i % (2 * b)) // 2 * 2
        for choice, hole in zip(row, (home, home + 1, (i + 2) % (2 * b))):
            slots[hole].append(choice)
    edges = [(x, y) for slot in slots for i, x in enumerate(slot) for y in slot[i + 1:]]
    return conflicts(rows, edges)


def diamond_edges(b, *, sat=False):
    """K4 minus an edge forces its endpoints to have the same color."""
    assert b >= 2
    edges = []
    for x in range(0, 3 * b, 3):
        a, c, y = x + 1, x + 2, x + 3
        edges.extend(((x, a), (x, c), (a, c), (a, y), (c, y)))
    if not sat:
        edges.append((0, 3 * b))
    return edges


def diamonds(b, *, sat=False, order=None):
    """Choose one color per vertex. Exclude equal colors on adjacent vertices."""
    if order is None:
        order = range(3 * b + 1)
    rows = [(3 * u + 1, 3 * u + 2, 3 * u + 3) for u in order]
    edges = [(3 * u + i, 3 * v + i)
             for u, v in diamond_edges(b, sat=sat) for i in range(1, 4)]
    return conflicts(rows, edges)
