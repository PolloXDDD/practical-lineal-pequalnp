"""Boolean CNFs for a cyclic group of order 3, encoded in the GF(4) units."""
from random import Random
from .cnf import Builder

Wire = tuple[int, int]
Edge = tuple[int, int]
# 1, w, 1+w in the basis (1,w), w^2 = 1+w.
POWERS = ((1, 0), (0, 1), (1, 1))


def graph(n: int, rounds: int, seed: int) -> list[Edge]:
    """Cycle plus oriented permutations. Drop loops, keep parallel edges."""
    if n < 2 or rounds < 0:
        raise ValueError("need >=2 vertices and >=0 permutations")
    edges = [(i, (i + 1) % n) for i in range(n)]
    rng = Random(seed)
    for _ in range(rounds):
        images = list(range(n))
        rng.shuffle(images)
        edges.extend((i, j) for i, j in enumerate(images) if i != j)
    return edges


def mul(g: Builder, x: Wire, y: Wire) -> Wire:
    """Multiply in GF(4) with three binary products."""
    a, b = x
    c, d = y
    p = g.gate("and", a, c)
    q = g.gate("and", b, d)
    r = g.gate("and", g.gate("xor", a, b), g.gate("xor", c, d))
    return g.gate("xor", p, q), g.gate("xor", p, r)


def encode(edges: list[Edge], charges: list[int]) -> Builder:
    """Input bit pairs represent nonzero edge labels. No isolated vertices."""
    if any(b not in range(3) for b in charges):
        raise ValueError("charges must be 0, 1 or 2")
    incident: list[list[Wire]] = [[] for _ in charges]
    g = Builder(2 * len(edges))
    for i, (u, v) in enumerate(edges):
        if not (0 <= u < len(charges) and 0 <= v < len(charges) and u != v):
            raise ValueError("invalid edge")
        a, b = 2 * i + 1, 2 * i + 2
        g.clauses.append([a, b])
        incident[u].append((a, b))
        incident[v].append((g.gate("xor", a, b), b))
    for factors, charge in zip(incident, charges):
        if not factors:
            raise ValueError("isolated vertex")
        acc = factors[0]
        for term in factors[1:]:
            acc = mul(g, acc, term)
        for wire, bit in zip(acc, POWERS[charge]):
            g.force(wire, bit)
    return g


def flow_labels(edges: list[Edge], charges: list[int]) -> list[int] | None:
    """Construct exponents by deleting leaves of a spanning forest."""
    adjacency: list[list[tuple[int, int, int]]] = [[] for _ in charges]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i, 1))
        adjacency[v].append((u, i, -1))
    labels = [0] * len(edges)
    residual = charges.copy()
    seen = bytearray(len(charges))
    for root in range(len(charges)):
        if seen[root]:
            continue
        seen[root] = 1
        tree = []
        stack = [root]
        while stack:
            u = stack.pop()
            for v, edge, sign in adjacency[u]:
                if not seen[v]:
                    seen[v] = 1
                    tree.append((u, v, edge, sign))
                    stack.append(v)
        for u, v, edge, sign in reversed(tree):
            labels[edge] = (-sign * residual[v]) % 3
            residual[u] = (residual[u] + residual[v]) % 3
        if residual[root] % 3:
            return None
    return labels


def main() -> None:
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vertices", type=int)
    parser.add_argument("--rounds", type=int, default=21)
    parser.add_argument("--seed", type=int, default=17)
    parser.add_argument("--sat", action="store_true")
    args = parser.parse_args()
    edges = graph(args.vertices, args.rounds, args.seed)
    charges = [int(not args.sat)] + [0] * (args.vertices - 1)
    sys.stdout.buffer.write(encode(edges, charges).dimacs())


if __name__ == "__main__":
    main()
