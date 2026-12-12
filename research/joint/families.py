"""Explicit witnesses for the affine cover experiments."""
from .cnf import Builder


def cycle(r: int, sat: bool) -> Builder:
    """An implication cycle with one or two disjoint chords."""
    if r < 3:
        raise ValueError("need r >= 3")
    cs = [[i, -i - 1] for i in range(1, 2 * r, 2)]
    cs.extend([i, -(i % (2 * r) + 1)] for i in range(2, 2 * r + 1, 2))
    cs.append([-1, -4])
    if not sat:
        cs.append([3, 6])
    return Builder(2 * r, cs)


def ternary(r: int, sat: bool) -> Builder:
    """Every clause has three distinct literals. Each selector occurs twice."""
    g = cycle(r, sat)
    clauses = []
    for i, (a, b) in enumerate(g.clauses, g.nvars + 1):
        clauses.extend([[a, b, i], [a, b, -i]])
    return Builder(g.nvars + len(g.clauses), clauses)


def triangles(r: int) -> Builder:
    """The minimum dimension is twice the packing bound."""
    if r < 1:
        raise ValueError("need r >= 1")
    cs = []
    for x in range(1, 3*r, 3):
        cs.extend([[x, x+1], [x, x+2], [x+1, x+2]])
    return Builder(3 * r, cs)


def twins(r: int, sat: bool) -> Builder:
    """Two private copies of inner product, with output assertions."""
    if r < 1:
        raise ValueError("need r >= 1")
    g = Builder(2 * r)
    for side in range(2):
        products = [g.gate("and", i, i + r) for i in range(1, r + 1)]
        z = products[0]
        for t in products[1:]:
            z = g.gate("xor", z, t)
        g.force(z, side if not sat else 0)
    return g


def main() -> None:
    import argparse
    import sys
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", choices=("cycle", "ternary", "triangles", "twins"))
    parser.add_argument("r", type=int)
    parser.add_argument("--sat", action="store_true")
    args = parser.parse_args()
    if args.family == "triangles":
        g = triangles(args.r)
    elif args.family == "ternary":
        g = ternary(args.r, args.sat)
    elif args.family == "cycle":
        g = cycle(args.r, args.sat)
    else:
        g = twins(args.r, args.sat)
    sys.stdout.buffer.write(g.dimacs())


if __name__ == "__main__":
    main()
