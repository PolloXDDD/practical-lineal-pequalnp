"""Deterministic sources with analytical answers."""


def dimacs(clauses):
    k = max((abs(x) for c in clauses for x in c), default=0)
    return (f"p cnf {k} {len(clauses)}\n"
            + "".join(" ".join(map(str, (*c, 0))) + "\n" for c in clauses)).encode()


def frontier(h, sat=False):
    """Perfect binary tree of clauses with opposite edge variables."""
    rows = [[] for _ in range(2**h - 1)]
    for i in range(1, len(rows)):
        rows[(i-1)//2].append(i)
        rows[i].append(-i)
    if sat:
        rows[-1].append(len(rows))
    return rows


def mixed(d, sat=False):
    """Horn prerequisites and a signed cycle, expanded by read-twice variables."""
    if d < 3:
        raise ValueError("cycle needs at least three vertices")
    rows = [[i] for i in range(1, d+1)]
    fresh = 2*d
    for i in range(d):
        p, q = d+i+1, d+((i+1) % d)+1
        if not sat and i == d-1:
            q = -q
        for x, y in [(-p, q), (p, -q)]:
            a, b = fresh+1, fresh+2
            fresh += 2
            rows.extend([[x, a, b], [-a, y, -(i+1)], [-b, y, -(i+1)]])
    # Both signs of p in separate tautological projections. They force
    # opposite polarities in any q-Horn weighting on the original.
    for x in (d+1, -(d+1)):
        a, b = fresh+1, fresh+2
        fresh += 2
        rows.extend([[x, a, b], [-a, -x], [-b, -x]])
    return rows


def parity(d, sat=False):
    """Two rounds with the same guards. A single odd bias refutes every branch."""
    if d < 2:
        raise ValueError("at least two guards")
    rows = []
    for i in range(2*d):
        x, y, z = i+1, (i+1) % (2*d) + 1, 2*d + i % d + 1
        odd = not sat and i == 2*d-1
        for bits in range(8):
            if (bits.bit_count() % 2) != odd:
                rows.append([-v if bits >> j & 1 else v for j, v in enumerate((x, y, z))])
    return rows


def occurrence_split(clauses):
    """Give each occurrence its own name. Add a cyclic implication per name."""
    n = max((abs(x) for c in clauses for x in c), default=0)
    copies = [[] for _ in range(n+1)]
    fresh = 0
    out = []
    for c in clauses:
        row = []
        for x in c:
            fresh += 1
            row.append(fresh if x > 0 else -fresh)
            copies[abs(x)].append(fresh)
        out.append(row)
    for group in copies:
        if len(group) > 1:
            out.extend([[-v, group[(i+1) % len(group)]] for i, v in enumerate(group)])
    return out
