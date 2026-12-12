"""Recognize ordered GF(4) blocks after the shared parser's first-occurrence renaming."""
from .cnf import Builder, xor_block
from .flow import Edge, POWERS, Wire, flow_labels, mul


def recover(clauses: list[list[int]]) -> tuple[list[Edge], list[int]] | None:
    """Return the underlying flow instance or None when no strict match exists."""
    i = m = 0
    while i + 5 <= len(clauses):
        a = 3 * m + 1
        if clauses[i] != [a, a + 1]:
            break
        if clauses[i + 1:i + 5] != xor_block(a, a + 1, a + 2):
            return None
        i += 5
        m += 1
    if not m:
        return None
    sources, targets = [-1] * m, [-1] * m
    charges: list[int] = []

    def incident(pair: Wire) -> bool:
        a, b = pair
        if b % 3 != 2 or not (1 <= b <= 3 * m) or abs(a - b) != 1:
            return False
        side = sources if a < b else targets
        if side[b // 3] != -1:
            return False
        side[b // 3] = len(charges)
        return True

    nextid = 3 * m
    while i < len(clauses):
        acc: Wire | None = None
        while i < len(clauses) and len(clauses[i]) == 2:
            if i + 25 > len(clauses) or any(len(clauses[i + j]) != 2 for j in (1, 3, 4)):
                return None
            left = clauses[i][1], clauses[i + 3][1]
            right = clauses[i + 1][1], clauses[i + 4][1]
            if acc is None:
                if not incident(left):
                    return None
            elif left != acc:
                return None
            if not incident(right):
                return None
            expected = Builder(nextid)
            acc = mul(expected, left, right)
            if clauses[i:i + 25] != expected.clauses:
                return None
            nextid = expected.nvars
            i += 25
        if i + 2 > len(clauses) or len(clauses[i]) != 1 or len(clauses[i + 1]) != 1:
            return None
        a, b = clauses[i][0], clauses[i + 1][0]
        output = abs(a), abs(b)
        if (not incident(output) if acc is None else output != acc):
            return None
        if a < 0 and b < 0:
            return None
        charges.append(POWERS.index((int(a > 0), int(b > 0))))
        i += 2
    edges = list(zip(sources, targets))
    if any(u == -1 or v == -1 or u == v for u, v in edges):
        return None
    return edges, charges


def decide_flow(clauses: list[list[int]]) -> bool | None:
    """The None result requests a complete fallback on inputs outside this profile."""
    instance = recover(clauses)
    return None if instance is None else flow_labels(*instance) is not None
