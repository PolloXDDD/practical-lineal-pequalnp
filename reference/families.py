"""Deterministic test instances. These generators are outside the solver."""
from collections.abc import Sequence


def encode(k: int, clauses: Sequence[Sequence[int]]) -> bytes:
    header = f"p cnf {k} {len(clauses)}\n"
    body = "".join("".join(f"{x} " for x in c) + "0\n" for c in clauses)
    return (header + body).encode("ascii")


def full(k: int, sat: bool) -> bytes:
    """formal/Last.lean and formal/Family.lean at parameter n = k−1."""
    if k < 1:
        raise ValueError("need k >= 1")
    clauses = [list(range(1, k + 1))]
    if sat:
        clauses.extend([i, -k] for i in range(k - 1, 0, -1))
        clauses.append([k])
    else:
        clauses.extend([[k], [-k]])
    return encode(k, clauses)


def star(k: int, sat: bool) -> bytes:
    """Two-literal clauses only, no repetitions, no tautologies."""
    if k < 3:
        raise ValueError("need k >= 3")
    clauses = [[1, i] for i in range(2, k)]
    clauses.extend([[1, k], [-1, k]])
    clauses.extend([i if sat or i != 2 else -1, -k] for i in range(1, k))
    return encode(k, clauses)


def deep(k: int) -> bytes:
    """The all-false witness requires k decisions but only 3k+1 literal reads."""
    if k < 1:
        raise ValueError("need k >= 1")
    return encode(k, [list(range(-1, -k - 1, -1)), [-k]])


def dense(k: int, sat: bool, extra: int = 0) -> bytes:
    """One-digit pair near the maximum possible number of names per byte.

    Extra repetitions cost two bytes each. Omit the final LF for odd extra.
    """
    if k < 2 or extra < 0:
        raise ValueError("need k >= 2 and extra >= 0")
    copies = len(str(k)) + (extra + 1) // 2
    first = [1] * copies + list(range(1, k + 1))
    data = encode(k, [first, [1, k], [1, -k], [-1, -2 if sat else -1]])
    return data[:-1] if extra % 2 else data


def dense_length(k: int) -> int:
    """Bytes for dense(k, sat), with no allocation proportional to k."""
    if k < 2:
        raise ValueError("need k >= 2")
    d = len(str(k))
    # Every i in 1..k contributes a separator, a first digit, then another
    # digit at each power of ten up through i.
    total = 2 * k + sum(k + 1 - 10**j for j in range(1, d))
    return total + 30 + 5 * d
