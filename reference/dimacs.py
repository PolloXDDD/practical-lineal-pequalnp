"""Read the strict ASCII profile in MODEL.md, without converting huge names to int."""
from typing import NamedTuple


class Formula(NamedTuple):
    variables: int
    clauses: list[list[int]]


class _Node:
    """Edges are stored in an indexed sibling list of length at most ten."""

    __slots__ = ("digit", "sibling", "child", "identifier")

    def __init__(self, digit: int, sibling: int):
        self.digit = digit
        self.sibling = sibling
        self.child = self.identifier = 0


class _Names:
    def __init__(self):
        self.nodes = [_Node(0, 0)]  # root, also null link
        self.count = 0

    def intern(self, digits: bytes) -> int:
        node = self.nodes[0]
        for digit in digits:
            child = node.child
            while child and self.nodes[child].digit != digit:
                child = self.nodes[child].sibling
            if not child:
                child = len(self.nodes)
                self.nodes.append(_Node(digit, node.child))
                node.child = child
            node = self.nodes[child]
        if not node.identifier:
            self.count += 1
            node.identifier = self.count
        return node.identifier


def _number(token: bytes) -> bytes:
    if not token.isdigit():
        raise ValueError("expected nonnegative decimal header field")
    return token.lstrip(b"0") or b"0"


def parse(data: bytes) -> Formula:
    """Return first-occurrence dense names, signed from ±1 to ±variables."""
    if not data.isascii():
        raise ValueError("expected ASCII input")
    bound = None
    names = _Names()
    clauses: list[list[int]] = []
    clause: list[int] = []
    for line in data.split(b"\n"):
        words = line.split()
        if not words or words[0].startswith(b"c"):
            continue
        if bound is None:
            if len(words) != 4 or words[:2] != [b"p", b"cnf"]:
                raise ValueError("expected p cnf V M")
            bound = _number(words[2])
            expected = _number(words[3])
            continue
        for word in words:
            if word == b"0":
                clauses.append(clause)
                clause = []
                continue
            negative = word[0] == 45  # '-'
            digits = word[1:] if negative else word
            if not digits.isdigit() or digits[0] == 48:  # '0'
                raise ValueError("invalid literal")
            if (len(digits), digits) > (len(bound), bound):
                raise ValueError("variable exceeds declared bound")
            identifier = names.intern(digits)
            clause.append(-identifier if negative else identifier)
    if bound is None:
        raise ValueError("missing header")
    if clause or str(len(clauses)).encode("ascii") != expected:
        raise ValueError("unterminated clause or incorrect clause count")
    return Formula(names.count, clauses)
