"""Choose one line per packed plane. See joint.md for the tightness test."""
from collections.abc import Callable, Iterator

Permutation = tuple[int, ...]  # 0, image(1), image(2), image(3)
Relation = tuple[int, int, Permutation]  # X, Y, projection X -> Y
IDENTITY = (0, 1, 2, 3)


class Components:
    """Store a permutation from each variable's labels to its root's labels."""

    def __init__(self, n: int):
        self.root = list(range(n))
        self.maps = [IDENTITY] * n
        self.allowed = [{1, 2, 3} for _ in range(n)]

    def require(self, y: int, label: int) -> None:
        self.allowed[self.root[y]].intersection_update((self.maps[y][label],))

    def identify(self, x: int, y: int, pi: Permutation) -> None:
        """Impose y = pi(x). A cycle may further restrict the root domain."""
        a, b = self.root[x], self.root[y]
        transform = [0] * 4
        for j in (1, 2, 3):
            transform[self.maps[x][j]] = self.maps[y][pi[j]]
        if a == b:
            self.allowed[a].intersection_update(j for j in (1, 2, 3) if j == transform[j])
            return
        self.allowed[b].intersection_update(transform[j] for j in self.allowed[a])
        for i, r in enumerate(self.root):
            if r == a:
                self.root[i] = b
                self.maps[i] = tuple(transform[j] for j in self.maps[i])


def choose(size: int, relations: Callable[[], Iterator[Relation]], *,
           stream: bool) -> list[int] | None:
    """Solve projected line constraints. Streaming trades time for linear space.

    A permutation enforces y = pi(x). A nonzero rank-one projection enforces
    x equals its kernel line or y equals its image line. A repeated nonzero
    label denotes a unit on y from a plane crossing the packed span.
    """
    c = Components(size)
    for x, y, pi in relations():
        if pi[1] == pi[2] == pi[3]:
            c.require(y, pi[1])
        elif 0 not in pi[1:]:
            c.identify(x, y, pi)
    roots = [i for i, r in enumerate(c.root) if i == r]
    if any(not c.allowed[i] for i in roots):
        return None

    def disjunctions():
        for x, y, pi in relations():
            if 0 in pi[1:]:
                a, b = pi.index(0, 1), max(pi)
                yield c.root[x], c.maps[x][a], c.root[y], c.maps[y][b]

    if not stream:
        arcs: list[list[tuple[int, int, int]]] = [[] for _ in range(size)]
        for x, a, y, b in disjunctions():
            arcs[x].append((a, y, b))
            arcs[y].append((b, x, a))

    def outgoing(v: int):
        if not stream:
            yield from arcs[v]
            return
        for x, a, y, b in disjunctions():
            if x == v:
                yield a, y, b
            if y == v:
                yield b, x, a

    values = [0] * size

    def trial(v: int, label: int) -> list[int] | None:
        tentative = values.copy()
        tentative[v] = label
        stack = [v]
        while stack:
            x = stack.pop()
            for a, y, b in outgoing(x):
                if tentative[x] == a:
                    continue
                if tentative[y] not in (0, b) or b not in c.allowed[y]:
                    return None
                if not tentative[y]:
                    tentative[y] = b
                    stack.append(y)
        return tentative

    for v in roots:
        if values[v]:
            continue
        for label in sorted(c.allowed[v]):
            extension = trial(v, label)
            if extension is not None:
                values = extension
                break
        else:
            return None
    return [c.maps[i].index(values[r]) for i, r in enumerate(c.root)]
