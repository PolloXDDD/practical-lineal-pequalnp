"""Polynomial reduction from arbitrary 3-CNF to guarded edge tables on trees."""
from .projection import Graph


def reduce_three(f):
    """Each clause has exactly three nonzero literals. The CNF is nonempty."""
    if not f or any(len(c) != 3 or not all(c) for c in f):
        raise ValueError("use a nonempty exact 3-CNF")
    edges = []
    tables = [[(0, ())]]  # the output bit must be true

    def vertex(parent):
        v = len(tables)
        tables.append([])
        edges.append((parent, v))
        return v

    def combine(parent, op, left, right):
        v = vertex(parent)
        left(v)
        right(v)
        # The two inputs a,b and their checksum a+b differ in two
        # positions whenever the underlying input pair differs.
        w = vertex(v)
        left(w)
        right(w)
        for a in (0, 1):
            for b in (0, 1):
                tables[v].append(((1 ^ op(a, b)) | (a << 1) | (b << 2) | ((a ^ b) << 3), ()))
                tables[w].append(((1 ^ a ^ b) | (a << 1) | (b << 2), ()))

    def fold(parent, seq, conjunction):
        if len(seq) == 1:
            if conjunction:
                fold(parent, seq[0], False)
            else:
                lit = seq[0]
                tables[vertex(parent)] = [(0, (lit,)), (1, (-lit,))]
            return
        mid = len(seq) // 2
        op = (lambda a, b: a & b) if conjunction else (lambda a, b: a | b)
        combine(parent, op,
                lambda p: fold(p, seq[:mid], conjunction),
                lambda p: fold(p, seq[mid:], conjunction))

    fold(0, f, True)
    return Graph(len(tables), edges), tables
