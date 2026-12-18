"""Exact row-overlap reduction for explicit GF(2) equations."""

from collections import defaultdict


def overlap_reduce(rows, meter):
    """Replace near-identical rows by differences, then contract binary XORs."""
    signatures = {}
    adjacency = [[] for _ in rows]
    for i, (scope, _) in enumerate(rows):
        if not 3 <= len(scope) <= 4:
            continue
        for v in scope:
            key = frozenset(scope - {v})
            j = signatures.setdefault(key, i)
            meter["signatures"] += 1
            if j != i:
                adjacency[i].append(j)
                adjacency[j].append(i)

    # A root row plus the differences along a tree generates the same rows.
    wide = []
    links = defaultdict(list)

    def emit(scope, rhs):
        if len(scope) > 2:
            wide.append((scope, rhs))
        elif scope:
            v, *rest = scope
            w = rest[0] if rest else None  # dummy fixed to 0
            links[v].append((w, rhs))
            links[w].append((v, rhs))
        elif rhs:
            wide.append((set(), 1))

    seen = bytearray(len(rows))
    for root, (scope, rhs) in enumerate(rows):
        if seen[root]:
            continue
        seen[root] = 1
        emit(scope, rhs)
        stack = [root]
        while stack:
            i = stack.pop()
            a, b = rows[i]
            for j in adjacency[i]:
                if seen[j]:
                    continue
                seen[j] = 1
                stack.append(j)
                c, d = rows[j]
                emit(a ^ c, b ^ d)
                meter["tree_differences"] += 1
    meter["anchor_entries"] = sum(len(scope) for scope, _ in wide)

    labels = {}
    for root in (None, *links):
        if root in labels:
            continue
        labels[root] = root, 0
        stack = [root]
        while stack:
            v = stack.pop()
            p = labels[v][1]
            for w, rhs in links.get(v, ()):
                label = root, p ^ rhs
                if w not in labels:
                    labels[w] = label
                    stack.append(w)
                elif labels[w] != label:
                    return [(set(), 1)], labels

    residual = []
    for scope, rhs in wide:
        support = set()
        for v in scope:
            root, offset = labels.get(v, (v, 0))
            rhs ^= offset
            if root is not None:
                support ^= {root}
        if support or rhs:
            residual.append((support, rhs))
    return residual, labels
