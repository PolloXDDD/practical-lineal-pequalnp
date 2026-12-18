"""Project columns of occurrence at most two from explicit GF(2) rows."""
from collections import defaultdict


def project_low_degree(rows, meter):
    """Return equations on the retained variables with identical extendability."""
    dummy = len(rows)
    occurrences = defaultdict(list)
    for i, (scope, _) in enumerate(rows):
        meter["input_entries"] += len(scope)
        for v in scope:
            occurrences[v].append(i)

    neighbors = [[] for _ in range(dummy + 1)]
    for ids in occurrences.values():
        if len(ids) <= 2:
            i = ids[0]
            j = ids[1] if len(ids) == 2 else dummy
            neighbors[i].append(j)
            neighbors[j].append(i)
            meter["graph_edges"] += 1

    seen = bytearray(dummy + 1)
    for root in range(dummy, -1, -1):  # Unconstrained component first.
        if seen[root]:
            continue
        seen[root] = 1
        stack = [root]
        residual = set()
        rhs = 0
        while stack:
            i = stack.pop()
            for j in neighbors[i]:
                if not seen[j]:
                    seen[j] = 1
                    stack.append(j)
            if root != dummy:
                scope, b = rows[i]
                rhs ^= b
                for v in scope:
                    meter["aggregation_visits"] += 1
                    if len(occurrences[v]) > 2:
                        if v in residual:
                            residual.remove(v)
                        else:
                            residual.add(v)
        if root != dummy and (residual or rhs):
            meter["output_entries"] += len(residual)
            yield residual, rhs
