"""Build ordinary CNF, signed inequality rows and an independent resolution proof."""
from itertools import product, accumulate
from pathlib import Path
import json

from reference.dimacs import Formula, parse
from research.grammar.verify import verify


def groups(sizes):
    return [list(range(i-d+1, i+1)) for d, i in zip(sizes, accumulate(sizes))]


def formula(sizes):
    blocks = groups(sizes)
    return Formula(sum(sizes), blocks + [[-i for i in t] for t in product(*blocks)])


def tree(sizes):
    """Postorder. The next negative leaf is the lexicographically next tuple."""
    block = groups(sizes)
    leaf = len(block)

    def visit(depth):
        nonlocal leaf
        if depth == len(block):
            yield 'i', leaf
            leaf += 1
        else:
            yield 'i', depth
            for v in block[depth]:
                yield from visit(depth+1)
                yield 'r', v

    yield from visit(0)


def ilp(f):
    # A positive literal contributes x, a negative literal 1-x to a sum >= 1.
    return {'type': 'ilp', 'n': f.variables,
            'constraints': [[[abs(v)-1 for v in c], [-1 if v > 0 else 1 for v in c],
                             sum(v < 0 for v in c)-1] for c in f.clauses]}


def files():
    sizes = (4, 4, 4, 4)
    f = formula(sizes)
    cnf = f'p cnf {f.variables} {len(f.clauses)}\n'
    cnf += ''.join(' '.join(map(str, c))+' 0\n' for c in f.clauses)
    assert parse(cnf.encode()) == f
    yield 'case.cnf', cnf
    yield 'case.json', json.dumps(ilp(f), separators=(',', ':'))+'\n'
    yield 'case.res', ''.join(f'{op} {v}\n' for op, v in tree(sizes))


if __name__ == '__main__':
    for name, contents in files():
        Path(__file__).with_name(name).write_text(contents)
    print(verify(formula((4,)*4), None, tree((4,)*4)))
