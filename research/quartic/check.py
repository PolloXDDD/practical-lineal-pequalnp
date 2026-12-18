"""Recompute the obstruction, degree threshold, SAT witnesses and resolution proofs."""
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
import json

from reference.dimacs import parse
from research.grammar.verify import verify
from .instance import formula, tree, files
from .calculus import closure, derive, threshold

HERE = Path(__file__).resolve().parent


def independent(f, rows):
    """Check each inequality against its clause on its whole local Boolean cube."""
    assert rows['type'] == 'ilp' and rows['n'] == f.variables
    assert len(rows['constraints']) == len(f.clauses)
    supports = set()
    for c, (ids, weights, b) in zip(f.clauses, rows['constraints']):
        assert len(set(ids)) == len(ids) == len(weights) == len(c) == 4
        assert set(ids) == {abs(x)-1 for x in c}
        assert tuple(sorted(ids)) not in supports
        supports.add(tuple(sorted(ids)))
        violated = 0
        for values in product(range(2), repeat=4):
            val = dict(zip(ids, values))
            holds = sum(a*x for a, x in zip(weights, values)) <= b
            assert holds == any(val[abs(x)-1] == (x > 0) for x in c)
            violated += not holds
        assert violated == 1
    assert len(supports) == 260
    print('distinct supports', len(supports), 'local comparisons', 16*len(supports))

    # Direct Boolean enumeration. Stop after two failures, enough for deletion tests.
    masks = [(sum(1 << (x-1) for x in c if x > 0),
              sum(1 << (-x-1) for x in c if x < 0)) for c in f.clauses]
    examples = {}
    for code in range(1 << f.variables):
        bad = None
        for i, (pos, neg) in enumerate(masks):
            if code & pos or ~code & neg:
                continue
            if bad is not None:
                break
            bad = i
        else:
            assert bad is not None, f'SAT at {code}'
            examples.setdefault(bad, code)
    assert len(examples) == len(f.clauses)
    for excluded, code in examples.items():
        model = [i+1 if (code >> i) & 1 else -i-1 for i in range(f.variables)]
        smaller = f._replace(clauses=f.clauses[:excluded] + f.clauses[excluded+1:])
        verify(smaller, model, [])
    print('UNSAT assignments checked', 1 << f.variables, 'single deletions SAT', len(examples))


def main():
    for name, content in files():
        data = (HERE/name).read_bytes()
        assert data == content.encode()
        print(name, len(data), sha256(data).hexdigest())
    f = parse((HERE/'case.cnf').read_bytes())
    independent(f, json.loads((HERE/'case.json').read_text()))
    proof = [(op, int(i)) for op, i in
             (line.split() for line in (HERE/'case.res').read_text().splitlines())]
    result = verify(f, None, proof)
    assert (result.leaves, result.resolutions, result.peak, result.width) == (341,340,5,6)
    print('resolution', result)
    print('calculus derivation', derive(f,(4,)*4))
    for d in range(4, 8):
        refuted, rank, products = closure(f, d)
        assert refuted == (d >= 7)
        if d == 4:
            assert rank == 2316
        print('degree', d, 'unit', refuted, 'basis at stop', rank, 'products', products)

    # Every ordered positive composition of total size at most nine.
    h = sha256()
    count = 0
    for g in range(1, 10):
        for sizes in product(range(1, 11-g), repeat=g):
            if sum(sizes) > 9:
                continue
            f = formula(sizes)
            d = threshold(sizes)
            cert = derive(f, sizes)
            res = verify(f, None, tree(sizes))
            h.update(str((sizes,d,cert,res)).encode())
            count += 1
    assert count == 511
    print('ordered compositions to size 9', count, 'proof pairs', h.hexdigest())

    h = sha256()
    count = 0
    for g in range(1, 9):
        for sizes in combinations_with_replacement(range(1, 10-g), g):
            if sum(sizes) > 8:
                continue
            f = formula(sizes)
            d = threshold(sizes)
            for cap in [d-1,d]:
                verdict, rank, products = closure(f,cap)
                assert verdict == (cap == d), (sizes, cap, verdict)
                h.update(str((sizes,cap,verdict,rank,products)).encode())
            count += 1
    assert count == 66
    print('unordered profiles to size 8', count, 'threshold pairs', h.hexdigest())
    print('PASS')


if __name__ == '__main__':
    main()
