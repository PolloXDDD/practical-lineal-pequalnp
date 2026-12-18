# Bounded row width does not bound sparse elimination work

Consider variables z, x1, ..., xn, in that ID order, for n >= 3.
For i=2,...,n, include the equation xi xor x(i-1) xor z = 0, and
include the n units xi = 0. The zero assignment satisfies these
constraints. Flipping just the last unit makes them inconsistent:
x1 = x2 = 0 forces z = 0, and the path forces xn = x1.

Encode each ternary parity equation by its four forbidden CNF tuples
and each unit by one clause. Identical tautological prefixes in each
file register the same variable IDs. Normalization discards the prefix,
but preserves the first-seen factor order. The two files differ only
by clause order; neither leaf projection nor the 2-SAT shortcut handles
this core. There are Theta(n log n) raw ASCII bytes.

## Exact XOR counts for the existing maximum-ID pivot rule

- **Path first:** each path equation establishes a pivot at xi. The unit
  x1 establishes the x1 pivot. Unit xi for i >= 2 walks i-1 path pivots,
  then the x1 pivot. If i is even, it leaves a z term: x2 establishes the
  z pivot and each later even unit uses it once. Total:
  n(n+1)/2 + floor(n/2) - 2 row XORs.
- **Units first:** every xi is already a pivot. Each path row uses two
  of them and is reduced to z. The first path row establishes the z
  pivot; each later row uses it once. Total: 3n-4 row XORs.

For either order the contradiction in the flipped variant can first
occur when the final unit or final path equation is incorporated,
respectively, so the same counts hold for both answers. The largest
support in either ordering has width 3. This is a quadratic-work
counterexample without any increase in row width. Counting just XORs
already separates the path-first rule from a bound linear in raw bytes
for these inputs; it is not a lower bound for other elimination rules
or all affine solvers.

## Reproduce

```sh
python3 research/sparse-exclusions/affine_order.py
```

The check compares the clause multisets, raw byte lengths, normalized
profiles, predicted XOR counts and the full raw decision path. The
small cases also use an independent brute force oracle. Sample SAT
rows (the UNSAT twin adds one minus sign and has identical XOR counts):

| n | ASCII bytes | Path first | Units first | Peak support width |
|---:|---:|---:|---:|---:|
| 16 | 848 | 142 | 44 | 3 |
| 64 | 3,729 | 2,110 | 188 | 3 |
| 256 | 16,985 | 33,022 | 764 | 3 |
| 1,024 | 71,796 | 525,310 | 3,068 | 3 |

A unit-priority pass is a natural next candidate, but this comparison
does not address what happens after all units are exhausted.

These meter readings use the original no-prepass elimination path.
The current raw adapter also applies [component projection](AFFINE-COMPONENTS.md).
