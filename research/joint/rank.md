# Rank with a linear workspace

The [joint solver](joint.md) offers a Python-only `--sparse` variant.
Original gate forms, added consequences and cover choices all have bounded
support before reduction. The solver stores independent rows in this
original form. For an extra test row, membership in the span is equivalent
to unchanged rank. [sparse_rank.py](sparse_rank.py) first tries ordinary
elimination with a cap on the total number of stored pivot entries. If
fill exceeds the cap it restarts from the sparse rows as follows.

## Recovering rank from a determinant

Let A be an r by c binary matrix, with one-based indices in this proof.
Let D and E be diagonal matrices with entries x^i and x^j on the row and
column sides. Consider

```text
B = D A E Aᵀ
P(t,x) = det(I + t B)
L = r(r+1)/2 + c(c+1)/2.
```

Expanding by principal minors and applying Cauchy–Binet gives the coefficient
of t^s as the sum over all s-element row and column subsets I,J of

```text
x^(sum I + sum J) det(A[I,J])².
```

Its x-degree is at most L, and the coefficient vanishes above the rank.
At positive rank s, the nonzero s-minors are exactly all pairs of row and
column bases. To see sufficiency, factor A as U V using independent columns
for U and their coordinate matrix for V. Both factors have rank s. A row
basis selects an invertible square submatrix of U and a column basis does
the same for V. Their product is the required minor.

The minimum index-sum row basis is unique. Greedily scanning rows in order,
the i-th accepted row comes no later than the i-th row of any other basis,
since each prefix supplies its full rank. Any other basis differs strictly
in at least one position. The same holds for columns. Thus the least
x-degree term of the rank coefficient occurs exactly once and survives
binary cancellation.

Choose a binary extension field with 2^e > L elements, using the smallest
positive such e. Irreducible binary polynomials exist in every positive
degree. The code enumerates monic odd candidates and excludes every divisor
of positive degree at most e/2. Multiplication uses shifts, XOR and modular
reduction. Integer representations 0 through L give distinct field points.
A nonzero polynomial of degree at most L cannot vanish at all of them.
At zero B is zero, so evaluating the other L points and taking the largest
nonzero t-degree, initialized to zero, determines the rank exactly. Reaching
min(r,c) permits early exit.

## Streaming the determinant

Fix one field point. Extend a trailing principal block C of B by one
leading row and column, writing the new block as [a b / d C]. In the
formal series ring the Schur complement identity in characteristic two
multiplies the old determinant by

```text
1 + ta + t² b (I+t C)^(-1) d
= 1 + ta + t² bd + t³ bCd + t⁴ bC²d + ...
```

The inverse exists since the constant matrix is the identity. Keep only
terms through the enlarged block size since the determinant degree cannot
exceed it. To generate these coefficients, apply the enlarged block to
the first unit vector. Its first coordinate is a. Zero that coordinate
and multiply again to read bd, then repeat to read bCd and subsequent
terms. Each action of B uses the original sparse matrix twice with the
two diagonal scalings. The code zeros excluded leading indices and keeps
only the current vector, powers, coefficients and truncated product.

## Accounting

For the solver r, c and the total number of input entries are O(n). Field
elements have O(log(n+2)) bits, possibly more than one machine word, but
a constant number of words. Shift-and-reduce multiplication takes
O(log(n+2)) word operations. Testing field candidates by trial division
takes O(n³ log(n+2)) operations. Each field point takes O(n²) sparse
matrix-vector products of O(n log(n+2)) operations each and O(n³) field
operations for convolutions. Thus the restart takes O(n⁵ log(n+2)) time
and O(n) words. The preliminary capped elimination also fits this bound.

The sparse solver regenerates the projected relations for each propagation
scan. A stream needs O(n²) rank or membership queries. At most O(n) trials
each cause O(n) scans. Including the separate saturation and cover operations,
O(n⁹ log(n+2)) per search node or cell is a conservative algorithmic bound.
Only one stream, a constant number of independent row lists, the linear
branch trail and linear auxiliary arrays need coexist. The bounds allow
O(n)-bit event counters. They do not treat a whole dense row as one word.

[check_linear.py](check_linear.py) compares 839 matrix ranks against full
span enumeration, including 823 forced restarts. It also compares exact and
approximate covers against all subspaces on its specified finite domains,
sampling the streaming implementation. See [the output](check_linear.txt).
