# Transversal CNFs and two proof systems

The three Lean modules separate a SAT decision theorem, a concrete
finite-difference argument over three residues, and an abstract lower bound
on the degree needed by a normal-form argument. Each result applies to the
definitions in its own file. The input for the SAT theorem is an ordinary
list of clauses as in [Search.lean](../../formal/Search.lean).

## Exact decision for disjoint rows

[Product.lean](Product.lean) takes a list of groups of natural-number
variable names. Each group contributes its positive clause. A transversal
chooses one variable from each group in order. Each retained transversal
contributes the negative clause on its choices. The predicate `keep`
specifies an arbitrary subset to retain.

**Transversal.criterion** proves that for pairwise disjoint groups the
formula is SAT exactly when some transversal is omitted. Given a model,
choose a true variable from each group. Its tuple cannot have been retained.
Conversely, turn on precisely the variables of an omitted tuple. Every
different tuple uses some variable outside this selection, by disjointness.
This is a witness for the original CNF, even with varying group widths.
A positive clause requires at least one true variable, so other models can
have more than one. With no groups there is a single empty tuple. With an
empty group there is an empty positive clause.

For uniform width $d$ and $g$ rows, the groups start at zero and use
successive disjoint intervals. `count` and `choicesDistinct` give $d^g$
distinct tuples. The complete instance is UNSAT by `full`. For each
single omission, `skipsOnly`, `omitted` and `omittedCount` establish the
exact deletion and its model. `fourByFour` specializes the two results to
256 tuples and 260 full clauses, with 259 clauses after any one deletion.
The variable names in the four groups are 0–3, 4–7, 8–11 and 12–15.

The decision criterion presumes this generated family. Recognizing it in
an arbitrary encoding, checking for duplicate tuples and accounting for
parsing and storage are separate algorithmic obligations. Generating the
full tuple list may itself be exponential in the group description.

## Finite differences on individual rows

[Cube.lean](Cube.lean) represents a line by its values on finite supports
of true variables. The three constructors of `F3` represent 0, 1 and 2.
The operation `plus` is explicit addition modulo three. A clause line
takes value one precisely on supports violating that clause.

For a row $R$, let $D_R(p)$ be the sum of $(-1)^{|S|}p(S)$ over
$S\subseteq R$ when the names are distinct. The recursive definition
`delta` sums over positions, also allowing repeated names. The invariant
`good` requires both identities

$$
p(S)+D_R(p)=p(\varnothing)\quad
(\varnothing\ne S\subseteq R),\qquad
\sum_R D_R(p)=p(\varnothing).
$$

For at least two nonempty disjoint rows, a forbidden transversal never
fires on these subcubes, and a positive row contributes difference one on
itself and zero on every other row. The identities add. If all differences
are zero, the line vanishes on every one-row subcube, including the
origin. Any operation preserving its zeros pointwise yields a line that
still vanishes there. This proves `invariant` for the inductive rules
`Derive`, including all identically zero lines and lifts under the zero
difference condition. The constant one violates the second identity.

`Below d` describes sums of functions each depending on fewer than $d$
variables. This includes sums of monomials of degree below $d$.
`belowLow` proves their row differences vanish on rows of at least $d$
distinct names. Each summand misses a coordinate, so the corresponding
terms cancel in pairs. Thus `boundedLift` permits, in particular,
multiplying such a line by one variable. Scalars 0, 1 and 2 are handled
by zero, reuse and addition. `fourByFourGap` combines ordinary UNSAT with
non-derivability of one in this specific semantic system. The system
applies a degree test **before** the variable multiplication. A rule that
multiplies a degree-$d$ line and then simplifies the result to degree $d$
requires its own analysis.

## Weighted threshold for abstract normal forms

[Threshold.lean](Threshold.lean) tracks a support as a predicate on
vectors of counts of variables per group. A profile hits every group
if every count is positive. A proper profile stays below each width.
The degree is the sum of the counts. `Profile.Proof` has three rules.

* Initial supports contain only hitting profiles. An empty support qualifies.
* Addition may discard any profiles and may use any surviving profiles
  in the union.
* Before a multiplication every source profile must have degree strictly
  below the cap. Multiplication leaves counts unchanged or increments one
  count by one. If a full row appears, the rule permits arbitrary reduction.
  A proper profile stays unchanged by reduction.

With $g$ groups of width at least $d$, any hitting profile containing a
full row costs at least $d+g-1$. Below that cap, the multiplication rule
therefore preserves hitting. Addition also preserves it. This is the
content of `lightProper`, `stable` and `preserves`. By `threshold`, a
derivation reaching the all-zero profile requires cap at least $d+g-1$.
`widthFour` gives 7 for four groups of width four.

For nondecreasing widths $d_1,\ldots,d_g$, `weighted` proves the cap is
at least $\max_i (d_i+g-i)$ **provided that every nonempty suffix admits
a derivation reaching its origin at that cap**. Suffix $i$ has minimum
width $d_i$ and length $g-i+1$. The recursive maximum `cost` includes
zero for the empty list. The mixed example $[2,3,7,7]$ requires 8.

### What remains outside these formalizations

The intended interpretation of the abstract calculus starts with squarefree
monomials modulo the Boolean equations. Use each positive row equation
$\prod_{x\in R}(1-x)=0$ to eliminate its full monomial in favor of
strict subsets. A disjoint row uses separate variables, and each expansion
reduces degree. Full proof-system correspondence would require formalizing
this normalization, its compatibility with multiplication, and the
restriction that fixes one choice in each leading group. The suffix
hypothesis and the support rules above are explicit. The Lean files do
not certify that correspondence, the matching upper bound, any external
implementation or any unrestricted SAT running time.

## Reproduce

Use the Lean version pinned by [lean-toolchain](../../formal/lean-toolchain)
on PATH and run from the repository root.

```sh
python3 -m research.productlean.verify | diff -u research/productlean/verify.txt -
```

The script builds Search and all three modules in a fresh temporary
directory. It checks every local theorem with Lean's transitive dependency
report, rejects warnings and compares each response to the expected
empty dependency report. [verify.txt](verify.txt) records 95 passed checks.
