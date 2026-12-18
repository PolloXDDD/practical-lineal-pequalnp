# What transfers from the two Walsh leads?

## Sparse spectrum of the loss

S. Rana, R. B. Heckendorn and D. Whitley, [A Tractable Walsh Analysis
of SAT and its Implications for Genetic Algorithms](https://cdn.aaai.org/AAAI/1998/AAAI98-206.pdf),
AAAI-98, pp. 392–397. PDF SHA-256
`0f5abd909be958427420fd9febf479cd63d32eedfd7d72a244915d352d3b9c5b`.

A clause with k distinct names has at most 2^k Walsh coefficients.
Adding these clause contributions gives the index set and coefficients
of the MAXSAT objective with work proportional to the sum of those
sizes under the paper's representation. The remaining question is
optimization over the simultaneous signs. Two signs sharing the same
character cannot be chosen independently. The three signs for x, y
and x XOR y always have product +1. The present [algorithm](README.md)
performs an exact minimum over one coordinate and tracks a basis of
reachable sign differences. Its cap and explicit fallback are essential
parts of the current complexity statement.

## Modular replacement

Alexander, [Hadamard Matrices Modulo 128](https://github.com/ascendnoosphere/Stuff/blob/80eba2dbf934d773e6c0e06b559bfb1aab9b7b06/Dec12/HadamardMod.pdf),
December 12, 2026, Theorem 1.1 and Lemma 2.2. The submitted PDF
has SHA-256 `bb781f8a70cba64557d15d0c990984e2682d1aee2378189e48d6865d99bc727f`.
The theorem states a Gram congruence modulo 2^(v₂(N)+5) for 4 dividing N.
This note uses no assertion about the existence of those matrices.

The useful move in Lemma 2.2 is to check the action of a block on the
submodule the exterior can supply. All the exterior sign columns have
the required common parity. In the SAT calculation the analogous
restriction is to the actual signs of the difference span and the
actual interval of a one-variable change. These are proved directly.
A Gram congruence does not supply the inverse of an even integer
modulo 128. Even H = [[1,1],[1,−1]] maps (64,64) and (0,0) to the
same residue. The exact inverse step uses lifted, bounded integers.

## Further cross-check

[OpenGoat, L_lib_435](https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_435.lean)
relates rational XOR-matrix rank to Walsh support. Counting nonzero
characters of a function, counting the dimension of a local span over
the two-element field and bounding the time needed to optimize the
function are three different tasks. No outside proof or code is
imported into the local Lean development.
