# Product exclusion ledger

The model is the [binary scalar word machine](../word/MODEL.md). Its input
is any valid stream. Write n for all resident bytes and P for the bytes of
the initial positive groups. An encoded word costs four bytes regardless
of whether it is a delimiter, compact literal, escape or payload. A budget
of 2n therefore permits eight instructions per encoded word. The listing
has 824 instruction slots and 46 named registers, including the fallback.
This ledger concerns those instructions. Native timings and host-language
bytecodes are separate quantities.

## Direct answers

Let H = 2^29 and B = 2^31. Number the groups from j = 0. Positive group j
must consist precisely of the four ordered names 4j+1 through 4j+4. Its
positive codes are 8j+2, 8j+4, 8j+6, 8j+8. A valid exclusion chooses one
name from each of the g groups in group order and negates every choice.
Its codes are 8j+3+2d with d in {0,1,2,3}. Define Q = 4^g mathematically.

**Correctness.** If a tuple is missing, set just its chosen names true.
Every positive group holds. Each present exclusion differs in some group
and has a true negative literal there. Conversely any satisfying assignment
would allow one true name to be selected from every group. The exclusion
of this selection must be missing. Coverage already forces UNSAT even if
more clauses follow. These arguments include assignments that set several
names true per group.

**Length certificate.** For g positive, each name appears in exactly Q/4
distinct exclusions. Flipping its sign keeps the number of encoded words
unchanged, even at the escape threshold. The four-byte delimiters account
for 4g bytes of P. The complete exclusion list therefore occupies exactly

    (P - 4g) · Q/4 + 4Q = (P/4 - g + 4) · Q    bytes.

A shorter tail consisting entirely of exclusions certifies a missing tuple,
including when rows are permuted or repeated. A longer or equal tail is
checked against the Q consecutive tuples in lexicographic order with the
last digit advancing fastest. The first deviation invokes general search.
A complete ordered prefix certifies UNSAT on the spot. Thus every subset
listed once in increasing order succeeds directly, for arbitrary g. No
decision uses length alone. For example, one positive group and four copies
of its first negative singleton satisfy the length equality but are SAT.

The empty formula and a positive prefix ending at EOF return SAT.
A nonempty stream without any initial positive group goes to search.

## Parsing and safety

PC references below refer to [listing.txt](listing.txt). All guard tests,
updates and branches are part of the charges.

* PCs 0–4 initialize input offset i, group count g, expected code w and
  rem. After g groups, w = 8g+2 and rem = floor(n/4^g), computed by a
  two-bit right shift per group. Work cell j contains 8j+3.
* PCs 5–34 check ordinary groups. At group H-1 only the fourth positive
  literal crosses the escape threshold. PCs 105–125 verify this transition.
  If an escape appears earlier than expected, equality to a compact value
  cannot hold in the canonical format. PCs 35–104 handle later groups.
  The payload loop checks the low 31 bits of the difference, shifts the
  expected code down, follows the continuation flag, and requires no
  expected bits left at the end. Canonical input supplies every required
  payload and excludes a redundant final zero.
* After a failed first-literal match the program rewinds that four-byte
  probe. A valid first exclusion always begins with 3, 5, 7 or 9.
  PCs 126–136 or 153–163 branch directly to the short test if rem = 0.
  Otherwise 2g ≤ floor(log₂ n), so the shift by 2g is legal. The test
  compares floor((n-P)/4^g) with P/4-g+4. No register holds Q or the
  product in the length certificate.
* PCs 137–150 validate short compact rows. For b = 8j+3 and compact x,
  x-b passes the 64-bit mask exactly for differences 0, 2, 4 and 6.
  Even if machine words exceed 64 bits, a negative difference has
  magnitude below 2^32 and nonzero high bits within that mask.
* At PCs 164–262 the first eight positions are unrolled. A compact loop
  then runs up to the boundary base 2^32-5. That position may be compact
  or the canonical escape for 2^32+1. Later positions have a required
  escape and at least two payload words. For the first payload x, the
  mask B-7 tests that (x-b) mod B is 0, 2, 4 or 6. Adding the recovered
  difference to b before shifting handles carries into later digits.
  The high payloads receive the same exact comparison as the positives.
* A matched literal always has a following word in a valid clause. A
  mismatching delimiter, escape or extra literal exits before an unsafe
  read. After every delimiter, the next row is guarded against EOF.
  In the flattened comparison, every matched raw prefix is a prefix of
  a canonical sequence of nonzero literal words. A matching incomplete
  escape must continue and a completed literal must have a successor.
* Registers other than modular differences hold offsets, flags, bounded
  codes, 32-bit words, fixed constants or work addresses. In particular
  every expected code is at most 8g+11, with g ≤ n/20 for complete
  groups. All dynamic magnitudes fit the model's word width. Work cells
  are initialized by stores before use. The long path uses g digits, g
  offsets and a flattened row of at most P/4-g words since that row selects
  only one of four names per group. The high water mark is below n.
  The fallback restarts the [word search](../word/) independently, with
  its own initialized cells. It can reuse all these addresses.

## Common cost and short rows

Initialization costs five and output plus halt cost two. The empty input
therefore costs seven. Let C denote the following sum over positive groups.
For extended literals m counts payload words after the escape, summed
over the indicated literals in one group.

| Group | Instructions including loop jump | Budget |
| --- | ---: | ---: |
| Compact | 30 | 40 |
| Boundary | 34 + 8m | 40 + 8m |
| All extended | 38 + 8m | 40 + 8m |

Thus C ≤ 2P-2g. A nonempty positive-only stream saves its last jump and
costs C+6. Otherwise the additional first probe costs four and the split
costs eleven, reduced by eight if rem is zero. Including output the common
charge is at most C+22.

For g below H, one short row costs 1 + 8g + 5. The first term starts its
base, the last five read and check its terminator and test EOF. For t ≥ 1
exclusion rows the total is at most

    22 + 30g + (8g+6)t  ≤  10 + 40g + (8g+8)t = 2n+10.

The slack is 10g + 2t - 12 before the rem shortcut. The bound is attained
for one group and one exclusion.

For g at least H the first eight compact literals cost 40 steps, followed
by one initialization and eight steps per remaining pre-boundary literal.
The boundary costs eight for a compact choice or twelve for three words.
Four instructions initialize the long loop. Each subsequent literal with
m payloads costs 12 + 8(m-1) + 4 = 8(m+1). The terminator and EOF test cost
five. An extra jump to SAT costs one for the whole tail. This fits eight
steps per encoded word, with at least 22 steps saved per row before that
jump. The positive slack 2g already covers the common overhead beyond ten.

## Complete products with compact names

PCs 263–586 distinguish g = 1 through 6 from the longer case. Incrementing
a digit adds two, tests wrap and subtracts eight on wrap. The register
specializations use the known absolute wrap code. Other digits wrap
exactly when the new low three bits are 3. A wrap of the first digit ends
the proof. Induction on the digit vector gives the next base-four tuple
at every row and exactly Q successful rows at termination.

Across the whole enumeration there are A = Q + Q/4 + ... + 4 digit visits,
and O = A/4 = (Q-1)/3 overflows. This counts the final full carry. There
are Q/4^j visits at distance j from the right end. Here O denotes a count.

* For g ≤ 6 dispatch and initialization cost 3g. Row checks cost 4g+5.
  Each digit visit costs three plus one on overflow, and there is one
  final jump. The exact total is 23 + 33g + (4g+5)Q + 13O.
  Subtracting from 10 + 40g + (8g+8)Q gives
  7g - 13 + (4g+3)Q - 13O, positive for g ≥ 1 and Q ≥ 4.
* For g ≥ 7, dispatch and setup cost 19. Checking a row costs
  2 + 1 + 8(g-6) + 24 + 3 = 8g-18. Its last six positions are held in
  registers. The rest use the initialized digit array. Write R for the
  visits to register digits and M for the rest. Each visit costs four or
  eight, respectively, plus one for each wrap and one final jump.
  The exact total is 42 + 30g + (8g-18)Q + 4R + 8M + O.
  Since R+M = A ≤ 2Q and O ≤ A, the last three terms after the scan
  cost at most 18Q. Also 42+30g ≤ 10+40g. This fits the budget.

An arbitrary suffix can only increase n after complete coverage.
[Budget.lean](Budget.lean) checks the compact inequalities from their
symbolic charges without additional hypotheses about satisfiability.

## Complete products with extended names

PCs 587–687 build a flattened tape of canonical words starting at address
2g. Work cell g+j records the start of digit j on the tape. After each
nonterminal carry, increasing the leftmost affected digit and resetting
its suffix changes no earlier words. The old start offset of that digit is
therefore still correct. Rebuilding from it writes every changed word
and updates all affected offsets, even if the encoded length changes.
Comparisons use the newly computed end. This proves the invariant by
induction from the initial build.

Let r be the maximum word length of a selected literal. For g ≥ H,
r ≤ 6+floor(log₂ g) ≤ g/64. Indeed a code ≤ 8g+1 has at most
4+floor(log₂ g) binary digits. Even one payload per bit plus an escape
fits the first bound. The second follows on dyadic intervals from
64(6+k) ≤ 2^k for k ≥ 29, by induction.

* Setup costs two. A compact digit rebuild takes ten steps. An extended
  rebuild with m payloads takes 12+7(m-1), at most ten per encoded word.
  Exactly A digits are rebuilt overall, since the initial g replace the g
  digits visited in the final overflow, which triggers no rebuild.
  Each carry visit costs at most ten. These charges sum to at most
  10(r+1)A ≤ 20(r+1)Q.
* For L literal words, let z = floor((L-1)/8) and s = L-8z, so 1 ≤ s ≤ 8.
  The row comparison costs 5 + 51z + 2 + 8s + 3. The five set the guard
  and limits. Each block of eight uses two control operations, 48 word
  operations and one jump. The final block test costs two, the scalar
  tail eight per word and the delimiter three. Relative to 8(L+1)
  this saves 13z-2 per row.
* Since L ≥ g ≥ H, we have 13z ≥ 13(g-8)/8 ≥ g and
  g-2 ≥ 20(r+1). The saved instructions cover all carry and rebuild
  work. The positive slack covers the common overhead and setup.

This establishes the bound on both direct results even for unbounded
identifiers forced by unbounded group counts. That last case is an
asymptotic argument. The synthetic high-ordinal tests exercise local
instructions without constructing a complete product of astronomical size.

## Beyond the direct family

On a mismatch the recognizer is still linear. A failed row can pay
O(P) for its template since that template is a selection of the positive
names. Completed rows pay for their own comparisons and amortized
carries. In a prefix of u completed rows there are at most
u + floor(u/4) + ... ≤ 2u digit visits. The initial rebuild costs O(P)
and changed suffixes cost O(ru), covered by O(gu) explicit words for
long rows. Every inner scan advances an input or work position or consumes
a finite digit. The exact continuation terminates by finite branching and
backtracking. Its worst-case running time remains exponential and it uses
linear work space. The direct 2n+10 theorem makes no charge claim for a
run that enters that continuation.
