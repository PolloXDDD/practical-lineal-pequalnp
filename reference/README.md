# Exact reference search for unrestricted CNF

These programs decide both answers by false-first depth-first search on the
variables in order of first occurrence. They use linear workspace in words.
**They exceed the time target.** Even a nine-byte empty formula takes the
[scalar program](ram/prefix.ram) 304 instructions against a budget of 28.

* [Python](prefix.py) and [C++17](prefix.hpp) implement the same iterative
  search, including the order of inspections and backtracking.
* [Correctness and costs](COST.md) gives the invariants, termination proof,
  space and tight worst-case time in terms of the complete byte length.
* [The instruction ledger](ram/README.md) includes parsing, indexing,
  initialization, control flow, arithmetic, the output bit and halt.
* [Lean](../formal/README.md) proves the recursive decision and event
  bounds after decoding. The correspondence to the implementations has
  written proofs and finite cross-checks. Compiler correctness, the full
  parser and the implementation correspondence have no kernel proof here.

## Run from the repository root

Use Python 3.10 or later and a C++17 compiler on a host with ASCII-compatible
characters. These examples use a POSIX shell.

~~~sh
mkdir -p reference/build
c++ -std=c++17 -O3 reference/prefix.cpp -o reference/build/prefix
printf 'p cnf 2 2\n1 0\n-1 0\n' | python3 -m reference.prefix
printf 'p cnf 2 2\n1 0\n-1 0\n' | reference/build/prefix --counts
~~~

The outputs are `UNSAT` and `UNSAT 3 5 5 1`. Both programs read raw
[DIMACS bytes](../MODEL.md#byte-encoding) on standard input and print `SAT`
or `UNSAT`. The optional `--counts` appends nodes, inspected clauses,
inspected literals and false-to-true flips, in that order. Status 0 means
a decision and status 2 means invalid input or usage. Host resource failures
are outside this contract. Parsing does not require a machine integer for
the declared variable bound or an array indexed by it.

## Differential tests

~~~sh
python3 -m reference.check --quick
python3 -m reference.check --sanitize --lean | diff -u reference/results/check.txt -
python3 -m reference.ram.check --lean | diff -u reference/results/ram-check.txt -
python3 -m reference.ram.bench | diff -u reference/results/ram.csv -
~~~

For the full checks, put the [pinned Lean](../formal/lean-toolchain) on the
path and use a compiler with AddressSanitizer and UndefinedBehaviorSanitizer.
`CXX` selects the compiler executable. Use `python3 formal/check.py` for
the separate theorem audit. Python and Lean need no external libraries.

The [full differential run](results/check.txt) compared **626,298 records**.
The two parsers agreed with an independent byte regular-expression parser
using a name dictionary. Every valid record was checked by enumeration of
complete assignments using sets of true signed literals. The C++ batch
adapter also returned the whole decoded formula. Both hosts ran with and
without counts. On **621,247 valid records** (283,519 SAT, 337,728 UNSAT),
[Trace.lean](Trace.lean) agreed on the answer and all four event counts.
It receives normalized lists, so it does not test a Lean DIMACS parser.
The remaining 5,051 records were rejected as malformed. Records include
repetitions across domains and coincident byte replacements.

| Domain in [check.py](check.py) | Extent |
|---|---|
| Lexical | Every replacement byte 0–255 at every offset of one 20-byte seed, plus 21 fixtures including names of 5,000 digits, special whitespace, comments, missing or excess tokens and invalid numerals |
| Ordered lists | All ordered clauses of width 0–2 with repetitions and either sign. All lists of 0–4 such clauses on 0, 1 or 2 declared variables and 0–3 clauses on 3 variables |
| Subsets | All subsets of the 18 distinct unit or binary clauses on 3 variables, and all subsets of the 16 width-four clauses on 4 variables, using distinct variables within each clause |
| Sparse random | 5,000 instances with 1–10 candidate identifiers, 0–20 clauses of width 0–6, Python seed 12648430 |
| Search families | Both answers of `full` for k = 1–12, `star` for k = 3–12, `dense` for k = 2–12 |

The SHA-256 digest in each line covers the concatenation of the decimal
byte length, LF, input bytes and expected output record for each case in
order. The [generator and comparison](check.py) define the exact format.
The command-line test also checked a 100,000-decision satisfiable path on
both hosts using an analytical count, outside the truth-table run.
The [scalar tests](ram/README.md#checks) constitute a separate sample.

## End-to-end host benchmarks

~~~sh
python3 -m reference.bench > reference/build/bench.csv
python3 -m reference.bench --summary < reference/build/bench.csv
python3 -m reference.bench --summary < reference/results/bench.csv
~~~

[Raw measurements](results/bench.csv) cover 35 instances, two programs
and three fresh processes per program per instance. Each measurement uses
Linux [fork, exec and wait4](measure.cpp) with a regular file on standard
input. Elapsed time includes startup, input, parsing, search, output and
process exit. User and system CPU times are in microseconds and peak RSS in
KiB. The small launcher isolates the measured child from the Python
harness's memory high-water mark. The first runtime alternates by trial.
The event counts come from separate instrumented runs, checked against the
predicted tree sizes and each other. Timed runs have counts disabled.
The summary checks input hashes, trial identities, tree sizes and agreement
of events before computing medians.

| Family | k | Result | Bytes | Median Python ms | Median C++ ms | Median Python / C++ peak KiB |
|---|---:|---|---:|---:|---:|---:|
| full | 18 | UNSAT | 69 | 278.810 | 11.143 | 9,728 / 1,536 |
| full | 18 | SAT | 208 | 2,373.776 | 108.156 | 9,728 / 1,536 |
| star | 18 | UNSAT | 276 | 1,347.942 | 32.170 | 9,728 / 1,536 |
| star | 18 | SAT | 275 | 2,152.540 | 43.307 | 9,728 / 1,536 |
| dense | 18 | UNSAT | 85 | 282.110 | 11.203 | 9,728 / 1,536 |
| dense | 18 | SAT | 85 | 406.211 | 11.311 | 9,728 / 1,536 |
| deep | 262,144 | SAT | 1,986,074 | 1,611.274 | 64.482 | 73,276 / 24,052 |

Recorded on shared x86-64 Linux 6.18.64, Xeon Platinum 8573C, two CPU
equivalents and 8 GiB cgroup limit, CPython 3.12.14, Debian GCC 14.2.0-19
(`-std=c++17 -O3 -DNDEBUG`), Lean 4.36.0 release. Short runs include
significant process startup. Scheduling and concurrent workloads vary.
Wall times and whole-process RSS neither certify RAM operation counts nor
prove any asymptotic bound. No external SAT solver is used.
