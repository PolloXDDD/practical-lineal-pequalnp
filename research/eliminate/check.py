"""Compare the two projection solvers, independent truth tables and partial queries."""
import argparse
from collections import Counter
from dataclasses import asdict
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from reference.check import CXX, FLAGS, independent_parse, ordered, truth_table
from reference.dimacs import parse
from reference.families import encode
from .solver import Projection

HERE = Path(__file__).resolve().parent
SEED = 0x454C494D


def guarded(k, clauses):
    """Force an interior consisting of two true auxiliaries, leaving k guards."""
    a, b = k + 1, k + 2
    prefix = [[a, b, x] for x in range(1, k + 1)] * 2 + [[a], [b]]
    return encode(k + 2, prefix + list(clauses))


def triples():
    clauses = list(product((1, -1), (2, -2), (3, -3)))
    for i in range(9):
        for core in combinations(clauses, i):
            yield guarded(3, core)
    for k in (4, 5):
        rows = list(product(*((x, -x) for x in range(1, k + 1))))
        yield guarded(k, rows)
        yield guarded(k, rows[:-1])


def weighted(count):
    """Renamed q-Horn cores. Integer weights are twice the mathematical ones."""
    rng = Random(SEED)
    for i in range(count):
        k = rng.randint(3, 5)
        weights = [rng.randrange(3) for _ in range(k)]
        options = []
        for pattern in product((-1, 0, 1), repeat=k):
            weight = sum(w if s > 0 else 2 - w for w, s in zip(weights, pattern) if s)
            if any(pattern) and weight <= 2:
                options.append([x * s for x, s in enumerate(pattern, 1) if s])
        clauses = rng.sample(options, rng.randint(1, min(len(options), 16)))
        yield guarded(k, clauses) if i % 2 else encode(k, clauses)


def random_cases(count):
    rng = Random(SEED + 1)
    for i in range(count):
        k = rng.randint(3, 7)
        clauses = []
        for _ in range(rng.randint(1, 4 * k)):
            if i % 2:
                ids = rng.sample(range(1, k + 1), 3)
            else:
                ids = [rng.randint(1, k) for _ in range(rng.randint(1, 6))]
            clauses.append([x * rng.choice((-1, 1)) for x in ids])
        yield encode(k, clauses)


def matching_cases():
    # Two disjoint demands. Each column has capacity one, despite a parallel edge.
    demands = [[1, 2, 3], [4, 5, 6]]
    pairs = [[-1, -4], [-2, -5], [-3, -6], [-1, -4]]
    for mask in range(64):
        bans = [[-x] for x in range(1, 7) if mask & (1 << (x - 1))]
        yield encode(6, demands + pairs + bans)
        # The guard occurs in two copies of each ban. Select whether it applies.
        rows = [[7, x] for (x,) in bans] * 2
        for sign in (-7, 7):
            yield encode(7, demands + pairs + rows + [[sign]])


def audit(f, solver):
    """Check every partial guard assignment, including the empty one.

    A missing guard is a reason to skip a row. Equivalently it satisfies
    either polarity for this relaxation. Test this directly on raw clauses.
    """
    count = 0
    for status in product((-1, 0, 1), repeat=len(solver.x)):
        pins = [s*x for s, x in zip(status, solver.x) if s]
        true = set(pins)
        for s, x in zip(status, solver.x):
            if not s:
                true.update((x, -x))
        active = [c for c in f.clauses if true.isdisjoint(c)]
        expected = any(all(not assignment.isdisjoint(c) for c in active)
                       for assignment in ({x*s for x, s in zip(solver.y, signs)}
                                          for signs in product((-1, 1), repeat=len(solver.y))))
        assert solver.feasible(pins) == expected, (f, pins)
        count += 1
    return count


def run(binary, name, cases, *, replay=False, matching=True, audit_period=0):
    data = list(cases)
    flags = ["--batch", "--stats"]
    if replay:
        flags.append("--replay")
    if not matching:
        flags.append("--no-matching")
    payload = b"\xff".join(data)
    output = subprocess.check_output([binary, *flags], input=payload).splitlines()
    assert len(data) == len(output)
    digest = sha256(payload)
    counts = Counter()
    for i, (frame, other) in enumerate(zip(data, output)):
        f = independent_parse(frame)
        assert f is not None and f == parse(frame)
        expected = truth_table(f)
        solver = Projection(f, matching=matching, replay=replay)
        sat = solver.decide()
        stats = solver.stats
        report = {"sat": sat, **asdict(stats)}
        assert sat == expected and report == json.loads(other), (frame, expected, report, other)
        assert not solver.path and stats.depth <= max(0, stats.guards - 2)
        assert stats.merges <= stats.guards * stats.nodes
        assert stats.nodes <= 2 ** (max(0, stats.guards - 2) + 1) - 1
        if name.startswith("weighted"):
            assert i % 2 == 0 or stats.guards == f.variables - 2
            assert stats.nodes == 1
        if name.startswith("triples"):
            assert stats.guards == f.variables - 2
        if name == "matching":
            assert stats.matching and stats.nodes == 1
            assert stats.guards == int(i >= 3 and i % 3 != 0)
        counts["sat" if sat else "unsat"] += 1
        counts["matching"] += int(stats.matching)
        counts["split"] += int(stats.splits > 0)
        counts["merged"] += int(stats.merges > 0)
        counts["replayed"] += int(stats.replays > 0)
        counts["max_nodes"] = max(counts["max_nodes"], stats.nodes)
        if audit_period and i % audit_period == 0:
            counts["partial"] += audit(f, solver)
        digest.update(other)
    assert counts["sat"] and counts["unsat"]
    if name.startswith("triples"):
        assert counts["merged"] and counts["split"]
        if replay:
            assert counts["replayed"]
    print(name, json.dumps(dict(counts), sort_keys=True), digest.hexdigest(), flush=True)


def main():
    if not __debug__:
        raise SystemExit("run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    print("seed", SEED)
    with TemporaryDirectory() as work:
        binary = Path(work) / "solver"
        opts = (["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                 "-fno-sanitize-recover=all", "-no-pie"] if args.sanitize else ["-O2"])
        subprocess.run([CXX, *FLAGS, *opts, str(HERE / "solver.cpp"), "-o", binary], check=True)
        for data, want in [(b"p cnf 0 0", b"SAT"), (b"p cnf 0 1\n0", b"UNSAT")]:
            assert subprocess.check_output([binary], input=data).strip() == want
        run(binary, "ordered_two", ordered(2, 3))
        run(binary, "matching", matching_cases(), audit_period=1)
        run(binary, "binary_only", matching_cases(), matching=False, audit_period=1)
        run(binary, "triples", triples(), audit_period=1)
        run(binary, "triples_replay", triples(), replay=True)
        run(binary, "weighted", weighted(512))
        run(binary, "weighted_replay", weighted(64), replay=True)
        run(binary, "random", random_cases(1024), audit_period=19)


if __name__ == "__main__":
    main()
