"""Differential and exhaustive checks. Run with python3 -m reference.check."""
import argparse
import hashlib
import itertools as it
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

from .dimacs import Formula, parse
from .families import deep, dense, dense_length, encode, full, star
from .prefix import Counts, solve

HERE = Path(__file__).resolve().parent
CXX = os.environ.get("CXX", "c++")
FLAGS = ["-std=c++17", "-Wall", "-Wextra", "-Wconversion", "-Wsign-conversion",
         "-Wshadow", "-Werror"]
SEED = 0xC0FFEE
SPACE = rb"[ \t\r\v\f]"


def independent_parse(data: bytes) -> Formula | None:
    """Whole-line regular expressions and a dictionary, independent of the trie."""
    if re.search(rb"[\x80-\xff]", data):
        return None
    lines = [s for s in data.split(b"\n") if not re.fullmatch(SPACE + rb"*(?:c.*)?", s)]
    if not lines:
        return None
    header = re.fullmatch(rb"\s*p\s+cnf\s+([0-9]+)\s+([0-9]+)\s*", lines[0])
    if not header:
        return None
    upper, count = [g.lstrip(b"0") or b"0" for g in header.groups()]
    entries = {}
    formula = []
    clause = []
    for token in re.findall(rb"\S+", b" ".join(lines[1:])):
        if token == b"0":
            formula.append(clause)
            clause = []
        else:
            match = re.fullmatch(rb"(-?)([1-9][0-9]*)", token)
            if not match:
                return None
            sign, name = match.groups()
            if len(name) > len(upper) or name.rjust(len(upper), b"0") > upper:
                return None
            index = entries.setdefault(name, len(entries) + 1)
            clause.append(-index if sign else index)
    if clause or str(len(formula)).encode() != count:
        return None
    return Formula(len(entries), formula)


def truth_table(f: Formula) -> bool:
    """Try complete assignments without partial scans, propagation or pruning."""
    for signs in it.product((-1, 1), repeat=f.variables):
        true = {sign * i for i, sign in enumerate(signs, 1)}
        if all(not true.isdisjoint(c) for c in f.clauses):
            return True
    return False


def ordered(k: int, maximum: int):
    literals = [s * i for i in range(1, k + 1) for s in (-1, 1)]
    clauses = [c for w in range(3) for c in it.product(literals, repeat=w)]
    for m in range(maximum + 1):
        for f in it.product(clauses, repeat=m):
            yield encode(k, f)


def subsets(k: int, widths: tuple[int, ...]):
    clauses = [tuple(i * s for i, s in zip(indices, signs))
               for w in widths for indices in it.combinations(range(1, k + 1), w)
               for signs in it.product((-1, 1), repeat=w)]
    for m in range(len(clauses) + 1):
        for f in it.combinations(clauses, m):
            yield encode(k, f)


def lexical():
    seed = b"p cnf 2 2\n1 -2 0 2 0"
    for i in range(len(seed)):
        for b in range(256):
            yield seed[:i] + bytes([b]) + seed[i + 1:]
    a, b, z = b"1" * 5000, b"9" * 5000, b"0" * 5000
    yield from [
        b"", b"c no header", b"p cnf 0 0", b"p cnf 000 00\r\n",
        b"\vc\x00\r\np\tcnf\v0012\f01\r\n-12\n\tc body\n1 12\t0",
        b"p cnf 20 2\n-20 20 0 0", b"p cnf 0 0\nc\xff",
        b"p cnf 1 1\n-0", b"p cnf 1 1\n00", b"p cnf 1 1\n01 0",
        b"p cnf 1 1\n1", b"p cnf 1 1\n+1 0", b"p cnf 0 0 0",
        b"p cnf " + b + b" " + z, b"p cnf 0 " + a + b"\n0",
        b"p cnf " + z + b + b" " + z + b"2\n" + a + b" " + b + b" 0 -" + a + b" 0",
        b"p cnf " + a + b" 1\n" + b + b" 0",
        b"p cnf " + b + b" 2\n" + b + b" 0 -" + b + b" 0",
        b"p cnf 10 1\n10 1 0", b"p cnf 10 1\n1 10 -1 0",
        b"p cnf 20 1\n10 11 12 13 14 15 16 17 18 19 10 0",
    ]


def random_instances(samples: int):
    rng = random.Random(SEED)
    for _ in range(samples):
        k = rng.randrange(1, 11)
        names = rng.sample(range(1, 10**8), k)
        m = rng.randrange(21)
        formula = [[rng.choice((-1, 1)) * rng.choice(names)
                    for _ in range(rng.randrange(7))] for _ in range(m)]
        yield encode(max(names), formula)


def domains(quick: bool):
    yield "lexical", lexical()
    for k in range(3 if quick else 4):
        maximum = 3 if quick or k == 3 else 4
        yield f"ordered_k{k}_m{maximum}", ordered(k, maximum)
    if not quick:
        yield "subsets_k3_w12", subsets(3, (1, 2))
        yield "subsets_k4_w4", subsets(4, (4,))
    yield "sparse_random", random_instances(250 if quick else 5000)
    yield "full", (full(k, sat) for k in range(1, 13) for sat in (False, True))
    yield "star", (star(k, sat) for k in range(3, 13) for sat in (False, True))
    yield "dense", (dense(k, sat) for k in range(2, 13) for sat in (False, True))


def verify_case(data: bytes, domain: str, counts: Counts) -> tuple[str, str, str]:
    expected = independent_parse(data)
    try:
        parsed = parse(data)
    except ValueError:
        if expected is not None:
            raise
        return "INVALID", "", ""
    if parsed != expected:
        raise AssertionError(("parse discrepancy", data, parsed, expected))
    answer = solve(parsed, counts)
    if answer != truth_table(parsed) or solve(parsed) != answer:
        raise AssertionError(("decision discrepancy", data, answer))
    k, clauses = parsed
    occurrences = sum(map(len, clauses))
    # The additional aggregate bound on first-occurrence scans is in COST.md.
    whole_tree = 2 ** (k + 1) - 1
    scan_bound = (occurrences - k + 2 * len(clauses) + 1) * whole_tree - (k + 1)
    if not (counts.nodes + 1 <= 2 ** (k + 1)
            and counts.clauses <= counts.nodes * len(clauses)
            and counts.literals <= min(counts.nodes * occurrences, scan_bound)
            and counts.flips * 2 + 1 <= counts.nodes):
        raise AssertionError(("event bound failed", data, counts))
    if domain in ("full", "star"):
        nodes = 2 ** (k + 1) - 1 if domain == "full" else 2**k + 2 * k - 1
        if counts.nodes != nodes or 2 * counts.flips + 1 != nodes:
            raise AssertionError(("tree size discrepancy", data, counts))
    if domain == "star":
        if (any(len(set(map(abs, c))) != 2 or len(c) != 2 for c in clauses)
                or len(set(map(frozenset, clauses))) != len(clauses)
                or counts.literals < (k - 2) * (2**k - 1)):
            raise AssertionError(("star invariant failed", data, counts))
    if domain == "dense":
        if (data != dense(k, answer) or len(data) != dense_length(k)
                or counts.nodes != 2**k + 1 + int(answer)
                or counts.flips != 2 ** (k - 1)
                or counts.literals < (len(str(k)) + 1) * (2**k - 1)):
            raise AssertionError(("dense pair invariant failed", data, counts))
    canonical = str(k) + "".join(" " + str(x) for c in clauses for x in (*c, 0))
    label = "SAT" if answer else "UNSAT"
    return label, canonical, f"{label} {counts}"


def compare(command: list[str], cases: Path, expected: Path, work: Path) -> None:
    with cases.open("rb") as source, (work / "received").open("wb+") as received:
        subprocess.run(command, stdin=source, stdout=received, check=True,
                       cwd=HERE.parent / "formal", env=dict(os.environ, LEAN_PATH=str(work)))
        received.seek(0)
        with expected.open("rb") as wanted:
            for i, (a, b) in enumerate(it.zip_longest(received, wanted), 1):
                if a is None or b is None or a.rstrip(b"\r\n") != b.rstrip(b"\r\n"):
                    raise AssertionError((command[0], i, a, b))
    print(Path(command[0]).name, "matched", flush=True)


def check_cli(binary: Path, k: int) -> None:
    for command in ([str(binary)], [sys.executable, "-m", "reference.prefix"]):
        for data, args, status, expected in [
            (b"p cnf 0 0", [], 0, b"SAT"),
            (b"p cnf 0 1\n0", [], 0, b"UNSAT"),
            (b"p cnf 1 1\n-0", [], 2, b""),
            (deep(k), ["--counts"], 0, f"SAT {k + 1} {2 * (k + 1)} {3 * k + 1} 0".encode()),
        ]:
            result = subprocess.run(command + args, input=data, cwd=HERE.parent, capture_output=True)
            if result.returncode != status or result.stdout.strip() != expected:
                raise AssertionError((command, result.returncode, result.stdout, result.stderr))
    print("CLI smoke and deep(k=%d) matched" % k)


def run(args, work: Path) -> None:
    flags = FLAGS + (["-O1", "-g", "-fsanitize=address,undefined",
                      "-fno-omit-frame-pointer", "-fno-sanitize-recover=all"]
                     if args.sanitize else ["-O3"])
    for target in ("batch", "prefix"):
        subprocess.run([CXX, *flags, str(HERE / f"{target}.cpp"), "-o", str(work / target)],
                       check=True)
    print(f"seed={SEED}, quick={args.quick}, sanitize={args.sanitize}, lean={args.lean}")
    total = 0
    counts = Counts()
    with (work / "inputs").open("wb") as inputs, (work / "expected").open("wb") as expected, \
         (work / "canonical").open("wb") as canonical, (work / "events").open("wb") as events:
        for name, cases in domains(args.quick):
            digest = hashlib.sha256()
            results = dict(SAT=0, UNSAT=0, INVALID=0)
            for data in cases:
                label, normalized, report = verify_case(data, name, counts)
                packet = f"{len(data)}\n".encode() + data
                line = b"INVALID\n" if not report else f"{normalized}\t{report}\n".encode()
                digest.update(packet + line)
                inputs.write(packet)
                expected.write(line)
                if report and args.lean:
                    canonical.write((normalized + "\n").encode())
                    events.write((report + "\n").encode())
                results[label] += 1
                total += 1
            print(name, *(f"{k}={v}" for k, v in results.items()), digest.hexdigest(), flush=True)
    compare([str(work / "batch")], work / "inputs", work / "expected", work)
    if args.lean:
        subprocess.run(["lean", "-o", str(work / "Search.olean"), "Search.lean"],
                       check=True, cwd=HERE.parent / "formal",
                       env=dict(os.environ, LEAN_PATH=str(work)))
        compare(["lean", "--run", "../reference/Trace.lean"],
                work / "canonical", work / "events", work)
    check_cli(work / "prefix", 2000 if args.quick else 100000)
    print("records", total)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="smaller domains")
    parser.add_argument("--lean", action="store_true", help="rebuild Search.lean and compare decisions and event counts")
    parser.add_argument("--sanitize", action="store_true", help="enable C++ ASan and UBSan")
    args = parser.parse_args()
    (HERE / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE / "build") as work:
        run(args, Path(work))


if __name__ == "__main__":
    main()
