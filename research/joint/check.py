"""Reproducible differential checks for solver.py and the C++17 counterpart."""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from random import Random
import subprocess
from tempfile import TemporaryDirectory

from reference.check import CXX, FLAGS, independent_parse, lexical, ordered, subsets, truth_table
from reference.dimacs import parse
from .cnf import Builder, and_block, xor_block
from .families import cycle, ternary, triangles, twins
from .flow import encode, graph
from .recognize import decide_flow
from .solver import Stats, report, solve

HERE = Path(__file__).resolve().parent
SEED = 271828


def signed_blocks():
    for fn in (and_block, xor_block):
        for triple in product((-3, -2, -1, 1, 2, 3), repeat=3):
            block = fn(*triple)
            yield Builder(3, block).dimacs()
            for signs in product((-1, 1), repeat=3):
                yield Builder(3, block + [[i*s] for i, s in enumerate(signs, 1)]).dimacs()


def random_cases():
    rng = Random(SEED)
    for _ in range(500):
        k = rng.randrange(1, 7)
        g = Builder(k)
        for _ in range(rng.randrange(1, 6)):
            g.clauses.append([rng.choice((-1, 1)) * rng.randrange(1, k + 1)
                              for _ in range(rng.randrange(1, 6))])
        yield g.dimacs()
    for _ in range(500):
        g = Builder(rng.randrange(1, 5))
        for _ in range(rng.randrange(2, 7)):
            a, b = (rng.choice((-1, 1)) * rng.randrange(1, g.nvars + 1) for _ in range(2))
            g.gate(rng.choice(("and", "xor")), a, b)
        for _ in range(rng.randrange(1, 6)):
            g.force(rng.randrange(1, g.nvars + 1), rng.randrange(2))
        yield g.dimacs()


def domains():
    yield "lexical", lexical(), 17
    yield "ordered_k2_m3", ordered(2, 3), 10
    yield "binary_k3_subsets", subsets(3, (2,)), 20
    yield "ternary_k3_subsets", subsets(3, (3,)), 17
    yield "signed_blocks", signed_blocks(), 9
    yield "random", random_cases(), 101


def packet(data: bytes) -> bytes:
    return f"{len(data)}\n".encode() + data


def compare(binary: Path, flags: list[str], batch: bytes, expected: list[str]):
    got = subprocess.check_output([str(binary), "--batch", *flags], input=batch)
    lines = got.decode().splitlines()
    assert len(lines) == len(expected)
    for i, (a, b) in enumerate(zip(lines, expected)):
        if a != b:
            raise AssertionError((flags, i, a, b))


def cases(binary: Path):
    for name, inputs, period in domains():
        batch = bytearray()
        outputs = [[], []]
        digest = sha256()
        results = Counter()
        for i, data in enumerate(inputs):
            expected = independent_parse(data)
            item = packet(data)
            batch.extend(item)
            digest.update(item)
            if expected is None:
                try:
                    parse(data)
                except ValueError:
                    pass
                else:
                    raise AssertionError(data)
                for lines in outputs:
                    lines.append("INVALID")
                results["invalid"] += 1
                continue
            parsed = parse(data)
            assert parsed == expected
            truth = truth_table(expected)
            results["sat" if truth else "unsat"] += 1
            dimension = 0
            for approx, lines in zip((False, True), outputs):
                stats = Stats()
                value = solve(parsed, stats=stats, approximate=approx)
                assert value == truth, (name, data)
                if not approx:
                    dimension = stats.dimension
                assert stats.packing <= dimension <= stats.dimension <= 2 * stats.packing
                if approx:
                    assert stats.dimension == 2 * stats.packing
                assert stats.cells <= 1 << stats.dimension
                if i % period == 0:
                    slow = Stats()
                    assert solve(parsed, stats=slow, sparse=True, approximate=approx) == truth
                    assert slow == stats, (name, data, slow, stats)
                    results["sparse"] += int(not approx)
                lines.append(report(value, stats))
                digest.update((lines[-1] + "\n").encode())
        for flags, lines in zip(([], ["--approximate"]), outputs):
            compare(binary, ["--stats", *flags], batch, lines)
        print(name, *(f"{k}={results[k]}" for k in ("sat", "unsat", "invalid", "sparse")),
              digest.hexdigest(), flush=True)


def flow_cases(binary: Path):
    g = encode([(0, 1), (1, 2)], [0, 1, 1])
    batch = bytearray()
    expected = []
    for c in g.clauses:
        for i, old in enumerate(c):
            for new in range(-g.nvars, g.nvars + 1):
                if new in (0, old):
                    continue
                c[i] = new
                data = g.dimacs()
                d = decide_flow(parse(data).clauses)
                batch.extend(packet(data))
                expected.append("OTHER" if d is None else "SAT" if d else "UNSAT")
            c[i] = old
    compare(binary, ["--flow-only"], batch, expected)
    print("flow mutations", len(expected), "recognized", len(expected) - expected.count("OTHER"))
    small = []
    for edges, n in (([(0, 1)], 2), ([(0, 1), (2, 1)], 3), ([(0, 1), (2, 3)], 4)):
        for charges in product(range(3), repeat=n):
            data = encode(edges, list(charges)).dimacs()
            f = parse(data)
            want = truth_table(f)
            for recognize in (False, True):
                stats = Stats()
                assert solve(f, stats=stats, recognize=recognize) == want
                assert stats.flow == recognize
                small.append((data, report(want, stats)))
    for j, flags in enumerate((["--no-flow"], [])):
        compare(binary, ["--stats", *flags], b"".join(packet(d) for d, _ in small[j::2]),
                [text for _, text in small[j::2]])
    print("small flow cases, with and without recognition", len(small) // 2)
    for charge in (0, 1):
        data = encode(graph(480, 21, 17), [charge] + [0]*479).dimacs()
        text = report(charge == 0, Stats(flow=True))
        got = subprocess.check_output([str(binary), "--stats"], input=data).decode().strip()
        assert got == text
        print("large flow", len(data), sha256(data).hexdigest(), text)


def structured(binary: Path) -> None:
    for approx in (False, True):
        batch = bytearray()
        lines = []
        for fn in (cycle, ternary):
            for r in range(3, 8 if approx else 12):
                for sat in (False, True):
                    data = fn(r, sat).dimacs()
                    f = parse(data)
                    stats = Stats()
                    assert solve(f, approximate=approx, stats=stats) == sat
                    m = 2 * r + (1 if sat else 2)
                    hits = (2 * 4**r + 1) // 3 if sat else 4**r
                    assert stats == Stats(products=m if fn is cycle else 4*m,
                                          pair=0 if fn is cycle else 2*m,
                                          packing=r, dimension=2*r if approx else r,
                                          cover_nodes=int(not approx), tight_checks=int(not approx),
                                          cells=hits if approx else 2**r)
                    if r == (7 if approx else 11):
                        print(fn.__name__, "r", r, "bytes", len(data),
                              "budget", 2*len(data)+10, report(sat, stats))
                        assert stats.cells > 2*len(data)+10
                    batch.extend(packet(data))
                    lines.append(report(sat, stats))
        for r in range(1, 6):
            data = triangles(r).dimacs()
            stats = Stats()
            assert solve(parse(data), approximate=approx, stats=stats)
            assert stats.dimension == 2*r and stats.packing == r and stats.cells == 1
            assert stats.cover_nodes == (0 if approx else (9**r - 8*r + 15) // 16)
            assert stats.tight_checks == (0 if approx else (9**r + 15) // 24)
            if r == 5:
                print("triangles r", r, "bytes", len(data), report(True, stats))
            batch.extend(packet(data))
            lines.append(report(True, stats))
        for r in (1, 2, 4, 16, 64):
            for sat in (False, True):
                data = twins(r, sat).dimacs()
                stats = Stats()
                assert solve(parse(data), approximate=approx, stats=stats) == sat
                assert stats.pair == r - int(sat) and stats.cells == int(sat)
                if r == 64:
                    print("twins r", r, "bytes", len(data), report(sat, stats))
                batch.extend(packet(data))
                lines.append(report(sat, stats))
        compare(binary, ["--stats", *(["--approximate"] if approx else [])], batch, lines)
        print("structured", "packed" if approx else "minimum", len(lines), flush=True)


def main() -> None:
    if not __debug__:
        raise SystemExit("run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    print("seed", SEED)
    with TemporaryDirectory() as work:
        binary = Path(work) / "joint"
        flags = (["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                  "-fno-sanitize-recover=all", "-no-pie"] if args.sanitize else ["-O2"])
        subprocess.run([CXX, *FLAGS, *flags, str(HERE / "solver.cpp"), "-o", str(binary)], check=True)
        cases(binary)
        flow_cases(binary)
        structured(binary)
        print("C++ decisions and counters matched")


if __name__ == "__main__":
    main()
