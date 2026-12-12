"""Independent checks on valid files. Run with python3 -m research.stream.check."""
import argparse
from hashlib import sha256
import itertools
from pathlib import Path
from random import Random
import subprocess
import tempfile

from reference.check import CXX, FLAGS, independent_parse, lexical, truth_table
from reference.dimacs import parse
from reference.families import deep, dense, encode, full, star
from research.challenge.check import compact, emit
from .machine import CODE, LABELS, REGS, execute, path_lengths

HERE = Path(__file__).resolve().parent
SEED = 0x5354524D
ALL = 2**32 - 1


def truth_columns():
    columns = [0] * 5
    for lane in range(8):
        for group, (four, five) in enumerate(((0, 0), (1, 0), (1, 1), (0, 1))):
            values = (lane & 1, lane & 2, lane & 4, four, five)
            for i, value in enumerate(values):
                if value:
                    columns[i] |= 1 << (8 * group + lane)
    return {str(i + 1).encode(): x for i, x in enumerate(columns)}


COLUMNS = truth_columns()


def predictions(data):
    # Whole lines and decimal byte strings, with no SIMD or subtraction.
    # In each clause OR the literal truth columns, then AND clause results.
    lines = [s.strip() for s in data.split(b"\n") if s.strip() and not s.strip().startswith(b"c")]
    complete = restricted = ALL
    clause, inside = 0, True
    for token in b" ".join(lines[1:]).split():
        if token == b"0":
            complete &= clause
            if inside:
                restricted &= clause
            clause, inside = 0, True
        else:
            name = token.removeprefix(b"-")
            inside &= name in COLUMNS
            values = COLUMNS.get(name, COLUMNS[b"5"])
            clause |= values if name == token else ALL ^ values
    return complete, restricted


def audit(data, trace):
    n = len(data)
    blocks = (n + 60) // 62
    assert trace.loads == blocks == trace.hits[LABELS["block"]]
    assert trace.hits[LABELS["tail"]] == 1
    assert trace.hits[LABELS["finish"]] == 1
    full_pass, core_pass = predictions(data)
    assert (trace.full, trace.core) == (full_pass, core_pass)
    assert full_pass & ~core_pass == 0
    assert (trace.fallback is None) == (bool(full_pass) or not core_pass)
    if full_pass:
        assert trace.answer
        exit_cost = 5 + 3 * (((full_pass & -full_pass).bit_length() - 1) // 8)
    elif not core_pass:
        assert not trace.answer
        exit_cost = 26
    else:
        exit_cost = 15 + 3 * (((core_pass & -core_pass).bit_length() - 1) // 8)
    assert sum(trace.hits) == 34 + blocks * 100 + exit_cost
    if trace.fallback is None:
        assert trace.steps <= blocks * 100 + 60
        if n >= 375 or (trace.answer and n >= 319):
            assert trace.steps <= 2 * n + 10
    else:
        assert trace.steps == 34 + blocks * 100 + exit_cost + trace.fallback.steps


def ordered():
    for a, b in ((1, 2), (4, 5), (1, 10), (6, 7)):
        alphabet = (a, -a, b, -b)
        clauses = [c for width in range(3) for c in itertools.product(alphabet, repeat=width)]
        for m in range(4):
            for f in itertools.product(clauses, repeat=m):
                yield encode(b, f)


def groups():
    assignments = list(itertools.product((-1, 1), repeat=5))
    for signs in assignments:
        units = [[i * s] for i, s in enumerate(signs, 1)]
        yield encode(5, units)
        yield encode(7, units + [[6], [-7]])
        yield encode(7, units + [[6], [-6]])
    # Each clause forbids one assignment. Include all, then leave one out.
    forbid = [[i * s for i, s in enumerate(signs, 1)] for signs in assignments]
    yield encode(5, forbid)
    for i in range(32):
        yield encode(5, forbid[:i] + forbid[i + 1:])


def syntax():
    for raw in lexical():
        if independent_parse(raw) is not None:
            yield raw
    stress = b"c" + bytes(i for i in range(128) if i != 10) + b"\n"
    other = b"c" * 127 + b" 0 -1 0 1 0\n"
    header = b" \r\vp\tcnf\f00001001\v000003\r\n"
    for offset in range(62):
        pad = b" " * offset
        for body in (b"-1 0 1 0 11 0", b"0 0 0", b"4 0 -5 0 5 -4 -5 0",
                     b"6 0 -7 0 1001 0", b"-1001 0\n1001 0\n0",
                     b"1\n" + other + b"-2 0 10\t0 -100\r0"):
            yield pad + header + body
            yield pad + stress + header + other + body + b"\r\nc 0 p cnf "
        yield pad + b"p cnf 0 0"
        yield pad + b"p cnf 1000 2\n" + b"10 " * 128 + b"1000 0\n-1000 0"
        yield pad + b"p cnf 1000 2\n" + b"1 " * 130 + b"0\n-1 0\n"
        yield pad + b"p cnf 1000 2\n7 " + b"1 " * 130 + b"0\n-1 0\n"


def random_valid():
    rng = Random(SEED)
    candidates = (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 20, 41, 52, 123, 5000, 1000001)
    separators = (b" ", b"\n", b"\v", b"\r\n", b"\t", b"\f", b"\n c 1 0 -1 0\n")
    for _ in range(1500):
        names = rng.sample(candidates, rng.randrange(1, 9))
        m = rng.randrange(1, 15)
        record = bytearray(f"p cnf {max(names)} {m}\n".encode())
        for _ in range(m):
            for _ in range(rng.randrange(rng.randrange(2), 9)):
                record += str(rng.choice((-1, 1)) * rng.choice(names)).encode()
                record += rng.choice(separators)
            record += b"0" + rng.choice(separators)
        yield bytes(record)


def difficult(k, sat):
    # The last name occurs in every clause. For k>5 the core is empty.
    # The SAT case forces the first k-1 variables true and the last false.
    if sat:
        return encode(k, [[*range(1, k), -k], *[[i, k] for i in range(k-1, 0, -1)], [-k]])
    return full(k, False)


def controls():
    for k in range(6, 11):
        for sat in (False, True):
            for make in (full, dense, star, difficult):
                yield make(k, sat)
    for n in range(300, 450):
        k, e = divmod(n - 21, 2)
        for first in (b"1", b"2"):
            yield emit(e, [first] + [b"1"] * k)


def large():
    # Each large case comes with a direct mathematical witness or conflict.
    k = 10_000
    yield deep(k), True
    yield encode(k, [[i, -1] for i in range(2, k+1)] + [[1]]), True
    yield encode(k, [[-i, 1] for i in range(2, k+1)] + [[-1], [1]]), False
    yield encode(k, [[i] for i in range(1, k+1)] + [[]]), False
    for n in (100_000, 100_001):
        k, e = divmod(n - 21, 2)
        for first in (b"1", b"2"):
            yield emit(e, [first] + [b"1"] * k), first == b"2"


def run(work, args):
    exe = work / "stream"
    if not args.no_native:
        opts = ["-O1", "-g", "-fsanitize=address,undefined", "-fno-omit-frame-pointer",
                "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
        subprocess.run([CXX, *FLAGS, *opts, "-mavx512f", "-mavx512bw",
                        str(HERE / "stream.cpp"), "-o", str(exe)], check=True)
    assert len(CODE) == 163
    print("front instructions", len(CODE), "registers", {k: len(v) for k, v in REGS.items()})
    paths = path_lengths()
    assert paths == {"entry": [("block", 30)],
                     "block": [("block", 100), ("block", 104), ("finish", 100), ("finish", 104)],
                     "finish": [("halt", i) for i in (5, 8, 11, 14, 26)]
                                + [("prefix", i) for i in (15, 18, 21, 24)]}
    print("cut paths", paths)
    print(f"seed={SEED} native={not args.no_native} sanitize={args.sanitize}")
    print("domain direct_UNSAT direct_SAT prefix_UNSAT prefix_SAT sha256")
    covered, tails, exits = set(), set(), set()
    with (work / "records").open("wb") as batch, (work / "answers").open("wb") as expected:
        for domain in (ordered, groups, syntax, random_valid, compact, controls, large):
            count, digest = [0] * 4, sha256()
            for item in domain():
                if domain is large:
                    raw, answer = item
                else:
                    raw, answer = item, None
                formula = independent_parse(raw)
                assert formula is not None and formula == parse(raw)
                if answer is None:
                    answer = truth_table(formula)
                t = execute(raw)
                audit(raw, t)
                assert t.answer == answer
                if domain in (compact, large):
                    assert t.fallback is None
                index = 2 * (t.fallback is not None) + answer
                count[index] += 1
                covered.update(i for i, c in enumerate(t.hits) if c)
                tails.add(len(raw) % 62)
                exits.add(sum(t.hits) - 34 - 100 * t.loads)
                frame = f"{len(raw)}\n".encode() + raw
                line = f"{int(answer)} {t.full} {t.core}\n".encode()
                digest.update(frame + line + f"{t.steps} {index}\n".encode())
                batch.write(frame)
                expected.write(line)
            print(domain.__name__, *count, digest.hexdigest(), flush=True)
    assert covered == set(range(len(CODE))) and tails == set(range(62))
    assert exits == {5, 8, 11, 14, 15, 18, 21, 24, 26}
    if not args.no_native:
        with (work / "records").open("rb") as batch:
            received = subprocess.run([str(exe), "--batch"], stdin=batch,
                                      stdout=subprocess.PIPE, check=True)
        assert received.stdout == (work / "answers").read_bytes()
        print("C++ decision and 64 lane diagnostics matched")
    for k in range(6, 11):
        for answer in (False, True):
            t = execute(difficult(k, answer))
            assert t.fallback and t.fallback.counts.nodes == 2**(k+1) - 1 - answer
    print("all 163 front instructions, 62 residues and nine exits exercised")
    print("PASS")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    flags = parser.add_mutually_exclusive_group()
    flags.add_argument("--no-native", action="store_true", help="skip the AVX-512 binary")
    flags.add_argument("--sanitize", action="store_true", help="ASan + UBSan on the C++ path")
    with tempfile.TemporaryDirectory() as folder:
        run(Path(folder), parser.parse_args())
