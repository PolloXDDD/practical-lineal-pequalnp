"""Independent six-name logical tests, exact path costs and earlier-pass inclusion."""
import argparse
from hashlib import sha256
import itertools
import os
from pathlib import Path
import subprocess
import tempfile

from ..word.check import direct_oracle, domains, invalid, truth
from ..word.format import encode, decode
from .program import execute, active, assemble, listing
from .solver import solve, fast

HERE = Path(__file__).resolve().parent


def criteria(f):
    induced = [c for c in f if all(abs(x) <= 6 for x in c)]
    if not truth(induced):
        return False
    identified = [[min(x, 6) if x > 0 else max(x, -6) for x in c] for c in f]
    return True if truth(identified) else None


def charge(f, direct):
    if not f:
        return 7
    # 8 per literal incl. escapes, 8 per core or last delimiter, 7 otherwise.
    # For m >= 2, each long payload uses 4m + 2 (positive) or 4m + 1 (negative).
    steps = 5
    for i, c in enumerate(f):
        steps += 8 * len(c) + 8
        if i + 1 < len(f) and any(abs(x) > 6 for x in c):
            steps -= 1
        for x in c:
            if abs(x) >= 2**31:
                m = ((2 * abs(x)).bit_length() + 30) // 31
                steps += 4 * m + 2 - int(x < 0)
    return steps + (3 if direct is True or direct is None else 4)


def profiles(quick):
    yield from domains(quick)
    # Complete ordered streams that contain a first remote name. Previously
    # checked streams without a remote name come from the shared test domains.
    def outside():
        for fields in range(1, 4 if quick else 5):
            for xs in itertools.product(range(-7, 8), repeat=fields):
                if 7 not in xs and -7 not in xs:
                    continue
                f = [[]]
                for x in xs:
                    if x:
                        f[-1].append(x)
                    else:
                        f.append([])
                yield f
    yield "ordered-with-seven", outside()

    def assignments():
        all_rows = list(itertools.product((-1, 1), repeat=6))
        forbidden = [[-i*b for i, b in enumerate(row, 1)] for row in all_rows]
        for j, row in enumerate(all_rows):
            units = [[i*b] for i, b in enumerate(row, 1)]
            yield units
            yield units + [forbidden[j]]
            yield forbidden[:j] + forbidden[j+1:]
            yield [[7, v, -7] for v in range(-6, 7) if v] + units
        yield forbidden
        # Both scan states can be followed by each escape, next sign or core name.
        for a, b in itertools.product((7, -7, 2**31, -(2**31), 2**93 + 1, -(2**93+1)), repeat=2):
            yield [[a, b, *range(1, 7), *range(-6, 0)], [a], [b]]
        for v in (2**31-1, 2**31, 2**61-1, 2**61, 2**92-1, 2**92, 2**4096):
            yield [[v], [-v]]
            yield [[v], [-5]]
            yield [[v], [-v], []]
        for v in (6, 7, 2**31, 2**1024):
            yield [[v], [-v]]
            yield [[v, -v, v]]
    yield "columns", assignments()


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser()
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--sanitize", action="store_true")
    args = parser.parse_args()
    assert (HERE / "listing.txt").read_text() == "\n".join(listing()) + "\n"
    flags = ["-std=c++17", "-Wall", "-Wextra", "-Wconversion", "-Wsign-conversion", "-Werror"]
    flags += ["-O1", "-fsanitize=address,undefined", "-fno-sanitize-recover=all"] if args.sanitize else ["-O3"]
    program = assemble()
    print("active", len(active()), "address span", len(program.code), "registers", len(program.registers))
    print("domain direct-SAT direct-UNSAT search-SAT search-UNSAT promoted digest")
    total, used = [0] * 5, set()
    wanted = active()
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as records:
        exe = str(Path(tmp) / "dual")
        subprocess.run([os.getenv("CXX", "g++"), *flags, str(HERE / "solver.cpp"), "-o", exe], check=True)
        expected = bytearray()
        for label, cases in profiles(args.quick):
            digest, counts = sha256(), [0] * 5
            for f in cases:
                data = encode(f)
                assert decode(data) == f
                target, direct, old = truth(f), criteria(f), direct_oracle(f)
                assert old is None or direct == old
                run = execute(data)
                assert target == run.answer == solve(data)
                assert fast(data) == direct and run.direct == (direct is not None)
                hist = charge(f, direct)
                assert hist <= 2 * len(data) + 9
                if run.direct:
                    assert run.steps == hist and not run.work
                else:
                    assert sum(run.hits[:program.labels["build"]]) - 2 == hist
                k = len({abs(x) for c in f for x in c})
                assert run.nodes <= (1 << (1 + max(0, k-5))) - 1
                assert run.steps <= 54 + 132 * len(data) + (17 * (len(data)//4) + 16) * run.nodes
                if len(used) < len(wanted):
                    used.update(i for i, h in enumerate(run.hits) if h)
                packet = str(len(data)).encode() + b"\n" + data
                records.write(packet)
                line = (b"SAT" if target else b"UNSAT") + (b" D\n" if run.direct else b" S\n")
                expected.extend(line)
                digest.update(packet + line + f"{run.steps} {run.nodes} {run.work}\n".encode())
                counts[2 * int(not run.direct) + int(not target)] += 1
                counts[4] += int(old is None and run.direct)
            print(label, *counts, digest.hexdigest(), flush=True)
            total = [a + b for a, b in zip(total, counts)]
        bad = 0
        for data in invalid():
            records.write(str(len(data)).encode() + b"\n" + data)
            expected.extend(b"INVALID\n")
            bad += 1
        records.seek(0)
        proc = subprocess.run([exe, "--batch"], stdin=records, stdout=subprocess.PIPE, check=True)
        assert proc.stdout == expected
    print("total", *total, "valid", sum(total[:4]), "invalid", bad)
    print("instruction coverage", len(used), "of", len(wanted))
    assert wanted == used, sorted(wanted ^ used)
    print("PASS")


if __name__ == "__main__":
    main()
