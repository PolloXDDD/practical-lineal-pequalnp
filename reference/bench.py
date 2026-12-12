"""Linux end-to-end measurements. Run from the repository root."""
import argparse
import csv
import hashlib
from pathlib import Path
from statistics import median
import subprocess
import sys
import tempfile

from .check import CXX, FLAGS, HERE
from .families import deep, dense, full, star


def workloads(quick: bool):
    for make in (full, star, dense):
        for k in ((6, 10) if quick else (4, 8, 12, 16, 18)):
            for sat in (False, True):
                if make is dense:
                    nodes = 2**k + 1 + int(sat)
                    flips = 2 ** (k - 1)
                else:
                    nodes = 2 ** (k + 1) - 1 if make is full else 2**k + 2 * k - 1
                    flips = nodes // 2
                yield make.__name__, k, sat, make(k, sat), nodes, flips
    for k in ((2000,) if quick else (1024, 4096, 16384, 65536, 262144)):
        yield "deep", k, True, deep(k), k + 1, 0


def measure(work: Path, trials: int, quick: bool) -> None:
    for target in ("measure", "prefix"):
        subprocess.run([CXX, *FLAGS, "-O3", "-DNDEBUG", str(HERE / f"{target}.cpp"),
                        "-o", str(work / target)], check=True)
    runtimes = [("Python", [sys.executable, "-m", "reference.prefix"]),
                ("C++", [str(work / "prefix")])]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("family", "k", "answer", "n", "sha256", "nodes", "clauses", "literals",
                     "flips", "runtime", "trial", "wall_ns", "user_us", "system_us", "rss_kib"))
    for name, k, sat, data, nodes, flips in workloads(quick):
        answer = "SAT" if sat else "UNSAT"
        checksum = hashlib.sha256(data).hexdigest()
        reports = []
        for _, command in runtimes:
            result = subprocess.run(command + ["--counts"], input=data, capture_output=True,
                                    cwd=HERE.parent, check=True)
            reports.append(result.stdout.decode("ascii").split())
        if reports[0] != reports[1] or reports[0][0] != answer:
            raise AssertionError((name, k, reports))
        actual_nodes, clauses, literals, actual_flips = map(int, reports[0][1:])
        if (actual_nodes, actual_flips) != (nodes, flips):
            raise AssertionError((name, k, reports[0]))
        if name == "deep" and (clauses, literals) != (2 * (k + 1), 3 * k + 1):
            raise AssertionError((name, k, reports[0]))
        with (work / "case.cnf").open("w+b") as source:
            source.write(data)
            for trial in range(1, trials + 1):
                for runtime, command in (runtimes if trial % 2 else reversed(runtimes)):
                    source.seek(0)
                    sample = subprocess.run([str(work / "measure"), *command], stdin=source,
                                            capture_output=True, cwd=HERE.parent, check=True)
                    if sample.stdout.decode("ascii").strip() != answer:
                        raise AssertionError((name, k, runtime, sample.stdout))
                    wall, user, system, rss = map(int, sample.stderr.split())
                    writer.writerow((name, k, answer, len(data), checksum, nodes, clauses, literals,
                                     flips, runtime, trial, wall, user, system, rss))
        sys.stdout.flush()


def summarize(trials: int, quick: bool) -> None:
    """Check workload identities, predicted visits and run multiplicities."""
    rows = {}
    for row in csv.DictReader(sys.stdin):
        key = row["family"], int(row["k"]), row["answer"], row["runtime"], int(row["trial"])
        if key in rows:
            raise ValueError(("duplicate sample", key))
        rows[key] = row
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("family", "k", "answer", "n", "python_ms", "cpp_ms",
                     "python_rss_kib", "cpp_rss_kib"))
    for name, k, sat, data, nodes, flips in workloads(quick):
        answer = "SAT" if sat else "UNSAT"
        signature = hashlib.sha256(data).hexdigest(), len(data), nodes, flips
        times, peaks = [], []
        events = set()
        for runtime in ("Python", "C++"):
            samples = [rows.pop((name, k, answer, runtime, i)) for i in range(1, trials + 1)]
            for row in samples:
                if (row["sha256"], int(row["n"]), int(row["nodes"]), int(row["flips"])) != signature:
                    raise ValueError(("incorrect input hash, length or event count", row))
                events.add((int(row["clauses"]), int(row["literals"])))
            times.append(f"{median(int(r['wall_ns']) for r in samples) / 1e6:.3f}")
            peaks.append(median(int(r["rss_kib"]) for r in samples))
        if len(events) != 1:
            raise ValueError(("inconsistent event counts", name, k, answer))
        writer.writerow((name, k, answer, len(data), *times, *peaks))
    if rows:
        raise ValueError(("unexpected samples", list(rows)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--quick", action="store_true")
    parser.add_argument("--summary", action="store_true", help="validate and summarize a CSV on stdin")
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("need at least one trial")
    if args.summary:
        return summarize(args.trials, args.quick)
    if not sys.platform.startswith("linux"):
        parser.error("the benchmark uses Linux wait4 and KiB peak-RSS reporting")
    (HERE / "build").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=HERE / "build") as work:
        measure(Path(work), args.trials, args.quick)


if __name__ == "__main__":
    main()
