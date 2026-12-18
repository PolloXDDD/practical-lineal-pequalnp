"""Rebuild the local Lean modules and audit their public theorems in a fresh path."""
from pathlib import Path
import os
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULES = ("Search", "Counts", "Family", "Last", "Byte", "Ram", "Digits",
           "Sensitive", "Length", "Budget", "Slope", "Scalar", "ScalarChecks", "Compact", "Blocks", "BlockSearch", "WordBounds", "Dual", "DualCost", "WalshLoss", "SignedProjection", "PairRepair")


def main():
    pin = (HERE / "lean-toolchain").read_text().strip().split(":v")[1]
    with tempfile.TemporaryDirectory() as out:
        env = dict(os.environ, LEAN_PATH=out)

        def run(*args, source=None):
            p = subprocess.run(["lean", *args], cwd=HERE, env=env, text=True,
                               input=source, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            if p.returncode or "warning:" in p.stdout or "depends on axioms:" in p.stdout:
                raise SystemExit(p.stdout or f"Lean failed with status {p.returncode}")
            return p.stdout.strip()

        version = run("--version")
        if f"version {pin}," not in version:
            raise SystemExit(f"Expected Lean {pin}, saw {version}")
        print(version)
        public = []
        for name in MODULES:
            path = HERE / f"{name}.lean"
            source = path.read_text(encoding="utf-8")
            if re.search(r"\b(?:sorry|admit|axiom)\b", source):
                raise SystemExit(f"Forbidden declaration or placeholder in {path.name}")
            # Project convention: a single namespace per module, top-level
            # theorem declarations. Transitive dependencies include private lemmas.
            (namespace,) = re.findall(r"^namespace (\w+)$", source, re.MULTILINE)
            names = re.findall(r"^theorem ([\w.']+)", source, re.MULTILINE)
            public.extend(f"{namespace}.{item}" for item in names)
            report = run("-o", str(Path(out) / f"{name}.olean"), path.name)
            print(f"Checked {path.name} ({len(names)} public theorems)")
            if report:
                print(report)

        commands = [f"import {name}" for name in MODULES]
        commands += [f"#print axioms {thm}" for thm in public]
        report = run("--stdin", source="\n".join(commands) + "\n")
        expected = [f"'{name}' does not depend on any axioms" for name in public]
        if report.splitlines() != expected:
            raise SystemExit(f"Unexpected dependency audit\n{report}")
        print(f"PASS  {len(public)} public theorems checked, no axiom dependencies")


if __name__ == "__main__":
    main()
