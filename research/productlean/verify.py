"""Audit all public theorems in the local proof from a fresh build."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"


def main():
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    pin = (FORMAL / "lean-toolchain").read_text().strip().split(":v")[1]
    if f"version {pin}," not in version:
        raise SystemExit("wrong Lean version")
    print(version)
    with tempfile.TemporaryDirectory() as tmp:
        def lean(folder, *command, source=None):
            r = subprocess.run(["lean", *command], cwd=folder, env=dict(os.environ, LEAN_PATH=tmp),
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, input=source, text=True)
            if r.returncode or "warning:" in r.stdout or "depends on axioms:" in r.stdout:
                raise SystemExit(r.stdout or "Lean failed")
            return r.stdout.strip()

        names = []
        for root, name in ((FORMAL, "Search"), (HERE, "Product"), (HERE, "Cube"), (HERE, "Threshold")):
            text = (root / (name + ".lean")).read_text()
            if re.search(r"\b(?:sorry|admit|axiom)\b", text):
                raise SystemExit("unexpected placeholder or declaration")
            lean(root, "-o", str(Path(tmp) / (name + ".olean")), name + ".lean")
            if root == HERE:
                prefix = "Transversal.Profile." if name == "Threshold" else "Transversal."
                found = re.findall(r"^theorem (\w+)", text, re.MULTILINE)
                if not found:
                    raise SystemExit("missing theorem declarations")
                names.extend(prefix + n for n in found)
        commands = ["import Cube", "import Threshold"] + [f"#print axioms {n}" for n in names]
        report = lean(HERE, "--stdin", source="\n".join(commands) + "\n")
        if report.splitlines() != [f"'{n}' does not depend on any axioms" for n in names]:
            raise SystemExit(report)
        print(report)
        print("PASS", len(names))


if __name__ == "__main__":
    main()
