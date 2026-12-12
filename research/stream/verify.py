"""Build Stream.lean against the reference semantics and verify all axiom reports."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parent.parent / "formal"


def main():
    pin = (FORMAL / "lean-toolchain").read_text().strip().split(":v")[1]
    version = subprocess.check_output(["lean", "--version"], text=True).strip()
    if f"version {pin}," not in version:
        raise RuntimeError(version)
    print(version)
    source = (HERE / "Stream.lean").read_text()
    if re.search(r"\b(?:sorry|admit|axiom)\b", source):
        raise ValueError("unexpected declaration or placeholder")
    names = re.findall(r"^theorem (\w+)", source, re.MULTILINE)
    with tempfile.TemporaryDirectory() as directory:
        env = dict(os.environ, LEAN_PATH=directory)
        for where, name in ((FORMAL, "Search"), (HERE, "Stream")):
            report = subprocess.check_output(
                ["lean", "-o", str(Path(directory) / f"{name}.olean"), f"{name}.lean"],
                env=env, cwd=where, text=True)
            if "warning:" in report or "depends on axioms:" in report:
                raise RuntimeError(report)
        audit = "import Stream\n" + "".join(f"#print axioms StreamSAT.{x}\n" for x in names)
        result = subprocess.run(["lean", "--stdin"], env=env, cwd=HERE,
                                input=audit, text=True, capture_output=True, check=True)
        expected = [f"'StreamSAT.{x}' does not depend on any axioms" for x in names]
        if result.stdout.splitlines() != expected:
            raise RuntimeError(result.stdout)
        print(result.stdout, end="")
        print(f"PASS  {len(names)} public theorems checked, no axiom dependencies")


if __name__ == "__main__":
    main()
