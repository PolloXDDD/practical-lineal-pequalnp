"""Gate blocks over signed, one-based DIMACS literals. No solver dependency."""
from dataclasses import dataclass, field


def and_block(a: int, b: int, z: int) -> list[list[int]]:
    """z = a AND b."""
    return [[-z, a], [-z, b], [z, -a, -b]]


def xor_block(a: int, b: int, z: int) -> list[list[int]]:
    """z = a XOR b."""
    return [[a, b, -z], [-a, -b, -z], [a, -b, z], [-a, b, z]]


@dataclass
class Builder:
    nvars: int
    clauses: list[list[int]] = field(default_factory=list)
    gates: list[tuple[str, int, int]] = field(default_factory=list)

    def gate(self, op: str, a: int, b: int) -> int:
        if not (1 <= abs(a) <= self.nvars and 1 <= abs(b) <= self.nvars):
            raise ValueError("gate precedes its input")
        block = {"and": and_block, "xor": xor_block}[op]
        self.nvars += 1
        self.clauses.extend(block(a, b, self.nvars))
        self.gates.append((op, a, b))
        return self.nvars

    def force(self, a: int, bit: int) -> None:
        self.clauses.append([a if bit else -a])

    def dimacs(self) -> bytes:
        lines = [f"p cnf {self.nvars} {len(self.clauses)}\n"]
        for clause in self.clauses:
            lines.append("".join(f"{lit} " for lit in clause) + "0\n")
        return "".join(lines).encode("ascii")

    def extend(self, primary: list[int]) -> list[int]:
        """Compute all gates. Index zero is a sentinel in the returned list."""
        if len(primary) + len(self.gates) != self.nvars:
            raise ValueError("wrong number of primary bits")
        values = [0] + primary
        for op, a, b in self.gates:
            x, y = (values[abs(t)] ^ (t < 0) for t in (a, b))
            values.append((x & y) if op == "and" else (x ^ y))
        return values

    def accepts(self, values: list[int]) -> bool:
        return all(any(values[abs(t)] == (t > 0) for t in c) for c in self.clauses)
