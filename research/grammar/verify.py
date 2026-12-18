"""Independent model and stack-resolution verifier. No projection dependencies."""
from dataclasses import dataclass


@dataclass
class Cost:
    leaves: int = 0
    resolutions: int = 0
    peak: int = 0
    width: int = 0
    symbols: int = 0
    visits: int = 0


class Clause:
    def __init__(self, k):
        self.where = [0] * (2*k+1)
        self.terms = []

    def include(self, x):
        if self.where[-x]:
            raise ValueError("tautology outside this proof format")
        if not self.where[x]:
            self.terms.append(x)
            self.where[x] = len(self.terms)

    def erase(self, x):
        j = self.where[x]
        if not j:
            raise ValueError("missing pivot")
        final = self.terms[-1]
        self.terms[j-1] = final
        self.where[final] = j
        self.where[x] = 0
        self.terms.pop()


def verify(f, model, proof):
    """Input variables are dense 1..k. Every proof row is checked on the raw input."""
    k = f.variables
    cost = Cost()
    if model is not None:
        if proof or len(model) != k or any(type(x) is not int or abs(x) != i
                                          for i, x in enumerate(model, 1)):
            raise ValueError("invalid valuation")
        if any(not any(model[abs(x)-1] == x for x in c) for c in f.clauses):
            raise ValueError("falsified clause")
        return cost

    stack = []
    depth = 0
    for op, arg in proof:
        if type(arg) is not int:
            raise ValueError("non-integer operand")
        if op == "i":
            if not 0 <= arg < len(f.clauses):
                raise ValueError("invalid clause index")
            if depth == len(stack):
                stack.append(Clause(k))
            row = stack[depth]
            for x in f.clauses[arg]:
                row.include(x)
            depth += 1
            cost.visits += len(f.clauses[arg])
            cost.leaves += 1
            cost.peak = max(cost.peak, depth)
        elif op == "r":
            if depth < 2 or not 0 < abs(arg) <= k:
                raise ValueError("illegal resolution")
            row, right = stack[depth-2:depth]
            row.erase(arg)
            right.erase(-arg)
            cost.visits += 1 + len(right.terms)
            for x in right.terms:
                row.include(x)
                right.where[x] = 0
            right.terms.clear()
            depth -= 1
            cost.resolutions += 1
        else:
            raise ValueError("unknown instruction")
        cost.width = max(cost.width, len(row.terms))
        cost.symbols += len(row.terms)
    if depth != 1 or stack[0].terms:
        raise ValueError("proof must finish with just the empty clause")
    return cost
