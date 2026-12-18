"""A constructive tree-like extended resolution grammar for doubled XOR cycles."""
from dataclasses import dataclass
import sys

from reference.dimacs import Formula, parse
from .verify import verify


@dataclass
class Certificate:
    model: list[int] | None
    gates: list[tuple[int, int]]
    proof: list[tuple[str, int]]


def expand(f, gates):
    """Extension i is fresh, equal to the disjunction of two earlier literals."""
    k = f.variables
    rows = list(f.clauses)
    for a, b in gates:
        if any(type(t) is not int or not 0 < abs(t) <= k for t in (a,b)):
            raise ValueError("invalid gate input")
        k += 1
        rows.extend([[-k,a,b],[k,-a],[k,-b]])
    return Formula(k,rows)


def verify_er(f, cert):
    if cert.model is not None and cert.gates:
        raise ValueError("SAT model must concern the source")
    return verify(expand(f,cert.gates),cert.model,cert.proof)


def recognize(f):
    """Any wire and label names, ordered triples, any order of the four signs."""
    if len(f.clauses) % 8 or len(f.clauses)<16:
        return None
    d = len(f.clauses)//8
    wires, following, labels, bias = [], [], [], []
    taken = bytearray(f.variables+1)
    for i in range(2*d):
        quartet = f.clauses[4*i:4*i+4]
        if len(quartet[0]) != 3:
            return None
        names = tuple(map(abs,quartet[0]))
        x,y,z = names
        if taken[x]:
            return None
        taken[x] = 1
        wires.append(x)
        following.append(y)
        labels.append(z)
        used = 0
        for c in quartet:
            if tuple(map(abs,c)) != names:
                return None
            mask = sum(int(v<0) << j for j,v in enumerate(c))
            used |= 1 << mask
        # Four distinct rows forbid either all even or all odd assignments.
        if used not in (0x69,0x96):
            return None
        bias.append(int(used==0x69))
    if following != wires[1:]+wires[:1] or labels[:d] != labels[d:]:
        return None
    if any(taken[z] for z in labels):
        return None
    return wires,labels,bias


def template(rows, indices, private, prev, nxt):
    """Derive (-prev OR nxt) by eliminating nine private variables.

    prev and nxt are signed literals. The target is falsified at the root.
    All other leaves are original or extension clauses. This intentionally
    small brute-force compiler uses only the constant-size local neighborhood.
    """
    false = {-prev,nxt}

    def prove(j):
        for index in indices:
            if all(x in false for x in rows[index]):
                return set(rows[index]), [("i",index)]
        if j == len(private):
            raise ArithmeticError("countermodel to transition")
        pivot = private[j]
        false.add(pivot)
        a, left = prove(j+1)
        false.remove(pivot)
        if pivot not in a:
            return a,left
        false.add(-pivot)
        b, right = prove(j+1)
        false.remove(-pivot)
        if -pivot not in b:
            return b,right
        return (a-{pivot}) | (b-{-pivot}), left+right+[("r",pivot)]

    clause, proof = prove(0)
    if clause != false:
        raise ArithmeticError("nonminimal transition")
    return proof


def compile_ring(f):
    spec = recognize(f)
    if spec is None:
        return None
    wires,labels,bias = spec
    d = len(labels)//2
    if sum(bias)%2 == 0:
        # Set all labels false and walk once.
        values = [-v for v in range(f.variables+1)]
        state = 0
        for x, b in zip(wires,bias):
            values[x] = x if state else -x
            state ^= b
        return Certificate(values[1:],[],[])
    gates = []
    eq = []
    for i in range(d):
        x, y = wires[i], wires[i+d]
        a = f.variables + 3*i + 1
        gates.extend([(x,y),(-x,-y),(-a,-(a+1))])
        eq.append(a+2)

    rows = expand(f,gates).clauses
    proof = []
    for start in (eq[0],-eq[0]):
        prev = start
        for i in range(d):
            j = (i+1) % d
            nxt = eq[j] if ((prev>0) ^ bias[i] ^ bias[i+d]) else -eq[j]
            base, other = 8*d+9*i, 8*d+9*j
            local = [*range(4*i,4*i+4), *range(4*(i+d),4*(i+d)+4),
                     *range(base,base+9), *range(other,other+9)]
            private = [wires[i],wires[i+d],eq[i]-2,eq[i]-1,
                       labels[i],wires[j],wires[j+d],eq[j]-2,eq[j]-1]
            proof.extend(template(rows,local,private,prev,nxt))
            if i:
                proof.append(("r",prev))
            prev = nxt
    proof.append(("r",-eq[0]))
    return Certificate(None,gates,proof)


if __name__ == "__main__":
    source = parse(sys.stdin.buffer.read())
    cert = compile_ring(source)
    if cert is None:
        print("OUTSIDE")
    else:
        verify_er(source,cert)
        print("SAT" if cert.model is not None else "UNSAT")
        if cert.model is not None:
            print("v",*cert.model,0)
        for pair in cert.gates:
            print("or",*pair)
        for op,arg in cert.proof:
            print(op,arg)
