"""Dense graph minors and extreme sensitivity boundaries for the loss pass."""
import itertools


def xor3(w, z, p, rhs):
    return [[-x if bit else x for x, bit in zip((w,z,p), (a,b,a ^ b ^ rhs ^ 1))]
            for a,b in itertools.product(range(2), repeat=2)]


def grid(m, sat):
    """m^2 cyclic links with a square grid minor."""
    if m < 2:
        raise ValueError("side too small")
    g = m * m
    out = []
    z = lambda i: 2 * (i % g) + 2
    for i in range(g):
        w, p = 2*i+1, z(i+m)
        bit = (i*17+11) % 2
        out += xor3(w, z(i), p, bit)
        out += xor3(w, z(i+1), p, bit ^ int(not sat and not i))
    return out


def clique(k, sat):
    """All catalysts available at every link. The z vertices form a clique."""
    if k < 3:
        raise ValueError("size too small")
    w, out = k, []
    for i in range(1,k+1):
        j = i % k + 1
        for p in range(1,k+1):
            if p not in (i,j):
                w += 1
                out += xor3(w,i,p,0)
                out += xor3(w,j,p,int(not sat and i == 1))
    return out


def biased(p, q):
    return [[1] for _ in range(p)] + [[-1] for _ in range(q)]
