"""Enumerate the edges of a permutation-board instance. Python 3.11+, stdlib.

Usage: pass one JSON object on stdin; see README for examples. No optimization
or use of the answers to the comparison problems is needed to build the graph.
"""
import json
import sys
from itertools import combinations


def integer(x, name, lower=0):
    if type(x) is not int or x < lower:
        raise ValueError(f"{name} must be an integer >= {lower}")
    return x


def twins(n, batches):
    """Return permutations on adjacent pairs. Each batch must be a matching."""
    default = [x ^ 1 for x in range(2 * n)]
    layers = [default]
    for pairs in batches:
        straight, crossed = default[:], default[:]
        seen = set()
        for x, y in pairs:
            if x == y or not (0 <= x < n and 0 <= y < n) or x in seen or y in seen:
                raise ValueError("a layer batch is not a matching")
            seen.update([x, y])
            for i in (0, 1):
                straight[2*x+i], straight[2*y+i] = 2*y+i, 2*x+i
                crossed[2*x+i], crossed[2*y+i] = 2*y+1-i, 2*x+1-i
        layers.extend([straight, crossed])
    return layers


def clique(n, edges, target):
    """Preliminary padding, complement, isolates, one universal vertex, true twins."""
    integer(n, "n", 1)
    integer(target, "threshold")
    if target > n:
        raise ValueError("threshold must not exceed n")
    e = set()
    for x, y in edges:
        integer(x, "vertex")
        integer(y, "vertex")
        if x == y or max(x, y) >= n:
            raise ValueError("invalid simple edge")
        e.add((min(x, y), max(x, y)))
    for y in range(n, 2*n-target):
        e.update((x, y) for x in range(y))
    m = 3*n
    return twins(m, ([(x, y)] if y == m-1 or (y < 2*n and (x, y) not in e) else []
                     for x, y in combinations(range(m), 2)))


def interval(s, i):
    """Three spokes per path vertex. Only the first i groups have a sibling edge."""
    integer(s, "s", 1)
    integer(i, "i")
    n = 3*s
    if i > n:
        raise ValueError("i exceeds 3s")
    batches = [[(j, j+1) for j in range(parity, n-1, 2)] for parity in (0, 1)]
    batches.extend([(j, j+n*b) for j in range(n)] for b in (1, 2, 3))
    batches.append([(j+n, j+2*n) for j in range(i)])
    return twins(4*n, batches)


def stride(A, p, q):
    """Ceiling of A^((q-p)/p), using integers only."""
    integer(A, "A", 1)
    integer(p, "p", 1)
    integer(q, "q", p+1)
    goal = A**(q-p)
    lo, hi = 0, 1 << ((goal.bit_length()+p-1)//p)
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**p >= goal:
            hi = mid
        else:
            lo = mid
    return hi


def layout(layers, R=None, epsilon=None):
    if not layers or not layers[0]:
        raise ValueError("sheets and layers must be nonempty")
    n, d = len(layers[0]), len(layers)
    if not all(all(type(v) is int for v in a) and sorted(a) == list(range(n))
               and all(v != j for j, v in enumerate(a)) for a in layers):
        raise ValueError("each layer must be a fixed-point-free permutation")
    t = n*(d-1)
    A = 4*(12*n*d+2*n+10*t)
    if epsilon is not None:
        if R is not None:
            raise ValueError("supply R or epsilon, not both")
        R = stride(A, *epsilon)
    if R is None:
        R = 1
    integer(R, "R", 1)
    L, H = 12*R*d+2, 6*R+4
    N, M = n*L+t*H, n*(L-1)+n*d+t*(H+1)
    ell = 3*N-2*M
    return dict(sheets=n, layers=d, rings=t, A=A, R=R, L=L, H=H, core_order=N,
                core_size=M, leaves=ell, n=N+ell, m=M+ell, girth_at_least=6*R-2)


def edges(layers, cfg):
    n, d, R = cfg['sheets'], cfg['layers'], cfg['R']
    L, H, N = cfg['L'], cfg['H'], cfg['core_order']
    deg = bytearray(N)

    def emit(x, y):
        deg[x] += 1
        deg[y] += 1
        return x, y

    for x in range(n):
        u = x*L
        for j in range(1, L):
            yield emit(u+j-1, u+j)
        for j, perm in enumerate(layers):
            yield emit(u+12*R*j+4, perm[x]*L+12*R*j+6*R+1)
        for b in range(d-1):
            v = n*L+(x*(d-1)+b)*H
            yield emit(u+6*b, v+3)
            for i in range(H):
                yield emit(v+i, v+(i+1) % H)
    tail = N
    for x, dx in enumerate(deg):
        if not 1 <= dx <= 3:
            raise AssertionError("non-subcubic layout")
        for _ in range(3-dx):
            yield x, tail
            tail += 1
    assert tail == cfg['n']


def board(src):
    if sum(k in src for k in ('s', 'permutations', 'threshold')) != 1:
        raise ValueError("use exactly one of the three input modes")
    if 's' in src:
        p = interval(src['s'], src['i'])
    elif 'permutations' in src:
        p = src['permutations']
    else:
        p = clique(src['n'], src['edges'], src['threshold'])
    return p, layout(p, src.get("R"), src.get("epsilon"))


def main():
    src = json.load(sys.stdin)
    p, cfg = board(src)
    if src.get('summary'):
        print(json.dumps(cfg, sort_keys=True))
        return
    if cfg['n'] > 2_000_000:
        raise ValueError("more than two million vertices; request summary or use edges() directly")
    out = sys.stdout
    out.write(json.dumps(cfg, sort_keys=True)[:-1]+',"edges":[')
    count = 0
    for x, y in edges(p, cfg):
        out.write((',' if count else '') + f'[{x},{y}]')
        count += 1
    assert count == cfg['m']
    out.write(']}\n')


if __name__ == '__main__':
    main()

