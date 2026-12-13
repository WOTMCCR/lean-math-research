"""Finite engineering checks of the example encoder; NOT used by the proofs."""
from collections import Counter, deque
from itertools import combinations
from transform import graph, switched, transform


def subsets(n):
    for k in range(n+1):
        for s in combinations(range(n), k):
            yield set(s)


def validate(h, n, rows, k, cover):
    assert h['n'] == len(h['labels'])
    adj = [set() for _ in range(h['n'])]
    for u, v in h['edges']:
        assert u != v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    z = h['center']
    dist = {z: 0}
    q = deque([z])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in dist:
                dist[y] = dist[x]+1
                q.append(y)
            assert (dist[y]-dist[x]) % 2
    assert len(dist) == len(adj) and max(dist.values()) <= 4
    seq = tuple(sorted(map(len, adj)))
    leaf = {i for i, row in enumerate(adj) if len(row) == 1}
    if all(len(row) == 2 for row in rows):
        degree = list(map(len, adj))
        q = deque(i for i, d in enumerate(degree) if d <= 2)
        left = set(range(len(adj)))
        while q:
            x = q.popleft()
            left.remove(x)
            for y in adj[x] & left:
                degree[y] -= 1
                if degree[y] == 2:
                    q.append(y)
        assert not left
    N = n + 3*k
    t = n + sum(map(len, rows)) + 3
    L = 2*N + 2 + len(rows) + 3*t
    assert len(leaf) == L
    assert len(adj) == L + N + len(rows) + 4*t + 1
    assert len(h['edges']) == L + 6*t + 3*k - 3
    a = 0
    budget = len(h['edges'])
    for d in seq:
        if d > budget:
            break
        budget -= d
        a += 1
    assert a+1 == L+2*t+k
    D = leaf | {i for i, lab in enumerate(h['labels']) if lab[0] in ('a', 'c')
                or (lab[0] == 'x' and lab[1] in cover)}
    assert len(D) == L + 2*t + len(cover)
    assert all(i in D or len(D & row) >= 2 for i, row in enumerate(adj))
    return seq


def test():
    cnt = padded = 0
    groups = Counter()
    for n in range(5):
        profile = {}
        pad_seq = None
        edges = list(combinations(range(n), 2))
        for b in range(1 << len(edges)):
            e = {p for i, p in enumerate(edges) if b >> i & 1}
            cliques = [s for s in subsets(n) if all(p in e for p in combinations(sorted(s), 2))]
            w = max(map(len, cliques))
            rows = switched(n, e)
            instances = list(map(set, rows))
            cover = next(s for s in subsets(n+4) if all(s & c for c in instances))
            assert len(cover) == n+2-w
            for r in range(n+1):
                source = {'n': n, 'edges': list(e), 'threshold': r}
                h = transform(source)
                seq = validate(h, n+4, rows, n+2-r, cover)
                assert profile.setdefault(r, seq) == seq
                cnt += 1
                groups[len(cover) - (n+2-r)] += 1
                if n and n <= 3:
                    ep = e | {(j, i) for i in range(n, 2*n-r) for j in range(i)}
                    wp = max(len(s) for s in subsets(2*n) if all(p in ep for p in combinations(sorted(s), 2)))
                    assert wp == w+n-r
                    rows2 = switched(2*n, ep)
                    U = set(range(2*n+2)) - (cliques[-1] | set(range(n, 2*n-r)))
                    assert len(U) == 2*n+2-wp
                    hp = transform(dict(source, pad=True))
                    seq = validate(hp, 2*n+4, rows2, n+2, U)
                    if pad_seq is None:
                        pad_seq = seq
                    assert pad_seq == seq
                    padded += 1
    for n, rows, k, cover in [(0, [], 0, set()), (1, [], 3, set()),
                              (5, [[0, 2, 3], [1, 4], [0, 2, 3]], 1, {0, 1})]:
        validate(graph(n, rows, k), n, rows, k, cover)
    print('PASS labeled graphs n=0..4, all admissible thresholds:', cnt)
    print('PASS preliminary order-only degree profile check n=1..3:', padded)
    print('PASS separate empty or repeated/non-pair families: 3')
    print('r - clique number histogram:', sorted(groups.items()))


if __name__ == '__main__':
    test()
