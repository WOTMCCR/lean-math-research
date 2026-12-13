"""Finite encoder checks, not a replacement for the universal Lean proof."""
from collections import deque
from functools import lru_cache
from itertools import combinations, permutations
from transform import board, edges, stride


def independent(p):
    n = len(p[0])
    masks = [0] * n
    for layer in p:
        assert sorted(layer) == list(range(n))
        for u, v in enumerate(layer):
            assert u != v
            masks[u] |= 1 << v
            masks[v] |= 1 << u

    @lru_cache(None)
    def solve(s):
        if not s:
            return ()
        # Disconnect before branching. Otherwise independent choices in
        # separate components force an unnecessary exponential cross product.
        connected = todo = s & -s
        while todo:
            bit = todo & -todo
            todo ^= bit
            new = masks[bit.bit_length()-1] & s & ~connected
            connected |= new
            todo |= new
        if connected != s:
            return solve(connected)+solve(s ^ connected)
        x = max((i for i in range(n) if s >> i & 1),
                key=lambda i: (masks[i] & s).bit_count())
        s ^= 1 << x
        omit = solve(s)
        take = (x,)+solve(s & ~masks[x])
        return omit if len(omit) > len(take) else take

    return set(solve((1 << n)-1))


def tests(src, require_connected=True, direct_girth=False):
    p, m = board(src)
    U, n, d, L, H = (m[x] for x in ('n', 'sheets', 'layers', 'L', 'H'))
    N = m['core_order']
    adj = [[] for _ in range(U)]
    for v, w in edges(p, m):
        assert v != w and v not in adj[w]
        adj[v].append(w)
        adj[w].append(v)
    assert sum(map(len, adj)) == 2*m['m']
    assert all(len(a) == (3 if v < N else 1) for v, a in enumerate(adj))
    color = [-1]*U
    components = 0
    for x in range(U):
        if color[x] >= 0:
            continue
        components += 1
        color[x] = 0
        q = deque([x])
        while q:
            u = q.popleft()
            for v in adj[u]:
                if color[v] == -1:
                    color[v] = 1-color[u]
                    q.append(v)
                assert color[v] != color[u]
    if require_connected:
        assert components == 1
    if direct_girth:
        girth = U+1
        for x in range(N):
            dist, pred = [-1]*N, [-1]*N
            dist[x] = 0
            q = deque([x])
            while q:
                u = q.popleft()
                for v in adj[u]:
                    if v >= N:
                        continue
                    if dist[v] < 0:
                        dist[v] = dist[u]+1
                        pred[v] = u
                        q.append(v)
                    elif pred[u] != v:
                        girth = min(girth, dist[u]+dist[v]+1)
        assert girth >= m['girth_at_least']

    # Refine pendant cells by their serial number. Verify a true common cover
    # from the raw adjacencies: every fiber sees its neighboring fibers once.
    Q = L+(d-1)*H
    cls = [-1]*U
    for v in range(N):
        c = v % L if v < n*L else L+(v-n*L) % ((d-1)*H)
        cls[v] = c
        leaves = sorted(w for w in adj[v] if w >= N)
        for i, w in enumerate(leaves):
            cls[w] = (i+1)*Q+c
    count, row = {}, {}
    for v, c in enumerate(cls):
        assert c >= 0
        count[c] = count.get(c, 0)+1
        val = tuple(sorted(cls[w] for w in adj[v]))
        assert len(val) == len(set(val)) and c not in val
        assert row.setdefault(c, val) == val
    assert set(count.values()) == {n}

    # Solve the source, construct an omission witness and check its complement.
    keep = independent(p)
    omit = bytearray(U)
    for x in range(n):
        word = b"110" if x in keep else b"101"
        for i in range(L):
            omit[x*L+i] = word[i % 3]-48
    for v in range(n*L, N):
        omit[v] = (v-n*L) % H % 3 != 0
    for v in range(U):
        if omit[v]:
            assert sum(not omit[w] for w in adj[v]) >= 2
    g = U-sum(omit)
    budget, a = m['m'], 0
    for cost in sorted(map(len, adj)):
        if budget < cost:
            break
        budget -= cost
        a += 1
    assert g-a == (n+2)//3-len(keep)
    assert m['n'] <= m['A']*m['R']
    return (row, U, m['m'], a), g-a, len(keep)


def main():
    total = 0
    for n in range(1, 4):
        expected = None
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            es = [e for j, e in enumerate(all_edges) if mask >> j & 1]
            omega = max(k for k in range(n+1) if any(
                all(e in es for e in combinations(c, 2))
                for c in combinations(range(n), k)))
            for r in range(n+1):
                profile, gap, alpha = tests(dict(n=n, edges=es, threshold=r))
                assert gap+omega == 1+r and alpha == omega+2*n-r-1
                if expected is None:
                    expected = profile
                assert profile == expected
                total += 1
        print('common quotient at source order', n, 'output U,M,a', profile[1:])
    print('PASS all labelled clique reductions and thresholds', total)

    count = 0
    for s in range(1, 4):
        expected = None
        gaps = []
        for i in range(3*s+1):
            profile, gap, alpha = tests(dict(s=s, i=i))
            if expected is None:
                expected = profile
            assert profile == expected and alpha == 9*s-i
            gaps.append(gap)
            count += 1
        assert gaps == list(range(-s, 2*s+1))
        print('interval', s, 'U,M,a', profile[1:], 'gaps', gaps)
    print('PASS interval lifts', count)

    count = 0
    for n in range(2, 6):
        for pi in permutations(range(n)):
            if any(x == y for x, y in enumerate(pi)):
                continue
            for R in (1, 2, 3):
                tests(dict(permutations=[list(pi)], R=R), False, True)
                count += 1
    for R in (1, 2, 3, 4):
        tests(dict(permutations=[[1, 2, 0], [2, 0, 1]], R=R), True, True)
        tests(dict(permutations=[[1, 2, 0], [1, 2, 0]], R=R), True, True)
        count += 2
    print('PASS exact BFS girth, arbitrary permutations and repeated layers', count)
    count = 0
    for s in [1, 2, 17, 1024]:
        for q in range(2, 11):
            for p in range(1, q):
                # Only integer powers; these layouts may be enormous.
                n, d = 24*s, 13
                A = 4*(12*n*d+2*n+10*n*(d-1))
                r = stride(A, p, q)
                assert (r-1)**p < A**(q-p) <= r**p
                assert (A*r)**(q-p) <= (6*r-2)**q
                count += 1
    print('PASS integer stride inequalities (no large graph generation)', count)
    print('Diagnostics verify the graph generator, exact source optima, affine')
    print('answers of feasible output witnesses, and common cover tables.')
    print('They do not optimize all output subsets; the lower bound is in Lean.')


if __name__ == '__main__':
    main()

