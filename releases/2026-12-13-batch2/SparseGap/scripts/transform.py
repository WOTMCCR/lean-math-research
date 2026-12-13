"""A direct implementation of the finite map. Labels and ports start at zero."""
import json, sys

def simple(n, edges):
    e = [tuple(x) for x in edges]
    if any(not(0 <= a < n and 0 <= b < n) or a == b for a,b in e):
        raise ValueError("Invalid source edge")
    if len(set(tuple(sorted(x)) for x in e)) != len(e):
        raise ValueError("Simple source required in this mode")
    return e

def normalize_clique(n, edges, r):
    if not 1 <= n or not 0 <= r <= n: raise ValueError("Use n >= 1, 0 <= r <= n")
    a = {tuple(sorted(x)) for x in simple(n,edges)}
    for j in range(n,2*n-r):
        a.update((i,j) for i in range(j))
    E = [(i,j) for j in range(2*n+1) for i in range(j) if (i,j) not in a]
    E.extend([E[0]] * (n*(2*n+1)-len(E)))
    return 2*n+1,E,n

def normalize_planar(n, edges, k):
    """The caller supplies a planar connected subcubic graph. No embedding is required."""
    if not 2 <= n or not 0 <= k <= n: raise ValueError("Use n >= 2, 0 <= k <= n")
    E = simple(n,edges)
    deg = [0]*n
    adj = [set() for _ in range(n)]
    for u,v in E:
        deg[u] += 1; deg[v] += 1
        adj[u].add(v); adj[v].add(u)
    seen={0}; todo=[0]
    while todo:
        for v in adj[todo.pop()]-seen:
            seen.add(v); todo.append(v)
    if max(deg)>3 or len(seen)!=n: raise ValueError("Connected subcubic source required")
    u,v = E.pop(0)
    E.extend([(u,n),(n,n+1),(n+1,v)])
    prev=n
    q=n+1
    for i in range(q):
        x=n+2+5*i
        y,c,l,r=x+1,x+2,x+3,x+4
        E.extend([(prev,x),(x,y),(y,c),(c,l),(c,r)])
        if i >= n-k: E.append((l,r))
        prev=x
    a=n+2+5*q
    E.append((prev,a))
    N=a+2
    assert len(E) < 2*N
    E += [(a,a+1)] * (2*N-len(E))
    return N,E,3*q+1

def board(n, edges, k, R=1, root=0, t=None):
    E=[tuple(x) for x in edges]
    if not 0 <= root < n or R < 1 or k < 0: raise ValueError("Invalid board dimensions")
    if any(not (0 <= a < n and 0 <= b < n) or a == b for a,b in E):
        raise ValueError("Invalid listed edge")
    m=len(E)
    if t is None: t=3*k+m+3-2*n
    if t<0: raise ValueError("Negative t; supply an explicit nonnegative t or use a normalized mode")
    L=6*R*m+2; H=6*R+4
    N=n*L+t*H
    J=[]
    for v in range(n):
        u=v*L
        J.extend((u+i,u+i+1) for i in range(L-1))
    for j,(v,w) in enumerate(E):
        J.append((v*L+6*R*j+4,w*L+6*R*j+1))
    prev=root*L
    for j in range(t):
        u=n*L+j*H
        J.extend((u+i,u+(i+1)%H) for i in range(H))
        J.append((prev,u+3))
        prev=u
    M=len(J)
    need=[3]*N
    for v,w in J:
        need[v]-=1; need[w]-=1
    assert min(need)>=0
    size=N
    for v,d in enumerate(need):
        for _ in range(d):
            J.append((v,size)); size+=1
    return dict(order=size,edges=J,core_order=N,core_size=M,n=n,m=m,k=k,R=R,t=t,
                root=root,path_length=L,cycle_length=H,calibrated=2*n+t==3*k+m+3)

def transform(request):
    n=request["n"]; E=request["edges"]; k=request["threshold"]
    mode=request.get("mode","board")
    if mode=="clique": n,E,k=normalize_clique(n,E,k)
    elif mode=="connected-planar": n,E,k=normalize_planar(n,E,k)
    elif mode!="board": raise ValueError("Unknown mode")
    if mode!="board" and "t" in request: raise ValueError("t is automatic in normalized modes")
    return board(n,E,k,request.get("R",1),request.get("root",0),request.get("t"))

if __name__=="__main__":
    json.dump(transform(json.load(sys.stdin)),sys.stdout,separators=(',',':'))
    print()
