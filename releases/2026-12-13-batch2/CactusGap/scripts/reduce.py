"""Companion implementation of the structural test. Standard library, Python 3.11+.
Run without arguments for demonstrations or use --stdin with {"n":..., "edges":[[i,j],...]}.
Vertices are 0,...,n-1. This reader is not used or trusted by the Lean proofs."""
from collections import Counter
from pathlib import Path
import argparse, json, re, sys

# Read the certified table, not an unconstrained optimization routine.
table = (Path(__file__).resolve().parents[1]/'CactusDefs.lean').read_text()
letters = ['lock','two','one','free']
signals = ['force','zero','one','pair']
start = [(int(re.search(r'^\| \.'+a+r' => \.h(\d+)$',table,re.M)[1]),int(k>0))
         for k,a in enumerate(letters)]
step = {int(i):[(int(s),int(j)) for s,j in re.findall(r'\(\.h(\d+), ([01])\)',line)]
        for i,line in re.findall(r'^\| \.h(\d+) => fun a => color4 a (.*)$',table,re.M)}
info = {int(i):(signals.index(u),int(p))
        for i,u,p in re.findall(r'^\| \.h(\d+) => \(\.(\w+), (\d+)\)$',table,re.M)}
assert len(step)==len(info)==30 and all(len(row)==4 for row in step.values())

def scan(word):
    h,ticks=start[word[0]]
    for a in word[1:]:
        h,t=step[h][a]; ticks+=t
    s,pure=info[h]
    return s,ticks,int(pure==0)

def blocks(n,edges,root):
    if type(n)!=int or n<2 or not 0<=root<n:raise ValueError('bad order/root')
    graph=[[] for _ in range(n)]
    seen=set()
    for a,b in edges:
        if not (type(a)==type(b)==int and 0<=a<n and 0<=b<n and a!=b):
            raise ValueError('invalid edge')
        key=(min(a,b),max(a,b))
        if key in seen:raise ValueError('repeated edge')
        seen.add(key)
        graph[a].append(b); graph[b].append(a)
    # Iterative DFS. For each back edge record its fundamental circuit.
    # Tree edges on these circuits must be disjoint.
    parent=[-1]*n
    rank=[-1]*n
    chain=[False]*n
    order=[root]
    rank[root]=0
    stack=[(root,iter(graph[root]))]
    tasks=[[] for _ in range(n)]
    while stack:
        v,it=stack[-1]
        w=next(it,None)
        if w is None:
            stack.pop()
        elif rank[w]<0:
            parent[w]=v; rank[w]=len(order); order.append(w)
            stack.append((w,iter(graph[w])))
        elif w!=parent[v] and rank[w]<rank[v]:
            path=[];x=v
            while x!=w:
                if x<0 or chain[x]:raise ValueError('not a cactus')
                chain[x]=True;path.append(x);x=parent[x]
            tasks[w].append(path)
    if len(order)!=n:raise ValueError('disconnected')
    for v in order[1:]:
        if not chain[v]:tasks[parent[v]].append([v])
    return [len(row) for row in graph],[(r,path) for r in reversed(order) for path in tasks[r]]

def reduce_graph(n,edges,root=0,trace=False):
    deg,tasks=blocks(n,edges,root)
    orig=deg.copy()
    col=[1]*n
    constant=slope=hot=eligible=0
    # A histogram of coefficients of min(t,d) computes all caps in one sweep.
    terms=Counter()
    def add(a,t,sign):
        nonlocal constant,slope
        if a==0:constant+=sign
        elif a==3:slope+=sign
        else:terms[t+int(a==2)]+=sign
    for r,path in tasks:
        cycle=len(path)>1
        if cycle and (len(path)+1)%3==1:
            # Eligibility uses original, not current, degrees.
            eligible+=sum(orig[x]==2 for x in path+[r])<=1
        word=[col[x] for x in path]
        if cycle:s,tick,h=scan(word)
        else:
            a,=word
            s,tick,h=[2,2,0,1][a],int(a>=2),0
        hot+=h; constant+=len(path)+cycle; slope+=tick
        for x in path:
            assert deg[x]==1+cycle
            add(col[x],deg[x],-1)
        add(col[r],deg[r],-1)
        deg[r]-=1+cycle
        old=col[r]
        col[r]=0 if not s or not old else min(3,old+s-1)
        add(col[r],deg[r],1)
        if trace:
            print('move',path,'letters',''.join("ABCD"[a] for a in word),
                  'to',r,'sig',signals[s],'ticks',tick,'hot',h,'root','ABCD'[old]+'->'+'ABCD'[col[r]])
    assert deg[root]==0 and hot<=eligible
    constant+=col[root] in (1,3)
    loss={}
    amount=constant
    delta=slope+sum(terms.values())
    for d in range(1,max(n,3)+1):
        delta-=terms[d-1]
        amount+=delta
        if d>=2:loss[d]=amount+(hot if d==3 else 0)
    assert min(loss.values())>=0
    ok=hot<=loss[3]+2
    equal=ok and (loss[3]<=hot or any(loss[d]==0 for d in range(2,n+1) if d!=3))
    return {'n':n,'m':len(edges),'eligible':eligible,'hot':hot,'L3':loss[3],
            'net':hot-loss[3],'holds':ok,'equality':equal,
            'gap_if_positive':1+(hot-loss[3])//3 if not ok else (1 if equal else None)}

def chain(c):
    e=[]
    for i in range(c):
        a=6*i+1
        e.extend([(max(0,a-4),a),(a,a+1),(a+1,a+2),(a+2,a+3),(a+3,a),
                  (a+1,a+4),(a+3,a+5)])
    e.append((max(0,6*c-3),6*c+1))
    return 6*c+2,e

def selfcheck():
    for c in range(101):
        n,e=chain(c)
        for r in {0,n//2,n-1}:
            p=reduce_graph(n,e,r)
            assert p['eligible']==c and p['gap_if_positive']==1+c//3
            if c in [0,1,2,3,6] and not r:print('chain',c,p)
    example=[(0,1),(1,2),(2,3),(3,0),(1,4),(2,5),(3,6)]
    a,b=[reduce_graph(7,example,r,trace=True) for r in (0,1)]
    assert a['net']==b['net'] and a['hot']!=b['hot']
    print('same cactus, two roots:',a,b)
    for n,e in [(3,[(0,1)]),(4,[(0,1),(1,2),(2,0),(1,3),(3,0)]),(2,[(0,1),(1,0)])]:
        try:reduce_graph(n,e)
        except ValueError:continue
        raise AssertionError((n,e))
    print('PASS: square chains c=0..100; differing hot counts; disconnected, non-cactus and duplicate rejected.')

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stdin',action='store_true')
    parser.add_argument('--root',type=int,default=0)
    parser.add_argument('--trace',action='store_true')
    a=parser.parse_args()
    if a.stdin:
        j=json.load(sys.stdin)
        print(json.dumps(reduce_graph(j['n'],j['edges'],a.root,a.trace)))
    else:selfcheck()
