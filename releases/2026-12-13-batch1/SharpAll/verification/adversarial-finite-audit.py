from itertools import combinations
from functools import lru_cache
from collections import Counter
import json,random
R=random.Random(2985012); C=Counter()
def graph(n,edges):
 a=[set() for _ in range(n)]
 for x,y in edges:
  assert x!=y;a[x].add(y);a[y].add(x)
 return a
def ed(a):
 return [(x,y) for x in range(len(a)) for y in a[x] if x<y]
def cy(P):
 return list(zip(P,P[1:]+P[:1]))
def comp(a,s):
 S={s};st=[s]
 while st:
  u=st.pop()
  for v in a[u]-S:S.add(v);st.append(v)
 return S
def bits(m):
 while m:
  a=m&-m;yield a;m^=a
def norm(E):
 F=[]
 for e in sorted(set(E),key=lambda e:(e.bit_count(),e)):
  if not any(e&f==f for f in F):F.append(e)
 return tuple(F)
@lru_cache(maxsize=80000)
def rec(E):
 if not E:return 0
 best=None
 for x in bits(E[0]):
  h=x|rec(tuple(e for e in E if not e&x))
  if best is None or h.bit_count()<best.bit_count():best=h
 return best
def calc(a):
 assert all(a)
 E=[sum(1<<x for x in A) for A in a]
 h=rec(norm(E))
 assert all(e&h for e in E)
 ds=sorted(map(len,a));m=sum(ds)//2;s=0;k=0
 for d in ds:
  if s+d>m:break
  s+=d;k+=1
 return h.bit_count(),k,h

def allcy(a):
 out=[]
 for s in range(len(a)):
  def dfs(P):
   for x in sorted(a[P[-1]]):
    if x==s and len(P)>=3 and P[1]<P[-1]:out.append(P.copy())
    if x>s and x not in P:dfs(P+[x])
  dfs([s])
 return out

def attach(a,L,r):
 n=len(a)
 return graph(n+L-1,ed(a)+cy([r,*range(n,n+L-1)]))
def reduce(a,P,r):
 # Keep the original successor of r as a replacement leaf and exactly its edge.
 z=P[(P.index(r)+1)%len(P)]; drop=set(P)-{r,z}
 survivors=sorted(set(range(len(a)))-drop); rep={x:i for i,x in enumerate(survivors)}
 retain=[(rep[x],rep[y]) for x,y in ed(a) if x in rep and y in rep]
 H=graph(len(survivors),retain)
 assert H[rep[z]]=={rep[r]}
 assert len(H[rep[r]])>=2
 assert all(len(H[rep[x]])==1 for x in range(len(a)) if len(a[x])==1)
 assert len(ed(a))+sum(len(N)==1 for N in a)-len(ed(H))-sum(len(N)==1 for N in H)==len(P)-2
 return H


def leaf_code(a):
 n=len(a); done=0; marks=[]; e=[sum(1<<x for x in v) for v in a]
 # Mandatory leaves: their neighborhoods must already be disjoint.
 for i,v in enumerate(a):
  if len(v)==1:
   if done&e[i]:return None
   done|=e[i];marks.append(i)
 target=(1<<n)-1
 avail=[i for i in range(n) if len(a[i])==2]
 def exact(rem):
  if rem==0:return []
  b=rem&-rem
  for i in avail:
   if e[i]&b and e[i]&rem==e[i]:
    l=exact(rem^e[i])
    if l is not None:return [i]+l
  return None
 r=exact(target^done)
 if r is None:return None
 P=set(marks+r)
 assert all(len(P&N)==1 for N in a)
 assert all(len(a[i])<=2 for i in P) and all(i in P for i in range(n) if len(a[i])==1)
 return P

def cactus_form(a):
 cc=allcy(a); n=len(a)
 if not cc:return leaf_code(a) is not None
 if any(len(P)==n and len(P)%4!=0 for P in cc):return True
 for P in cc:
  if len(P)%4!=2:continue
  O={x for x in P if a[x]-set(P)}
  if len(O)==1:
   C['terminal-certificate-step']+=1
   r=next(iter(O))
   if cactus_form(reduce(a,P,r)):return True
   # Mirror other orientation, as CactusForm can keep either neighbor.
   if cactus_form(reduce(a,P[::-1],r)):return True
 return False

def blocks(a):
 # Tarjan's biconnected edge-stack algorithm, unrelated to cycle enumeration.
 n=len(a); low=[0]*n; disc=[0]*n; stack=[]; time=0; ans=[]
 def visit(x,p):
  nonlocal time
  time+=1;disc[x]=low[x]=time
  for y in a[x]:
   if not disc[y]:
    stack.append((x,y));visit(y,x);low[x]=min(low[x],low[y])
    if low[y]>=disc[x]:
     b=set()
     while True:
      u,v=stack.pop();b|={u,v}
      if (u,v)==(x,y):break
     ans.append(b)
   elif y!=p and disc[y]<disc[x]:
    stack.append((x,y));low[x]=min(low[x],disc[y])
 visit(0,None)
 assert not stack
 return ans


def theta_exists(a):
 n=len(a)
 for u,v in combinations(range(n),2):
  if len(a[u])<3 or len(a[v])<3:continue
  mids=set()
  def dfs(x,visited,mid):
   for y in a[x]-visited:
    if y==v:mids.add(mid)
    else:dfs(y,visited|{y},mid|(1<<y))
  dfs(u,{u},0)
  for x,y,z in combinations(mids,3):
   if not (x&y or y&z or x&z):return True
 return False

def trace_theta(a):
 n=len(a); B=[v for v in range(n) if len(a[v])==3]
 if len(B)!=2 or any(len(N) not in (2,3) for N in a):return None
 u,v=B; seen={u,v}; ker=[]
 for x in a[u]:
  prior=u; length=1
  while x!=v:
   if x in seen:return None
   seen.add(x)
   y,=a[x]-{prior}
   prior,x=x,y;length+=1
  ker.append(length)
 if len(seen)!=n:return None
 return sorted(ker)

def edge_cactus(a):
 for B in blocks(a):
  if len(B)==2:continue
  if any(len(a[x]&B)!=2 for x in B):return False
 return True

def is_quasi(a):
 n=len(a)
 if len(ed(a))<n:return False
 for v in range(n):
  if len(ed(a))-len(a[v])!=n-2:continue
  W=set(range(n))-{v}
  s=min(W);st=[s];seen={s}
  while st:
   x=st.pop()
   for y in a[x]&W-seen:seen.add(y);st.append(y)
  if seen==W:return True
 return False

def one_ring(a):
 cc=allcy(a); n=len(a)
 if len(cc)!=1:return False
 P=cc[0]
 if len(P)==n:return len(P)%4!=0
 O={v for v in P if a[v]-set(P)}
 if len(O)!=1 or len(P)%4!=2:return False
 r=next(iter(O))
 H=reduce(a,P,r)
 return not allcy(H) and leaf_code(H) is not None

def test(a,deep=False):
 n=len(a);m=len(ed(a))
 if len(comp(a,0))!=n:return
 g,b,h=calc(a);sharp=g==b+1
 c=edge_cactus(a);K=trace_theta(a);pure=bool(K) and all(l%4==1 for l in K)
 if deep:
  assert c== (not theta_exists(a))
  C['bridge-tested']+=1
 if c:
  ans=cactus_form(a)
  C['cacti']+=1
 else:ans=pure
 assert g<=b+1 and sharp==ans,(n,ed(a),g,b,c,K)
 if pure:
  assert n==sum(K)-1 and m==sum(K)
  assert (2*g,2*b+1)==(m+1,m)
  assert n%4==2 and len(a)>=10
  C['pure-theta-formula']+=1
 if is_quasi(a):
  assert sharp==(pure or (c and one_ring(a)))
  C['quasi-tree']+=1
  if sharp:C['quasi-sharp']+=1
 C['connected']+=1

for n in range(2,7):
 E=list(combinations(range(n),2))
 for m in range(1<<len(E)):
  if m.bit_count()>=n-1:test(graph(n,[E[b.bit_length()-1] for b in bits(m)]),True)

def decode(s):
 n=ord(s[0])-63; bit=0; E=[]
 for v in range(n):
  for u in range(v):
   if (ord(s[1+bit//6])-63)>>(5-bit%6)&1:E.append((u,v))
   bit+=1
 return graph(n,E)
import sys
for dataset in sys.argv[1:]:
 before=C['connected']
 with open(dataset) as d:
  for s in d:
   test(decode(s.strip()))
 C['graph6-fixtures']+=C['connected']-before

def build(L):
 m=2; E=[]
 for l in L:
  P=[0]+list(range(m,m+l-1))+[1]
  E+=list(zip(P,P[1:]));m+=l-1
 a=graph(m,E); assert trace_theta(a)==list(L)
 return a

for L in combinations(range(1,12),3):
 a=build(L);test(a,True);C['distinct-arm-triples']+=1
for L in [(1,5,5),(5,5,5),(1,5,9),(5,9,9),(1,9,13),(5,13,17),(3,3,3),(3,7,11),(7,11,11)]:
 a=build(L);test(a,True)
 g,b,h=calc(a)
 print('theta',L,'n,m,g,a=',len(a),len(ed(a)),g,b)
 for i in range(len(a)):
  aa=graph(len(a)+1,ed(a)+[(i,len(a))]);test(aa);assert not trace_theta(aa)
  C['single-attachment']+=1
 for i,j in combinations(range(len(a)),2):
  if j in a[i]:continue
  aa=graph(len(a),ed(a)+[(i,j)]);test(aa);assert not trace_theta(aa)
  C['single-added-edge']+=1
# Both arms matching old tests and multiple groups on random structured graphs.
for j in range(400):
 n=R.randrange(7,16); E=[(v,R.randrange(v)) for v in range(1,n)]
 E+=[(u,v) for u,v in combinations(range(n),2) if R.random()<R.choice((.01,.1,.2))]
 test(graph(n,E),n<9)
for j in range(180):
 a=graph(2,[(0,1)])
 for i in range(R.randrange(1,5)):
  r=R.randrange(len(a))
  if R.random()<.5:a=attach(a,R.choice((3,4,5,6,6,10)),r)
  else:a=graph(len(a)+1,ed(a)+[(r,len(a))])
 test(a)
print(json.dumps(C,sort_keys=True,indent=2))

