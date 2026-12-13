from itertools import combinations
from functools import cache
from collections import Counter
import json,random
R=random.Random(2981011); C=Counter()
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
@cache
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

def classify(a):
 n=len(a)
 if len(comp(a,0))!=n:return
 g,z,h=calc(a);sharp=g==z+1; cc=allcy(a); C['graphs']+=1
 clique=lambda V:all(y in a[x] for x,y in combinations(V,2))
 block=all(clique(V) for V in blocks(a))
 cycleclique=all(clique(P) for P in cc)
 assert block==cycleclique
 if block and cc and n>3:
  assert not sharp and g<=z
  C['block-5.2-cases']+=1
 cnt=Counter(tuple(sorted(edge)) for P in cc for edge in cy(P))
 if any(m>1 for m in cnt.values()):return
 ans=cactus_form(a)
 assert sharp==ans,(n,ed(a),g,z,ans)
 C['edge-cacti']+=1
 if not cc:C['trees']+=1
 if not cc and ans:C['tree-certificates']+=1
 if cc and ans:C['cyclic-certificates']+=1

for n in range(2,7):
 E=list(combinations(range(n),2))
 for m in range(1<<len(E)):
  if m.bit_count()>=n-1:classify(graph(n,[E[b.bit_length()-1] for b in bits(m)]))
assert leaf_code(graph(2,[(0,1)]))=={0,1}
C['K2']+=1
for j in range(500):
 a=graph(2,[(0,1)])
 for i in range(R.randrange(1,7)):
  r=R.randrange(len(a))
  if R.random()<.5:a=attach(a,R.choice((3,4,5,6,6,6,10)),r)
  else:a=graph(len(a)+1,ed(a)+[(r,len(a))])
 classify(a)
for j in range(160):
 a=graph(6,[(i,i+1) for i in range(5)]); b=list('CABBAC')
 for i in range(R.randrange(0,4)):
  new=R.choice(('BBAC','BAC'))
  r=R.choice([v for v in range(len(a)) if b[v]==('C' if len(new)==4 else 'B') and (len(new)!=4 or len(a[v])==1)])
  start=len(a); a=graph(start+len(new),ed(a)+[(r,start)]+[(u,u+1) for u in range(start,start+len(new)-1)])
  b.extend(new)
 mark=leaf_code(a);assert mark is not None
 z,g,_=calc(a);assert z==g+1
 for x in R.sample([v for v in range(len(a)) if len(a[v])==1],2):
  v,=a[x]
  P=[v,x,*range(len(a),len(a)+R.choice((4,8)))]
  a=graph(max(P)+1,[(u,w) for u,w in ed(a) if x not in (u,w)]+cy(P))
 classify(a)
 C['labeled-tree-2attachments']+=1
print(json.dumps(C,sort_keys=True,indent=2))

