#!/usr/bin/env python3
"""Finite SAT experiment for WOWII 402. Results are diagnostics only, not Lean proofs."""
from itertools import combinations, chain
import subprocess,sys,os,time
from functools import lru_cache
from collections import Counter
class CNF:
 def __init__(self,N,d,e):
  self.N=N; self.T=d;self.E=e; self.G={};self.A=[[]];self.C=[];self.V=range(N)
  self.one=self.var()
  self.add(self.one)
  for x,y in combinations(self.V,2):
   self.G[x,y]=self.G[y,x]=self.var()
  for x in self.V:self.G[x,x]=-self.one
 def var(self): self.A.append([]);return len(self.A)-1
 def add(self,*args):
  self.C.append(args)
 def both(self,x,y):
  if x==y or y==self.one:return x
  if x==self.one:return y
  if x==-y or x==-self.one or y==-self.one:return -self.one
  v=self.var();self.add(-v,x);self.add(-v,y);self.add(v,-x,-y);return v
 def any(self,*args):
  if len(args)==1:return args[0]
  v=self.var();self.add(-v,*args)
  for x in args:self.add(-x,v)
  return v
 def counts(self,seq,k):
  out=[self.one]+[-self.one]*k
  for j,x in enumerate(seq):
   for i in range(min(j+1,k),0,-1):out[i]=-self.both(-out[i],-self.both(x,out[i-1]))
  return out
 def lex(self,u,v,prefix):
  eq=prefix
  for x,y in zip(u,v):
   self.add(-eq,x,-y)
   eq=self.both(eq,-self.both(x,-y))
 def make(self,a=None,b=None):
  N,t,e,V,G=self.N,self.T,self.E,self.V,self.G
  for x in V:
   self.add(*(G[x,y] for y in range(t) if x!=y))
  cells=[range(t),range(t,N)]
  if a is not None:
   assert t==2 and 0<=b<=a and a+b<=N-2
   A,B,C=range(2,a+2),range(a+2,a+b+2),range(a+b+2,N)
   cells=[A,B,C]
   self.add(G[0,1])
   for i in range(2,N):
    self.add(-G[0,i] if i in B else G[0,i])
    self.add(-G[1,i] if i in A else G[1,i])
  dg=[self.counts([G[x,y] for y in V if y!=x],N-1) for x in V]
  for cell in cells:
   for i,j in zip(cell,cell[1:]):
    for k in range(1,N):self.add(dg[i][k],-dg[j][k])
    eq=-self.any(*(self.both(dg[i][k],-dg[j][k]) for k in range(1,N)))
    cols=[v for v in V if v!=i and v!=j]
    self.lex([G[i,v] for v in cols],[G[j,v] for v in cols],eq)
  low=[-self.any(*[-dg[x][k] for x in V]) for k in range(N)]
  high=[self.any(*[dg[x][k] for x in V]) for k in range(N)]
  small=[];big=[]
  for i in V:
   small.append(-self.any(*(self.both(dg[i][k],-low[k]) for k in range(1,N))))
   big.append(-self.any(*(self.both(-dg[i][k],high[k]) for k in range(1,N))))
  bad=[]
  for i in V:
   bad.append(self.both(small[i],-self.any(*(self.both(small[j],G[i,j]) for j in V if j!=i))))
   B=[self.both(big[j],G[i,j]) for j in V if i!=j]
   c=self.counts(B,2)
   bad.append(self.both(c[1],-c[2]))
  if not e:
   for x in bad:self.add(-x)
   for x in V:self.add(dg[x][2])
   self.add(-high[N-1])
  else:self.add(-self.counts(bad,e+1)[-1])
  q=2*(t+e)
  for D in combinations(V,q):
   possible=[]
   for x in V:
    if x in D:continue
    if a is not None and x>=2 and 0 in D and 1 in D and x in C:continue
    w=self.var();possible.append(w)
    for i,j in combinations(D,2):
     self.add(-w,-G[x,i],-G[x,j])
   self.add(*possible)
 def solve(self,sec):
  lines=['p cnf %d %d'%(len(self.A)-1,len(self.C))]
  lines.extend(' '.join(map(str,c))+' 0' for c in self.C)
  p=subprocess.run(['cadical','-q','-t',str(sec)],input='\n'.join(lines)+'\n',capture_output=True,text=True)
  if p.returncode==20:return 'UNSAT',None
  if p.returncode==0:return 'TIMEOUT',None
  if p.returncode!=10:raise ValueError(p.stderr+' '+p.stdout[:250])
  true=set(int(x) for l in p.stdout.splitlines() if l.startswith('v ') for x in l[2:].split())
  assert all(any((x>0)==(abs(x) in true) for x in c) for c in self.C)
  N=[{y for y in self.V if self.G[x,y] in true} for x in self.V]
  R={0}
  for i in self.V:R.update(set().union(*(N[x] for x in R)))
  lo=min(map(len,N));hi=max(map(len,N));A={x for x in self.V if len(N[x])==lo};B={x for x in self.V if len(N[x])==hi}
  I=sum(not(N[x]&A) for x in A);X=sum(len(N[x]&B)==1 for x in self.V)
  def dom(q):
   for k in range(self.N+1):
    for D in combinations(self.V,k):
     if all((q==2 and x in D) or len(N[x]&set(D))>=q for x in self.V):return k,D
  td=dom(1);gamma=dom(2)
  assert gamma[0]>2*(I+X+td[0])
  return ('SAT' if len(R)==self.N else 'DISCONNECTED'),(I,X,td,gamma,sorted((i,j) for i,j in combinations(self.V,2) if j in N[i]))
def main():
 n,d,e,sec=map(int,sys.argv[1:5])
 cases=[(None,None)]
 if d==2:
  cases=[(a,b) for a in range(1,n-1) for b in range(0 if e else 1,min(a,n-2-a)+1)]
  cases.sort(key=lambda ab:(n-sum(ab),abs(ab[0]-ab[1])))
 seen=Counter()
 for a,b in cases:
  start=time.time()
  f=CNF(n,d,e); f.make(a,b)
  status,sol=f.solve(sec)
  print(n,d,e,a,b,status,round(time.time()-start,2),sol or '',flush=True)
  seen[status]+=1
  if status=='SAT':break
 print(seen)
if __name__=='__main__':main()
