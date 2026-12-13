"""Independent integer check. No Lean proof relies on this program."""
from math import isqrt
from pathlib import Path
import sys,json
if not __debug__:raise SystemExit('Use Python without -O')
B=int(sys.argv[1]) if len(sys.argv)>1 else 1000000
def check(N,q):
 m=N//q
 return q>m*m,q**4>16*m**7
for j in range(7,101):
 q=3**(2*j);m=3**j+2
 assert m%3 and check(q*m,q)==(False,True)
print('PASS: 94 separating arithmetic examples, j=7,...,100.')
spf=list(range(B+1))
for p in range(2,isqrt(B)+1):
 if spf[p]==p:
  for u in range(p*p,B+1,p):
   if spf[u]==u:spf[u]=p
def powers(N):
 if N>B:
  p=2
  while p*p<=N and N>B:
   if N%p==0:
    q=1
    while N%p==0:q*=p;N//=p
    yield p,q
   p=3 if p==2 else p+2
  if N>B:yield N,N;return
 while N>1:
  p=spf[N];q=1
  while N%p==0:q*=p;N//=p
  yield p,q
added=[];oldcount=0;prime=[];poweronly=[];both=[]
for N in range(2,B+1):
 pp=list(powers(N));q=max(v for _,v in pp);p=max(i for i,_ in pp);a,b=check(N,q);c=(p**4>=2*N**2)
 if a:oldcount+=1
 else:
  if b:added.append((N,q,N//q))
  if c:prime.append((N,p,N//p))
  if b and c:both.append(N)
  if b and not c:poweronly.append((N,q,N//q))
print(f'Normalized lengths 2..{B}: old whole-power bound excludes {oldcount}; new whole-power bound adds {len(added)}. These are integers, not known cuboids.')
print('Within the survivors of the old power bound, single-prime bound alone excludes',len(prime),'; both new bounds overlap on',len(both),'; union adds',len(prime)+len(poweronly))
print('First five additional single-prime exclusions:',prime[:5])
print('First five strict whole-power exclusions after both other bounds:',poweronly[:5])
safe=old=extra=0
rows=json.loads((Path(__file__).resolve().parent/'logs/cuboids-examples.json').read_text())
for r in rows:
 vals=[]
 for u in r['edges']:
  N=u//2 if u%2==0 else u
  pp=list(powers(N));q=max(v for _,v in pp);p=max(i for i,_ in pp);a,b=check(N,q);vals.append((a,b or p**4>=2*N**2))
 if any(a for a,b in vals):old+=1
 elif any(b for a,b in vals):extra+=1
 else:safe+=1
print(f'Recheck of {len(rows)} sampled primitive Euler bricks: {old} old exclusions, {extra} additional exclusions, {safe} neither.')
