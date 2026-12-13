#!/usr/bin/env python3
"""Independent full 2x2-matrix replay of the finite certificates; not a proof input."""
if not __debug__:raise SystemExit('Python assertions required')
from pathlib import Path
from collections import Counter
import re
text=(Path(__file__).resolve().parent/'proof/Cover.lean').read_text()
I=(1,0,0,1)
def mul(A,B,q):
 a,b,c,d=A;e,f,g,h=B
 return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)
def power(A,n,q):
 R=I
 for bit in bin(n)[2:]:
  R=mul(R,R,q)
  if bit=='1':R=mul(R,A,q)
 return R
rows=[]
for l,body in re.findall(r'def rows([0-9]+) : List Row := \[(.*?)\]',text,re.S):
 assert int(l)==len(rows)
 rows.extend(tuple(map(int,r)) for r in re.findall(r'\((\d+),(\d+),(\d+)\)',body))
assert len(rows)==665
for j,(t,q,e) in enumerate(rows):
 x=2*j+3;P=x*x
 assert 0<t and 1<q and 4*e<2**32 and 2*P*t<2**32
 A=(2*P+1,2*P,2*P+2,2*P+1)
 assert power(A,2*P*t,q)==I
 assert pow(P,4*e,q)==1
 for r in range(t):
  n=(3*P+1)//2+2*P*r
  assert n<2*P*t
  a,b,c,d=power(A,n,q)
  w=(c+d)%q
  assert pow((P-1)*w+2,e,q)!=pow(P+1,e,q),(x,t,q,e,r)
print('PASS: 665 odd x=3..1331; residue classes checked:',sum(t for t,q,e in rows))
print('t distribution:',sorted(Counter(t for t,q,e in rows).items()))
print('largest q:',max(q for t,q,e in rows))
print('largest e:',max(e for t,q,e in rows))
print('floor(1333^8/226800):',1333**8//226800)
print('constant check: 1.4*30^6*3^5 =',14*30**6*3**5//10)
assert 1333**5>1814400000000000 and 1333**6>200000000000
assert 300000000000*4*2*256 < 10**15
