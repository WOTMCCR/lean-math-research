from math import gcd,isqrt,lcm
from itertools import count
import sys,json
def prime(n):
 if n<2:return False
 for a in (2,3,5,7,11,13,17,19,23,29,31,37):
  if n==a:return True
  if n%a==0:return False
 d=n-1
 while d%2==0:d//=2
 for a in (2,7,61):
  y=pow(a,d,n)
  if y==1:continue
  s=d
  while s<n-1 and y!=n-1:
   y=y*y%n;s*=2
  if s==n-1:return False
 return True
def unit(P,n,q):
 d=P*(P+1)%q
 a,b=1,0
 x,y=(2*P+1)%q,2%q
 while n:
  if n%2:a,b=(a*x+d*b*y)%q,(a*y+b*x)%q
  x,y=(x*x+d*y*y)%q,(2*x*y)%q
  n//=2
 return a,b
def bases(x):
 for p in range(2,x+1):
  if x%p==0:
   y=x
   while y%p==0:y//=p
   return [p] if y==1 else []
def test(x,limit,t=1,step2=False):
 P=x*x;D=P+1
 if step2:
  M=2*P*P//gcd(P,3);n0=(M+P+1)//2
 else:M=2*P;n0=(3*P+1)//2
 p=bases(x)[0]
 for j in range(1,limit):
  for q in (2*p*j-1,2*p*j+1):
   if q<=2 or not prime(q):continue
   if unit(P,M*t,q)!=(1,0):continue
   e=(q-1)//gcd(q-1,8)
   if pow(P,4*e,q)!=1:continue
   bad=[]
   for r in range(t):
    a,b=unit(P,n0+M*r,q)
    z=(a+D*b)%q
    s=((P-1)*z+2)%q
    if pow(s,e,q)!=pow(D,e,q):bad.append(r)
   if len(bad)==t:return q,e,t,M,n0
 return None
if __name__=='__main__':
 mx=int(sys.argv[1]);lim=int(sys.argv[2])
 for x in range(3,mx+1,2):
  bp=bases(x)
  if not bp:continue
  res=test(x,lim) or test(x,lim,1,True)
  print(x,res,flush=True)
