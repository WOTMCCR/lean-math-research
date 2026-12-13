from search_p import *
def pf(n):
 s=[]
 for p in range(2,isqrt(n)+1):
  if n%p==0:
   s.append(p)
   while n%p==0:n//=p
  if n==1:break
 if n!=1:s.append(n)
 return s
def order(a,q):
 n=q-1
 for p in pf(n):
  while n%p==0 and pow(a,n//p,q)==1:n//=p
 return n
def sieve(x,limit,ts=(1,2,3,4,5,6,7,8,10),qmax=3000000):
 P=x*x;D=P+1;M=2*P;n0=(3*P+1)//2
 for p in pf(x):
  for j in range(1,min(limit,qmax//(2*p))):
   for q in (2*p*j-1,2*p*j+1):
    if q<=2 or not prime(q) or x%q==0:continue
    a,b=unit(P,M,q)
    aa,bb=1,0; t=0
    for t in range(1,max(ts)+1):
     aa,bb=(a*aa+P*D*b*bb)%q,(a*bb+b*aa)%q
     if (aa,bb)==(1,0):break
    if (aa,bb)!=(1,0) or t not in ts: continue
    e=order(pow(P,4,q),q)
    for r in range(t):
     c,d=unit(P,n0+M*r,q)
     z=(c+D*d)%q
     u=((P-1)*z+2)%q
     if pow(u,e,q)==pow(D,e,q):break
    else:return (t,q,e)
if __name__=='__main__':
 mx=int(sys.argv[1]);lim=int(sys.argv[2])
 for x in range(3,mx+1,2):
  res=sieve(x,min(1500,lim),ts=[1]) or sieve(x,lim)
  print(x,*((0,0,0) if not res else res),flush=True)
