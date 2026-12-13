from finite import *
def edge_scan():
 n=11
 cases=[(a,b) for a in range(1,n-1) for b in range(1,min(a,n-2-a)+1)]
 cases.sort(key=lambda p:(-sum(p),abs(p[0]-p[1])))
 best=25
 for a,b in cases:
  while True:
   f=CNF(11,2,0);f.make(a,b)
   f.add(-f.counts([f.G[x,y] for x,y in combinations(f.V,2)],best)[best])
   status,sol=f.solve(15)
   print('case',a,b,best-1,status,sol or '',flush=True)
   if status!='SAT':break
   best=len(sol[-1])
 print('best edges:',best)
if __name__=='__main__':edge_scan()
