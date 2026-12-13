import json
import math
import sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
def issq(u):
    return math.isqrt(u)**2 == u

def factor(n):
    ans = {}
    d = 2
    while d*d <= n:
        if n%d == 0:
            j=0
            while n%d == 0:
                n//=d
                j+=1
            ans[d] = j
        d+=1 if d==2 else 2
    if n>1: ans[n]=1
    return ans

def divisors_sq_lt(n):
    divs=[1]
    for p,k in factor(n).items():
        divs=[u*p**j for u in divs for j in range(2*k+1) if u*p**j < n]
    return sorted(t for t in divs if t<n)

def partners(a):
    n = a if a%2 else a//2
    step = 2 if a%2 else 1
    return sorted((n*n//d-d)//step for d in divisors_sq_lt(n))

def check(a,b,c):
    return (all(x>0 for x in (a,b,c)) and math.gcd(a,b,c)==1 and
      all(issq(t) for t in (a*a+b*b,a*a+c*c,b*b+c*c)),issq(a*a+b*b+c*c))

def exclusions(a):
    n = a if a%2 else a//2
    for p,k in factor(n).items():
        q=p**k
        m=n//q
        if q>m*m: yield dict(a=a,N=n,p=p,k=k,power=q,m=m,old=(p>m*m),support=len(factor(n)))

def scan(bound):
    verified=0
    for a in range(1,121):
        targets=[b for b in range(1,a*a+1) if issq(a*a+b*b)]
        assert partners(a)==targets
        verified+=len(targets)
    assert check(44,117,240)==(True,False)
    assert check(104,153,672)==(False,True)
    results=[]
    square_residues={z*z % 6720 for z in range(6720)}
    tested, partners_count = 0,0
    for a in range(1,bound+1,2):
        s = partners(a)
        partners_count += len(s)
        ss = [b*b for b in s]
        tested+=len(ss)*(len(ss)-1)//2
        for i,b2 in enumerate(ss):
            for j in range(i):
                w=ss[j]+b2
                if w%6720 not in square_residues or not issq(w): continue
                b,c = s[j],s[i]
                if not math.gcd(a,b,c)==1: continue
                ok,perfect=check(a,b,c)
                assert ok
                results.append(dict(edges=[a,b,c],perfect=perfect,excluded=[z for t in (a,b,c) for z in exclusions(t)]))
    old=[r for r in results if any(x["old"] for x in r['excluded'])]
    new=[r for r in results if r['excluded']]
    strict=[r for r in results if r['excluded'] and r not in old]
    three=[r for r in results if any(x['support']>=3 and not x['old'] for x in r['excluded'])]
    stats=dict(odd_edge_max=bound, brute_check_upto=120,brute_unique_partners=verified,
        partners=partners_count, pairs=tested,primitive_bricks=len(results),perfect=sum(r['perfect'] for r in results),
        old_bound_reject=len(old),new_bound_reject=len(new),additional_reject=len(strict),strict_example=strict[:1],
        at_least_three_support_new_only=len(three),support_example=three[:1])
    print(json.dumps(stats, ensure_ascii=False,indent=2))
    (root/'logs'/'cuboids-examples.json').write_text(json.dumps(results,indent=2))
    return stats
if __name__ == "__main__":
    scan(int(sys.argv[1]) if len(sys.argv)>1 else 100001)
