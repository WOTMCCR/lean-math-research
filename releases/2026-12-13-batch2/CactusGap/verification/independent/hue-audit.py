#!/usr/bin/env python3
"""Independent exact path/one-root tests and finite-state certificate audit. Stdlib only."""
from pathlib import Path
from itertools import product
from collections import deque,Counter
from sys import argv
import re
S=Path(argv[1] if len(argv)>1 else 'src')
C=Counter()
P=(3,2,1,0) # lock, two, one, free
lamp=lambda side: int(side==0)
boundaries=tuple(product(range(3),repeat=2))  # lit/dark/fixed
all_inks=tuple(range(4))
def arr(n):return [0]*n
def cap(d,t,a):
    return (1,min(d,t),min(d,t+1),d)[a]
def numeric_apply(sig,a):
    if sig=='force' or a==0:return 0
    return P.index(max(0,P[a]-{'zero':0,'one':1,'pair':2}[sig]))
def feasible(w,retain,i,j):
    n=len(w)
    if i==2 and not (retain&1) or j==2 and not (retain&(1<<(n-1))):return False
    for v,a in enumerate(w):
        if (retain>>v)&1:continue
        if a==0:return False
        x=(retain>>(v-1))&1 if v else lamp(i)
        y=(retain>>(v+1))&1 if v<n-1 else lamp(j)
        if x+y<P[a]:return False
    return True
def brute(w):
    n=len(w)
    return tuple(max(n-s.bit_count() for s in range(1<<n) if feasible(w,s,l,r)) for l,r in boundaries)
def normalize(v,flag):
    return tuple(v[0]-r for r in v),flag
def next_state(state,a):
    loss,flag=state
    out=[]
    for l,r in boundaries:
        keep=-loss[3*l]
        if r==2 or a==0 or P[a]>1+lamp(r):v=keep
        else:
            h=1 if P[a]<=lamp(r) else 2
            v=max(keep,1-loss[3*l+h])
        out.append(v)
    flag2=(flag+1)%3 if flag<3 and a==2 else 3
    return normalize(tuple(out), flag2),out[0]
def sig(loss):
    if loss[4]:return 'force'
    if not loss[8]:return 'pair'
    if not loss[5] or not loss[7]:return 'one'
    return 'zero'
def from_source():
    H=(S/'CactusDefs.lean').read_text();K=(S/'XCosts.lean').read_text()
    loss={int(i):tuple(map(int,V.split())) for i,V in re.findall(r'^\| \.h(\d+) => fun l r => (.*)$',K,re.M)
          for V in [' '.join(re.findall(r'\d+',V))]}
    T={int(i):tuple((int(h),int(t)) for h,t in re.findall(r'\(\.h(\d+), (\d+)\)',V)) for i,V in
       re.findall(r'^\| \.h(\d+) => fun a => color4 a (.*)$',H,re.M)}
    info={int(i):(s,int(k)) for i,s,k in re.findall(r'^\| \.h(\d+) => \(\.(force|zero|one|pair), (\d+)\)$',H,re.M)}
    def p(name):
        sub=K.split('def Hue.'+name+' :',1)[1].split('\ndef ',1)[0]
        return {int(h):int(v) for h,v in re.findall(r'^\| \.h(\d+) => (\d+)$',sub,re.M)}
    P0=[p(s) for s in ('pay2','pay3','pay4','paySlope')]
    assert set(T)==set(loss)==set(info)==set(range(30)) and all(set(p)==set(T) for p in P0)
    table={i:(loss[i],info[i][1]) for i in range(30)}
    assert all(len(v)==9 for v in loss.values()) and all(len(v)==4 for v in T.values())
    return table,T,info,P0
table,T,info,E=from_source()
inverse={st:h for h,st in table.items()}
assert len(inverse)==30
starts=[brute((a,)) for a in all_inks]
starts2=[normalize(v,1 if a==2 else 3) for a,v in enumerate(starts)]
paths={s:(a,) for a,s in enumerate(starts2)}
assert len(paths)==4 and [inverse[s] for s in starts2]==[0,1,2,3]
q=deque(paths)
while q:
    s=q.popleft()
    h=inverse[s]
    assert sig(s[0])==info[h][0]
    for a in all_inks:
        t,g=next_state(s,a)
        assert t in inverse and g in (0,1) and (inverse[t],g)==T[h][a]
        if t not in paths:
            paths[t]=paths[s]+(a,);q.append(t)
        C['exact_transitions']+=1
assert set(paths)==set(inverse)
def weight(d,a):return cap(d,2,a)-1 if d else int(a==3)
def spent(d,tick):return d*tick if d else tick
for j,d in enumerate((2,3,4,0)):
    lo=arr(30)
    for a in all_inks:
        h=inverse[starts2[a]]; budget=spent(d,starts[a][0])-weight(d,a)
        assert E[j][h]<=budget;lo[h]=budget
    for h in range(30):
        for a,(v,tick) in enumerate(T[h]):
            assert E[j][v]+weight(d,a)<=E[j][h]+spent(d,tick)
            C['base_potential_transition_checks']+=1
        s,flag=info[h]
        if d:
            due={'force':d-1,'zero':2,'one':1,'pair':0}[s]
            assert due<=E[j][h]+1+int(d==3 and flag==0)
        elif s=='force':
            assert E[j][h]>=1
    # Derive shortest path to every state from virtual initial sources outright.
    exact=[10**8]*30
    for a in all_inks:
        exact[inverse[starts2[a]]]=spent(d,starts[a][0])-weight(d,a)
    for _ in range(30):
        ext=exact.copy()
        for h,ls in T.items():
            for a,(v,tick) in enumerate(ls):
                ext[v]=min(ext[v],exact[h]+spent(d,tick)-weight(d,a))
        exact,old=ext,exact
        if exact==old:break
    else:raise AssertionError('no finite shortest-path fixed point')
    assert all(E[j][h]<=exact[h] for h in range(30))
    print('cap/slope',d,'provided equals independently computed best lower bound for',sum(E[j][h]==exact[h] for h in range(30)),'states')
for n in range(1,7):
    for w in product(all_inks,repeat=n):
        v=brute(w)
        state=starts2[w[0]]
        p=starts[w[0]][0]
        for a in w[1:]:
            state,g=next_state(state,a);p+=g
        assert state==normalize(v,n%3 if all(a==2 for a in w) else 3) and p==v[0]
        C['brute_path_words']+=1
        if n<2:continue  # ordinary rings always have distinct first and last vertices
        # Both lit incidences represent one retained root. Both dark incidences
        # represent one omitted root, to which the distinct endpoints may contribute.
        opt_by_support=[-1,-1,-1]
        for x in range(1<<n):
            if feasible(w,x,1,1):
                gain=n-x.bit_count();g=(x&1)+((x>>(n-1))&1)
                opt_by_support[g]=max(opt_by_support[g],gain)
        s=sig(state[0])
        max_support=max((h for h,z in enumerate(opt_by_support) if z==p),default=-1)
        assert max_support=={'force':-1,'zero':0,'one':1,'pair':2}[s]
        for r in all_inks:
            for external in range(4):
                want=max((val+1 for h,val in enumerate(opt_by_support) if val>=0 and r!=0 and P[r]<=h+external),default=-1)
                can=numeric_apply(s,r)!=0 and P[numeric_apply(s,r)]<=external
                assert max(p,want)==p+int(can),(w,r,external,p,opt_by_support,s)
                C['shared_root_tests']+=1
        for d in (2,3,4,5,9,19,57):
            for r in all_inks:
                for t in (0,1,2,4,12):
                    charge=sum(cap(d,2,a) for a in w)+cap(d,t+2,r)-cap(d,t,numeric_apply(s,r))
                    loss=n+1+d*p+int(d==3 and state[1]==0)-charge
                    assert loss>=0
                    C['ring_loss_checks']+=1
for d in range(2,65):
    for t in range(66):
        for r,a in product(all_inks,repeat=2):
            s=('one','one','force','zero')[a]
            gain=int(a>=2)
            loss=1+d*gain+cap(d,t,numeric_apply(s,r))-(cap(d,1,a)+cap(d,t+1,r))
            assert loss>=0
            C['leaf_loss_checks']+=1
print('Reachable normalized tables',len(paths),'(including pure-one length-mod-3 flag); longest shortest word',max(map(len,paths.values())))
for k,v in sorted(C.items()):print(k,v)
print('PASS')
