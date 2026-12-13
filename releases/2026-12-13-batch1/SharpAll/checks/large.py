"""Positive/negative certificate checks; supply the compiled recognize executable."""
import subprocess,sys
exe=sys.argv[1]

def edges(p):
    return list(zip(p,p[1:]))
def cycle(p):
    return edges(p+[p[0]])
def theta(*lengths):
    n=2;e=[]
    for d in lengths:
        e.extend(edges([0,*range(n,n+d-1),1]));n+=d-1
    return n,e

def run(n,E,kind,prunes=0):
    data=f'{n} {len(E)}\n'+''.join(f'{v} {w}\n' for v,w in E)
    p=subprocess.run([exe,'--edges'],text=True,input=data,capture_output=True)
    if kind=='invalid':
        assert p.returncode==2
        print('invalid input rejected',n,len(E))
        return
    assert p.returncode==0
    lines=p.stdout.strip().splitlines()
    assert lines[0]==kind,(lines[:1],kind)
    nbr=[set() for _ in range(n)]
    for u,v in E:nbr[u].add(v);nbr[v].add(u)
    if kind=='pure-theta':
        lens=list(map(int,lines[1].split()[1:]))
        assert sum(lens)==n+1 and len(lens)==3 and all(z%4==1 for z in lens)
    if kind.startswith('coded-tree'):
        U=set(range(n));seen=0
        for row in lines[1:-1]:
            label,*nums=row.split()
            assert label=='prune';seen+=1
            path=list(map(int,nums))
            assert len(path)%4==2 and len(set(path))==len(path) and set(path)<=U
            assert all(v in nbr[u] for u,v in cycle(path))
            assert len(nbr[path[0]]&U)>2
            assert all(len(nbr[u]&U)==2 for u in path[1:])
            U.difference_update(path[2:])
        assert seen==prunes
        label,*nums=lines[-1].split()
        assert label=='marks'
        P=set(map(int,nums));assert P<=U
        assert sum(len(nbr[v]&U) for v in U)==2*(len(U)-1)
        for v in U:
            assert len(nbr[v]&P)==1
            if len(nbr[v]&U)==1: assert v in P
            if v in P:assert len(nbr[v]&U)<=2
    print(kind,'n',n,'m',len(E),'prunings',prunes,'PASS')

run(2,[(0,1)],'coded-tree')
run(14,cycle([0,1,2,3,4,5])+edges([0,6,7,8])+cycle([8,9,10,11,12,13]),'coded-tree-with-cycles',2)
run(11,cycle([0,1,2,3,4,5])+cycle([0,6,7,8,9,10]),'not-sharp')
run(*theta(1,5,5),'pure-theta')
run(*theta(3,3,7),'not-sharp')
run(*theta(1,5,9),'pure-theta')
run(6,cycle(list(range(6))),'cycle')
run(4,cycle(list(range(4))),'not-sharp')
run(3,[(0,1),(1,0)],'invalid')
run(4,[(0,1),(1,2),(2,0)],'invalid')
run(100002,edges(list(range(100002))),'coded-tree')
run(100003,edges(list(range(100003))),'not-sharp')
run(*theta(1,50001,50001),'pure-theta')
run(100010,cycle([0,1,2,3,4,5])+edges([0,*range(6,100004),100004])+cycle([100004,*range(100005,100010)]),'coded-tree-with-cycles',2)
