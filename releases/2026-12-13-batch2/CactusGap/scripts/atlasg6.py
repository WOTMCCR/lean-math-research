from pathlib import Path
import gzip,itertools,sys
p=Path(sys.argv[1])
for block in gzip.decompress(p.read_bytes()).decode().split('GRAPH ')[1:]:
    name,head,*body=block.splitlines()
    n=int(head.split()[1])
    if n<2: continue
    a=[set() for _ in range(n)]
    for l in body:
        if not l: continue
        i,j=map(int,l.split());a[i].add(j);a[j].add(i)
    todo=[0]; seen={0}
    for i in todo:
        more=a[i]-seen;seen |= more;todo.extend(more)
    if len(seen)!=n:continue
    bits=[int(j in a[i]) for i in range(n) for j in range(i)]
    bits+=[0]*(-len(bits)%6)
    print(chr(n+63)+''.join(chr(63+sum(bits[i+j]<<(5-j) for j in range(6))) for i in range(0,len(bits),6)))
