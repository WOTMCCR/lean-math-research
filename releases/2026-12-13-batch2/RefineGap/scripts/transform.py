"""Polynomial incidence-list construction. JSON on stdin, simple graph on stdout.
Examples in README.md. Python 3.11+. No network calls or optimization solver.
"""
import json
import sys


def integer(x, name):
    if type(x) is not int or x < 0:
        raise ValueError(f'{name} must be a nonnegative integer')
    return x


def graph(n, rows, k):
    """Represent each indexed set once, including repeated identical sets."""
    integer(n, 'n')
    integer(k, 'k')
    if not isinstance(rows, list):
        raise ValueError('sets must be an array')
    family = []
    for row in rows:
        if not isinstance(row, list):
            raise ValueError('each row must be an array')
        s = set(integer(x, 'point') for x in row)
        if len(s) < 2 or max(s) >= n:
            raise ValueError('each row must contain at least two distinct ground points')
        family.append(sorted(s))
    total = n + 3*k
    t = n + sum(map(len, family)) + 3
    labels = []
    edges = []

    def node(*label):
        labels.append(list(label))
        return len(labels) - 1

    def attach(u, *label):
        v = node(*label)
        edges.append([u, v])
        return v

    z = node('hub')
    attach(z, 'fst')
    attach(z, 'snd')
    x = []
    for i in range(total):
        u = attach(z, 'x', i)
        x.append(u)
        attach(u, 'l', i)
        attach(u, 'r', i)
    for j, row in enumerate(family):
        u = node('y', j)
        for v in row:
            edges.append([x[v], u])
        attach(u, 'leaf', j)
    for j in range(t):
        p = attach(z, 'p', j)
        a = attach(p, 'a', j)
        b = attach(a, 'b', j)
        c = attach(b, 'c', j)
        edges.append([p, c])
        for u, name in [(a, 'ta'), (b, 'tb'), (c, 'tc')]:
            attach(u, name, j)
    return {'n': len(labels), 'edges': edges, 'center': z, 'labels': labels}


def pairs(n, edges):
    e = set()
    for u, v in edges:
        integer(u, 'index')
        integer(v, 'index')
        if u == v or max(u, v) >= n:
            raise ValueError('invalid edge')
        e.add((min(u, v), max(u, v)))
    return e


def triangles(n,edges):
    if n<2: raise ValueError('coding requires n >= 2 after any padding')
    e=pairs(n,edges)
    rows=[]
    for i in range(n):
        for j in range(n):
            a=n+3*(n*i+j)
            b,c=a+1,a+2
            cycle=[[a,b],[a,c],[b,c]]
            rows.extend(cycle*(n-1))
            if i!=j and (min(i,j),max(i,j)) not in e:
                rows.extend(cycle+[[i,j]])
            else:
                rows.extend([[j,a],[i,a],[b,c],[b,c]])
    return n+3*n*n,rows

def blocks(t,i):
    integer(i,'i')
    integer(t,'t')
    if i>t: raise ValueError('i must be at most t')
    rows=[]
    for j in range(t):
        perm=[1,2,0,4,5,3] if j<i else [1,0,3,2,5,4]
        rows.extend([[6*j+x,6*j+perm[x]] for x in range(6)])
    return 6*t,rows

def transform(source):
    if 't' in source:
        return graph(*blocks(source['t'],source['i']),source['k'])
    n=integer(source['n'],'n')
    e=pairs(n,source['edges'])
    r=integer(source['threshold'],'threshold')
    if r>n: raise ValueError('threshold must not exceed n')
    if source.get('pad',False):
        if n<1: raise ValueError('use padding only on nonempty input')
        for i in range(n,2*n-r):
            for j in range(i):
                e.add((j,i))
        n,r=2*n,n
    return graph(*triangles(n,e),n+2*n*n-r)

if __name__=='__main__':
    print(json.dumps(transform(json.load(sys.stdin)),separators=(',',':')))
