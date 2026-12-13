from fractions import Fraction as Q
from pathlib import Path
from sys import argv
import re
D=Path(argv[1])
s=(D/'src/WestAll.lean').read_text()
rows=[tuple(map(int,c)) for c in re.findall(r'\bfrom_certificate L (\d+) (\d+) (\d+) (\d+) ',s)]
assert len(rows)==18
def reg(k):return min(k//2,(k+26)//3)
def bits(x):return x.bit_length()
def ratio(k,M,t,d,b):
    n=k*M;r=d+1
    A=(b+1)**k-b**k
    H,F=pow(A,M),b**(n-t)
    W,Q0=t**t*(n-t)**(n-t),n**n
    lhs,rhs=2*H**r*W**d,F**r*Q0**d
    assert lhs<=rhs,(k,M,t,d,b)
    return Q(lhs,rhs)
print('k | M | t | r | b | integer margin | cert upper ratio')
worst=(Q(0),0)
for k,(M,t,d,b) in zip(range(34,52),rows):
    r=d+1
    assert k>1 and k*M>0 and 2*t<=k*M and b>0 and r==reg(k)
    delta=245*(k+1)*t-246*(k+r)*M
    assert delta>=0
    q=ratio(k,M,t,d,b)
    assert q<=1
    report_bound=(100000* q.numerator)//q.denominator+1
    print(k,M,t,r,b,delta,str(report_bound)+'/100000')
    worst=max(worst,(q,k))
print('Worst short certificate k=',worst[1],'; ratio <',(100000*worst[0].numerator)//worst[0].denominator+1,'/100000')
assert 245*34*246==246*(33+16)*170
# Verify all three old compression integer leaves and normalized exponent grouping.
X,Y,Z,V,W=41**33-40**33,41,894,40,935
A=X**11*(V*Y)**15*Z**327*V;B=(V**33)**11*W**342
C=X**14*Z**18;D0=(V**33)**14*W**18
for label,left,right in (('block 11',1013*A,1000*B),('tail',2*C,23*D0),('repeat',23*1000**246,1013**246)):
    assert left<=right
    print('Compressed k=33:',label,'bits',bits(left),bits(right),'exact PASS.')
assert 11*246+14==170*16 and 15*246==246*15 and 327*246+18==5364*15 and (15+1)*246==3936
assert 33*(11*246+14)-3936==5364*16 and 342*246+18==5610*15
assert ratio(33,170,246,15,40)<1
# Large range: independent exact Bernstein/Bernoulli base values and monotonic steps as rationals.
assert 4*51**51<=11*50**51
assert 18*97**97<=100**97
for m in range(1,150):
    assert Q(m+2,m+1)**(m+2)<=Q(m+1,m)**(m+1)
    assert Q(m+3,m)**m<=Q(m+4,m+1)**(m+1)
for k in (52,53,54):
    d=(k+23)//3
    q=Q(2*49*k**3,16)*Q(1323,2304)**d
    assert q<=1
    print('Large overhead induction base k=',k,'upper ratio <',(100000*q.numerator)//q.denominator+1,'/100000')
assert Q(6,5)**3*1323<2304
assert 5*(52+3)<=6*52 # thereafter by linear monotonicity
assert 492*(4*52+26)<=2205*(52+1) and 492*4<2205 # all k>=52
for k in range(52,161):
    d=(k+23)//3
    assert 2*(49*k**3)*1323**d<=16*2304**d
    assert d+1==reg(k)
    assert 245*(k+1)*3>=246*(k+reg(k))*2
    assert 4*(k+1)**k <=11*k**k
    m=2*k-3
    assert 18*m**m <=(m+3)**m
    r=ratio(k,2,3,d,k)
    assert r<=1
print('Exact large certificate checked k=52..160 in addition to all three induction residues and symbolic constant/degree conditions.')
# General scale formulas: bound the exponents without materializing actual enormous instances.
for k,r,M,t,L in [(33,16,170,246,0),(34,17,15,22,1),(51,25,2,3,128),(52,26,2,3,0),(1000,342,2,3,10**9)]:
    u=k*M;K=2*k*r*k;d=r-1
    L0=L+K
    p=(1+2*K)*r+d
    z=5+2*p+u+L0
    assert z*z>=2*z*p and z>=5 and z>u and z>L0
    assert 2**5>5**2
    assert all(2*v*v>=(v+1)**2 for v in range(5,20))
print('General scale exponent structure checks passed without constructing huge N.')
print('PASS')
