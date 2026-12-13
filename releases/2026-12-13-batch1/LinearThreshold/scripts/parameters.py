"""Integer-only diagnostics, not the existence proof: see Solution.lean."""
from fractions import Fraction
k,d,M,t,K=33,16,170,246,34848
n,m=k*M,d*M
assert (n,m,K)==(5610,2720,2*k*d*k)
assert Fraction(t,n+m)==Fraction(123,4165)
assert Fraction(t,n+m)-Fraction(1,k+1)==Fraction(1,8330)
print('n/N,m/N,T/N,M/N,K =',n,m,t,M,K)
print('strict ratio threshold',Fraction(t,n+m),'excess over 1/34',Fraction(1,8330))
H=(41**k-40**k)**M
F=40**(n-t)
Q=935**n
W=41**t*894**(n-t)
lhs=H**d*W**(d-1)
rhs=F**d*Q**(d-1)
assert 2*lhs<=rhs
print('full certificate 2*H^16*W^15 <= F^16*Q^15:',
      'PASS, unscaled ratio millionths floor',10**6*lhs//rhs)
A=Fraction(41**33-40**33,40**33)
U,V=Fraction(1640,935),Fraction(894,935)
block=40*A**11*U**15*V**327
tail=A**14*V**18
assert block<=Fraction(1000,1013) and 2*tail<=23
assert 23*1000**246<=1013**246
assert block**246*tail==Fraction(lhs,rhs)
print('small-power independent factorization: PASS')
N=2**26
assert (16*(1+2*40*K)+15*40)<N
assert (16*2*K+15)<N
assert 2**13>n
print('dyadic-window exponent intercept',16*(1+2*40*K)+15*40,
      'slope',16*2*K+15,'both smaller than',N)
print('first valid n, m, T:',n*N,m*N,t*N)
print('PASS: exact diagnostics only. Neither a construction nor an exhaustive search.')

def test(k,M,t,b):
    d=min(k//2,(k+26)//3)
    n=k*M
    assert t*245*(k+1)>=246*(k+d)*M and 2*t<=n
    H=((b+1)**k-b**k)**M
    F=b**(n-t)
    W=t**t*(n-t)**(n-t)
    Q=n**n
    assert 2*H**d*W**(d-1)<=F**d*Q**(d-1)
    return (k,M,t,d,b)
print('k,base classes size,base hitting threshold,degree,weight b')
for k,M,t,b in [(34,15,22,37),(35,11,16,35),(36,15,22,36),
                (37,11,16,37),(38,4,6,39),(39,6,9,39)]:
    print(*test(k,M,t,b))
for k in range(40,55):
    print(*test(k,2,3,k))
for k in (52,53,54):
    j=(k+23)//3
    assert 2*49*k**3*1323**j<=16*2304**j
assert 4*51**51<=11*50**51 and 18*97**97<=100**97
assert 1323*6**3<=2304*5**3
print('PASS: 34..51 finite certificates, first 3 large cases, Bernoulli bases and cubic induction constants.')
