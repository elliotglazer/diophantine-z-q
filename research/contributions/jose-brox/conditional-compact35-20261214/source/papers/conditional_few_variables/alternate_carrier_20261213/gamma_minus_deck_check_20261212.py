"""Finite receipts for gamma_minus_deck_20261212.md, standard Python only."""
from fractions import Fraction
from math import gcd, isqrt

class Field:
    def __init__(self,a,b=0):
        self.a,self.b=Fraction(a),Fraction(b)
    def __neg__(self):
        return Field(-self.a,-self.b)
    def __add__(self,z):
        z=K(z)
        return Field(self.a+z.a,self.b+z.b)
    def __mul__(self,z):
        z=K(z)
        return Field(self.a*z.a+2*self.b*z.b,self.b*z.a+self.a*z.b)
    def __sub__(self,z):
        return self+(-z)
    def __rsub__(self,z):
        return z+(-self)
    def __truediv__(self,z):
        z=K(z)
        return self*Field(z.a/z.norm(),-z.b/z.norm())
    def __rtruediv__(self,z):
        return K(z)/self
    def __pow__(self,n):
        assert isinstance(n,int) and n>=0
        return Field(1) if n==0 else self*(self**(n-1))
    def __eq__(self,z):
        z=K(z)
        return (self.a,self.b)==(z.a,z.b)
    def __repr__(self):
        return f'({self.a}, {self.b})'
    def norm(self):
        return self.a*self.a-2*self.b*self.b
    __radd__=__add__
    __rmul__=__mul__

def K(z):
    return z if isinstance(z,Field) else Field(z)

rho=Field(0,1)
d=7-4*rho
G=3*d*d
theta=Field(-1)
b=12-7*rho
R=(theta,theta*b)
R1=(b*b,theta*b*(1+G))
assert d.norm()==17 and G==b*b+1

def add(P,Q,coeff=-G,p=None):
    if P is None or Q is None:
        return Q if P is None else P
    x,y=P
    u,v=Q
    if x==u and ((y+v)%p==0 if p else y+v==0):
        return None
    a,c=(3*x*x+coeff,2*y) if x==u else (y-v,x-u)
    s=a*pow(c,-1,p)%p if p else a/c
    X=s*s-x-u
    Y=s*(x-X)-y
    return (X%p,Y%p) if p else (X,Y)

def mul(n,P,coeff=-G,p=None):
    S=None
    while n:
        if n&1:
            S=add(S,P,coeff,p)
        n//=2
        P=add(P,P,coeff,p)
    return S

def point_check():
    x,y=R1
    assert y*y==x**3+4*G*x
    s=y/x
    q=x-4*G/x
    f=(q-2*b*s)/(s**2-4*theta)
    g=-(q+2*b*s)/(s**2-4*theta)
    assert g==1
    X,Y=mul(3,R)
    assert theta*f**2==X
    slope=(Y+R[1])/(X-R[0])
    intercept=Y-slope*X
    assert intercept/(theta*f)==s/2
    print("Gamma, R1, F0(R1), Fminus(R1), B0/theta F0(R1) =",G,R1,f,g,s/2)

def val_n(n,p):
    assert n
    v=0
    while n%p==0:
        n//=p
        v+=1
    return v

def val(z,p):
    z=Fraction(z)
    return val_n(z.numerator,p)-val_n(z.denominator,p)

def rho_val(z):
    return val(z.norm(),2)

def seven_vals(z):
    # The roots are ordered by 3 and -3 modulo 7.
    a,b=z.a,z.b
    c=a.denominator*b.denominator
    m,n=int(a*c),int(b*c)
    # Choose a Hensel precision larger than the total norm valuation.
    e=val_n(m*m-2*n*n,7)
    modulus=7**(e+1)
    r=3
    for _ in range(e+2):
        r=(r-(r*r-2)*pow(2*r,-1,modulus))%modulus
    assert r*r%modulus==2
    return tuple(val_n(m+i*r*n,7)-val_n(c,7) for i in [1,-1])

def local_check():
    a,b=mul(2,R),mul(4,R)
    assert rho_val(a[0])==2 and rho_val(-b[0]/b[1])==3
    x,y=mul(8,R)
    ell=seven_vals(-x/y)
    print("rho orders x(2R), z(4R), 7 orders z(8R) =",2,3,ell)
    for r in [3,4]:
        p=7
        Y=(-12+7*r)%p
        coeff=-3*(7-4*r)**2%p
        assert mul(4,(p-1,Y),coeff,p)==(0,0)

def group_order(p,r):
    assert r*r%p==2
    g=3*(7-4*r)**2%p
    return 1+sum((y*y-x**3+g*x)%p==0 for x in range(p) for y in range(p))

def arithmetic():
    orders=[group_order(7,3),group_order(41,17),group_order(41,24)]
    assert orders==[8,34,50] and gcd(*orders)==2
    assert 51**3*2**58<17**27
    assert all(pow(s,8,17)==16 for s in [3,-12])
    assert pow(-1,1,3)==2
    print("group orders at 7,41 =",orders)
    A,B=1065,2096
    p=A*A+B*B
    assert p==5527441 and all(p%q for q in range(2,isqrt(p)+1))
    assert (A%16,B%16,A%7,B%7)==(9,0,1,3)
    assert pow(3,(p-1)//2,p)==1 and pow(17,(p-1)//2,p)==p-1
    orders=[p+1+2*A,p+1-2*A]
    odd=[j//(j&-j) for j in orders]
    assert orders==[5529572,5525312] and odd==[1382393,86333]
    assert gcd(orders[0]*orders[1],3*7*17)==1
    print("Gaussian ray prime, orders, odd parts =",p,orders,odd)
    for j,r in enumerate([1851312,3676129]):
        assert r*r%p==2
        g=3*(7-4*r)**2%p
        Y=(-12+7*r)%p
        assert Y*Y%p==(g-1)%p
        assert mul(odd[1-j],(p-1,Y),-g,p) is None
        print("Slot, R, odd annihilator =",r,(p-1,Y),odd[1-j])

def msm(p,n):
 def mul(x,y):
  a,b=x;c,d=y
  return ((a*c+2*b*d)%p,(a*d+b*c)%p)
 def scale(k,x):return tuple(t*k%p for t in x)
 def plus(x,y):return tuple((a+b)%p for a,b in zip(x,y))
 def inv(x):
  a,b=x
  return scale(pow((a*a-2*b*b)%p,-1,p),(a,-b))
 def sub(x,y):return plus(x,scale(-1,y))
 coeff=(-243%p,168%p)
 R=((-1%p,0),(-12%p,7%p))
 def add(P,Q):
  if P is None or Q is None:return P or Q
  x,y=P;u,v=Q
  if x==u and plus(y,v)==(0,0):return None
  a,b=(plus(scale(3,mul(x,x)),coeff),scale(2,y)) if x==u else (sub(y,v),sub(x,u))
  l=mul(a,inv(b));z=sub(sub(mul(l,l),x),u);return z,sub(mul(l,sub(x,z)),y)
 S=None
 while n:
  if n&1:S=add(S,R)
  n//=2;R=add(R,R)
 return S

def inert_check():
    p=307
    assert all(p%q for q in range(2,isqrt(p)+1))
    assert p%8==3 and pow(17,(p-1)//2,p)==1
    assert msm(p,77)==((0,0),(0,0))
    print("Inert class at 307, [77]R = T")

if __name__=="__main__":
    point_check()
    arithmetic()
    local_check()
    inert_check()
