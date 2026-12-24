#!/usr/bin/env python3
"""Lift the smooth38 gates on the isogenous carrier at the actual prime 176081."""

from functools import lru_cache
from fractions import Fraction
from itertools import product
import json
from math import gcd

from sympy import Matrix, Poly, QQ

from independent38 import COORDINATES, FIXTURES, build

P = 176081
PRECISION = 160
TARGET = 12


@lru_cache(maxsize=None)
def power(e):
    return P**e


class Padic:
    """Integer unit times p^v, with an absolute precision cutoff."""
    def __init__(self, value=0, v=0, cap=PRECISION):
        if cap <= v:
            self.unit, self.v, self.cap = 0,cap,cap
            return
        value %= power(cap-v)
        if not value:
            self.unit, self.v, self.cap = 0,cap,cap
            return
        while value%P==0:
            value//=P
            v+=1
        self.unit,self.v,self.cap = value,v,cap

    @staticmethod
    def as_value(value):
        return value if isinstance(value,Padic) else Padic(value)

    def __add__(self,other):
        other=self.as_value(other)
        v=min(self.v,other.v)
        cap=min(self.cap,other.cap)
        return Padic(self.unit*power(self.v-v)+other.unit*power(other.v-v),v,cap)

    __radd__=__add__

    def __neg__(self):
        return Padic(-self.unit,self.v,self.cap)

    def __sub__(self,other):
        return self+-self.as_value(other)

    def __rsub__(self,other):
        return self.as_value(other)+-self

    def __mul__(self,other):
        other=self.as_value(other)
        v=self.v+other.v
        cap=min(self.cap+other.v,other.cap+self.v)
        return Padic(self.unit*other.unit,v,cap)

    __rmul__=__mul__

    def inverse(self):
        assert self.unit, 'denominator vanishes to available precision'
        return Padic(pow(self.unit,-1,power(self.cap-self.v)),-self.v,self.cap-2*self.v)

    def __truediv__(self,other):
        return self*self.as_value(other).inverse()

    def __rtruediv__(self,other):
        return self.as_value(other)*self.inverse()

    def __pow__(self,n):
        if n==0:
            return Padic(1)
        assert n>0
        return Padic(pow(self.unit,n,power(self.cap-self.v)),n*self.v,self.cap+(n-1)*self.v)

    def integer_residue(self,n):
        assert self.v>=0 and self.cap>=n
        return self.unit*power(self.v)%power(n)


def root_of_two(root):
    mod=power(PRECISION)
    for _ in range(8):
        root=(root-(root*root-2)*pow(2*root,-1,mod))%mod
    assert (root*root-2)%mod==0
    return Padic(root)


def ec_add(first,second,D,doubling=False):
    if first is None:
        return second
    if second is None:
        return first
    x,y=first
    z,w=second
    slope=(3*x*x-D)/(2*y) if doubling else (w-y)/(z-x)
    abscissa=slope*slope-x-z
    return abscissa,slope*(x-abscissa)-y


class Slot:
    def __init__(self,rho,annihilator):
        self.rho=rho
        self.theta=1+rho
        self.d0=3-rho
        self.D=-4*self.d0**2
        self.R=(self.theta-self.d0**2/self.theta,2*rho*(1+self.d0**2/self.theta**2))
        self.annihilator=annihilator
        x,y=self.multiple(annihilator)
        assert x.v<0 and x.v%2==0 and 2*y.v==3*x.v
        self.epsilon=-x.v//2
        self.alpha=annihilator*y/x

    @lru_cache(maxsize=None)
    def multiple(self,n):
        assert n
        point=None
        for digit in bin(abs(n))[2:]:
            point=ec_add(point,point,self.D,doubling=True)
            if digit=='1':
                point=ec_add(point,self.R,self.D)
        x,y=point
        assert (y*y-x**3+self.D*x).v>=TARGET
        return x,y if n>0 else -y

    def reference(self,k):
        x,y=self.multiple(k)
        X,Y=self.multiple(k-1)
        W=(y+self.R[1])/(x-self.R[0])
        assert (W*(X-self.R[0])-self.R[1]+Y).v>=TARGET
        return x,X,W

    def secant(self,k,n,W,slot):
        if n:
            U,V=self.multiple(n*k),self.multiple(n*(k-1))
            x,y=self.multiple(n)
            s,t=n*U[1]/U[0],n*V[1]/V[0]
            f,g=n*n/U[0],n*n/V[0]
            h=(s+t)*f/(g-f)
            w,a,z=f/h,n*n*x,n*n/x
            r=n*y/x
        else:
            ps=W-1 if slot=='o' else 1/(W-1)
            h=1/ps
            s,t=ps+1,-h-1
            w,a,z,r=map(Padic,(0,1,0,1))
        ps=h+s+t
        assert (-h-t-self.D*w-r).v>=TARGET
        assert (r*r-a+self.D*z).v>=TARGET
        return s,t,h,w,a,z,r,ps


def crt(residues):
    value,mod=0,1
    for a,m in residues:
        assert gcd(mod,m)==1
        value+=mod*((a-value)*pow(mod,-1,m)%m)
        mod*=m
    return value,mod


def index(slots,o,r):
    left,right=slots[o],slots[r]
    d=max(left.epsilon,right.epsilon)
    assert d==1, 'this fixture uses the leading logarithm at depth one'
    scale=power(d)
    a=(scale*left.theta*left.alpha).integer_residue(2*d+1)
    b=(scale*right.alpha).integer_residue(2*d+1)
    if (a+b)%P==0:
        return None
    mod=power(2*d+1)
    shift=(scale*left.rho/4).integer_residue(2*d+1)
    k=a*pow(a+b,-1,mod)%mod
    for _ in range(3):
        f=(a+b)*k-a+shift*k*(k-1)
        k=(k-f*pow(a+b+shift*(2*k-1),-1,mod))%mod
    assert ((a+b)*k-a+shift*k*(k-1))%mod==0
    k,period=crt(((0,left.annihilator),(1,right.annihilator),(k,mod)))
    assert k>1
    return k,period,d


def coefficients(a,b,rho):
    return (a+b)/2,(a-b)/(2*rho)


def contact(F,fixture):
    r,g,y1=fixture[:3]
    grid=(1,2,4,3)
    G_row=[5-g*r*(5-r),g*r-1,g*(5-r)-1,-g]
    N_row=[r*y1,-r,-y1,1]
    basis_rows=[G_row,N_row]
    for i in range(4):
        candidate=[int(i==j) for j in range(4)]
        if Matrix(basis_rows+[candidate]).rank()>len(basis_rows):
            basis_rows.append(candidate)
    Cstar=1
    for a in grid:
        Cstar*=(r-a)*(5-r-a)
    assert Cstar%P
    for a,t in product(grid,range(1,4)):
        x=Padic(a+P*t)
        X=x-r
        A=1+g*X
        if (F*A+X).v:
            continue
        y=(F*(A*(5-r)-X)+X*y1)/(F*A+X)
        G=(5-r-y)*A-X
        L0=5-x-y
        if G.v or L0.v:
            continue
        L=L0/G
        L1,L2,L3,L4=((x-a)*(y-a)/G for a in grid)
        Q=L1*L2/L
        u=Cstar*Q*(Q+3*L4+L1)/L
        if u.v!=1:
            continue
        monomials=(Padic(1),y,x,x*y)
        zc,Tc=(sum(a*b for a,b in zip(row,monomials,strict=True))/G for row in basis_rows[2:])
        assert ((x-r)*(y-y1)/G-F).v>=TARGET
        return zc,Tc,Q,u,L
    raise AssertionError('no simple smooth contact in this fixture')


def exact_fixture(slots,orientation,k,n,fixture,compiled):
    _,_,_,B,p,k_source,Lambda=fixture
    o,r=orientation
    rows=[slot.reference(k) for slot in slots]
    x0,x1,W=tuple(zip(*rows,strict=True))
    move=[slot.secant(k,n,W[i],'o' if i==o else 'r') for i,slot in enumerate(slots)]
    s,t,h,w,a,z,rr,ps=tuple(zip(*move,strict=True))
    theta=[slot.theta for slot in slots]
    rho=slots[0].rho
    assert (W[r]-theta[o]*W[o]-slots[o].rho/4).v>=1
    assert W[o].v==W[r].v==-1
    assert x0[o].v==x1[r].v==-2
    assert min(x0[r].v,x1[o].v)>=0
    assert all(value.v>=1 for value in w)
    F=B+p**k_source+Padic(1)/(29*197*421)
    F+=Lambda*sum(rr[i]**2/(4*slot.d0) for i,slot in enumerate(slots))
    zc,Tc,Qc,u,L=contact(F,fixture)
    C0,C1=coefficients(*(s[i]+h[i]-W[i] for i in (0,1)),rho)
    J=sum(h[i]-theta[i]*ps[i] for i in (0,1))
    gamma=[slot.rho/4+theta[i]*rr[i]-rr[1-i] for i,slot in enumerate(slots)]
    assert (J-gamma[o]).v>=1
    norm=(J-gamma[0])*(J-gamma[1])+29*w[0]*w[1]
    D0=sum(theta[i]**2*x0[i] for i in (0,1))
    D1=sum(x1)
    R=(norm+u*(D0-D1))/D0
    assert R.v>=2
    cancel=u+R*sum(W)
    assert cancel.v>=2
    Pgate=R*R/u
    Vg=Pgate+C0*C0
    Y=Vg*Vg/u
    Zg=(C1*C1+cancel)/u
    G=Y+Zg*Zg+2*u*u
    Tp=u+u*u/G
    score=7*u*L/(Tp*Tp)
    assert min(C0.v,C1.v,Zg.v)>=1 and G.v>=2 and Tp.v<=0
    assert score.v>0 and score.v%2==1
    p_sqrt=Padic(1)
    for _ in range(8):
        p_sqrt=(p_sqrt+(1-score)/p_sqrt)/2
    pole=Tp*p_sqrt
    fields=(x0,x1,W,s,t,h,w,a,z)
    values=(Padic(n),Padic(n*n),*(a for pair in fields for a in coefficients(*pair,rho)),
            zc,Tc,Qc,u,R,Pgate,Vg,Y,Zg,G,Tp,
            *(Padic(0) for _ in range(4)),pole,pole,pole)
    assert len(values)==len(COORDINATES)==38
    residual_depths=[]
    for polynomial in compiled:
        value=Padic(0)
        for exponents,c in polynomial:
            term=Padic(c.numerator)/c.denominator
            for coordinate,e in zip(values,exponents,strict=True):
                if e:
                    term*=coordinate**e
            value+=term
        actual_cap=value.v
        assert actual_cap>=TARGET
        residual_depths.append(actual_cap)
    return dict(n=n,selector=o,v_u=u.v,v_L=L.v,v_R=R.v,v_Zg=Zg.v,v_G=G.v,v_score=score.v,
                p_adic_residual_depth=min(residual_depths))


def main():
    rho=root_of_two(9633)
    slots=Slot(rho,43993),Slot(-rho,2753)
    fixture=FIXTURES[0]
    compiled=[[(e,Fraction(int(a.p),int(a.q))) for e,a in Poly(row,*COORDINATES,domain=QQ).terms()]
              for row in build(fixture)]
    tests=[]
    for orientation in ((0,1),(1,0)):
        parameters=index(slots,*orientation)
        if parameters is None:
            continue
        k,period,d=parameters
        for offset,n in product((0,1),(0,1,2,-3)):
            tests.append(exact_fixture(slots,orientation,k+offset*period,n,fixture,compiled))
    assert len(tests)==16
    print(json.dumps(dict(prime=P,annihilators=[slot.annihilator for slot in slots],
                          formal_depths=[slot.epsilon for slot in slots],
                          checked_rows=len(compiled),cases=tests),indent=2))


if __name__=='__main__':
    main()
