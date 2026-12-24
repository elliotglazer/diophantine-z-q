#!/usr/bin/env python3
"""Independent exact carrier, reduction and source checks for Gamma=3(7-4√2)²."""

from functools import lru_cache
from itertools import product
import json
from math import gcd

from sympy import QQ, Rational as Q, factorint, isprime, sqrt, sqrt_mod

K=QQ.algebraic_field(sqrt(2))
rho=K.unit
one=K.one
theta=-one
d=7-4*rho
gamma=3*d*d
b=12-7*rho
R=(theta,theta*b)
T=(K.zero,K.zero)


def norm(value):
    z=K.to_sympy(value).expand()
    return z.coeff(sqrt(2),0)**2-2*z.coeff(sqrt(2),1)**2


def valuation(value,p):
    x,y=map(int,value.as_numer_denom())
    assert x
    v=0
    while x%p==0:
        x//=p
        v+=1
    while y%p==0:
        y//=p
        v-=1
    return v


def add(P,Q,curve,p=None):
    if P is None or Q is None:
        return P or Q
    x,y=P
    z,w=Q
    opposite=(y+w)%p==0 if p else y==-w
    if x==z and opposite:
        return None
    a,c=(3*x*x+curve,2*y) if P==Q else (w-y,z-x)
    if p:
        l=(a*pow(c,-1,p))%p
        X=(l*l-x-z)%p
        return X,(l*(x-X)-y)%p
    l=a/c
    X=l*l-x-z
    return X,l*(x-X)-y


def multiple(n,P,curve,p=None):
    X=None
    for bit in bin(abs(n))[2:]:
        X=add(X,X,curve,p)
        if bit=='1':
            X=add(X,P,curve,p)
    if X is not None and n<0:
        return X[0],(-X[1])%p if p else -X[1]
    return X


def phi(P):
    x,y=P
    return x-gamma/x,y*(1+gamma/x**2)


R1=phi(R)


@lru_cache(maxsize=None)
def exact_point(n,torsion=0,on_iso=False):
    c=4*gamma if on_iso else -gamma
    P=multiple(n,R1 if on_iso else R,c)
    return add(P,T,c) if torsion else P


def ref(H):
    if H in (None,T):
        sgn=one if H is None else -one
        return sgn,-sgn,K.zero
    x,y=H
    s,q=y/x,x-4*gamma/x
    Z=one/(s*s-4*theta)
    return (q-2*b*s)*Z,-(q+2*b*s)*Z,Z


def source(m,torsion):
    x,y=exact_point(m,torsion)
    S=y/x
    h,e=divmod(m,2)
    H=exact_point(h,0,True)
    U=ref(H)[0] if e else H[1]/(2*H[0])
    x0,_=exact_point(m)
    assert x0==(-1)**e*U**2
    t=norm(S*U)/51 if torsion else norm(S/U)
    assert t*t==norm(one-gamma/x**2)
    return t


def centered():
    n=0
    tangencies=0
    for m,tau in product((*range(-5,0),*range(1,6)),range(2)):
        x,y=exact_point(m,tau)
        sc=y/x
        W=one if m%2 else 3*one/2
        a,lam=W*W,W/sc
        D,Ec=x*lam**2,lam**2
        t0=source(m,tau)
        assert D*(D-a)==gamma*Ec**2
        assert norm(D)*t0**2==K.to_sympy(W**4)
        for j,tau_uv,h in product((-1,0,1),range(2),(-1,0,1)):
            i=j+m
            U,V=exact_point(i,tau_uv,True),exact_point(j,tau_uv,True)
            f0,g0,Z0=ref(exact_point(h,tau_uv,True))
            f,g,Z=lam*f0,lam*g0,lam*Z0
            assert g0==ref(exact_point(h-1,tau_uv,True))[0]
            assert f*g==-lam**2-4*(theta+gamma/theta)*lam*Z
            assert (f+g)**2==16*b**2*Z*(lam+4*theta*Z)
            minusV=(V[0],-V[1]) if V is not None else None
            assert add(U,minusV,4*gamma)==phi((x,y))
            k=W*lam
            u,v=k*ref(U)[0],k*ref(V)[0]
            pu,pv=exact_point(2*i+1),exact_point(2*j+1)
            if pu[0]==pv[0]:
                ell=k*(3*pu[0]**2-gamma)/(2*pu[1])
                tangencies+=1
            else:
                ell=k*(pu[1]+pv[1])/(pu[0]-pv[0])
            L=(ell-D-a/2)/2
            s,t=(u+v)/2,(u-v)/2
            assert theta*s*s==L*(L+a)
            assert theta*t*t==L*(L+2*D)+a*D
            n+=1
    return dict(centered_lifts=n,tangencies=tangencies)


def source_orders():
    n=0
    for m,tau in product((*range(-11,0),*range(1,12),14,16,24),range(2)):
        D=source(m,tau)
        if m%2:
            want2=1
        elif m%4:
            want2=0 if tau else -2
        else:
            want2=-6-4*valuation(K.to_sympy((m//4)*one),2) if tau else 0
        near_T=(m%8==4 and not tau or m%8==0 and tau)
        want7=-6-4*valuation(K.to_sympy(m*one),7) if near_T else 0
        assert (valuation(D,2),valuation(D,7))==(want2,want7)
        n+=1
    return n


def group_data(p,r,full=True):
    c=3*(7-4*r)**2%p
    P=(p-1,(-12+7*r)%p)
    assert (P[1]**2-P[0]**3+c*P[0])%p==0
    if full:
        squares=bytearray(p)
        for y in range(1,(p+1)//2):
            squares[y*y%p]=1
        size=1
        for x in range(p):
            y=(x*x*x-c*x)%p
            size+=int(y==0)+2*squares[y]
        assert multiple(size,P,-c,p) is None
    else:
        n=1
        Q=P
        while Q is not None:
            Q=add(P,Q,-c,p)
            n+=1
        return n
    order=size
    for prime in factorint(size):
        while order%prime==0 and multiple(order//prime,P,-c,p) is None:
            order//=prime
    assert multiple(order,P,-c,p) is None
    return size,order


def packet():
    p=5527441
    assert isprime(p)
    x,y=1065,2096
    assert x*x+y*y==p
    assert (x%16,y%16,x%7,y%7)==(9,0,1,3)
    assert pow(3,(p-1)//2,p)==1 and pow(17,(p-1)//2,p)==p-1
    roots=sqrt_mod(2,p,all_roots=True)
    data=[group_data(p,r) for r in roots]
    assert [group for group,order in data]==[p+1-2*x,p+1+2*x]
    odd=[o//(o&-o) for o,_ in data]
    assert all(odd[k]%data[k][1]==0 for k in range(2))
    assert gcd(*odd)==1 and gcd(odd[0]*odd[1],3*7*17)==1
    return dict(prime=p,roots=roots,group_and_exact_point_orders=data)


def trace(value):
    return 2*K.to_sympy(value).expand().coeff(sqrt(2),0)


def zero_lock_obstruction():
    q=1801
    assert [group_data(q,r,False) for r in sqrt_mod(2,q,all_roots=True)]==[156,52]
    A=Q(1)
    ell=Q(227)
    theta0=q*227
    mu=Q(1,15*theta0)
    chi=1/mu
    scale=Q(7**10,1+120*7**10)
    S=scale*A
    # Fixed zero contact and the forced additive constant.
    def contact(discriminant):
        P=(ell**2-discriminant)/(4*A)
        l1,l2,l3=[alpha*A+P/alpha+ell for alpha in (1,3,7)]
        B=chi*Q(7,3)*l1*l2/l3
        return B,S*S/B,P
    B0,T0,P0=contact(Q(0))
    c0=-A*(B0+T0)/mu**2
    assert A*(B0+T0)*mu+c0*mu**3==0
    assert valuation(A*B0,q)%2==1 and valuation(c0,q)%2==1

    # Perturb only the scale, preserving a fixed center and fixed labels.
    examples=[]
    for depth in (2,3,4):
        W=q**depth*one
        a=W**2
        lam=W/b
        D=-lam**2
        Ec=lam**2
        f0,g0,Z0=ref(R1)
        f,g,Z=lam*f0,lam*g0,lam*Z0
        u,v=W*lam*f0,W*lam
        p1,p2=exact_point(3),R
        ell_m=W*lam*(p1[1]+p2[1])/(p1[0]-p2[0])
        L=(ell_m-D-a/2)/2
        s,t=(u+v)/2,(u-v)/2
        assert D*(D-a)==gamma*Ec**2
        assert f*g==-lam**2-4*(theta+gamma/theta)*lam*Z
        assert (f+g)**2==16*b**2*Z*(lam+4*theta*Z)
        assert theta*s*s==L*(L+a) and theta*t*t==L*(L+2*D)+a*D
        B,T,P=contact(norm(D))
        assert valuation(A*B,q)==valuation(A*B0,q)
        J,M=trace(theta*(u-f)),trace(rho*theta*(u+f))
        Kc,N=trace(theta*(v-g)),trace(theta*(g+lam))
        Phi=mu*A*(B+T)+mu**3*(c0+theta0**2*norm(Ec)+10*K.to_sympy(a**2))
        Rt,Vt=(J*J+Phi)/M,(Kc*Kc+2*Phi+K.to_sympy(a))/N
        det=A*A-S*S
        G=(A*Rt*Rt-B*Vt*Vt)/det
        Y=(A*Vt*Vt-T*Rt*Rt)/det
        H=(A-S)**2-2*Rt*Vt+G*Y
        assert A*G+B*Y==Rt**2 and T*G+A*Y==Vt**2
        assert valuation(H/(A-S)**2-1,q)>=1
        fixed_Phi=mu*A*(B+T)+mu**3*(c0+K.to_sympy(a**2))
        fixed_R=(J*J+fixed_Phi)/M
        fixed_V=(Kc*Kc+2*fixed_Phi+mu*K.to_sympy(W))/N
        fixed_G=(A*fixed_R**2-B*fixed_V**2)/det
        fixed_Y=(A*fixed_V**2-T*fixed_R**2)/det
        fixed_H=(A-S)**2-2*fixed_R*fixed_V+fixed_G*fixed_Y
        assert valuation(fixed_H,q)==-3
        examples.append(dict(vW=depth,vAB=valuation(A*B,q),vPhi=valuation(Phi,q),
                             vR=valuation(Rt,q),vV=valuation(Vt,q),
                             square_unit_precision=valuation(H/(A-S)**2-1,q),
                             linear_input_terminal_depth=valuation(fixed_H,q)))
    return dict(prime=q,zero_constant_depth=valuation(c0,q),lifts=examples)


def inert_multiply(n,p):
    def plus(u,v):
        return tuple((a+b)%p for a,b in zip(u,v,strict=True))
    def neg(u):
        return tuple((-a)%p for a in u)
    def mul(u,v):
        a,b=u
        c,d=v
        return ((a*c+2*b*d)%p,(a*d+b*c)%p)
    def inv(u):
        a,b=u
        c=pow(a*a-2*b*b,-1,p)
        return a*c%p,-b*c%p
    def add_point(P,Q):
        if P is None or Q is None:
            return P or Q
        x,y=P
        z,w=Q
        if x==z and y==neg(w):
            return None
        a,c=(plus(mul((3,0),mul(x,x)),(-243%p,168%p)),mul((2,0),y)) if P==Q else (plus(w,neg(y)),plus(z,neg(x)))
        l=mul(a,inv(c))
        X=plus(mul(l,l),neg(plus(x,z)))
        return X,plus(mul(l,plus(x,neg(X))),neg(y))
    X=None
    R=((-1%p,0),(-12%p,7%p))
    for bit in bin(n)[2:]:
        X=add_point(X,X)
        if bit=='1':
            X=add_point(X,R)
    return X


def new_character_lock():
    # The sample split prime illustrates the last 2-primary double in both slots.
    p=1249
    roots=sqrt_mod(2,p,all_roots=True)
    data=[group_data(p,r) for r in roots]
    assert [n for _,n in data]==[80,80]
    for r,(_,n) in zip(roots,data,strict=True):
        assert multiple(n//2,(p-1,(-12+7*r)%p),-3*(7-4*r)**2%p,p)==(0,0)
    assert inert_multiply(77,307)==((0,0),(0,0))
    assert inert_multiply(154,307) is None
    inert_order=154
    for prime in factorint(inert_order):
        while inert_order%prime==0 and inert_multiply(inert_order//prime,307) is None:
            inert_order//=prime
    assert inert_order%2==0 and inert_multiply(inert_order//2,307)==((0,0),(0,0))
    assert pow(17,(307-1)//2,307)==1 and 307%8==3

    profiles=0
    for w,s,e in product(range(-15,16),range(-15,16),range(-19,20,2)):
        L4=4*s-abs(e)
        h=min(w,2*w)
        marker=2*s-abs(e)-1
        assert marker%2==0
        if w<0:
            t=min(marker,2*h-3)
            assert 4*t<min(8*h,2*L4)<=4*h+L4
        elif L4<=-4:
            assert marker<=-4 and 4*marker<4*h+L4
        else:
            assert w-1<2*h and 4*(w-1)<4*h+L4
        profiles+=1
    return dict(split_prime=p,split_roots=roots,split_groups_and_point_orders=data,
                inert_prime=307,inert_point_order=inert_order,comparison_profiles=profiles)


if __name__=='__main__':
    assert norm(d)==17 and b*b==gamma-1
    actual_small=[group_data(7,3),group_data(41,17)]
    assert [g for g,_ in actual_small]==[8,34]
    assert 51**3*2**58<17**27
    comparison={p:[group_data(p,r,False) for r in sqrt_mod(2,p,all_roots=True)]
                for p in (193,401,1009,1297,1801,2657)}
    assert comparison[401]==[181,221]
    print(json.dumps(dict(**centered(),source_2_and_7_cases=source_orders(),
                          rank_reduction_groups=actual_small,packet=packet(),
                          old_split_fixture_new_point_orders=comparison,
                          zero_lock_obstruction=zero_lock_obstruction(),
                          new_character_lock=new_character_lock()),indent=2))
