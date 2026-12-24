#!/usr/bin/env python3
"""Independent exact checks of the odd-root reference and moving carrier."""

from functools import lru_cache
from itertools import product
import json
from sympy import Poly, QQ, cancel, expand, sqrt, symbols

K = QQ.algebraic_field(sqrt(2))
rho = K.unit
theta = 1+rho
d = 3-rho
D = d*d
R = (theta,2*rho)
a0,b0 = 24-16*rho,-2+7*rho/2
R1 = (a0,a0*b0)
b = R[1]/theta
T0 = K.zero,K.zero


def trace(x):
    return 2*K.to_sympy(x).expand().coeff(sqrt(2),0)


def add(first,second,c):
    if first is None:
        return second
    if second is None:
        return first
    x,y = first
    z,w = second
    if x==z and y==-w:
        return None
    t = (3*x*x-c)/(2*y) if first==second else (w-y)/(z-x)
    u = t*t-x-z
    return u,t*(x-u)-y


@lru_cache(maxsize=None)
def multiple(n,isogenous):
    P = None
    step,c = (R1,-4*D) if isogenous else (R,D)
    for _ in range(abs(n)):
        P = add(P,step,c)
    return (P[0],-P[1]) if n<0 else P


def iso_point(n,torsion=0):
    P = multiple(n,True)
    return add(P,T0,-4*D) if torsion else P


def dual(point):
    if point in (None,T0):
        return None
    x,y = point
    s,q = y/x,x-4*D/x
    return s*s/4,s*q/8


def reference(point):
    if point==None:
        return K.one,-K.one,K.zero
    if point==T0:
        return -K.one,K.one,K.zero
    x,y = point
    s,q = y/x,x-4*D/x
    Z = K.one/(s*s-4*theta)
    return (q-2*b*s)*Z,-(q+2*b*s)*Z,Z


def slope(P,Q):
    x,y = P
    z,w = Q
    return (y+w)/(x-z) if x!=z else (3*x*x-D)/(2*y)


def valuations(q):
    numerator,denominator = map(int,q.as_numer_denom())
    v = 0
    assert numerator
    while numerator%5==0:
        numerator//=5
        v+=1
    while denominator%5==0:
        denominator//=5
        v-=1
    return v,numerator*pow(denominator,-1,5)%5


def algebra():
    s,q,t,d,b,u,v,w,ell,X,z=symbols('s q theta d b u v w ell X z')
    Z=1/(s*s-4*t)
    f,g=(q-2*b*s)*Z,-(q+2*b*s)*Z

    def reduced(expression):
        num=cancel(expression).as_numer_denom()[0]
        num=Poly(num,q).rem(Poly(q*q-s**4+16*d*d,q)).as_expr()
        return cancel(Poly(num,b).rem(Poly(b*b-t+d*d/t,b)).as_expr())

    assert reduced(f*g+1+4*(t+d*d/t)*Z)==0
    assert reduced((f+g)**2-16*b*b*Z*(1+4*t*Z))==0
    x,y=s*s/4,s*q/8
    assert reduced(((y-t*b)/(x-t))**2-x-t-t*f*f)==0
    assert reduced(((y+t*b)/(x-t))**2-x-t-t*g*g)==0
    chord=z**3-d*d*X**4*z-(ell*z+t*u*v*w)**2-(z-t*u*u)*(z-t*v*v)*(z-w*w)
    v0=t*(u*u+v*v)+w*w-ell*ell
    v1=(t*u*v+ell*w)**2-w**4+d*d*X**4
    assert expand(chord-(z*z-z*w*w)*v0+z*v1)==0
    return 5


def exact():
    assert R1==(R[0]-D/R[0],R[1]*(1+D/R[0]**2))
    f1,g1,Z1=reference(R1)
    assert f1==(1553+720*rho)/191
    P,Q=multiple(3,False),R
    ell=slope(P,Q)
    assert (P[1]-ell*P[0])/(theta*f1)==b0/2
    checks=zero_denominator=tangencies=0
    for h,torsion in product(range(-4,5),range(2)):
        H=iso_point(h,torsion)
        f,g,Z=reference(H)
        assert f*g==-1-4*(theta+D/theta)*Z
        assert (f+g)**2==16*b*b*Z*(1+4*theta*Z)
        if Z:
            s=-(f+g)/(4*b*Z)
            q=(f-g)/(2*Z)
            x=(s*s+q)/2
            assert H==(x,s*x)
        else:
            assert H in (None,T0)
            zero_denominator+=1
        assert theta*f*f==multiple(2*h+1,False)[0]
        assert theta*g*g==multiple(2*h-1,False)[0]
        assert g==reference(iso_point(h-1,torsion))[0]
        assert dual(H)==multiple(2*h,False)
    for i,j,ti,tj,X in product(range(-3,4),range(-3,4),range(2),range(2),(K.one,-K.one, K.one/3)):
        if i==j:
            continue
        U,V=iso_point(i,ti),iso_point(j,tj)
        diff=iso_point(i-j,ti^tj)
        P,Q=multiple(2*i+1,False),multiple(2*j+1,False)
        A=multiple(2*(i-j),False)
        u,v=X*reference(U)[0],X*reference(V)[0]
        w=X*diff[1]/(2*diff[0])
        r=X*diff[0]/(2*d)
        e=X*X/r
        ell=X*slope(P,Q)
        assert e*r==X*X and w*w==d*X*(e+r)/2
        assert theta*(u*u+v*v)+w*w==ell*ell
        assert theta*u*v+ell*w==d*X*(e-r)/2
        for pt,value,sign in ((P,theta*u*u,1),(Q,theta*v*v,-1),(A,w*w,-1)):
            assert value==X*X*pt[0]
            assert ell*value+theta*u*v*w==sign*X**3*pt[1]
        checks+=1
        tangencies+=i==-j-1
    assert zero_denominator==2
    finite={}
    for m,torsion in product(range(1,13),range(2)):
        value=trace(rho*iso_point(m,torsion)[0]/d)
        valuation,unit=valuations(value)
        assert valuation%2==0 and (unit in {1,4})==bool(torsion)
        finite[m,torsion]=valuation,unit
    special=(K.to_sympy(5**4*iso_point(5)[0]).expand(),K.to_sympy(iso_point(5,1)[0]/5**4).expand())
    residues=[]
    for z in special:
        row=[]
        for a in map(z.coeff,(sqrt(2),sqrt(2)),(0,1)):
            p,q=map(int,a.as_numer_denom())
            row.append(p*pow(q,-1,5)%5)
        residues.append(row)
    assert residues==[[3,2],[3,0]]
    return dict(reference_lifts=18,zero_Z=zero_denominator,moving_lifts=checks,tangencies=tangencies,
                trace5_tests=len(finite),formal5_abscissae=residues)


def preparation():
    def depth(value, prime):
        x,y=map(int,value.as_numer_denom())
        v=0
        assert x
        while x%prime==0:
            x//=prime
            v+=1
        while y%prime==0:
            y//=prime
            v-=1
        return v

    patches=[]
    for prime,n,wanted in ((2,4,(2,7)),(7,14,(1,1))):
        x,y=multiple(n,True)
        z=-x/y
        zr=K.to_sympy(z).expand()
        coefficient_depth=min(depth(zr.coeff(sqrt(2),k),prime) for k in (0,1))
        traced_depth=depth(2*trace(rho*b*z),prime)
        assert (coefficient_depth,traced_depth)==wanted
        patches.append(dict(prime=prime,index=n,coeff_depth=coefficient_depth,trace_depth=traced_depth))

    # The source constant and first and third contact roots meet at X=0.
    from sympy import Rational as Q
    c,Lambda,xi=3,29,4
    Ysrc=Q(1,c*xi)
    r=K.convert(Ysrc/(8*Lambda))*rho
    assert 2*Lambda*trace(rho*r)==Ysrc
    B=c*Ysrc
    a,aa0,pp0=1/B,2*B,8*B
    N0=aa0*pp0/B
    grid=((2,3),(5,7),(11,8))
    numbers=[N0-k*pp0-l*aa0+k*l*B for k,l in grid]
    assert aa0*pp0==1 and numbers[0]==numbers[2]==0
    alpha,beta=1+2*rho,3-rho
    f,g,_=reference(R1)
    out=[]
    for shift,epsilon,lam in ((0,0,Q(1,100)),(2,-3,Q(1,7)),(-1,4,Q(-2))):
        J,K0=-trace(alpha*f),-trace(beta*g)
        M,N=trace(rho*alpha*f)+shift,trace(beta*g)+epsilon
        assert M and N
        S=lam*B
        T=S*S/a
        Rg,V=(J*J+a+T)/M,(K0*K0+a+T)/N
        det=B*B-S*S
        G,Yg=(B*Rg*Rg-a*V*V)/det,(B*V*V-T*Rg*Rg)/det
        H=(B-S)**2-2*Rg*V+G*Yg
        Pp=Qp=B
        pp=qp=Up=Kp=1
        Vp=H
        assert pp*pp==a*Pp and qp*qp==a*Qp and Up*Vp==H
        assert (B+Pp)*Up==(B+Qp)*Kp and (B-Pp)*Vp==(B-Qp)*Kp
        assert B*G+a*Yg==Rg*Rg and T*G+B*Yg==V*V
        out.append(str(lam))
    return dict(prepared_formal_derivatives=patches,zero_lifts=out)


if __name__=='__main__':
    print(json.dumps(dict(symbolic=algebra(),**exact(),**preparation()),indent=2))
