#!/usr/bin/env python3
"""Exact center lifts and inert-prime directions in the odd-root carrier."""

from itertools import product
from math import isqrt
import json

from sympy import expand, sqrt, symbols

from odd_carrier import K,rho,theta,d,D as delta,R,b,T0,add,multiple,iso_point,reference,slope,trace


def norm(value):
    z=K.to_sympy(value).expand()
    return z.coeff(sqrt(2),0)**2-2*z.coeff(sqrt(2),1)**2


def phi(point):
    x,y=point
    return x-delta/x,y*(1+delta/x**2)


def square_rational(q):
    p,r=map(int,q.as_numer_denom())
    return p>=0 and isqrt(p)**2==p and isqrt(r)**2==r


def val_unit(q,p):
    n,d=map(int,q.as_numer_denom())
    if not n:
        return float('inf'),0
    v=0
    while n%p==0:
        n//=p
        v+=1
    while d%p==0:
        d//=p
        v-=1
    return v,n*pow(d,-1,p)%p


def lead(z,p):
    z=K.to_sympy(z).expand()
    w=[val_unit(z.coeff(sqrt(2),j),p) for j in (0,1)]
    dep=min(a for a,_ in w)
    return dep,tuple(b if a==dep else 0 for a,b in w)


def mul(a,b,p):
    return ((a[0]*b[0]+2*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)


def inv(a,p):
    v=pow((a[0]**2-2*a[1]**2)%p,-1,p)
    return (v*a[0]%p,-v*a[1]%p)


def line(a,p):
    u=pow(next(v for v in a if v),-1,p)
    return tuple(v*u%p for v in a)


def finite_locks():
    p=5
    x5,y5=multiple(5,False)
    sx,Sx=lead(x5,p)
    sy,Sy=lead(y5,p)
    sw,Sw=lead(y5/x5,p)
    assert (sx,Sx,sy,Sy,sw)==(-4,(3,2),-6,(3,0),-2)
    betas=[(i,j) for i,j in product(range(p),repeat=2) if mul((i,j),(i,j),p)==inv((1,1),p)]
    assert len(betas)==2
    raw_lines={line(mul(beta,Sw,p),p) for beta in betas}
    assert raw_lines=={(1,2)}
    raw=next(iter(raw_lines))
    directions=set()
    counts=0
    for m,tau in product(range(1,11),((d,K.zero),(-d,K.zero))):
        x,y=add(multiple(m,False),tau,delta)
        assert lead(x,p)[0]==0
        s,Sl=lead(y/x,p)
        assert line(Sl,p)==((0,1) if m%5==0 else (1,4))
        v=mul(raw,inv(Sl,p),p)
        directions.add(line(v,p))
        assert mul(v,(1,1),p)[0]
        for j in range(-2,3):
            W=K.convert(5)**j
            lam=W*x/y
            D=lam**2*x
            h=min(0,2*lead(lam,p)[0])
            assert val_unit(1+83**2*norm(d*lam**2)+10*K.to_sympy(W**4),p)[0]==2*h
            counts+=1
    assert directions=={(0,1),(1,4)}
    q3=[]
    for n in range(1,5):
        x,y=multiple(n,False)
        q3.append((lead(x,3),lead(y,3)))
    assert q3[1][0]==(0,(0,1)) and q3[1][1][0]>0 and q3[3][0][0]<0
    for m,tau in product((2,4,6,8),(None,T0)):
        x,y=add(multiple(m,False),tau,delta)
        assert lead(y/x,3)[0]!=float('inf')
        for j in range(-2,3):
            W=K.convert(3)**j
            lam=W*x/y
            D=lam**2*x
            l=lead(lam,3)[0]
            assert l!=j
            h=min(0,2*j,2*l)
            assert val_unit(1+83**2*norm(d*lam**2)+10*K.to_sympy(W**4),3)[0]==2*h
            counts+=1
    x,y=multiple(2,False)
    D=x*(x/y)**2
    assert val_unit(1+6*83**2*norm(D)+10,3)[0]==-3
    for m,tau in product(range(1,13),(None,T0,(d,K.zero),(-d,K.zero))):
        x,y=add(multiple(m,False),tau,delta)
        for j in range(-2,3):
            W=K.convert(83)**j
            lam=W*x/y
            l=lead(lam,83)[0]
            h=min(0,1+2*l,2*j)
            assert h<=min(l,j+l)
            assert val_unit(1+83**2*norm(d*lam**2)+10*K.to_sympy(W**4),83)[0]==2*h
            counts+=1
    return dict(order3=4,base_r5_leading=[Sx,Sy,Sw],wrong_deck_directions=sorted(directions),
                correction_checks_3_5_83=counts, obsolete_correction_counterexample_depth=-3)


def centered_lifts():
    torsion=(None,T0,(d,K.zero),(-d,K.zero))
    count=zero_z=tangent=0
    for m,j,tau_idx,h,th,ti,W in product((-3,-2,-1,1,2,3),(-1,0,1),range(4),(-1,0,1),range(2),range(2),(K.one,-3*K.one/2)):
        i=j+m
        tau=torsion[tau_idx]
        x,y=center=add(multiple(m,False),tau,delta)
        sc=y/x
        lam=W/sc
        a=W**2
        D=lam**2*x
        Ec=d*lam**2
        f0,g0,z0=reference(iso_point(h,th))
        f,g,Z=lam*f0,lam*g0,lam*z0
        U,V=iso_point(i,ti),iso_point(j,ti^(tau_idx>=2))
        negV=(V[0],-V[1]) if V is not None else None
        assert add(U,negV,-4*delta)==phi(center)
        u,v=W*lam*reference(U)[0],W*lam*reference(V)[0]
        P,Q=multiple(2*i+1,False),multiple(2*j+1,False)
        ell=W*lam*slope(P,Q)
        L=(ell-D-a/2)/2
        s,t=(u+v)/2,(u-v)/2
        assert D*(D-a)==Ec**2
        assert f*g==-lam**2-4*(theta+delta/theta)*lam*Z
        assert (f+g)**2==16*b**2*Z*(lam+4*theta*Z)
        assert theta*s*s==L*(L+a)
        assert theta*t*t==L*(L+2*D)+a*D
        assert square_rational(-norm(D)/((1 if m%2 else -1)*7**int(tau_idx>=2)))
        if m%2 and tau_idx<2:
            fc=reference(iso_point((m-1)//2))[0]
            norm_source=norm(sc/fc if not tau_idx else sc*fc/d)
            assert -norm(D)*norm_source**2==K.to_sympy(W**4)
        count+=1
        zero_z+=not Z
        tangent+=i==-j-1
    return dict(exact_center_lifts=count,reference_Z_zero=zero_z,moving_tangent=tangent)


def prepared_depths():
    out=[]
    for n,r0 in ((7,3),(4,4)):
        x,y=multiple(n,True)
        z=K.to_sympy(-x/y).expand()
        mod=7**30
        for _ in range(10):
            r0=(r0-(r0*r0-2)*pow(2*r0,-1,mod))%mod
        a,b=[z.coeff(sqrt(2),k) for k in (0,1)]
        out.append(val_unit(a+b*r0,7)[0])
    x,y=multiple(2,True)
    z=K.to_sympy(-x/y).expand()
    depth2=min(2*val_unit(z.coeff(sqrt(2),k),2)[0]+k for k in (0,1))
    assert out==[1,1] and depth2==3
    return dict(valuation_at_7=out,twice_valuation_at_2=depth2)


def algebra():
    A,B,P,Q,L,al,C,G,Y=symbols('A B P Q L al C G Y')
    S=C*A
    T=S*S/B
    R2,V2=A*G+B*Y,T*G+A*Y
    cross=Y+S*G/B
    assert expand(4*al*A*(al*A+P/al+L)-(2*al*A+L)**2+Q)==4*A*P-L**2+Q
    assert expand(R2*V2-A*B*cross**2-(A-S)**2*G*Y)==0
    assert expand((A+S)*cross-V2-S*R2/B)==0
    return 3


if __name__=='__main__':
    print(json.dumps(dict(symbolic=algebra(),**finite_locks(),**centered_lifts(),**prepared_depths()),indent=2))
