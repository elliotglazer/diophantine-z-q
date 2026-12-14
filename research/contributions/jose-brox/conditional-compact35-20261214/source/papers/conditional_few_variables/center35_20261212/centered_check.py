#!/usr/bin/env python3
"""Replay centered signed carriers, including all torsion patterns and both prime roles.

Run with python -B centered_check.py [conditional_few_variables].
No assertion concerns the output of the global coefficient search or the analytic packet.
"""

from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

import sympy as sp

BASE = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]
sys.path[:0] = [str(BASE / folder) for folder in ('trace40_20261212', 'smooth_trace38_20261212')]
from check40 import Pair, D as d2, R, a0 as theta, b, multiple, plus
from padic38 import Slot, Padic, root_of_two, P, TARGET, crt

rho, d = Pair(0, 1), Pair(3, -1)
zero, one = Pair(0), Pair(1)
assert d*d == d2 and R == (theta, 2*rho)
ell, alphas = 83, (1, 2, 4)
chi = 15*ell**5
mu = sp.Rational(1, 15*ell)
gamma = sp.Rational(7**10, 10**12)
assert ell%8==3 and sp.legendre_symbol(7,ell)==1 and sp.legendre_symbol(-10,ell)==-1


def symbolic():
    u, v, w, l, k, q, d, th = sp.symbols("u v w L k q d theta")
    z, h = th*u*v+l*w, th*u*v*w
    rows = (th*(u**2+v**2)+w**2-l**2, z**2-w**4+d**2*k**4)
    chord = q**3-d**2*k**4*q-(l*q+h)**2-(q-th*u*u)*(q-th*v*v)*(q-w*w)
    assert not sp.expand(chord-(q*q-w*w*q)*rows[0]+q*rows[1])
    s, t, D, a, lam = sp.symbols("s t D a lambda")
    special = {u:s+t, v:s-t, w:D-a/2, l:2*l+D+a/2, k**4:a**2*lam**4}
    rs = th*s**2-l*(l+a)
    rt = th*t**2-l*(l+2*D)-a*D
    assert not sp.expand(rows[0].subs(special)-2*rs-2*rt)
    assert not sp.expand((z-w**2+a**2/2).subs(special)-rs+rt)
    assert not sp.expand(((w**2-a**2/2)**2-w**4+d**2*k**4).subs(special)
                         +a**2*(D*(D-a)-d**2*lam**4))
    b, S = sp.symbols("b S")
    f = (q-2*b*S)/(S**2-4*th)
    g = -(q+2*b*S)/(S**2-4*th)
    Z = 1/(S**2-4*th)
    def reduce(expr):
        return sp.factor(sp.cancel(expr).as_numer_denom()[0]
                         .subs(q**2,S**4-16*d**2).subs(b**2,th-d**2/th))
    assert reduce(f*g+1+4*(th+d*d/th)*Z)==0
    assert reduce((f+g)**2-16*b**2*Z*(1+4*th*Z))==0
    xp, yp = S*S/4, S*q/8
    assert reduce(((yp-th*b)/(xp-th))**2-xp-th-th*f**2)==0
    assert reduce(((yp+th*b)/(xp-th))**2-xp-th-th*g**2)==0
    return 8


@lru_cache(None)
def original(n):
    assert n
    return multiple(n)


def chord(P,Q):
    x,y=P
    z,w=Q
    if x==z:
        assert y==-w
        return (3*x*x-d2)/(2*y)
    return (y+w)/(x-z)


def isogeny(pt):
    x,y=pt
    return x-d2/x, y*(1+d2/(x*x))


def roots(pt, th, d, b):
    x,y=pt
    S=y/x
    q=x-4*d*d/x
    Z=1/(S*S-4*th)
    return (q-2*b*S)*Z, -(q+2*b*S)*Z, Z


@lru_cache(None)
def ref(i,tau):
    if i:
        f,g,Z=roots(isogeny(original(i)),theta,d,b)
    else:
        f,g,Z=one,-one,zero
    assert theta*f*f==original(2*i+1)[0]
    assert theta*g*g==original(2*i-1)[0]
    if tau:
        f,g=-f,-g
    return f,g,Z


def rows(W,D,Ec,lam,f,g,Z,s,t,L,th,d,b):
    a=W*W
    return (D*(D-a)-Ec*Ec, Ec-d*lam*lam,
            f*g+lam*lam+4*(th+d*d/th)*lam*Z,
            (f+g)*(f+g)-16*b*b*Z*(lam+4*th*Z),
            th*s*s-L*(L+a),th*t*t-L*(L+2*D)-a*D)


def center(C,W):
    x,y=C
    lam=W*x/y
    return lam*lam*x, d*lam*lam, lam


def source(C,m,tau,W):
    x,y=C
    S=y/x
    fc=ref((m-1)//2,0)[0]
    value=(S/fc if not tau else S*fc/d).norm()
    return W*W/value


def marks(q0):
    return [(-ell+e*q0)/(2*alpha) for alpha in alphas for e in (1,-1)]


def packet(q0):
    points=marks(q0)
    assert 0 not in points and len(set(points))==6
    pivot=points[0]
    coeff=7/(chi*sp.prod(pivot-r for r in points[1:]))
    shifts=[coeff/(pivot-r) for r in points[1:]]
    assert len(set(shifts))==5 and 0 not in shifts
    N=sp.Integer(123456789123456)
    w=sp.Integer(196)
    A=pivot+coeff*w*w/N
    P=(ell**2-q0**2)/(4*A)
    n1,n2,n3=(a*A+P/a+ell for a in alphas)
    B=chi*(alphas[2]*n1*n2)/(alphas[0]*alphas[1]*n3)
    J=7*sp.prod(N+c*w*w for c in shifts)
    assert A*B*(A-points[4])**2*(A-points[5])**2 == J*w*w/N**6


def exact():
    n=tan=good=0
    ts=(None,(zero,zero),(d,zero),(-d,zero))
    for m,tau in product((-3,-2,-1,1,2,3),range(4)):
        C=plus(original(m),ts[tau])
        x,y=C
        A=isogeny(C)
        IX,IY=isogeny(original(m))
        if tau>=2:
            IX,IY=4*d2/IX,-4*d2*IY/(IX*IX)
        assert A==(IX,IY)
        for W0 in (sp.Rational(-3,2),sp.Integer(1),sp.Integer(5)):
            W=Pair(W0)
            a=W*W
            D,Ec,lam=center(C,W)
            Q=-D.norm()
            sq=Q/(7**(tau>=2)*(-1 if m%2==0 else 1))
            assert sp.sqrt(sq).is_Rational
            k=W*lam
            w=D-a/2
            assert k*A[1]/A[0]==2*w and k*k*A[0]==a*a
            if m%2 and tau<2:
                q0=source(C,m,tau,W0)
                assert Q==q0*q0
                packet(q0)
                good+=1
            for i,tU,tH in product((-2,-1,0,1,2),range(2),range(2)):
                j=i-m
                tV=tU^(tau>=2)
                h=i-1
                f,g,Z=(lam*z for z in ref(h,tH))
                assert g==lam*ref(h-1,tH)[0]
                u=k*ref(i,tU)[0]
                v=k*ref(j,tV)[0]
                s,t=(u+v)/2,(u-v)/2
                P,Qm=original(2*i+1),original(2*j+1)
                l=k*chord(P,Qm)
                L=(l-D-a/2)/2
                assert all(z==0 for z in rows(W,D,Ec,lam,f,g,Z,s,t,L,theta,d,b))
                assert theta*u*v+l*w==w*w-a*a/2
                tan+=int(i==-j-1)
                n+=1
    singular=0
    for W in (Pair(-2),Pair(0),Pair(3,1)):
        for D in (zero,W*W):
            assert all(z==0 for z in rows(W,D,zero,zero,zero,zero,zero,
                                          zero,zero,-D,theta,d,b))
            singular+=1
    for lam,sign in product((one,Pair(2,-1)),(-1,1)):
        D=sign*d*lam*lam
        f,g,Z=(lam*z for z in ref(1,0))
        assert all(z==0 for z in rows(zero,D,d*lam*lam,lam,f,g,Z,zero,zero,zero,
                                      theta,d,b))
        assert sp.sqrt(sp.Rational(D.norm(),7)).is_Rational
        singular+=1
    return dict(nonzero=n,tangencies=tan,packet_identities=good,exceptional=singular)


class Original(Slot):
    def __init__(self,rho,annihilator):
        self.rho=rho
        self.theta=1+rho
        self.d0=3-rho
        self.D=self.d0**2
        self.R=(1+rho,2*rho)
        self.annihilator=annihilator
        x,y=self.multiple(annihilator)
        assert x.v<0 and x.v%2==0 and 2*y.v==3*x.v
        self.epsilon=-x.v//2


def local_q(x):
    a,b=sp.Rational(x).as_numer_denom()
    return Padic(int(a))/int(b)


def local():
    rho=Padic(root_of_two(9633).unit,cap=78)
    os=(Original(rho,43993),Original(-rho,2753))
    ss=(Slot(rho,43993),Slot(-rho,2753))
    records=[]
    for o,bj in product((0,1),(1,-1)):
        co,cr=os[o].annihilator,os[1-o].annihilator
        h,period=crt((((co-1)//2,co),((cr+1)//2,cr),((P-bj)//2,P**5)))
        least=100
        count=0
        for W,shift in product((-5,-3,-1,1,3,5),(0,1)):
            i=W*h+(W-1)//2+shift*period
            j=i-W
            values=[]
            for l,sl in enumerate(ss):
                origin=os[l]
                th=sl.theta
                d=sl.d0
                bb=2*sl.rho/th
                x,y=origin.multiple(W)
                lam=W*x/y
                assert lam.v==0
                D=x*lam*lam
                Ec=d*lam*lam
                assert D.v==Ec.v==0
                f,g,Z=(lam*z for z in roots(sl.multiple(h),th,d,bb))
                k=W*lam
                u=k*roots(sl.multiple(i),th,d,bb)[0]
                v=k*roots(sl.multiple(j),th,d,bb)[0]
                s,t=(u+v)/2,(u-v)/2
                x1,y1=origin.multiple(2*i+1)
                x2,y2=origin.multiple(2*j+1)
                lm=k*(y1+y2)/(x1-x2)
                L=(lm-D-Padic(W*W)/2)/2
                residual=rows(W,D,Ec,lam,f,g,Z,s,t,L,th,d,bb)
                least=min(least,*(x.v for x in residual))
                assert least>=TARGET
                polar,reg,vp,vr=(f,g,u,v) if l==o else (g,f,v,u)
                expected=-1-int((l==o)==(bj==1))
                assert polar.v==vp.v==expected and reg.v>=0 and vr.v>=0
                assert (polar-vp).v>0
                values.append((th*(u-f),sl.rho*th*(u+f),th*(v-g),th*(g+lam),D,Ec))
            J,M,K,N=(sum(col) for col in list(zip(*values))[:4])
            DD=values[0][4]*values[1][4]
            EE=values[0][5]*values[1][5]
            assert M.v==-1-int(bj==1) and N.v==-1-int(bj==-1)
            assert min(J.v,K.v)>=0
            q0=source(original(W),W,0,W)
            assert (local_q(q0)**2+DD).v>=TARGET
            points=marks(q0)
            for x0 in (points[:4] if bj==1 else points[4:]):
                A=local_q(x0)+P
                P0=(ell**2+DD)/(4*A)
                n1,n2,n3=(a*A+P0/a+ell for a in alphas)
                B=chi*(alphas[2]*n1*n2)/(alphas[0]*alphas[1]*n3)
                assert A.v==0 and B.v==bj
                S=local_q(gamma)*A
                T=S*S/B
                phi=local_q(mu)*A*(B+T)+local_q(mu**3)*(1+ell**2*EE+10*W**4)
                assert phi.v==-1
                Rg=(J*J+phi)/M
                Vg=(K*K+2*phi)/N
                assert Rg.v==int(bj==1) and Vg.v==int(bj==-1)
                G=(A*Rg*Rg-B*Vg*Vg)/(A*A-S*S)
                Y=(A*Vg*Vg-T*Rg*Rg)/(A*A-S*S)
                H=(A-S)**2-2*Rg*Vg+G*Y
                assert H.v==0 and (H-(A-S)**2).v>=1
                residual=(A*G+B*Y-Rg**2,T*G+A*Y-Vg**2,
                          (A-S)**2*H-((A-S)**2-Rg*Vg)**2+A*B*(Y+S*G/B)**2)
                least=min(least,*(x.v for x in residual))
                assert least>=TARGET
                count+=1
        records.append(dict(o=o,vB=bj,h=h,checks=count,minimum_residual=least))
    return records


if __name__=='__main__':
    print(json.dumps(dict(symbolic=symbolic(),exact=exact(),prime=P,local=local()),
                     sort_keys=True,indent=2))
