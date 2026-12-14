#!/usr/bin/env python3
"""Direct norm gate with actual odd labels at the packet-class prime 176081."""

from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

from sympy import expand, symbols

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "smooth_trace38_20261212"))
from padic38 import P, TARGET, Padic, Slot, crt, ec_add, root_of_two


class Original:
    def __init__(self,rho):
        self.step = (1+rho,2*rho)
        self.D = (3-rho)**2

    @lru_cache(maxsize=None)
    def multiple(self,n):
        assert n
        pt = None
        for bit in bin(abs(n))[2:]:
            pt=ec_add(pt,pt,self.D,doubling=True)
            if bit=='1':
                pt=ec_add(pt,self.step,self.D)
        x,y=pt
        assert (y*y-x**3+self.D*x).v>=TARGET
        return x,y if n>0 else -y


def matrix_identity():
    a,b,S,G,Y=symbols('a b S G Y')
    T=S*S/a
    R2,V2=b*G+a*Y,T*G+b*Y
    W=Y+S*G/a
    assert expand(R2*V2-a*b*W*W-(b-S)**2*G*Y)==0
    assert expand((b+S)*W-V2-S*R2/a)==0
    trials=0
    for delta,r,v in product((-1,1),[*range(-40,41),float('inf')],[*range(-40,41),float('inf')]):
        g=min(2*r,delta+2*v)
        y=min(2*v,-delta+2*r)
        assert g+y==min(4*r-delta,4*v+delta)
        if r<=delta/4 or v<=-delta/4:
            assert (g+y)%2==1 and g+y<min(0,r+v)
        else:
            assert g+y>0 and r+v>0
        trials+=1
    return trials


def pole_profiles():
    p=17
    scale=3
    modulus=p**(scale+1)
    rho=6
    for _ in range(4):
        rho=(rho-(rho*rho-2)*pow(2*rho,-1,modulus))%modulus
    assert (rho*rho-2)%modulus==0
    unit=p**scale
    choices=[(unit,unit)]
    for d,sign in product(range(1,scale+1),(-1,1)):
        pole=sign*p**(scale-d)
        choices.extend(((pole,unit),(unit,pole)))

    def valuation(x):
        if not x:
            return float('inf')
        result=-scale
        while x%p==0:
            x//=p
            result+=1
        return result

    def agrees(a,b):
        return valuation(a)==valuation(b)<0 and valuation(a-b)>valuation(a)

    good=opposed=0
    for (u0,v0),(u1,v1),(f0,g0),(f1,g1) in product(choices,repeat=4):
        J=valuation((1+2*rho)*(u0-f0)+(1-2*rho)*(u1-f1))
        K=valuation((3-rho)*(v0-g0)+(3+rho)*(v1-g1))
        M=valuation(rho*((1+2*rho)*(u0+f0)-(1-2*rho)*(u1+f1)))
        N=valuation((3-rho)*g0+(3+rho)*g1)
        if M<0 and (valuation(u0)<0 and valuation(f1)<0 and valuation(f0)>=0 and valuation(u1)>=0 or
                    valuation(u1)<0 and valuation(f0)<0 and valuation(f1)>=0 and valuation(u0)>=0):
            assert J==M
            opposed+=1
        if M==float('inf') or N==float('inf'):
            continue
        r,v=min(2*J,-1)-M,min(2*K,-1)-N
        if (r>=1 and v>=0) or (r>=0 and v>=1):
            assert agrees(u0,f0) and agrees(v1,g1) or agrees(u1,f1) and agrees(v0,g0)
            good+=1
    assert good and opposed
    return dict(profiles=len(choices)**4,aligned=good,opposed=opposed)


def roots(slot,n):
    x,y=slot.multiple(n)
    s=y/x
    q=x-4*slot.d0**2/x
    b=2*slot.rho/slot.theta
    Z=1/(s*s-4*slot.theta)
    f,g=(q-2*b*s)*Z,-(q+2*b*s)*Z
    return f,g,Z


def prepare_labels(slots,n,orientation,sign,extra):
    o,j=orientation,1-orientation
    c0,c1=slots[o].annihilator,slots[j].annihilator
    ksign=1 if sign==1 else -1
    residue=(P**extra-ksign)*pow(2,-1,P**(extra+1))%P**(extra+1)
    h,_=crt((((c0-1)//2,c0),((c1+1)//2,c1),(residue,P**(extra+1))))
    depth=(1+extra,1) if sign==1 else (1,1+extra)
    move_shift=c0*c1*P**(2*max(depth)+2)*(1 if n%2==0 else 2)
    i=(n*(2*h+1)+move_shift-1)//2
    j=i-n
    assert 2*i+1-n*(2*h+1)==2*j+1-n*(2*h-1)==move_shift
    assert (2*h+1)%c0==0 and (2*h-1)%c1==0
    assert (2*i+1)%c0==0 and (2*j+1)%c1==0
    assert sorted((h,i,j)).count(0)==0
    return h,i,j,depth


def field_lift(slot,orig,n,h,i,j):
    f,g,Z=roots(slot,h)
    gu=roots(slot,h-1)[0]
    u=n*roots(slot,i)[0]
    v=n*roots(slot,j)[0]
    xd,yd=slot.multiple(n)
    w=n*yd/(2*xd)
    r=n*xd/(2*slot.d0)
    e=n*n/r
    p,q=orig.multiple(2*i+1),orig.multiple(2*j+1)
    ell=n*(p[1]+q[1])/(p[0]-q[0])
    b=2*slot.rho/slot.theta
    d=slot.d0
    residuals=(f*g+1+4*(slot.theta+d*d/slot.theta)*Z,
               (f+g)**2-16*b*b*Z*(1+4*slot.theta*Z), e*r-n*n,
               w*w-d*n*(e+r)/2,slot.theta*(u*u+v*v)+w*w-ell*ell,
               slot.theta*u*v+ell*w-d*n*(e-r)/2,g-gu)
    residual_depth=min(z.v for z in residuals)
    assert residual_depth>=TARGET
    assert (slot.theta*u*u-n*n*p[0]).v>=TARGET
    assert (slot.theta*v*v-n*n*q[0]).v>=TARGET
    return f,g,u,v,w,residual_depth


def gate_lift(slots,orig,n,o,sign,extra,offsets):
    h,i,j,(df,dg)=prepare_labels(slots,n,o,sign,extra)
    rw=[field_lift(s,t,n,h,i,j) for s,t in zip(slots,orig,strict=True)]
    f,g,u,v,w,prec=tuple(zip(*rw,strict=True))
    assert (f[o].v,u[o].v,g[1-o].v,v[1-o].v)==(-df,-df,-dg,-dg)
    assert all(z.v>=0 for z in (f[1-o],u[1-o],g[o],v[o],*w))
    assert min((u[o]-f[o]).v,(v[1-o]-g[1-o]).v)>=0
    alpha=[1+2*slot.rho for slot in slots]
    beta=[3-slot.rho for slot in slots]
    J=sum(alpha[t]*(u[t]-f[t]) for t in range(2))
    K=sum(beta[t]*(v[t]-g[t]) for t in range(2))
    M=sum(slot.rho*alpha[t]*(u[t]+f[t]) for t,slot in enumerate(slots))+offsets[0]
    N=sum(beta[t]*g[t] for t in range(2))+offsets[1]
    assert min(J.v,K.v)>=0 and (M.v,N.v)==(-df,-dg)
    a=Padic(1,sign)
    b=Padic(5)
    S=-2*b
    T=S*S/a
    R=(J*J+a+T)/M
    V=(K*K+a+T)/N
    assert (R.v,V.v)==(df-1,dg-1)
    determinant=b*b-S*S
    G=(b*R*R-a*V*V)/determinant
    Y=(b*V*V-T*R*R)/determinant
    H=(b-S)**2-2*R*V+G*Y
    correction=Y+S*G/a
    assert ((b-S)**2*H-((b-S)**2-R*V)**2+a*b*correction**2).v>=TARGET
    quotient=H/(b-S)**2
    assert (quotient-1).v>=1 and H.v==0
    root=Padic(1)
    for _ in range(8):
        root=(root+quotient/root)/2
    pole=(b-S)*root
    # Take both factored pole parameters zero and all three scales equal.
    residuals=(M*R-J*J-a-T,N*V-K*K-a-T,a*T-S*S,b*G+a*Y-R*R,
               T*G+b*Y-V*V,pole*pole-H)
    depth=min(*prec,*(z.v for z in residuals))
    assert depth>=TARGET
    return dict(n=n,o=o,vA=sign,appended_formal_depth=extra,offsets=offsets,
                formal_depths=(df,dg),vR=R.v,vV=V.v,vH=H.v,min_depth=depth)


def main():
    rho=root_of_two(9633)
    slots=(Slot(rho,43993),Slot(-rho,2753))
    original=(Original(rho),Original(-rho))
    assert tuple(s.epsilon for s in slots)==(1,1)
    for slot,orig in zip(slots,original,strict=True):
        point=orig.multiple(slot.annihilator)
        assert point[0].v==-2 and point[1].v==-3
    tests=[gate_lift(slots,original,n,o,sign,extra,offsets) for n,o,sign,extra,offsets in product(
        (1,2,-1,-2),(0,1),(1,-1),(1,2),((0,0),(2,-3)))]
    print(json.dumps(dict(prime=P,annihilators=[s.annihilator for s in slots],
                          valuation_profiles=matrix_identity(),pole_profiles=pole_profiles(),checked=len(tests),
                          min_depth=min(t['min_depth'] for t in tests),lifts=tests),indent=2))


if __name__=='__main__':
    main()
