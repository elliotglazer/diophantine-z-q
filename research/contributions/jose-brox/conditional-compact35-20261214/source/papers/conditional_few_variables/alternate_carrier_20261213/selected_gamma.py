#!/usr/bin/env python3
"""Replay the alternate carrier and the new linear input correction at the packet seed."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

DEFAULT=Path(__file__).resolve().parent/'_support'


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--helper-dir',type=Path,default=DEFAULT)
    args=parser.parse_args()
    sys.path.insert(0,str(args.helper_dir))
    import padic38 as local
    from padic38 import Padic, crt, ec_add, power, root_of_two

    p=5527441
    local.P=p
    power.cache_clear()

    class Slot:
        def __init__(self,rho,annihilator):
            self.rho=rho
            self.annihilator=annihilator
            self.theta=Padic(-1)
            self.b=12-7*rho
            self.gamma=3*(7-4*rho)**2
            self.R=(self.theta,self.theta*self.b)
            self.R1=(self.gamma-1,-self.b*(1+self.gamma))
            x,y=self.multiple(annihilator,False)
            self.epsilon=-x.v//2
            assert x.v==-2*self.epsilon and y.v==-3*self.epsilon
            assert self.epsilon>=1

        @lru_cache(maxsize=None)
        def multiple(self,n,iso):
            assert n
            step,c=(self.R1,-4*self.gamma) if iso else (self.R,self.gamma)
            P=None
            for bit in bin(abs(n))[2:]:
                P=ec_add(P,P,c,doubling=True)
                if bit=='1':
                    P=ec_add(P,step,c)
            x,y=P
            assert (y*y-x**3+c*x).v>=12
            return x,y if n>0 else -y

        def ref(self,n):
            x,y=self.multiple(n,True)
            s,q=y/x,x-4*self.gamma/x
            Z=1/(s*s-4*self.theta)
            return (q-2*self.b*s)*Z,-(q+2*self.b*s)*Z,Z

    rho=Padic(root_of_two(1851312).unit,cap=78)
    slots=(Slot(rho,86333),Slot(-rho,1382393))
    LAMBDA,auxiliary=307,1249
    ell=Padic(LAMBDA)
    mu=Padic(1)/(LAMBDA*auxiliary)
    chi=Padic(auxiliary)/LAMBDA
    scales=(1,3,7)
    Kb=chi*scales[2]/(scales[0]*scales[1])
    gamma=Padic(7**10)/(1+120*7**10)

    def contact(A,qd):
        P=(ell**2-qd)/(4*A)
        l=[c*A+P/c+ell for c in scales]
        B=Kb*l[0]*l[1]/l[2]
        T=(gamma*A)**2/B
        return P,B,T,l

    _,Bzero,Tzero,_=contact(ell,Padic(0))
    additive=-mu*ell*(Bzero+Tzero)

    def selected_case(W,o,k,sign):
        bsign=1 if k!=2 else -1
        e0=slots[o].epsilon+(bsign==1)
        e1=slots[1-o].epsilon+(bsign==-1)
        kpow=2*max(e0,e1)+1
        co,cr=[slots[i].annihilator for i in (o,1-o)]
        h,_=crt((((co-1)//2,co),((cr+1)//2,cr),((p-bsign)*pow(2,-1,p*p)%(p*p),p*p)))
        mod=co*cr*p**kpow
        i=((W*(2*h+1)-1)*pow(2,-1,mod))%mod+mod
        j=i-W
        assert (2*i+1-W*(2*h+1))%mod==0 and (2*j+1-W*(2*h-1))%mod==0
        assert (2*i+1)%(co*p**(bsign==1))==0
        assert (2*j+1)%(cr*p**(bsign==-1))==0
        a=W*W
        D,Ec,f,g,u,v,lam,tsource=[],[],[],[],[],[],[],[]
        carrier=[]
        for slot in slots:
            x,y=slot.multiple(W,False)
            sc=y/x
            lam_i=W/sc
            D_i=lam_i**2*x
            ec=lam_i**2
            tau,r=divmod(W,2)
            sc_aux=slot.ref(tau)[0] if r else None
            if sc_aux is None:
                cx,cy=slot.multiple(tau,True)
                sc_aux=cy/(2*cx)
            tsource.append(sc/sc_aux)
            f0,g0,Z0=slot.ref(h)
            fi,gi,Z=lam_i*f0,lam_i*g0,lam_i*Z0
            ui,vi=W*lam_i*slot.ref(i)[0],W*lam_i*slot.ref(j)[0]
            pu,pv=slot.multiple(2*i+1,False),slot.multiple(2*j+1,False)
            Lm=W*lam_i*(pu[1]+pv[1])/(pu[0]-pv[0])
            L=(Lm-D_i-Padic(a)/2)/2
            s,t=(ui+vi)/2,(ui-vi)/2
            carrier+=(
                D_i*(D_i-a)-slot.gamma*ec**2,
                ec-lam_i**2,
                fi*gi+lam_i**2+4*(slot.theta+slot.gamma/slot.theta)*lam_i*Z,
                (fi+gi)**2-16*slot.b**2*Z*(lam_i+4*slot.theta*Z),
                slot.theta*s*s-L*(L+a),
                slot.theta*t*t-L*(L+2*D_i)-a*D_i,
            )
            for array,val in zip((D,Ec,f,g,u,v,lam),(D_i,ec,fi,gi,ui,vi,lam_i),strict=True):
                array.append(val)
        assert all(x.v==0 for x in (*D,*Ec,*lam))
        q0=a/(tsource[0]*tsource[1])
        qd=D[0]*D[1]
        assert (q0*q0-qd).v>=12
        A=(-ell+sign*q0)/(2*scales[k])+p
        P,B,T,NN=contact(A,qd)
        assert (A.v,B.v,T.v)==(0,bsign,-bsign)
        J=-sum(ui-fi for ui,fi in zip(u,f,strict=True))
        Kc=-sum(vi-gi for vi,gi in zip(v,g,strict=True))
        M=-sum(slot.rho*(ui+fi) for slot,ui,fi in zip(slots,u,f,strict=True))
        N=-sum(gi+lm for gi,lm in zip(g,lam,strict=True))
        Phi=mu*A*(B+T)+mu**3*W**4+additive
        assert (M.v,N.v,Phi.v)==(-e0,-e1,-1)
        assert min(J.v,Kc.v)>=0
        R=(J*J+Phi)/M
        V=(Kc*Kc+2*Phi+mu*W)/N
        assert (R.v,V.v)==(e0-1,e1-1)
        S=gamma*A
        det=A*A-S*S
        G=(A*R*R-B*V*V)/det
        Y=(A*V*V-T*R*R)/det
        H=(A-S)**2-2*R*V+G*Y
        assert (H/(A-S)**2-1).v>=1
        root=A-S
        for _ in range(7):
            root=(root+H/root)/2
        residuals=(*carrier,4*A*P-ell**2+qd,B*NN[2]-Kb*NN[0]*NN[1],B*T-S*S,
                   M*R-J*J-Phi,N*V-Kc*Kc-2*Phi-mu*W,A*G+B*Y-R*R,
                   T*G+A*Y-V*V,H-root**2)
        depth=min(x.v for x in residuals)
        assert depth>=12
        return dict(W=W,orientation=o,root=[k+1,sign],vB=B.v,depths=[e0,e1],
                    vR=R.v,vV=V.v,vH=H.v,residual_depth=depth)

    tests=[selected_case(w,o,k,sgn) for w,o,k,sgn in product((2,-2,3),range(2),range(3),(-1,1))]
    print(json.dumps(dict(prime=p,annihilators=[s.annihilator for s in slots],
                          checked=len(tests),min_depth=min(r['residual_depth'] for r in tests),
                          lifts=tests),indent=2))


if __name__=='__main__':
    main()
