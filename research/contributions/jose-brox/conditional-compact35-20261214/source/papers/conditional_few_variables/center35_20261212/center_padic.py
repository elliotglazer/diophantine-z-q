#!/usr/bin/env python3
"""All six centered contact lifts at a prime with two useful odd orders."""

from argparse import ArgumentParser
from itertools import product
import json

from odd_gate_padic import P,TARGET,Padic,Slot,Original,roots,prepare_labels,root_of_two

LAMBDA=83
ALPHA=(1,2,3)
CHI=15*LAMBDA**5
C=-2


def carrier(slot,orig,W,h,i,j):
    x,y=orig.multiple(W)
    sc=y/x
    lam=W/sc
    d=slot.d0
    a=W*W
    D=lam**2*x
    ec=d*lam**2
    f0,g0,Z0=roots(slot,h)
    f,g,Z=lam*f0,lam*g0,lam*Z0
    u=W*lam*roots(slot,i)[0]
    v=W*lam*roots(slot,j)[0]
    p,q=orig.multiple(2*i+1),orig.multiple(2*j+1)
    ell=W*lam*(p[1]+q[1])/(p[0]-q[0])
    L=(ell-D-Padic(a)/2)/2
    s,t=(u+v)/2,(u-v)/2
    b=2*slot.rho/slot.theta
    residuals=(D*(D-a)-ec**2,ec-d*lam**2,
               f*g+lam**2+4*(slot.theta+d*d/slot.theta)*lam*Z,
               (f+g)**2-16*b*b*Z*(lam+4*slot.theta*Z),
               slot.theta*s*s-L*(L+a),slot.theta*t*t-L*(L+2*D)-a*D)
    assert min(z.v for z in residuals)>=TARGET
    fc=roots(slot,(W-1)//2)[0] if W!=1 else Padic(1)
    t0=sc/fc
    return dict(D=D,ec=ec,lam=lam,u=u,v=v,f=f,g=g,source=t0,residuals=residuals)


def local_lift(slots,orig,W,o,contact,sign,extra,params):
    ell,als,chi,c,theta0,offsets=params
    target_b=1 if contact!=2 else -1
    h,i,j,depths=prepare_labels(slots,W,o,target_b,extra)
    a=W*W
    co=[carrier(s,t,W,h,i,j) for s,t in zip(slots,orig,strict=True)]
    q=-co[0]['D']*co[1]['D']
    Q0=a/(co[0]['source']*co[1]['source'])
    assert (Q0**2-q).v>=TARGET
    A=(-ell+sign*Q0)/(2*als[contact])+P
    Pc=(ell**2-q)/(4*A)
    n=[al*A+Pc/al+ell for al in als]
    # chi is integral here, but use p-adic division throughout.
    B=Padic(chi*als[2])*n[0]*n[1]/(als[0]*als[1]*n[2])
    T=c*c*A*A/B
    assert (A.v,B.v,T.v)==(0,target_b,-target_b)
    marks=[(-ell+sgn*Q0)/(2*al) for al in als for sgn in (-1,1)]
    nr=[(A-r).v for r in marks]
    assert nr.count(1)==1 and nr.count(0)==5
    pivot=marks[1]
    packet_identity=Padic(0)
    if nr[1]==0:
        qpoly=Padic(1)
        for k,r in enumerate(marks):
            if k!=1:
                qpoly*=pivot-r
        a_star=7/(chi*qpoly)
        N0=a_star/(A-pivot)
        shifts=[N0+a_star/(pivot-r) for k,r in enumerate(marks) if k!=1]
        assert [x.v for x in shifts].count(1)==1
        assert [x.v for x in shifts].count(0)==4
        expected,prod=Padic(7),Padic(chi)
        for v in shifts:
            expected*=v
        for r in marks:
            prod*=A-r
        packet_identity=N0**6*prod-expected
    assert all(r['lam'].v==0 and r['D'].v==0 for r in co)
    assert (co[o]['f'].v,co[1-o]['g'].v)==tuple(-d for d in depths)
    assert (co[o]['u'].v,co[1-o]['v'].v)==tuple(-d for d in depths)

    alpha,beta=[slot.theta for slot in slots],[slot.theta for slot in slots]
    J=sum(alpha[k]*(x['u']-x['f']) for k,x in enumerate(co))
    K=sum(beta[k]*(x['v']-x['g']) for k,x in enumerate(co))
    M=sum(slots[k].rho*alpha[k]*(x['u']+x['f']) for k,x in enumerate(co))+offsets[0]
    N=sum(beta[k]*(x['g']+x['lam']) for k,x in enumerate(co))+offsets[1]
    assert min(J.v,K.v)>=0 and (M.v,N.v)==tuple(-d for d in depths)
    ec0,ec1=[x['ec'] for x in co]
    Phi=A*(B+T)/(15*theta0)+(1+theta0**2*ec0*ec1+10*a*a)/(15*theta0)**3
    assert Phi.v==-1
    R=(J*J+Phi)/M
    V=(K*K+2*Phi)/N
    assert (R.v,V.v)==tuple(d-1 for d in depths)
    det=(1-c*c)*A*A
    G=(A*R*R-B*V*V)/det
    Y=(A*V*V-T*R*R)/det
    S=c*A
    H=(A-S)**2-2*R*V+G*Y
    cross=Y+S*G/B
    assert ((A-S)**2*H-((A-S)**2-R*V)**2+A*B*cross**2).v>=TARGET
    quotient=H/(A-S)**2
    assert (quotient-1).v>=1 and H.v==0
    root=Padic(1)
    for _ in range(8):
        root=(root+quotient/root)/2
    pole=(A-S)*root
    residuals=(*(r for x in co for r in x['residuals']),
               4*A*Pc-ell**2+q,
               als[0]*als[1]*B*n[2]-chi*als[2]*n[0]*n[1],
               B*T-c*c*A*A,M*R-J*J-Phi,N*V-K*K-2*Phi,
               A*G+B*Y-R*R,T*G+A*Y-V*V,pole*pole-H,packet_identity)
    precision=min(r.v for r in residuals)
    assert precision>=TARGET
    return dict(W=W,orientation=o,root=[contact+1,sign],vA=A.v,vB=B.v,
                depths=depths,vR=R.v,vV=V.v,vH=H.v,min_depth=precision)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--compiler-fixture', action='store_true')
    args=parser.parse_args()
    if args.compiler_fixture:
        q1,q2,large=1907,2467,227
        params=(Padic(q2*large)/q1**2,(1,3,7),15*q1*large**5,
                Padic(7**10)/(120*7**10+1),q1*q2*large,(0,0))
    else:
        large=LAMBDA
        params=(Padic(LAMBDA),ALPHA,CHI,Padic(C),LAMBDA,(2,-3))
    rho=root_of_two(9633)
    slots=(Slot(rho,43993),Slot(-rho,2753))
    original=(Original(rho),Original(-rho))
    assert tuple(s.epsilon for s in slots)==(1,1)
    for slot,orig in zip(slots,original,strict=True):
        point=orig.multiple(slot.annihilator)
        assert point[0].v==-2 and point[1].v==-3
    tests=[local_lift(slots,original,W,o,contact,sign,extra,params) for W,o,contact,sign,extra in product(
        (1,-1,3,-3),(0,1),range(3),(-1,1),(1,2))]
    print(json.dumps(dict(prime=P,Lambda=large,compiler_fixture=args.compiler_fixture,annihilators=[s.annihilator for s in slots],
                          checked=len(tests),min_depth=min(r['min_depth'] for r in tests),
                          lifts=tests),indent=2))


if __name__=='__main__':
    main()
