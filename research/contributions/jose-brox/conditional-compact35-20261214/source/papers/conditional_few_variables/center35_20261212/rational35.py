#!/usr/bin/env python3
"""A split-prime fixture and exact zeros of adjusted test polynomials.

The split fixture omits the unknown field and the final finite search.
To test complete rational zeros we separately adjust chi and the
projections. These instances test identities only.
"""

from hashlib import sha256
import json
from math import gcd, prod

from sympy import Rational as Q, isprime, sqrt

from check35 import compile_quartic, evaluate, equations, COORDS
from independent35 import expand_fixture, build, VARS
from check_split import PRIMES
from odd_carrier import K, d, theta, rho, reference, iso_point, multiple, trace, slope

C0 = 204277
LARGE = 6603380268187
THETA0 = LARGE*prod(PRIMES)
GAMMA = Q(7**10,120*7**10+1)
SHIFTS = (1,3,7)


def split_fixture():
    assert isprime(LARGE) and LARGE%8==3 and LARGE%7==3 and LARGE%5==2
    assert C0%12==1 and gcd(C0,35)==1 and LARGE%C0==1
    assert all(pow(-10*C0,p//2,p)==p-1 for p in (*PRIMES,LARGE))
    assert all(pow(LARGE,p//2,p)==p-1 for p in PRIMES)
    assert gcd(15*THETA0,int(GAMMA.p*GAMMA.q))==1
    fixture=(Q(LARGE),SHIFTS,15*THETA0,GAMMA,(1,1),(1,1),THETA0)
    _,_,poly=compile_quartic(fixture,C0)
    terms=sorted((e,int(c)) for e,c in poly.items())
    digest=sha256(json.dumps(terms,separators=(',',':')).encode()).hexdigest()
    result=expand_fixture(fixture,True,C0)
    assert result['digest']==digest and result['terms']==len(terms)
    assert result['content']==1
    return result


def entries(x):
    y=K.to_sympy(x).expand()
    return (y.coeff(sqrt(2),0),y.coeff(sqrt(2),1))


def norm(x):
    a,b=entries(x)
    return a*a-2*b*b


def full_zero_pair(m,h):
    # For W=m and W=-m all coordinates except X can be identical.
    # Choose the projections to give J=Kc=0. Force the norm to
    # be a square by prescribing B=-S/(Vg/Rg)^2 before solving for chi.
    a=Q(m*m)
    x,y=multiple(m,False)
    lam=m*x/y
    D,Ec=x*lam**2,d*lam**2
    f,g,Z=(lam*r for r in reference(iso_point(h)))
    i=h+(m-1)//2
    j=i-m
    u=m*lam*reference(iso_point(i))[0]
    v=m*lam*reference(iso_point(j))[0]
    s,t=(u+v)/2,(u-v)/2
    lc=m*lam*slope(multiple(2*i+1,False),multiple(2*j+1,False))
    L=(lc-D-K.convert(a/2))/2
    assert -m*lam*reference(iso_point(-i-1))[0]==u
    assert -m*lam*reference(iso_point(-j-1))[0]==v
    alpha=theta if u==f else rho/(u-f)
    beta=theta if v==g else rho/(v-g)
    assert trace(alpha*(u-f))==trace(beta*(v-g))==0
    M=trace(rho*alpha*(u+f))
    N=trace(beta*(g+lam))
    assert M*N
    ell=Q(LARGE)
    A=-ell/2
    P=(ell**2+norm(D))/(4*A)
    n1,n2,n3=(l*A+P/l+ell for l in SHIFTS)
    S=GAMMA*A
    k=2*M/N
    B=-S/k**2
    chi=B*n3/(n1*n2)*Q(3,7)
    assert chi>0
    T=S*S/B
    mu=Q(1,15*THETA0)
    Phi=mu*A*(B+T)+mu**3*(1+THETA0**2*norm(Ec)+10*C0*a*a)
    Rg,Vg=Phi/M,2*Phi/N
    Gg=Rg**2/(A-S)
    Yg=k**2*Gg
    Kp=(A-S)-Rg*Vg/(A-S)
    assert Rg*Vg*Kp*Gg*Yg
    assert Kp**2==(A-S)**2-2*Rg*Vg+Gg*Yg
    fixture=(ell,SHIFTS,chi,GAMMA,entries(alpha),entries(beta),THETA0)
    rows,_,poly=compile_quartic(fixture,C0)
    expanded=build(fixture,C0)
    tests=0
    for W in (m,-m):
        for p in (0,11):
            Pp=Q(p**2)/B
            vals=(Q(W-1,2),a,*(x for e in (D,Ec,lam,f,g,Z,s,t,L)
                               for x in entries(e)),A,P,B,T,Rg,Vg,Gg,Yg,
                  Pp,Pp,Q(p),Q(p),Kp,Kp,Kp)
            assert len(vals)==len(COORDS)==len(VARS)
            assert all(r==0 for r in equations(vals,fixture,C0))
            sub=dict(zip(VARS,vals,strict=True))
            assert all(r.xreplace(sub)==0 for r in expanded)
            assert all(evaluate(row,vals)==0 for row in rows)
            assert evaluate(poly,vals)==0
            tests+=1
    return dict(m=m,h=h,inputs=[(m-1)//2,(-m-1)//2],zeros=tests,
                terms=len(poly),minimum_nonzero_outputs=5)


if __name__=='__main__':
    print(json.dumps(dict(split=split_fixture(),adjusted=[full_zero_pair(m,h)
                      for m in (1,3,5) for h in (2,3)]),indent=2))
