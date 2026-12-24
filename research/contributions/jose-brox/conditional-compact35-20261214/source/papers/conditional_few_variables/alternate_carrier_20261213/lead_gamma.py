#!/usr/bin/env python3
"""Second compilation of the alternate chart and exact illustrative lifts.

The nonzero tests change two coefficients, namely the product Q_* and
the coefficient of W in the last trace equation. These examples exercise
the identities, not the global arithmetic choice of a defining polynomial.
"""

from hashlib import sha256
from pathlib import Path
import json
import sys

from sympy import Rational as Q, sqrt

from independent_gamma import K, exact_point, gamma as curve_a, ref, norm, rho

sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'center35_20261212'))
from check35 import Field, primitive, evaluate, COORDS, TARGET

GAMMA = Q(7**10, 1 + 120*7**10)
SHIFTS = (1, 3, 7)
BASE = Path(__file__).resolve().parent


def setup(qstar, large):
    kappa = Q(7,3)*qstar/large
    mu = 1/(large*qstar)
    c1,c2,c3 = (x + 1 + Q(1,4*x) for x in SHIFTS)
    b0 = large*kappa*c1*c2/c3
    t0 = (GAMMA*large)**2/b0
    return mu, kappa, b0, t0


def equations(values, qstar, large, nu):
    mu, kappa, b0, t0 = setup(qstar, large)
    X,a = values[:2]
    D,E,z,f,g,Z,s,t,L = (Field(*values[i:i+2]) for i in range(2,20,2))
    A,P,B,T,R,V,G,Y,Ps,Qs,p,q,Ks,U,Vp = values[20:]
    d,b = Field(7,-4),Field(12,-7)
    r = Field(0,1)
    eq = [X*X-a]
    for term in (D*D-a*D-3*d*d*E*E, z*z-E, f*g+z*z-4*(1+3*d*d)*z*Z,
                 (f+g)*(f+g)+16*b*b*Z*(4*Z-z),
                 s*s+L*(L+a), t*t+L*L+(a+2*L)*D):
        eq.extend(term.parts())
    N1,N2,N3 = (i*A+P*Q(1,i)+large for i in SHIFTS)
    eq.extend((4*A*P+D.nm()-large**2, kappa*N1*N2-B*N3))
    u,v = s+t,s-t
    J,M,C,N = (f-u).tr(), (-r*(u+f)).tr(), (g-v).tr(), (-z-g).tr()
    phi = (A*(B+T)-large*(b0+t0))*mu + (mu**3)*a*a
    S = GAMMA*A
    H = (A-S)**2 + G*Y - 2*R*V
    eq.extend((M*R-J*J-phi, N*V-C*C-2*phi-nu*X, S*S-B*T,
               R*R-A*G-B*Y, V*V-T*G-A*Y))
    eq.extend((B*Ps-p*p, B*Qs-q*q, H-U*Vp,
               (A+Qs)*Ks-(A+Ps)*U, (A-Qs)*Ks-(A-Ps)*Vp))
    return eq


def compile_rows(qstar, large, nu):
    rows = [primitive(v)[0] for v in equations(COORDS,qstar,large,nu)]
    assert len(rows)==25 and all(max(map(sum,row))==2 for row in rows)
    poly = sum((p*p for p in rows), TARGET.zero)
    assert len(COORDS)==35 and max(map(sum,poly))==4
    assert {i for k in poly for i,e in enumerate(k) if e}==set(range(35))
    assert poly[(4,)+(0,)*34]==1
    return rows, poly


def unpack(v):
    w = K.to_sympy(v).expand()
    return w.coeff(sqrt(2),0), w.coeff(sqrt(2),1)


def tr(v):
    return 2*unpack(v)[0]


def verify_lifts(m, tau, torsion, h, j, k):
    x,y = exact_point(m,tau)
    W = Q(m)
    a = W**2
    z = m*x/y
    D,E = x*z*z,z*z
    f,g,Z = [z*v for v in ref(exact_point(h,torsion,True))]
    i = j+m
    u,v = [m*z*ref(exact_point(t,torsion,True))[0] for t in (i,j)]
    x1,y1 = exact_point(2*i+1)
    x2,y2 = exact_point(2*j+1)
    if x1==x2:
        assert y1==-y2
        slope = (3*x1*x1-curve_a)/(2*y1)
    else:
        slope = (y1+y2)/(x1-x2)
    L = (m*z*slope-D-K.convert(a/2))/2
    s,t = (u+v)/2,(u-v)/2
    fields = tuple(c for p in (D,E,z,f,g,Z,s,t,L) for c in unpack(p))
    J,M,C,N = tr(f-u),-tr(rho*(u+f)),tr(g-v),-tr(g+z)
    assert M*N
    large = Q(307)
    A = -large/2
    P = (large**2 - norm(D))/(4*A)
    n1,n2,n3 = (c*A+P/c+large for c in SHIFTS)
    S = GAMMA*A
    B = -S/k**2
    T = S*S/B
    qstar = large*3*B*n3/(7*n1*n2)
    assert qstar>0
    mu,_,b0,t0 = setup(qstar,large)
    phi = mu*(A*(B+T)-large*(b0+t0))+mu**3*a*a
    R = (J*J+phi)/M
    V = k*R
    nu = (N*V-C*C-2*phi)/W
    G = R**2/(A-S)
    Y = k*k*G
    Ks = (A-S)-R*V/(A-S)
    assert R*V*G*Y*nu*Ks
    assert Ks**2==(A-S)**2 - 2*R*V + G*Y
    rows,poly = compile_rows(qstar,large,nu)
    for p in (0,11):
        Ps = p*p/B
        values = (W,a,*fields,A,P,B,T,R,V,G,Y,Ps,Ps,p,p,Ks,Ks,Ks)
        assert not any(equations(values,qstar,large,nu))
        assert not any(evaluate(row, values) for row in rows)
        assert not evaluate(poly, values)
    k0 = large*(1-GAMMA)
    zero = (0,)*20 + (large,large/4,b0,t0)+(0,)*8+(k0,k0,k0)
    assert not evaluate(poly,zero)
    return dict(m=m,tau=tau,moving_torsion=torsion,h=h,j=j,ratio=k,
                tangency=(x1==x2),terms=len(poly),nonzero_input_lifts=2)


def main():
    report = json.loads((BASE/'compile_alternate.json').read_text())
    large = Q(report['large'])
    qstar = Q(1)
    for p in report['auxiliary']:
        qstar *= p
    rows,poly = compile_rows(qstar,large,1/(large*qstar))
    payload = json.dumps(sorted((k,int(v)) for k,v in poly.items()),separators=(',',':'))
    digest = sha256(payload.encode()).hexdigest()
    assert digest==report['sha256']
    assert len(poly)==report['terms'] and len(rows)==report['quadratic_rows']
    examples = [verify_lifts(m,tau,c,h,j,k) for m,tau,c,h,j,k in CASES]
    print(json.dumps(dict(digest=digest,terms=len(poly),examples=examples),indent=2))


CASES = [(m,tau,c,1+c,-(m+1)//2,2)
         for m in (-3,-2,-1,1,2,3) for tau in (0,1)
         for c in (tau ^ int(m<0),)]
if __name__=='__main__':
    main()
