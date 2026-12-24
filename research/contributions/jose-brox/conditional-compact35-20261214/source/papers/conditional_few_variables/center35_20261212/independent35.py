#!/usr/bin/env python3
"""Independent expansion of the 35-coordinate centered quartic."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from pathlib import Path
from random import Random

from sympy import Poly, QQ, Rational as Q, symbols

NAMES = ('X a D0 D1 Ec0 Ec1 lam0 lam1 f0 f1 g0 g1 Z0 Z1 s0 s1 '
         't0 t1 L0 L1 A P B T Rg Vg Gg Yg Pp Qp pp qp Kp Up Vp')
VARS = symbols(NAMES)
FRESH, CURVE = 1907, 2467
GAMMA = Q(7**10,120*7**10+1)
FIXTURES = tuple((Q(CURVE*large,FRESH**2),(1,3,7),15*FRESH*large**5,
                  GAMMA,(1,1),(1,1),FRESH*CURVE*large) for large in (227,787,1627))
rho = symbols('rho')


def split(f):
    reduced=Poly(f,rho).rem(Poly(rho**2-2,rho))
    return (reduced.nth(0),reduced.nth(1))


def trace(f):
    return 2*split(f)[0]


def norm(f):
    u,v=split(f)
    return u*u-2*v*v


def build(fixture, coefficient_c=1):
    ell,als,chi,gamma,alpha_pair,beta_pair,theta0=fixture
    X,a=VARS[:2]
    D,Ec,lam,f,g,Z,s,t,L=(VARS[j]+rho*VARS[j+1] for j in range(2,20,2))
    A,P,B,T,Rg,Vg,Gg,Yg,Pp,Qp,pp,qp,Kp,Up,Vp=VARS[20:]
    theta,d=1+rho,3-rho
    b=2*rho*(rho-1)
    field_rows=(
        D*(D-a)-Ec**2,
        Ec-d*lam**2,
        f*g+lam**2+4*(theta+d**2*(rho-1))*lam*Z,
        (f+g)**2-16*b**2*Z*(lam+4*theta*Z),
        theta*s*s-L*(L+a),
        theta*t*t-L*(L+2*D)-a*D,
    )
    Qc=-norm(D)
    d1,d2,d3=(al*A+P*Q(1,al)+ell for al in als)
    kappa_b=Q(chi*als[2],als[0]*als[1])
    contact=(A*P-(ell**2-Qc)/4,B*d3-kappa_b*d1*d2)
    u,v=s+t,s-t
    alpha=alpha_pair[0]+rho*alpha_pair[1]
    beta=beta_pair[0]+rho*beta_pair[1]
    J=trace(alpha*(u-f))
    M=trace(rho*alpha*(u+f))
    K=trace(beta*(v-g))
    N=trace(beta*(g+lam))
    S=gamma*A
    mu=Q(1,15*theta0)
    Phi=mu*A*(B+T)+mu**3*(1+theta0**2*norm(Ec)+10*coefficient_c*a*a)
    gate=(
        B*T-S*S,
        Rg*M-J*J-Phi,
        Vg*N-K*K-2*Phi,
        A*Gg+B*Yg-Rg**2,
        T*Gg+A*Yg-Vg**2,
    )
    H=(A-S)**2-2*Rg*Vg+Gg*Yg
    terminal=(
        pp**2-B*Pp,qp**2-B*Qp,Up*Vp-H,
        (A+Pp)*Up-(A+Qp)*Kp,(A-Pp)*Vp-(A-Qp)*Kp,
    )
    return (a-(2*X+1)**2,*(x for row in field_rows for x in split(row)),*contact,*gate,*terminal)


def evaluate(row,values,mod):
    return sum(c*prod(pow(x,k,mod) for x,k in zip(values,e,strict=True) if k)
               for e,c in row.items())%mod


def expand_fixture(fixture, primitive=True, coefficient_c=1):
    rows=[Poly(f,*VARS,domain=QQ).clear_denoms(convert=True)[1] for f in build(fixture,coefficient_c)]
    if primitive:
        rows=[f.primitive()[1] for f in rows]
    assert len(rows)==25 and all(f.total_degree()==2 for f in rows)
    out=Counter()
    integer_rows=[]
    for row in rows:
        terms={e:int(c) for e,c in row.as_dict().items()}
        integer_rows.append(terms)
        for (e,c),(f,d) in product(terms.items(),repeat=2):
            out[tuple(a+b for a,b in zip(e,f,strict=True))]+=c*d
    out={e:c for e,c in out.items() if c}
    assert out==sum((f*f for f in rows),rows[0]*0).as_dict()
    assert max(map(sum,out))==4 and out[(4,)+(0,)*34]==16
    assert len({i for e in out for i,k in enumerate(e) if k})==len(VARS)==35
    rng=Random(int(fixture[0]))
    for mod,_ in product((7,29,193,421,1009),range(5)):
        values=[rng.randrange(mod) for _ in VARS]
        assert evaluate(out,values,mod)==sum(evaluate(r,values,mod)**2 for r in integer_rows)%mod
    encoded=json.dumps(sorted(out.items()),separators=(',',':')).encode()
    ell,als,chi,gamma,alpha,beta,theta0=fixture
    return dict(fixture=[str(ell),list(als),chi,str(gamma),list(alpha),list(beta),theta0],
                variables=len(VARS),rows=len(rows),degree=4,content=gcd(*out.values()),
                terms=len(out),largest=max(map(abs,out.values())),digest=sha256(encoded).hexdigest(),
                modular_checks=25,input_coefficient=16,coefficient_c=str(coefficient_c))


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--receipt',type=Path)
    parser.add_argument('--least-denominator-only',action='store_true')
    parser.add_argument('--coefficient-c',type=Q,default=Q(1))
    args=parser.parse_args()
    reports=[expand_fixture(f,not args.least_denominator_only,args.coefficient_c) for f in FIXTURES]
    if args.receipt is not None:
        text=args.receipt.read_text()
        expected=json.loads(text) if text.lstrip().startswith('[') else [json.loads(r) for r in text.splitlines()]
        for actual,other in zip(reports,expected,strict=True):
            keys=('digest','variables','rows','degree','content','terms','largest','input_coefficient')
            for key in keys:
                if key in other:
                    assert actual[key]==other[key], (key,actual[key],other[key])
    for report in reports:
        print(json.dumps(report,separators=(',',':')))


if __name__=='__main__':
    main()
