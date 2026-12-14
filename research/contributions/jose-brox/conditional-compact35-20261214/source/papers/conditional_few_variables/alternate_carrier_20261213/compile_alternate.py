#!/usr/bin/env python3
"""Independent sparse compiler and exact zero-fiber replay for A=A_c."""

from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from random import Random

from sympy import Poly, QQ, Rational as Q, symbols

COORDINATES = (
    "X a D0 D1 Ec0 Ec1 lam0 lam1 f0 f1 g0 g1 Z0 Z1 s0 s1 "
    "t0 t1 L0 L1 A P B Tg Rg Vg G Yg Pp Qp pp qp Kp Up Vp"
)
VARS = symbols(COORDINATES)
RHO = symbols("rho")
GAMMA = Q(7**10, 1 + 120*7**10)


def split(value):
    p = Poly(value, RHO).rem(Poly(RHO**2 - 2, RHO))
    return p.nth(0), p.nth(1)


def tr(value):
    return 2*split(value)[0]


def norm(value):
    a, b = split(value)
    return a*a - 2*b*b


def constants(large, auxiliary):
    qstar = prod(auxiliary)
    ell, chi, mu = Q(large), Q(qstar, large), Q(1, large*qstar)
    kappa = 7*chi/3
    c1, c2, c3 = [alpha + 1 + Q(1, 4*alpha) for alpha in (1, 3, 7)]
    Bzero = kappa*ell*c1*c2/c3
    Tzero = (GAMMA*ell)**2/Bzero
    Czero = -mu*ell*(Bzero + Tzero)
    return ell, mu, kappa, Czero, Bzero, Tzero


def build(large, auxiliary):
    X, a = VARS[:2]
    D, Ec, lam, f, g, Z, s, t, L = (
        VARS[j] + RHO*VARS[j+1] for j in range(2, 20, 2)
    )
    A, P, B, Tg, Rg, Vg, G, Yg, Pp, Qp, pp, qp, Kp, Up, Vp = VARS[20:]
    theta = -1
    gamma = 3*(7 - 4*RHO)**2
    b = 12 - 7*RHO
    carrier = (
        D*(D-a) - gamma*Ec**2,
        Ec - lam**2,
        f*g + lam**2 + 4*(theta-gamma)*lam*Z,
        (f+g)**2 - 16*b**2*Z*(lam+4*theta*Z),
        theta*s*s - L*(L+a),
        theta*t*t - L*(L+2*D) - a*D,
    )
    ell, mu, kappa, Czero, Bzero, Tzero = constants(large, auxiliary)
    N1, N2, N3 = (alpha*A + P/alpha + ell for alpha in (1, 3, 7))
    contact = (A*P - (ell**2-norm(D))/4, B*N3 - kappa*N1*N2)
    S = GAMMA*A
    J, M = tr(theta*(s+t-f)), tr(RHO*theta*(s+t+f))
    K, N = tr(theta*(s-t-g)), tr(theta*(g+lam))
    Phi = mu*A*(B+Tg) + mu**3*a*a + Czero
    gate = (
        B*Tg-S*S, Rg*M-J*J-Phi, Vg*N-K*K-2*Phi-mu*X,
        A*G+B*Yg-Rg**2, Tg*G+A*Yg-Vg**2,
    )
    H = (A-S)**2 - 2*Rg*Vg + G*Yg
    terminal = (
        pp*pp-B*Pp, qp*qp-B*Qp, Up*Vp-H,
        (A+Pp)*Up-(A+Qp)*Kp, (A-Pp)*Vp-(A-Qp)*Kp,
    )
    rows = (a-X*X, *(v for row in carrier for v in split(row)), *contact, *gate, *terminal)
    z = (1-GAMMA)*ell
    zero = (0,)*20 + (ell, ell/4, Bzero, Tzero) + (0,)*8 + (z, z, z)
    assert len(VARS) == len(zero) == 35
    assert all(row.subs(dict(zip(VARS, zero, strict=True))) == 0 for row in rows)
    return rows


def evaluate(terms, values, mod):
    return sum(c*prod(pow(x,k,mod) for x,k in zip(values,e,strict=True) if k)
               for e,c in terms.items()) % mod


def check(large, auxiliary):
    qrows = build(large, auxiliary)
    rows = [
        Poly(r,*VARS,domain=QQ).clear_denoms(convert=True)[1].primitive()[1]
        for r in qrows
    ]
    assert len(rows) == 25 and all(r.total_degree() == 2 for r in rows)
    out = Counter()
    dictionaries = []
    for row in rows:
        terms = {e:int(c) for e,c in row.as_dict().items()}
        dictionaries.append(terms)
        for (e,c),(f,d) in product(terms.items(), repeat=2):
            out[tuple(a+b for a,b in zip(e,f,strict=True))] += c*d
    out = {e:c for e,c in out.items() if c}
    assert out == sum((r*r for r in rows),rows[0]*0).as_dict()
    assert max(map(sum,out)) == 4 and out[(4,)+(0,)*34] == 1
    assert len({i for e in out for i,k in enumerate(e) if k}) == 35
    rng = Random(large)
    for mod,_ in product((7,29,193,421,1009),range(5)):
        values = [rng.randrange(mod) for _ in VARS]
        assert evaluate(out,values,mod) == sum(evaluate(r,values,mod)**2 for r in dictionaries) % mod
    payload = json.dumps(sorted(out.items()),separators=(',',':')).encode()
    return dict(large=large,auxiliary=auxiliary,variables=len(VARS),quadratic_rows=len(rows),
                degree=4,terms=len(out),content=gcd(*out.values()),
                largest=max(map(abs,out.values())),input_X4=1,zero_verified=True,
                modular_checks=25,sha256=sha256(payload).hexdigest())


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large',type=int,default=307)
    parser.add_argument('--auxiliary',type=int,nargs='+',default=[1249])
    args = parser.parse_args()
    print(json.dumps(check(args.large,args.auxiliary),indent=2))
