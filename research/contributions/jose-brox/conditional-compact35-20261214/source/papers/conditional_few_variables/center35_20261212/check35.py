#!/usr/bin/env python3
"""Primary exact compiler for the centered 35-variable family.

The parameters below are illustrative instances for checking the polynomial
algebra. The global coefficient search is separate.
"""

from dataclasses import dataclass
from hashlib import sha256
import json
from math import gcd, lcm, prod
from random import Random

from sympy import QQ, Rational as Q, ZZ, isprime, legendre_symbol, symbols
from sympy.polys.rings import ring

NAMES = ("X a D0 D1 Ec0 Ec1 lam0 lam1 f0 f1 g0 g1 Z0 Z1 s0 s1 t0 t1 L0 L1 "
         "A P B T Rg Vg Gg Yg Pp Qp pp qp Kp Up Vp")
COORDS = symbols(NAMES)
SOURCE = ring(COORDS, QQ)[0]
TARGET = ring(COORDS, ZZ)[0]
LAMBDAS = (227, 787, 1627)
Q1, Q2 = 1907, 2467


@dataclass(frozen=True)
class Field:
    a: object
    b: object = Q(0)

    @staticmethod
    def coerce(x):
        return x if isinstance(x, Field) else Field(x)

    def __add__(self, x):
        x = self.coerce(x)
        return Field(self.a+x.a, self.b+x.b)

    __radd__ = __add__

    def __neg__(self):
        return Field(-self.a, -self.b)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return (-self) + x

    def __mul__(self, x):
        x = self.coerce(x)
        return Field(self.a*x.a + 2*self.b*x.b, self.a*x.b + self.b*x.a)

    __rmul__ = __mul__

    def parts(self):
        return self.a, self.b

    def tr(self):
        return 2*self.a

    def nm(self):
        return self.a*self.a-2*self.b*self.b


rho, theta, d, b = Field(0, 1), Field(1, 1), Field(3,-1), Field(4,-2)
assert theta*(rho-1) == Field(1) and b*b == theta-d*d*(rho-1)


def parameters(Lambda):
    kstar = Q(Q2, Q1**2)
    Theta0 = Q1*Q2*Lambda
    chi = 15*Q1*Lambda**5
    gamma = Q(7**10, 120*7**10+1)
    return (kstar*Lambda, (1,3,7), chi, gamma, (1,1), (1,1), Theta0)


def equations(values, params, c=1):
    ell, shifts, chi, gamma, alpha, beta, Theta0 = params
    alpha, beta = Field(*alpha), Field(*beta)
    mu = Q(1, 15*Theta0)
    X, a = values[:2]
    D, Ec, lam, f, g, Z, s, t, L = (Field(*values[i:i+2]) for i in range(2,20,2))
    A, P, B, T, Rg, Vg, Gg, Yg, Pp, Qp, pp, qp, Kp, Up, Vp = values[20:]
    eq = [a-(2*X+1)**2]
    for entry in (D*(D-a)-Ec*Ec, Ec-d*lam*lam,
                  f*g+lam*lam+4*(theta+d*d*(rho-1))*lam*Z,
                  (f+g)*(f+g)-16*b*b*Z*(lam+4*theta*Z),
                  theta*s*s-L*(L+a), theta*t*t-L*(L+2*D)-D*a):
        eq.extend(entry.parts())
    N1, N2, N3 = (x*A+P*Q(1,x)+ell for x in shifts)
    kappaB = Q(chi*shifts[2], shifts[0]*shifts[1])
    eq.extend((A*P-(ell**2+D.nm())/4, B*N3-kappaB*N1*N2))
    u, v = s+t, s-t
    J, M = (alpha*(u-f)).tr(), (rho*alpha*(u+f)).tr()
    Kc, N = (beta*(v-g)).tr(), (beta*(g+lam)).tr()
    phi = mu*A*(B+T)+mu**3*(1+Theta0**2*Ec.nm()+10*c*a*a)
    S = gamma*A
    H = (A-S)**2-2*Rg*Vg+Gg*Yg
    eq.extend((B*T-S*S, Rg*M-J*J-phi, Vg*N-Kc*Kc-2*phi,
               A*Gg+B*Yg-Rg*Rg, T*Gg+A*Yg-Vg*Vg))
    eq.extend((pp*pp-B*Pp, qp*qp-B*Qp, Up*Vp-H,
               (A+Pp)*Up-(A+Qp)*Kp, (A-Pp)*Vp-(A-Qp)*Kp))
    return eq


def primitive(poly):
    row = SOURCE.from_expr(poly)
    l = lcm(*(c.denominator for c in row.values()))
    scaled = {k:int(c*l) for k,c in row.items()}
    content = gcd(*scaled.values())
    result = TARGET.from_dict({k:a//content for k,a in scaled.items()})
    return result, Q(l, content)


def evaluate(poly, values):
    return sum(int(c)*prod(v**e for v,e in zip(values,k) if e) for k,c in poly.items())


def compile_quartic(params, c=1):
    raw = equations(COORDS, params, c)
    rows, scales = zip(*(primitive(poly) for poly in raw))
    assert len(rows)==25 and all(max(map(sum,row))==2 for row in rows)
    quartic = sum((p*p for p in rows), TARGET.zero)
    assert len(COORDS)==35 and max(map(sum,quartic))==4
    assert {i for k in quartic for i,e in enumerate(k) if e}==set(range(35))
    assert quartic[(4,)+(0,)*34]==16
    assert gcd(*(int(c) for c in quartic.values()))==1
    return rows, scales, quartic


def check(Lambda, c=1):
    params = parameters(Lambda)
    ell, shifts, chi, gamma, alpha, beta, Theta0 = params
    for p in (Q1,Q2,Lambda):
        assert isprime(p) and p%8==3 and p%7==3 and p%5==2
        assert legendre_symbol(7,p)==1 and legendre_symbol(-10,p)==-1
        assert all(x%p for x in shifts)
        assert len({x%p for a in shifts for x in (a,-a)})==6
    assert gcd(15*Theta0,int(gamma.p*gamma.q))==1
    assert 0<gamma<Q(1,100) and gamma.p%7**10==0
    assert all((c-1)%5==0 for c in (*alpha,*beta))
    rows, scales, quartic = compile_quartic(params, c)
    terms = sorted((k,int(v)) for k,v in quartic.items())
    digest = sha256(json.dumps(terms,separators=(',',':')).encode()).hexdigest()
    rng = Random(400+Lambda)
    for _ in range(16):
        values = [Q(rng.randrange(-17,18),rng.randrange(1,18)) for _ in COORDS]
        residuals = equations(values,params,c)
        integers = [r*c for r,c in zip(residuals,scales)]
        assert all(a==evaluate(b,values) for a,b in zip(integers,rows))
        assert evaluate(quartic,values)==sum(r*r for r in integers)
    return dict(Lambda=Lambda, q=Q1, qprime=Q2, ell=str(ell), chi=chi,
                Theta0=Theta0, gamma=str(gamma), shifts=shifts, alpha=alpha, beta=beta,
                terms=len(terms), largest=max(abs(v) for _,v in terms),
                digest=digest, variables=len(COORDS), rows=len(rows), degree=4,
                content=1, X4=16, evaluations=16)


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--coefficient-c', type=int, default=1)
    opts = parser.parse_args()
    print(json.dumps([check(Lambda, opts.coefficient_c) for Lambda in LAMBDAS],indent=2,sort_keys=True))
