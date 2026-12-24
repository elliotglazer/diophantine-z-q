"""Exact algebraic compression of alternate Center 35; no arithmetic oracle."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from math import gcd, prod
from sympy import Poly, QQ, Rational as Q, symbols

V = symbols('X a D0 D1 Ec0 Ec1 lam0 lam1 f0 f1 g0 g1 Z0 Z1 s0 s1 t0 t1 L0 L1 A P B Tg Rg Vg G Yg Pp Qp pp qp Kp Up Vp')
ell, q, rho = symbols('ell q rho')
X, a = V[:2]
D, E, lam, f, g, Z, s, t, L = (V[j]+rho*V[j+1] for j in range(2,20,2))
A,P,B,T,R,S,G,Y,Pp,Qp,pp,qp,K,U,Vp = V[20:]
gamma = Q(7**10,1+120*7**10)
Gamma = 3*(7-4*rho)**2
b = 12-7*rho
c1,c2,c3 = (i+1+Q(1,4*i) for i in (1,3,7))
bstar = Q(7,3)*c1*c2/c3
tstar = gamma**2/bstar
M = ell*q

def split(v):
    p = Poly(v,rho).rem(Poly(rho**2-2,rho))
    return p.nth(0),p.nth(1)

def tr(v): return 2*split(v)[0]
def nm(v):
    x,y = split(v)
    return x*x-2*y*y

def fieldrows(*rows): return [v for r in rows for v in split(r)]

N1,N2,N3 = (i*A+P/i+ell for i in (1,3,7))
H = (1-gamma)**2*A*A+G*Y-2*R*S
contact2 = ell*B*N3-Q(7,3)*q*N1*N2
last = [gamma**2*A*A-B*T,R*R-A*G-B*Y,S*S-T*G-A*Y,
        B*Pp-pp*pp,B*Qp-qp*qp,H-U*Vp,(A+Qp)*K-(A+Pp)*U,(A-Qp)*K-(A-Pp)*Vp]

def old_rows():
    # Polynomial multiples of the original alternate carrier rows.
    phi = M**2*A*(B+T)+a*a-bstar*M**3-tstar*ell**5*q
    return ([a-X*X]+fieldrows(D*D-a*D-Gamma*E*E,E-lam*lam,
         f*g+lam*lam-4*(1+Gamma)*lam*Z,(f+g)**2+16*b*b*Z*(4*Z-lam),
         s*s+L*(L+a),t*t+L*L+(a+2*L)*D)
         +[4*A*P+nm(D)-ell**2,contact2,
           M**3*(tr(-rho*(s+t+f))*R-tr(f-s-t)**2)-phi,
           M**3*(tr(-lam-g)*S-tr(g-s+t)**2)-2*phi-M**2*X]+last)

def new_rows():
    # a is now the scaled square register; s,t are old s+t,s-t.
    phi = q*(A*(B+T)+a*a)-bstar*ell*q*q-tstar*ell**3
    rows = ([M*a-X*X]+fieldrows(D*D-M*M*a*a/4-Gamma*E*E,E-lam*lam,
         f*g+lam*lam-4*(1+Gamma)*lam*Z,(f+g)**2+16*b*b*Z*(4*Z-lam),
         s*s+t*t+4*D*L+4*L*L,2*s*t-4*D*L-M*M*a*a)
         +[4*A*P+nm(D+M*a/2)-ell**2,contact2,
           M*q*(tr(-rho*(s+f))*R-tr(f-s)**2)-phi,
           M*q*(tr(-lam-g)*S-tr(g-t)**2)-2*phi-q*X]+last)
    rows[1] += Q(81,56)*rows[2]
    rows[5] += rows[3]
    rows[7] -= 2*rows[5]
    rows[8] -= 2*rows[6]
    return rows

def verify_equivalence(old,new):
    # Simultaneous invertible triangular change, preserving X.
    sub = dict(zip(V,V))
    sub[a]=M*a
    sub[V[2]]=V[2]+M*a/2
    sub[V[18]]=V[18]-M*a/2
    for i in range(2):
        sub[V[14+i]]=(V[14+i]+V[16+i])/2
        sub[V[16+i]]=(V[14+i]-V[16+i])/2
    r=[v.xreplace(sub) for v in old]
    for i in (0,1):
        p,z=r[9+i],r[11+i]
        r[9+i],r[11+i]=2*(p+z),2*(p-z)
    r[1]+=Q(81,56)*r[2]
    r[5]+=r[3]
    r[7]-=2*r[5]
    r[8]-=2*r[6]
    for i,(p,z) in enumerate(zip(r,new,strict=True)):
        assert Poly(p-(M*M/q if i in (15,16) else 1)*z,*V,ell,q,domain=QQ).is_zero, i

def primitive(r,l,k):
    return Poly(r.subs({ell:l,q:k}),*V,domain=QQ).clear_denoms(convert=True)[1].primitive()[1]

def stats(rows,l,k):
    rr=[primitive(r,l,k) for r in rows]
    assert len(rr)==25 and all(r.total_degree()==2 for r in rr)
    out=Counter()
    for r in rr:
        for (u,c),(v,d) in product(r.terms(),repeat=2):
            out[tuple(i+j for i,j in zip(u,v))]+=int(c*d)
    out={e:c for e,c in out.items() if c}
    assert out==sum((r*r for r in rr),rr[0]*0).as_dict()
    assert max(map(sum,out))==4 and out[(4,)+(0,)*34]==1
    assert len({i for e in out for i,k in enumerate(e) if k})==35
    assert gcd(*out.values())==1
    z=(1-gamma)*l
    zero=(0,)*20+(Q(l),Q(l,4),bstar*k,tstar*l*l/k)+(0,)*8+(z,z,z)
    assert len(zero)==35 and all(r.eval(dict(zip(V,zero)))==0 for r in rr)
    h=max(map(abs,out.values()))
    return dict(terms=len(out),height=h,bits=h.bit_length(),sha256=sha256(json.dumps(sorted(out.items()),separators=(',',':')).encode()).hexdigest())

def main():
    old,new=old_rows(),new_rows()
    verify_equivalence(old,new)
    support=set(); C=0
    for p in new:
        r=Poly(p,*V,ell,q,domain=QQ).clear_denoms(convert=True)[1]
        assert all((e[-2]<=2 and e[-1]<=2) or (e[-2]<=3 and e[-1]==0) for e in r.monoms())
        C+=sum(abs(int(c)) for c in r.coeffs())**2
        s={e[:35] for e in r.monoms()}
        support.update(tuple(i+j for i,j in zip(e,f)) for e,f in product(s,repeat=2))
    fixtures=[]
    for l,k in [(307,1249),(307,1249*1601),(1000003,1249)]:
        o,n=stats(old,l,k),stats(new,l,k)
        assert n['terms']<=len(support) and n['height']<=C*max((l*k)**4,l**6)
        assert o['height']>=bstar**2*(l*k)**6 and o['height']>=tstar**2*l**10*k*k
        fixtures.append(dict(ell=l,qstar=k,old=o,new=n))
    print(json.dumps(dict(variables=35,quadratic_rows=25,degree=4,uniform_support_cap=len(support),height_constant=C,formal_row_identities=25,fixtures=fixtures),indent=2))

if __name__=='__main__': main()
