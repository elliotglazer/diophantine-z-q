#!/usr/bin/env python3
"""A complete finite sign computation for the field K(i).

The Galois field from the individual fixed-curve tests and the final finite
search are absent. This is a local example, not a defining specialization.
"""

from hashlib import sha256
import json
from math import gcd, lcm, prod

from sympy import factorint, isprime, sqrt_mod, Rational as Q

from independent_gamma import add, multiple, inert_multiply
from compile_alternate import check
from lead_gamma import GAMMA, compile_rows, setup

ORDERS = (
    (193,4,30), (1297,650,36), (1801,156,52), (8161,200,200),
    (14401,120,120), (20809,1170,234), (94009,1950,1300),
    (201961,450,30), (234961,780,300), (336961,1300,1300),
    (420769,11700,3900), (421273,11700,11700), (469321,300,3900),
    (876097,936,936), (935761,7800,7800), (1093249,2340,2340),
    (1096057,2340,2340),
)
LARGE = 307


def slot(q,r,n):
    c = 3*(7-4*r)**2 % q
    P = (q-1, (-12+7*r)%q)
    assert c and (P[1]**2 - P[0]**3 + c*P[0])%q == 0
    assert n%2==0 and multiple(n//2,P,-c,q)==(0,0)
    assert multiple(n,P,-c,q) is None
    assert all(multiple(n//int(l),P,-c,q) is not None for l in factorint(n))
    # At O the rational function is 1. At T the unit after removing
    # a fourth power of the formal parameter is -1/c.
    values = []
    Z = None
    for _ in range(n):
        if Z is None:
            v = 1
        elif Z==(0,0):
            v = -pow(c,-1,q)
        else:
            v = 1-c*pow(Z[0],-2,q)
        assert v%q
        values.append(v%q)
        Z = add(Z,P,-c,q)
    assert Z is None
    return values


def main():
    qstar = prod(q for q,a,b in ORDERS)
    M = lcm(*(n for q,a,b in ORDERS for n in (a,b)))
    assert M==23400 and 2**len(ORDERS)>4*M
    assert isprime(LARGE) and LARGE%8==3 and pow(17,LARGE//2,LARGE)==1
    assert inert_multiply((LARGE+1)//4,LARGE)==((0,0),(0,0))
    assert gcd(qstar,LARGE)==1
    for c in (GAMMA,1-GAMMA,1+GAMMA,*[i+1+Q(1,4*i) for i in (1,3,7)]):
        assert gcd(int(c.p*c.q),qstar*LARGE)==1
    # For an even slot order n, translation by T is the shift by
    # n/2 in the corresponding slot table.
    states = [[0]*M for _ in range(2)]
    target = 0
    counts = []
    for q,a,b in ORDERS:
        assert q%8==1 and isprime(q)
        r1,r2 = map(int,sqrt_mod(2,q,all_roots=True))
        u,v = slot(q,r1,a),slot(q,r2,b)
        target = 2*target+int(pow(LARGE,q//2,q)==q-1)
        for tau,w in enumerate(states):
            chars = []
            for n in range(lcm(a,b)):
                z = u[(n+tau*(a//2))%a]*v[(n+tau*(b//2))%b]%q
                character = pow(z,(q-1)//4,q)
                assert character in (1,q-1)
                chars.append(int(character==q-1))
            for n in range(M):
                w[n] = 2*w[n]+chars[n%len(chars)]
        counts.append(sum(w.count(target) for w in states))
    vectors = set(states[0])|set(states[1])
    assert target not in vectors
    mu,kappa,B0,T0 = setup(Q(qstar),Q(LARGE))
    C0 = -mu*LARGE*(B0+T0)
    assert gcd(int(C0.p*C0.q),LARGE)==1
    assert all(C0.q%(q*q)==0 and C0.q%(q**3) for q,a,b in ORDERS)
    _,poly = compile_rows(Q(qstar),Q(LARGE),mu)
    pairs = sorted((k,int(v)) for k,v in poly.items())
    digest = sha256(json.dumps(pairs,separators=(',',':')).encode()).hexdigest()
    alternate = check(LARGE,[q for q,_,_ in ORDERS])
    assert alternate['sha256']==digest and alternate['zero_verified']
    print(json.dumps(dict(large=LARGE,orders=ORDERS,M=M,states=2*M,
          distinct=len(vectors),negative='1',target=bin(target)[2:].zfill(len(ORDERS)),
          remaining=counts,terms=len(poly),digest=digest),indent=2))


if __name__=='__main__':
    main()
