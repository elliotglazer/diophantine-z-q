#!/usr/bin/env python3
"""Finite replay of the split-prime sign obstruction for a sample curve."""

from hashlib import sha256
from itertools import product
import json
from math import gcd,isqrt,lcm

from sympy import factorint, primerange,sqrt_mod
from sympy.ntheory.modular import crt


def add(P,Q,p,d):
    if P is None:
        return Q
    if Q is None:
        return P
    x,y=P
    z,w=Q
    if x==z and (y+w)%p==0:
        return None
    t=((3*x*x-d*d)*pow(2*y,-1,p) if P==Q else (w-y)*pow(z-x,-1,p))%p
    u=(t*t-x-z)%p
    return u,(t*(x-u)-y)%p


def multiple(n,P,p,d):
    R=None
    for bit in bin(n)[2:]:
        R=add(R,R,p,d)
        if bit=='1':
            R=add(R,P,p,d)
    return R


def orders(q,full_count=False):
    for a in range(1,isqrt(q)+1):
        b=isqrt(q-a*a)
        if a*a+b*b==q:
            break
    assert a*a+b*b==q
    norms=(q+1-2*a,q+1+2*a,q+1-2*b,q+1+2*b)
    found=[]
    for rho in sqrt_mod(2,q,all_roots=True):
        d=(3-rho)%q
        R=((1+rho)%q,2*rho%q)
        assert (R[1]**2-R[0]**3+d*d*R[0])%q==0
        if full_count:
            residues={v*v%q for v in range(1,q)}
            size=1
            for x in range(q):
                v=(x*x*x-d*d*x)%q
                size+=1 if v==0 else 2 if v in residues else 0
            assert size in norms
        else:
            size=next(m for m in norms if multiple(m,R,q,d) is None)
        assert multiple(size,R,q,d) is None
        m=size
        for ell in factorint(size):
            while m%ell==0 and multiple(m//ell,R,q,d) is None:
                m//=ell
        assert m>1 and multiple(m,R,q,d) is None
        assert all(multiple(m//ell,R,q,d) is not None for ell in factorint(m))
        found.append((rho,m))
    assert len(found)==2
    return found


def character(value,q):
    sign=pow(int(value)%q,(q-1)//2,q)
    assert sign in (1,q-1)
    return 1 if sign==1 else -1


def table(q,tt):
    m=lcm(*(o for _,o in tt))
    R=[((1+rho)%q,2*rho%q) for rho,_ in tt]
    D=[(3-rho)%q for rho,_ in tt]
    step=[add(r,r,q,d) for r,d in zip(R,D,strict=True)]
    C=R.copy()
    ret={}
    for n in range(1,m,2):
        row=[]
        for t in (0,1):
            t2=-1
            for C_i,d in zip(C,D,strict=True):
                x,y=add(C_i,(0,0),q,d) if t else C_i
                assert x%q and y%q
                t2=t2*y*y*pow(x**3,-1,q)%q
            roots=sqrt_mod(t2,q,all_roots=True)
            assert len(roots)==2
            chars=[character(r,q) for r in roots]
            assert chars[0]==chars[1]
            row.append(chars[0])
        assert row[0]==row[1]
        ret[n]=row[0]
        C=[add(c,r,q,d) for c,r,d in zip(C,step,D,strict=True)]
    assert C==R
    return ret


def gaussian_residues():
    count=0
    for p in (5,13,17,29,37):
        i=sqrt_mod(-1,p)
        for a,b,x,y in product(range(-2,3),range(-2,3),range(-1,2),range(-1,2)):
            if (a,b)==(0,0) or x*x+y*y!=1:
                continue
            bad=0
            for s,t in product(range(p),repeat=2):
                U,V=x+a*s-b*t,y+a*t+b*s
                bad+=int((s*s+t*t)*(U*U+V*V)%p==0)
            k,m=[1+bool((a+b*j)%p) for j in (i,-i)]
            assert bad==p*p-(p-k)*(p-m)
            if (a*a+b*b)%p:
                assert bad==4*p-4
            count+=1
    return count


def validate_curve(q):
    # For x=1 with shifts (3/2,4,15/2), the primary product has its
    # finite zeroes at ±4, ±9, ±16. At infinity it has even pole order.
    marks=(4,-4,9,-9,16,-16)
    assert len({m%q for m in marks})==6
    assert all(character(m,q)==1 for m in marks)
    passed=0
    for mark,depth,unit in product(marks,(1,3,5),(1,2,7)):
        f=mark+unit*q**depth
        orders=[]
        for other in marks:
            j=0
            y=f-other
            while y%q==0:
                y//=q
                j+=1
            orders.append(j)
        assert sum(orders)==depth and character(f,q)==1
        passed+=1
    return passed


def choose_residue(q,wanted):
    return next(x for x in range(1,q) if character(x,q)==wanted)


def main():
    rows=[]
    for q in primerange(17,300000):
        if q%8!=1 or character(7,q)!=1:
            continue
        tt=orders(q,full_count=q in (401,2657))
        k=lcm(*(o for _,o in tt))
        if k<=1000 and not any(o%4 for _,o in tt) and max(factorint(k))<=31:
            rows.append((q,k,tt))
    M=lcm(*(k for q,k,tt in rows))
    assert len(rows)==76 and 2**len(rows)>4*M
    pair=[(q,k,table(q,tt)) for q,k,tt in rows if q in (401,2657)]
    (_,a,ta),(_,b,tb)=pair
    g=gcd(a,b)
    pairs={(sa,sb) for na,sa in ta.items() for nb,sb in tb.items() if (na-nb)%g==0}
    assert pairs=={(-1,1),(1,-1),(1,1)}
    primes=[q for q,_,_ in rows]
    ell_classes=[choose_residue(q,-1 if q in (401,2657) else 1) for q in primes]
    ell,Q=map(int,crt(primes,ell_classes))
    c_classes=[choose_residue(q,-character(-10,q)) for q in primes]
    c=int(crt([15,*primes],[1,*c_classes])[0])
    assert c>0 and c%15==1
    assert all(character(-10*c,q)==-1 for q in primes)
    assert tuple(character(ell,int(q)) for q,_,_ in pair)==(-1,-1)
    assert gcd(ell,Q)==1
    local=0
    for w,s,e in product(range(-10,11),range(-10,11),range(-21,22,2)):
        h=min(0,2*w)
        correction=min(0,2+4*w,4*w)
        assert correction==2*h
        main=2*s-abs(e)-1
        assert main%2==0 and (correction-3)%2==1
        phi=min(main,correction-3)
        lower=s-abs(e)/4
        assert phi<2*min(h,lower)<=h+lower
        local+=1
    print(json.dumps(dict(primes=len(rows),max_order_prime_factor=31,period=M,
                          pair_primes=[q for q,_,_ in pair],pair_orders=[a,b],
                          possible_pair_signs=sorted(pairs),excluded_pair_sign=(-1,-1),
                          crt_modulus_bits=Q.bit_length(),ell_residue=str(ell),
                          correction_c_residue=str(c),gaussian_cases=gaussian_residues(),
                          curve_cases=sum(validate_curve(q) for q in primes),
                          valuation_profiles=local,
                          orders_sha256=sha256(json.dumps(rows,separators=(',',':')).encode()).hexdigest(),
                          orders=rows),indent=2))


if __name__=='__main__':
    main()
