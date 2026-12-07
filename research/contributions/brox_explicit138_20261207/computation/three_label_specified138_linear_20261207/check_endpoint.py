"""Exact endpoint and finite local checks for the balanced 138-variable member.
Adapted from the variable-bounds chat PR #3 comment 7486183957.
The universal implications and retained arithmetic inputs are in README.md.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod, isqrt
from collections import Counter

p=193; N=10; A=1; B=20; u=27; mu=2*N+1; mod=p*p
for r0,r,want in [(52,2175,(35077,9650)),(141,35074,(2178,14668))]:
    assert r%p==r0 and (r*r-2)%mod==0
    d=(11-6*r)%mod
    def add(P,Qp):
        x,y=P; z,w=Qp
        n,k=(3*x*x-d,2*y) if P==Qp else (w-y,z-x)
        assert k%p
        l=n*pow(k,-1,mod)%mod
        xx=(l*l-x-z)%mod; yy=(l*(x-xx)-y)%mod
        assert (yy*yy-xx**3+d*xx)%mod==0
        return xx,yy
    R=(1+r,2*r); P=add(R,R)
    Q2=add(P,P);Q4=add(Q2,Q2);Q8=add(Q4,Q4)
    Q13=add(add(Q8,Q4),P)
    assert Q13==want and P[1]%p and Q13[1]%p==0
    assert Q13[1]%mod!=0 and (3*Q13[0]**2-d)%p
G=(2,3,5,7,11,13,17,19,23,37,41,2399,193,311,359)
K=Q(74712001,10**6)*2**68*3**16*5**16*7**4*prod(G)**2*prod(Q(s+1,s) for s in G)
assert prod(G)<Q(2718,1000)**52
ps=[s for s in range(29,101) if all(s%d for d in range(2,isqrt(s)+1))]
J=prod(ps); E=prod(Q(s+1,s) for s in ps)
assert Q(98,97)**448>97 and Q(102,101)**448<101
assert N%2==0 and 3*N-12+14>Q(3*mu,2)
assert N+1+A==12 and N//2+1+B==26
L=p**(3*N//2+1+A+B); A0=26*L;D0=2*A0;B0=((p**7+1)//2)*A0;T=Q(201,100)*B0**3/D0
assert L==p**37 and Q(3*mu,2)-(3*N-12)==Q(27,2)
assert max(4*A,4*B-2*u-2*N,0)==6
assert B0>2000 and 8*1000+10<Q(1000**2,68)
assert 4*1000+2<Q(1000**2,100)
assert T<Q(2718,1000)**508 and T<J**4*Q(23,20)**1792
H=51*K*E*179*Q(23,20)
assert H**2*T<Q(9,10)**2*B0**4 and 493<Q(B0**2,10)
assert Q(3,4)*(2+Q(1,448))+Q(1,100)<2 and Q(179,100)>Q(3,4)
assert 17*(3*(8+52*K)+5)<B0**2
Aord=8+128*K
assert Aord<2**306 and 300*Aord+5000<2**315 and 5000<Aord
assert L>8*2**275 and Q(128,127)*317<400
assert 400+Q(129,127)*2**274<2**275
assert Q(30,29)**96<29 and Q(1,96)+Q(1,192)==Q(1,64)
assert 1+Q(140,192)>Q(192,128)
assert 2*p**6<Q(2718,1000)**33 and 2**273+33<2**274

def vp(x,p):
    if not x:return float('inf')
    x=Q(x);n,d=abs(x.numerator),x.denominator;v=0
    while n%p==0:n//=p;v+=1
    while d%p==0:d//=p;v-=1
    return v

def vals(x):
    Y=2401+105*2**20*x*x;r=Y*(Y-1)*(32*Y+343);g=1+2*x*(x-1)
    return Y,r,g,1+Q(3*p,32)*r*g,1+Q(3*p**7,32)*r*g
cnt=0
for x in range(-400,401):
    Y,r,g,g0,g1=vals(Q(x));assert g0.denominator==g1.denominator==1
    assert g1%4==0 and g1>0 and vp(g1-1,p)>=7
    assert g1==p**6*g0+1-p**6
    assert vp(g1-1,p)*2+(3*N-12)>Q(3*mu,2)
    cnt+=1
for depth in range(1,9):
    for unit in range(-p+1,p):
        if unit==0:continue
        x=Q(unit,p**depth);Y,r,g,g0,g1=vals(x)
        assert vp(Y,p)==-2*depth and vp(r,p)==-6*depth and vp(g,p)==-2*depth
        assert vp(g1,p)==7-8*depth<0 and g1==p**6*g0+1-p**6
        cnt+=1
assert cnt==3873

# Independently exercise our affine interpolation L=w-9/16, including
# cover poles, contact disks, q=0 and the newly arising odd support.
a=Q(25,16)
def odd(v):return v!=float('inf') and v%2==1
def q(w):return w*(w-1)/(w-a)
def S(w,W):return 1+(w-Q(9,16))*(W-1)
def c(w,W):return (W-a)/(W*(W-1))*S(w,W)**2
def sq(x,p):
    if not x:return True
    v=vp(x,p);u=x/Q(p)**v
    if v%2:return False
    if p==2:return u.numerator*pow(u.denominator,-1,8)%8==1
    return pow(u.numerator*pow(u.denominator,-1,p)%p,(p-1)//2,p)==1
ct=Counter()
for p in ps:
    for e,unit in product(range(1,6),[1,2,3,5,7]):
        for w in (Q(p)**e*unit,1+Q(p)**e*unit,Q(p)**(-e)*unit,a+Q(p)**e*unit,Q(9,16)+Q(p)**e*unit):
            if w in (0,1,a):continue
            vq=vp(q(w),p); inner=odd(vp(w,p)) or odd(vp(w-1,p))
            for k,ru in product(range(-5,6),[1,2,3,5]):
                W=(Q(p)**k*ru)**2/q(w)
                if W in (0,1,a) or S(w,W)==0:continue
                vw,vw1,vc=vp(W,p),vp(W-1,p),vp(c(w,W),p)
                assert 16*S(w,W)==25+16*W*w-16*w-9*W
                ct['identity']+=1
                if inner or odd(vw1):
                    assert odd(vc) and vc<0
                    ct['sound']+=1
                if not inner and not odd(vq) and not odd(vw1) and vp(w,p)>=0:
                    assert not (odd(vc) and vc<0)
                    ct['generic']+=1
                if (vp(w,p)==1 or vp(w-1,p)==1) and vw==1:
                    assert vq==1 and vc==-1
                    ct['selected01']+=1
                if not inner and odd(vq) and vw==1:
                    assert vq<0 and vp(w-a,p)>0 and vc>0 and odd(vc)
                    ct['fresh']+=1
    for e in range(1,5):
        w=a+Q(p)**(2*e)
        for unit in [1,2,3,5]:
            W=1+p*unit
            assert sq(q(w)*W,p) and vp(c(w,W),p)==-1
            ct['selected2']+=1
    for w in (Q(0),Q(1)):
        for e,unit in product(range(1,6),[1,2,3,5]):
            for W in (1+Q(p)**e*unit,Q(p)**(-e)*unit):
                if W==a or not S(w,W) or not odd(vp(W-1,p)):continue
                assert odd(vp(c(w,W),p)) and vp(c(w,W),p)<0
                ct['qzero']+=1
for p in G:
    for e in [5,8,12]:
        w=a+Q(p)**(2*e);W=a+Q(p)**(2*e+2)
        assert c(w,W)>0 and vp(c(w,W),p)>0
        assert all(sq(t,p) for t in (q(w),q(w)*W,c(w,W)))
        ct['fixed']+=1
assert S(a,Q(0))==0 and S(Q(0),Q(1))==1
print('endpoint and input profiles:',cnt,'local checks:',dict(ct),'total:',sum(ct.values()))
