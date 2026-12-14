"""Finite local checks for the centered chart, 12 December 2026.

Run python -B locks35.py. The checks verify
specific arithmetic in the proof. The bounds for unbounded valuations,
indices and exceptional maps are the arguments in the notes.
"""
from fractions import Fraction as F
import json

def vq(a, q):
    if not a:
        return 10**9
    a = F(a)
    x, y = a.numerator, a.denominator
    e = 0
    while x % q == 0:
        x //= q
        e += 1
    while y % q == 0:
        y //= q
        e -= 1
    return e


class K:
    """Q(sqrt(2)) or F_q(sqrt(2)), represented in the basis (1,rho)."""
    def __init__(self, q):
        self.q = q
        self.zero = self.co(0)
        self.one = self.co(1)

    def co(self, a, b=0):
        q = self.q
        if not q:
            return F(a), F(b)
        def reduce(r):
            r = F(r)
            return r.numerator * pow(r.denominator, -1, q) % q
        return reduce(a), reduce(b)

    def plus(self, p, q):
        return self.co(p[0]+q[0], p[1]+q[1])

    def minus(self, p, q):
        return self.co(p[0]-q[0], p[1]-q[1])

    def scale(self, a, p):
        return self.co(a*p[0], a*p[1])

    def mul(self, p, q):
        return self.co(p[0]*q[0]+2*p[1]*q[1], p[0]*q[1]+p[1]*q[0])

    def div(self, p, q):
        a, b = q
        return self.mul(p, self.co(F(a, a*a-2*b*b), F(-b, a*a-2*b*b)))

    def sq(self, p):
        return self.mul(p, p)


class E:
    def __init__(self, k, isogenous):
        self.k = k
        d = k.co(3, -1)
        self.d = d
        self.D = k.sq(d)
        x, y = k.co(1, 1), k.co(0, 2)
        assert k.sq(y) == k.mul(x, k.minus(k.sq(x), self.D))
        if isogenous:
            x, y = (k.minus(x, k.div(self.D, x)),
                    k.mul(y, k.plus(k.one, k.div(self.D, k.sq(x)))))
            self.D = k.scale(-4, self.D)
            assert k.sq(y) == k.mul(x, k.minus(k.sq(x), self.D))
        self.R = x, y
        self.T = k.zero, k.zero

    def neg(self, p):
        return None if p is None else (p[0], self.k.scale(-1, p[1]))

    def slope(self, p, q):
        k = self.k
        if p == q:
            return k.div(k.minus(k.scale(3, k.sq(p[0])), self.D), k.scale(2, p[1]))
        return k.div(k.minus(q[1], p[1]), k.minus(q[0], p[0]))

    def add(self, p, q):
        if p is None:
            return q
        if q is None:
            return p
        if p == self.neg(q):
            return None
        k = self.k
        l = self.slope(p, q)
        x = k.minus(k.minus(k.sq(l), p[0]), q[0])
        return x, k.minus(k.mul(l, k.minus(p[0], x)), p[1])

    def mul(self, n, p):
        result = None
        while n:
            if n & 1:
                result = self.add(result, p)
            n //= 2
            if n:
                p = self.add(p, p)
        return result

    def orbit(self, p):
        o = [None]
        while True:
            r = self.add(o[-1], p)
            if r is None:
                return o
            o.append(r)
            assert len(o) <= self.k.q**2 + 2*self.k.q+1



def order7(pair, slot):
    """Split valuation with rho congruent to slot modulo 7."""
    a,b = pair
    if not (a or b):
        return 10**9
    r = min(vq(a,7), vq(b,7))
    a *= F(7)**(-r)
    b *= F(7)**(-r)
    if vq(a+b*slot, 7) == 0:
        return r
    return r+vq(a*a-2*b*b, 7)


def checks():
    K0 = K(None)
    ell, iso = E(K0,False), E(K0,True)
    three = K(3)
    e3 = E(three,False)
    o3 = e3.orbit(e3.R)
    assert len(o3) == 4 and o3[2] == (three.co(0,1),three.zero)
    five = K(5)
    e5 = E(five,False)
    assert len(e5.orbit(e5.R)) == 5
    def lead(p):
        dep = min(vq(x,5) for x in p)
        return dep,five.co(*(x*F(5)**(-dep) for x in p))
    def S(P):
        return K0.div(P[1],P[0])
    def z(P):
        return K0.scale(-1,K0.div(P[0],P[1]))
    def ray(t):
        return five.scale(pow(next(u for u in t if u), -1, 5), t)
    e,base = lead(S(ell.mul(5,ell.R)))
    assert e == -2 and base == (4,4)
    root, theta = five.co(1,3),five.co(1,1)
    assert five.mul(five.sq(root), theta) == five.one
    formal = five.mul(root,base)
    rows = []
    for sign in (1,-1):
        tau = K0.scale(sign,ell.d),K0.zero
        for m in range(1,6):
            C = ell.add(ell.mul(m,ell.R),tau)
            e,t = lead(S(C))
            if m < 5:
                assert e == 0
                assert t == five.scale(sign, ((3,2),(4,1),(1,4),(2,3))[m-1])
            else:
                assert e == 2 and ray(t) == (0,1)
                assert t == five.div(five.scale(-2*sign, e5.d), base)
            direction = ray(five.div(formal,t))
            assert direction == ((0,1) if m<5 else (1,4))
            assert five.mul(theta,direction)[0] != 0
            rows.append([sign,m,e,t,direction])
    z2 = z(iso.mul(2,iso.R))
    assert min(2*vq(z2[0],2), 1+2*vq(z2[1],2)) == 3
    a = iso.mul(7,iso.R)
    b = iso.mul(4,iso.R)
    assert order7(z(a),3) == order7(z(b),-3) == 1
    assert order7(a[0],3) == order7(b[0],-3) == -2
    assert order7(a[1],3) == order7(b[1],-3) == -3
    c = iso.mul(28,iso.R)
    v7 = [order7(z(c),slot) for slot in (3,-3)]
    assert v7 == [1,2]
    q = next(q for q in range(11,10000) if q%8==3 and q%7==3 and
             q%5==2 and all(q%p for p in range(2,int(q**0.5)+1)))
    assert pow(7,(q-1)//2,q)==1 and pow(-10,(q-1)//2,q)==q-1
    return dict(order3=len(o3),double3=o3[2],order5=5,leading5=base,
                leading_rays=rows,depth2='3/2',depth7=v7,extra_prime=q)


def orders():
    count = 0
    for s in range(-20,21):
        for e in range(-31,32,2):
            for h in range(-19,1):
                t = min(2*s-abs(e)-1,2*h-3)
                assert (2*s-abs(e)-1)%2 != (2*h-3)%2
                assert 2*t < 4*s-abs(e) and t<2*h
                assert 4*t < 4*s-abs(e)+4*h
                count += 1
    m = 0
    for w in range(-50,51):
        for l in range(-50,51):
            # Correction orders at the extra inert primes.
            h = min(0,1+2*l,2*w)
            assert min(w+l,l)>=h
            assert min(0,2+4*l,4*w)==2*h
            if l!=w:
                # The order-3 double reduction case.
                h = min(0,2*w,2*l)
                assert [0,4*l,4*w].count(2*h) in (1,2)
                assert min(l,w+l)>=h
            if l<=w:
                # The two unwanted order-5 torsion translates.
                h = min(0,2*l)
                assert l>=h and w+l-h>=w-l
            m+=1
    return dict(pressure_samples=count,correction_samples=m)


def frobenius():
    # K(29) is a field. In the split case the constant-pair
    # subring of K(31) suffices for either residue slot.
    rows = []
    for q,r in ((29,None),(31,8),(31,23)):
        k = K(q)
        if r is None:
            assert pow(2,(q-1)//2,q)==q-1
            ell = E(k,False)
            field = [k.co(a,b) for a in range(q) for b in range(q)]
        else:
            assert r*r%q==2
            ell = E(k,False)
            ell.d = k.co(3-r)
            ell.D = k.sq(ell.d)
            ell.R = k.co(1+r),k.co(2*r)
            field = [k.co(a) for a in range(q)]
        x,y = ell.R
        assert k.sq(y)==k.mul(x,k.minus(k.sq(x),ell.D))
        roots = {k.sq(u) for u in field}
        size = 1
        for x in field:
            rhs = k.mul(x,k.minus(k.sq(x),ell.D))
            size += 1 if rhs==k.zero else 2 if rhs in roots else 0
        order = len(ell.orbit(ell.R))
        assert size%order==0 and order%4==0 and size%64!=0
        # The 32-multiplication image has odd order, and 2R has
        # even order, so the Frobenius fixes no point of the fiber.
        rows.append((q,r,size,order))
    assert rows == [(29,None,800,20),(31,8,32,8),(31,23,32,16)]
    return dict(frobenius_32=rows)


if __name__ == "__main__":
    print(json.dumps({**checks(),**orders(),**frobenius()},sort_keys=True,indent=2))
