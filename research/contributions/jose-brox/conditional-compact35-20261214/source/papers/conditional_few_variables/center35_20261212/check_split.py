#!/usr/bin/env python3
"""Check split-prime arithmetic on a finite example with L=Q(i,sqrt(2)).

Run python -B check_split.py. This is a fixture for the local arithmetic
and simultaneous character count. The proof for arbitrary extra splitting
conditions is in split.md and smooth-orders.md.
"""

from math import isqrt, lcm


PRIMES = (
    193, 401, 1009, 1297, 1801, 2657, 4993, 6337,
    6553, 6689, 7393, 8369, 13441, 14737, 16417, 16993,
)


def check_frobenius_at_three():
    assert 1 + sum((y*y-x**3+x) % 3 == 0
                   for x in range(3) for y in range(3)) == 4
    # In F_9 with rho^2 = 2 both 3-rho and 3+rho are squares.
    squares = {((x*x+2*y*y) % 3, 2*x*y % 3)
               for x in range(3) for y in range(3)}
    assert {(0, 1), (0, 2)} <= squares


def check_slot(q, rho, groups):
    d2 = (3-rho)**2 % q
    R = ((1+rho) % q, 2*rho % q)
    T = (0, 0)
    assert (R[1]**2 - R[0]*(R[0]**2-d2)) % q == 0

    squares = {x*x % q for x in range(1, q)}
    size = 1
    for x in range(q):
        y2 = (x*(x*x-d2)) % q
        size += 1 if y2 == 0 else 2 * (y2 in squares)
    assert size in groups

    def add(P, Q):
        if P is None or Q is None:
            return P or Q
        x, y = P
        u, v = Q
        if x == u:
            if (y+v) % q == 0:
                return None
            assert y == v
            slope = (3*x*x-d2)*pow(2*y, -1, q) % q
        else:
            slope = (v-y)*pow(u-x, -1, q) % q
        xc = (slope*slope - x - u) % q
        yc = (slope*(x-xc) - y) % q
        assert (yc*yc - xc*(xc*xc-d2)) % q == 0
        return xc, yc

    def factor(P):
        assert P is not None
        x, y = P
        assert x and y
        return (y*y * pow(x**3, -1, q)) % q

    orbit = [None]
    P = R
    while P is not None:
        orbit.append(P)
        assert len(orbit) <= size
        P = add(P, R)
    order = len(orbit)
    assert order % 4 == 0 and size % order == 0
    values = {n: (factor(orbit[n]), factor(add(orbit[n], T)))
              for n in range(1, order, 2)}
    return size, order, values


def check_prime(q):
    assert q % 8 == 1
    assert all(q % x for x in range(2, isqrt(q)+1))
    a = next(x for x in range(1, isqrt(q)+1)
             if x*x + isqrt(q-x*x)**2 == q)
    b = isqrt(q-a*a)
    groups = {q+1-2*v for v in (a, -a, b, -b)}
    rho = next(x for x in range(1, q) if x*x % q == 2)
    s1, e1, v1 = check_slot(q, rho, groups)
    s2, e2, v2 = check_slot(q, -rho, groups)
    period = lcm(e1, e2)
    symbols = {}
    for tau in (0, 1):
        for n in range(1, period, 2):
            t2 = -v1[n % e1][tau] * v2[n % e2][tau] % q
            value = pow(t2, (q-1)//4, q)
            assert value in (1, q-1)
            symbols[n, tau] = 1 if value == 1 else -1
    assert pow(-1, (q-1)//2, q) == 1
    print(q, s1, s2, e1, e2)
    return period, symbols


def check_correction():
    # Multiply all valuations by four to keep exact integer comparisons.
    for w in range(-10, 11):
        h = min(0, 2*w)
        assert min(0, 2+4*w, 4*w) == 2*h
        for s in range(-10, 11):
            for e in range(-21, 22, 2):
                left = 2*s - abs(e) - 1
                right = 2*h - 3
                assert (left-right) % 2 == 1
                assert 4*min(left, right) < 2*min(4*h, 4*s-abs(e))


def main():
    check_frobenius_at_three()
    check_correction()
    assert len(PRIMES) == len(set(PRIMES))
    print("q #E1 #E2 ord1 ord2")
    tables = [check_prime(q) for q in PRIMES]
    M = lcm(*(m for m, _ in tables))
    assert M == 9360
    assert 2**len(tables) > 4*M
    possible = {tuple(c[n % m, tau] for m, c in tables)
                for n in range(1, M, 2) for tau in (0, 1)}
    assert len(possible) <= 2*M
    for k in range(2**len(tables)):
        signs = tuple(1 if (k >> j) & 1 else -1
                      for j in range(len(tables)))
        if signs not in possible:
            break
    assert signs not in possible
    print("joint order", M)
    print("available vectors", 2**len(tables))
    print("center vectors", len(possible))
    print("one omitted vector", *signs)


if __name__ == "__main__":
    main()
