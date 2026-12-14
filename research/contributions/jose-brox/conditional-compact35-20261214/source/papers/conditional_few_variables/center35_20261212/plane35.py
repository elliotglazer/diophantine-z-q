"""Exact finite checks for the fixed 35-coordinate plane and the sieve.

Run with Python 3.11 or later. No third-party modules are needed.
These calculations concern the line arrangement, integral classes,
local order bookkeeping and the elementary sieve exponents. The
height and cover arguments themselves are in mass.md.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd


def primitive(point):
    g = gcd(*point)
    assert g > 0
    lead = next(x for x in point if x)
    return tuple(x // (g if lead > 0 else -g) for x in point)


def cross(left, right):
    x, y, z = left
    a, b, c = right
    return primitive((y * c - z * b, z * a - x * c, x * b - y * a))


def plus(*terms):
    return tuple(map(sum, zip(*terms, strict=True)))


def scale(k, v):
    return tuple(k * a for a in v)


def check_planes():
    shifts = (1, 3, 7)
    signs = (1, -1)
    sides = {(a, s): (2 * a, -s, 1) for a, s in product(shifts, signs)}
    lines = sides | {"N": (0, 1, 0), "G": (0, 0, 1)}
    meets = defaultdict(set)
    for (i, l), (j, m) in combinations(lines.items(), 2):
        meets[cross(l, m)].update((i, j))
    centers = [(0, 1, 1), (0, 1, -1)] + [(1, 0, -2 * a) for a in shifts]
    assert set(centers) == {p for p, hits in meets.items() if len(hits) >= 3}
    assert sorted(map(len, meets.values())) == [2] * 13 + [3] * 5
    print("Eight lines, five triples, thirteen double points")

    # Classes on the blowup. Basis H,E+,E-,E1,E2,E3,F1,...,F6.
    h = (1,) + (0,) * 11
    k = (-3,) + (1,) * 11
    strict = []
    for index in lines:
        strict.append((1,) + tuple(-int(index in meets[p]) for p in centers)
                      + (0,) * 6)
    # The six last centers lie on one boundary component each.
    # Each subtraction on its strict transform cancels the newly marked F.
    e123 = (0, 0, 0) + (1,) * 3 + (0,) * 6
    fsum = (0,) * 6 + (1,) * 6
    d = plus(*strict, e123)
    lx = (1, -1, -1) + (0,) * 9
    assert plus(scale(2, k), d) == plus(h, lx, scale(2, fsum))
    print("Twice canonical plus boundary =", plus(scale(2, k), d))

    for a in shifts:
        j, k = tuple(b for b in shifts if b != a)
        xi = Fraction(-1, 2 * a)
        slopes = set()
        for sign in signs:
            x, f, g = cross(sides[j, sign], sides[k, -sign])
            assert f * g
            slope = Fraction(x - xi * g, f)
            assert slope == sign * Fraction(j + k - 2 * a, 2 * a * (k - j))
            slopes.add(slope)
        infinity = {Fraction(s, 2 * b) for b, s in product((j, k), signs)}
        assert len(slopes) == 2 and len(infinity) == 4 and slopes.isdisjoint(infinity)
        checks = slopes | infinity | {Fraction(0), Fraction(111)}
        minimum = 4
        for y in checks:
            if abs(2 * a * y) == 1:  # excluded primary through the center
                continue
            hits = defaultdict(set)
            for b, s in product((j, k), signs):
                denominator = s - 2 * b * y
                if denominator:
                    f = (1 + 2 * b * xi) / denominator
                    assert f and xi + y * f
                    hits[f].add((b, s))
            isolated = sum(len(v) == 1 for v in hits.values())
            assert isolated >= 2
            minimum = min(minimum, isolated)
        print(f"Q({a}) collision |slope| {max(slopes)}, at least {minimum} isolated")
    return centers


def check_parity(centers):
    # At the large prime F has odd order and the primary sum is odd.
    # Strict source, Q, strict primary, P and extra orders. A P hit
    # or its primary direction forces F to be a unit.
    for source, q, d, p, extra in product(range(5), repeat=5):
        if (source + q) % 2 == 0:
            continue
        if p or extra:
            continue
        if (d + 2 * q + 3 * p + 4 * extra) % 2 == 0:
            continue
        assert source + q + d + extra >= 2
    assert len(centers) == 5
    for hit, z, pole in product(range(4), repeat=3):
        j = hit + z + pole
        cost = 2 * int(j > 0) - j
        if cost > 0:
            assert j == 1
    print("Parity forces at least two boundary orders at the large prime")


def check_sieve():
    d = Fraction(1, 10**5)
    y_count = 4 * d
    b_count = 2 * d
    denominator_count = Fraction(1, 2) + 3 * d
    first = b_count + y_count + denominator_count + 10 * d
    second = b_count + y_count + 9 * d + Fraction(1, 2) + 21 * d
    assert first == Fraction(1, 2) + 19 * d
    assert second == Fraction(1, 2) + 36 * d
    assert first < 1 and second < 1
    print(f"Two elementary sieve exponents before o(1) {first}, {second}")


if __name__ == "__main__":
    check_parity(check_planes())
    check_sieve()
