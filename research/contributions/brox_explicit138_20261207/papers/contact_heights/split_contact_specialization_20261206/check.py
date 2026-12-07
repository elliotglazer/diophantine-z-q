"""Exact arithmetic checks for the specialized contact height and scalar."""
from fractions import Fraction
from math import factorial, isqrt


def cubic(y):
    return y * (y - 1) * (32 * y + 343)


def square_fraction(value):
    return (
        value >= 0
        and isqrt(value.numerator) ** 2 == value.numerator
        and isqrt(value.denominator) ** 2 == value.denominator
    )


def dyadic(value):
    valuation = 0
    while value.numerator % 2 == 0:
        value /= 2
        valuation += 1
    while value.denominator % 2 == 0:
        value *= 2
        valuation -= 1
    return valuation, value.numerator * pow(value.denominator, -1, 8) % 8


def main():
    contacts = {105: Fraction(0), 70: Fraction(1), 30: Fraction(-343, 32)}
    for m, branch_value in contacts.items():
        assert square_fraction((branch_value - 2401) / (5145 * -m))

    e = Fraction(45441143, 13824)
    # Four evaluations prove the identity between degree-at-most-three polynomials.
    for y in (0, 1, 2, 3):
        w = 96 * y + 311
        assert 27648 * cubic(y) == w**3 - 388947 * w + 90882286
    assert 27648 * e == 90882286
    assert cubic(2401) == 444713220000 > 2 * e > 0

    p = 193
    assert all(p % n != 0 for n in range(2, isqrt(p) + 1))
    e_mod_p = e.numerator * pow(e.denominator, -1, p) % p
    r_values = {cubic((2401 + 5145 * (2**10 * x) ** 2) % p) % p for x in range(p)}
    assert 0 not in r_values and e_mod_p not in r_values
    assert (32 * (5145 * 2**20) ** 3) % p != 0

    r0 = cubic(2401)
    assert dyadic(Fraction(r0))[0] == 5
    assert dyadic(r0 - e)[0] == -9
    assert dyadic(r0 / (r0 - e)) == (14, 7)
    assert 7 * 193 % 8 == 7

    assert 45441143 == 11 * 37 * 311 * 359
    fixed_support = 2 * 3 * 5 * 7 * 11 * 13 * 17 * 37 * 41 * 2399
    assert 311 * 359 == 111649 < 2**17 < fixed_support
    d = 5145 * 2**20
    assert max(abs(2504 * d - 51 * 2401) + 51, d) < 2**44
    # Positive Taylor partial sums certify the two logarithm upper bounds.
    exp18_lo = sum(Fraction(18**i, factorial(i)) for i in range(33))
    assert 13824 * 686 + 45441143 < exp18_lo
    log2_hi = Fraction(695, 1000)
    assert sum(log2_hi**i / factorial(i) for i in range(8)) > 2
    assert 44 * log2_hi < 31
    n = 71
    anchor_depth = 3 * (2 * n + 1) // 4 + 1
    assert anchor_depth == 108 and 193**anchor_depth > 2**810
    assert 7 * 193**(2 * n + 1) < 2**1090 and 1090 * log2_hi < 760

    # Encode tame eigenvalues in the cyclic group of order 2(p-1).
    # Frobenius stability of the pair {alpha,-alpha} means alpha^p/alpha is ±1.
    parity_cases = 0
    for p in range(3, 100, 2):
        if any(p % n == 0 for n in range(2, isqrt(p) + 1)):
            continue
        order = 2 * (p - 1)
        for a in range(order):
            det = (2 * a + p - 1) % order
            lhs = (a * (p - 1)) % order
            rhs = ((p - 1) * ((p - 1) // 2) + det * ((p - 1) // 2)) % order
            assert lhs == rhs
            if lhs == 0:
                assert (a * p - a) % order == 0
                assert ((p * (a + p - 1)) - (a + p - 1)) % order == 0
                assert (det - 2 * a) % order == p - 1
            parity_cases += 1
    print(f"3 active squareclasses, 1 cubic identity, 193 anchor residues, "
          f"dyadic depth 14 with unit 7, anchor depth {anchor_depth}, fixed height costs, "
          f"and {parity_cases} tame parity cases verified.")


if __name__ == "__main__":
    main()
