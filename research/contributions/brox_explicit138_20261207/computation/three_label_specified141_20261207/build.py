#!/usr/bin/env python3
"""Deterministic pure-stdlib builder for the 141-variable specified defining quartic at N = 84.

Constructs all 119 integral quadratic equations in 141 rational coordinates directly
from the three-label Pell / three-list Chatelet arithmetic over Q and K = Q(sqrt(2)),
applying the reciprocal outer-tower rechart (U_1, M_Z) = ((16 Z - 25)^(-1), d(Z)^(-1))
to eliminate one rational coordinate and one quadratic equation relative to the
142-variable parent, and evaluating at the sharpened certified even exponent N = 84.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import reduce
from hashlib import sha256
import itertools
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
EXPONENT = 84


class Poly:
    """Exact sparse polynomial over Q in named coordinates, cu (ordinary weight), and param (193^N)."""

    def __init__(self, terms=None):
        self.terms = {}
        if terms:
            for k, v in terms.items():
                val = Fraction(v)
                if val:
                    self.terms[k] = val

    @staticmethod
    def const(c):
        return Poly({(0, 0, ()): Fraction(c)})

    @staticmethod
    def sym(name):
        if name == "cu":
            return Poly({(1, 0, ()): Fraction(1)})
        if name == "param":
            return Poly({(0, 1, ()): Fraction(1)})
        return Poly({(0, 0, (name,)): Fraction(1)})

    def _coerce(self, other):
        if isinstance(other, Poly):
            return other
        if isinstance(other, (int, Fraction)):
            return Poly.const(other)
        return None

    def __add__(self, other):
        coerced = self._coerce(other)
        if coerced is None:
            return NotImplemented
        out = dict(self.terms)
        for k, v in coerced.terms.items():
            nv = out.get(k, Fraction(0)) + v
            if nv:
                out[k] = nv
            else:
                out.pop(k, None)
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly({k: -v for k, v in self.terms.items()})

    def __sub__(self, other):
        coerced = self._coerce(other)
        if coerced is None:
            return NotImplemented
        return self + (-coerced)

    def __rsub__(self, other):
        coerced = self._coerce(other)
        if coerced is None:
            return NotImplemented
        return coerced + (-self)

    def __mul__(self, other):
        coerced = self._coerce(other)
        if coerced is None:
            return NotImplemented
        out = {}
        for (c1, p1, m1), v1 in self.terms.items():
            for (c2, p2, m2), v2 in coerced.terms.items():
                key = (c1 + c2, p1 + p2, tuple(sorted(m1 + m2)))
                nv = out.get(key, Fraction(0)) + v1 * v2
                if nv:
                    out[key] = nv
                else:
                    out.pop(key, None)
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(f"Unsupported power {n}")
        res = Poly.const(1)
        for _ in range(n):
            res = res * self
        return res


class K:
    """Element a + b * sqrt(2) with Poly components."""

    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Poly) else Poly.const(a)
        self.b = b if isinstance(b, Poly) else Poly.const(b)

    def _coerce(self, other):
        return other if isinstance(other, K) else K(other, 0)

    def __add__(self, other):
        other = self._coerce(other)
        return K(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return K(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-self._coerce(other))

    def __rsub__(self, other):
        return self._coerce(other) + (-self)

    def __mul__(self, other):
        if not isinstance(other, K):
            return K(self.a * other, self.b * other)
        return K(self.a * other.a + 2 * self.b * other.b, self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __pow__(self, n):
        if n == 2:
            return self * self
        raise ValueError(f"Unsupported field power {n}")

    def bar(self):
        return K(self.a, -self.b)

    def norm(self):
        return self.a * self.a - 2 * self.b * self.b

    def tr(self):
        return 2 * self.a


WEIGHTS = {
    "@Rinv": 0, "rinv": 0, "x86": 0,
    "@nd1": 1, "nd": 2, "nF": 1, "nh": 0, "ns": 0, "nt": 0,
    "@nd2": 1, "nG": 1, "@nsum": 0, "@nunit": 2,
    "@td1": 1, "td": 2, "tF": 1, "th": 0, "ts": 0, "tt": 0,
    "@td2": 1, "tG": 1, "@tsum": 0, "@tunit": 2,
    "@zd1": 0, "zd": 1, "zF": 0, "zh": 0, "zs": 0, "zt": 0,
    "@zd2": 1, "zG": 1, "@zsum": 0, "@zunit": 1,
    "@pT": 0, "pT": 0, "@pZ": 0, "pZ": 0,
    "@zquot": 0, "x17": 0, "x15": 0, "x18": 0, "x16": 0, "Zratio": 0,
    "@eqquot": 0, "Zerror": 0,
    "@E0": 0, "E0": 0, "x99": 0, "x100": 0,
    "@E1": 0, "E1": 0, "@E2": 0, "E2": 0,
    "@inputerror": 0, "inputerror": 0, "x37": 0, "x1": 0,
    "@Lt": 0, "Lt": 0, "@gS": 0, "gS": 0, "@H": 0, "H": 0,
    "@H0s": 2, "H0M": 1, "H0P": 2, "@H0d": 3,
    "@exsq0": 2, "exsq0": 0,
    "@VG0": 4, "VG0": 2,
    "@H1s": 2, "H1M": 2, "H1P": 1, "@H1d": 3,
    "@VG1": 4, "VG1": 2, "x19": 0, "x20": 0,
    "@H2s": 2, "H2M": 1, "H2P": 2, "@H2d": 3,
    "@VG2": 4, "VG2": 2, "x50": 0, "x51": 0,
    "@mmVG0VG1": 4, "mmVG0VG1": 2,
    "@Wfinal": 4, "x150": 0, "x151": 0,
    "@ScW": 0, "ScW": 0, "@ScNorm": 0, "ScNorm": 0, "@ScS": 0, "ScS": 0,
    "scalarPole_P": 0, "scalarPole_Z": 0, "scalarPole_p": 0, "scalarPole_q": 0,
    "scalarPole_X": 0, "scalarPole_U": 0, "scalarPole_V": 0,
    "@scalarPole_p": 0, "@scalarPole_q": 0, "@scalarPole_x": 0,
    "@scalarPole_uv": 0, "@scalarPole_ratio": 0,
}


def build():
    C_sym = Poly.sym("cu")
    PARAM = Poly.sym("param")
    field_groups = {}

    def scalar(name):
        return Poly.sym(name)

    def kval(prefix):
        a_name, b_name = prefix + "a", prefix + "b"
        field_groups[a_name] = prefix
        field_groups[b_name] = prefix
        return K(scalar(a_name), scalar(b_name))

    def old(i):
        return scalar(f"x{i}")

    def ext(i, fac=1):
        return K(old(i), fac * old(i + 1))

    # 1. Retained prefix rows (input square, f(H)^2 square, depressed scalar cubic, reference chart, c unit).
    raw_rows = []

    def add_direct(name, poly):
        res = {}
        for (cu_e, p_e, mon), val in poly.terms.items():
            assert cu_e == 0 and len(mon) <= 2, (name, cu_e, mon)
            res[(p_e, mon)] = val
        raw_rows.append((name, res))

    x1, x37 = old(1), old(37)
    x15, x16 = old(15), old(16)
    x50, x51 = old(50), old(51)
    x76, x86 = old(76), old(86)

    add_direct("inputSquare.definition", x1 ** 2 - x37)
    add_direct("testSquare.40.0.0.definition", x15 * x16 - x51)
    add_direct("testSquare.40.0.1.definition", x15 ** 2 + 2 * (x16 ** 2) - x50)

    # Depressed cubic scalar R = K_N * r / (r - e), W = 230807 + 10569646080 * X^2, W * x76 = 1.
    W_sc = 230807 + 10569646080 * x37
    add_direct("scalar.depressed.reciprocal", W_sc * x76 - 1)
    # 27648*r = W^3 - 388947*W + 90882286, K_N = 7*193*C^2 = 1351*C^2, e = 45441143/13824.
    # Cleared quadratic form: (W - 388947*x76)*(x86 - 1351*C^2) - 90882286*1351*C^2*x76^2 = 0.
    add_direct(
        "scalar.depressed.linearized",
        (W_sc - 388947 * x76) * (x86 - 1351 * (PARAM ** 2))
        - 90882286 * 1351 * (PARAM ** 2) * (x76 ** 2),
    )

    ref_data = json.loads((HERE / "reference_rows.json").read_text(encoding="ascii"))
    for item in ref_data:
        p = Poly()
        for t in item["terms"]:
            term = Poly.const(t["coeff"])
            for v in t["vars"]:
                term = term * scalar(v)
            p = p + term
        add_direct(item["name"], p)

    c_var, u_var, u2_var = old(155), old(156), old(157)
    add_direct("unit.c_inverse", c_var * u_var - 1)
    add_direct("unit.c_inverse_square", u2_var - u_var ** 2)

    cover, cover_sq = scalar("cover"), scalar("cover_square")
    add_direct("joint.cover_square", cover_sq - cover ** 2)

    # Lists 0 and 1 (six finite modular/even-padding positions on slopes x2, x68).
    for j, s_name in enumerate(("x2", "x68")):
        t = scalar(s_name)
        t2 = scalar(f"contact{j}_square")
        d_root = scalar(f"contact{j}_root")
        v_part = scalar(f"contact{j}_partial")

        def pair_poly(a, b, t_s=t, t2_s=t2):
            return 1024 * t2_s - 32 * (a + b) * t_s + a * b

        A_p, B_p, L_p = pair_poly(-77, 23), pair_poly(21, -75), pair_poly(51, 77)
        add_direct(f"joint.list{j}.square", t2 - t ** 2)
        add_direct(f"joint.list{j}.partial", d_root * v_part - L_p * B_p)
        add_direct(f"joint.list{j}.factorized_cover", (cover - j) * d_root - A_p * v_part)

    # Ordinary projective native pole (7 auxiliary coordinates + ordinaryNorm + ordinaryS).
    ord_norm = scalar("ordinaryNorm")
    ord_s = scalar("ordinaryS")
    wfinal_a, wfinal_b = old(150), old(151)
    op_P, op_Z = scalar("ordinaryPole_P"), scalar("ordinaryPole_Z")
    op_p, op_q = scalar("ordinaryPole_p"), scalar("ordinaryPole_q")
    op_X, op_U, op_V = scalar("ordinaryPole_X"), scalar("ordinaryPole_U"), scalar("ordinaryPole_V")

    add_direct("ordinaryPole.norm", ord_norm - wfinal_a ** 2 + 2 * (wfinal_b ** 2))
    add_direct("ordinaryPole.s", (ord_s - 1) * ord_norm - 2 * u_var * wfinal_a)
    add_direct("ordinaryPole.p", 9 * c_var * op_P - 7 * (op_p ** 2))
    add_direct("ordinaryPole.q", 9 * c_var * op_Z - 7 * (op_q ** 2))
    add_direct("ordinaryPole.x", op_X - 1 + op_P * op_Z)
    add_direct("ordinaryPole.uv", 9 * (op_U * op_V - ord_s ** 2) + 7 * c_var)
    add_direct("ordinaryPole.ratio", (op_X + op_P - op_Z) * op_U - (op_X - op_P + op_Z) * op_V)

    # 2. Physical K = Q(sqrt(2)) equations rescaled diagonally by ordinary weight c.
    D_K = K(11, -6)
    f_H = ext(15)
    S_H = ext(17)
    T_H = ext(99)
    f2_H = ext(50, 2)
    b0sq = ext(19, 2)
    I_sc = scalar("rinv")
    g_in = 1 + 2 * (x37 - x1)

    phys_eqs = []

    def eq_phys(name, val):
        if isinstance(val, K):
            phys_eqs.append((name + ".a", val.a))
            phys_eqs.append((name + ".b", val.b))
        else:
            phys_eqs.append((name, val))

    def pin_phys(name, val):
        q = kval(name) if isinstance(val, K) else scalar(name)
        eq_phys(name, q - val)
        return q

    eq_phys("Rinv", I_sc * x86 - PARAM ** 2)

    pa = []
    for k_lbl in ("n", "t", "z"):
        a_s, b_s, F_p, G_p, h_p, d_p = [kval(k_lbl + sfx) for sfx in ("s", "t", "F", "G", "h", "d")]
        pi_p = h_p + a_s + b_s
        eq_phys(k_lbl + "d1", d_p - pi_p * F_p)
        eq_phys(k_lbl + "d2", d_p - G_p * h_p)
        eq_phys(k_lbl + "sum", D_K * (F_p + G_p) - (a_s - b_s) * h_p + b_s * b_s)
        eq_phys(k_lbl + "unit", 1 - d_p * (a_s - b_s) + D_K * F_p * G_p)
        pa.append((a_s, b_s, F_p, G_p, h_p, pi_p))

    pT = pin_phys("pT", pa[1][4] * pa[1][5])
    pZ = pin_phys("pZ", pa[2][4] * pa[2][5])
    x_H = S_H ** 2 + D_K * f_H
    Z_rat = kval("Zratio")
    e_z = kval("Zerror")
    eq_phys("zquot", pZ * Z_rat - x_H)
    scaled_mult = (2 ** 26) * (3 ** 4) * (7 ** 2) * PARAM
    eq_phys("eqquot", pT * e_z - I_sc * scaled_mult * pZ)

    es = [pin_phys(f"E{i}", S_H * pair[1].bar() - T_H.bar() * pair[0]) for i, pair in enumerate(pa)]
    num_in = kval("inputerror")
    eq_phys(
        "inputerror",
        (num_in - pa[0][0] + 4 * S_H) * (1 - 7 * 193 * I_sc)
        - Fraction(193 * 3 * 45441143, 13824 * 32) * pa[0][0] * g_in,
    )
    L_t = kval("Lt")
    eq_phys("Lt", pa[1][0] * L_t - (pa[1][0] + 2 * S_H) * pa[2][0] - 2 * S_H * pa[1][0])
    g_S = kval("gS")
    eq_phys("gS", pa[0][0] * g_S - 4 * (S_H ** 2))
    H_pell = pin_phys("H", L_t ** 2 - pa[2][0] ** 2 + 4 * (S_H ** 2) - 4 * g_S * L_t)
    A1, B1, A2, B2, A3, B3 = [q for pair in pa for q in pair[2:4]]

    def paired_fourths(label, left, right):
        plus = kval(label + "P")
        minus = kval(label + "M")
        eq_phys(label + "s", plus + minus - 2 * (left ** 2))
        eq_phys(label + "d", plus - minus - 2 * C_sym * (right ** 2))
        return plus * minus

    pair0 = paired_fourths("H0", C_sym * es[0], C_sym * es[1])
    an_sq = pin_phys("exsq0", A1 ** 2)
    w0 = pin_phys("VG0", 1 + C_sym * pair0 + (C_sym ** 2) * (B2.bar() ** 2) + (C_sym ** 4) * (an_sq ** 2))
    pair1 = paired_fourths("H1", C_sym * H_pell, C_sym * es[2])
    w1 = pin_phys("VG1", 1 + C_sym * pair1 + (C_sym ** 2) * (B3.bar() ** 2) + (C_sym ** 4) * (b0sq.bar() ** 2))
    pair2 = paired_fourths("H2", B1.bar() + C_sym * A3, C_sym * num_in)
    w2 = pin_phys("VG2", 1 + C_sym * pair2 + (C_sym ** 2) * (A2 ** 2) + (C_sym ** 4) * (f2_H ** 2))
    w01 = pin_phys("mmVG0VG1", w0 * w1)
    eq_phys("Wfinal", ext(150) * (C_sym ** 2) - w01 * w2)

    wc = pin_phys("ScW", (PARAM ** 2) * (x86 + Z_rat ** 2 + e_z ** 2) + f2_H * I_sc)
    sc_norm = pin_phys("ScNorm", wc.norm())
    sc_s = scalar("ScS")
    eq_phys("ScS", (sc_s - x86) * sc_norm - x86 * (PARAM ** 2) * wc.tr())

    sp_P, sp_Z = scalar("scalarPole_P"), scalar("scalarPole_Z")
    sp_p, sp_q = scalar("scalarPole_p"), scalar("scalarPole_q")
    sp_X, sp_U, sp_V = scalar("scalarPole_X"), scalar("scalarPole_U"), scalar("scalarPole_V")
    eq_phys("scalarPole_p", 9 * (PARAM ** 2) * x86 * sp_P - 7 * (sp_p ** 2))
    eq_phys("scalarPole_q", 9 * (PARAM ** 2) * x86 * sp_Z - 7 * (sp_q ** 2))
    eq_phys("scalarPole_x", sp_X - 1 + sp_P * sp_Z)
    eq_phys("scalarPole_uv", 9 * (PARAM ** 2) * (sp_U * sp_V - sc_s ** 2) + 7 * x86)
    eq_phys("scalarPole_ratio", (sp_X + sp_P - sp_Z) * sp_U - (sp_X - sp_P + sp_Z) * sp_V)

    unit_map = {0: (), 1: ("x155",), -1: ("x156",), -2: ("x157",)}
    unit_polys = {
        n: min((unit_map[a] + unit_map[b] for a, b in itertools.product(unit_map, repeat=2) if a + b == n), key=len)
        for n in range(-4, 3)
    }

    def var_group(vname):
        return field_groups.get(vname, vname)

    for name, poly in phys_eqs:
        rw = WEIGHTS["@" + name.split(".")[0]]
        res = Counter()
        for (cu_e, p_e, mon), val in poly.terms.items():
            k = cu_e + sum(WEIGHTS[var_group(z)] for z in mon) - rw
            if not mon:
                indices = unit_polys[k]
            elif len(mon) == 1:
                indices = mon + unit_map[k]
            else:
                assert k == 0, (name, mon, k)
                indices = mon
            assert len(indices) <= 2, (name, indices)
            res[(p_e, tuple(sorted(indices)))] += val
        raw_rows.append((name, res))

    # Determine base coordinate ordering (matching three_label_abscissa without aggregate/gauge).
    base_used = {v for _, r in raw_rows for (_, mon), val in r.items() if val for v in mon}
    base_ordered = sorted(
        base_used,
        key=lambda s: (0, int(s[1:])) if s.startswith("x") and s[1:].isdigit() else (1, s),
    )

    # 3. Three-list Chatelet receiver with reciprocal outer-tower compression + two aggregate shifts.
    extra_coords = [
        "slope2", "contact2_square", "contact2_root", "contact2_partial",
        "inner_weight", "outer_cover", "inner_root",
        "slope_correction", "correction",
        "outer_shift_inv", "outer_inv_weight",
    ]
    coordinates = base_ordered + extra_coords
    assert len(coordinates) == 141 and coordinates[0] == "x1"

    z, z2 = cover, cover_sq
    q = scalar("inner_weight")
    Z_out = scalar("outer_cover")
    u_in = scalar("inner_root")
    h_corr = scalar("slope_correction")
    S_corr = scalar("correction")
    U1 = scalar("outer_shift_inv")
    MZ = scalar("outer_inv_weight")

    # Inner cubic: 4096 * q * z * (z - 1) = (16 z - 25)^3 with z2 = z^2.
    add_direct("tower.inner", 4096 * q * (z2 - z) - (4096 * z * z2 - 19200 * z2 + 30000 * z - 15625))
    add_direct("tower.inner_root", q * Z_out - u_in ** 2)
    add_direct("tower.slope_correction", (1 + q) * h_corr - (Z_out - 1))
    add_direct("tower.correction", (1 + q) * (S_corr - 1) - h_corr)

    # Reciprocal outer tower replacing (outer_square, outer_weight, correction_square):
    #   (16 Z - 25) * U1 = 1
    #   (16 Z - 25) * MZ = 16 * (1 + 25 U1) * (1 + 9 U1)
    #   c * MZ = S^2
    add_direct("tower.outer_shift_inv", (16 * Z_out - 25) * U1 - 1)
    add_direct("tower.outer_inv_weight", (16 * Z_out - 25) * MZ - 16 * (1 + 25 * U1) * (1 + 9 * U1))
    add_direct("tower.common_weight", c_var * MZ - S_corr ** 2)

    # Third contact list on slope2.
    t2_s = scalar("slope2")
    sq2 = scalar("contact2_square")
    rt2 = scalar("contact2_root")
    pt2 = scalar("contact2_partial")

    def pair2(a, b):
        return 1024 * sq2 - 32 * (a + b) * t2_s + a * b

    add_direct("joint.list2.square", sq2 - t2_s ** 2)
    add_direct("joint.list2.partial", rt2 * pt2 - pair2(21, -75) * pair2(51, 77))
    add_direct("joint.list2.factorized_cover", (Z_out - 1) * rt2 - pair2(-77, 23) * pt2)

    # Two full-field aggregate shift equations recovering W_K = S_0 + sqrt(2) * S_1.
    t0, t1 = old(2), old(68)
    nha, nhb = scalar("nha"), scalar("nhb")
    npa = nha + scalar("nsa") + scalar("nta")
    npb = nhb + scalar("nsb") + scalar("ntb")
    real_sum = nha * npa + 2 * nhb * npb + scalar("pTa") + scalar("pZa")
    imag_sum = nha * npb + nhb * npa + scalar("pTb") + scalar("pZb")
    add_direct("aggregate.real", 2 * (t0 - t1) + 64 + real_sum)
    add_direct("aggregate.both", 2 * (t1 - t2_s) + 64 + real_sum - imag_sum)

    ren = {v: i + 1 for i, v in enumerate(coordinates)}
    out_rows = []
    for name, row_dict in raw_rows:
        nonzero = {k: Fraction(v) for k, v in row_dict.items() if v}
        common_den = math.lcm(*(q_val.denominator for q_val in nonzero.values()))
        int_vals = {k: int(common_den * q_val) for k, q_val in nonzero.items()}
        content = reduce(math.gcd, (abs(v) for v in int_vals.values()), 0)
        terms = [
            {
                "parameterPower": p_e,
                "monomial": sorted(ren[v] for v in mon),
                "coefficient": str(iv // content),
            }
            for (p_e, mon), iv in int_vals.items()
        ]
        terms.sort(key=lambda t: (t["parameterPower"], t["monomial"]))
        assert all(len(t["monomial"]) <= 2 for t in terms), name
        out_rows.append({"name": name, "terms": terms})

    assert len(out_rows) == 119
    return {
        "variables": len(coordinates),
        "input": 1,
        "parameter": f"C=193^{EXPONENT}",
        "coordinates": coordinates,
        "residuals": out_rows,
    }


def coefficients(rows, parameter):
    polynomial = Counter()
    for row in rows:
        terms = [
            (
                tuple(term["monomial"]),
                int(term["coefficient"]) * (parameter ** term["parameterPower"]),
            )
            for term in row["terms"]
        ]
        for i, (monomial, coefficient) in enumerate(terms):
            assert len(monomial) <= 2
            for j, (other, weight) in enumerate(terms[: i + 1]):
                polynomial[tuple(sorted(monomial + other))] += (
                    coefficient * weight * (1 if i == j else 2)
                )
    return {m: n for m, n in polynomial.items() if n}


def literal(polynomial):
    output = []
    for m, c in sorted(polynomial.items()):
        variables = [
            f"x{i}" if k == 1 else f"x{i}^{k}"
            for i, k in sorted(Counter(m).items())
        ]
        factors = ([str(abs(c))] if not variables or abs(c) != 1 else []) + variables
        output.append(("-" if c < 0 else "+" if output else "") + "*".join(factors))
    return "".join(output)


def main(write):
    system = build()
    param_val = 193 ** EXPONENT
    poly = coefficients(system["residuals"], param_val)
    assert max(map(len, poly)) == 4
    assert poly[(1, 1, 1, 1)] == 1
    assert math.gcd(*poly.values()) == 1
    assert set().union(*map(set, poly)) == set(range(1, system["variables"] + 1))
    text = literal(poly)
    census = {
        "total_variables": system["variables"],
        "exponent": EXPONENT,
        "residuals": len(system["residuals"]),
        "monomials": len(poly),
        "coefficient_bits": max(abs(x).bit_length() for x in poly.values()),
        "bytes": len(text),
        "sha256_expanded": sha256(text.encode("ascii")).hexdigest(),
    }
    for name, body in (
        ("system.json", json.dumps(system, separators=(",", ":")) + "\n"),
        ("expanded-specified.txt", text),
        ("census.json", json.dumps(census, indent=2) + "\n"),
    ):
        path = HERE / name
        if write:
            path.write_text(body, encoding="ascii")
        else:
            assert path.read_text(encoding="ascii") == body, f"Mismatch in {name}"
    print(json.dumps(census, sort_keys=True))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--refresh", action="store_true", help="write generated system, census, and expansion")
    main(parser.parse_args().refresh)
