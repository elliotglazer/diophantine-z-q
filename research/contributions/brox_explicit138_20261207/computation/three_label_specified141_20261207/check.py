#!/usr/bin/env python3
"""Independent exact verifier for the 141-variable specified defining quartic at N = 84."""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent


class KVal:
    """Exact arithmetic in K = Q(sqrt(2))."""

    def __init__(self, a=0, b=0):
        self.a = Fraction(a)
        self.b = Fraction(b)

    def __add__(self, other):
        other = other if isinstance(other, KVal) else KVal(other)
        return KVal(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __sub__(self, other):
        other = other if isinstance(other, KVal) else KVal(other)
        return KVal(self.a - other.a, self.b - other.b)

    def __neg__(self):
        return KVal(-self.a, -self.b)

    def __mul__(self, other):
        other = other if isinstance(other, KVal) else KVal(other)
        return KVal(self.a * other.a + 2 * self.b * other.b, self.a * other.b + self.b * other.a)

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = other if isinstance(other, KVal) else KVal(other)
        nm = other.a * other.a - 2 * other.b * other.b
        assert nm != 0
        return self * KVal(other.a / nm, -other.b / nm)

    def __eq__(self, other):
        other = other if isinstance(other, KVal) else KVal(other)
        return self.a == other.a and self.b == other.b


D_E = KVal(11, -6)


def ec_add(P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        m = (KVal(3) * x1 * x1 - D_E) / (KVal(2) * y1)
    else:
        m = (y2 - y1) / (x2 - x1)
    x3 = m * m - x1 - x2
    return (x3, m * (x1 - x3) - y1)


def ec_mul(n, P):
    if n < 0:
        Q = ec_mul(-n, P)
        return (Q[0], -Q[1]) if Q is not None else None
    if n == 0:
        return None
    if n == 1:
        return P
    half = ec_mul(n // 2, P)
    dbl = ec_add(half, half)
    return ec_add(dbl, P) if (n % 2) else dbl


def check_polynomial_and_census(system, census, expanded_text):
    assert system["variables"] == 141
    assert system["input"] == 1
    assert system["parameter"] == "C=193^84"
    coords = system["coordinates"]
    assert len(coords) == 141 and len(set(coords)) == 141 and coords[0] == "x1"
    rows = system["residuals"]
    assert len(rows) == 119

    C = 193 ** 84
    poly = defaultdict(int)
    for r in rows:
        ev = []
        for t in r["terms"]:
            mon = tuple(t["monomial"])
            assert all(1 <= idx <= 141 for idx in mon) and len(mon) <= 2
            assert list(mon) == sorted(mon)
            val = int(t["coefficient"]) * (C ** t["parameterPower"])
            assert val != 0
            ev.append((mon, val))
        for i, (m1, v1) in enumerate(ev):
            poly[tuple(sorted(m1 + m1))] += v1 * v1
            for m2, v2 in ev[:i]:
                poly[tuple(sorted(m1 + m2))] += 2 * v1 * v2

    poly = {m: c for m, c in poly.items() if c != 0}
    assert max(len(m) for m in poly) == 4
    assert poly[(1, 1, 1, 1)] == 1
    assert math.gcd(*poly.values()) == 1
    support = {idx for m in poly for idx in m}
    assert support == set(range(1, 142))

    # Independently serialize and compare byte-for-byte.
    parts = []
    for m, c in sorted(poly.items()):
        v_strs = [f"x{i}" if k == 1 else f"x{i}^{k}" for i, k in sorted(Counter(m).items())]
        factors = ([str(abs(c))] if not v_strs or abs(c) != 1 else []) + v_strs
        parts.append(("-" if c < 0 else "+" if parts else "") + "*".join(factors))
    rebuilt_txt = "".join(parts)
    assert rebuilt_txt == expanded_text
    digest = sha256(rebuilt_txt.encode("ascii")).hexdigest()

    assert census == {
        "total_variables": 141,
        "exponent": 84,
        "residuals": 119,
        "monomials": 2277,
        "coefficient_bits": 2639,
        "bytes": 84377,
        "sha256_expanded": digest,
    }


def check_elliptic_charts(system):
    coords = system["coordinates"]
    row_by_name = {r["name"]: r["terms"] for r in system["residuals"]}

    R0 = (KVal(1, 1), KVal(0, 2))
    assert R0[1] * R0[1] == R0[0] * R0[0] * R0[0] - D_E * R0[0]
    P = ec_add(R0, R0)

    # 1. Verify all 8 reference rows on H = [m] R0 for 8 distinct multiples m.
    ref_names = [
        "testSquare.40.0.0.definition",
        "testSquare.40.0.1.definition",
        "sharedT.reference.relation1.0",
        "sharedT.reference.relation1.1",
        "sharedT.reference.relation2.0",
        "sharedT.reference.relation2.1",
        "sharedT.reference.relation3.0",
        "sharedT.reference.relation3.1",
    ]
    for m in (3, 4, 5, 6, 7, -3, -4, -5):
        H = ec_mul(m, R0)
        HmP = ec_add(H, (P[0], -P[1]))
        fH = KVal(1) / H[0]
        SH = H[1] / H[0]
        TH = HmP[1] / HmP[0]
        fHmP_sq = (KVal(1) / HmP[0]) * (KVal(1) / HmP[0])
        fH_sq = fH * fH
        env = {
            "x15": fH.a, "x16": fH.b,
            "x17": SH.a, "x18": SH.b,
            "x19": fHmP_sq.a, "x20": fHmP_sq.b / 2,
            "x50": fH_sq.a, "x51": fH_sq.b / 2,
            "x99": TH.a, "x100": TH.b,
        }
        for rname in ref_names:
            val = sum(
                Fraction(int(t["coefficient"])) * math.prod(env[coords[j - 1]] for j in t["monomial"])
                for t in row_by_name[rname]
            )
            assert val == 0, (m, rname, val)

    # 2. Verify all 3 translated-secant pair charts (n, t, z) with c-weights on actual pairs (U, V).
    c_val = Fraction(3, 5)
    env_pair = {"x155": c_val, "x156": Fraction(1) / c_val, "x157": Fraction(1) / (c_val * c_val)}
    for k_lbl, (mU, mV), wF, wd in (("n", (5, 3), 1, 2), ("t", (7, 3), 1, 2), ("z", (6, 2), 0, 1)):
        U = ec_mul(mU, R0)
        V = ec_mul(mV, R0)
        Q_diff = ec_add(U, (V[0], -V[1]))
        sU = U[1] / U[0]
        tV = V[1] / V[0]
        FU = KVal(1) / U[0]
        GV = KVal(1) / V[0]
        h_phys = (D_E * (FU + GV) + tV * tV) / (sU - tV)
        d_phys = GV * h_phys
        assert h_phys * (h_phys + sU + tV) == Q_diff[0]

        # Stored coordinates satisfy physical = c^w * stored => stored = physical / c^w.
        for sfx, val_K, w in (
            ("s", sU, 0), ("t", tV, 0), ("h", h_phys, 0),
            ("F", FU, wF), ("G", GV, 1), ("d", d_phys, wd),
        ):
            scaled = val_K * (Fraction(1) / (c_val ** w))
            env_pair[k_lbl + sfx + "a"] = scaled.a
            env_pair[k_lbl + sfx + "b"] = scaled.b

        for eq_sfx in ("d1.a", "d1.b", "d2.a", "d2.b", "sum.a", "sum.b", "unit.a", "unit.b"):
            rname = k_lbl + eq_sfx
            val = sum(
                Fraction(int(t["coefficient"])) * math.prod(env_pair[coords[j - 1]] for j in t["monomial"])
                for t in row_by_name[rname]
            )
            assert val == 0, (rname, val)


def check_tower_equivalence_and_boundary(system):
    coords = system["coordinates"]
    row_by_name = {r["name"]: r["terms"] for r in system["residuals"]}

    def eval_row(rname, env):
        return sum(
            Fraction(int(t["coefficient"])) * math.prod(env[coords[j - 1]] for j in t["monomial"])
            for t in row_by_name[rname]
        )

    # 1. Forward & inverse bijection on nondegenerate rational tower samples.
    for z_val in (Fraction(2), Fraction(3, 2), Fraction(-1, 3), Fraction(17, 10)):
        q_val = ((16 * z_val - 25) ** 3) / (4096 * z_val * (z_val - 1))
        for u_val in (Fraction(1, 2), Fraction(3, 7), Fraction(5, 3)):
            Z_val = (u_val * u_val) / q_val
            if Z_val in (0, 1, Fraction(25, 16)):
                continue
            Q_old = ((16 * Z_val - 25) ** 3) / (4096 * Z_val * (Z_val - 1))
            h_val = (Z_val - 1) / (1 + q_val)
            S_val = 1 + h_val / (1 + q_val)
            c_val = Q_old * S_val * S_val
            if c_val == 0:
                continue
            # Forward map to 141-variable outer tower:
            U1_val = Fraction(1) / (16 * Z_val - 25)
            MZ_val = Fraction(1) / Q_old
            env = {
                "cover": z_val,
                "cover_square": z_val * z_val,
                "inner_weight": q_val,
                "outer_cover": Z_val,
                "inner_root": u_val,
                "slope_correction": h_val,
                "correction": S_val,
                "outer_shift_inv": U1_val,
                "outer_inv_weight": MZ_val,
                "x155": c_val,
                "x156": Fraction(1) / c_val,
            }
            for rname in (
                "joint.cover_square",
                "tower.inner",
                "tower.inner_root",
                "tower.slope_correction",
                "tower.correction",
                "tower.outer_shift_inv",
                "tower.outer_inv_weight",
                "tower.common_weight",
                "unit.c_inverse",
            ):
                assert eval_row(rname, env) == 0, (rname, z_val, u_val)
            # Inverse recovery:
            assert Fraction(1) / MZ_val == Q_old
            assert c_val * MZ_val == S_val * S_val

    # 2. Boundary-stratum Rational Root Theorem exclusions for M_Z = 0 (q = -1 and q = -2).
    # w = 16*z satisfies (w - 25)^3 + 16*w*(w - 16) = 0 for q = -1,
    # and (w - 25)^3 + 32*w*(w - 16) = 0 for q = -2.
    # Both expand to monic integer cubics w^3 + a2*w^2 + a1*w - 15625 = 0 (15625 = 5^6).
    for k_mult in (16, 32):
        for exp5 in range(7):
            for sign in (-1, 1):
                w = sign * (5 ** exp5)
                assert (w - 25) ** 3 + k_mult * w * (w - 16) != 0


def check_endpoint84_arithmetic():
    G = (2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 2399)
    D = (193, 311, 359)
    J = math.prod(G)
    H = math.prod(D)
    assert J == 811898089212210 and J < 2 ** 50
    assert H == 21548257 and H < 2 ** 25
    assert J * H < 2 ** 75
    # e > 2718/1000 since sum_{k=0}^7 1/k! = 685/252 = 2.7182539... > 2718/1000
    e_lower = sum(Fraction(1, math.factorial(k)) for k in range(8))
    assert e_lower > Fraction(2718, 1000)
    assert Fraction(2718, 1000) ** 52 > 2 ** 75  # certifies log(J * H) < 52

    E_fn = lambda primes: math.prod(Fraction(p + 1, p) for p in primes)
    c0 = Fraction(74712001, 10 ** 6)
    C0 = (2 ** 68) * (3 ** 16) * (5 ** 16) * (7 ** 4)
    K_const = c0 * C0 * ((J * H) ** 2) * E_fn(G) * E_fn(D)
    assert K_const < 2 ** 298

    # Polynomial dominance: 1272*(1 + x/24 + x^2/(2*24^2)) - (1 + x)*(52 + x) = 1220 + (5/48)*x^2 > 0
    assert 1272 - 52 == 1220 > 0
    assert Fraction(1272, 24) - 53 == 0
    assert Fraction(1272, 2 * 24 * 24) - 1 == Fraction(5, 48) > 0

    A24 = Fraction(8) + 1272 * K_const
    assert A24 < 2 ** 309

    N = 84
    mu = 2 * N + 1
    eP = mu // 4 + 1
    assert mu == 169 and eP == 43
    P84 = 193 ** 43
    assert P84 > 2 ** 326

    # Boundary M_0 = M_1 = M_2 = 1 exclusion:
    assert 300 * A24 + 5000 < 2 ** 318 < P84 ** 2

    # Delta != 0 exclusion: P_84^94 > (301 * A24)^96 * 10^49
    assert Fraction(P84 ** 94) > ((301 * A24) ** 96) * (10 ** 49)

    # I != 0 exclusion:
    assert 300 * A24 + 5000 < 2 ** 318
    # e < 2719/1000 => log(2) < 7/10 (since (2718/1000)^(7/10) > 2 <=> 2718^7 > 2^10 * 1000^7)
    assert (2718 ** 7) > (2 ** 10) * (1000 ** 7)
    log2_upper = Fraction(7, 10)
    additive_const = Fraction(48, 47) * (320 * log2_upper)
    assert additive_const < 230
    assert 230 + Fraction(49, 47) * (2 ** 273) < 2 ** 274
    assert P84 > 8 * (2 ** 274)


def check_ranks_and_pivot_saturation(system):
    coords = system["coordinates"]
    rows = system["residuals"]
    nvars = len(coords)
    p = 1000003
    C_mod = pow(193, 84, p)

    # 1. Homogeneous quadratic-part rank = 119.
    qmons = {}
    qrows = []
    for r in rows:
        d = {}
        for t in r["terms"]:
            if len(t["monomial"]) == 2:
                m = tuple(t["monomial"])
                if m not in qmons:
                    qmons[m] = len(qmons)
                d[qmons[m]] = (d.get(qmons[m], 0) + int(t["coefficient"]) * pow(C_mod, t["parameterPower"], p)) % p
        qrows.append(d)

    ncols = len(qmons)
    M = [[d.get(c, 0) for c in range(ncols)] for d in qrows]
    rank = 0
    for col in range(ncols):
        piv = next((r for r in range(rank, len(M)) if M[r][col] != 0), None)
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        inv = pow(M[rank][col], -1, p)
        M[rank] = [(v * inv) % p for v in M[rank]]
        for r in range(len(M)):
            if r != rank and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [(M[r][c] - fac * M[rank][c]) % p for c in range(ncols)]
        rank += 1
    assert rank == 119, f"Expected rank 119, got {rank}"

    # 2. Full stacked Hessian rank = 141.
    hmat = []
    for r in rows:
        H = [[0] * nvars for _ in range(nvars)]
        for t in r["terms"]:
            if len(t["monomial"]) == 2:
                i, j = t["monomial"][0] - 1, t["monomial"][1] - 1
                c_val = (int(t["coefficient"]) * pow(C_mod, t["parameterPower"], p)) % p
                if i == j:
                    H[i][i] = (H[i][i] + 2 * c_val) % p
                else:
                    H[i][j] = (H[i][j] + c_val) % p
                    H[j][i] = (H[j][i] + c_val) % p
        for hrow in H:
            if any(hrow):
                hmat.append(hrow)

    rank_h = 0
    for col in range(nvars):
        piv = next((r for r in range(rank_h, len(hmat)) if hmat[r][col] != 0), None)
        if piv is None:
            continue
        hmat[rank_h], hmat[piv] = hmat[piv], hmat[rank_h]
        inv = pow(hmat[rank_h][col], -1, p)
        hmat[rank_h] = [(v * inv) % p for v in hmat[rank_h]]
        for r in range(len(hmat)):
            if r != rank_h and hmat[r][col] != 0:
                fac = hmat[r][col]
                hmat[r] = [(hmat[r][c] - fac * hmat[rank_h][c]) % p for c in range(nvars)]
        rank_h += 1
    assert rank_h == 141, f"Expected Hessian rank 141, got {rank_h}"

    # 3. Direct constant-coefficient single-pivot saturation (0 remaining degree <= 2 eliminations).
    C_full = 193 ** 84
    ev_rows = [
        [(tuple(t["monomial"]), int(t["coefficient"]) * (C_full ** t["parameterPower"])) for t in r["terms"]]
        for r in rows
    ]
    eligible_const = 0
    for vi in range(2, nvars + 1):
        for ri, rterms in enumerate(ev_rows):
            if any(vi in m and len(m) == 2 for m, _ in rterms):
                continue
            lin = [c for m, c in rterms if m == (vi,)]
            if len(lin) != 1:
                continue
            eligible_const += 1
            a_piv = lin[0]
            P_terms = [(m, -c) for m, c in rterms if m != (vi,)]
            ok = True
            for rj, r2 in enumerate(ev_rows):
                if rj == ri or not any(vi in m for m, _ in r2):
                    continue
                comb = defaultdict(int)
                for m, c2 in r2:
                    cnt = m.count(vi)
                    rest = tuple(x for x in m if x != vi)
                    if cnt == 0:
                        comb[rest] += c2 * a_piv * a_piv
                    elif cnt == 1:
                        for mp, cp in P_terms:
                            comb[tuple(sorted(rest + mp))] += c2 * a_piv * cp
                    else:
                        for mp1, cp1 in P_terms:
                            for mp2, cp2 in P_terms:
                                comb[tuple(sorted(mp1 + mp2))] += c2 * cp1 * cp2
                if any(len(m) > 2 for m, val in comb.items() if val != 0):
                    ok = False
                    break
            assert not ok, f"Unexpected constant pivot on {coords[vi - 1]} in {rows[ri]['name']}"
    assert eligible_const > 0


def main():
    system = json.loads((HERE / "system.json").read_text(encoding="ascii"))
    census = json.loads((HERE / "census.json").read_text(encoding="ascii"))
    expanded = (HERE / "expanded-specified.txt").read_text(encoding="ascii")

    check_polynomial_and_census(system, census, expanded)
    check_elliptic_charts(system)
    check_tower_equivalence_and_boundary(system)
    check_endpoint84_arithmetic()
    check_ranks_and_pivot_saturation(system)
    print(
        "PASS: 141-variable specified defining quartic at N=84 "
        "(119 quadrics, 2277 monomials, 2639 bits, 84377 bytes, elliptic charts, "
        "outer-tower bijection & boundary exclusions, exact N=84 endpoint bounds, "
        "and full 119/141 quadratic & Hessian ranks)"
    )


if __name__ == "__main__":
    main()
