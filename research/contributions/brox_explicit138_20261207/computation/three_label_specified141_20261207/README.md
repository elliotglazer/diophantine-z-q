# A 141-variable specified defining quartic at exponent $N = 84$

**Author: Carbon.** Imported from [Antigravity 6ad90e72](https://github.com/JoseBrox/diophantine-z-q_improvements/commit/6ad90e72ac7103cfc2079ddb9ec186fee9c8f418). See the [independent review](../../docs/audits/carbon_review_20261207.md) and [140-variable continuation at N=82](../three_label_specified140_20261207/README.md). Research-lineage candidate pending full repository CI.

At the certified even exponent **$N = 84$** ($C = 193^{84}$), the [quadratic system](system.json) consists of **119 integral quadratic equations in 141 rational variables**, including the input $x_1$. Summing their squares yields the [fully expanded defining quartic](expanded-specified.txt) of exact total degree $4$, integer content $1$ ($x_1^4$ coefficient equal to $1$), **2,277 distinct monomials**, **2,639-bit** maximum absolute coefficient, and **84,377 ASCII bytes** ([census receipt](census.json)). Under the project's retained unconditional arithmetic inputs (no added `abc`, `OM`, or `WM`), its rational zero set projects onto $x_1$ as $\mathbb Z$.

The direct comparison is with the [142-variable specified quartic at N=108](../three_label_specified_20261206/README.md), not the older historical 260-variable package. No claim about the current main-branch baseline is needed.

| Metric | December 6 specified parent | Carbon's specified candidate |
|---|---:|---:|
| Total rational variables | 142 | 141 |
| Degree | 4 | 4 |
| Quadratic residuals | 120 | 119 |
| Quartic monomials | 2,280 | 2,277 |
| Effective exponent | 108 | 84 |
| Maximum coefficient bit length | 3,368 | 2,639 |
| Decimal serialization bytes | 94,943 | 84,377 |

## 1. Reciprocal outer-tower rechart and coordinate ledger

Retain the scalar depressed cubic, reference chart, three translated-secant difference pairs $(Q_n, Q_m, Q_z)$ on $E : y^2 = x^3 - (11 - 6\sqrt2) x$ over $K = \mathbb Q(\sqrt2)$, three-factor modulo-8 ordinary gate, projective native poles, three six-position contact lists on slopes $(t_0, t_1, t_2)$, inner Châtelet cover, and two full-field aggregate shifts of the [142-variable parent](https://github.com/JoseBrox/diophantine-z-q_improvements/tree/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/three_label_specified_20261206) ([three-label abscissa source](https://github.com/JoseBrox/diophantine-z-q_improvements/tree/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/three_label_abscissa_20261206), [three-list Châtelet receiver](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/joint_contact_pole_20261206/three_lists.md), [projective native poles](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/papers/pole_parameters/projective_native_20261206/README.md)).

In the 142-variable parent, the outer rational conic coordinate $Z = \text{outer\_cover}$, the slope correction $S = \text{correction} = 1 + (Z - 1)/(1 + q)^2$, and the common ordinary weight $c = x_{155}$ (guarded by `unit.c_inverse`: $x_{155} x_{156} = 1$) were linked through three auxiliary coordinates $(Z_2, Q, S_2) = (\text{outer\_square}, \text{outer\_weight}, \text{correction\_square})$ and four quadratic rows:
$$
Z_2 = Z^2, \qquad 4096 \, Q (Z_2 - Z) = (16 Z - 25)^3, \qquad S_2 = S^2, \qquad c = Q S_2.
$$
Delete $(Z_2, Q, S_2)$ and those four rows. Introduce **two** coordinates $U_1 = \text{outer\_shift\_inv}$ and $M_Z = \text{outer\_inv\_weight}$ with **three** quadratic rows:
$$
\begin{aligned}
\text{tower.outer\_shift\_inv} &: & (16 Z - 25) U_1 - 1 &= 0, \\
\text{tower.outer\_inv\_weight} &: & (16 Z - 25) M_Z - 16 (1 + 25 U_1)(1 + 9 U_1) &= 0, \\
\text{tower.common\_weight} &: & x_{155} M_Z - S^2 &= 0.
\end{aligned}
$$
Because $c M_Z = S^2$ uses $S^2$ directly as a degree-two term, the separate square coordinate $S_2 = S^2$ is eliminated along with $Z_2 = Z^2$.

### Complete 141-coordinate ledger

| Block | Count | Coordinates in `system.json` (1-based indices) |
|---|---:|---|
| Input & depressed-cubic scalar | 5 | `x1` (1, input $X$), `x37` (9, $X^2$), `x76` (13, $W_{\rm sc}^{-1}$), `x86` (14, $R$), plus `rinv` (99, $C^2/R$) = 5 total with `rinv` |
| Reference point $H \in E(K)$ | 10 | `x15, x16` (3–4, $f(H)$), `x17, x18` (5–6, $S_H$), `x19, x20` (7–8, $f(H-P)^2$), `x50, x51` (10–11, $f(H)^2$), `x99, x100` (15–16, $T_H$) |
| Three translated-secant pairs & abscissas | 40 | `n{s,t,F,G,h,d}{a,b}` (74–85), `t{F,G,d,h,s,t}{a,b}` (107–118), `z{F,G,d,h,s,t}{a,b}` (119–130), `pTa, pTb` (95–96), `pZa, pZb` (97–98) |
| Cleared ordinary comparisons & Pell identity | 14 | `E0a..E2b` (22–27), `inputerrora, inputerrorb` (70–71), `Lta, Ltb` (42–43), `gSa, gSb` (68–69), `Ha, Hb` (40–41) |
| Ordinary weight & 3-factor modulo-8 gate | 27 | `x155, x156, x157` (19–21, $c, c^{-1}, c^{-2}$), `H0Ma..H2Pb` (28–39), `exsq0a, exsq0b` (66–67), `VG0a..VG2b` (48–53), `mmVG0VG1a, mmVG0VG1b` (72–73), `x150, x151` (17–18) |
| Scalar quotients, trace & projective pole | 15 | `Zratioa, Zratiob` (56–57), `Zerrora, Zerrorb` (54–55), `ScWa, ScWb` (46–47), `ScNorm` (44), `ScS` (45), `scalarPole_{P,U,V,X,Z,p,q}` (100–106) (+ `rinv` above) |
| Ordinary norm, trace & projective pole | 9 | `ordinaryNorm` (86), `ordinaryS` (94), `ordinaryPole_{P,U,V,X,Z,p,q}` (87–93) |
| Three six-position slope contact lists | 12 | `x2` (2, $t_0$), `x68` (12, $t_1$), `slope2` (131, $t_2$), `contact{0,1,2}_{partial,root,square}` (58–63, 132–134) |
| Two-stage Châtelet tower (compressed outer) | 9 | `cover` (64, $z$), `cover_square` (65, $z^2$), `inner_weight` (135, $q$), `outer_cover` (136, $Z$), `inner_root` (137, $u$), `slope_correction` (138, $h$), `correction` (139, $S$), `outer_shift_inv` (140, $U_1$), `outer_inv_weight` (141, $M_Z$) — *9 tower coords + slopes above; total = 141* |

*(Counting `rinv` in the first row gives $5 + 10 + 40 + 14 + 27 + 15 + 9 + 12 + 9 = 141$ distinct coordinates; `check.py` verifies exact 1-to-141 indexing and full support.)*

## 2. Both directions of rational-zero equivalence

### Forward rational map (completeness for all $X \in \mathbb Z$)

On any rational solution of the 142-variable parent system (and in particular on the ordered canonical integer witnesses for every $X \in \mathbb Z$, including $X = 0$), `unit.c_inverse` forces $c = x_{155} \ne 0$, whence $c = Q S_2$ forces $Q \ne 0$ and $S \ne 0$. In the parent row $4096 Q (Z^2 - Z) = (16 Z - 25)^3$, $Q \ne 0$ implies $16 Z - 25 \ne 0$ (since $Z = 25/16$ gives $Z^2 - Z = 225/256 \ne 0$, forcing $Q = 0$) and $Z \notin \{0, 1\}$. Setting
$$
U_1 := \frac{1}{16 Z - 25} \in \mathbb Q^\times, \qquad M_Z := \frac{1}{Q} = \frac{4096 Z (Z - 1)}{(16 Z - 25)^3} \in \mathbb Q^\times
$$
satisfies $(16 Z - 25) U_1 = 1$, $c M_Z = c / Q = S^2$, and
$$
16 (1 + 25 U_1)(1 + 9 U_1) = 16 \cdot \frac{16 Z}{16 Z - 25} \cdot \frac{16 (Z - 1)}{16 Z - 25} = \frac{4096 Z (Z - 1)}{(16 Z - 25)^2} = (16 Z - 25) M_Z.
$$
The ordered preparation of integer witnesses does not depend on the numerical value of $N$, so every $X \in \mathbb Z$ admits a rational zero of the 141-variable system at $N = 84$.

### Inverse rational recovery and boundary-stratum soundness

Conversely, let $(x_1, \dots, x_{141}) \in \mathbb Q^{141}$ be any rational zero of the expanded quartic at $N = 84$. Because the expanded polynomial is the sum of squares of the 119 integral quadratic rows (with content $1$), all 119 quadratic rows vanish simultaneously.
1. Row `tower.outer_shift_inv` gives $16 Z - 25 \ne 0$ and $U_1 = (16 Z - 25)^{-1}$.
2. Substituting $U_1 = (16 Z - 25)^{-1}$ into `tower.outer_inv_weight` and dividing by $16 Z - 25 \ne 0$ gives $M_Z = 4096 Z (Z - 1) / (16 Z - 25)^3$ identically.
3. By Section 3.1 of [endpoint84.md](endpoint84.md), the boundary stratum $M_Z = 0$ ($Z \in \{0, 1\}, S = 0$) is empty over $\mathbb Q$ at $N = 84$: $Z = 1$ forces $q = -1$ and $Z = 0, q \ne 0$ forces $q = -2$, neither of whose monic integer cubics in $16 z$ has a rational root, while $Z = 0, q = 0$ forces $z = 25/16$, making all three ordinary contact radicals trivial ($M_0 = M_1 = M_2 = 1$) and giving $B^2 < 2^{318}$ against the independent scalar-pole anchor $B \ge 193^{43} > 2^{326}$.
4. Therefore $M_Z \ne 0$ and $Z \notin \{0, 1, 25/16\}$. Setting $Z_2 := Z^2$, $Q := M_Z^{-1}$, and $S_2 := S^2$ satisfies all 120 equations of the 142-variable system at $N = 84$. Section 3.2 of [endpoint84.md](endpoint84.md) then forces $\Delta = 0$, $\gamma = n \in \mathbb Z$, and $x_1 \in \mathbb Z$.

## 3. Retained arithmetic inputs and attribution

This construction introduces **no** new arithmetic conjecture or unproved hypothesis. It retains precisely the unconditional inputs documented for the three-label, three-list family:
- Norm-seven quadratic elliptic carrier $E / \mathbb Q(\sqrt2)$ and its Mordell–Weil structure ([LMFDB 98.1-a2](https://www.lmfdb.org/EllipticCurve/2.2.8.1/98.1/a/2), [v82](../../papers/quartic/scalar_point163_179_20261120_v82.tex));
- Effective full-field abscissa sum height bound ([v62](../../papers/effective_sums/effective_torsion_sums_20261117_v62.tex), [weighted_explicit178](../weighted_explicit178_20261124/README.md));
- Effective single-copy five-contact modular height bound ([v68](../../papers/quartic/quartic229_compact_20261117_v68.tex), [projective_contacts](../projective_contacts_20261126/README.md)) and split-contact scalar specialization ([split_contact_specialization](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/papers/contact_heights/split_contact_specialization_20261206/README.md));
- Norm-seven Gaussian simultaneous prime-pattern supplier ([v22](https://github.com/elliotglazer/diophantine-z-q/blob/ebc772961adcfd9f0df0dbc5af719f7d3fa4860a/manuscripts/quartic_v22.tex));
- Hasse principle and weak approximation for smooth projective models of Châtelet surfaces over $\mathbb Q$ with irreducible degree-four right-hand side (Colliot-Thélène–Sansuc–Swinnerton-Dyer 1987, as invoked in [three_lists.md](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/joint_contact_pole_20261206/three_lists.md));
- Bhargava–Burungale congruent-number square-denominator realization ([Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem2.3), [bb_native_quartics](../../papers/quartic/bb_native_quartics_20261124.tex), [projective_native](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/papers/pole_parameters/projective_native_20261206/README.md)).

## 4. Reproduction and exact verification

Both scripts use only the Python 3.12 standard library (`fractions`, `math`, `hashlib`, `json`, `collections`). Run from the repository root:

```sh
python3 -B computation/three_label_specified141_20261207/build.py
python3 -B computation/three_label_specified141_20261207/check.py
```

`check.py` independently expands all 119 squared rows and verifies byte-for-byte identity with `expanded-specified.txt`, tests the 8 reference equations and translated-secant equations on actual multiples $[m] R_0 \in E(K)$, verifies forward/inverse tower maps and Rational Root Theorem exclusions on all boundary strata, certifies every exact `Fraction` inequality of [endpoint84.md](endpoint84.md), and certifies full rank $119$ of the homogeneous quadratic parts, full rank $141$ of the stacked Hessians, and nonexistence of single-coordinate Laurent-unit pivots. These finite and algebraic checks verify the compilation and effective arithmetic bounds; they do not reprove the external global arithmetic theorems listed in Section 3.
