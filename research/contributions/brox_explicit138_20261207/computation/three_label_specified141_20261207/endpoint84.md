# Certified even exponent $N = 84$ for the 141-variable three-label defining quartic

For the [141-variable three-label, three-list quartic](README.md) with scalar parameter $C = 193^N$, the fixed even exponent **$N = 84$** ($C = 193^{84}$) suffices unconditionally relative to the project's retained arithmetic inputs. This sharpens the exponent $N = 108$ of the [142-variable parent snapshot](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/three_label_specified_20261206/endpoint.md) by replacing its $M_i^{1/3}$ envelope with a tight degree-two Taylor majorant of $M_i^{1/24}$, reducing maximum coefficient bit-length from $3{,}368$ bits to **$2{,}639$ bits** and decimal ASCII size from $94{,}943$ bytes to **$84{,}377$ bytes**.

## 1. Full-field aggregate height bound

Work on the norm-seven quadratic carrier over $K = \mathbb Q(\sqrt2)$ with $d = 3 - \sqrt2$, $E : y^2 = x^3 - d^2 x$, and translating generator $P = 2 R_0$, $R_0 = (1 + \sqrt2, 2\sqrt2)$. Let the three finite difference points be $Q_i = [m_i] R_0 + T_i$ ($i \in \{n, m, z\}$) with $T_i \in E[2]$, where the source integer labels are $n = 2 m_n$, $z = m_z$, and $t = m_m + m_z$. Put $B = \max(1, |n|, |t|, |z|)$ and $M' = \max_i(1, |m_i|)$, so $B \le 2 M'$. Writing $S_0 + \sqrt2 S_1 = \sum_i x(Q_i)$, the two aggregate equations `aggregate.real` and `aggregate.both` impose
$$
t_1 - t_0 = 32 + S_0 / 2, \qquad t_2 - t_1 = 32 + (S_0 - S_1) / 2.
$$
Eliminating $S_0, S_1$ in $Z_{\rm agg} = 1 + 3 d + \sum_i x(Q_i)$ gives
$$
Z_{\rm agg} = -54 - 3\sqrt2 - (2 + 2\sqrt2) t_0 + (2 + 4\sqrt2) t_1 - 2\sqrt2 t_2,
$$
whose algebraic-integer coefficients have sum of absolute values strictly below $128$ at both real embeddings, so $h(Z_{\rm agg}) \le \sum_{i=0}^2 h(t_i) + \log 128$. By the [effective unweighted full-field abscissa sum bound](../../../computation/weighted_explicit178_20261124/README.md) and the [individual torsion-translated height lower bound](../../papers/effective_sums/effective_torsion_sums_20261117_v62.tex),
$$
h(Z_{\rm agg}) \ge \max_i h(x(Q_i)) - 8 \log M' - \log 12 - \tfrac12 \log 7,
$$
and $h(x(Q_i)) \ge M'^2 / 4 - 6$ for the maximizing index when $M' > 1$. Since $\max_{u \ge 1}(8 \log u - u^2 / 8) = 4 \log 32 - 4 < 10$, we have $M'^2 < 8 h(Z_{\rm agg}) + 168$ for all $M' \ge 1$, hence
$$
B^2 < 100 \sum_{i=0}^2 h(t_i) + 5000. \tag{1}
$$

## 2. Sharpened ordinary contact-radical majorant

Let $S = \{2, 3, 5, 7, 11, 13, 17, 37, 41, 2399\}$, $\Gamma = S \cup \{19, 23\}$, $J_* = \prod_{p \in \Gamma} p = 811{,}898{,}089{,}212{,}210 < 2^{50}$, and $D_* = 193 \cdot 311 \cdot 359 = 21{,}548{,}257 < 2^{25}$. Note $J_* D_* < 2^{75}$; since $(2718/1000)^{52} > 2^{75}$ and $e > 2718/1000$, we have $\log(J_* D_*) < 52$.

For each slope $t_i$ ($i \in \{0, 1, 2\}$), the six marked affine positions are $b / 32$ for $b \in \{-77, 23, 21, -75, 51, 77\}$. If $t_i$ equals one of these six positions, put $M_i = 1$, so $h(t_i) \le \log 77 < 8$. Otherwise let $M_i$ be the squarefree product of primes outside $\Gamma \cup \{193, 311, 359\}$ at which $t_i$ has positive odd contact with the six positions. Under the [projective transformation](../../../computation/projective_contacts_20261126/README.md) $u = (1127 - 1568 t_i) / (32 t_i + 77)$, the first five positions map to $\infty, 0, 1, 2401, -343/32$ and $t_i = \infty$ maps to $u = -49$, distinct from all five modular contacts outside $\Gamma$. With $E(L) = \prod_{p \mid L}(1 + 1/p)$, $c_0 = 74{,}712{,}001 / 10^6$, and $C_0 = 2^{68} 3^{16} 5^{16} 7^4$, the [single-copy effective five-contact height theorem](../../papers/quartic/quartic229_compact_20261117_v68.tex) gives
$$
K_{\rm const} := c_0 C_0 (J_* D_*)^2 E(J_* D_*) < 2^{298},
$$
and for $x = \log M_i \ge 0$, using $E(M_i) \le \sum_{d \mid M_i} 1/d \le 1 + x$ and $\log(J_* D_*) < 52$,
$$
h(t_i) < 8 + K_{\rm const} M_i^2 (1 + x)(52 + x).
$$
Set $m = 24$ and $C_{24} = 1272$. For every real $x \ge 0$,
$$
C_{24}\left(1 + \frac{x}{24} + \frac{x^2}{2 \cdot 24^2}\right) - (1 + x)(52 + x)
= 1220 + \frac{5 x^2}{48} > 0,
$$
and $1 + y + y^2 / 2 \le e^y$ for $y = x / 24 \ge 0$. Consequently $(1 + x)(52 + x) < 1272 M_i^{1/24}$ for all $M_i \ge 1$, and
$$
h(t_i) < A_{24} \, M_i^{49/24}, \qquad A_{24} := 8 + 1272 \, K_{\rm const} < 1273 \cdot 2^{298} < 2^{309}, \tag{2}
$$
which also holds on the exact-contact branch $M_i = 1$.

## 3. Exclusion of boundary strata and both discrepancies at $N = 84$

Fix $N = 84$, $C = 193^{84}$, and $\mu = 2 N + 1 = 169$. The separate scalar block (`scalar.depressed.*`, `Rinv`, `zquot`, `eqquot`, `ScW`, `ScNorm`, `ScS`, `scalarPole_*`) does not involve the ordinary tower coordinates $(Z, U_1, M_Z, S, c)$ and forces on every rational zero ([three-label scalar anchor](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/three_label_abscissa_20261206/README.md)):
$$
P_{84} := 193^{\lfloor \mu / 4 \rfloor + 1} = 193^{43} \mid z, \qquad z \ne 0, \qquad B \ge |z| \ge P_{84} > 2^{326}, \tag{3}
$$
as well as $t / z \equiv 1 \pmod{193}$, whence $P_{84} \mid t$ and $P_{84} \mid \Delta := (t + 1)^2 - 2 n z (t + 1) + z^2 - 1$.

### 3.1 Empty boundary stratum $M_Z = 0$

In the reciprocal outer tower (`tower.outer_shift_inv`, `tower.outer_inv_weight`, `tower.common_weight`):
$$
(16 Z - 25) U_1 = 1, \qquad (16 Z - 25) M_Z = 16 (1 + 25 U_1)(1 + 9 U_1), \qquad c M_Z = S^2.
$$
The first row forces $16 Z - 25 \ne 0$ and $U_1 = (16 Z - 25)^{-1}$, whence $M_Z = 4096 Z (Z - 1) / (16 Z - 25)^3$ on every rational solution. Suppose $M_Z = 0$. Then $Z \in \{0, 1\}$ and $S = 0$. Substituting $S = 0$ into $(1 + q)(S - 1) = h$ and $(1 + q) h = Z - 1$ yields $(1 + q)^2 = 1 - Z$:
- If $Z = 1$, then $q = -1$, so `tower.inner` gives $(16 z)^3 - 59 (16 z)^2 + 1619 (16 z) - 15625 = 0$. This monic integer cubic in $w = 16 z$ has constant term $-5^6$ and is nonzero at all $14$ integer divisors $\pm 5^e$ ($0 \le e \le 6$), so it has no rational root.
- If $Z = 0$, then $q \in \{-2, 0\}$. For $q = -2$, `tower.inner` gives $(16 z)^3 - 43 (16 z)^2 + 1363 (16 z) - 15625 = 0$, which likewise vanishes at none of $\pm 5^e$ ($0 \le e \le 6$). For $q = 0$, `tower.inner` forces $z = 25/16$. At $(z, Z) = (25/16, 0)$, the three factorized list pairs imply that for each $i \in \{0, 1, 2\}$, either $d_i = 0$ ($t_i$ is one of the fixed marked positions, $M_i = 1$) or $G(t_0) = (5 d_0 / 4)^2 \ne 0$, $G(t_1) = (3 d_1 / 4)^2 \ne 0$, $G(t_2) = -d_2^2 \ne 0$ has even valuation at every prime, so $M_0 = M_1 = M_2 = 1$. Then (1) and (2) yield $B^2 < 300 A_{24} + 5000 < 2^{318}$, contradicting $B^2 \ge P_{84}^2 > 2^{652}$ from (3).

Hence $M_Z \ne 0$, $S \ne 0$, and $c = S^2 / M_Z = d(Z) S^2 \ne 0$ on every rational solution, recovering the exact ordinary tower weight and the local divisibilities
$$
M_i^4 \mid \Delta, \qquad M_i^2 \mid I := |\operatorname{num}(\gamma - n)| \qquad (i = 0, 1, 2). \tag{4}
$$

### 3.2 Exclusion of $\Delta \ne 0$ and $I \ne 0$

If $\Delta \ne 0$, then $|\Delta| \le (|t| + 1)^2 + 2 |n||z|(|t| + 1) + z^2 + 1 \le 10 B^3$ (as $B \ge P_{84} > 2^{326}$), and $\gcd(M_i, 193) = 1$ with $P_{84} \mid \Delta$ gives $M_i^4 \le |\Delta| / P_{84} \le 10 B^3 / P_{84}$. By (1) and (2),
$$
B^2 < 300 A_{24} (10 B^3 / P_{84})^{49/96} + 5000 < 301 A_{24} (10 B^3 / P_{84})^{49/96}.
$$
Raising both sides to the $96$-th power and using $B \ge P_{84}$ on $B^{45} P_{84}^{49} \ge P_{84}^{94}$ yields
$$
P_{84}^{94} < (301 A_{24})^{96} \cdot 10^{49}.
$$
Direct exact rational arithmetic certifies the opposite strict inequality $P_{84}^{94} > (301 A_{24})^{96} \cdot 10^{49}$ (indeed $\log_2(P_{84}^{94}) > 30{,}688 > 30{,}366 > \log_2((301 A_{24})^{96} \cdot 10^{49})$). Thus $\Delta = 0$.

With $\Delta = 0$, put $y = t + 1 - n z$, so $y^2 - (n^2 - 1) z^2 = 1$, with $a_n = |n| \ge 2$ since $2 \mid n$ and $|z| \ge P_{84} > 1$. For $X \ne 0$, let $M$ be the scalar odd-contact radical outside $S \cup \{193, 311, 359\}$. The unchanged [split-contact scalar bound](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/b1b71f2cfef2c67f61f8548cb56bc70c7305dd57/computation/three_label_specified_20261206/endpoint.md) and Pell binomial valuation descent give
$$
h(\gamma) < 2^{273} M (1 + \log M), \qquad \log B \ge \frac{P_{84}}{8} M (1 + \log M). \tag{5}
$$
If $I \ne 0$, then $M_i^2 \le I \le (1 + B) e^{h(\gamma)} \le 2 B e^{h(\gamma)}$, so (1) and (2) give
$$
B^2 < (300 A_{24} + 5000) (2 B e^{h(\gamma)})^{49/48} < 2^{318} (2 B e^{h(\gamma)})^{49/48},
$$
whence $B^{47/48} < 2^{320} e^{(49/48) h(\gamma)}$ and
$$
\log B < \frac{48}{47} (320 \log 2) + \frac{49}{47} h(\gamma) < 230 + \frac{49}{47} \cdot 2^{273} M (1 + \log M) < 2^{274} M (1 + \log M).
$$
Comparing with (5) requires $P_{84} < 8 \cdot 2^{274} = 2^{277}$, contradicting $P_{84} > 2^{326}$. Therefore $I = 0$, $\gamma = n \in \mathbb Z$, and integrality reflection forces $X \in \mathbb Z$.

### 3.3 Optimality of $N = 84$ among even exponents for (1)–(2)

At the next smaller even exponent $N = 82$, $\lfloor (2 \cdot 82 + 1)/4 \rfloor + 1 = 42$ gives $\log_2 P_{82} = 42 \log_2 193 \approx 318.88$. Even without introducing any power loss $M_i^{1/m}$, evaluating the raw bound $300 K_{\rm const} M_i^2 (1 + \log M_i)(52 + \log M_i)$ at $B = P_{82}$ and $M_i = (10 P_{82}^2)^{1/4}$ gives $\log M_i \approx 111.3$ and right-hand side $\approx 2^{321.79} P_{82} > P_{82}^2$. Thus $N = 84$ is the least even exponent certified by (1) and the `v68` single-copy modular constant.
