# An explicit exponent for three labels and three six-position slopes

For the [three-label chart](../three_label_abscissa_20261206/README.md) with the [three-list receiver](../joint_contact_pole_20261206/three_lists.md), take the fixed even exponent **$N=108$**. Use the two aggregate equations below. The estimates prove soundness for the [specified table](README.md) at this exponent on the original norm-seven carrier. They use the project's unconditional arithmetic inputs, including both branches of the non-asymptotic five-contact theorem. The two-slope family uses a different aggregate estimate.

## The two aggregate equations

Set $d=3-\sqrt2$, $E:y^2=x^3-d^2x$, and let the three finite difference points be $Q_i=[m_i]R_0+T_i$, with $T_i\in E[2]$. The source labels are $n=2m_n, z=m_z, t=m_m+m_z$. Put $B=\max(1,|n|,|t|,|z|)$, $M'=\max_i(1,|m_i|)$. Then $B\le2M'$. Write
$$
  S_0+\sqrt2 S_1=\sum_i x(Q_i),\qquad
  t_1-t_0=32+S_0/2,\quad t_2-t_1=32+(S_0-S_1)/2.
$$
With $Z=1+3d+\sum_i x(Q_i)$, elimination gives
$$
 Z=-54-3\sqrt2-(2+2\sqrt2)t_0+(2+4\sqrt2)t_1-2\sqrt2 t_2 .
$$
Its coefficients are algebraic integers, and their absolute values sum to less than 128 at both real embeddings. Thus $h(Z)\le\sum h(t_i)+\log128$ for absolute logarithmic heights. The [effective unweighted specialization of (1)](../weighted_explicit178_20261124/README.md) gives
$$
 h(Z)\ge\max_i h(x(Q_i))-8\log M'-\log12-h(d),\qquad h(d)=\tfrac12\log 7 .
$$
This includes finite two-torsion and torsion translates. When $M'>1$, the selected nonzero index has $h(x(Q_i))\ge M'^2/4-6$ by the same [individual height bound](../../papers/effective_sums/effective_torsion_sums_20261117_v62.tex). Maximizing $8\log u-u^2/8$ at $u=\sqrt{32}$ gives a value less than 10. Thus $M'^2<8h(Z)+168$, also true if $M'=1$. In particular
$$
                         B^2<100\sum_{i=0}^2h(t_i)+5000.                 \tag{1}
$$

## Ordinary heights, including fixed-contact branches

Take $S=\{2,3,5,7,11,13,17,37,41,2399\}$, $\Gamma=S\cup\{19,23\}$, and $D_*=193\cdot311\cdot359<2^{25}$. For ordinary radicals discard also the primes of $D_*$. The six affine contacts of each physical slope are the points with numerators $-77,23,21,-75,51,77$ and denominator 32. For a slope equal to one of them define $M_i=1$ and use $h(t_i)\le\log77$. Otherwise, $M_i$ is the squarefree product of exterior primes of positive odd contact at the six positions. At an exterior denominator prime none of the six is approached. The two branch values $0,1$ and $a=25/16$ of the rational tower are pairwise distinct modulo these exterior primes. Its fixed coefficients involve only 2, 3, and 5. The elliptic and comparison coefficients at issue involve only 2, 3, and 7 or the explicitly discarded scalar primes. The primes through 19 needed for canonical local existence are in $\Gamma$.

For a slope off the six points the [projective transformation](../projective_contacts_20261126/README.md) $u=(1127-1568t_i)/(32t_i+77)$ identifies the first five contacts with the complete modular list. It has good reduction outside $\Gamma$; a denominator prime of $t_i$ gives $u=-49$ in the residue field, distinct from the modular contacts there. For $J_*=\prod_{p\in\Gamma}p=811898089212210<2^{50}$, the quantity $R_i$ in the [single-copy height theorem, equation height-input](../../papers/quartic/quartic229_compact_20261117_v68.tex) divides $J_*D_*M_i$. Here $E(L)=\prod_{p\mid L}(1+1/p)$, $c_0=74712001/10^6$, $C_0=2^{68}3^{16}5^{16}7^4$. Its exact constant satisfies $c_0 C_0 J_*^2E(J_*)<2^{249}$. Since $E(D_*)<2$, $c_0 C_0 (J_*D_*)^2 E(J_*D_*)<2^{300}$. With $x=\log M_i\ge0$, the theorem and inverse projective height inequality imply
$$
 h(t_i)<8+2^{300}M_i^2(1+x)(53+x)<2^{320}M_i^{7/3}.                \tag{2}
$$
Indeed $\log(J_*D_*)<53$, $E(M_i)\le\sum_{d\mid M_i}1/d\le1+x$, and $(1+x)(53+x)\le53(1+x)^2\le53\cdot36e^{x/3}$. The same final bound holds for a fixed-contact slope.

On a noncontact list the factorized equations imply that the product of the weight with the corresponding tower function $z$, $z-1$, or $Z_o-1$ is a square, with $z,Z_o$ the inner and outer tower parameters. This follows by multiplying the two partial-product rows even before division; for a noncontact list its six-factor product is nonzero and forces its root nonzero. The cubics force both $z$ and $Z_o$ outside $\{0,1\}$. In the tower put $q=(z-a)^3/(z(z-1))$, $qZ_o=u_2^2$, $S_o=1+(Z_o-1)/(1+q)^2$, and $c=(Z_o-a)^3 S_o^2/(Z_o(Z_o-1))\ne0$. The correction rows rule out $q=-1$ since $Z_o\ne1$. At a prime of the third list, $v(Z_o-1)$ is odd, hence $v(S_o)\le0$, and $v(c)<0$ is odd. At a prime of the first or second list $v(q)<0$ is odd, so $v(Z_o)$ is odd. For $v(Z_o)>0$ we have $v(S_o)=0$. For $v(Z_o)<0$ the valuation $v(Z_o-1)-2v(1+q)$ is odd and $v(S_o)\le0$. This gives $v(c)<0$ odd in both cases, even when another list is at an exact contact and sets its own six-factor weight to zero. If $q=0$ the third-list argument is still valid. Hence the [ordinary comparison](../three_label_abscissa_20261206/README.md) applies to every prime of every $M_i$, regardless of overlaps. Specifically
$$
 M_i^4\mid\Delta=(t+1)^2-2nz(t+1)+z^2-1,\qquad
 M_i^2\mid I=|\operatorname{num}(\gamma-n)|.                          \tag{3}
$$
The local proof only uses a field-factor inverse when a prime is consumed; at such a prime the factor product is necessarily nonzero. If all $M_i=1$, equations (1) and (2) already bound $B$. This also handles a potentially vanishing unconsumed field product.

## The fixed exponent and the two discrepancies

Take $N=108$, $C=193^N$, $\mu=2N+1=217$. By [the scalar anchor and its finite reference exclusions](../three_label_abscissa_20261206/README.md), for every rational zero
$$
   P_N=193^{\lfloor\mu/4\rfloor+1}=193^{55}\mid z,\qquad
   z\ne0,\quad B\ge |z|\ge P_N>2^{410}.                             \tag{4}
$$
The input $X=0$ is integral. At $X\ne0$ put $Y=2401+105\cdot2^{20}X^2$, $r=Y(Y-1)(32Y+343)$, $g=1+2X(X-1)$, and $\gamma=1+579rg/32$. Let $M$ be the scalar contact radical outside $S\cup\{193,311,359\}$. This scalar radical is independent of the $M_i$; it retains 19 and 23 if active. In the [split height bound](../../papers/contact_heights/split_contact_specialization_20261206/README.md) substitute $X/7$ for the parameter, since $5145/7^2=105$. The resulting $Y$ is off the branch set. With the [three omitted primes charged back](../seventh_power_scalar_20261206/README.md) the bound is $h(Y)<2^{270}M(1+\log M)$. In fact $2h(X)\le h(Y)+19$ by the inverse affine map $X^2=(Y-2401)/(105\cdot2^{20})$; $h(g)\le2h(X)+\log5$, $h(r)\le3h(Y)+\log686$, and $h(\gamma)\le h(r)+h(g)+\log611$. Consequently
$$
                 h(\gamma)<2^{273}M(1+\log M).                        \tag{5}
$$
The anchor also gives $t/z\equiv1\bmod193$ before using a Pell equation. Thus $P_N\mid t$, and $P_N\mid\Delta=t(t+2)-2nz(t+1)+z^2$. Each $M_i$ omits 193. If $\Delta\ne0$, (3) strengthens to $M_i^4\le|\Delta|/P_N\le10B^3/P_N$. Equations (1) and (2) give
$$
 B^2<300\cdot2^{320}(10B^3/P_N)^{7/12}+5000,\qquad B^{1/4}P_N^{7/12}<2^{333}.
$$
Here $300\cdot 10^{7/12}<1200$ and $P_N^{7/12}/B^{7/4}\le1$. Since $B\ge P_N$, this would imply $P_N^{5/6}<2^{333}$, contrary to (4) and $5\cdot410>6\cdot333$.

We have $y^2-(n^2-1)z^2=1$ for $y=t+1-nz$, with $a_n=|n|\ge2$ by evenness and (4). The [local scalar and Pell calculation](../three_label_abscissa_20261206/README.md) gives $n\equiv1\pmod {193M}$ and $|z|=U_j(a_n)$, with $P_N M\mid j$; here $U_j(a_n)$ is the coefficient of $\sqrt{a_n^2-1}$ in $(a_n+\sqrt{a_n^2-1})^j$. In detail, at each odd $p\mid193M$ the scalar gives $p\mid z, t/z\equiv1\bmod p$; thus $y\equiv1\bmod p$ and $t/z-n=(n^2-1)z/(y+1)\equiv0$. In the binomial expansion the initial term has valuation $v_p(j)$; all later terms have larger valuation by $l>v_p(2l+1)$ for $p\ge5, l\ge1$. Hence $v_p(z)=v_p(j)$. We have $j\ge2$, $M\le a_n+1\le3a_n/2$, and $1+\log M\le4\log a_n$ since $1+\log(3/2)<3\log2$. The positive binomial terms imply $U_j(a_n)\ge a_n^{j-1}$. It follows that
$$
               \log B\ge(P_N/8) M(1+\log M).                         \tag{6}
$$
If $I\ne0$, then $I\le(1+B)e^{h(\gamma)}\le2B e^{h(\gamma)}$. Equations (1)–(3) imply $B^2<(300\cdot2^{320}+5000)(2B e^{h(\gamma)})^{7/6}$. Taking logarithms gives
$$
 \log B<335+2h(\gamma)\le(335+2^{274})M(1+\log M),
$$
contradicting (4) and (6). Therefore $\gamma=n\in\mathbb Z$. The [integrality-reflecting input map](../three_label_abscissa_20261206/README.md) forces $X\in\mathbb Z$, including at 193 where $v_{193}(\gamma)=1-8a<0$ for an input denominator of depth $a>0$.

The reverse implication uses the source's ordered integer witnesses and the three-list receiver. In either real embedding the sum of the three abscissas is at least $-3(3+\sqrt2)>-14$. Both $S_0$ and $S_0-S_1$ are convex combinations of these two real values, so consecutive shifts exceed $25$, greater than the list diameter $77/16$. At 7 the canonical $Q_m$ dominates $Q_z,Q_n$ in each slot, and its leading units are squares, as in the [two-slope preparation](../three_label_abscissa_20261206/README.md). For $S_0,S_0-S_1,2S_0-S_1$ the [three-difference residue calculation](../joint_contact_pole_20261206/three_lists.md) applies to these same leading terms. All three shifts have negative valuation on sufficiently deep Pell choices. The number of retained positions in each list is even, ensuring the same cross-list signs for six positions. The three-list preparation is available after fixing the points and before filling the ordinary pole. These choices require no numerical lower threshold on $N$ beyond the foregoing bounds.

For independently reproducible integer endpoint checks:

```python
from fractions import Fraction
from math import prod

G = (2, 3, 5, 7, 11, 13, 17, 19, 23, 37, 41, 2399)
D = (193, 311, 359)
J, H = prod(G), prod(D)
E = lambda primes: prod(Fraction(p+1, p) for p in primes)
c0 = Fraction(74712001, 10**6)
C0 = 2**68 * 3**16 * 5**16 * 7**4
assert J == 811898089212210 and J < 2**50 and H < 2**25
assert c0*C0*J**2*E(G) < 2**249 and E(D) < 2
assert 8 + 2**300 * 53 * 36 < 2**320
assert (300**12 * 10**7) < 1200**12
assert (1200 * 2**320 + 5000) < 2**333
assert (2*108+1)//4+1 == 55 and 193**55 > 2**410
assert 5*410 > 6*333 and 8*(335+2**274) < 2**410
```
