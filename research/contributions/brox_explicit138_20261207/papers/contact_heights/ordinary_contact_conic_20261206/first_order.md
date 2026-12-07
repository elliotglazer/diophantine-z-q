# A first-order comparison gate on the norm-31 curve

Let $K=\mathbf Q(\sqrt2)$ and use the [norm-31 elliptic curve and generator](../../elliptic_divisibility/norm31_carrier_20261206/README.md), with $E(K)=\mathbf ZP\oplus E[2]$. Write $\nu(D)$ for the integral coefficient of $P$ in a point $D$. Let $H,U_i,V_i$ be finite points for $1\le i\le4$ and put $h=\nu(H)$, $u_i=\nu(U_i)$, $v_i=\nu(V_i)$ and $L_i=u_i-v_i$. Use $f(D)=1/x(D)$ and $z(D)=-x(D)/y(D)$. Work on the chart where $H-P$ is finite and all displayed rational functions are defined, with $z(H)$ and $z(H-P)$ nonzero. These are required source guards.

## Local recovery of all four integer labels

Use the following tests with values in $K$. A bar denotes its nontrivial automorphism. Set
$$
 A_i=z(U_i)/z(H),\qquad A_i'=\overline{z(V_i)/z(H-P)}.
$$
Test $f(H),\overline{f(H-P)}$, and for each $i$ test $f(U_i),\overline{f(V_i)},A_i-A_i'$. Finally test $\beta-A_1$ and
$$
   \Delta(A_2,A_3,A_4)
    =A_4^2-(A_2+1)(A_2-1)A_4 A_3 +(A_2-1)^2A_3^2-1 ,
$$
where $\beta\in\mathbf Q$ is the input comparison. A successful slot means that every test has positive valuation in that slot.

At a successful slot over a good odd unramified prime $p$, $H,U_i$ are formal there and $H-P,V_i$ are formal in the conjugate slot. A finite formal point is nontorsion here. Indeed the only rational torsion has order two, and reduction is injective on that torsion. The formal logarithm satisfies $\log_E(z)/z\equiv1\pmod p$ on these formal points. For example the integral invariant differential gives a power series with coefficient of $z^j$ integral after multiplication by $j$, and $j-1-v_p(j)\ge1$ for $j\ge2$ at odd $p$. The exact formal logarithm ratios are $u_i/h$ and $v_i/(h-1)$, because the point relations after clearing the indices differ by two-torsion, which doubles to zero. Consequently
$$
 hA_i\equiv u_i\pmod p,\qquad (h-1)A_i'\equiv v_i\pmod p .
$$
These congruences hold even before integrality of the individual ratios is established, since each left side is its integral label times a unit congruent to one. At least one of $h,h-1$ is a unit. The positive depth of $A_i-A_i'$ therefore makes both ratios integral. Subtracting the two congruences gives $A_i\equiv L_i\pmod p$. Thus $p$ divides the numerator of any nonzero $\beta-L_1$ and the integer $\Delta(L_2,L_3,L_4)$ when nonzero. This proves first-power divisibility separately at every successful prime. If the two slots coincide, the same formal tests imply that $P$ reduces to the identity there, which is impossible away from fixed exceptions.

## A native pole selects a common successful slot

For one slope $t$ use the [four-list normalized weight](implementation.md), denoted by $R$, and $q=1/R-1$. Away from a fixed set, an odd contact at any labelled position has $v_p(R)=\mu>0$ odd. Let the entire list of tests above be $e_1,\ldots,e_s$. Form the field product and rational pole
$$
 W=\prod_{j=1}^s(1+qe_j^2),\qquad
 \Theta=\operatorname{Tr}_{K/\mathbf Q}(1/W),\qquad
 b=7(16/65)^2R/\Theta^2 .
$$
Guard $W,\Theta,R$ and the slope denominators. Require the [BB-native pole equations](../../quartic/bb_native_quartics_20261124.tex) for $b$. Their elementary necessary condition excludes a negative odd valuation. Include the primes of $2\cdot5\cdot7\cdot13\cdot31$ and all other fixed chart and contact exceptions.

At an active prime $v_p(q)=-\mu$. In either slot the valuations of $1$ and $qe_j^2$ have opposite parity unless $e_j=0$, in which case the factor is one. Every factor has nonpositive valuation. A failed test $v(e_j)\le0$ makes $v(1/W)\ge\mu$ in that slot. If both slots fail, including the inert slot counted twice, then $v_p(\Theta)\ge\mu$ and $v_p(b)\le-\mu$ is odd. Thus one slot succeeds for the full list. The union of the labelled primes for this slope is squarefree, so its product divides each nonzero discrepancy just exhibited. There is no factor $L_2$ in this divisibility.

### A binary tree for the sixteen tests

The list has exactly sixteen entries. Pair them in four successive levels using $D_q(f,g)=f^2+qg^2$, and call the resulting single field element $E$. One may use $W=1+qE^2$ in the same pole. At an active prime the two terms of $D_q$ have opposite valuation parity when both are nonzero. A failed leaf has nonpositive valuation, so the minimum at every ancestor is nonpositive. This includes a zero sibling, with its valuation interpreted as infinity. Consequently two failed slots imply the same contradiction for $b$. For canonical simple contacts, two children with positive depth give a parent with positive depth, so the full tree has positive depth in the designated slot. At the fixed and real places its inputs remain bounded as $q$ tends to zero. This variant removes the product of sixteen separate field factors. A quadratic chart must still represent multiplication by the variable $q$ at the internal nodes.

## Ordered realization for prescribed integer labels

Fix nonzero integer labels $L_i$ with $\beta=L_1$ and $\Delta(L_2,L_3,L_4)=0$, and use $Q_i=[L_i]P$ as the differences. The shifts for the ordinary comparisons are fixed by these differences before choosing primes. The assertions below apply to the finite-place progressions and real open conditions in which one may still choose the reference, as in the [ordered scalar preparation](../../../computation/seventh_power_scalar_20261206/README.md). Any earlier constraints on a new carrier must separately supply such a compatible progression. Choose a reference value in the available progression avoiding the finitely many zeros and poles in the charts for $H,H-P,[L_i]H,[L_i](H-P)$. This is possible in a nonconstant cyclic progression subject to open conditions. Shrink at the fixed places, particularly 2 and 7, and at the real embeddings to bound all tests there. Keep the component and finite congruence conditions in the fixed progression. For multiple slopes require pairwise distinct selected positions in the common prime-supplier parameter.

Use the [norm-31 supplier and ordered CRT](../../elliptic_divisibility/norm31_carrier_20261206/prime_supplier.md). In a selected prime's designated slot $H=[h]P$ is formal, and in the opposite slot $H-P$ is formal. The supplier makes the required reference residue classes compatible with the earlier progression when its stated divisibility conditions hold. Take $U_i=[L_i]H$, $V_i=[L_i](H-P)$. Their ratios, where consumed, equal $L_i$ modulo the selected prime by the same formal logarithm calculation. Thus every test has positive depth in the designated slot. At these canonical primes $\mu=1$. Every factor of $W$ at that slot is one modulo $p$. At the other slot $1/W$ is either one or zero modulo $p$, again by parity. The trace is a unit, so $v_p(b)=1$.

The normalized weight has $R\to1$ and $q\to0$ at the fixed places and at real infinity in the prepared slopes. The uniform bounds on the tests therefore give $\Theta\to2$. In particular $b$ is positive and less than one at the real place. At 2 it has valuation six and squareclass seven. At 7 it has valuation one. Away from the designated primes and 7, the canonical weight has even valuation because its numerator is a product of distinct designated primes times a rational square and its midpoint denominator is an even power. This also covers primes dividing 65, which occur to even order in the fixed square multiplier. Hence the reduced denominator of $b$ is a square. The cited BB-native realization gives the ordinary pole witnesses. The same procedure works for each slope, and its separate common conic is soluble by the preparation in the four-list construction.

The height bound $h(t)\ll M^{1/4}\log(2M)$ now applies to each such slope. As $|\Delta|\ll B_0^4$ for $B_0=\max(1,|L_i|:1\le i\le4)$, a nonzero Lucas discrepancy gives $h(t)\ll B_0\log(2B_0)$. The [full quadratic compilation](../../../computation/norm31_first_order_20261206/README.md) uses this binary tree twice. With both final pole guards the two tests cost 140 rational coordinates.

The [complete point-based source](complete_source.md) supplies the scalar, integer labels, and aggregate in guarded affine coordinates. The [physical local fixture](check_first_order.py) checks the signed comparisons and both native-pole valuations at an actual selected prime.
