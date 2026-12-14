# A rank-one carrier with no sign discrepancy

**12 December 2026.** This variant of the centered carrier permits either parity of the center label. The elliptic arguments below include saturation, a packet with both orders odd, and the behavior at 2 and 7. The final discussion of a zero branch assumes the indicated comparison equations. A separate contact and height argument is required for a variable saving.

## 1. The curve and its group

Use \(K=\mathbf Q(\rho),\ \rho^2=2\) and
\[
 d=7-4\rho,\quad \Gamma=3d^2,\quad b=12-7\rho,
 \quad\theta=-1,\quad R=(\theta,\theta b).
\]
Here \(\operatorname{Nm}d=17\) and \(b^2=\Gamma-1=\theta-\Gamma/\theta\).
For the usual isogeny pair
\[
 E\colon y^2=x^3-\Gamma x,\qquad E_1\colon y^2=x^3+4\Gamma x,
 \qquad \phi(x,y)=(x-\Gamma/x,y(1+\Gamma/x^2)),\quad \psi=\widehat\phi,
\]
write \(R_1=\phi R\). The point \((0,0)\) is denoted by \(T\) and \(T_1\), respectively. We claim
\[
 E(K)=\mathbf ZR\oplus\{O,T\},\qquad E_1(K)=\mathbf ZR_1\oplus\{O,T_1\},
 \qquad \psi E_1(K)=2E(K),\qquad \phi E(K)=\mathbf ZR_1.
\]

For the standard two-isogeny descent use the class of x, assigning the linear coefficient to \((0,0)\) and 1 to O. The two image sizes multiply to \(4\cdot 2^{\mathrm{rank}\,E(K)}\), and the kernels are \(\psi E_1(K)\) and \(\phi E(K)\). The field has class number one by the Minkowski bound. Its units modulo squares are represented by \(1,-1,1+\rho,-1-\rho\), with all four real sign patterns. Indeed a unit \(1<u<1+\sqrt2\) has conjugate \(u'=\pm1/u\) and \((u-u')/(2\sqrt2)\) would be an integer strictly between zero and one.

The only finite primes where the abscissa may have odd order divide the linear coefficient, by comparing the two summands of the cubic. At the prime \((d)\) of norm 17, an odd order would have to be 1. Writing \(x=du\) would require the unit \(u\) to satisfy \(u^2=3\) for E, or \(u^2=-12\) for \(E_1\), in the residue field. Both are impossible. At \((\rho)\) the order of the linear coefficient is 0 or 4, again excluding any odd order.

On \(E_1\) the nonzero abscissae are totally positive. Since 3 stays prime, the resulting classes are 1 and 3, both attained via \(O,T_1\). On E the classes \(-1,-3\) occur via \(R,T\). They generate a group of order four. To show equality, multiply by 3 in the image as necessary so the representing point has abscissa of even order at 3. The value 3 in the image comes from \(R+T\). For a nonzero finite abscissa of even order at 3, the leading residue is square. For order at most zero this follows by dominance of \(x^3\), while positive even order is impossible by dominance of \(-\Gamma x\). In \(\mathbf F_9\), \(-1\) is a square and \(1+\rho\) is a nonsquare by its norm. Thus the remaining unit class is \(1\) or \(-1\). This proves the claimed image size four and gives rank one.

The group orders at \((7,\rho-3)\) and \((41,\rho-17)\) are respectively 8 and 34 by direct enumeration. Prime-to-residue-characteristic torsion injects there. Neither order is divisible by the other residue characteristic, so the torsion of E has order dividing 2 and is exactly \(\{O,T\}\). The image of R proves nontorsion and odd index. Hence, after adjusting an abstract free generator P by sign and T, \(R=[k]P\) with k positive odd.

## 2. Saturation

Work over \(L=K(\sqrt3)\) and set \(z=x/(\sqrt3 d)\). At each place over \((d)\), this coordinate of P has odd valuation since the abscissa class of P is \(-1\). The valuation has absolute value at least one, in the normalization giving order one to 17. Indeed \(L/K\) is unramified there. The product formula gives
\[
 h(z(P))\ge \tfrac12\log 17
\]
because the valuations of an element of K at this prime agree in all the extensions, and one may use either \(h(z)\) or \(h(1/z)\). At R the coordinate is \(-1/(\sqrt3 d)\). All absolute values of \(\sqrt3 d\) at the archimedean places exceed 1 and this element is integral, so \(h(z(R))=\tfrac12\log51\).

For any nontorsion point Q the duplication formula is
\[
 z(2Q)=\frac{(z^2+1)^2}{4z(z^2-1)},\qquad z=z(Q).
\]
The two homogeneous evaluations have maximum absolute value between \(\max(1,|z|)^4\) and \(4\max(1,|z|)^4\) at the real places and have no common reduction zero at odd places. At a dyadic place with \(v(2)=1\), only units can give a loss. For a unit the minimum of \(2v(z^2+1)\) and \(2+v(z^2-1)\) is at most 3. Thus
\[
 -3\log2\le h(z(2Q))-4h(z(Q))\le 2\log2.
\]
Iterating and taking the canonical limit gives
\[
 h(z(Q))-\log 2\le 2\widehat h(Q)\le h(z(Q))+\tfrac23\log2.
\]
In particular
\[
 2\widehat h(R)\le\tfrac12\log51+\tfrac23\log2
 <9(\tfrac12\log17-\log2)\le 18\widehat h(P).
\]
The strict inequality follows from \(51^3 2^{58}<17^{27}\). Hence \(k^2<9\), so \(k=1\). The descent kernels now give the remaining claims from §1, since \(2E(K)\subset\psi E_1(K)\) has index four and \(T_1\notin\phi E(K)\) represents the nontrivial coset there.

## 3. The two real places and the common 2-adic scalar

The two conjugate curves over K are quadratic twists of each other by \(d'/d=17/d^2\), where \(d'=7+4\rho\). Their real isomorphism uses the positive scale \(\sqrt{17}/d\). The scale changes sign under the element of \(\operatorname{Gal}(K(\sqrt{17})/K)\) different from the identity. Thus an integer relation between the two conjugate points on a common real curve gives a relation with one of its signs reversed, forcing both coefficients zero by nontorsion. On \(E_1\) each real locus is connected since \(x^3+4\Gamma x\) has one real root. Consequently the two normalized real elliptic logarithms of \(R_1\) and 1 are linearly independent over \(\mathbf Q\), giving density on the two real circles in every arithmetic progression. The conjugate curves have no isogeny over K. In fact over the algebraic closure their homomorphisms are generated by this isomorphism as a module over \(\mathbf Z[i]\), and the sign reversal can be taken to fix i. This also proves simplicity of their restriction of scalars over \(\mathbf Q\).

The simultaneous dyadic torsion representation on E and its conjugate over \(K(i)\) has abelian image by complex multiplication. It contains the common scalar \([-7]\). Indeed 7 splits in K, the equations of both reductions are odd cubics, and the summands in the character count cancel under \(x\mapsto-x\) since \(-1\) is a nonsquare. Thus trace is zero at both slots and the square of a Frobenius at 7, which fixes \(K(i)\), acts as \([-7]\). This gives the same central element argument for nontrivial Kummer translation as the usual scalar \([-3]\). In detail, suppose the tower of division points of R were rational over the simultaneous torsion field. A compatible system would define a continuous cocycle on the abelian torsion group with values in \(T_2 E\). Commuting any element with the common scalar shows that multiplication by 8 kills its cohomology class. It follows at every finite level that \([8]R\) is divisible by the corresponding 2-power over \(K(i)\), contradicting finite generation. The same holds for the conjugate. On the subgroup fixing all torsion the translation maps are additive, so each remains nonzero after any further finite field extension. A union of two proper subgroups cannot cover a group, giving one element with both translations nonzero. Taking a sufficiently high finite torsion level where both translations are nonzero and the indicated Frobenius class then gives split primes with both reduced orders divisible by four. More explicitly, choose the level two powers higher than the level detecting both translations. If \([2]R\) still has nontrivial translation there, it is not divisible by that power over the residue field, so the 2-primary order of R is at least four. The same argument applies in the second slot.

## 4. A packet with both orders odd

Use [Sun v5 Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10) in exactly its stated Gaussian rays, with
\[
 p_0=5527441=1065^2+2096^2,\qquad \pi_0=1065+2096i.
\]
The generator \(\pi_0\) is 9 modulo 16 and \(1+3i\) modulo 7. Here \((3/p_0)=1\), \((17/p_0)=-1\). Thus \(\Gamma\) is square in both slots, and the square roots \(\sqrt3 d\) have opposite quadratic characters, by their product \(3\cdot17\). The two orders are \(\operatorname{Nm}(1\pm\pi_0)\). In general, at a prime in this ray at \(16\cdot7\cdot3\cdot17\), both characters persist. The two curves in the two slots are one copy each of \(y^2=x^3-x\) and its nonsquare quadratic twist over the residue field. The familiar Gaussian order formula therefore gives \(\operatorname{Nm}(1\pm\pi)\). One can also see the orientation directly. The trace is twice one coordinate of \(\pi\) up to sign by complex multiplication, and the order is divisible by four by the full two-torsion. Since \(p\equiv1\pmod4\), this forces the odd coordinate, the real one.

At \(p_0\) the orders are 5529572 and 5525312 with odd parts 1382393 and 86333. Both are prime to \(3,7,17\). At the roots 1851312 and 3676129 of 2 the reductions of R are killed respectively by 86333 and 1382393, by direct multiplication. Thus R is divisible by 64 at each slot.

Take the fixed Galois field generated by K, the splitting fields of the [64] preimages of R and its conjugate on the two curves, and the Gaussian ray field of modulus \(16\cdot7\cdot3\cdot17\). Everything is unramified outside \(2,3,7,17\), by good reduction and étaleness away from those primes. Use the conjugacy class of the Frobenius at \(p_0\). Fixing a preimage on each curve is invariant under conjugacy, including the possible exchange of curves. All primes in this class have this simultaneous divisibility. The dyadic parts of the two order norms are 4 and 64, so the odd parts annihilate R.

For any further finite odd order-avoidance support, enlarge the Gaussian ray modulus by the squarefree product of the other odd primes to avoid and all remaining needed small primes. At each new prime prescribe the residue i, making both order norms equal to 2 there. These prescriptions extend the class just chosen. Indeed, the new ray kernel over the old ray field is the product of the local unit groups, by the ray exact sequence since the old level distinguishes all Gaussian units. The inertia groups over the new primes generate all these factors, so the new ray field intersects the fixed Galois field in the old ray field. Take the class of one such extension at each packet position. For a conductor multiple of the abelian subfield supported on the modulus, choose a unit residue inducing the class's restriction by cyclotomic surjectivity. This residue and square parameter zero give the required positive local densities. Prescribed fixed divisibility of the square parameter is first absorbed into all shifts by the corresponding square dilation.

Sun's proposition now gives arbitrarily large prime packets with the indicated conditions and pairwise coprime odd parts across all group orders, even the two over a single prime. The original size argument is unchanged. For even W the selected index expression \(Wh+(W-1)/2\) is interpreted modulo the relevant odd modulus, where 2 is invertible. No equality to that half-integer over \(\mathbf Z\) is required.

## 5. The moving signs

Use the signed-root formulas for the centered carrier, with \(d^2\) in the curve coefficient replaced throughout by \(\Gamma\), and with the new \(\theta,b,R,R_1\). In particular
\[
 S=y/x,\quad q=x-4\Gamma/x,\quad
 F_0=(q-2bS)/(S^2-4\theta),\quad
 F_-=-(q+2bS)/(S^2-4\theta),\quad Z_0=1/(S^2-4\theta)
\]
on \(E_1\). All the rational identities use only \(b^2=\theta-\Gamma/\theta\), the curve equations and the isogenies. For clarity the two special sign checks are as follows. At \(R_1=(242-168\rho,-5280+3724\rho)\) one has
\[
 F_0(R_1)=(138721-51240\rho)/71571,\qquad F_-(R_1)=1.
\]
The intercept \(B_0\) of the chord through \([3]R,-R\) satisfies
\[
 \frac{B_0}{\theta F_0(R_1)}=(-144+77\rho)/23=S(R_1)/2.
\]
These determine the signs in the translation and chord identities respectively. In the moving equations
\[
 \theta(u^2+v^2)+w^2=\ell_m^2,\quad
 z=\theta uv+\ell_m w,\quad z^2=w^4-\Gamma\kappa^4
\]
with \(\kappa\ne0\), the case \(w=0\) would give a square root of \(-\Gamma\). If one of u and v is zero, the equations yield a square root of \(-\Gamma/\theta=\Gamma\). Neither is possible in K. The nonzero cubic roots yield the two classes \(-1,-1\) and the trivial class on E. By §1 these give the labels \([2i+1]R,[2j+1]R,[2(i-j)]R\) without any torsion translation. The signed functions distinguish the two possible lifts on \(E_1\) as before.

For the centered rows use \(a=W^2,\ D(D-a)=\Gamma E_c^2,\ E_c=\lambda^2\) and retain
\[
 \theta s^2=L(L+a),\qquad \theta t^2=L(L+2D)+aD.
\]
For \(W\lambda\ne0\) the center point
\(C=(D/\lambda^2,DW/\lambda^3)=[m]R+\tau\)
is nontorsion and \(\tau\in\{O,T\}\). The same chord calculation gives
\[
 U-V=\phi C=[m]R_1,\qquad i-j=m,\qquad \tau_U=\tau_V .
\]
Thus every nondegenerate tuple has the same torsion sign in both its local index comparisons. No parity or extra torsion test is needed to deduce this equality.

## 6. The four source functions

For \(m=2h+e\), \(e=0,1\), put \(H_c=[h]R_1\) and
\[
 U_0=S(H_c)/2,\qquad U_1=F_0(H_c).
\]
Only \(U_e\) will be used. For \(m\ne0\), these choices give \(x([m]R)=(-1)^e U_e^2\) with \(U_e\) finite and nonzero. Translation by T replaces the abscissa x by \(-\Gamma/x\). Hence
\[
 t(C)=
 \begin{cases}
 \operatorname{Nm}(S(C)/U_e)&\tau=O,\\
 \operatorname{Nm}(S(C)U_e)/51&\tau=T
 \end{cases}
 \qquad\Longrightarrow\qquad
 t(C)^2=\operatorname{Nm}(1-\Gamma/x(C)^2).
\]
In particular \(Q=\operatorname{Nm}D=W^4/t(C)^2\) is always a rational square. The divisor in each slot is the pullback of
\[
 (\sqrt\Gamma,0)+(-\sqrt\Gamma,0)-2(T)
\]
by the isogeny followed by translation \(H_c\mapsto C\). This follows by squaring and using the divisor of \(1-\Gamma/x^2\), a unit at O. Thus the four possible source functions on the restriction of scalars have the same pattern of simple zeros and double poles as the centered source. For every inert prime except 3 and 17 the order of t is even, by the norm expressions.

For completeness the valuations at 7 and 2, using rational normalizations, are
\[
 v_7 t=
 \begin{cases}
 -6-4v_7(m)&m\equiv4\bmod8,\ \tau=O,\ \text{or }m\equiv0\bmod8,\ \tau=T,\\
 0&\text{otherwise},
 \end{cases}
\]
\[
 \begin{array}{c|cc}
     &\tau=O&\tau=T\\\hline
   m\ \mathrm{odd} &1&1\\
   m\equiv2\bmod4&-2&0\\
   4\mid m&0&-6-4v_2(m/4)
 \end{array}
 \qquad\text{for }v_2 t.
\]

At both primes over 7, the coefficient \(\Gamma\) reduces to a nonsquare. Each reduced group has order eight, and \([4]R=T\) in each, by direct addition. The formal depths of \([8]R\) are respectively 1 and 2, with slots ordered by \(\rho=3,-3\bmod7\). Thus unless the center reduces to T the function \(1-\Gamma/x(C)^2\) is a unit. When the center reduces to T, the formal logarithm of \(C+T\) in each slot is \(m/8\) times that of \([8]R\), since 8 is a unit. At depth j this gives \(v_7(x(C))=2j\), proving the formula. The depths for \([4]R_1\) are also 1 and 2 by the degree-two isogeny and its dual. Since b is a unit at both 7-adic slots, the first two Taylor coefficients of the traces in the usual preparation at 7 suffice to bound their vanishing order at two.

At the dyadic prime normalize \(v(\rho)=1\). Direct duplication gives \(v(x([2]R))=2\) and \(v(-x/y)([4]R)=3\), where the latter is the depth in the formal group. Therefore every multiple \([m]R\) with \(4\mid m\ne0\) has depth \(3+2v_2(m/4)\). For \(m\equiv2\bmod4\), writing \(m=2u\) with u odd, the point \([2]R+T\) is formal of depth one by the abscissa transformation. Multiplication by odd u preserves that depth, so \(v(x([m]R))=2\). Translation by T negates the abscissa order. For odd m the double has abscissa order 2, which excludes nonunit abscissa at \([m]R\) by the duplication formula. For a unit x, \(v(x^2-\Gamma)\) is even since \((x^2-\Gamma)/x=S(C)^2\). In fact this order is 2. A unit written \(a+b'\rho\) with \(a\in\mathbf Z_2^\times\) and \(b'\in\mathbf Z_2\) has square congruent to \(1+2(b')^2+2ab'\rho\bmod4\), while \(\Gamma\equiv3\bmod4\). Thus the order is either 2 or 3 before imposing evenness. Taking the norm of \(1-\Gamma/x^2\) proves the table.

## 7. A compatible degeneration at input zero

The following preliminary observation concerns only a degenerate fiber. The nonzero local corrections for this choice fail at some character primes. The [transfer theorem](transfer.md) uses the linear term in W from [Locks](gamma_minus_locks_20261212.md), including in its zero witness.

This observation is conditional on the later contact admitting a rational choice with all required denominators nonzero when \(D=a=0\). Put \(W=X\). At \(W=0\) the equation \(D^2=\Gamma\lambda^4\) forces \(\lambda=D=0\). Conversely, at \(\lambda=0\), one has \(D=0\) or \(D=a\), and the unchanged signed-root rows force all four comparison signals to vanish. For the reference rows this uses \(\theta=-1\) nonsquare. For the moving rows one gets \(\theta t^2=L^2\) or \((L+a)^2\) and then \(s=0\).

Use the two comparison rows
\[
 MR_g=J^2+\Phi,\qquad NV_g=K_c^2+\eta\Phi+\nu a,
 \qquad \nu\ne0.
\]
When \(\lambda=0\) these force \(a=0\) identically. To admit zero, choose the additive constant in \(\Phi\) so it vanishes at the indicated rational contact. The two comparison outputs can be zero, giving zero matrix outputs in the usual five-variable matrix, and the remaining terminal height is a square. The modification \(\nu a\) is integral at ordinary comparison primes with W integral and also after division by \(W^4\) for W polar. It therefore preserves a negative odd dominant marker at all those places. Further fixed-prime estimates depend on the chosen contact.

The finite checks are in [the checker](gamma_minus_deck_check_20261212.py) with [its output](gamma_minus_deck_check_20261212.txt).
