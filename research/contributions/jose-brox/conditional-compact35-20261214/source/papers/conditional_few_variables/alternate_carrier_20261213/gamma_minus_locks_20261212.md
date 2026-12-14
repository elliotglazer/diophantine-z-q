# Fixed primes and the input-zero branch for the alternate carrier

12 December 2026. Use [the rank-one deck](gamma_minus_deck_20261212.md) with
\[
 K=\mathbf Q(\rho),\quad d=7-4\rho,\quad \Gamma=3d^2,\quad
 b=12-7\rho,\quad R=(-1,-b),\quad T=(0,0),\quad W=X.
\]
Here T always denotes the torsion point. Write \(T_g\) for the matrix coordinate. The proof below applies to the centered contact and five-variable matrix, including the variant with first terminal factor equal to 1 where explicitly indicated. It does not assert a global height theorem for a changed contact.

## 1. The hypotheses on an auxiliary prime

At a good odd prime q suppose the reduction of R has even order and the unique order-two point in its cyclic subgroup is T, in both slots if q splits. Suppose \(W\lambda\ne0\). For every nonzero m and either \(\tau\in\{O,T\}\), the point
\(C=[m]R+\tau\)
can reduce to O or T, but never to the other points of order two. Thus
\[
                        v_q(S(C))\le0
\]
at each place since \(S=y/x\) has only the other order-two points as zeros. Every odd multiple of R is nonformal, so all unscaled signed reference and moving roots have nonnegative order. Put \(w=v_q(W)\) and
\[
                         h=\min(w,2w).
\]
The centered scales are \(\lambda=W/S(C)\) and \(W\lambda\), so all four projections \(J,K_c,M,N\) have order at least h when their coefficients are integral, including the term \(\lambda\) in N.

Use the five-variable matrix and the two comparisons
\[
 \begin{split}
 BT_g&=\gamma^2 A^2,\qquad
 A G+B Y=R_g^2,\qquad T_g G+A Y=V_g^2,\\
 M R_g&=J^2+\Phi,\qquad N V_g=K_c^2+\eta\Phi+\mu W,\\
 \Phi&=\mu A(B+T_g)+\mu^3 W^4+C_0 .
 \end{split}
\]
Here \(W^4\) denotes the quadratic expression \(a^2\) in the centered chart. Assume
\[
 v_q\mu=-1,\qquad v_q C_0\ge-2,\qquad
 v_q\gamma=0,\qquad v_q\eta\ge0 .
\]
There is no character condition on either \(\eta\) or \(C_0\).

For \(A B\ne0\), suppose \(s=v_q(A),\ e=v_q(B)-s\) with e odd. The ordinary seven-witness terminal implies even or infinite order of
\(\mathscr H=(1-\gamma)^2 A^2-2R_gV_g+G Y\).
The inverse matrix then gives
\[
     v_q(R_g),v_q(V_g)>L=s-|e|/4 .
\]
Indeed if at least one output is nonzero, the order of the product \(GY\) is the odd integer
\[
 \min(4v_q(R_g)-e,4v_q(V_g)+e)+2s-2v_q(A^2-\gamma^2 A^2).
\]
For \(m_0=\min(v_q(R_g)-s-e/4,v_q(V_g)-s+e/4)<0\)
it would be at most \(2s+4m_0<\min(2s,v_q(R_g)+v_q(V_g))\), impossible. Equality to zero for \(m_0\) is excluded by odd e, proving both bounds. Both comparison left sides have order strictly greater than \(h+L\).

The order of the contact summand \(\mu A(B+T_g)\) is
\[
                      t=2s-|e|-1=2L-|e|/2-1 .
\]
It is even. If \(w<0\), the order of \(\mu^3W^4\) is the odd integer \(2h-3\le-7\). The first comparison right side therefore has order
\[
      \min(t,2h-3)<2\min(h,L)\le h+L,
\]
contradicting the first bound. If \(w\ge0\) and \(L\le-1\), then \(t\le-4\) is strictly minimal in that same row and below \(h+L\). In the remaining case \(h=w\ge0,\ L>-1\), subtract \(\eta\) times the first row from the second. Its right side is
\[
                    K_c^2-\eta J^2+\mu W
\]
of exact order \(w-1<\min(2h,h+L)\), again impossible. Thus \(v_q(AB)\) is even. The proof uses the difference of the two rows exactly in the case where the contact and the additive correction might cancel.

## 2. Simultaneous control at split primes

Given any fixed finite Galois extension \(L/\mathbf Q\), enlarge it to contain \(K(i)\). There is a positive-density Chebotarev set of primes q splitting completely in L satisfying §1. In fact both orders can also be required divisible by four. This proof sharpens the nonzero-translation argument in §3 of the deck note.

Use the absolute Galois group \(G_0\) of \(K(i)\), the simultaneous 2-power torsion field \(L_\infty\) of E and its conjugate, and compatible division points of R and its conjugate. Write
\[
 c:G_0\longrightarrow T_2 E\oplus T_2 \bar E,\qquad
 c_j(g)=gP_j-P_j,\qquad [2^j]P_j=(R,\bar R),
\]
for the resulting continuous cocycle, using both slots in \(P_j\). Its restriction to the subgroup fixing \(L_\infty\) is a homomorphism nonzero on each projection. Indeed if one projection vanished the corresponding cocycle would descend to \(\operatorname{Gal}(L_\infty/K(i))\), which contains the simultaneous central scalar \([-7]\) from Frobenius squared at 7. The cocycle identity in the two orders implies that multiplication by 8 kills its cohomology class. This would give points dividing \([8]R\) to all 2-power levels over \(K(i)\), contrary to finite generation.

The image of the subgroup fixing \(L_\infty L\) is closed and is a \(\mathbf Z_2\)-module. Both projections remain nonzero by finite index and torsion-freeness. Its \(\mathbf Q_2\)-span is stable under \(G_0\), by normality and the cocycle identity. The two rational Tate modules are irreducible and nonisomorphic as representations of \(G_0\). At a prime over 41, which splits completely in \(K(i)\), the two group orders are 34 and 50. The traces are 8 and \(-8\), and both characteristic polynomials have discriminant \(-100\), nonsquare in \(\mathbf Q_2\). This proves irreducibility by the absence of an invariant line and distinguishes the modules. A stable subspace projecting onto both must therefore equal the full sum. Otherwise the projection onto the first summand has zero kernel by irreducibility of the second, giving an isomorphism between them. The translation image thus contains \(2^r(T_2 E\oplus T_2\bar E)\) for some fixed r.

Take an element \(g\in G_0\) lifting the simultaneous scalar \([-7]\) and replace it by a sufficiently large positive power so it fixes L and the two division points at level r. Choose the exponent also divisible by a sufficiently high power of 2 that its new common scalar a has
\[
                           j=v_2(a-1)\ge r+2.
\]
This valuation is finite since \(a=(-7)^k\ne1\) for positive k. Then \(c(g)\) is divisible by \(2^r\). Multiplying g on the left by an element fixing \(L_\infty L\), arrange that its two translation components are \(2^r e_1,2^r e_2\), where each \(e_i\) is a lift of the point T in the corresponding Tate module. Keep its conjugacy class on the finite Galois extension generated by L, the two full torsion groups of level \(j+1\), and both preimage sets of level j. Exchange of the two slots preserves all the conditions.

At each good prime of this Chebotarev class the rational 2-primary subgroup in either reduction is precisely the full group of level j. Indeed Frobenius acts as a on the level \(j+1\), fixing exactly the subgroup of level j, and no point of greater order can be rational. To identify the Kummer class, split the reduction of R into its rational odd and 2-primary components. The odd component has a rational \([2^j]\)-preimage. The map from the rational 2-primary component to the translation on \([2^j]\)-preimages is an isomorphism onto the level-j group, by injectivity and equal cardinalities. Its kernel would consist of rational elements divisible by \(2^j\), impossible except zero. On the subgroup of order dividing two this map is the identity, since a preimage there has order dividing \(2^{j+1}\) and \((a-1)/2^j\) is odd. The prescribed translation has order \(2^{j-r}\) and its last nonzero double is T. The same holds for the 2-primary part of R, which proves §1.

The smooth Gaussian order estimate applies without change. At these q the order in each slot is \(\operatorname{Nm}(\pi-\zeta)\) for a Gaussian prime generator and \(\zeta\in\{1,-1,i,-i\}\), since the equation still has j-invariant 1728. Equivalently one may include \(\sqrt3\) in L so that \(\Gamma\) reduces to a square. Thus one may choose finitely many such q with \(2^{|\mathcal Q|}>4M\), where M is the least common multiple of all the reduced orders.

## 3. Leading units over the pole at T

For a slot with center not reducing to T, the function
\[
                             g(C)=1-\Gamma/x(C)^2
\]
has unit value determined modulo q by the reduction of C, taking value 1 at O. At a slot reducing to T, let z be the formal parameter of \(C+T\). Translation by T and the formal expansion at O give
\[
                   g(C)=1-x(C+T)^2/\Gamma
                         \sim -z^{-4}/\Gamma .
\]
Here the quotient by the last term is a unit with residue 1. The order is divisible by four and the leading unit is determined by the reduction point up to fourth powers.

Since \(t(C)^2=\operatorname{Nm}g(C)\), the order of t is even. At a split q as above form the product of the two specified leading units, using \(-1/\Gamma\) at a T slot. This product always has a square root modulo q for reduction data arising from a nonzero m. The character of either such square root is the character of the actual leading unit of t. Indeed the omitted factors are fourth powers and \(-1\) is square. Thus that character depends only on \(m\bmod M,\tau\), even when a slot specializes to a pole. Every residue of m may be represented by a nonzero integer. There are at most \(2M\) character vectors over the split set. Consequently the choice of a missing sign vector in the fixed-curve argument applies unchanged whenever \(v_q(\ell)=0\), \(F=W^2/(\ell t)\) and odd primary parity is forced by §1. This uses even \(v_q F\) and makes no unit assumption on t.

## 4. A Chebotarev choice of the large inert prime

Use the prime 307 to prescribe a class. It is 3 modulo 8, inert in K, and \((17/307)=1\). Direct calculation over \(\mathbf F_{307^2}\) gives
\[
                              [77]R=T .
\]
For a general inert prime \(p\equiv3\bmod8\) with \((17/p)=1\), the element d is square over \(\mathbf F_{p^2}\) by its norm. A square root of 3 there is also square, since the 2-part of \(p^2-1\) is at least eight and \(p-1\) has 2-part two. Thus \(\Gamma=3d^2\) is a fourth power. The curve is isomorphic there to \(y^2=x^3-x\), whose trace over \(\mathbf F_p\) is zero by pairing x with \(-x\). Its Frobenius squared is \([-p]\). Therefore the group over \(\mathbf F_{p^2}\) is the full \((p+1)\)-torsion and its 2-primary exponent is four.

Form the finite Galois compositum of \(K,\mathbf Q(\zeta_8),\mathbf Q(\sqrt{17})\) and the splitting fields of the \([4]\)-preimages of \(R-T\) and its conjugate on the two curves. It is unramified outside \(2,3,17\). Use for \(\Lambda\) the class of 307. The square of its Frobenius fixes a point over each of those two sections since \([77]R=T\) in both slots at 307, so \(R-T\) there has odd order. The finite étale criterion gives the same divisibility by four over \(\mathbf F_{\Lambda^2}\). Thus the reduction of R has 2-primary component T. The hypotheses of §1 hold, and t has even order, equal to zero unless C reduces to T, in which case it is at most \(-4\). This last assertion follows by taking the norm of the formula in §3 over the unramified quadratic extension.

Any nonzero residue conditions at the finitely many split primes of §2 can be imposed as well. Choose those primes away from \(2,3,17\). The cyclotomic field of their product has trivial intersection with the displayed compositum by disjoint ramification and the absence of nontrivial everywhere unramified extensions of \(\mathbf Q\). This gives a positive-density Chebotarev set, sufficient in place of a reduced progression for any sieve removing \(o(D/\log D)\) primes in \([D,2D]\).

For the height argument with \(\ell=\Lambda\), a nonunit t at \(\Lambda\) causes no loss. The source has odd order there and \(h(F)\ge\log\Lambda\). The simple positive t primes are disjoint from \(\Lambda\). When \(v_\Lambda t<0\), one has \(h(\Lambda t)\le h(t)\) by at least one logarithmic unit of cancellation. Thus the product-height inequality for \(W^2=F\Lambda t\) uses the simple positive t primes alone in this case to give \(h(W)\le h(F)+\epsilon S+O(1)\), where S is the zero-divisor height. If \(S\ll\delta\log\Lambda\) with small \(\delta\), the nonunit case is impossible by \(h(t)\ge4\log\Lambda\), so the small-label sieve is unchanged.

## 5. Coefficients and a single zero contact

Use the following example to keep all additional coefficient supports fixed apart from \(\Lambda\). Write \(A_c\) for the contact abscissa, reserving A for whichever first terminal factor is used. Put
\[
 A_c P=(\ell^2-Q)/4,\qquad Q=\operatorname{Nm}D,\qquad
 N_i=\alpha_i A_c+P/\alpha_i+\ell,\qquad
 B N_3=\kappa_B N_1N_2.
\]
Take distinct positive rational \(\alpha_i\), for instance \((1,3,7)\), and set
\[
 \ell=\Lambda,\quad Q_*=\prod_{q\in\mathcal Q}q,\quad
 \chi=Q_*/\Lambda,\quad \kappa_B=\chi\alpha_3/(\alpha_1\alpha_2),
 \qquad \mu=(\Lambda Q_*)^{-1},\quad \eta=2 .
\]
Fix a positive rational \(\gamma<1/100\) with \(v_7(\gamma)\ge10\) before the auxiliary primes, which avoid its support and that of \(\gamma\pm1\). At zero take
\[
 W=a=D=E_c=\lambda=0,\qquad
 A_{c,0}=\ell,\quad P_0=\ell/4,\quad
 N_{i,0}=c_i\ell,\qquad c_i=\alpha_i+1+1/(4\alpha_i)>0.
\]
Take all six signed reference and moving field variables zero. Set
\[
 B_0=\kappa_B\ell c_1c_2/c_3,\quad
 T_{g,0}=\gamma^2 A_0^2/B_0,\qquad
 C_0=-\mu A_0(B_0+T_{g,0}),
\]
where \(A_0=A_{c,0}\) or 1 according to whether \(A=A_c\) or 1. Exclude from the auxiliary choices all fixed supports of the \(c_i\) and the shifts. At \(\Lambda\) one has \(v(B_0)=0\), and \(v(A_0)=1\) or 0, so \(v(C_0)\ge-1\). At each split q one has \(v(B_0)=1,\ v(A_0)=0\) and \(v(C_0)=-2\). The denominator support of \(C_0\) is contained in the fixed set and \(\{\Lambda\}\). The numerator need not be a unit at ordinary comparison primes and its support need not be omitted there.

The chosen tuple has \(\Phi=0\). Put \(R_g=V_g=G=Y=0\). The terminal value is \((1-\gamma)^2A_0^2\), so the first four terminal slots can be zero and the remaining three equal to \((1-\gamma)A_0\). Conversely \(\lambda=0\) forces all four signals to vanish and subtraction of the two comparison rows gives \(\mu W=0\), so the entire degenerate branch has input zero. If \(W=0\) then \(D^2=\Gamma\lambda^4\) forces \(\lambda=0\) as well.

At ordinary primes the new summands are integral for W integral, and remain integral after division by \(W^4\) when W is polar. In particular at the usual primary contacts with \(v(A)=0,\ v(B)\) odd and W a unit, both comparisons retain their exact negative odd marker, since \(v(\mu A(B+T_g))=-|v(B)|\).

For \(A=A_c\), the original class identity
\[
               AB\sim\chi\prod_{i,\sigma}(A_c-r_{i,\sigma}),
 \qquad r_{i,\pm}=(-\ell\pm W^2/t)/(2\alpha_i)
\]
uses equality modulo rational squares. At nonzero input the six roots are distinct and nonzero by odd order of F at \(\Lambda\). Their possible collisions would give \(F=\pm1\) or the finitely many fixed nonzero values from shift ratios, all units there. Thus \(A_cP\ne0\). Also \(B\ne0\) by the matrix and \(N_i\ne0\) by separation. The parity argument of §§1–3 gives the same odd primary order at the active split and inert primes as in the original centered chart. If using \(A=1\), the class has the extra factor \(A_c\). The additional zero and pole of that factor must be included in the divisor for any fixed-curve argument. In particular the need for a new global argument on this variant is not removed by these local estimates.

## 6. The selected and prepared places

At a nonzero integer W use \(m=W,\tau=O\). With \(A=A_c\) take \(r_*=r_{1,+}\), a numerator root, and the five-position substitution
\[
 a_*=7/(\chi\prod_{j\ne *}(r_*-r_j)),\qquad
 A_c=r_*+a_* w_0^2/N_0 .
\]
The packet applies to the shifts \(a_* /(r_*-r_j)\) after square dilation to clear denominators. Thus the positive squarefree representative of AB is 7 times the five selected primes. At these primes avoid the support of the fixed input, the nonzero center data and the required coefficients and denominators, including \(C_0\). Each position has \(v(A)=0,v(B)=\pm1\). In the scalar variant add 0 as a seventh finite root in the product and include 0 as a packet shift as well, so \(N_0\) itself is prime. Indeed \(B\sim\chi A_c\prod_{i,\sigma}(A_c-r_{i,\sigma})\). The odd total degree seven leaves an extra factor \(N_0\) modulo squares. The two added positions, from 0 and infinity, both have \(v(B)=-1\) since \(A_c\) has respective order 1 and \(-1\), and each \(N_i\) has order \(-1\). At all positions \(A=1\) in this variant. The seven positions give the same local classes of AB at 2 and 7 as the five positions, since each prime is 1 modulo 8 and 3 modulo 7.

For the centered labels at a selected prime p prescribe \(2h+1\) and \(2h-1\) divisible by the odd annihilators in the two slots, respectively, and \(2h+v_p(B)\equiv p\bmod p^2\). The two raw depths \(e_o,e_r\) are positive and the indicated one is at least two. For both odd and even W prescribe
\[
                  2i+1\equiv W(2h+1)
\]
modulo the product of those two odd annihilators and \(p^{2\max(e_o,e_r)+1}\). This also gives \(2(i-W)+1\equiv W(2h-1)\). The unique division by 2 is in an odd modulus. Thus the ordinary centered signed expansions give integral J and \(K_c\) and comparison denominator orders \(-e_o,-e_r\). Both correction terms and \(\mu W\) are integral. The unique negative term in either comparison is the original contact marker of order \(-1\), so the output orders are \(e_o-1,e_r-1\). The same inverse matrix evaluation gives a square unit at each selected prime.

For fixed W and center, the packet allows \(A_c\to r_*\) and \(B\to0\) simultaneously at \(2,7,\infty\), by arbitrarily large divisibility of \(w_0\) at the finite places and arbitrarily large positive \(N_0/w_0^2\). Then A tends to a finite nonzero limit, \(T_g\) tends to infinity locally, and both \(\mu^3 W^4+C_0\) and \(\mu W\) are fixed finite constants. Thus the two right sides, on bounded index neighborhoods, are asymptotic to \(\mu A T_g\) and \(\eta\mu A T_g\).

For the choice \(N=\operatorname{Tr}(\beta(g+\lambda))\) the unscaled signed function at the reference identity has expansion
\[
      F_-=-1+2bz-4\theta z^2+O(z^3)
\]
in the formal parameter z, and \(F_0=1+2bz+4\theta z^2+O(z^3)\). At infinity vary just one reference slot near O, giving a simple zero of N. Independently vary one moving slot near O to keep \(M=\operatorname{Tr}(\rho\alpha(u+f))\ne0\). At 7 use the multiples of four of \(R_1\). With \(L_j=\log([4]R_1)_j\) the valuations are 1 and 2, as proved in the deck note. Hence the two slot vectors \(2b L\) and \(4\theta L^2\) are linearly independent over \(\mathbf Q_7\). The expansion of N at \(h=4t\) has first nonzero term of order one or two in t. This also ensures nonconstancy of M in the moving index, allowing M to be kept nonzero. Taking t a sufficiently deep power of 7 makes \(v_7(N)\) increase in steps of at most two. At 2 take fixed integer indices divisible by four with \(MN\ne0\), possible by density in the real progressions. They admit arbitrarily small 2-adic neighborhoods in progressions modulo powers of 2. Indeed \([4]R\) is formal at 2 and \(x(\phi P)=S(P)^2\) sends a formal point to a formal point here. The selected moduli avoid both 2 and 7, and all finite congruences agree on the common modulo-four conditions. The real targets follow by density.

For clarity, the terminal square calculation at 2 is
\[
 \mathscr H\sim -A T_g R_g^4/(A^2-\gamma^2 A^2)^2.
\]
The symbol here denotes a quotient tending to one. The leading expression is a square because \(-A B\) is square at 2 and \(T_g/B=(\gamma A/B)^2\). At 7 and infinity put \(t_0=B V_g^2/(A R_g^2)\). The exact norm identity gives
\[
 \frac{(1-\gamma)^2 A^2\mathscr H}
      {((1-\gamma)^2 A^2-R_g V_g)^2}
 =
 1-\frac{t_0+2\gamma+\gamma^2/t_0}{(1+\gamma)^2}
       \left(1-\frac{(1-\gamma)^2 A^2}{R_g V_g}\right)^{-2}.
\]
At infinity choose \(N/M\) asymptotic to \(\eta\sqrt{B/(A\gamma)}\), giving \(t_0\to\gamma\) and positive limit on the right. At 7 the available steps of N give \(4<v_7(t_0)<2v_7(\gamma)-4\) for sufficiently deep packet choices. Indeed the starting order grows arbitrarily large and the decrements are at most four. The right side is a square unit. At both places \(R_g V_g\) tends to infinity locally. All the estimates tolerate open approximations and the extra fixed \(\mu W\) term, as required.
