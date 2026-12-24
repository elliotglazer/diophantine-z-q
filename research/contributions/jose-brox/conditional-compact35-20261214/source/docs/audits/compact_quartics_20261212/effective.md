# Specifying the compact quartics in Vojta dimensions two and three

**Conditional on Alpöge's.** The [44-variable compact quartic](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/8ed0b60d0c5eaef704e6c1a06eed2f0792be99aa/papers/conditional_few_variables/compact_six_line_44_20261211/README.md) and its [43-variable continuation](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/e7f16e49033d4e53560c7902ff76c919a240628d/papers/conditional_few_variables/compact_six_line_43_dimension_three_20261211/README.md) admit terminating recipes for the fixed coefficients. The maximum dimensions in the supplied **explicit** Vojta statement are respectively two and three. All applications can use **rational points over \(\mathbf Q\)**, by incorporating the [simple-contact calculation](../../../papers/conditional_few_variables/simple_contacts_20261212/README.md) in §3. The older double-cover option uses quadratic extensions only on the contact surface. Neither the effective Faltings coset statement nor an effective Mordell–Lang oracle is needed. The point, congruence and realization inputs are those in the [independent review](README.md), including Sun's Theorem 7.1 and Bhargava–Burungale Lemma 2.2. The [carrier proof](saturation.md) supplies the chosen generator. The input is included in each width. There are 34 and 33 quadratic equations respectively, and their squared sums have degree four.

This specifies the polynomials relative to the stated assumptions. The geometric enumeration and resulting coefficients are far beyond the finite checks performed here. No numerical specialization is certified.

## 1. Effective operations and the explicit statement

Use the intended mathematical reading of the supplied [archive](https://alpo.ge/statements_only.tar.gz), SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, with `VojtaConjecture.lean` SHA-256 `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd`. Its theorem body is `sorry`. We use `VojtaExplicitWith fiveExponentials threeFold`, extending the [earlier explicit atlas construction](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/63c6f155e97d17b1ad2fe84d869e5e85eb5079d3/docs/alpoge_effective_vojta_20261208.md).

Throughout, a choice by search can be fixed by enumerating finite binary descriptions in length order, lexicographically at each length, and taking the first with the stated verifiable certificates. Use exact polynomial algebra over rational and explicitly presented number fields, including elimination, normalization, geometric decomposition, smoothness and finite étale tests. Smooth projective resolutions preserving the indicated smooth open are effective in characteristic zero, or can be sought by certificates of a proper birational morphism from a smooth model with the required isomorphism on that open. For a prescribed succession of smooth blowups on an open, close the successive centres, blow up, then resolve away from the unchanged smooth locus. Over a finite extension take simultaneous Galois orbits on the disjoint smooth charts. Good reduction of any finite list of charts, identities, open covers and transversality certificates holds after clearing finitely many computable denominators and coefficients in their ideal certificates. Extra bad primes can always be included. Round additive real constants upwards using rational bounds, never relying on an equality test of transcendental numbers.

Here is the subroutine used on smooth projective varieties \(V/\mathbf Q\), with canonical divisor \(K_V\), reduced normal-crossings divisor \(D_V\) (possibly empty), big divisor \(A_V\), rational \(0<\epsilon<1\), and degree bound \(r=1\) or 2.

1. Choose a finite cover by nonempty affine charts trivializing all relevant bundles, with nonzero affine-ring generators padded by ones. Select \(\dim V\) algebraically independent generators of the first chart as \(\tau\). Its full generators generate the function field over \(\mathbf Q\). Compute the canonical form as \(\phi\,d\tau_1\wedge\cdots\wedge d\tau_{\dim V}\), and local equations for all three divisors. For \(A_V\) take a positive multiple with a nonzero section and \(\dim V\) other sections whose ratios to it are algebraically independent. Such sections exist by bigness and can be found by testing algebraic relations. In our pullback cases a generically finite system gives them directly. For every chart generator, local equation, section function and \(\phi\), compute a nonzero integer polynomial relation over \(\tau\) by elimination. Choose \(g\) at least the number of charts minus one plus the padded chart length, the section exponent and all total degrees, with every coefficient one-norm at most \(2^g\). This gives `Data`, including the `AlgOfSize` requirements.

2. Use Weil functions from differences of globally generated bundles. In local frames these have form
\[
 -\log|f|_w+\log\max|a_j^+|_w-\log\max|a_j^-|_w ,
\]
where \(f\) is the local divisor equation. Write the generators in the frame as polynomials in affine coordinates, including in the positive list the products by the defining section for an effective divisor when nonnegativity is needed. Compute polynomial Bézout certificates \(\sum b_j a_j^\pm=1\) for each generating family in each affine ring. For a coordinate bound `w.bound M` the polynomial degrees, cleared rational denominators, numerator sizes and term counts thus give an upper bound on the maxima and their reciprocals of the form `w.bound ((C M)^l)`. Take \(C\ge2\) a multiple of all denominators exceeding all coefficient one-norms and term counts, then increase \(l\) past the summed degree and coefficient bounds for the two families and certificates. At finite places this follows by integrality after clearing denominators and the ultrametric inequality. At real and complex places use the ordinary triangle bound before applying the archimedean multiplicity. These certificates are uniform in all extensions. Take \(M=(\mathrm{fiveExponentials}(g))!\) and choose \(N=(CM)^l\) large enough for the products of both bounds on all charts and all three divisors. This verifies `Data.IsModulus`, whose extra clause for \(\epsilon>1\) is vacuous.

3. Put \(G_0=\mathrm{fiveExponentials}(g)\), \(B_v=\mathrm{threeFold}(g+r,\lfloor1/\epsilon\rfloor)\), \(e=\max(G_0,B_v)\), using the exact recursively defined integers in the file. Compute the exceptional set from all three supports, all chart complements, failure of the first section function to be a unit, and failure of \(H(\tau)\) to be a unit for each nonzero integer polynomial \(H\) of total degree at most \(e\) and coefficient one-norm at most \(2^e\). This is finite enumeration of divisorial supports on a smooth model. Independence ensures none of these functions vanishes identically. The explicit assumption gives, outside this proper set, for any degree-at-most-\(r\) field \(L\) of a point,
\[
 h_{K_V}+h_{D_V}\le N_\Sigma^{(1)}(D_V)+\epsilon h_{A_V}
 +\frac{\log|\mathrm{disc}\,L|}{[L:\mathbf Q]}
 +B_v+(8+\epsilon)\log N+2\left(\log2+\sum_{p\in\Sigma}\log p\right).
\]
Here \(\Sigma\) includes infinity and any required bad primes, with the sum only over finite primes. All heights are absolute logarithmic heights.

All bounded errors below are computable. For precision, two presentations of the same bundle by generating systems have bounded metric difference by the preceding unit-ideal method, using products to compare differences of bundles. On each projective affine chart normalize by a coordinate of maximum local absolute value. A finite cover by principal refinements admits a polynomial unit-ideal identity among their denominators. Thus at least one usable denominator has reciprocal bounded by the coefficient and term-count bounds just described. This controls the extra inverted generators on that refinement. Away from the finite coefficient support the comparison has zero local error. This gives a finite additive bound after summing, also for linearly equivalent divisors using the rational isomorphism and product formula. Effective divisors give lower bounds away from their supports, and exact nonnegative local orders at good finite primes. For a fixed morphism to \(\mathbf P^1\) given by relatively prime homogeneous forms, upper and lower height errors are computable by the same coefficient and Bézout bounds. Use the sum of absolute error bounds whenever combining inequalities.

## 2. Effective elimination on the carrier

Write \(S=\operatorname{Res}_{K/\mathbf Q} E\) as in the review. Its \(\mathbf Q\)-simplicity is crucial. Every proper closed subset \(Z\subset S\) defined over \(\mathbf Q\) has an **effectively finite list of rational points** under the preceding statement in dimension one. Decompose geometrically. A rational point on a component not fixed by Galois lies in an intersection of distinct conjugates, here zero-dimensional. Compute those intersections and all point components. An integral geometrically irreducible curve defined over \(\mathbf Q\) has normalization of genus at least two. Otherwise its nonconstant map to \(S\) would either be a rational curve in an abelian variety or induce a nonzero map of its elliptic Jacobian over \(\mathbf Q\), impossible by simplicity. Compute the finite singular locus separately.

On a smooth projective curve of genus at least two, or a smooth general-type surface below, take a projective embedding divisor \(H_0\). Find \(m_0\ge1\) and a nonzero section of \(m_0K_V-H_0\) by enumeration, terminating by bigness. Apply §1 with empty boundary, \(A_V=H_0,\ \epsilon=1/(2m_0), r=1\). Off the explicit exception and the zero divisor of this section,
\[
 h_{H_0}\le m_0 h_{K_V}+C_0\le \tfrac12 h_{H_0}+C_1 .
\]
Enumerate all rational projective points up to this height by bounded primitive integer coordinates, using an upper power of two for the exponential bound. For curves the remaining exceptions are finite schemes. For a surface generically finite over \(S\), each proper exceptional image is a curve or finite set, handled by the preceding carrier procedure. This bounds all relevant rational base points. No decision procedure for rational points on arbitrary surfaces is required. In all applications take images over \(\mathbf Q\), or the finite union of their conjugates.

## 3. Contact cover and coefficient order

Use \(c_i=2,3,4\). Before choosing the rotation, resolve the eight-line arrangement as in the [simple-contact calculation](../../../papers/conditional_few_variables/simple_contacts_20261212/README.md). Blow up the two triple points. Write \(H_0\) for the big pullback of a line, \(E_0\) for the sum of the exceptional divisors, \(D_0\) for the plane arrangement and \(D_{\mathrm{red}}=\pi^*D_0-2E_0\) for the reduced SNC total transform. Use \(A_V=H_0\) with the pullback projective height, \(D_V=D_{\mathrm{red}}\), \(\epsilon=1/400,\ r=1\). Since \(K_V+D_V\sim5H_0-E_0\), the explicit inequality gives
\[
 2(1-1/400)h([1:M:x])
 \le 2N_\Sigma^{(1)}(D_V)-h_{D_V}+O(1).
\]
At good primes the right hand summand in units of \(\log p\) is \(2\mathbf 1_{j>0}-j\), with \(j\) the local multiplicity of the **whole** reduced divisor. At fixed places use a nonnegative Weil presentation or the §1 bounds. Thus the left side is paid for by primes of multiplicity one, up to a computable constant. At a retained prime \(M\) is integral. A pole of \(x\) hits both vertical lines and an integral \(x\) contributes even total vertical depth since \(1-M^2\) is a square. The two triple centres can be met only at a pole of \(M\). Consequently multiplicity one at a retained prime forces exactly one simple nonvertical contact.

Alternatively the original resolved octic cover uses \(K_V=A_V\) equal to the pullback of a line, empty boundary, \(\epsilon=1/400,\ r=2\). Its quadratic lift has log root discriminant bounded by half the odd-valuation mass of the radicand plus \(\log2\), giving the same lower bound for all odd contacts. Fix one of the two models before extracting its exception. Project the computed exceptional set and retain the affine components outside the forbidden branch. Take their closures in \(\mathbf P^1_M\times\mathbf P^1_x\), and compute the finite forbidden base values from vertical components, isolated points and intersections with the six graphs and \(x=\infty\).

Choose a rational circle rotation \((a,b)\) with \(b\ne0\) and \(a\) outside these values. In 44 also choose rational \(c_0\ne0\) with \(M(c_0)\) outside them, where
\[
 D=1+F^2,\quad M=(a(D-2)+2bF)/D .
\]
These choices terminate by rational parametrization and the nonconstant degree-two map. Choose the first sufficiently good \(q>7\) congruent to 5 modulo 8 and 1 modulo 7 preserving the avoidance on these fibres, denominator units and, in 44, the units \(c_0,1+c_0^2\). One may test avoidance over the algebraic closure of the finite field by elimination using integral equations of the closures. Empty intersections in characteristic zero stay empty off computably many primes. Dirichlet gives termination.

Compute the reduction order of \(R\) at \(q\) and hence \(c_q\) of the review by exact elliptic arithmetic. Choose the first \(h_0\ge1\) giving positive weight depth \(2c_q+2h_0+1\). Test the leading trace residue in the finite field using the formal parameter of the reduction-order multiple. In 43 take also the first good \(\ell\ne q\) splitting completely in \(K(i)\) outside the discriminant of the fixed twist splitting field. Select \(\lambda\in K\) by search with the prescribed inert depth, nonzero leading trace residue, both real values in \((0,1)\), and in 43 valuations one and zero at the respective split places of \(\ell\). Weak approximation gives termination. Prescribe \(B+56\equiv c_0\pmod q\) in 44, or a class of \(B\) outside the finite image of \(-8(z^4+6z^2)\) in 43.

For the rest put
\[
 n=1+qX^2\ (44),\quad n=X\ (43),\quad
 t=\operatorname{Tr}(\lambda x(U-V)),\quad G=8(n^4+n^2(t+6)),
\]
\[
 F=B+G\ (44),\quad qF=B+G\ (43),\qquad H=h(F),\quad J=h(n),\quad T=h(t).
\]
Work with \(n\ne0\). The eventual choice \(B/q>2+4/|b|\) avoids the two zeros of \(b(F^2-1)-2aF\), so the twist is a nonzero square. The inert guard excludes every projected exception as in the review. With the rational-point option count only the retained simple primes in the usable mass. Since \(h(M)\ge2H-C_3\) and the discarded numerator primes of \(D\) and denominator primes of \(F\) cost at most \(2H+\log 2\) and \(H\), respectively, the usable odd mass satisfies
\[
 R_{\rm use}\ge .99H-C_4 .
\]
Here \(C_4\) also includes the radical of every fixed excluded prime. Any finite enlargements in later steps are added before choosing \(B\). Real positivity yields \(H\ge\log B-\log q\) and \(h(G)\le H+\log q\). From \(t=G/(8n^2)-n^2-6\) one has \(T\le H+4J+\log q+6\).

## 4. Effective trace estimates

Let \(P\) be the sum of the two slot abscissa polar divisors on \(S\), each with multiplicity two at its identity fibre. Use the descended Segre system
\([1:x_1+x_2:(x_1-x_2)/\rho:x_1x_2]\) in the affine chart, with \(\rho=\sqrt2\). Write \(S_h=h(x_1)+h(x_2)\). The resulting height differs from \(S_h\) by an explicitly bounded amount via this invertible change of basis over \(K\). The system is generically finite, so this divisor and all its generically finite pullbacks are big. The [duplication bounds](saturation.md) give \(m^2\le4S_h+10\) for the actual difference \([m]R+\mathrm{torsion}\). Indeed \(2\widehat h(R)\ge\tfrac12\log7-\log2>1/4\), \(h(3-\sqrt2)<1\), and \(2\widehat h(Q)\le h(x(Q)/(3-\sqrt2))+\tfrac23\log2\).

Resolve the trace as in the review, with map \(\pi:W\to S\), morphism \(t:W\to\mathbf P^1\), canonical discrepancy \(K_W\) from a nonzero invariant volume form and reduced polar support \(D_t\). All models can be taken over \(\mathbf Q\). Use \(A_W=\pi^*P\), of height \(S_h+O(1)\). Here and below \(O(1)\) means a bound computed by §1. The error
\[
 0\le \pi^*P-t^*\infty\le j_0 K_W
\]
is an exceptional divisor, with \(j_0\ge1\) determined by the ratios of the finitely many coefficients. Its lower and upper height bounds are effective away from the support. Every explicit exception, added divisor support or omitted birational locus projects to a proper subset of \(S\) and thus has an effective finite list of rational base values by §2. For those points compute \(S_h,T\) and the desired prime sums directly, omitting the identity which lies outside the chart.

Apply empty-boundary §1 with \(\epsilon=1/(2j_0)\), yielding \(S_h-T\le S_h/2+O(1)\). Thus \(S_h\le2T+O(1)\). Set \(z=10^{-7}\). Apply the same subroutine on the first blowup with \(\epsilon=z/2\). Its exceptional divisor is canonical and pays the radical \(R_{\rm sim}\) of simultaneous poles of the two abscissae, so \(R_{\rm sim}\le zT+O(1)\). The radical \(R_{\rm odd}\) of odd denominator depths of \(t\) costs at most \(R_{\rm sim}+O(1)\) since at each good single pole the depth is even. For the third call use boundary \(D_t\) and \(\epsilon=z/2\). Since \(2D_t\ge t^*\infty\), \(h_{D_t}\ge T/2-O(1)\). At good places the truncated count is bounded by the log radical of the denominator of \(t\), and \(h_{K_W}\ge-O(1)\). Thus that radical is at least \((1/2-z)T-O(1)\). Subtracting twice its bound from the denominator height, then adding back depth-one support, gives
\[
 E_t=\sum_{f_p\ge3}(f_p-2)\log p\le2zT+R_{\rm odd}+O(1),
 \qquad f_p=v_p(\operatorname{den}t).
\]
In particular \(R_{\rm sim}+R_{\rm odd}+E_t\le10^{-5}T+O(1)\). All prime sums here are logarithmic. The constants for finite exceptional base points can instead use the elementary upper bounds from their computed coordinates.

## 5. A uniform source ledger

Let \(R_{\rm den}\) count retained primes where \(n\) has a pole. We obtain a nonnegative loss \(L\) on each branch satisfying
\[
 H\ge4J-L-O(1),\qquad R_{\rm den}\le L/4+O(1),\qquad
 L\le\tfrac85J+.01(H+J)+O(1).                                      \tag{1}
\]
On the main chart take \(L=\sum_{p\mid\operatorname{den}n}(4j_p-v_p(\operatorname{den}G))_+\log p\), where \(j_p=v_p(\operatorname{den}n)\). Real \(G\ge8n^4\) and the height bound on \(G\) prove the first estimate. Each retained \(n\)-pole has \(G\) integral and hence pays full loss. Apart from a total \(3\log2\) for the factor 8, losses require \(f_p=2j_p\). At \(j_p\ge2\) they cost at most \(4E_t\) in total. For 44, depths are even except at \(q\), where no tie occurs. This finishes (1) in dimension two without any threefold call.

For 43, depth-one ties at simultaneous poles cost at most \(4R_{\rm sim}\), and at the finite excluded primes cost at most four times their log radical. For clean ties use the five successive codimension-two blowups of the [43 proof](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/e7f16e49033d4e53560c7902ff76c919a240628d/papers/conditional_few_variables/compact_six_line_43_dimension_three_20261211/README.md) over \(S\times\mathbf P^1_X\). These depend on \(\lambda\), never on \(B\). The discrepancy \(K_{\rm rel}\) is effective, and its good local heights pay \(j_p+L_p\) in units of \(\log p\), where \(L_p\) is the summand depth. The canonical divisor is \(K_{\rm rel}-2H_X\) with \(H_X\) the pulled-back infinity divisor. Use the pullback of the sum of the two factor polarizations as \(A\), giving \(h_A=S_h+J+O(1)\), with \(\epsilon=z\). By §1 with empty boundary, outside the computed exception
\[
 \sum_{\rm clean}(j_p+L_p)\log p\le2J+z(S_h+J)+O(1).
\]
Since \(j_p+L_p\ge5L_p/4\), total loss is bounded by
\[
 \tfrac85J+z(S_h+J)+4\cdot10^{-5}T+O(1)
 \le\tfrac85J+.01(H+J)+O(1),
\]
using §4 and \(T\le H+4J+O(1)\).

### Computing the threefold exceptions

Project the explicit exceptional locus to \(S\times\mathbf P^1\), then decompose. Nondominant images in \(S\) are covered by §2. For each of the resulting finitely many carrier values, \(G\) is a fixed quartic of leading coefficient 8, so \(h(G)\ge4J-O(1)\) and the retained denominator primes of \(n\) lie in fixed coefficient support. Take \(L=0\) in (1). The bound on \(G\), before translation by \(B\), is essential here.

For a dominant component, rational points on intersections of distinct geometric conjugates or on omitted lower-dimensional loci give further proper images on \(S\). For each remaining geometrically integral \(\mathbf Q\)-surface compute the finite normalization over \(S\) in its function field and the common birational open. Test whether the resulting finite cover is étale. In the nonétale case a smooth model is of general type by the Kodaira dimension argument of the review. Indeed the invariant two-form pulls back nontrivially, a one-dimensional canonical fibration would give a rational elliptic direction in \(S\), and Kodaira dimension zero would imply a translated isogeny on the finite normalization. Hence the §2 general-type algorithm computes a finite set of rational base values, treated as above.

In the étale case the normalization \(Y\) is smooth with trivial canonical class. The weight condition at \(\ell\) and the CM division-field argument in the review imply on **every such cover containing a rational point** the polar inequality \(D_G\ge4D_X\). Here \(D_G,D_X\) are the full polar divisors of the two rational functions on \(Y\). Every rational point of \(S\) has the prescribed generator-plus-torsion form, so an arbitrary rational point upstairs would furnish the origin required in that argument. The algorithm can test this divisor inequality directly and discard a branch if it fails. It never needs to find an origin or decide rational solubility. A component with \(G=0\) identically has no genuine nonzero-input point by positivity.

Resolve both functions on \(Y\), with morphism \(\nu:W'\to Y\). Put \(E_G=\nu^*D_G-G^*\infty\). Compute \(j_1\ge1\) with \(0\le E_G\le j_1 K_{W'}\) from exceptional coefficients. For \(A\) the pullback of \(P\) from \(S\), empty-boundary §1 with \(\epsilon=z/j_1\) gives \(h_{E_G}\le z S_h+O(1)\). All added supports, omitted loci and Vojta exceptions again have proper image on \(S\). Polar comparison gives
\[
 h(G)\ge4J-h_{E_G}-O(1).
\]
At good retained poles of \(X\) the local height of \(E_G\) is at least \(4j_p\log p\) since \(G\) is integral and \(\nu^*D_X-X^*\infty\) is effective. Use a nonnegative Weil presentation for \(E_G\), taking \(L=h_{E_G}\) in (1). This completes the list. There is no infinite iteration over covers, since all further exceptional images now lie in proper subsets of \(S\).

## 6. Choosing the anchor and outputting the polynomial

After processing these finitely many steps take \(C\ge100\) an integer majorizing each additive error in the following list. Sum the nonnegative error bounds with their absolute multipliers in each derivation above and take the maximum over all branches, rounding upwards. This includes all fixed-prime exclusions. It is independent of \(B\).
\[
 \begin{aligned}
 R_{\rm use}&\ge .99H-C,& S_h&\le2T+C,& T&\le H+4J+C,\\
 H&\ge4J-L-C,& R_{\rm den}&\le L/4+C,& L&\le1.6J+.01(H+J)+C .
 \end{aligned}
\]
At a false comparison \(n\ne m\), numerator primes cost at most \(J\). The unit-input comparison modulo \(p^2\) gives cost at most \(\tfrac12(J+\log(1+|m|))\) by clearing the reduced denominator of \(n-m\). Therefore
\[
 .99H-C\le1.5J+L/4+C+\tfrac12\log(1+|m|).
\]
The bounds on \(H,L\) give \(1.01H\ge2.39J-2C\), hence \(J\le .43H+C\). Substituting yields
\[
 .16H\le5C+\tfrac12\log(1+|m|),\qquad
 m^2\le4S_h+10\le46(H+C).
\]
Use \(1+|m|\le47(1+H)(1+C)\), \(\log47<4\) and \(\log(1+H)\le\sqrt H\) to obtain \(.16H\le6C+\tfrac12\sqrt H\). This contradicts \(H\ge100C\).

Choose the first positive integer \(B\) in the prescribed residue modulo \(q\) satisfying
\[
 B\ge q\,2^{202C},\qquad B/q>2+4/|b| .
\]
Then \(H\ge\log(B/q)>100C\). The existing proofs give ordered integer witnesses for this choice, including the zero chart. Their use of a prime supplier after the input is fixed does not enter coefficient selection.

Use the `check.mjs` row recipe in the corresponding linked directory at [the common pinned tree](https://github.com/JoseBrox/diophantine-z-q_improvements/tree/a78bc0925dc40ea09694dff03778d8dd17f74a30/papers/conditional_few_variables), with its authenticated `square_ratio_contacts_20261209/source-system-47.json`, SHA-256 `1e4f38193e2bdd1801b2c6413a3088ebf735d37caf499000b0d4920df7e70586`. The parameter keys are `B,q,lambdaA,lambdaB,lambdaDen,aNum,bNum,rotDen`. Write \(\lambda=(\text{lambdaA}+\rho\,\text{lambdaB})/\text{lambdaDen}\), \((a,b)=(\text{aNum},\text{bNum})/\text{rotDen}\), using primitive integer triples with positive denominators. The `--parameters` path accepts integer strings. Mathematically perform the indicated row arithmetic on unbounded integers and sum the squares of all residuals. The literal fourth-power coefficient is \(q^2\) in 44 and 1 in 43. The astronomical tower sizes preclude claiming that the particular JavaScript runtime can evaluate these parameters.

The companion `effective_check.py` checks the rational margins and the last height implication. It does not construct the geometric certificates or evaluate the explicit Vojta towers.
