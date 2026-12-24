# A terminating choice of coefficients

**Conditional on Alpöge's, 12 December 2026.** This specifies the [35-variable polynomial](README.md) under the explicit assumptions. The choices use only fixed fields and calls in dimensions at most four. The finite computations described here can be enormous. The packet used to represent a given integer is chosen only after the polynomial has been specified.

## 1. Geometric operations

Use the intended mathematical reading of the supplied [archive](https://alpo.ge/statements_only.tar.gz), SHA-256 `8320c39d8c43ba74d4ba5d3b2e3bb87a6340764d1c2e5d923d3f99f848636796`, with `VojtaConjecture.lean` SHA-256 `85338fc1fa5666d25dfffaa21159c13a87d9a3db852a3f4a45e1ea6f7d69fcfd`. The statement `VojtaExplicitWith fiveExponentials threeFold` has body `sorry`.

Use the operations of the [compact audit §§1, 2, 4](../../../docs/audits/compact_quartics_20261212/effective.md), the [fixed-field version for Smooth 38](../smooth_trace38_20261212/effective.md) and [Plane 36 §1](../plane36_20261212/coefficients.md#1-fixed-field-operations). In particular a Vojta call is made with point field equal to its fixed number field, explicit atlas, big divisor, generating systems, unit-ideal certificates, and rational error tolerance. It returns a computable proper exceptional locus and an additive error. All calls are on fixed varieties. The geometric generic fibers in the cover argument are used for algebraic calculations of sections only.

Use finite binary descriptions enumerated by length and then lexicographically as in those procedures, taking the first successful certificate at any choice left by the instructions here. Include auxiliary precision and identities in each certificate. Compute with exact number fields, equations and maps. Use elimination, decomposition into geometric components, normalization, resolution preserving prescribed smooth open blowups, divisor orders and tests of finiteness and étaleness. For any finite collection of these data, charts, intersections and transversality certificates, a good integral model off a computable finite support follows by clearing the coefficient and certificate denominators and excluding the bad characteristics. At any use of a section giving a height comparison add its zero locus to the exceptional sets at that step. Keep all components of the proper loci omitted in working on dense opens. For components defined over a larger fixed field take conjugates, and reduce rational points of a component distinct from a conjugate to the smaller intersection.

Use \(H_s=h([x:F:1]),\ H=h(F),\ V=h(W),\ S=h_Z(a_n)\) as in [Mass](mass.md), where \(a_n=[(n-1)/2]R_1\) on the carrier \(\mathcal A=\operatorname{Res}_{K/\mathbf Q} E_1\). Process both possibilities for \(\tau\). Shift S by a computable constant to be nonnegative. On either branch
\[
           n^2\le C(1+S),\qquad S\le C(1+n^2)
\]
for a computable positive C. Indeed Z is ample and one can compare with a fixed symmetric ample height in both directions using sections after taking multiples. For that height compute a bound \(C_0\) on the absolute difference between the height of a double and four times the original height by the same bundle comparisons. The normalized iterates after j doublings have remaining error at most \(4^{-j}C_0/3\). At the nontorsion step they give a strictly positive certified lower bound by refinement. The same procedure works for any nonzero fixed geometric quotient used in [Covers §§2, 3](exceptional-covers.md), since the cyclic orbit is geometrically dense. Simplicity over \(\mathbf Q\) is preserved by the isogeny from the carrier of the compact audit. Proper projected subsets of \(\mathcal A\) thus give computable finite label lists by that audit and exact group arithmetic. For fixed ramified covers use the finite-cover operation of Smooth 38. For finite étale covers the image of any further proper subset is proper.

On a generically finite model compare an ample divisor with a sufficiently large multiple of the pullback of a base polarization using a nonzero section of the difference. It exists by bigness. For exceptional ideal comparisons use principalization and the computed component multiplicities. For the generic surfaces over a Stein curve, search simultaneously for the quotient homomorphism, positive multiple and section of [Covers §§2, 3](exceptional-covers.md), as in Plane 36 §1. A fixed extension of constants suffices for the quotient. A section of a line bundle defined over the resulting function field exists there if it exists after base change. Take conjugate sums if needed, spread out the section, and bound vertical poles by an explicit multiple of the pullback of a positive-degree divisor on the curve. This costs \(O(1+h(u))\) with a computable multiplier by finiteness over the u-line.

## 2. First choose all exceptional sets

Use the fixed shifts \((1,3,7)\). The plane, the carrier and the models for the following operations are independent of every prime to be chosen. Keep the finite list of all proper plane projections and the proper projections to \(\mathcal A\times\mathbf P^1_u\) described below. Put
\[
                \delta=10^{-5},\qquad \tau_0=10^{-2}\delta.
\]

1. Make the carrier calls of [Mass §2](mass.md#2-carrier-heights) and the separate surface and product calls of Mass §3. Use pullbacks of the plane and carrier polarizations, or their sum when both occur. A coarse bound \(S\le3H+C\) follows from Mass (1) with error below \(S/10\). Require the combined small losses in each use of Mass (1), (2), (4), including the use of \(\log(1+|n|)\), to be at most \(10^{-10}H_s+O(1)\). This can be done by taking the rational error in each call smaller by the fixed multiplicities and comparison constants, using \(H\le H_s\). In (1) one can retain the sharper error in S. The separate surface call has the same algebraic exceptional set for every fixed label. Later removal of its carrier support changes only its additive constant.
2. Process the projected exceptions as in Mass §5. For a proper carrier projection use the computed finite labels and the separate surface call. For a component of dimension at most two dominant over the carrier, use the common finite open, ramification and odd-divisor tests there. In the nonempty odd-divisor case make the error smaller than one quarter of the ample lower bound there. Proper carrier projections left by these tests are again finite-label cases. Keep **every** proper plane projection in the list, including any from separate surface calls.
3. For each remaining moving threefold Y use the comparison blowup of Mass §7, with \(u\) an independent projective coordinate. Its open centers are defined by \(utF=1\) on the respective primary divisors. Use the pullback of the sum of the three base polarizations. The crude estimates of Mass §2 and \(h(u)\le H+2\log(1+|n|)\) suffice to make the combined small loss below \(H_s/10+O(1)\). A proper projection to Y has dimension at most two and is processed by step 2. For a proper projection to \(\mathcal A\times\mathbf P^1_u\) dominant over \(\mathcal A\), retain the open of finite fibers and use Covers §2 on this projection. Any smaller exceptions there project to finitely many labels. A nondominant carrier projection is already handled by step 2.
4. For the remaining generically finite threefolds, compute the data in Mass §8 and Covers §§2–5. In particular construct the finite list of varieties of rational roots over the u-line by the bounded-degree coefficient equations and leading-coefficient strata of Covers §4. Do this before substituting the value of u. Compute the positive lower coefficients \(c_1,c_2\) for the nonzero effective pushforwards, with their comparison bounds, by §1. Use empty-boundary Vojta with sufficiently small error in the ramified and horizontal exceptional-divisor estimates. For example in the étale case take the error in the lower bound of Covers (1) smaller than \(c_1 S/4+O(1+h(u))\). In the ramified case take the error after multiplication by the canonical multiple less than half the positive lower coefficient of S. Use the resulting fixed multiplier in the range \(S\le C(1+h(u))\). For the product maps in the small-label case take the final codimension-two error smaller than \(\tau_0 c_2\log D/10+O(1)\), allowing for all exceptional multiplicities. The arithmetic estimate uses \(D\le\Lambda\le2D\). Only the algebraic data and the error tolerances are needed at this step.
5. Now take the errors in Mass (10), (11) below \(10^{-10}H_s+O(1)\) and below \(\tau_0 c_i H_s/10+O(1)\) for every relevant positive coefficient from step 4. In obtaining these bounds one may refine the carrier and incidence errors. Their new exceptions are finite-label cases. New proper exceptions to (10), (11) lie on Y and have dimension at most two. The remaining proper omissions on the generically finite covers project properly to \(\mathcal A\times\mathbf P^1_u\). Thus steps 2 and 3 handle them without generating another moving threefold or repeating the comparison blowup.

All height comparisons here are made with computable additive bounds rounded outwards, including lower bounds for effective divisors off their support. One can shrink any of the indicated rational tolerances using the computed multiplicative comparisons. A later enlargement of the finite support costs at most the sum of the omitted normalized logarithmic norms per truncated count. It leaves all the algebraic exceptional sets unchanged.

## 3. Split primes, characters and fixed coefficients

Set \(\alpha=\beta=\theta,\ \gamma=7^{10}/(1+120\cdot7^{10}),\ k_*=1\). These satisfy the real, 7-adic, 3-adic and 5-adic conditions of [Prepared](prepared.md) and [Locks](locks.md).

Take the finite Galois field L and the model exclusions of [Split primes §1](split.md#1-leading-coefficients-on-the-curves) for the accumulated plane list. Use the same choices of sign of t as in Mass, or include both reflections of each curve. For a curve off the forbidden lines, compute the divisors of the two nonzero functions on its normalization, a uniformizer at each required place, and the leading units by finite local algebra. Include their required square roots and all indicated fields of definition. Exclude bad reductions, nonunit values of the primary product at isolated surviving points, all fixed coefficient supports including those of \(\gamma,\gamma\pm1\), and primes through 7.

Test finite sets of good rational primes q split completely in L, with the orders of the two reductions of \(R_{\rm ell}\) divisible by four. Search by increasing largest prime, then by the binary mask on primes through that largest one. Stop at a set \(\mathcal Q\) for which
\[
  2^{|\mathcal Q|}>4M,\quad
  M=\operatorname{lcm}_{q\in\mathcal Q,\ \mathrm{both\ slots}}
                 \operatorname{ord}_q(R_{\rm ell}).
\]
These are finite-field and factorization tests. [Split primes §2](split.md#2-split-primes-with-both-orders-divisible-by-four) and the [Gaussian sieve](smooth-orders.md) prove termination without requiring a bound on the Kummer level or the Chebotarev threshold. Enumerate the odd residues modulo M and both torsion choices. At every q evaluate \(t^2\) by [Carrier (8)](carrier.md), take either square root, and record its quadratic character. These roots exist by lifting each residue to an odd integer and using the rational source formula. In increasing order of q choose the lexicographically first missing character vector, with \(-1\) preceding \(+1\).

Take the least positive \(c\equiv1\bmod12\), coprime to 35, with \((-10c/q)=-1\) for every \(q\in\mathcal Q\). Existence follows by the Chinese remainder theorem. Impose
\[
 \Lambda\equiv 3\bmod 8,\qquad
 \Lambda\equiv 3\bmod 7,\qquad
 \Lambda\equiv 2\bmod 5,\qquad
 \Lambda\equiv 1\bmod c.
\]
At each q use the least positive residue of \(\Lambda\) giving its prescribed character. This is a reduced progression since c is coprime to \(2\cdot5\cdot7\prod q\). Quadratic reciprocity gives
\[
   (7/\Lambda)=1,\qquad (c/\Lambda)=1,\qquad
                      (-10c/\Lambda)=-1 .
\]
For the middle equality use \(c\equiv1\bmod4\) and reciprocity for the Jacobi symbol. In particular c need not be prime.

Use
\[
  \Theta_0=\Lambda\prod_{q\in\mathcal Q}q,\quad
  \ell=\Lambda,\quad \chi=15\Theta_0,\quad
  \kappa_B=7\chi/3,\quad\mu=1/\chi.
\]
Apart from \(\Lambda\) the supports of these coefficients are fixed. Enlarge the finite bad support and the corresponding additive constants to include all primes just fixed, the bad primes in every model and comparison, the supports of the fixed nonzero coefficients, the shift sums and differences, and fixed-label supports when a separate label is used. Use a single enlarged support in the tests below. Exclude all these primes from the choice of \(\Lambda\). In particular \(\gamma\) is a unit at all primes dividing \(15\Theta_0\). The conditions of the three local arguments are now satisfied for every eligible \(\Lambda\). The split-prime test excludes the entire fixed plane list independently of its degrees.

## 4. Bounds for the finite test

We give a computable integer \(B_0\) independent of the value of the eligible prime such that, except for the recorded projection tests, every false comparison satisfies
\[
              n^2+H_s+V\le B_0(1+\log\Lambda).                 \tag{1}
\]
Only the coarse inequalities are needed. No asymptotic sieve threshold enters this bound.

* For all points use \(S\le3H+C,\ V\le H+\epsilon S+C,\ 2V\le H+S+\log\Lambda+C\) from Mass §2. Here and below C denotes computable constants which may increase from line to line. Off the first product exceptions, (4) of Mass and \(\mathcal R\le V+\log(1+|n|)+C\) give \(S\le\tau_0 H_s+C\) and \(V\ge0.99H_s-C\) by the choice of errors. The same holds for the separate surface with a fixed label and for Mass (10) in the small-S range. Hence \(H_s\le2\log\Lambda+C\) by the last bound on \(2V\). On a moving threefold outside the comparison exceptions Mass §7 already bounds \(H_s\) by a constant.
* On the components of dimension at most two of Mass §5, either there is a reduction to a fixed label or an exclusion at \(\Lambda\), or the estimate on the ample odd divisor gives \(S\le C(1+\log\Lambda)\). The plane height on the common finite open is at most \(C(1+S)\), by §1. The locus lost projects properly to the carrier.
* On the remaining covers either the small-S calculation applies or \(H_s\le S/\tau_0+C\). In the latter range the large-S argument of Mass §8 gives \(S\le C(1+h(u))\), or leaves a proper projection. Indeed in the ramified case this is the relative canonical estimate of Covers §2. In the étale case the positive coefficient of S in Covers (1) is larger than all the small losses in Mass (11) in this range. These bounds precede the determinant and codimension-two counts for the other range of that argument.
* On the recorded proper projections to \(\mathcal A\times\mathbf P^1_u\) with finite fibers over a dense carrier open, Covers §2 gives \(S\le C(1+h(u))\), or finitely many labels from the ramified case. For a constant u with finite nonzero value this bound also follows directly from \(\Lambda=u n^2\) and the odd order at \(\Lambda\), which restricts the prime to a fixed finite set. Equivalently include those primes in the fixed exclusions. The complement of the finite open in the carrier gives only finitely many labels, already covered by the separate surface call. For a pair lying on a recorded finite open, only the bound on \(n^2\) in (1) is needed, since the pair itself can be tested.

In all steps \(h(u)\le\log\Lambda+2\log(1+|n|)\). Terms of the form \(C\log(1+|n|)\) can be bounded by an arbitrarily small positive rational multiple of S plus a computable constant by §1. For example use \(\log(1+|n|)\le |n|\le a n^2+1/(4a)\) for small positive rational a. Combine the inequalities with these replacements and all additive bounds, using absolute multipliers for errors. Take an integer \(B_0\) exceeding every resulting coefficient and additive constant for the sum in (1) and the finite projection label bounds.

## 5. Selecting the prime

Test eligible primes in increasing order and put
\[
                    B'=B_0(2+\operatorname{bitlength}\Lambda).
\]
Enumerate all signed odd n with \(n^2\le B'\) and both torsion choices. Compute the carrier point \(a_n\), C, its exact rational source t, and \(u=\Lambda/n^2\) by group arithmetic.

1. Reject if \((a_n,u)\) meets a recorded finite-fiber open of a proper projection from §4. In a dyadic interval of primes this test removes \(O(\sqrt{\log D})\) primes. For each of that many labels there are only boundedly many values of u, and each fixes the prime.
2. Enumerate rational W and primitive projective plane coordinates of multiplicative heights at most \(2^{2B'}\). This covers (1) for the natural logarithmic heights. Use the coordinates \([x:F:1]\) on the affine chart after normalizing. Reject the prime if any tuple satisfies **all** of the following tests.
   * \(W\ne0,\ W\ne n,\ xF\ne0,\ F=W^2/(\Lambda t)\). Every one of the six primary forms is nonzero.
   * At \(\Lambda\) both \(v_\Lambda(F)\) and the sum of the primary orders are odd. At each \(q\in\mathcal Q\) the sum of the primary orders is odd.
   * For every good prime outside the enlarged fixed support and different from \(\Lambda\), take a primitive integral plane frame. If just one primary has order one and the other five have order zero, x, F and the last coordinate are units, W is a unit and the carrier avoids the supports of Z and P in both slots, require \(W\equiv n\) modulo that prime. It suffices to factor the six nonzero primary values in the primitive frame, and the carrier condition is an exact good-reduction test.

The [local arguments](README.md#2-the-trace-tests-and-the-norm) and height bounds show that every genuine false comparison leads to rejection. Conversely [Mass](mass.md), [Covers](exceptional-covers.md) and [Split primes](split.md) use only these necessary conditions on a putative false comparison and the fixed arithmetic of the carrier. In particular a simple primary hit away from the exceptional divisors in Mass has x a unit, since \(x=0\) would give a triple point. The product and comparison estimates omit exactly the indicated carrier supports at a good isolated primary. In the elementary sieve a simple hit at the chosen isolated contact has the same properties after discarding its fixed-tuple bad primes. Thus the asymptotic arguments apply to **all** tuples passing the tests, regardless of the size of the enumeration box. The fixed projections are excluded and the remaining tests reject \(o(D/\log D)\) primes in \(D\le\Lambda\le2D\). The prime number theorem in the reduced progression of §3 proves termination.

Take the first accepted prime, use §3 and the exact equations of the [main proof §1](README.md#1-polynomial), expand the field rows in \(1,\rho\), clear each row by the least positive common denominator, divide by its positive integer content and sum the squares. This specifies every coefficient under the stated assumptions.
