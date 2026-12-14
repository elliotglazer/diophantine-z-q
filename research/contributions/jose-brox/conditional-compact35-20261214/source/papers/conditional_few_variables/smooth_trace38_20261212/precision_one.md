# A single residue comparison suffices for the smooth chart

See also the [independent review](../../../docs/audits/conditional_fibers_20261212/precision_one.md) and [application to a sextic](../plane25_20261212/README.md).

**12 December 2026.** The Astra 6.3 source agent contributed this lemma. It strengthens the source argument of [the smooth shifted-trace construction](README.md). Its notation and all auxiliary choices apply. In particular use the isogenous carrier \(E_1\), the nonzero input \(X\) and
\[
 F=B_0+p^k+\Lambda t_* X^2,\qquad
 t_*=\operatorname{Tr}(x([2m]R)/d_0),\qquad H=h(F),\quad V=h(X).
\]
The two geometric components \(Z_1,Z_2\) of the trace-zero divisor on the \(\mathbf Q\)-simple carrier \(\mathcal A\) are the conjugate elliptic graphs of §4. The present argument uses both their translation-invariant tangent directions.

Suppose the gate and pole block exclude \(u=0\) on the nonzero-input chart, and at every simple grid contact off \(G\) at good primes, after excluding simultaneous poles and primes with \(v_\ell(X)<0\), give just
\[
                         X\equiv m\pmod\ell .
\]
This assumption includes positive valuation of \(X\) and allows the gate proof to use the signed-depth bounds \(|\sigma|\le v_\ell(X)\) in §4. Then the conclusion of the forward inclusion and the terminating coefficient argument still hold. No height restriction on the reference label is needed.

## 1. The recoverable height loss

Let \(L_{\rm loss}\) be the sum of \(\log\ell\) at good primes away from simultaneous poles with
\[
                v_\ell(X)=-j<0,\qquad v_\ell(t_*)=1 .
\]
Every such prime has \(v_\ell(F)=1-2j<0\), an odd pole order. Fixed places can be enlarged at any stage by the old convention, adding their finite radical to the error. Refine (3) to
\[
             H\ge 2V-L_{\rm loss}-2E^+-R_{\rm sim}-O(1).            \tag{10}
\]
Indeed a denominator of \(X\) of depth \(j\) loses at most \(\min(2j,\max(0,v_\ell(t_*)))\) units in the denominator of \(\Lambda t_*X^2\) away from fixed support. Every depth \(v_\ell(t_*)\ge2\) is fully paid by \(2(v_\ell(t_*)-1)\). At fixed places add the first unit and the valuation of the fixed factor to the constant. At infinity use \(\Lambda t_*X^2\ge X^2\) and the positive translation estimate of (3). Thus precisely
\[
               2V\le H+L_{\rm loss}+2E^++R_{\rm sim}+O(1).         \tag{11}
\]
The original \(V\le1.01H+O(1)\), \(S_h\le4H+O(1)\) and \(E^++R_{\rm sim}\le .001H+O(1)\) remain valid by the original (3), independently of (11).

If \(X\ne m\), the weaker comparison now gives the upper bound
\[
             \mathcal R\le V+E^++R_{\rm sim}+\log(1+|m|)+O(1).      \tag{12}
\]
Indeed at a counted prime \(F\) is integral. An input denominator requires trace valuation at least two, charged to \(E^+\). The other usable primes divide the nonzero numerator of \(X-m\). Our improved lower bound off the original exceptions will be
\[
                        \mathcal R\ge .53H+L_{\rm loss}-O(1).       \tag{13}
\]

## 2. First product and fixed contact curves

In the first product inequality (5), the sum charged for positive isolated \(Z\)-hits can be decreased from \(h_Z+O(1)\) to
\[
                              h_Z-L_{\rm loss}+O(1).
\]
At every prime of \(L_{\rm loss}\) the local order on \(Z\) is positive, while \(F=N/G\) has a pole. Thus \(G\) vanishes too in the primitive frame and the \(Z\)-hit cannot be isolated. The full pullback of the boundaries in (5) keeps both orders. This proves (13) with the stronger coefficient .9 there.

In the fixed-curve product argument (9), \(T_d\) is the reduced inverse of \(Z\), and every prime contributing to \(L_{\rm loss}\) hits \(T_d\). It must also hit one of the marked odd poles of \(f\). Indeed at good reduction the distinct poles on the normalization are disjoint after unramified base change and the local pole order is the geometric order multiplied by the intersection multiplicity. Since \(2j-1\) is odd, the geometric order is odd. Thus the sum charged to \(T_d\) alone is at most \(h_{T_d}-L_{\rm loss}+O(1)\). Equation (9) gives (13), including the smaller leading coefficient \(5/9\) before the small error. On either separate call for an actual fixed carrier value, \(L_{\rm loss}\) is bounded by the fixed trace support and is absorbed into the constant. The Vojta exceptions and the parameter choices preceding the determination of the fixed labels are unchanged.

## 3. Moving threefolds

Use the notation of §7. A rational point on a non-rational geometric threefold lies on an intersection with a distinct conjugate, of dimension at most two. Multiplying it by the \(w\)-line gives one of the exceptional sets of dimension at most three already handled in §8. We therefore work on a geometrically integral \(\mathbf Q\)-defined threefold dominating both surfaces, with \(Y\) and both morphisms resolved over \(\mathbf Q\). One may resolve the union of the indicated geometric divisors equivariantly. Write
\[
 B_{\rm sh}=\sum B,
\]
the reduced sum of the prime divisors belonging to both \(\operatorname{Supp} A_d\) and \(\operatorname{Supp}g^*Z\) on \(Y\). The sum may be zero. The following strengthens (7):
\[
  2(K_Y+A_{\rm red})\ \ge\
                 2f_s^*(K_{X_s}+D_s)+B_{\rm sh}                    \tag{14}
\]
up to linear equivalence. It suffices to work after a fixed finite extension. For \(i=1,2\) let \(\eta_i\) be a nonzero invariant one-form on the carrier restricting to zero on \(Z_i\). These lines are exchanged by Galois and span the invariant forms since the elliptic graphs have different tangent directions. Both rational wedge maps
\[
 f_s^* \Omega^2_{X_s}(\log D_s)\ \longrightarrow\
 \Omega^3_Y(\log A_{\rm red}),\qquad
          \alpha\longmapsto \alpha\wedge g^*\eta_i
\]
are nonzero. Otherwise Galois conjugacy would make both zero, contradicting generic immersivity of the map to the product and dominance over \(X_s\), as in (7). They are regular at every divisor by the logarithmic pullback argument of (7).

Suppose a prime divisor \(B\) of \(A_{\rm red}\) maps by \(g\) into \(Z_i\). At its general smooth point, with local parameter \(z\) cutting out \(B\), the regular form \(g^*\eta_i\) has zero restriction to \(B\). Thus it is a sum of a regular multiple of \(dz\) and a form divisible by \(z\). In the logarithmic cotangent sheaf it is divisible by \(z\), since \(dz=z\,d\log z\). The corresponding wedge map vanishes to order at least one along \(B\). Every shared divisor occurs for at least one \(i\), including those mapping to a point. Adding the two divisor inequalities proves (14).

Consequently (8) gains \(h_{B_{\rm sh}}\). The original estimate charged every isolated positive contribution from \(G\) by the full height \(H_s+O(1)\) of \(G\). For every prime of \(L_{\rm loss}\) the pullback of \(G\) has local order at least one. If it does not give a positive isolated contribution from \(G\), at least one unit of the charge \(H_s\) is unused there. If it does give such a contribution, the total order of \(A_d+T_d+\Gamma\) at this prime equals one. In particular \(T_d\) is absent and there is exactly one component of \(A_d\) present. Since \(g^*Z\) is met, and its support is contained in the union of \(T_d\) with \(B_{\rm sh}\), the prime must meet \(B_{\rm sh}\). Its local height pays the needed unit in this case. All of these statements hold in the good integral model after excluding finitely many places for the maps, inclusions of supports and normal crossings. If using a splitting field, the argument applies above each rational prime with the normalized weights, whose sum is the rational prime weight. Thus the unused charge and the new term together give at least \(L_{\rm loss}-O(1)\). This proves (13) on the moving threefolds as well.

## 4. Threshold and effectivity

All remaining geometric exceptional sets are just those treated in §8, with the same dimensional bounds. For (14) the line of invariant forms is computed by restriction to an elliptic graph. The additional effective divisor inequality uses the two explicit wedge maps, and any omitted support is processed as in the original [coefficient procedure](effective.md).

For example take \(C\ge1000\) dominating all additive errors after the usual absolute-value substitutions in (11)–(13), \(m^2\le20H+C\) and \(E^++R_{\rm sim}\le .001H+C\), independently of \(k\). Then a false comparison implies
\[
 .028H+\tfrac12L_{\rm loss}\le 4.5C+\log(1+|m|)
                         \le 5C+\sqrt H .
\]
The second inequality uses \(1+|m|\le22(1+C)(1+H)\). This is impossible at \(H\ge10^4 C\), so the same threshold \(k\ge2\cdot10^4C\) and the old finite exclusions suffice. This proves the claimed single-residue strengthening.
