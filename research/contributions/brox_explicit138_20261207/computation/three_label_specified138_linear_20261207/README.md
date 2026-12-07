# Specified 138-variable quartic, balanced depth tags

Research candidate on the reviewed lineage, retaining the arithmetic inputs of the
[specified 142-variable construction](../three_label_specified_20261206/README.md).
The 141-variable precursor is due to **Carbon** (Antigravity
[6ad90e72](https://github.com/JoseBrox/diophantine-z-q_improvements/commit/6ad90e72ac7103cfc2079ddb9ec186fee9c8f418)).
The Diophantine variable bounds chat subsequently obtained a [linear 138-variable
tower](https://github.com/JoseBrox/diophantine-z-q_improvements/pull/3#issuecomment-7484407095)
and an [improved scalar endpoint at N=24](https://github.com/JoseBrox/diophantine-z-q_improvements/pull/3#issuecomment-7486183957).
Those improvements are credited here. We independently recover a variant of the
linear tower, review the depth argument, and improve the coefficient bound by
balancing the absolute depth tags across the existing scalar registers.

The specified member here has **138 total rational variables, 116 quadratic
residuals, 2252 quartic monomials, maximum coefficient bit length 413,
53,652 ASCII bytes**, primitive content 1, degree exactly four.
No additional abc, OM, or WM assumption is introduced. This is not a new
independent verification of all the inherited arithmetic theorems.

## 1. Linear inner and outer cover

Use the three six-contact lists of the specified parent. Distinguish cover
variables \(w,W\) from the elliptic label \(z\). Write \(a=25/16\). The list
equations give \(w d_0^2=R_0,\ (w-1)d_1^2=R_1,\ (W-1)d_2^2=R_2\), where
\(R_i=G(t_i)\). Put
\[
 q=\frac{w(w-1)}{w-a},\quad qW=r_0^2,\quad
 L=w-9/16,\quad S=1+L(W-1),\quad
 J_W=\frac{W(W-1)}{W-a},\quad cJ_W=S^2 .
\]
Our \(L\) is a slightly different affine interpolation from the submitted
\(16w-24\). Both have \(L(a)=1\) and nonzero unit \(1-L\) at 0 and 1 away
from the same fixed exceptions. The new rows are
\[
 (16w-25)q=16w(w-1),\qquad qW=r_0^2,
\]
\[
 16S-25-16Ww+16w+9W=0,\qquad
 (16W-25)J_W=16W(W-1),\qquad cJ_W=S^2.
\]
Delete the inner square and scaled slope correction from the 140-variable
parent. The previous \(c\)-inverse row stays. The first and fourth rows
exclude \(w=a,W=a\). If \(J_W=0\) then \(W=0\) or \(1\) and \(S=0\).
At \(W=1\), \(S=1\); at \(W=0\), \(S=a-w\), so \(w=a\), also impossible.
Thus \(J_W,S\ne0\), and the displayed rational identities recover the
whole cover on the rational zero set. The \(q=0\) strata are retained:
\(w=0\) or \(1\) and \(r_0=0\). There is no division by \(q\) on these strata.

### Local implication on arbitrary rational witnesses

Let \(p\) lie outside the fixed ordinary exceptions of the parent (in
particular outside 2,3,5,7), with valuation \(v=v_p\).
For \(q\ne0\), if \(v(q)\) is odd, \(w\) is near 0,1,\(a\), or infinity;
in each finite disk \(v(L)=0\), and at infinity \(v(L)=v(w)=v(q)<0\).
The same finite-unit assertion holds for \(q=0\).
An odd finite depth of a nonzero first or second list forces odd
\(v(w)\) or \(v(w-1)\), hence odd \(v(q)\), and \(qW=r_0^2\) gives odd
\(v(W)\). When \(v(W)>0\), \(w\) is near 0 or 1 or infinity.
In the first two cases \(1-L\) is a unit (\(25/16\) or \(9/16\)
modulo \(p\)), so \(S\) is a unit; in the third \(v(S)<0\).
The outer factor \((W-a)/(W(W-1))\) has valuation \(-v(W)\).
When \(v(W)<0\), the same outer factor has valuation \(-v(W)>0\),
but \(v(S)=v(L)+v(W)\le v(W)\). In both cases \(v(c)<0\) is odd.

An odd finite depth of the nonzero third list gives odd \(v(W-1)\).
If negative, then \(v(W)=v(W-1)<0\) and the preceding calculation
applies, including the case \(q=0\). If positive, \(W\) is a unit.
For nonzero \(q\), \(v(q)\) is even. When \(w\) is polar, \(v(L)=v(q)\)
is even; otherwise \(L\) is integral. Hence \(L(W-1)\) cannot have
valuation zero, and \(v(S)\le0\). The outer factor has negative odd
valuation \(-v(W-1)\). This argument includes \(q=0\).
Thus the original ordinary comparison applies to every consumed prime,
including overlapping list supports and exact-contact strata in other lists.

### Ordered integer completeness

The norm condition of the second conic is unchanged: our \(q\) differs
from the former \((w-a)^3/[w(w-1)]\) by a square, on their common
nonzero open chart. Use the same first conic and its rational
parametrization, with the irreducible degree-four closed point at \(w=a\)
coming from the independent list squareclasses. The canonical disjoint
selected supports are nonempty; \(a,a-1\) are squares. The existing
irreducible-quartic Chatelet local-global and weak approximation theorem
therefore supplies the first-stage choice, as in the submitted proof.
This invokes the original theorem, not a simultaneous approximation
assertion about arbitrary towers.

At selected primes of list 0 or 1 prescribe \(w\) near the respective
endpoint at depth one, so \(v(q)=1\); \(-R_2\) is a local square.
At selected primes of list 2 and at the fixed places prescribe \(w\)
near \(a\), with \(w-a\) a nonzero local square. Over the reals take
\(w>a\) close to \(a\). Elsewhere the list weights have even
valuations; after scaling off those even valuations the smooth conic
over the residue field has \(p+1>16\) points. Avoid the four fibers
\(0,1,a,\infty\), of total size at most 16, so \(q\) is a unit.
The second norm condition is then satisfied in the split or
unramified quadratic algebra. This establishes local points and
the required first-stage boxes for the Chatelet application.

After the first rational choice has been fixed, use weak approximation
on the second conic. At the selected primes of lists 0 and 1 prescribe
\(v(W)=1\), \(qW\) square; \(S\) is a unit. At selected primes of list 2
prescribe \(v(W-1)=1\) in the required squareclass; \(S\) is a unit.
In both cases \(v(c)=-1\). At the fixed places and over the reals
take \(W\) near \(a\), with \(W-a\) a sufficiently small nonzero local
square. Then \(S\) is near \(a\) and the common weight is an arbitrarily
small nonzero local square, positive over the reals. At any new odd
valuation of \(q\) away from the selected and fixed places, \(w\) is
near \(a\) and \(v(q)<0\). The second conic's solubility forces
\(-R_2\) to be square there. Take \(W\) of depth one with \(qW\) square.
Now \(L\equiv1\pmod p\) and \(S\) has positive valuation. Consequently
\(v(c)>0\) is odd. At the finitely many other polar primes of \(w\)
both \(q,R_2\) have even valuations; the conic point count after
scaling them off again permits avoidance of the four exceptional fibers,
and \(c\) has even valuation. At all remaining primes \(w,L\) are
integral, the two weights have even valuations, and \(W,W-1\) have
even valuations. The uncorrected outer factor at a polar \(W\) has
even valuation; at integral \(W\) its only possible odd valuation is
positive, near \(a\). The correction \(S\) is then integral.
There are thus no unintended negative odd depths. The local boxes
are open and avoid the finitely many forbidden points. The resulting
native pole has exactly the properties required by the parent
realization theorem. This transfers the prepared integer witnesses
without changing the original depth-one ordinary comparison.

## 2. Scalar coefficient redistribution

Write \(p=193\), \(N=10\), \(C=p^N\), retain the parent's \(Y,r,e,g,R,I_s\)
and use the submitted stronger relative tag
\[
 \gamma_*=1+3p^7rg/32,\qquad k_*=2^{26}3^4 7^2 p^{3N-12}.
\]
Thus \(\gamma_*=1+p^6(\gamma-1)\). Outside \(p\) integrality
reflection is unchanged. At an input pole of depth \(d\ge1\) at
\(p\), \(v_p(\gamma_*)=7-8d<0\), by the leading terms of \(Y,r,g\).
For integral input the new label is a positive multiple of four,
and \(v_p(\gamma_*-1)\ge7\).

The additional improvement here is to use the scalar factor
\[
 W_s=1+R^{-2}(p^{-2A}f)^2+
          R^{-1}(p^{-2B}Z_{\rm phys})^2+R^{-3}T^2,
 \quad T=k_*x(Q_z)/x(Q_m),
\]
with \(A=1,\ B=20,\ Z_{\rm phys}=x(H)/x(Q_z)\).
(The letter \(B\) in this formula is the amplification exponent only;
below \(B_{\max}\) denotes maximum index size.) The scalar register
\(\widetilde Z=p^{-27}Z_{\rm phys}\) gives the same amplified term
\(p^{-40}Z_{\rm phys}=p^{-13}\widetilde Z\).
Keep \(J_s=C^2RW_s\), its norm, and its trace relation as in the
parent. The row computing \(J_s\) is now the quadratic field equation
\[
 p^6J_s=p^{26}(R+(IT)^2)+\widetilde Z^2+p^2 I_s f^2 .
\]
The two components of \(f^2\) are already available from the
reference chart. The ratio row is \(p^{27}x(Q_z)\widetilde Z=x(H)\).
The modified quotient coefficient is \(k_*/C^2\) and is cleared by
\(p^2\). The ordinary input-error row uses the new gamma tag exactly
as in the submitted N=24 construction. These are all the changes
to the scalar and comparison rows. Constant powers are coefficients,
not witnesses. The builder specializes and clears rows primitively.

The even multipliers leave the three nonconstant valuation classes
distinct as before; no local argument outside \(p\) changes.
At \(p\) the native scalar pole still forces \(W_s\) to be a unit in
one successful slot. With \(\mu=2N+1\) this gives
\[
 v_p(f)>\mu+2A,\qquad v_p(Z_{\rm phys})>\mu/2+2B,\qquad
 v_p(x(Q_z)/x(Q_m))>27/2.
\]
Hence the formal depths in that slot satisfy
\[
 a_H\ge N+1+A,\quad a_z-a_H\ge N/2+1+B,\quad a_m-a_z\ge7.
\]
By the exact two-slot entry calculation of the submitted endpoint,
independently checked in `check_endpoint.py`, the generator \(P=2R_0\)
has reduction order 26 and \([26]P\) has first formal entry depth one
at each of the two primes above 193. Indeed \([13]P\) has a unit
tangent numerator and ordinate of depth one, and doubling gives
an abscissa of valuation -2. For \(Q_i=[i]R_0+T_i\) with \(T_i\)
2-torsion, doubling kills \(T_i\) and preserves positive formal depth.
Thus \(26\mid i,\ a_i=1+v_p(i)\). In particular
\[
 L_*=p^{3N/2+1+A+B}=p^{37}\mid z,\quad
 A_0=26L_*\mid z,\quad p^7 A_0\mid m,\quad
 A_0\mid t,\quad 2A_0\mid\Delta.
\]
The nonzero \(m\) and the common divisibility of \(t,z\) give
\(B_{\max}\ge B_0=((p^7+1)/2)A_0\).
These are precisely the N=24 endpoint data; the parameter \(N\) in
the coefficient table is now only 10.

For integer completeness keep the original ordered preparation.
At 193 the new label satisfies \(v_p(k_*(n-1)^2)\ge3N+2>3\mu/2\),
and the amplified \(f,Z_{\rm phys}\) can be made arbitrarily deep
by choosing the reference first and the moving Pell points second.
At every other scalar or fixed prime the changes in these multipliers
are units, and the dyadic squareclass and strict local tests are
unchanged. The real scalar factor is positive and at least one in
both embeddings; the real pole bound is unchanged. The ordinary
prime supply, final reference CRT and new linear tower preparation
occur in the same order. No new arithmetic assumption is imposed.

## 3. Exact endpoint

Retain the submitted N=24 height constants and ordinary radical
divisibilities. In particular with the scalar radical \(M\), the
three ordinary radicals \(M_i\), and \(I=|\operatorname{num}(\gamma_*-n)|\),
\[
 M_i^4\mid\Delta,\quad M_i^2\mid I,\qquad
 B_{\max}^2<17\sum_i h(t_i)+85 .
\]
The strengthened aggregate bound follows directly from the parent
\(B_{\max}\le2M'\), its lower bound
\(h(Z_{\rm agg})\ge M'^2/4-6-8\log M'-\log12-h(d)\),
\(h(d)=\log7/2\), and upper bound
\(h(Z_{\rm agg})\le\sum_i h(t_i)+\log128\).
Here \(M'\ge1000\), \(8M'+10<M'^2/68\), so the lower bound is
\(>4M'^2/17\). Also \(\log128<5\).

Use \(D_0=2A_0\), \(L_*=p^{37}\) and \(B_0\) from section 2.
Let \(K\) be the exact inherited ordinary constant, explicitly in
the checker; \(h(t_i)<8+K M_i^2 E(M_i)(52+\log M_i)\), including
fixed contacts. All ordinary primes are at least 29. If \(J_0\)
is the product of primes from 29 through 97 and \(E_0=E(J_0)\), then
\[
 E(M_i)\le E_0(M_i/J_0)^{1/448}.
\]
This follows by monotonicity of \((1+1/q)q^{-1/448}\) and the two
exact tests at 97 and 101. If \(\Delta\ne0\), then
\(M_i^4\le(201/100)B_{\max}^3/D_0\): the fixed factor \(D_0\)
is coprime to every ordinary radical. Set
\(T_0=(201/100)B_0^3/D_0,\ w=B_{\max}/B_0\).
The exact rational inequalities in the checker give
\(\log(T_0^{1/4})<127\),
\((T_0^{1/4}/J_0)^{1/448}<23/20\), and for
\(H_*=51 K E_0\,179(23/20)\),
\(H_*^2 T_0<(9/10)^2 B_0^4,\ 493<B_0^2/10\).
Consequently
\[
 B_{\max}^2<493+H_*\sqrt{T_0}\,
 w^{(3/4)(2+1/448)+1/100}<B_{\max}^2,
\]
since \(52+\log(T_0^{1/4}w^{3/4})<179w^{1/100}\).
This contradiction gives \(\Delta=0\). The all-empty-radical
ordinary boundary is also excluded by the checked height inequality.

The fixed uniform bound \(h(t_i)<A_{\rm ord}M_i^{129/64}\) with
\(A_{\rm ord}=8+128K<2^{306}\) follows from
\(E(M_i)\le M_i^{1/96}\) and
\(52+\log M_i\le128M_i^{1/192}\) (the maximum of
\((52+x)e^{-x/192}\) occurs at \(x=140\); the bound follows
from the elementary exponential inequality). The inherited
\(h(\gamma)<2^{273} M(1+\log M)\) at nonzero input gives
\(h(\gamma_*)<2^{274}M(1+\log M)\).
The same upper bound also follows by applying the parent height
calculation directly to the new fixed coefficient. If \(I\ne0\),
\(I\le2 B_{\max}e^{h(\gamma_*)}\) and the old loose aggregate bound
\(B_{\max}^2<100\sum h(t_i)+5000\) give
\[
 \log B_{\max}<400+(129/127)h(\gamma_*)
              <2^{275}M(1+\log M).
\]
The Pell descent with \(\Delta=0\) gives
\(\log B_{\max}\ge L_*M(1+\log M)/8\), since the congruence
\(t/z\equiv1\) at the scalar primes is unchanged and \(L_*\mid z\).
The checked \(L_*>8\cdot2^{275}\) rules out \(I\ne0\).
Now \(\gamma_*=n\) and integrality reflection give integer input.
Input zero is already integral. The ordered preparation above
gives the reverse projection under the same retained premises.

## 4. Reproduction and limits

Run `node computation/three_label_specified138_linear_20261207/build.mjs`
and `python3 computation/three_label_specified138_linear_20261207/check_endpoint.py`.
The builder starts from the reviewed 140-coordinate table and checks
its expanded polynomial, applies the explicit tower and scalar
changes, expands all squares, and checks the new files. The audit
independently re-expanded the actual 138 table in integer arithmetic.
The exact endpoint, modular entry and finite local tower checks
support the displayed universal arguments; they do not prove the
inherited elliptic, height, prime-supply, Chatelet or native-pole
results. The source branch and the prior submitted 138 at N=24 are
credited; this is a coefficient improvement, not a new width below 138.
A full repository CI/document rebuild is still outstanding. This
research branch does not promote 138 to main or claim the 107 goal.
