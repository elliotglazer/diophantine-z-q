# The canonical weighted shift is arbitrarily large at seven

The two-list conic needs all ten cross differences at a list prime to
have the same 7-adic valuation. The original contact positions are
7-integral, so negative valuation of the shift suffices. On the original
two-list weighted aggregate one can guarantee this before selecting
the ordinary primes.

Fix an integer input, its scalar \(R\), and the scalar exponent.
At the two completions of \(\mathbf Q(\sqrt 2)\) over 7, write \(R_0\)
for the original nontorsion half-generator and \(P_0=2R_0\).
The [original witness construction](../../papers/quartic/quartic229_compact_20261117_v68.tex)
in its section on integer completeness gives
\[
 Q_1=[\beta]P_0,\quad Q_2=[a/2]P_0,\quad
 Q_3=[t]R_0,\quad Q_4=[(b-1)/2]R_0,
\]
where \(6\mid a>0\), \(s=1+a\),
\(U_0=0,\ U_1=1,\ U_{j+1}=sU_j-U_{j-1}\),
\(t=U_a,\ b=U_{a-1}/(a-1)\). The scalar preparation makes
\(e=v_7(a)\) arbitrarily large and \(a\) divisible by any fixed multiple
of the entry orders into the deep formal subgroups at both completions.
In detail take the preliminary reference index divisible by these
orders and arbitrarily high powers of 7. Next take \(a\) a multiple
of that index in the prepared exact-depth and component progressions.
At 7 the permitted exact depth of their quotient has a fixed lower
bound depending on \(R\) and an upper bound increasing with the
preliminary reference depth. All other fixed scalar places and the
real box are handled in the same order, since finite-index real
recurrence persists. This follows from the explicit local order of
choices in [v82, scalar finite places](../../papers/quartic/scalar_point163_179_20261120_v82.tex)
and [the seventh-power scalar preparation](../seventh_power_scalar_20261206/README.md).

For \(e>0\) we have exactly
\[
 v_7(t)=2e,\qquad v_7(b-1)=e.
\]
Indeed the discriminant \(s^2-4\equiv4\bmod 7\) is a nonzero square,
and the two roots \(\lambda,\lambda^{-1}\) over \(\mathbf Q_7\) are
units of distinct reductions. Since
\(U_6=s(s^2-1)(s^2-3)\), \(v_7(U_6)=e\), equivalently
\(v_7(\lambda^{12}-1)=e\). Applying the odd-prime lifting-the-exponent
identity to its \(a/6\)-th power gives \(v_7(U_a)=2e\).
The integral companion matrix \(M=\left(\begin{smallmatrix}s&-1\\1&0\end{smallmatrix}\right)\)
has \(M^6\equiv I\bmod 7^e\) since \(s\equiv1\bmod 7^e\). Its
\(a/6\)-th power is \(I\bmod 7^{2e}\), so the lower-right entry gives
\(U_{a-1}\equiv-1\bmod 7^{2e}\). Consequently
\(b-1=(-a+O(7^{2e}))/(a-1)\) has depth \(e\).
If \(m\mid a\) is the fixed positive common entry multiplier, then
\(s\equiv1\bmod m\) and \(U_a(1)=0\) for \(6\mid a\). Thus \(m\mid t\)
regardless of the prime divisors of the entry multipliers.

In each of the two completions the deep elliptic logarithm gives
\(v_7(z([t]R_0))=v_7(t)+O(1)=2e+O(1)\); the constant depends only
on the fixed generator and entry multiplier. The affine equation is
integral at 7, and on the formal disk \(x=z^{-2}\) times a unit
congruent to one modulo 7. Thus \(v_7(x(Q_3))=-4e+O(1)\) in
both slots, with square leading unit in each. Their trace has
valuation the smaller of these two valuations, even in the event
of a tie, since \(-1\) is a nonsquare modulo 7. For every nonzero
integer \(j\), the same fixed formal subgroup gives the lower bound
\(v_7(x([j]R_0))\ge-2v_7(j)-O(1)\). Indeed the entry indices form
a fixed subgroup of \(\mathbf Z\); on its complement the compact
local set stays away from the pole of \(x\). It follows that the
two slots of \(Rx(Q_2)\) and \(x(Q_4)\) have valuation at least
\(-2e-O_R(1)\); the two values for \(Q_1\) are fixed.

The actual [v82 weighted shift](../../papers/quartic/scalar_point163_179_20261120_v82.tex) is
\[
 T=7+\tfrac14\operatorname{Tr}\bigl(x(Q_1)+R x(Q_2)+x(Q_3)+x(Q_4)\bigr).
\]
It follows that \(v_7(T)=-4e+O(1)<0\) once \(e\) is large for this
fixed input. Its original real separation \(T>7\) also holds.
Thus the original aggregate equation \(t_1-t_0=T\) already has both
required properties on the complete canonical family. Arbitrary
rational solutions use only its original global height bound. This
lemma preserves the exact original aggregate on both branches of the
soundness and completeness argument.
