# One comparison pole for three prime lists

This is an arithmetic receiver for three rational contact weights.
The construction uses a theorem on quartic Châtelet surfaces and ordinary
weak approximation on conics. It supplies a positive solution to the
three-list rational realization problem with canonical disjoint prime
supports. A three-list quadratic compilation and specified variable
count are separate questions.

Write \(a=25/16\), so \(a=(5/4)^2\) and \(a-1=(3/4)^2\), and put
\[
 d(x)=\frac{(x-a)^3}{x(x-1)}.
\]
For three nonzero rational weights \(R_0,R_1,R_2\) impose
\[
 R_0 z=u_0^2,\quad R_1(z-1)=u_1^2,\qquad q=d(z),\qquad
 qZ=u_2^2,\quad R_2(Z-1)=u_3^2.
\]
Set
\[
 S=1+\frac{Z-1}{(1+q)^2},\qquad C=d(Z)S^2 .
\]
Guard these rational functions and their nonzero factors, including
\(S,1+q\). Use \(C\) as the common weight in the five physical field
factors of the 154 chart and use its reciprocal-trace native pole.
The proof requires only the following interface of that gate. A
negative odd valuation of \(C\) at a good prime forces all comparison
precisions in one slot. A designated successful slot and \(v(C)=-1\)
give positive odd valuation of the physical pole. At positive odd
\(v(C)\), every inverse factor is integral in both slots by the
distinct valuation classes, and \(1+C\operatorname{Tr}(1/W)\) is
a unit. Even \(v(C)\) gives even physical pole valuation away from
the fixed square multiplier and 7.

## Arbitrary rational zeros

Work outside the fixed primes of the displayed constants and the source
comparison exceptions. The elementary three-branch observation says
that an odd valuation of \(z\) or \(z-1\) gives \(v(d(z))<0\) odd.
Indeed \(z\) approaches 0, 1, or infinity at odd depth and \(d\) has
a simple pole at each. The assertion is unchanged with \(Z\) in
place of \(z\).

If \(R_2\) has odd valuation, then \(v(Z-1)\) is odd, \(v(d(Z))\)
is negative odd, and \(v(S)\le0\) because \(2v(1+q)\) is even.
If either \(R_0\) or \(R_1\) has odd valuation, then \(v(q)<0\)
is odd and \(v(Z)\) is odd. For even \(v(R_2)\), the relation on
\(Z-1\) forces \(v(Z)>0\), giving \(v(S)=0\) since
\(v(1+q)=v(q)<0\). The case of odd \(v(R_2)\) is already proved.
Thus any contact on any of the three lists gives a negative odd
valuation of \(C\), with overlaps allowed. Its depth can differ from
that of the original \(R_i\). The unit-threshold v82 comparison in the
two-list proof needs only that it is a positive odd integer in absolute
value.

## Simultaneous canonical realization

Suppose \(R_i>0\) and its squareclass is the product of the distinct
primes of a nonempty list \(P_i\), the three lists being pairwise
disjoint. Assume every list prime is 1 modulo 4, and \(R_j\) is a
local square there for \(j\ne i\). Assume all weights are locally
square at the fixed finite places, which include the primes up to 19,
the primes of the displayed constants and the source preparation.
These are properties of the canonical preparations, not conditions
on arbitrary witnesses. Require that the ordinary tests are bounded
in the fixed and real boxes and pass at the chosen slot of the selected
primes, as in the two-list proof.

The first conic has homogeneous equation
\(R_1u_0^2-R_0u_1^2=R_0R_1 w^2\) and coordinate
\(z=u_0^2/(R_0 w^2)\). Its Hasse condition is
\((R_0,-R_1)=1\), satisfied by the assumptions. Indeed away from the
fixed and selected places its two arguments have even valuations at
odd primes. At a selected prime use the square class of the other
weight and the fact that \(-1\) is a square. The first conic therefore
has a rational parametrization. Write its three homogeneous coordinates
as quadratic forms \(U,V,W\) of a projective parameter. On its guarded
affine chart,
\[
 [q]=[R_0R_1(z-a)]=[P/W^2],\qquad
 P=R_1(U^2-aR_0W^2)
\]
in the multiplicative group modulo squares. The fiber \(z=a\) is
unramified of degree four, with geometric coordinates
\((u_0,u_1,w)=(\pm\sqrt{aR_0},\pm\sqrt{(a-1)R_1},1)\).
The two classes are independent since each of \(R_0,R_1\) contains
a selected prime outside the other's support. Thus this fiber is
a single closed point of degree four. It misses infinity in every
rational parameter chart. Consequently \(P(T,1)\) is a separable
irreducible quartic in \(\mathbf Q[T]\). The second conic is soluble
precisely when \((q,-R_2)=1\), equivalently when \(q\) is a norm from
\(\mathbf Q(\sqrt{-R_2})\). The required global choice of the first
parameter is thus an instance of the Châtelet surface
\[
  Y^2+R_2 X^2=P(T,1).
\]
Square rescaling gives the equivalence on the open chart; no
representation of \(T,X,Y\) is added to the final equations.
For irreducible quartics the Hasse principle and weak approximation hold
on a smooth projective model. The relevant open charts can be imposed
in the local boxes. [Colliot-Thélène, Sansuc and Swinnerton-Dyer,
*Intersections of two quadrics and Châtelet surfaces*, parts I and II
(1987)](https://geodesic.mathdoc.fr/item/JRAM_1987__374_152896/).
[Skorobogatov, Theorem 3.5 and its irreducible quartic consequence,
p. 21](https://wwwf.imperial.ac.uk/~anskor/arith_geom_files/TCCnotes.pdf#page=20).

Here are local points on the surface with the required first-stage
properties.

* At \(p\in P_0\) choose \(v(z)=1\) of squareclass \(R_0\);
  \(R_1(z-1)\) is a square by Hensel. At \(p\in P_1\) choose
  \(v(z-1)=1\) of squareclass \(R_1\); \(R_0z\) is then a square.
  In both cases \(v(q)=-1\), and \(-R_2\) is locally square, so the
  norm condition is automatic.
* At \(p\in P_2\), all fixed places, and at the real place, take \(z\)
  close to \(a\), with \(z-a\) a sufficiently small nonzero local
  square. The two conic radicands are squares. The factor
  \(1/(z(z-1))\) is locally square near \(a\), so \(q\) is a local
  square; over \(\mathbf R\) we choose \(z>a\). A square is a norm.
* At every other finite place scale off the even valuations of the
  \(R_i\) by local squares in their variables. The resulting smooth
  conic over \(\mathbf F_p\) has \(p+1\) points and its map \(z\)
  has degree four. Avoid \(0,1,a,\infty\), deleting at most sixteen
  points. This is possible for \(p>19\). Lift a smooth point to get
  \(q\) a unit. Every unit is a norm for a split or unramified
  quadratic algebra at an odd prime.

Weak approximation now fixes rational \(z,q\) satisfying the listed
finite boxes and real conditions with soluble second conic. Its
nonzero finite chart is nonempty; denominators and isolated parameter
values can be removed by shrinking a local box. The second conic is
rational and its local boxes may be chosen *after* all numerator and
denominator primes of this fixed \(q\) are known.

* At \(p\in P_0\cup P_1\), take \(v(Z)=1\) with \(qZ\) square.
  The other radicand is square since \(-R_2\) is a unit squareclass
  after removing an even power. Then \(v(S)=0\), \(v(C)=-1\).
  At \(p\in P_2\) take \(v(Z-1)=1\) giving \(R_2(Z-1)\) square.
  The first-stage \(q\) is locally square and close to zero, so
  \(qZ\) is square and \(S\) a unit. Again \(v(C)=-1\).
* Away from the fixed and selected primes, any negative odd \(v(q)\)
  is impossible: \(z\) and \(z-1\) both have even valuation, and
  the only nonbranch zero of \(d(z)\) is \(z=a\). If \(v(q)>0\)
  is odd, second-conic solubility implies \(-R_2\) is a squareclass
  locally by the odd-prime Hilbert symbol. Take \(v(Z)=1\) with
  \(qZ\) square. Now \(v(d(Z))=-1\), but
  \(S=(q^2+2q+Z)/(1+q)^2\) has positive valuation, so \(v(C)>0\).
* For any remaining exterior prime with \(v(1+q)>0\), choose \(Z\)
  away from \(0,1,a,\infty\) modulo \(p\) by the same local smooth
  conic count. Both coefficients have even valuation. Then \(v(C)\)
  is even. These extra boxes form a finite set.
* At all other exterior primes \(v(q)\) and \(v(R_2)\) are even.
  Thus \(v(d(Z))\) can be odd only if \(Z\) approaches \(a\);
  it is then positive. At such a prime \(v(Z-1)=0\) and
  \(v(1+q)\le0\), which gives \(v(S)\ge0\). Thus no negative odd
  \(v(C)\) has been introduced.
* At each fixed finite place and over \(\mathbf R\), \(q,R_2\)
  are squares. Choose \(Z\) arbitrarily close to \(a\) with
  \(Z-a\) a small nonzero square, positive at the real place. Then
  \(d(Z)\) is a small square, \(S\) tends to
  \(1+(a-1)/(1+q)^2\), and this limit is nonzero for sufficiently
  small \(q\) at each place. Thus \(C\) is a small nonzero square,
  positive at the real place. Its depth can be taken arbitrarily
  large for the fixed exceptional primes and the dyadic native rule.

Weak approximation on the second conic meets these finitely many
conditions. Global zero or pole guards can be imposed by strict open
conditions at one place. The single native pole therefore has square
reduced denominator, dyadic class seven and adequate depth, and the
required real interval, using the indicated unit-at-the-selected-slot
calculation and the original fixed-place bounds on the tests. This
proves three-list arithmetic completeness without a Selmer-to-rational-
points hypothesis.

## Supplying the cross-list signs

On the seven-norm carrier, the original three shifts can be retained.
Write $S_0+\sqrt2S_1=x(Q_1)+Rx(Q_2)+x(Q_3)+x(Q_4)$. The
[specified weighted construction](../weighted_explicit178_20261124/README.md)
uses $t_1-t_0=13+S_0/2$ and $t_2-t_1=17+(S_0-S_1)/2$.
Thus the three pairwise differences have respective linear parts
proportional to $S_0,S_0-S_1,2S_0-S_1$. The [seven-adic shift proof](seven_adic_shift.md)
shows that the two slots of $x(Q_3)$ have valuations $-4e+O(1)$,
square leading units, and all other summands have valuations bounded
below by $-2e-O_R(1)$. Here $e=v_7(a_2)$ in the notation of that
proof and $a_2$ is its moving scalar index, distinct from $25/16$.

For $S_0$ the two leading square units cannot cancel at 7. For
$kS_0-S_1$, the coefficients of the two slot values are
$(k-1/r)/2$ and $(k+1/r)/2$, with $r^2=2$ in $\mathbf Q_7$.
Choose $r=3\bmod7$. For $k=1$, the unscaled residues are $3,6$,
of the same quadratic character. If the slot depths tie then again
cancellation is impossible since $-1$ is nonsquare. For $k=2$ the
product of the unscaled coefficients is $4-1/2=7/2$, so one is a
unit and the other has valuation one; the two abscissa valuations
are even and the scaled valuations cannot tie. Thus all three shift
differences have strictly negative valuation for sufficiently large
$e$ depending on the fixed input. Their real separations remain the
original ones.

Every canonical opposite list contains ten primes, and the original
ten contact positions are 7-integral. At a fixed selected prime, the
ten cross-differences for any other list have the same 7-valuation,
hence their product has even 7-valuation. The difference-prime
base enlargement and rational quadratic reciprocity from the two-list
proof therefore make the *product of every opposite list* a local
square at the selected prime. This is exactly the cross-list hypothesis
above. Individual pairs need not split. The degree-four surface construction
does not alter either aggregate row, the fixed contact set or the previously
specified local threshold at each consumed prime. A numerical variable
count or coefficient specialization for this three-list circuit requires
a complete quadratic implementation and an audit of its finite exceptions.
