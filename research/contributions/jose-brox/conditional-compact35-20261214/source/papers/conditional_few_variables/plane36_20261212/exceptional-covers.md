# The extra comparison coordinate and the exceptional finite covers

**12 December 2026.** This note treats the finite
covers that arise in a projected comparison blowup of a fixed
rational contact curve. The [first comparison sieve](first-curve-sieve.md)
uses this reduction, and the [moving threefold argument](mass.md)
also uses Sections 2, 4 and 5. We use the notation and hypotheses of
the [main proof](README.md) and its fixed-field Vojta convention.
The bounds depend on all fixed algebraic data.

## 1. Statement

Use the carrier \(A=\operatorname{Res}_{K/\mathbf Q} E\) and
\(P_m=[2m]R_{\rm ell}\) of Smooth 38, and write
\(T=t_*(P_m)\) and \(S_m\asymp m^2+O(1)\) for its trace and
an ample height. We use the simplicity of A over the rationals,
the Zariski density of every infinite subsequence of \((P_m)\)
by Mordell–Lang, the height control of simultaneous poles and of
positive trace valuations above one, and the geometric trace divisor
from Smooth 38. In particular with \(H_i=Z_i\) the two transverse elliptic
graphs, put \(H=H_1+H_2\). They have square zero and positive
mutual intersection. The polar divisor of T as a function is
\(2D_1+2D_2\sim H\), for the identity fibres \(D_i\).

Let the comparison coordinate and its product with the trace be
\[
  u=57w\Lambda m^2,\qquad v=uT.
\]
This u denotes the proof coordinate \(u_0\) of the [height argument](mass.md).
Here w is a fixed positive integer to be chosen after the exceptional
data, m is a nonzero integer label and \(\Lambda\) is
a variable large prime in the source progression. In particular
\(v_\Lambda(T)\) is even and \(v_\Lambda(v)\) odd. Throughout, the
input X is nonzero. Its square identity is
\[
       f(t)/(uT)=\xi_0^2,\qquad \xi_0=X/m.                    \tag{1}
\]
Here t is the rational parameter on the normalization of a fixed
rational plane curve and \(f=N/G\) a nonconstant rational function
of t. Use \(\xi_0\) only in the proof. Components without a rational
normalization point need only their finitely many singular images
treated separately. A fixed finite set of rational values of f or v
is excluded for all large \(\Lambda\) by the odd valuations.

Mark the o geometric odd zeros and poles of f, and s further distinct
points \(t_i\) with \(f_i=f(t_i)\ne\infty\), the usable simple
contact marks of [the geometric argument](geometry.md). Assume
\(r=s+o\ge5\) and take Galois-invariant sets. For \(f_i\ne0\)
at each ordinary prime of a simple hit at \(t_i\), we may use the
implication
\[
                      uT\equiv f_i\pmod{\ell}.                \tag{2}
\]
All finite fixed coefficient primes, the primes of \(57w\Lambda m\),
and a further set of logarithmic mass
\(\epsilon S_m+O_\epsilon(1)\) may be omitted. Indeed outside these
errors the gate gives \(X\equiv m\bmod\ell\). A pole of X at an
ordinary unit value of F would require trace order at least two,
and a numerator prime of m has already been omitted. Thus X is a unit
and so is the trace, proving (2). The prime \(\Lambda\) never gives a hit
at a unit value of F. We use this last observation to keep the
variable-prime errors below. All geometric incidences and orders
are spread out once and for all, with the usual normalized weights
on fixed splitting fields.

The count s may include usable simple marks at even zeros of f, off
G. At those marks, ordinary simple hits are impossible outside
the same allowed errors. In fact with u a unit, any positive trace
order would be even and at least two. Otherwise the source gives
positive order of X, and the gate comparison forces positive order
of m. These marks count in s but admit no shared simple components
in Section 3, since a component of \(T=0\) has odd trace order.
They also have no shared preimages of nonzero finite v in Section 6.
At \(\Lambda\) such a mark cannot be hit by parity. The odd
marks are always disjoint from these even zero marks.

**Cover assertion.** Fix finitely many generically finite covers of
\(A\times\mathbf P^1_u\) with a rational parameter t and identity
(1) on them. We may adjoin (1) before taking irreducible components.
All covers, functions and components are fixed independently of w
and \(\Lambda\). Apart from projected proper sets, finitely many
fixed m families, and
\(o(D/\log D)\) possible primes in \([D,2D]\), their rational
points satisfying (2) lie on a fixed finite list of graphs
\[
                          t=\psi(uT),                          \tag{3}
\]
where \(\operatorname{ord}_0 f(\psi(v))\) is odd. The graphs are
independent of w. Thus [the graph locks](graph-locks.md) exclude them
after w and its local conditions are chosen. Proper projected sets reduce to either
finitely many fixed m or \(O(\sqrt{\log D})\) primes. For a fixed m
the same cover assertion holds over \(\mathbf P^1_u\) with the fixed
trace instead. The fixed-m assertion concerns only generically finite
covers. A full fixed-m copy of
\(\mathbf P^1_t\times\mathbf P^1_u\) needs the separate first
comparison inequality, as in the main argument.

All uses of proper subsets allow descending to smaller closed sets.
If an irreducible geometric component is not rationally defined,
rational points lie in its intersections with distinct conjugates.
These have smaller dimension.

## 2. Preliminary height reductions

Write \(U=h(u)\), so \(U=\log\Lambda+2\log|m|+O_w(1)\).
On a generically finite model projecting to \(A\times\mathbf P^1_u\)
take a smooth projective resolution of its finite normalization.
Work on a common open, projecting any omitted proper subsets to
smaller dimension. A fixed ample height on the resolution is
\(O(S_m+U+1)\) off a proper subset, by bigness of the pullback of
an ample height and Kodaira's lemma.

We record two uses of Vojta and surface geometry.

* If the projection is contained in a proper subset of
  \(A\times\mathbf P^1_u\), nondominance over A gives only finitely
  many labels. A surface dominant over A is a finite cover on a dense
  open. A ramified finite normalization has nondense rational points by
  the finite-cover consequence of Kawamata and Vojta in Smooth 38.
  Its proper images meet the orbit in only finitely many labels.
  An étale normalization is geometrically an isogeny. If the function
  u is constant the conclusion is immediate. Otherwise on the abelian
  surface the pole divisor of u has positive height
  \(\gg S_m-O(1)\) at the lifted label points. To justify this
  generally, a nonzero effective divisor on an abelian variety is ample
  on a nonzero abelian quotient up to pullback. Under an isogeny one
  may equivalently use a multiple of its pushforward, since torsion
  translates are rationally linearly equivalent up to multiples.
  On any fixed nonzero quotient the image of the dense orbit has
  positive quadratic height coefficient. Fixed translations have only
  \(O(|m|+1)\) effect. Base-ideal loss for a rational function on a
  smooth abelian surface is \(\le\epsilon S_m+O_\epsilon(1)\)
  outside a proper subset by empty-boundary Vojta after resolving the
  finite base locus. The exceptional discrepancy dominates a small
  multiple of the corresponding exceptional divisor. Thus
  \(S_m\ll U+1\). This implies
  \(|m|=O(\sqrt{\log D})\), and for each such m only boundedly many
  values of u occur unless the fibre is the whole line. The latter
  case belongs to a proper locus of A. These arguments apply also to
  the exceptional sets in the remainder of this note.
* For a dominant cover take the Stein curve B of the map to the
  u-line. If the geometric generic surface over B has a ramified
  finite normalization over A, then
  \(S_m\ll U+1\) outside a proper subset. Here are details. Pullback
  of an invariant volume form gives nonnegative Kodaira dimension.
  If it is zero, Kawamata's characterization of abelian varieties at
  maximal Albanese dimension gives a birational abelian model, and the
  finite normalization is étale. In dimension two of the canonical
  image the canonical divisor is big. In dimension one the general
  Iitaka fibre has genus one by the surface classification. Its
  image in A is a translate of a fixed elliptic direction, as follows
  by constancy of the saturated homology images on a connected smooth
  open, or rigidity of homomorphisms of abelian varieties. Thus the
  projection to the nonzero quotient of A by that direction factors
  through the Iitaka curve. In all ramified cases, for some positive
  integer n the divisor
  \(nK-\beta^*H_Q\) on a smooth generic fibre has a section,
  for \(\beta\) the map to a fixed nonzero abelian quotient and
  \(H_Q\) ample there. In the curve case this follows by resolving
  the canonical pencil and using its moving part on the base curve.
  The assertion is unchanged by birational modifications of the
  smooth surface, by pushing forward or pulling back the canonical
  linear system. The quotient direction is defined over a fixed
  number field since geometric abelian subvarieties of the constant
  abelian surface are constant. The section can be taken over the
  resulting function field by base change of sections. Spread it
  out and absorb vertical poles into a fixed multiple of a positive
  degree divisor of B. This gives
  \(n h_K\ge c S_m-O(U+1)\) off a proper subset, where K here is
  the canonical divisor of the total smooth model, and \(c>0\).
  Indeed a B-height is \(O(U+1)\) as B is finite over the u-line.
  Empty-boundary Vojta and the ample height bound give the assertion.
  All varieties for the Vojta calls are defined over fixed fields.

## 3. Large labels and the étale geometric surface

It remains in the range \(S_m>C(U+1)\), for C sufficiently large,
to consider an étale finite normalization on the geometric generic
surface. Denote the latter abelian surface by \(A'\), with its finite
étale map to A. All divisors on A in the following calculation are
pulled back to \(A'\). The rational function t on \(A'\) cannot
be constant by (1), since the trace has a reduced nonempty zero
divisor. Let L be the class of a t-fibre, with no base components.
In particular \(H\cdot L>0\).

Every simple component of \(t=t_i\) must be a component of
\(uT=f_i\) in this range. At an even zero there can be no simple
component, as noted in Section 1. We justify this use of (2) geometrically.
If a simple unshared component exists, use a horizontal prime
divisor D on the total smooth model whose generic fibre contains
such a component, taking the full conjugacy orbit as necessary.
Use a smooth resolution which maps to the finite normalization over
\(A\times B\). On an open of B that normalization is finite étale.
Consequently empty-boundary Vojta bounds the height of every
horizontal exceptional divisor of this resolution and any further
codimension-two blowups there by
\(\epsilon(S_m+U)+O_\epsilon(U+1)\) off a proper set. Indeed the
canonical class is the pullback of the base canonical class plus
effective discrepancy on that open, and poles on the omitted fibres
cost \(O(U+1)\). We may choose the small error first and the
threshold C afterwards.

The height of the strict transform of D is at least
\(c S_m-O(U+1)-O(\epsilon S_m)\) on this open. For clarity, on
\(A'\) the nonzero effective fibre divisor gives a positive ample
class on a nonzero quotient as in Section 2. Thus some multiple
minus the pullback of a fixed ample divisor on that quotient has
a section. Pull back this effective comparison on the geometric
generic fibre, descend the section and spread out exactly as in
Section 2. The difference between full pullback and strict
transform costs only the horizontal exceptional heights.

Resolve the support of D. At a simple hit away from its intersections
with the other special loci, the order at the indicated mark is one.
This violates (2) or gives the excluded even-zero hit of Section 1. The unwanted loci on D have codimension at least
two on the normalization over the good open. Their contribution is
bounded by the preceding exceptional-height argument after blowing
them up. A meeting of a vertical bad fibre or of a prime in the
support of u costs \(O(U+1)\), and the other allowed errors in (2)
are arbitrarily small. The truncated count of D is consequently at
most half its height plus
\(O(\epsilon S_m)+O_\epsilon(U+1)\). Reduced-boundary Vojta for
D, the lower bound \(h_K\ge-O(U+1)\) from the effective discrepancy,
and the positive height bound for D yield \(S_m\ll U+1\), contrary to this range.
This proves the assertion about simple components. Blowups and
geometric calculations here take place on fixed models, even when
the generic abelian surface trivializes only after a finite extension
of the function field.

The geometric generic T-fibre on any fixed isogeny of A is
irreducible. Indeed \(dT\) has no divisorial zeros at finite values,
since its two derivatives vanish simultaneously only at finitely
many pairs of ramification points of the abscissae. This remains
true under the étale map. If the Stein factor of the rational
function had degree greater than one, the finite morphism of curves
to the line would have a finite branch value by Riemann–Hurwitz.
A fibre above that branch point on a resolved surface has a
nonexceptional component, since a whole fibre has square zero
whereas the intersection form on exceptional curves is negative
definite. This contradicts the differential calculation. Isogenies
over the geometric function field differ from fixed isogenies by
translation, which does not affect the assertion. In particular
each \(uT=f_i\) with \(f_i\ne0\) is irreducible and reduced on the
geometric generic surface, since \(f_i/u\) is transcendental over the constants.

Let a count the distinct such divisors with \(f_i\ne0\) that occur in
the simple mark fibres (in any multiplicity). Each is linearly equivalent
to H. If \(a>0\), then \(L\cdot H\ge H^2\).
By (1) every component of H is in a fibre of an odd mark of f,
with odd multiplicity. Every component over those marks away
from H has even multiplicity.

Choose an invariant differential \(\eta_i\) that vanishes on
the elliptic direction of \(H_i\). The form \(dt\wedge\eta_i\)
is nonzero, since otherwise t is constant on the translates of
that direction, inconsistent with the transverse components of
the other \(H_j\) in its fibres. The differential dt, interpreted
using the line's tangent bundle, contributes class \(2L\).
At a component of a marked fibre of multiplicity j its vanishing
order is at least \(j-1\). This is at least \(j/2\) except at
simple components, where the possible shortfall is \(1/2\).
Relative to this count allow a shortfall of \(1/2\) along the
whole of H and along each of the a shared divisors. Along
\(H_i\) the wedge gains one order since \(\eta_i\) vanishes on its
tangent direction. This gives effective divisor comparisons
\[
             (r-4)L\ \le\ (1+a)H-2H_i .                     \tag{4}
\]
Here and in the next comparison we mean effectivity after multiplying
by two if needed, up to linear equivalence. There is no base-locus
loss since we work in codimension one on the abelian surface.
If \(dt\wedge dT\ne0\), it has available class
\(2L+3(D_1+D_2)\) after allowing for the poles of dT. It gains
one full order along H and all the a shared divisors. Thus
\[
             (r-4)L\ \le\ (2-a)H .                           \tag{5}
\]
Intersect (4) with H. Its right side has degree \(a H^2\), so
\(a\ge1\). If (5) holds as well, the only possibility is
\(r=5,\ a=1,\ L\cdot H=H^2\). Equality in both instances of
(4) would give numerically equivalent \(H_1,H_2\), since H is
ample. This contradicts their distinct intersection numbers.
Therefore \(dt\wedge dT=0\).

It follows by geometric irreducibility of the generic fibre that
\(t=\psi(v)\) for a rational function of degree h over the geometric
function field of B. Also \(f(\psi(v))/v\) is square in the same
rational function field, since this field is relatively algebraically
closed in the surface field. Hence \(o=2\). Indeed after replacing
v by a square one obtains a nonconstant map from the line to the
square-root cover of f, and \(o=0\) is impossible by parity at v=0.
For each of the s simple marks the only possible simple preimage
is \(v=f_i\), by (2) as proved on the surface. For finite nonzero
constant values of T at which the surface-to-line map is not
smooth, any irreducible component still has multiplicity one by
the differential argument. Thus these values cause no exception.
For the two odd marks all simple preimages are in \(0,\infty\).
Across r fibres Riemann–Hurwitz gives at least \((r-4)h+4\)
simple preimages. We have at most \(s+2=r\), so \(h=1\).
An even-zero mark would then have a simple preimage at zero, contrary to the parity identity, so all shared arguments are nonzero and distinct.
Three prescribed pairs \((f_i,t_i)\) now determine the Möbius map
over the constants. This proves (3) in the large-label range.

## 4. Small labels and rational sections

We now have \(S_m\le C(U+1)\), hence
\(|m|=O(\sqrt{\log D})\) and \(U=\log D+O(\log\log D)\).
For each fixed cover take a primitive generator y of its function
field over the base and a polynomial equation \(P(A,u,y)=0\).
Pass to a common open with rational inverse functions. Proper
projected omissions are treated in Section 2. Outside finitely many
fixed labels the specialized polynomial in u and y is separable in y,
with its correct degree. Its coefficients, after clearing denominators,
are integers of size \(D^{O(1)}\) with uniform bounded degrees.
This follows by evaluation of fixed rational functions at \(P_m\).

We recall a convenient elementary determinant bound. Apart from
\(o(D/\log D)\) values over all these m, a rational point y above
the integer u under consideration must belong to a component of
degree one in y over \(\mathbf Q(u)\). Indeed multiply y by the
leading coefficient of the specialized polynomial (evaluated at u)
and use the monic transformed polynomial in the resulting variable
Y. Then Y is integral and \(|Y|\le D^{C_1}\) for a fixed \(C_1\)
by the root bound. Ignore zeros of the leading coefficient and of
the discriminant, and count points on each irreducible factor of
degree \(d\ge2\) in Y. Choose a fixed number of primes between
\(D^{2/3}\) and \(2D^{2/3}\), enough so that one avoids the
nonzero value of the partial derivative in Y of the full monic
polynomial at each point. This is possible since those values are
\(D^{O(1)}\). For a single such prime p there are \(O(p)\)
residue classes of points modulo p since the full polynomial is
monic. Within a class smooth in Y take the monomials
\[
              u^i Y^j,\qquad 0\le i\le N,\quad 0\le j<d,
             \qquad b=(N+1)d .
\]
Any determinant of b evaluation rows is divisible by
\(p^{b(b-1)/2}\). The implicit function expansion in the one
variable u about a point in the class converges at all points in
that class with integral coefficients. Multilinearity of the
determinant requires distinct powers, whose orders sum to at least
\(b(b-1)/2\). Its absolute value is at most
\[
       b!\,(O(D\log D))^{bN/2}
                D^{C_1 b(d-1)/2}.
\]
For N a sufficiently large fixed integer this is smaller than the
stated divisor, uniformly in the finite set of possible d. Thus the
points on the factor in that class lie on an additional nonzero
polynomial of bounded degree with Y-degree less than d, by linear
algebra over the rationals. It is coprime to the factor, and Bézout
bounds the points in the class by a constant. This gives
\(O(D^{2/3}\sqrt{\log D})\) exceptional values in all.
The argument also applies to a fixed-m cover of the u-line.

Rational roots over \(\mathbf Q(u)\) are parametrized by finitely
many varieties generically finite over A. Namely use coprime
numerator and denominator of bounded degree, normalizing a nonzero
coefficient to one. The degree bound follows either by polynomial
divisibility of numerator and denominator into the constant and
leading coefficients or by the monic transform above. Impose the
polynomial identity in u. There are finitely many choices of
normalized rational function above any general carrier point.
For roots on actual tuples all reconstructed coordinates are defined
as rational functions in u, on the relevant open, and (1) holds
identically. The same holds at the generic point of each contributing
component, after stratifying the root data if necessary.

Nondominant images in A yield only finitely many labels. A ramified
finite normalization over A has nondense rational points by the
same Kawamata–Vojta consequence as before, and proper images in A
again give only finitely many labels. Thus the varying-label cases
left are rational functions
\[
                  t=t(a',u),\quad \xi_0=\xi_0(a',u)
\]
on \(A'\times\mathbf P^1_u\), where \(A'\to A\) is a fixed finite
étale cover and the rational point \(a'_m\) lies above \(P_m\).
All omitted sets are proper and are treated as above, including the
loci where specialization of a rational inverse fails. For fixed
labels one simply has rational functions of u after the determinant
bound. The following argument covers both situations.

## 5. Codimension-two sieve

For a fixed closed subscheme Z of codimension at least two in
\(A'\times\mathbf P^1_u\), and any fixed \(\epsilon>0\), after
discarding \(o(D/\log D)\) primes and finitely many separately
treated fixed labels we have
\[
                h_Z(a'_m,u)\le\epsilon\log D+O_\epsilon(1).
                                                                    \tag{6}
\]
Here \(h_Z\) is the height of the exceptional divisor of the blowup
of the ideal. The coefficient constant in \(U=\log D+O(\log\log D)\)
is uniform. It suffices to treat the rational union of the conjugates
of any fixed geometric scheme and a fixed projective embedding.

The projection of Z to \(A'\) is proper. At fixed places including
infinity its proximity contribution is arbitrarily small compared
with \(\log D\), by reduced-boundary Vojta on the abelian surface
applied to a fixed divisor containing the projection. To spell this
out, resolve that divisor. Empty-boundary Vojta controls all
exceptional heights by a small multiple of the ample height off a
proper subset. Reduced-boundary Vojta for the reduced total divisor
then controls the sum of its local proximity at the fixed places
by the same kind of bound, because the total height less truncated
count bounds that sum below up to a constant. Multiplicities can
be restored by a fixed factor. The lifted points have ample height
\(O(\log D)\) by finiteness over A, and meet any proper subset of
\(A'\) in only finitely many labels.

For the other primes q work with integral primitive coordinates
for \(a'_m\) and homogeneous equations of Z, bihomogeneous in the
two groups of variables. Their local contribution is the minimum
\(b_q\) of the orders at \((a'_m,u)\), evaluated at \((u,1)\).
This minimum is bounded by the order of a fixed nonzero integer
depending on \(a'_m\), of size \(D^{O(1)}\). Indeed a polynomial
vanishing on the projected support has a fixed power in the ideal
sheaf on the product. Evaluate that power at \(a'_m\) and omit its
proper zero locus. These statements follow also by a finite
projective chart cover, after excluding fixed primes.
Let \(a_q\) be the minimum of the orders of the coefficients in u
of the equations evaluated at \(a'_m\). The common coefficient
locus on \(A'\) has codimension at least two, since its full
u-fibre belongs to Z. Empty-boundary Vojta on the surface after
resolving it bounds
\(\sum_q a_q\log q\) by an arbitrarily small multiple of
\(\log D\) plus a constant. Again any proper exceptional subsets
give only finitely many labels.

If the remaining sum \(\sum_q(b_q-a_q)\log q\) exceeds
\(\epsilon'\log D\), the numbers \(b_q-a_q\) specify divisors
of the preceding integer of size \(D^{O(1)}\). There are
\(D^{o(1)}\) choices by the ordinary divisor bound.
At a prime with \(b_q>a_q\), take a coefficient-primitive equation
after removing \(q^{a_q}\) and let d be a fixed upper bound on the
degrees in u. The congruence requires u to lie in at most d residue
classes modulo \(q^{\lceil(b_q-a_q)/d\rceil}\). Indeed factor over
the algebraic closure of the local field and use the Gauss norm
one. At an integral argument the order is a sum of the orders of
distances to the integral roots. One of them is at least
\((b_q-a_q)/d\), and the rational integral arguments in such a ball
form at most one class. For constant equations a positive residual
order is impossible. The product modulus exceeds
\(D^{\epsilon'/d}\), and the number of combined residue choices
is \(D^{o(1)}\). Passing from u to \(\Lambda\) costs at most the
factor \(57w m^2=O(\log D)\) in modulus. The number of integers in
the dyadic interval satisfying these congruences, summed over the
boundedly many lifts and \(O(\sqrt{\log D})\) possible labels,
is \(O(D^{1-\epsilon'/d+o(1)}+D^{o(1)})\). This proves (6).

## 6. The remaining rational functions of u

Work on the product in Section 4, or on just the u-line in the
fixed-label case. Over the geometric function field of \(A'\)
the rational map t has positive degree h in u, by parity at u=0
in (1). As before, \(o=2\) by Riemann–Hurwitz after adjoining a
square root of u. Put \(v=uT\), and choose a fractional linear
coordinate Z on the t-line taking the two odd marks to 0 and
infinity. Then \(Z(t)/v\) is square in the geometric rational
function field in v.

Consider the reduced divisor B of all simple components over the
s usable marks, dominant over \(A'\), which are neither at u=0 or
infinity nor the corresponding graph \(uT=f_i\). Denote its degree
in u by b. By (6), resolving the boundary
\(B+\{u=0,\infty\}\) and all relevant codimension-two
indeterminacy, singularity and intersection loci costs at most
\(O(\epsilon\log D)\) in heights outside the stated prime
exceptions. The loci on B where t does not give a simple contact
or the indicated graph is also met are all codimension at least
two on the product. The same holds for the intersection with the
two u-fibres. Thus the truncated count on B is at most
\(h_B/2+O(\epsilon\log D)+O_\epsilon(1)\) by (2), after including
the trace and label errors. Hits at \(\Lambda\) coming from
\(u=0\) are either covered by the codimension-two losses or
impossible at a simple unit value of F. On the u-line alone,
distinct boundary points are disjoint at all good places and no
codimension-two argument is necessary.

The reduced-boundary Vojta lower height here is \(h_B\) up to
the stated losses, since the canonical divisor of the abelian
surface is zero and the u-line canonical class cancels the two
unit-coordinate marks. The truncated cost of the latter is at most
\(\log\Lambda+O(\log|m|+1)\). The Vojta exceptions project to
proper subsets of \(A\times\mathbf P^1_u\), since
\(A'\to A\) is finite. We obtain
\[
          b U-O(1)\le h_B
             \le 2\log\Lambda+O(\epsilon\log D)+O(\log\log D).
\]
The left inequality follows by splitting the line bundle of B on
the product. The part from \(A'\) has an effective representative,
by restricting to a general constant u. Its height is bounded
below outside a proper subset. All fixed multiplicative losses
in the small errors can be absorbed by decreasing \(\epsilon\).
It follows that \(b\le2\).

The r fibres of t have at least \((r-4)h+4\) simple preimages in all.
At most two are at 0 and infinity, and at most s can be shared.
Consequently
\[
                         b\ge (s-2)(h-1).
\]
Since \(s\ge3\), only the following cases remain.

* For \(h=1\) at least one usable mark is shared, since both odd
  marks already account for 0 and infinity. As
  \(Z(t)\) equals a scalar times v or its reciprocal, this fixes
  the scalar over the constants.
* For \(h=2\), parity makes 0 and infinity simple preimages of
  the same odd mark, with the other odd fibre wholly ramified.
  Thus at most one of the s usable fibres can be ramified. Their
  simple preimages number at least \(2s-2\), so at least two
  are shared. After possibly inverting Z write
  \(Z(t)=a v/(v-c)^2\). The two prescribed pairs
  \((f_i,Z(t_i))\) determine only finitely many \((a,c)\).
  Indeed dividing their equations and taking either square root
  gives a linear fractional equation in c at distinct arguments.
* For \(h=3\) we must have \(s=3\), and equality in the count
  requires three shared marks. After possibly inverting Z, the
  function is \(Z(t)=v g(v)^2\) with g of degree one. To see the
  degree claim, the odd zero and odd pole are respectively at
  0 and infinity. Removing these simple orders leaves one double
  zero and one double pole counted with multiplicity. The three
  shared pairs prescribe g at three distinct arguments up to
  finitely many square-root choices, so g is defined over the
  constants.

In each case distinct shared marks have distinct arguments since
the rational map has only one value at each argument. We have
proved (3), with a finite list determined solely by the curve and
marks. The order of \(f(\psi(v))\) at zero is odd by (1).
Any candidate not rationally defined gives only finitely many
rational v values. These, as well as the fixed-value omissions,
are excluded by the odd \(\Lambda\)-valuation for every large
\(\Lambda\). This completes the cover assertion.
