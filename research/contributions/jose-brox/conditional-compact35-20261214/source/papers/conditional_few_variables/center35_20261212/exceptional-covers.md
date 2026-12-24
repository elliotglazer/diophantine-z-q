# The finite covers in the moving threefold argument

**12 December 2026.** The [plane and threefold argument](mass.md)
uses this reduction after its comparison blowup. All covers and
rational maps here are fixed before the choice of the rational
coefficient \(k_*\) and the large prime \(\Lambda\). We use the
[main proof](README.md)'s fixed-field Vojta convention.

## 1. Statement

Write \(A=\operatorname{Res}_{K/\mathbf Q} E_1\) for the abelian
surface in the height argument, and let
\[
 a_m=[(m-1)/2]R_1,\quad S_m=h_Z(a_m),\quad
 u=k_*\Lambda/m^2,\quad U=h(u).
\]
Here m is the signed nonzero odd label, denoted n in the height
argument, and \(k_*\) is fixed and nonzero. We use that Z is ample,
\(S_m\asymp m^2+O(1)\), and every infinite subsequence of the
\(a_m\) is Zariski dense by simplicity over the rationals and
Mordell–Lang. In particular any projection to a fixed nonzero
geometric abelian quotient of A has positive quadratic height
coefficient on this orbit.

Let Y be one of the moving threefolds. Suppose a fixed threefold
maps generically finitely and dominantly both to Y and to
\(A\times\mathbf P^1_u\), compatibly with the projection to A.
Consider rational points above \((a_m,u)\) with
\(D\le\Lambda\le2D\). Work throughout on common dense opens.
Any omitted proper subvariety has proper projected closure in
\(A\times\mathbf P^1_u\). By Section 2 these projected exceptions
involve only finitely many fixed labels or \(O(\sqrt{\log D})\)
possible primes. If a geometric component is not rationally defined,
its rational points lie in intersections with its distinct conjugates,
again of smaller dimension.

The following alternatives suffice.

* In the range \(S_m>C(1+U)\) for C sufficiently large, the
  geometric generic surface over the Stein curve of the u-map
  has finite étale normalization over A. Section 3 gives the
  lower height bound for any fixed effective divisor whose
  restriction pushes forward nontrivially to this normalization.
* For \(S_m\le C(1+U)\), outside \(o(D/\log D)\) primes and
  finitely many fixed labels, Section 4 reduces to fixed dominant
  rational maps
  \[
                     A'\times\mathbf P^1_u\dashrightarrow Y,
  \]
  with \(A'\to A\) finite étale. Section 5 makes the heights
  lost in resolving their codimension-two base loci arbitrarily
  small compared with \(\log D\).

Finitely many fixed labels here always refer back to the separate
fixed-label surface argument. Constants in all estimates may
depend on the fixed data.

## 2. Preliminary height reductions

Write \(U=h(u)\), so
\[
       \log\Lambda\le U\le\log\Lambda+2\log|m|+O_{k_*}(1).
\]
The lower bound follows from the odd order at \(\Lambda\).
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
  the finite-cover consequence of Kawamata and Vojta used in
  [Smooth 38](../smooth_trace38_20261212/README.md).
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

## 3. Effective divisors over the geometric generic abelian surface

In the étale case in Section 2 let \(A'\) denote the geometric generic
abelian surface with its finite étale map to A. On a smooth model
of the threefold dominating its finite normalization over
\(A\times B\), suppose an effective divisor D has nonzero
pushforward to \(A'\) on this generic fibre. Then off a proper
subset
\[
                h_D\ge c S_m-O_\epsilon(U+1)-\epsilon S_m       \tag{1}
\]
for some fixed \(c>0\) and arbitrarily small \(\epsilon>0\).
Here D denotes a divisor independently of the size parameter.

Indeed the generic pushforward is ample on a nonzero quotient
up to pullback. This quotient direction comes from a fixed quotient
of A up to isogeny. Explicitly, the image of the connected
stabilizer under the finite étale map is a constant abelian
subvariety of A over a fixed number field. Use the resulting
quotient \(\beta\) of A. The composition from \(A'\) to that
quotient differs from an isogeny on the smaller abelian quotient
by a translation, which does not affect ampleness. Thus a
positive multiple of the generic pushforward minus the pullback
of a fixed ample divisor there has a section. Descend the
section and spread it out as in Section 2. This gives
\(c S_m-O(U+1)\) as a lower bound for the full pullback height,
since the quotient height at \(a_m\) has positive quadratic coefficient.

The finite normalization is étale over \(A\times B\) above a
nonempty open of B. Over this open, every horizontal divisor
exceptional for the resolution occurs positively in the ramification
divisor for the generically finite morphism to \(A\times B\).
The total canonical divisor equals the pullback of the base
canonical divisor plus this effective ramification. The base term
has height \(O(U+1)\). Therefore empty-boundary Vojta on the
resolution and the ample height bound of Section 2 give an upper
bound \(\epsilon S_m+O_\epsilon(U+1)\) for the height of any
fixed effective sum of these exceptional divisors. Vertical terms
cost \(O(U+1)\) by comparison with full fibres. The difference
between full pullback and the strict transform is covered by
these bounds, proving (1).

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
This follows by evaluation of fixed rational functions at \(a_m\).
Substitute \(u=k_*z/m^2\) and again clear denominators. The
coefficient bound remains \(D^{O(1)}\), since \(m^2=O(\log D)\).
The new argument \(z=\Lambda\) is an integer.

We recall a convenient elementary determinant bound. Apart from
\(o(D/\log D)\) values over all these m, a rational point y above
the integer z under consideration must belong to a component of
degree one in y over \(\mathbf Q(z)=\mathbf Q(u)\). Indeed
multiply y by the leading coefficient of the substituted
polynomial evaluated at z and use the monic transformed polynomial in the resulting variable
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
              z^i Y^j,\qquad 0\le i\le N,\quad 0\le j<d,
             \qquad b=(N+1)d .
\]
Any determinant of b evaluation rows is divisible by
\(p^{b(b-1)/2}\). The implicit function expansion in the one
variable z about a point in the class converges at all points in
that class with integral coefficients. Multilinearity of the
determinant requires distinct powers, whose orders sum to at least
\(b(b-1)/2\). Its absolute value is at most
\[
       b!\,(2D)^{bN/2}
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
as rational functions in u, on the relevant open. In particular the recovered point of the
threefold gives a rational map to Y in the variable u. The same
holds generically on each contributing component after
stratifying the root data. Indeed all required equations then
hold by rational substitution in the generic function field.
An identity making an excluded denominator zero cannot hold
for a specialization counted on the common open.

Nondominant images in A yield only finitely many labels.
A ramified finite normalization over A has nondense rational
points by the same Kawamata–Vojta consequence as before, and
proper images in A again give only finitely many labels.
Thus the remaining root data lie on finitely many fixed étale
covers \(A'\to A\). The corresponding rational maps
\[
                    A'\times\mathbf P^1_u\dashrightarrow Y
\]
are dominant since they factor through the original threefold
and are dominant over \(A\times\mathbf P^1_u\).
All omitted proper sets are treated as in Section 2.

## 5. Codimension-two sieve

Write \(a'_m\) for a rational lift of \(a_m\) to \(A'\).
For a fixed closed subscheme \(\mathcal Q\) of codimension at least two in
\(A'\times\mathbf P^1_u\), and any fixed \(\epsilon>0\), after
discarding \(o(D/\log D)\) primes and finitely many separately
treated fixed labels we have
\[
                h_{\mathcal Q}(a'_m,u)\le\epsilon\log D+O_\epsilon(1).
                                                                    \tag{2}
\]
Here \(h_{\mathcal Q}\) is the height of the exceptional divisor of the blowup
of the ideal. The coefficient constant in \(U=\log D+O(\log\log D)\)
is uniform. It suffices to treat the rational union of the conjugates
of any fixed geometric scheme and a fixed projective embedding.

The projection of \(\mathcal Q\) to \(A'\) is proper. At fixed places including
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
for \(a'_m\) and homogeneous equations of \(\mathcal Q\), bihomogeneous in the
two groups of variables. Their local contribution is the minimum
\(b_q\) of the orders at \((a'_m,u)\), evaluated in homogeneous
coordinates
\([k_{*,1}\Lambda:k_{*,2}m^2]\) with
\(k_*=k_{*,1}/k_{*,2}\). These are primitive at the primes under
consideration, since \(m^2=O(\log D)\) and fixed primes are
excluded.
This minimum is bounded by the order of a fixed nonzero integer
depending on \(a'_m\), of size \(D^{O(1)}\). Indeed a polynomial
vanishing on the projected support has a fixed power in the ideal
sheaf on the product. Evaluate that power at \(a'_m\) and omit its
proper zero locus. These statements follow also by a finite
projective chart cover, after excluding fixed primes.
Let \(a_q\) be the minimum of the orders of the coefficients in u
of the equations evaluated at \(a'_m\). The common coefficient
locus on \(A'\) has codimension at least two, since its full
u-fibre belongs to \(\mathcal Q\). Empty-boundary Vojta on the surface after
resolving it bounds
\(\sum_q a_q\log q\) by an arbitrarily small multiple of
\(\log D\) plus a constant. Again any proper exceptional subsets
give only finitely many labels.

After substituting \([k_{*,1}z:k_{*,2}m^2]\), let \(a'_q\) be
the minimum order of the coefficients in z. For a common upper
bound d on the degrees,
\[
           0\le a'_q-a_q\le 2d\,v_q(m).
\]
The added cost summed with logarithmic weights is
\(O(\log\log D)\). If the remaining sum
\(\sum_q(b_q-a'_q)\log q\) exceeds \(\epsilon'\log D\),
the numbers \(b_q-a'_q\) specify divisors
of the preceding integer of size \(D^{O(1)}\). There are
\(D^{o(1)}\) choices by the ordinary divisor bound.
At a prime with \(b_q>a'_q\), take a coefficient-primitive
equation after removing \(q^{a'_q}\). The congruence requires
\(z=\Lambda\) to lie in at most d residue classes modulo
\(q^{\lceil(b_q-a'_q)/d\rceil}\). Indeed factor over
the algebraic closure of the local field and use the Gauss norm
one. At an integral argument the order is a sum of the orders of
distances to the integral roots. One of them is at least
\((b_q-a'_q)/d\), and the rational integral arguments in such a ball
form at most one class. For constant equations a positive residual
order is impossible. The product modulus exceeds
\(D^{\epsilon'/d}\), and the number of combined residue choices
is \(D^{o(1)}\). The number of integers in
the dyadic interval satisfying these congruences, summed over the
boundedly many lifts and \(O(\sqrt{\log D})\) possible labels,
is \(O(D^{1-\epsilon'/d+o(1)}+D^{o(1)})\). This proves (2).

For a fixed resolution of a rational map from this product, the
effective exceptional divisors contracted into codimension at least
two have heights bounded by the same kind of error. Indeed take
the reduced union of their centers, resolve its ideal if necessary,
and compare the full exceptional pullback with that effective
sum after multiplying by a fixed constant. Any new proper
omissions project to proper subsets of \(A\times\mathbf P^1_u\).
Thus (2) also bounds the loss between the pullback of a
pushforward divisor on the product and its strict transform.
