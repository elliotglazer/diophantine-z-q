# Plane and threefold argument for the central chart

12 December 2026. This is the height argument for
[the central chart](README.md). It treats the full-dimensional
case, the near-equality sieve and the moving threefolds. The
[split-prime argument](split.md) excludes every fixed proper
plane subset in the finite list produced here. All Vojta calls
have the fixed-field reduced-boundary truncated meaning used
in [Plane 36](../plane36_20261212/README.md). The largest dimension
is four.

## 1. Inputs and notation

Use the central equations with \(W=2X+1\ne0\), \(\ell=k_*\Lambda\)
and \(Q=W^4/t^2\). Here \(k_*\) can be any fixed nonzero rational
chosen after the exceptional data, and \(\Lambda\) is the large
prime. Write \(n\) for the odd nonzero center label and
\(C=[n]R+\tau\), \(\tau=O,T_0\). The reference and moving choices
give one fixed sign in comparisons throughout the tuple. Absorb
this sign in n by changing the center point to its negative when
necessary. The sign of t may also be chosen for consistency. The
contact divisor contains both signs of each equation, so this is
harmless. In particular we need only
\[
                  W\equiv n\bmod l
\]
at ordinary comparison primes. The height estimates also hold for
either sign with the original point unchanged.

Use
\[
  x=A/\ell,\qquad F=W^2/(k_*\Lambda t),\qquad
  D_{i,\sigma}: 1+2\alpha_i x-\sigma F=0
       \quad(1\le i\le3,\ \sigma=\pm1).
\]
Take homogeneous coordinates \([x:F:G]\), with \(G=1\) affine.
Denote by N the line \(F=0\). The six \(D_{i,\sigma}\) are called
primary lines. Write
\[
 x_i=-1/(2\alpha_i),\quad P_\pm=(0,\pm1),\quad
 Q_i=(x_i,0).
\]
Use distinct nonzero shifts with no two opposite and the
separations indicated in Section 4. For example
\((\alpha_1,\alpha_2,\alpha_3)=(1,3,7)\) works. The only triple
points of the eight lines are the five displayed points. Indeed a
pair of same-sign primaries meets at one of \(P_\pm\). Opposite
primaries of the same index meet at the corresponding \(Q_i\).
The remaining opposite pairs meet neither N nor G.

Assume \(v_\Lambda t=0\) and \(v_\Lambda(\chi)\) odd, with
\[
 \chi=\kappa_B\alpha_1\alpha_2/\alpha_3 .
\]
For the first condition one may take \(\Lambda\equiv3\bmod8\) and
\((7/\Lambda)=1\), off the fixed support. The group on the inert
residue field is \(E[\Lambda+1]\) since d is a square there and
Frobenius squared at \(\Lambda\equiv3\bmod4\) is \([-\Lambda]\)
on the untwisted curve. Its 2-primary part has exponent four.
The abscissa of R is nonsquare by its norm \(-1\), so R is not
a double. Its order is divisible by four. Thus neither \([n]R\)
nor its translate by a two-torsion point can reduce to a point
of order dividing two when n is odd. This gives the asserted
unit by the center source formula. In particular \(v_\Lambda F\)
is odd and \(h(F)\ge\log\Lambda\).

The following two consequences of the gate suffice.
* At ordinary good primes where \(W,F\) are units and the center
  avoids its exceptional torsion divisors in both slots, a simple
  hit of just one primary line with \(G\) a unit and off the triple
  points gives the comparison. Omit a fixed finite set of places.
* At \(\Lambda\) the gate excludes odd \(v_\Lambda(AB)\). The local
  profile proof is separate. By (5) of [Carrier](carrier.md) this forces
  an odd sum of the six primary orders, computed in a primitive
  projective frame. Indeed
  \(4\alpha_i A N_i=\ell^2(1+2\alpha_i x-F)(1+2\alpha_i x+F)\),
  and clearing a common projective denominator changes the total
  order by an even number.

If a primary line holds identically we have \(B=0\) or two primary
lines simultaneously, assuming \(A\ne0\). This proof presupposes
the nonvanishing conclusions of [Carrier](carrier.md).
The two-line possibility and \(A=0\)
give fixed F values, excluded by \(h(F)\ge\log\Lambda\).

## 2. Carrier heights

The carrier is the abelian surface
\(\mathcal A=\operatorname{Res}_{K/\mathbf Q}E_1\), using a proof
point \(H_c=[(n-1)/2]R_1\) and the finite alternatives for \(\tau\).
It is isogenous over the rationals to the simple surface of
[Smooth 38](../smooth_trace38_20261212/README.md). Every infinite subsequence of labels is Zariski
dense by Mordell–Lang. The divisor of the center norm t has the form
\[
        (t)=Z_1+Z_2-2P_1-2P_2=:Z-2P .
\]
Here each \(Z_i\) is the reduced union of four parallel elliptic
fibers and \(P_i\) the reduced union of two in the same direction.
The sets in each direction are disjoint. The two directions are
exchanged by conjugacy, have self-intersection zero, and intersect
one another positively. This is the pullback of the divisors
of the factor functions through the degree-two étale maps in
[Carrier](carrier.md). The sum Z is ample. Use
\[
 S=h_Z(H_c),\quad H_s=h([x:F:1]),\quad H=h(F),\quad V=h(W).
\]
Changing the sign of the label only changes the proof point by an
inversion and a fixed translation. In all cases \(n^2\ll S+1\).
We write \(\epsilon\) for arbitrarily small positive losses, shrinking
the initial errors whenever needed.

Outside any prescribed fixed finite support, the ordinary primes
at which the order of t is exactly one have total logarithmic
weight at least
\[
                        S-\epsilon S-O_\epsilon(1).             \tag{1}
\]
Indeed reduced-boundary Vojta on \(\mathcal A\) for Z bounds the
excess of its height over truncated count by the indicated error.
One may resolve conjugate crossings over a splitting field with
the usual normalized local counts. Discard intersections with P at
the same small cost. These intersections are finite and the height
of their exceptional divisors is at most \(\epsilon S+O_\epsilon(1)\)
by empty-boundary Vojta after blowing up the finite set on an
abelian surface with trivial canonical divisor. The proper exceptional
sets give only finitely many labels, absorbed in the constants.
The same reasoning discards simultaneous exceptional torsion
incidences from distinct slots. We have
\[
 h(t)\le S+O(1),\qquad h(t)=S+O(\epsilon S)+O_\epsilon(1)
\]
by the positive part of its divisor and (1). These assertions need
no sign or archimedean lower bound for t.

Every prime of (1) gives odd order of F and \(\Lambda\) is another,
distinct from all of them. Therefore \(S+\log\Lambda\le
2H+\epsilon S+O_\epsilon(1)\), in particular \(S\ll H+1\).
Further,
\[
 2V\le H+S+\log\Lambda+O(1),\qquad
 V\le H+\epsilon S+O_\epsilon(1).                               \tag{2}
\]
For the second inequality use \(W^2=F k_*\Lambda t\) and the
cancellation in the height of a product at primes where the
valuations have opposite signs. The unit-depth positive primes of
\(k_*\Lambda t\) have total weight at least
\(S+\log\Lambda-\epsilon S-O_\epsilon(1)\) by (1). The ones where F
has positive order weigh at most H. At every remaining prime F has
negative order, saving one logarithmic unit in the first inequality.
This proves (2), and also gives the stronger first bound with the
saving \(\log\Lambda\) whenever \(v_\Lambda F<0\).

## 3. The first Vojta calls

Blow up the five triple points. Mark the strict transforms of all
eight lines and the three exceptional curves over \(Q_i\).
The two exceptional curves over \(P_\pm\) are not marked. Write
\(L_x\) for the strict transform of \(x=0\). If \(\mathcal H\) is the
original hyperplane class, then
\[
             2K+D=2\mathcal H-E_+-E_-=\mathcal H+L_x ,
\]
since \(x=0\) passes through the two \(P_\pm\) and none of the \(Q_i\).
The primary directions on the unmarked exceptional curves give
finitely many fixed points on just one marked component. Blow up
these points as well, writing \(E_0\) for the extra exceptional
divisor, \(X_s\) for the resulting surface, \(D_s\) for the full inverse
of the preceding boundary. This is a reduced normal crossing
divisor and
\[
          2K_{X_s}+D_s=\mathcal H+L_x+2E_0.                     \tag{3}
\]
Use the pullback interpretation for \(L_x\).

At any simple marked hit at a good place away from \(E_0\), the
component is either a source marker (strict transform of N or G,
or one of the exceptional divisors over \(Q_i\)) or a good primary.
A simple source hit gives order \(1\) or \(-1\) of F. A simple primary
hit is on the original affine chart off the source and all the triple
points. At \(\Lambda\) a simple marked hit is impossible. Indeed the
odd order of F requires at least one source marker, and the odd
primary sum requires a strict primary marker, unless the point is
over \(P_\pm\), where F is a unit. The exceptional multiplicity at
\(Q_i\) in the primary sum is two. Thus there are at least two
marked orders at \(\Lambda\).

Apply twice truncated Vojta on \(X_s\times\mathcal A\) with boundary
\(D_s+Z+P\), then subtract the full height of this divisor. The
local term is \(2{\bf1}_{j>0}-j\) for total marked order j.
At isolated simple Z hits a source marker must be present, a
contradiction, and likewise at isolated source hits a Z hit is
required off the fixed support and \(\Lambda\). These statements
follow from parity in \(W^2=F k_*\Lambda t\), using the small
simultaneous-incidence exceptions of Section 2 if necessary.
An isolated P hit costs at most \(h_P+O(1)\) in total, canceled by
the same term in the lower bound. At an isolated primary hit the
absence of both Z and P makes W a unit, so there is no denominator
or numerator deletion needed for the gate. A simple hit at an
extra auxiliary point costs at most \(h_{E_0}+O(1)\).
Write \(\mathcal R\) for the total weight of the remaining good
primary comparison hits at ordinary primes. For a false input
\(W\ne n\), we have
\[
              \mathcal R\le h(W-n)+O(1)
                   \le V+\log(1+|n|)+O(1).
\]
With the ample or big height errors absorbed using Section 2 we
therefore obtain outside a proper exceptional set
\[
     H_s+h_{L_x}+h_{E_0}+S\le\mathcal R+\epsilon H_s+O_\epsilon(1).
                                                                    \tag{4}
\]
The separate surface call on \(X_s\) gives the same inequality
without S for a fixed label, omitting the fixed support of its
carrier divisors at a cost depending on that label only.

Make both first calls with the three shifts fixed. Neither model,
its boundary, nor its exceptional set depends on \(k_*,\Lambda\) or
on the auxiliary primes used in the split-prime argument. Make the calls with the
minimal fixed support. Removing further finite places from a
truncated count only costs a constant after they are chosen. Keep
the proper plane projections in a finite list for that argument.
In particular no genericity over a parameter extension or degree
bound on the curves is needed.

## 4. The small-label sieve

Take \(\delta=10^{-5}\) and work in \(D\le\Lambda\le2D\), writing D
only here as a positive real bound. We give the sieve in a form
also used below. Suppose
\[
 H_s\le\mathcal R+\epsilon H_s+O_\epsilon(1),\qquad
 S\le10^{-2}\delta H_s+O(1).
\]
These include (4) and the separate fixed-label call by (2), after
shrinking the errors. By the two inequalities of (2) we have for
large D, with errors chosen sufficiently small,
\[
 \log\Lambda\le H\le H_s\le(1+\delta)\log D,\quad
 S\le\delta\log D,\quad \mathcal R,V\ge(1-2\delta)\log D.
\]
We can also take \(V\le(1+2\delta)\log D\) and
\(h(k_* t)\le2\delta\log D\). The saving at \(\Lambda\) in (2) rules
out negative order of F there. Hence \(v_\Lambda F=1\) and
\(v_\Lambda W=1\). The odd primary sum forces reduction to a
\(Q_i\), since at the pencil origin \(N=G=0\) all six primary
forms are units and at other points on N off the \(Q_i\) the same
holds. In particular with \(y=(x-x_i)/F\) one has
\[
        h(y)\le 2\delta\log D
\]
by the common factor \(\Lambda\) in the two linear forms after
clearing the fixed denominator. Put
\[
       W=\Lambda b/d,\qquad d>0,\quad\gcd(\Lambda b,d)=1 .
\]
Then \(0<|b|\le D^{2\delta}\), \(d\le D^{1/2+3\delta}\), since
\(F=\Lambda b^2/(k_*t d^2)\) and the cancellation of \(d^2\) in
this expression is bounded by the height of \(k_*t\). The label n
has \(O(\sqrt{\log D})\) choices.

At a counted comparison prime, off the small support of
\(k_*t\), the denominator of y, and the fixed coefficients,
the numerator of one of
\[
 L_{j,\sigma}=(1+2\alpha_j x_i)d\,k_*t
                    +(2\alpha_j y-\sigma)n b                 \tag{5}
\]
vanishes modulo the prime. Indeed W is a unit, so neither b nor d
is divisible there and \(F=W b/(d k_*t)\). This leaves a product
of distinct primes of size at least \(D^{1-10\delta}\).
If none of (5) is zero, the product is one of \(D^{o(1)}\) divisors
of the product of their cleared numerators, an integer of size
\(D^{O(1)}\). It fixes \(\Lambda\) in a single residue class by
\(\Lambda b\equiv nd\). The choices for \(n,i,b,d,y\) number at most
\(D^{1/2+9\delta+o(1)}\) by the elementary count of rationals
of bounded height. Thus at most \(D^{1/2+19\delta+o(1)}\) integers
\(\Lambda\) occur.

If one of (5) is zero it has \(j\ne i\), since otherwise a primary
line holds identically. The equation gives \(d\le D^{9\delta}\)
for large D. Among the four contacts with \(j\ne i\) choose one
whose intersection with \(x=x_i+yF\) is simple, off the other
contacts, off N and G and all the exceptional points, and with
\(L_{j,\sigma}\ne0\). To see that this is possible, the line
through \(Q_i\) cannot also pass through \(P_\pm\) without being a
forbidden primary. Among the four remaining contacts there is at
most one point at infinity. A coincidence away from infinity must
use different indices and opposite signs. The two possible such
coincidences have distinct slopes from \(Q_i\), and these slopes
differ from the four directions at infinity by our choice of shifts.
Explicitly, if
the other indices are j and k, the common slope for the pair
\((j,+),(k,-)\) is
\[
         \frac{\alpha_j+\alpha_k-2\alpha_i}
                      {2\alpha_i(\alpha_k-\alpha_j)}
\]
up to a simultaneous sign convention. The opposite pair has
the negative slope. For \((1,3,7)\) the respective positive
absolute values are \(1,1/18,5/14\), all separated from the
corresponding infinity slopes
\(\pm 1/(2\alpha_j),\pm1/(2\alpha_k)\). Thus at least two of
the four contacts are isolated simple ones. Vanishing of (5)
prescribes the one value \(F=nb/(d k_*t)\), excluding at most
one isolated point.

For the resulting contact clear denominators in
\[
 (1+2\alpha_j x_i)d^2 k_*t+
                    (2\alpha_j y-\sigma)\Lambda b^2 .          \tag{6}
\]
This is a nonconstant linear integer polynomial in \(\Lambda\) with
nonzero constant term. Its value is nonzero at every surviving tuple because the primary line does not vanish. Both coefficients may be bounded by
\(D^{40\delta}\) using the preceding bounds. Each prime occurring
to the first power in its value, outside the fixed support and
the supports of the fixed tuple and the indicated nonzero
incidences, gives a good simple hit. The carrier support can be
discarded here because it depends only on n and has logarithmic
weight \(O(1+n^2)\). The prime \(\Lambda\) cannot divide (6) by
the size of its nonzero constant term. All remaining simple prime
factors divide the numerator of (5), which is now nonzero.
Consequently the product of all primes occurring to the first
power is one of \(D^{o(1)}\) divisors of a fixed integer of size
\(D^{O(1)}\). The remaining factor is powerful up to sign. There are
\(O(B^{1/2})\) powerful integers up to B by the representation as
a square times a cube. Thus at most
\(D^{1/2+21\delta+o(1)}\) values occur for each fixed tuple, since
(6) is linear. The tuple count is at most
\(D^{15\delta+o(1)}\) in this case. This gives
\(o(D/\log D)\) primes in all cases.


## 5. Sorting the projections

Treat the irreducible components of the two first exceptional sets
and all proper omitted loci. Rational points on a non-rational geometric
component are contained in intersections with distinct conjugates of
lower dimension. A proper projection to \(\mathcal A\) gives only
finitely many labels by simplicity and Mordell–Lang, so use the
fixed-label surface call. Its remaining exceptions project to a
fixed proper subset of the plane. Any proper plane projection is
handled by [the split-prime argument](split.md), including such
projections in the reductions below. We keep all these closed
sets before choosing the auxiliary primes.

For a component of dimension at most two dominating \(\mathcal A\),
take its finite normalization over \(\mathcal A\) and work on a
common dense open. A ramified finite normalization has nondense
rational points by the usual Kawamata and Vojta argument of
[Smooth 38](../smooth_trace38_20261212/README.md), leaving only finitely many projected labels. In the
étale case the resulting geometric surface is abelian. Pull back
the rational function \(F t\). If it has a nonempty reduced odd
divisor, this divisor is ample over the rationals by simplicity.
The same resolution and reduced-boundary argument as in
[Plane 36 Mass](../plane36_20261212/mass.md) Section 4 gives
\[
          h_{\rm odd}\le \tfrac12 h_{\rm odd}
                            +\log\Lambda+\epsilon S+O_\epsilon(1).
\]
Indeed \(F t=W^2/(k_*\Lambda)\). Outside fixed support only
\(\Lambda\) permits odd order, and all losses at singular points
and intersections are paid by empty-boundary Vojta after resolving
their codimension-two ideal on the abelian surface. Hence
\(S=O(1+\log\Lambda)\). The \(O(\sqrt{\log D})\) possible labels
each have a bounded number of points in the finite fiber, and
each value of \(F t\) determines at most one large prime by its
squareclass. If the rational function has no odd component, adjoining
its square root is finite étale, so its specializations are unramified
off a fixed support by good reduction. This contradicts the required
odd order at \(\Lambda\). This handles the proper subvarieties
arising later on the remaining threefolds.

## 6. The two residual divisors

Let Y be a smooth projective resolution of a rationally defined
moving threefold, dominant by \(f:Y\to X_s\) and \(g:Y\to\mathcal A\).
Resolve all the supports together. Put \(D_d=f^*D_s\), with
reduced support \(D_r\). Write \(B_i^Z\) for the reduced sum of
components of \(D_r\) mapping to \(Z_i\), and similarly \(B_i^P\)
for \(P_i\). Let \(T_Z,T_P\) denote the reduced sums over Z and P
respectively excluding the components of \(D_r\). Use their union
as extra boundary, counting a common component only once. Over
a component common to \(T_Z,T_P\) the image lies in \(Z\cap P\),
so its height is at most \(\epsilon S+O_\epsilon(1)\) by the
simultaneous-incidence argument, enlarging the constant in the
chosen resolution. The same applies to the finitely many shared
incidences from different directions. Set
\[
        Q_i=g^* Z_i-B_i^Z,\qquad B_i=B_i^Z+B_i^P.
\]
As in [Plane 36 Mass](../plane36_20261212/mass.md) Section 5, \(Q_i\) are effective and
\[
       h_{Q_1}+h_{Q_2}\le h_{T_Z}+\epsilon S+O_\epsilon(1).     \tag{7}
\]
This follows by comparing the full height of Z with its truncated
count at good places. Every such hit is recorded by the reduced
sums at least once.

Take invariant differentials \(\eta_i\) vanishing on the elliptic
direction of \(Z_i\) and \(P_i\). Wedge the pullback of a logarithmic
top form of \((X_s,D_s)\) with \(g^*\eta_i\). Each map is nonzero since
the two conjugate directions would vanish simultaneously otherwise,
contrary to dominance and generic immersivity of the map to the
product. At each component in \(B_i\) the ordinary differential has
zero restriction to the component, so in the logarithmic sheaf
with boundary \(D_r\) it vanishes there. Therefore
\[
    D_i'\sim K_Y+D_r-f^*(K_{X_s}+D_s)-B_i
\]
is effective. The relevant comparison of their classes is
\[
 g^*(Z_1-Z_2)+B_1^P-B_2^P
             \sim(D_2'+Q_1)-(D_1'+Q_2).                       \tag{8}
\]

Apply twice truncated Vojta with boundary the reduced union
\(D_r+T_Z+T_P\), subtracting the height of \(D_d\) and the extra
reduced boundary. By (3) the lower bound up to the small loss at
common components is
\[
 H_s+h_{L_x}+2h_{E_0}+ h_{B_1}+h_{B_2}+
        h_{D'_1}+h_{D'_2}+h_{T_Z}+h_{T_P}.                     \tag{9}
\]
Only isolated simple hits in this weighted subtraction can make
positive contributions. An isolated \(T_Z\) hit requires either an
extra source marker, or a zero of t of higher order, or a
simultaneous-incidence exception. The latter two have arbitrarily
small total weight. An isolated \(T_P\) hit costs at most \(h_{T_P}\).
An isolated simple source marker with \(T_Z\) absent must meet
a shared \(B_i^Z\) by parity. An isolated primary that loses ordinary
comparison because of a carrier zero or pole, with no extra
boundary hit, is likewise charged to \(B_i\). Isolated primary
hits over the extra auxiliary points cost at most \(h_{E_0}\).
There is no isolated charge at \(\Lambda\). Thus
\[
 H_s+h_{L_x}+h_{E_0}+h_{D'_1}+h_{D'_2}+h_{T_Z}
       \le\mathcal R+\epsilon H_s+O_\epsilon(1).                \tag{10}
\]
In particular by (2), (7) and the upper bound for \(\mathcal R\),
\[
      h_{D'_1}+h_{D'_2}+h_{Q_1}+h_{Q_2}
                        \le\epsilon H_s+O_\epsilon(1).          \tag{11}
\]
If \(S\le10^{-2}\delta H_s+O(1)\) the sieve of Section 4 applies.
In the rest of the argument assume
\[
                      S\ge10^{-2}\delta H_s .                  \tag{12}
\]

## 7. Adding the comparison parameter

Use the proof coordinate \(u=k_*\Lambda/n^2\) on \(Y\times\mathbf P^1\),
marking also \(u=0,\infty\). On the good simple primary locus with
\(F,t,u\) regular units blow up
\[
                      D_d=0,\qquad u\, t F=1 .
\]
Here just one primary component of multiplicity one through the
point is used. Work off other boundaries and the auxiliary
points. The centers are smooth of codimension two on this open,
with unit derivative in the new parameter direction. Take their
closures and resolve all boundaries retaining the stated open
blowups. In the reduced total boundary omit the named exceptional
divisors of the open blowups. The log canonical divisor is at
least the pullback of the previous log canonical divisor on
the product. This is the normal crossing discrepancy inequality,
since each omitted exceptional has log discrepancy exactly one.
Twice Vojta, subtracting the same full pullback as in Section 6,
therefore still gives (9) as lower bound.

A simple comparison hit has \(W\equiv n\) and hence
\(u t F\equiv1\) off \(n k_*\Lambda\). The lifted point misses the
strict transform of the marked component. Thus \(\mathcal R\)
disappears from (10). The primes of n cost \(O(\log(1+|n|))\),
and there is no new isolated charge at \(\Lambda\) since the source
and primary markers are already present. The height of the new
parameter is at most \(H+O(\log(1+|n|))\). This gives
\(H_s\le\epsilon H_s+O_\epsilon(1)\) outside a proper subset.

The exceptions have dimension at most three. A proper image on
Y returns to Section 5. A proper projection to
\(\mathcal A\times\mathbf P^1_u\) gives finitely many labels or
\(O(\sqrt{\log D})\) discarded primes by [Covers](exceptional-covers.md)
Section 2. That argument uses only the height bound
\(h(u)=O(\log D+\log(1+|n|))\), the density and height of the
orbit, and the fact that fixed n and u determine \(\Lambda\).
The remaining components are generically finite over both Y and
\(\mathcal A\times\mathbf P^1_u\).

## 8. The generically finite threefolds

The finite-cover and height steps of
[Plane 36 Mass](../plane36_20261212/mass.md) Section 7
apply with the following details, recorded also to specify the
change from additive to multiplicative source.

For \(S>C(1+h(u))\) with sufficiently large fixed C, use the Stein
curve above the u-line and the geometric generic surface of the
finite normalization over the carrier product. Ramification over
the geometric generic abelian surface gives
\(S\ll1+h(u)\) by the Kawamata and Vojta argument of [Covers](exceptional-covers.md)
Section 2, outside a set with proper projection
to the base. Otherwise the geometric generic normalization is an
abelian surface \(\mathcal A'\) finite étale over \(\mathcal A\).
Pull back (8) on a resolution and push down to \(\mathcal A'\).
The pushforwards of the two effective divisors on the right cannot
both vanish. In fact the two classes \(Z_i\) are sums of parallel
fibers of different directions. The additional effective term
\(B_i^P\) pushes to a divisor supported over \(P_i\), hence is a
nonnegative sum in exactly the same direction as \(Z_i\).
The resulting difference is numerically nonzero by intersection
with either of the two elliptic directions. This is the reason
that adding the reduced pole divisor in Section 3 does not cause
a loss on these covers.

A nonzero effective pushforward on the geometric generic abelian
surface gives a height lower bound
\[
                  c_1 S-O(h(u)+1)-\epsilon S
\]
for some \(c_1>0\), as in [Covers](exceptional-covers.md) Section 3.
For clarity, work over a good open of the Stein curve where the
finite normalization is étale over the product with the carrier.
On a resolution, the horizontal exceptional divisor loss is
bounded by empty-boundary Vojta using the effective discrepancy
over that open. Vertical terms cost \(O(1+h(u))\). A nonzero
effective divisor on the generic abelian surface is ample on a
nonzero quotient up to pullback. The associated quotient direction
is constant after fixed constant extensions, up to isogeny from
a quotient of the original carrier. A multiple of the divisor
dominates the pullback of a fixed ample divisor there, with at most
a vertical cost after spreading out a section. The image of the
carrier orbit on that quotient has positive quadratic height
coefficient. This proves the claimed lower bound and contradicts
(11), (12) by the choice of C and the error.

In the other range \(S\ll 1+h(u)\) one has
\(|n|\ll\sqrt{\log D}\) and \(h(u)=\log D+O(\log\log D)\).
Use the primitive-generator determinant method in [Covers](exceptional-covers.md)
Section 4. In the specialization at each n
replace u by the linear expression \(k_* z/n^2\) and clear
denominators. The integer variable is now \(z=\Lambda\), so all
polynomial degrees are unchanged and coefficients still have size
\(D^{O(1)}\). In particular the determinant bound removes
\(o(D/\log D)\) primes outside components rational over the
parameter line. The rational sections are parametrized by finitely
many generically finite varieties over the carrier, by the
bounded-degree numerator and denominator test there. Proper
projections and ramified components leave finitely many labels.
The remaining cases are dominant rational maps
\[
                    \mathcal A'\times\mathbf P^1_u
                             \dashrightarrow Y
\]
with fixed \(\mathcal A'\) finite étale over the carrier.

Pull back and push forward (8) as above. At least one effective
pushforward to the product is nonzero on the geometric generic
abelian surface. Its height is at least \(c_2 S-O(1)\) off a proper
subset for some \(c_2>0\). Indeed the Picard group of the product
splits, the degree on the line factor is nonnegative, and the
restriction to a general constant abelian fiber is nonzero
effective. The conjugate sum is ample on the rationally simple
abelian variety, or one may again use the fixed nonzero quotient.
The codimension-two sieve in [Covers](exceptional-covers.md) Section 5
bounds the discrepancy between the full pullback and the effective
divisor on the resolution by
\(\epsilon\log D+O_\epsilon(1)\) outside
\(o(D/\log D)\) primes. To apply its integral polynomial estimate
use the same substitution \(u=k_*z/n^2\) as above. Here
\(n=O(\sqrt{\log D})\) and its support costs only \(O(\log\log D)\)
in the fixed-label arithmetic. This proves the contradiction to
(11), (12) also in this range.

Here is the order of the geometric choices. Fix the shifts and
make the first calls, then the comparison call of Section 7 on
the finite list of moving threefolds. Carry out the cover analysis
and determine the positive constants used in this section. Choose
the errors in (10), (11) last. Their new exceptions project to
proper subsets of Y, with the dimension-two and fixed-label
reductions of Section 5. All these models, including the
closed sets producing the finite list of plane projections,
are independent of \(k_*,\Lambda\) and the auxiliary primes. In
particular the rational-root parametrization over the u-line
precedes the substitution \(u=k_*z/n^2\) used in the arithmetic
estimate. Now impose the [split-prime conditions](split.md) for
that finite list. They introduce only fixed places and constants
into the later height estimates. The sieve in Section 4 and the
specialization and codimension-two sieves in [Covers](exceptional-covers.md)
exclude \(o(D/\log D)\) primes in a dyadic interval. The prime
number theorem in the prescribed progression therefore leaves a
suitable \(\Lambda\).
