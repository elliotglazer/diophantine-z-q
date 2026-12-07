# Exact Mordell–Weil group of the norm-31 carrier

Put $K=\mathbf Q(\pi)$, $\pi=\sqrt2$, $\epsilon=1+\pi$, and $d=9+5\pi$.
For $E:y^2=x(x-d)(x+d)$ and $P=(7-5\pi,24-20\pi)$ one has, unconditionally,

$$
 E(K)=\mathbf Z P\oplus E[2],\qquad
 E[2]=\{O,(0,0),(d,0),(-d,0)\},\qquad \Sha(E/K)[2]=0.
$$

The included [exact verifier](check.py) needs only Python's standard library. Run
`python3 check.py` in this directory. All residue operations, square-root tests,
and comparisons of real algebraic numbers use integers.

## Full two-descent

Use the Kummer coordinates $(x,x-d)$ in $(K^\times/K^{\times2})^2$.
The special values at $(0,0)$ and $(d,0)$ are $(-1,-d)$ and $(d,1)$ respectively,
because $2=\pi^2$. They follow by taking the product of the two other root
differences in the vanishing coordinate. The complete two-descent map identifies
$E(K)/2E(K)$ with its image. The Selmer group consists of squareclass pairs in
the images of the same maps at every completion.
See [Jetchev, Theorem 1.4.1](https://people.math.harvard.edu/theses/senior/jetchev/jetchev_senior_thesis.pdf)
and [Cremona–Fisher–O'Neil–Simon–Stoll, *Explicit n-descent III*, §2](https://johncremona.github.io/papers/mcom2858.pdf).

Here $N(d)=31$, so $S=\{(\pi),(d)\}$ contains all finite bad places.
Outside $S$ the three roots are distinct modulo the prime. For integral $x$, at most
one factor has positive valuation, which must then be even. For nonintegral $x$,
all three factors have valuation $v(x)$, which is even by the equation.
The torsion images satisfy the same even-valuation conditions. Therefore each
Selmer coordinate has even valuations off $S$. The ring $\mathbf Z[\pi]$ is
norm-Euclidean (round both coordinates of a quotient to the nearest integers).
Its units are $\{\pm\epsilon^n\}$, as is also seen by scaling a positive unit into
$[1,\epsilon)$ and using its norm $\pm1$. Thus every coordinate is represented
uniquely by a product of $-1,\epsilon,\pi,d$ with exponents 0 or 1. In the
verifier these have bit values 1, 2, 4 and 8.

Both real embeddings of $d$ are positive. The signs of the two coordinates
must agree at each embedding. Exactly 64 of the 256 pairs survive. At $(d)$,
the residue is $\pi=23\bmod31$. A local squareclass is given by its valuation
parity and by the quadratic character of its unit after dividing out the
uniformizer $d$. The two torsion images generate four distinct local classes
because their valuation pairs are $(0,1)$ and $(1,0)$. These exhaust
$E(K_{(d)})/2$, of order four. This test leaves 32 pairs.

For the local image sizes used here, a sufficiently deep formal subgroup of
$E(F)$ for a $p$-adic field $F$ is additively isomorphic to an ideal of
$\mathcal O_F$ by the formal logarithm. The finite quotient contributes equally
to the kernel and cokernel sizes of multiplication by 2, by the snake lemma.
Hence $|E(F)/2E(F)|=|E(F)[2]|$ for $p$ odd, and
$|E(F)/2E(F)|=2^{[F:\mathbf Q_2]}|E(F)[2]|$ for $p=2$.

At $(\pi)$ this gives local image size 16. Hensel's lemma implies
$1+\pi^5\mathcal O_{K_{(\pi)}}\subset K_{(\pi)}^{\times2}$ since $v_\pi(2)=2$.
Modulo $\pi^5$ an element $a+b\pi$ is specified by $a\bmod8,b\bmod4$.
The squares of units have the two residues $(1,0),(3,2)$. Thus the verifier
represents a nonzero local class by its valuation parity and the least of the two
unit residues obtained on multiplying its stripped unit by $1$ and by $3+2\pi$.
The following local points generate the whole local image. The triples in the
table record that parity followed by the two unit residues.

| Source | First coordinate | Second coordinate |
|---|---|---|
| $(0,0)$ | $(0,5,2)$ | $(0,1,3)$ |
| $(d,0)$ | $(0,1,1)$ | $(0,1,0)$ |
| $x=-4$ | $(0,5,2)$ | $(0,3,3)$ |
| $x=3+3\pi$ | $(0,3,3)$ | $(0,3,3)$ |

For the last two rows the cubic has trivial dyadic squareclass, so the points
exist locally. Their four displayed images have 16 distinct products. Applying
all three local tests leaves the eight bit-mask pairs

$$
(0,0),(1,9),(2,10),(3,3),(8,0),(9,9),(10,10),(11,3).
$$

All eight arise globally. Indeed the two torsion classes have masks $(1,9)$ and
$(8,0)$, and $P$ has class $(3,3)$ because
$x(P)=-\epsilon^{-3}$ and $(x(P)-d)/x(P)=(8+5\pi)^2$.
These three pairs are independent and generate the displayed list. The
Selmer exact sequence now gives $\Sha(E/K)[2]=0$ and rank one.

## Torsion and primitivity

Good reductions at $(7,\pi-3)$ and $(17,\pi-6)$ have orders 8 and 20.
Direct point counts appear in the verifier. Prime-to-residue-characteristic
torsion injects at each place. Their orders and different residue
characteristics give $|E(K)_{\rm tors}|\mid4$, with equality by the known
two-torsion.

To prove that $P$ generates the free part, let $H_x$ be the absolute
multiplicative height of the abscissa and write
$\mathcal H(Q)=\lim_{n\to\infty}H_x(2^nQ)^{1/4^n}$
for $Q$ of infinite order. This is $\exp(2\widehat h(Q))$ for the usual
Néron–Tate normalization, and $\mathcal H(mQ)=\mathcal H(Q)^{m^2}$.
For a primitive projective pair $[X:Z]$ in $\mathbf Z[\pi]$,
duplication gives the forms

$$
 F=(X^2+d^2Z^2)^2,\qquad G=4XZ(X^2-d^2Z^2).
$$

At either real embedding, with $L=\max(|X|,|Z|)$ and $d_i$ the image of $d$,
one has $L^4\le\max(|F|,|G|)\le(1+d_i^2)^2L^4$.
Here both $d_i>1$ and $1+d_i^2>4$. The combined real upper factor in the
absolute height is $N(1+d^2)=1224$. A common finite prime divisor of $F,G$
must divide $2d$, by coprimality of $X,Z$ and the two forms. At $(d)$ the
common valuation is at most 4. If $d\nmid X$, then $F$ is a unit.
If $d\mid X$, $Z$ is a unit and the residue of $-1$ is nonsquare modulo $31$,
so $v_d(X^2+d^2Z^2)=2$. At $(\pi)$ the common valuation is at most 6.
If $X$ or $Z$ is a nonunit then $F$ is a unit. Otherwise the unit
$(X/(dZ))^2$ has residue $1$ or $3+2\pi\bmod\pi^5$ and adding $1$ gives
valuation 2 or 3. Consequently

$$
 \frac{H_x(Q)^4}{\sqrt{2^6 31^4}}
 \ \le H_x(2Q)\le 1224H_x(Q)^4.
$$

Iteration gives $H_x(Q)\le 2\cdot31^{2/3}\mathcal H(Q)$ and
$\mathcal H(P)\le 1224^{1/3}H_x(P)<44$, since
$H_x(P)^2=7+5\pi<16$. The previously proved Kummer independence excludes
$P=2Q+T$ for every torsion $T$. If the free index of $P$ had an odd divisor
$m\ge3$, then $P=mQ$ after absorbing a two-torsion summand into $Q$. Thus

$$
 H_x(Q)<2\cdot31^{2/3}\,44^{1/9}<32
$$

using $31^6\cdot44<16^9$. Moreover $Q$ has integral coordinates at every
finite place. Otherwise $v(x(Q))<0$ and $Q$ lies in the formal subgroup of
the displayed integral model, which is stable under multiplication by $m$.
Its nonidentity multiple $P$ would then have nonintegral abscissa.

It remains to enumerate integral $x=a+b\pi$ with $H(x)<32$. The exact bound
is $\max(1,|a+b\pi|)\max(1,|a-b\pi|)<1024$. In particular $|a|<1024$
and $|a^2-2b^2|<1024$, so the enumeration is finite with explicit
integer endpoints. There are 11,471 eligible abscissas and precisely four
with square cubic, namely $-d,0,d,7-5\pi$. For the square test, if
$u+v\pi=(h+j\pi)^2$, its norm is $t^2$ and $2h^2=u\pm t$.
The verifier tests both signs, the case $h=0$, and the resulting square
identity. Since the two nontorsion points in this list are $\pm P$, neither
can be a proper division point of $P$. This proves primitivity.

The [local Gaussian profile](local_profile.md) and [prime supplier](prime_supplier.md) give the finite preparation for the [first-order construction](../../contact_heights/ordinary_contact_conic_20261206/complete_source.md).
