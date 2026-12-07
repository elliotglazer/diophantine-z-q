# Specified 140-variable quartic, exponent 82

**Research candidate; not yet merged into main.** This is a continuation of Carbon's
141-variable construction at Antigravity commit
[6ad90e72](https://github.com/JoseBrox/diophantine-z-q_improvements/commit/6ad90e72ac7103cfc2079ddb9ec186fee9c8f418),
imported with attribution in [the adjacent package](../three_label_specified141_20261207/README.md).
It improves Carbon's coordinate reduction and effective endpoint. It inherits the
arithmetic inputs of the [142-variable construction](../three_label_specified_20261206/README.md);
the present review checks the reduction and numerical endpoint, not independently
every inherited arithmetic theorem.

## Quadratic reduction

Write \(z,Z\) for the inner and outer cover coordinates, \(q=(z-25/16)^3/(z(z-1))\),
and \(D=16Z-25\) (an expression, not a variable). Carbon's outer chart uses
\(U_1=1/D,\ M=4096Z(Z-1)/D^3,\ cM=S^2\), with the correction
\((1+q)h=Z-1,\ (1+q)(S-1)=h\).
Replace \(h,S,M,U_1\) by just three variables \(h'=Dh,\ S'=DS,\ M'=D^2M\).
The four replacement quadrics are
\[
 (1+q)h'=D(Z-1),\qquad (1+q)(S'-D)=h',
\]
\[
 DM'=4096Z(Z-1),\qquad cM'=S'^2.
\]
Every old solution lifts. Conversely the third equation forces \(D\ne0\):
at \(Z=25/16\) its right side is nonzero. Recover
\(h=h'/D,\ S=S'/D,\ M=M'/D^2,\ U_1=1/D\).
This gives every equation of Carbon's chart, **even if \(M'=0\)**. No division
by \(M'\) has been made. All other equations are unchanged under the coordinate
renumbering; the inverse of \(c\) is retained. The input remains coordinate 1.

The boundary argument of Carbon's [endpoint84](../three_label_specified141_20261207/endpoint84.md)
also applies. If \(M=0\), then \(Z=0\) or \(1\), and \(S=0\), hence
\((1+q)^2=1-Z\). The possibilities \(q=-1,-2\) are impossible:
with \(w=16z\), the respective monic cubics
\((w-25)^3-16qw(w-16)=0\) have no rational root, as checked at all
\(\pm5^j\), \(0\le j\le6\). The remaining case \(q=0,Z=0,z=25/16\)
makes every ordinary contact product square up to sign or zero, so
\(M_i=1\) for all three lists. The height bound and anchor below exclude it.
Thus away from this impossible boundary we recover the full original cover.
Integer completeness follows by transporting the inherited canonical witnesses
through the two coordinate reductions.

## Improved effective endpoint

Use the original ordinary exclusions
\[
 G=\{2,3,5,7,11,13,17,19,23,37,41,2399\},\quad
 L=\prod_{p\in G\cup\{193,311,359\}}p,
\]
and the exact constant
\[
 K=\frac{74712001}{10^6}2^{68}3^{16}5^{16}7^4 L^2
       \prod_{p\mid L}(1+1/p).
\]
As in Carbon's endpoint, the inherited effective estimate is
\(h(t_i)<8+K M_i^2 E(M_i)(52+\log M_i)\), with
\(E(m)=\prod_{p\mid m}(1+1/p)\); the same estimate includes exact-contact
branches. Here \(\log L<52\). Each prime factor of \(M_i\) is at least 29.
Since \(30^{96}<29^{97}\), for each such prime \(1+1/p<p^{1/96}\).
Consequently \(E(M_i)\le M_i^{1/96}\), including \(M_i=1\).
Also \(52+x\le52e^{x/52}\) for \(x\ge0\), and
\(1/96+1/52<1/32\). Thus with \(A=8+52K\),
\[
 h(t_i)< A M_i^{65/32}.
\]
Retain \(B^2<100\sum_i h(t_i)+5000\). At the even exponent \(N=82\),
the anchor of the 142-variable construction gives
\[
 \mu=165,\qquad P=193^{42}>2^{318},\qquad P\mid z,t,\Delta,\qquad B\ge P .
\]
The case \(M_i=1\) for all \(i\) is impossible by
\(P^2>300A+5000\). If the Pell residual \(\Delta\ne0\), the inherited
divisibilities \(M_i^4\mid\Delta\), \(\gcd(M_i,P)=1\), and
\(|\Delta|\le10B^3\) give
\[
 B^2<(300A+5000)(10B^3/P)^{65/128}.
\]
Raising to power 128 and using \(B\ge P\) gives
\(P^{126}<(300A+5000)^{128}10^{65}\). The strict reverse inequality
is checked exactly over integers, so \(\Delta=0\).

For nonzero rational input \(X\) retain the scalar estimate
\(h(\gamma)<2^{273} M(1+\log M)\) and Pell lower bound
\(\log B\ge PM(1+\log M)/8\) from the parent endpoint.
If \(I=|\operatorname{num}(\gamma-n)|\ne0\), then
\(M_i^2\le I\le2Be^{h(\gamma)}\). Since \(300A+5000<2^{312}\),
the aggregate estimate gives
\[
 B^{63/64}<2^{314}e^{65h(\gamma)/64},
 \qquad
 \log B<320+(65/63)h(\gamma)<2^{274}M(1+\log M).
\]
This contradicts \(P>2^{277}\). Hence \(\gamma=n\) and the inherited
integrality-reflection lemma applies. \(X=0\) is already integral.
The numerical inequalities, including the two cubics, are checked
by integer arithmetic in the builder.

## Reproduction and census

Run `node computation/three_label_specified140_20261207/build.mjs`
from the repository root. The script checks Carbon's pinned parent
expansion, applies the change, specializes at \(N=82\), and verifies
the complete generated system and polynomial. The core transformation,
integer endpoint inequalities and exact expansion were executed independently
in the reviewing session. The standalone script and full repository CI
have not been run in a complete local checkout in that session.

* 140 total rational variables including input; 118 quadratic residuals.
* The sum of their squares has degree 4, content 1, all coordinates in
  its support, and 2,277 nonzero monomials.
* Maximum coefficient bit length 2,578; 83,558 ASCII bytes of expanded polynomial.
* See [census.json](census.json), [system.json](system.json),
  [expanded-specified.txt](expanded-specified.txt).

This is a specified-member improvement on Carbon's 141-variable, \(N=84\)
candidate, not a claim that the 107-variable target has been achieved.
No assertion of optimality of exponent 82 is made.
