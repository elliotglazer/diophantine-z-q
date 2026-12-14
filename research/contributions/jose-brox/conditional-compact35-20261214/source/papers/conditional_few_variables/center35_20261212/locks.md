# The two fixed-prime exclusions and auxiliary primes

Use \(a=W^2,\ E_c=d\lambda^2,\ D(D-a)=E_c^2\) and
\(Q=-\operatorname{Nm}(D)\), with the centered points and signed
functions of the carrier. Write \(\nu(0)=+\infty\) at the inert
places under consideration. The five matrix variables satisfy
\[
 BT=\gamma^2 A^2,\quad AG+BY_g=R^2,\quad TG+AY_g=V^2,
 \quad MR=J^2+\Phi,\quad NV=K_c^2+\eta\Phi
\]
where
\[
\begin{split}
 J&=\operatorname{Tr}(\alpha(u-f)),&
 M&=\operatorname{Tr}(\rho\alpha(u+f)),\\
 K_c&=\operatorname{Tr}(\beta(v-g)),&
 N&=\operatorname{Tr}(\beta(g+\lambda)),\\
 \Phi&=\mu A(B+T)+\xi(1+\Theta_0^2\operatorname{Nm}(E_c)+10c a^2).
\end{split}
\]
Take a fixed positive integer \(c\equiv1\bmod12\), coprime to 35.
At 3 and 5 impose
\[
 \nu(\mu)=-1,\qquad \nu(\xi)=-3,\qquad
 \nu(\gamma)=0,\qquad \eta\text{ a nonsquare unit}.
\]
Take \(\alpha,\beta\in K^\times\) integral at both and
\(\alpha\equiv\beta\equiv\theta\bmod 5\). For instance
\(\mu=1/(15\Theta_0),\ \xi=1/(15\Theta_0)^3,\ \eta=2\) with \(\Theta_0\) a squarefree product of primes greater than 7 have the stated local data.

## Common criterion

At any of the primes under consideration suppose \(AB\ne0\) and
\(s=\nu(A),\ e=\nu(B)-s\) with e odd. The terminal equations
and the inverse matrix imply
\[
                  \nu(R),\nu(V)>L=s-|e|/4.
\]
Indeed if one output is nonzero then
\(
 \nu(GY_g)=\min(4\nu(R)-e,4\nu(V)+e)+2s-2\nu(A^2-\gamma^2A^2)
\)
is odd, by the distinct parities in both inverse numerators.
If either \(\nu(R)-s-e/4\) or \(\nu(V)-s+e/4\) is negative,
their minimum m gives
\(\nu(GY_g)\le2s+4m<\min(2s,\nu(R)+\nu(V))\).
This would give the same finite odd order to the terminal value,
impossible. The stronger two bounds follow since neither difference
can be zero. If both outputs vanish they hold directly.

Suppose an integer h has the following properties.
* \(\nu(1+\Theta_0^2\operatorname{Nm}(E_c)+10c a^2)=2h\) and
  \(\nu(\lambda)\ge h\).
* At most one of \(u,v\) and at most one of \(f,g\) has order
  below h.
* For a pair \((u,f)\) or \((v,g)\) with just one entry below h,
  the corresponding projection J or \(K_c\) has exactly the order
  of that entry.

Then a solution is impossible. Indeed
\[
 t=\nu(\Phi)=\min(2s-|e|-1,2h-3)<2\min(h,L),
\]
with distinct parities. At least one of the two comparison rows
has right-hand order exactly \(\min(2j,t)\), where j is the order
of its projection. Simultaneous cancellation would require
\(\eta\) to be square in the residue field. For such a row write
m for the denominator order. This row has nonzero right side,
and the output bound forces \(m<t-L<h\). Thus at least one entry
of the pair has order below h. If exactly one does, the third
property yields \(j\le m\), and the output has order at most
\(\min(j,t-j)\le t/2<L\). If both do, the other pair has both
orders at least h. Its projection and denominator have orders at
least h. Its right side has order t, contradicting \(t<h+L\).
This argument includes zero entries and allows a vanishing
denominator in the other row until its right side is checked.

## The prime 5

First suppose \(W\lambda\ne0\) and
\(C=[m]R_{\rm ell}+\tau\) with \(\tau=(\pm d,0)\).
These are the two unwanted torsion classes. The contact identity
\[
 4\alpha_i A N_i=(2\alpha_iA+\ell)^2-Q
\]
and the nonsquare leading unit of Q imply \(AB\ne0\) and e odd
by the odd valuation of \(\kappa_B\alpha_1\alpha_2/\alpha_3\).
Here and below the same argument applies even when some shift
parameters are nonunits.

The reduction of \(R_{\rm ell}\) has order five. Thus C never
reduces to the origin or \((0,0)\). Write
\(\delta=\nu(S(C))\ge0\), so \(\nu(x(C))=0\),
\(\nu(\lambda)=\nu(W)-\delta\) and
\(\nu(D)=2\nu(\lambda)\le\nu(a)\).
Moreover \(\delta\) is the formal depth of \([2]C\), set to
zero for a nonformal point. This follows for example from
\(x([2]C)=(S(C)^4+4d^2)/(4S(C)^2)\).
Use \(h=\min(0,\nu(D))\). The first property follows since
\(10\equiv0\bmod5\) and
\(\Theta_0^2\operatorname{Nm}(E_c)=7(\Theta_0\operatorname{Nm}(\lambda))^2\)
has order \(2\nu(D)\) and nonsquare leading unit while
\(-1\) is square.

Two reference orders below h would make both observed odd points
formal, although they differ by the nonformal step
\([2]R_{\rm ell}\). Two moving orders below h would give two
formal odd points of depths strictly greater than
\[
      \nu(W)+\nu(\lambda)-h\ \ge\ \delta .
\]
Their difference \([2]C\) cannot have that depth. This proves
the second property.

For the third property write leading units in the basis
\((1,\rho)\) of \(\mathbf F_{25}\). Direct multiplication gives
\[
 \nu(S([5]R_{\rm ell}))=-2,\qquad
 5^2S([5]R_{\rm ell})\equiv4+4\rho\bmod5 .
\]
Every formal multiple has the same leading unit up to
\(\mathbf F_5^\times\), by the formal logarithm in the coordinate
\(-1/S\). Also \((1+3\rho)^2=1/\theta\bmod5\).
At a pole the unscaled signed root is therefore in the leading
direction \((1+3\rho)(4+4\rho)\) up to
\(\mathbf F_5^\times\), by its defining square.
When \(5\nmid m\), the slopes \(S([m]R_{\rm ell}+(d,0))\)
for \(m=1,2,3,4\) reduce respectively to
\[
             3+2\rho,\quad4+\rho,\quad1+4\rho,\quad2+3\rho .
\]
Replacing \((d,0)\) by \((-d,0)\) negates the slopes, so
there is one common direction. When \(5\mid m\), the leading
direction of \(S(C)\) is \(\rho\). Indeed translation by
\((\pm d,0)\) gives first derivative \(\pm2d\) for S in
the formal parameter at O, and \(d/(4+4\rho)\) is proportional
to \(\rho\) modulo 5.
Dividing by \(S(C)\) and allowing the extra rational factors of W,
we obtain the two possible directions
\[
                      \rho,\quad 1+4\rho
\]
for any of the four scaled entries of order below h. Multiplication
by \(\theta\) has nonzero trace on both, which proves the third
property.

The case \(W=0,\lambda\ne0\) has \(D=\pm d\lambda^2\) and
the same nonsquare class for Q. Use the same h. Both moving
signals vanish, and at least one of the references has order at
least h. Hence one entire row has denominator and projection of
orders at least h, already impossible. No assertion about a formal
leading direction of an arbitrary \(\lambda\) is needed here.

## The prime 3

Having excluded the bad torsion classes, suppose
\(W\lambda\ne0\) and m even. Then Q has nonsquare leading unit
at 3, giving e odd as before. The reduction of \(R_{\rm ell}\)
has order four with double \((-d,0)=(\rho,0)\) in the residue
field. Thus C reduces to a point of order dividing two. At O and
\((0,0)\) the function S has a simple pole. At \((\pm d,0)\)
it has a simple zero. Consequently \(\nu(\lambda)\ne\nu(W)\).
Use
\[
              h=\min(0,2\nu(\lambda),2\nu(W)).
\]
The orders of the terms in
\(1+\Theta_0^2\operatorname{Nm}(E_c)+10c a^2\) are respectively
\(0,4\nu(\lambda),4\nu(W)\). At most two are minimal, and the
leading units of all three are 1 modulo 3 since
\(\operatorname{Nm}(E_c)=7\operatorname{Nm}(\lambda)^2\).
The total order is therefore \(2h\). Every odd multiple is
nonformal, so all four scaled entries have order at least h since
\(\nu(W)+\nu(\lambda)\ge h\) and \(\nu(\lambda)\ge h\).
The criterion applies directly.

For completeness when \(\lambda=0\), all four signals vanish.
If \(D=a\ne0\) then \(Q=-a^2\), and the same prime-3
argument applies. When \(D=0\), assume \(\ell\ne0\) there
and the three shifts distinct. Then \(AP=\ell^2/4\), and
simultaneous zeros of two \(N_i\) are impossible. Also
\(B\ne0\) by \(BT=\gamma^2A^2\), so every \(N_i\ne0\).
Now \(4\alpha_i A N_i\) is a nonzero square, giving e odd
at 3 as before. Use the same h and conclude.

## Additional inert primes

Take \(\mu=1/(15\Theta_0),\ \xi=1/(15\Theta_0)^3\) and
\(\eta=2\). For a prime \(q\mid\Theta_0\) satisfying
\[
         q\equiv3\pmod8,\qquad (-10c/q)=-1,
\]
assume \(\nu(\gamma)=0\), with \(\alpha,\beta\) integral there.
On the remaining branch \(W\lambda\ne0\), any solution with
\(AB\ne0\) must satisfy \(\nu(AB)\) even.

Indeed \(\theta\) is nonsquare modulo q in the quadratic extension,
since its norm is \(-1\). An odd multiple of \(R_{\rm ell}\) cannot
be formal. Its abscissa has class \(\theta\), whereas the abscissa
of a nonzero formal point is a square by the formal slope expansion.
Thus all four unscaled signed roots are integral. Put
\[
 w=\nu(W),\quad l=\nu(\lambda),\qquad
 h=\min(0,1+2l,2w).
\]
We have \(l\ge h\) and \(w+l\ge h\). For the second inequality
use \(2w\le w+l\) when \(w\le l\) and
\(1+2l\le w+l\) otherwise. Every scaled entry therefore has
order at least h. The three terms of the correction have orders
\(0,2+4l,4w\), whose only possible tie is \(0=4w\).
In that case cancellation between \(1\) and \(10c W^4\) is
impossible since \((-10c/q)=-1\). Thus the correction has order
\(2h\). The common criterion proves the assertion, with no
restriction on the order of the coefficient \(\ell\).

## Additional split primes

Let \(q\mid\Theta_0\) split in K, with q greater than 7 and of
good reduction. Require \((-10c/q)=-1\), \(\nu_q(\gamma)=0\),
and integral \(\alpha,\beta\) at both places. Assume the
reductions of \(R_{\rm ell}\) have orders divisible by four at
both places. On the surviving branch \(W\lambda\ne0\) with
\(AB\ne0\) we again have
\[
                           \nu_q(AB)\equiv0\pmod2 .
\]
There is no restriction here on the orders or leading units of
\(\chi\) and \(\ell\).

Indeed for odd m, \([m]R_{\rm ell}\) has order divisible by four
in each residue field and remains of order greater than two after
translation by \(\tau\in\{O,T_0\}\). The center thus misses the
identity and every two-torsion point in both slots. Both
\(x(C), S(C)\) are units there. In particular \(t(C)\) is a
rational q-adic unit. Each reference and moving signed root before
scaling is integral in both slots, since the observed points have
odd labels. Put \(w=\nu_q(W)\) and \(h=\min(0,2w)\).
In each slot \(\lambda\) has order w and \(E_c\) has order
\(2w\). Every one of \(J,K_c,M,N\) has order at least h,
using the scale factors \(\lambda,W\lambda\).
The three summands in the correction have orders
\(0,2+4w,4w\). The only possible tie for the minimum is
\(w=0\), and then \(1+10cW^4\) is a unit. Thus the
correction has order \(2h\).

If \(e=\nu_q(B)-\nu_q(A)\) were odd, the same computation as in
the common criterion would give
\[
     t=\nu_q(\Phi)=\min(2s-|e|-1,2h-3)<2\min(h,L).
\]
In particular \(J^2+\Phi\) has order t and \(M\ne0\).
Thus \(\nu_q(R)\le t-h<L\), impossible. The residue class of
\(\eta\) is irrelevant at these primes.

For both kinds of auxiliary primes, the identity
\(4\alpha_i A N_i=(2\alpha_iA+\ell)^2-Q\) gives
\[
 \sum_{i,\sigma}\nu_q(G_0+2\alpha_i x+\sigma F)
                      \equiv\nu_q(\chi)\pmod2
\]
in any homogeneous frame of the plane. In the affine frame
\(G_0=1\) we also have \(\nu_q(F)\equiv\nu_q(\ell)\pmod2\)
since the center norm has even order at inert primes and is a
unit at the split primes just specified.
