# An integer test in 35 variables from a pair of odd elliptic labels

**Theorem, 12 December 2026, conditional on Alpöge's.** There is an integer polynomial of exact degree four in **35 rational variables including the input** whose first-coordinate projection is precisely \(\mathbf Z\). The [coefficient procedure](coefficients.md) specifies it under the explicit assumptions. No defining numerical specialization has been computed.

The comparison uses four signed square roots of elliptic abscissae. A simple pole in just one member of a pair is impossible in the corresponding trace equation. This forces the roots to match in two separate embeddings. Their signs matter because the difference of the two integer labels is the label we can bound by height. A centered chord makes the sign discrepancy visible in a quadratic norm. Two fixed primes rule out the discrepancy and force the center label to be odd. We can then use \(W=2X+1\) at every integer input, including zero.

We use the [intended 41 statements](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/c117791329f07140dc2502f62b3ed51244c0e660/docs/alpoge_regime_20261208.md), including fixed-field truncated Vojta with reduced boundary. The explicit statement in the supplied archive has body `sorry`. The largest calls have dimension four, on a fixed product of two surfaces and later on a threefold times a parameter line. The arithmetic inputs include the [saturated generator](../../../docs/audits/compact_quartics_20261212/saturation.md), [Sun v5 Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10) as used in the [ordered packet](../sextic26_20261212/packet.md), and [Bhargava–Burungale v2 Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2). The proof builds on [Plane 36](../plane36_20261212/README.md), [Norm 37](../norm37_20261212/README.md) and [Smooth 38](../smooth_trace38_20261212/README.md).

## 1. Polynomial

Use \(K=\mathbf Q(\rho)\), \(\rho^2=2\), in the ordered basis \(1,\rho\). Write \(d=3-\rho,\ \theta=1+\rho,\ b=2\rho/\theta\). All coordinates are rational, with two rational entries per field variable.

| Coordinates in order | Rational slots | Quadratic rows |
|---|---:|---:|
| \(X,a\) | 2 | 1 |
| \(D,E_c,\lambda,f,g,Z,s,t,L\) over \(K\) | 18 | 12 |
| \(A,P,B\) | 3 | 2 |
| \(T,R_g,V_g,G,Y_g\) | 5 | 5 |
| \(P',Q',p',q',K',U',V'\) | 7 | 5 |
| Total | 35 | 25 |

The rest of the notation consists of fixed coefficients, polynomial expressions and quantities used only in the proof. In particular the line parameter F and the scalar source \(t(C)\) below have no slots. Write \(W=2X+1\) and impose
\[
\begin{aligned}
 a&=W^2,\\
 D(D-a)&=E_c^2,& E_c&=d\lambda^2,\\
 fg&=-\lambda^2-4(\theta+d^2/\theta)\lambda Z,
 & (f+g)^2&=16b^2 Z(\lambda+4\theta Z),\\
 \theta s^2&=L(L+a),
 & \theta t^2&=L(L+2D)+aD .
\end{aligned}
\]
Put \(Q=-\operatorname{Nm}D\), \(N_i=\alpha_i A+P/\alpha_i+\ell\) for \(1\le i\le3\), and impose
\[
 AP=(\ell^2-Q)/4,\qquad B N_3=\kappa_B N_1N_2 .
\]
Use the abbreviations
\[
\begin{aligned}
 u&=s+t,& v&=s-t,& S&=\gamma A,\\
 J&=\operatorname{Tr}(\alpha(u-f)),&
 M&=\operatorname{Tr}(\rho\alpha(u+f)),\\
 K_c&=\operatorname{Tr}(\beta(v-g)),&
 N&=\operatorname{Tr}(\beta(g+\lambda)),\\
 \Phi&=\mu A(B+T)+\mu^3(1+\Theta_0^2\operatorname{Nm} E_c+10c a^2).
\end{aligned}
\]
The remaining ten equations are
\[
\begin{aligned}
 R_g M&=J^2+\Phi,& V_g N&=K_c^2+2\Phi,& BT&=S^2,\\
 AG+B Y_g&=R_g^2,& TG+A Y_g&=V_g^2,\\
 (p')^2&=B P',& (q')^2&=B Q',\\
 U'V'&=\mathscr H=(A-S)^2-2R_g V_g+G Y_g,\\
 (A+P')U'&=(A+Q')K',& (A-P')V'&=(A-Q')K'.
\end{aligned}
\]

Replace the field equations by their two components and clear each of the 25 residuals separately by the least positive common denominator. Divide each resulting integer residual by its positive content and add the squares. A rational zero is exactly a simultaneous solution of the rows. The sole occurrence of X is in \(a-W^2\), giving coefficient 16 on \(X^4\). Every slot occurs in the residuals, and any slot occurring in them occurs in the sum of squares by taking leading coefficients in that slot.

Take \(\alpha=\beta=\theta,\ (\alpha_1,\alpha_2,\alpha_3)=(1,3,7)\) and
\[
  \ell=\Lambda,\quad \gamma=\frac{7^{10}}{1+120\cdot7^{10}},
  \qquad \Theta_0=\Lambda\prod_{q\in\mathcal Q}q,\qquad
  \chi=\kappa_B\alpha_1\alpha_2/\alpha_3=15\Theta_0,\qquad
  \mu=\chi^{-1}.
\]
Here \(\mathcal Q\) is a finite set of split primes and \(\Lambda\) is a large inert prime. Take a positive integer \(c\equiv1\bmod12\), coprime to 35, with \((-10c/q)=-1\) for each \(q\mid\Theta_0\). The [coefficient procedure](coefficients.md) makes these choices in order. Some of the lemmas allow \(\ell=k_*\Lambda\) with an arbitrary fixed positive multiplier. We use \(k_*=1\).

## 2. The trace tests and the norm

The [signed-root identities](odd_roots.md) and [centered carrier](carrier.md) recover three points \(H,U,V_{\rm mov}\) on \(E_1:y^2=x^3+4d^2x\) and
\[
 C=[m]R_{\rm ell}+\tau\ \text{on}\ E:y^2=x^3-d^2x,\qquad
 R_{\rm ell}=(\theta,2\rho),\quad U-V_{\rm mov}=\phi C
\]
when \(W\lambda\ne0\). Here \(\phi\) is the degree-two isogeny, \(m\ne0\), \(\tau\in E[2]\), and the carrier uses \(R=R_{\rm ell}\). In the [local exclusions](locks.md) and [prepared places](prepared.md) the two matrix outputs are also denoted by \(R,V\), with \(\xi=\mu^3,\eta=2\). The [carrier](carrier.md) deals with \(\lambda=0\) by positivity, while the prime 5 argument includes \(W=0,\lambda\ne0\).

For \(AB\ne0\) the last five equations imply
\[
 \mathscr H\,(A^2-(P')^2)=(K')^2(A^2-(Q')^2).
\]
At a prime of odd order of \(AB\), both ratios \(P'/A,Q'/A\) have odd or infinite valuation. The differences of squares are nonzero of even order. Consequently \(\mathscr H\) has even valuation or is zero. At such a prime where \(\gamma\) is a unit, write \(s_A=v_p(A),\ e=v_p(B)-s_A\). The inverse matrix in [Locks](locks.md) gives
\[
       v_p(R_g)>s_A+e/4,\qquad v_p(V_g)>s_A-e/4 .
\]
The same matrix provides the second identity needed for the converse,
\[
  (A-S)^2\mathscr H=((A-S)^2-R_g V_g)^2-AB(Y_g+SG/B)^2.
\]
Indeed \(R_g^2V_g^2=(A-S)^2G Y_g+AB(Y_g+SG/B)^2\) by multiplication and \(BT=S^2\). This is a norm identity with no additional variable.

The [tests at 5 and 3](locks.md) show that \(Q\) is a nonzero square, \(m\) is odd and \(\tau\in\{O,(0,0)\}\). In applying them, nonvanishing of \(AB\) for the wrong squareclasses follows directly from \(4\alpha_i A N_i=(2\alpha_i A+\ell)^2-Q\). In the surviving classes all the shifts are nonzero and distinct by the valuation at \(\Lambda\), as proved in [Carrier](carrier.md). Thus \(A,B,P,N_i\) are nonzero throughout. In particular none of the six primary lines can hold identically at a solution.

## 3. Soundness

Choose \(t(C)\) from the [carrier norm](carrier.md), so \(Q=W^4/t(C)^2\). Work with the rational plane point
\[
        [x:F:G_0]=[A/\ell:W^2/(\ell t(C)):1].
\]
The six primary lines have forms \(D_{i,\pm}=G_0+2\alpha_i x\pm F\). The geometric arguments denote the last plane coordinate by G, independently of the matrix variable. Their parities in any primitive frame satisfy
\[
        v_p(AB)\equiv v_p(\chi)+\sum_{i,\pm}v_p(D_{i,\pm})\pmod2
\]
by multiplying the three contact identities modulo squares. At the additional primes of [Locks](locks.md) the left side must be even. In particular at \(\Lambda\) both the order of the affine source F and the sum of the primary orders are odd.

Off the fixed support and \(\Lambda\), at a prime where the affine F and x and W are units, the center misses the exceptional torsion divisors in both slots and the primary sum is odd, the [comparison](carrier.md) gives
\[
                        W\equiv \sigma m\pmod p .
\]
Here \(v_p(A)=0\), \(v_p(B)=e\) is odd and \(\Phi\) has order \(-|e|\). One unpaired pole of depth j in either comparison would give an output order at most \(\min(-j,j-|e|)\le-|e|/2\), violating the bounds in §2. Pairing is therefore forced, even when the two depths differ. The torsion restriction at 5 makes the two signs agree. A single sign \(\sigma\in\{1,-1\}\) works at every such prime. We can use \(n=\sigma m\), replacing C by its negative when needed. The abscissa and Q are unchanged. The sign of the square root just permutes the paired primary lines. We may as well take the source \(t([n]R_{\rm ell}+\tau)\) throughout.

The same test gives a stronger statement at the zero and pole of F, although the height argument only needs ordinary simple hits. At any good prime away from \(\Lambda\) suppose the carrier avoids the zeros and poles of the two slot functions defining \(t(C)\), the primary sum is odd, and the plane reduction is outside
\[
                        P_\pm=[0:\pm1:1].
\]
Write \(w_p=v_p(W)\) and let \(b_p\) equal 1 for \(w_p\ge0\), \(W^2\) otherwise. Then \(v_p(F)=2w_p\) and \(v_p(A)=v_p(b_p)\). Indeed the least order of \(1,2\alpha_i x,\pm F\) must be attained at least twice, as otherwise all six forms have the same order. At a unit F, a positive order of x would force one of \(P_\pm\) for any cancellation. These observations give the assertion for either sign of \(w_p\).

Divide \(A,B,T,S,R_g,V_g,G,Y_g\) and all four linear tests by \(b_p\), and \(\Phi\) by \(b_p^2\). The rescaled equations retain their form with the new correction. Its summand from \(1+\Theta_0^2\operatorname{Nm}E_c+10c a^2\) is integral after division. Indeed \(1/S(C)\) and \(x(C)/S(C)^2\) are integral in each slot by the stated avoidance, including at a reduction to the identity. Thus \(E_c/b_p,D/b_p,a/b_p\) are integral, as are \(\lambda/b_p\) and \(W\lambda/b_p\). With \(e=v_p(B)-v_p(A)\) odd the rescaled correction has order \(-|e|\). The two output orders still exceed \(-|e|/4\). The same pole argument applies since the rescaled chord has \(w/b_p,z/b_p^2\) integral in (2) of [Carrier](carrier.md). In particular the unscaled observed points are formal at each matched pole.

Writing the two unscaled formal logarithms as \(L_H,L_U\) on the first matched slot, (6) of [Signed roots](odd_roots.md) gives
\[
             \frac{W L_H}{L_U}\equiv\sigma\bmod p
\]
as a unit quotient, and likewise on the other slot. Here the common factor \(\lambda/b_p\) cancels. For \(w_p\ge0\) the exact equality of label multiples of the logarithms gives \(W(2h+1)\equiv\sigma(2i+1)\) and \(W(2h-1)\equiv\sigma(2j+1)\), hence \(W\equiv n\bmod p\). In particular positive \(w_p\) requires \(p\mid n\). For \(w_p<0\), using the reciprocal unit quotient gives \(2h+1\equiv\sigma(2i+1)/W\) and \(2h-1\equiv\sigma(2j+1)/W\). Both left sides would vanish modulo an odd prime, which is impossible. These statements require only odd primary order, including for a multiple contact on a fixed curve.

The remaining steps prove \(W=n\) for the coefficients chosen here.

1. The [plane and threefold argument](mass.md) gives a finite list of fixed proper plane subsets and an exceptional set of primes of relative density zero. Blowing up five triple points gives the hyperplane class plus the strict transform of \(x=0\) in the twice-truncated estimate. At \(\Lambda\) there must be two marked hits. On the moving threefolds the two different directions of the zero divisor of \(t(C)\) give the height estimate after a comparison blowup. The [finite-cover analysis](exceptional-covers.md) treats the exceptional sets of that blowup.
2. The [split primes](split.md) exclude all the fixed proper plane subsets at once. On each curve the parity of the primary product forces the leading unit of F to be a square at every chosen prime. The possible vectors of quadratic characters of \(t(C)\) are indexed by the residue class of n modulo a common period and by the two torsion choices. A [Gaussian sieve](smooth-orders.md) makes the period small enough that the coefficient \(\ell\) can be given an unattainable character vector.
3. [Coefficients](coefficients.md) orders all the choices and turns the height bounds into a finite test for each candidate prime. The discarded primes have density zero within a fixed reduced progression.

As n is odd, \(X=(n-1)/2\) is integral.

## 4. Every integer is represented

For an arbitrary integer X, take \(m=W=2X+1\), \(\tau=O\) and all three torsion coordinates on \(E_1\) zero. The [ordered integer lift](selected.md) uses one of the six shifts as the limit of A and transforms the other five to an ordered prime packet. In particular the rational class of \(AB\) is the class of \(j_0=7\prod_{j=1}^5 p_j\), squarefree and \(7\bmod8\), independently of the class of \(\chi\). The lift gives all coordinates through the matrix and makes \(\mathscr H\) a square unit at each selected prime. The [choices at \(2,7,\infty\)](prepared.md) give nonzero local squares there on the same pair of progressions. They exploit the zero of \(\operatorname{Tr}(\beta(g+\lambda))\) at \(H=O\). All approximations may depend on the input after the polynomial is fixed.

Let \(k_0\) be the positive squarefree representative of \(\mathscr H\). Then \(k_0\equiv1\bmod8\) and is prime to \(j_0\). The two integers are each squares modulo every prime divisor of the other, by the local squares and the norm identity. For \(k_0=1\) take \(p'=q'=0\). Otherwise apply Bhargava–Burungale v2 Theorem 2.3 as in [Norm 37 §4](../norm37_20261212/README.md#4-seven-terminal-witnesses), taking \(\zeta'=AB\). On the two twists \(D'=n',n'k_0\) the points supplied there have \(y'\ne0,\ x'=\zeta' r'^2\). Take \(p',q'\) respectively to be
\[
 s_{D'}=y'/(r'(x'-D')),\qquad
      s_{D'}^4-(\zeta')^2
       =4(\zeta')^2x'D'/(x'-D')^2\in\zeta'D'\mathbf Q^{\times2}.
\]
In either case put
\[
 P'=(p')^2/B,\quad Q'=(q')^2/B,\quad
 K'^2=\mathscr H (A^2-(P')^2)/(A^2-(Q')^2).
\]
The right side is a rational square by the two squareclasses, and the factors in the denominator are nonzero since \(AB\) is nonsquare. Choose \(K'\) accordingly and put \(U'=(A+Q')K'/(A+P')\), \(V'=(A-Q')K'/(A-P')\). This solves the last five equations. Together the two implications give the claimed projection over all of \(\mathbf Q\).

## 5. Reproduction

Run in this directory with Python 3.12 and SymPy 1.14, keeping the sibling packages in place.

```sh
python -B check35.py | diff -u centered_compiler.json -
python -B independent35.py --receipt centered_compiler.json | diff -u independent35.jsonl -
python -B check35.py --coefficient-c 13 | diff -u compiler_c13.json -
python -B independent35.py --coefficient-c 13 --receipt compiler_c13.json | diff -u coefficients_c13.jsonl -
python -B rational35.py | diff -u rational35.json -
python -B centered_check.py | diff -u centered_receipt.json -
python -B odd_carrier.py | diff -u odd_carrier.json -
python -B center_carrier.py | diff -u center_carrier.json -
python -B odd_gate_padic.py | diff -u odd_gate_padic.json -
python -B center_padic.py | diff -u center_padic_final.json -
python -B center_padic.py --compiler-fixture | diff -u center_padic_227.json -
python -B locks35.py | diff -u locks35.json -
python -B plane35.py | diff -u plane35.txt -
python -B check_split.py | diff -u check_split.txt -
python -B split_lock.py | diff -u split_lock.json -
```

The three [compiler fixtures](centered_compiler.json) use \(\Lambda=227,787,1627\), \(\Theta_0=1907\cdot2467\Lambda,\ \ell=2467\Lambda/1907^2,\ \chi=15\cdot1907\Lambda^5,\ c=1\). The coefficient-c option repeats the algebra with \(c=13\). The [fourth fixture](rational35.json) uses the coefficients of §1 with the [sixteen displayed split primes](check_split.txt), \(c=204277,\ \Lambda=6603380268187\). These satisfy the stated numerical congruences with all sixteen signs negative. The example uses only \(\mathbf Q(i,\sqrt2)\) for the splitting condition. It omits the extension for the global exceptional curves and the final finite search.

For each of those fixtures two compilers agree on all 942 coefficients, by SHA-256 of the compact JSON list of sorted exponent-vector and coefficient pairs. They check degree four, content one, 25 quadratic rows, all 35 coordinates and input coefficient 16. The [rational replay](rational35.py) separately adjusts \(\alpha,\beta,\chi\) to give 24 complete rational zeros over six test polynomials. Here \(J=K_c=0\) and \(B=-S/(V_g/R_g)^2\) makes the last norm a square. All five matrix coordinates are nonzero. These checks test the polynomial identities. No test fixture is claimed to define the integers.

The [independent review](../../../docs/audits/conditional_fibers_20261212/center35.md) details the exact lifts and local checks, including the small-prime correction, both orientations at 176081, finite split-prime examples and a review of the heights and covers. The odd-root scripts exercise the underlying signed identities and a preliminary matrix calculation. The centered scripts test the actual scaled rows.

The carrier and selected lifts were developed by the carrier agent. The conics agent supplied the prepared and fixed-prime arguments and the cover analysis. The source agent supplied the plane and threefold estimates, and the receiver agent the simultaneous Kummer and split-prime arguments. The lead supplied the direct trace matching, choice of pivot, correction and packet coordination, Gaussian sieve and coefficient procedure. The Sol 6.2 verifier independently reconstructed the polynomial and checked the arithmetic and exceptional-set arguments. The external arithmetic results and the intended conjectural statements are retained as inputs.
