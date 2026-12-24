# Plane height, comparison blowups, and moving threefolds

The [main proof](README.md) supplies the local conditions, and [Geometry](geometry.md) supplies the generic incidence results. We also use the [cover argument](exceptional-covers.md), [fixed-curve sieve](first-curve-sieve.md) and [graph exclusions](graph-locks.md). The fixed-field Vojta convention and the isogenous carrier are as in [Smooth 38](../smooth_trace38_20261212/README.md). The proof-only coordinate below is written \(u_0\) to avoid confusing it with the literal rational contact variable.

## 1. Uniform budgets

Continue to assume \(X\ne0\) and a false comparison \(X\ne m\), with the carrier point \(P_m=[2m]R_{\rm ell}\) and \(m\ne0\). Use
\[
 c_*=57w,\quad T_*=t_*(P_m),\quad F=c_*\Lambda T_*X^2,\quad
 u_0=c_*\Lambda m^2,\qquad
 H_s=h([M:N:G]),\quad H=h(F),\quad V=h(X).
\]
Here w is a fixed positive integer chosen after all fixed-curve and graph data. We use \(\Lambda\) in the progression of Geometry §4. In addition to \(H_s\ge H\ge\log\Lambda\), put \(S_h=h_{\mathcal P}(P_m)\) with the normalization of Smooth 38, and write \(Z=Z_1+Z_2\sim\mathcal P\) for the trace-zero divisor. The basic estimates of Smooth 38 §4 imply
\[
\begin{split}
 R_{\rm sim}+E^+&\le\epsilon S_h+O_\epsilon(1),\\
 h(T_*)&=S_h+O(\epsilon S_h)+O_\epsilon(1),\qquad m^2\ll S_h+1,\\
 h_Z(P_m)-N^{(1)}(Z,P_m)&\le\epsilon S_h+O_\epsilon(1).
\end{split}                                                     \tag{1}
\]
Here \(R_{\rm sim}\) counts simultaneous poles in the two slots and \(E^+\) counts excess positive valuation beyond one. Enlarge the fixed support by any finite list needed for the constructions. The last estimate is the reduced-boundary Vojta step from the same argument. In particular any effective sum of excess heights over a reduced pullback of Z is small. This applies also at fixed places using the global excess estimate with those places omitted from the truncated count.

Write \(L_X\) for the sum of \(\log l\) at good primes \(l\ne\Lambda\) with \(v_l(X)<0,\ v_l(T_*)=1\), omitting simultaneous poles. Write \(\mathcal R\) for the sum at ordinary simple contact primes of the five lines away from \(N,G,L,S\), omitting the fixed support, \(\Lambda\), simultaneous poles and input denominators. Each prime counted in \(\mathcal R\) gives \(X\equiv m\bmod l\) by the main proof §3 (a simple M hit is impossible), hence
\[
                  \mathcal R\le V+\log(1+|m|)+O(1).               \tag{2}
\]
At a good simple contact off G, an input denominator requires \(v_l(T_*)\ge2\) by the source, so such losses have total mass at most \(E^+\). More precisely, the total denominator loss of X in the source satisfies
\[
            2V\le H+L_X+\log\Lambda+2E^++R_{\rm sim}+O(1).        \tag{3}
\]
The term \(\log\Lambda\) is needed here only if \(v_\Lambda X<0\). Indeed for each denominator depth j the loss is at most \(\min(2j,\max(0,v_l(c_*\Lambda T_*)))\). Each positive trace depth at least two costs at most twice its excess. The fixed coefficient and the first unit at fixed places cost a constant. At infinity \(c_*\Lambda T_*\ge1\) absorbs \(2\log^+|X|\). Also the denominator of F at those primes of \(L_X\), and at \(\Lambda\) if X has a denominator there, pays at least the loss of one unit at each of them. At \(\Lambda\) this uses \(v_\Lambda(T_*)\le0\) from the main proof §4. It follows that
\[
 V\le H+O(\epsilon S_h)+O_\epsilon(1),\qquad
 L_X\le S_h+O(1),\qquad S_h\le5H+O_\epsilon(1),                    \tag{4}
\]
where the last estimate follows from \(h(T_*)\le H+2V+\log\Lambda+O(1)\) after shrinking the trace errors. Arbitrarily small multiples of \(S_h,H_s\) and \(H\) will be used below. The constant in (4) may depend on w, and all choices are independent of the final \(\Lambda\). In particular \(\log(1+|m|)=o(H)+O(1)\), and \(h(u_0)\le H+O(\log(1+H))\).

## 2. First product and plane calls

Let \(\mathcal D=\mathcal D_5+N+G\) be the reduced seven-line divisor. Blow up in the plane each of the finitely many points of \(L\cup S\) lying on just one of these seven lines. Let \(X_s\) be the smooth surface obtained, \(E_0\) the sum of its exceptional curves, and \(D_s\) the full inverse divisor of \(\mathcal D\). This is reduced with normal crossings, and for \(\mathcal H\) the plane hyperplane class
\[
              2K_{X_s}+D_s\sim \pi^*\mathcal H+2E_0.
\]
Use the relative-parameter procedure of Geometry §1 for the following two calls. All inequalities are written on the specialized fiber.

Apply twice truncated Vojta on \(X_s\times\mathcal A\), with boundary \(D_s+Z\), and subtract the height of that full divisor. One may resolve the crossings of the two elliptic graphs equivariantly as in Smooth 38. The reduced total transform is log crepant, its truncated count is unchanged at good primes, and we subtract the original total height. Use the big pullback of a product polarization, shrinking the error if an ample class dominated off a proper subset is used instead. Also make a separate call on \(X_s\) alone with \(D_s\). In either call designate as exceptions the proper projected sets from Vojta and all omitted proper closed sets. The lower sides, before errors, are respectively
\[
               H_s+2h_{E_0}+S_h,\qquad H_s+2h_{E_0}.
\]
Each local term on the other side, divided by \(\log l\), is \(2{\bf1}_{j>0}-j\), with j the full original multiplicity. For upper bounds one may discard all nonpositive terms. Fixed-place terms are bounded above.

An isolated simple Z hit away from simultaneous poles gives \(v_l(T_*)=1\). Away from \(\Lambda\) and the fixed support this forces F of odd order, hence also a hit of N or G, a contradiction. At \(\Lambda\) an N or G hit is automatic. Conversely an isolated simple hit of N or G off the auxiliary lines is impossible at \(\Lambda\) by the main proof §4. Away from this prime it forces odd order of the trace, hence a hit of Z or a simultaneous pole. In the separate plane call, applied at a fixed m, one may remove the finite prime support of its trace, at constant cost depending on m. The projected exceptional sets of that plane call do not depend on m. An isolated simple hit at one of the blown-up points costs at most \(h_{E_0}+O(1)\) in total. The remaining positive terms are simple contacts counted in (2), apart from the small errors already recorded. Consequently, with arbitrarily small \(\epsilon>0\),
\[
 \begin{array}{ll}
 H_s+h_{E_0}+S_h\le\mathcal R+\epsilon H_s+O_\epsilon(1)
      &\text{outside the first product exceptions},\\
 H_s+h_{E_0}\le\mathcal R+\epsilon H_s+O_{\epsilon,m}(1)
      &\text{outside the separate plane exceptions, for fixed m}.
 \end{array}                                                       \tag{5}
\]
All single-line auxiliary points in this proof are charged using the actual exceptional divisor. No uniformity in m is asserted or needed for the second constant.

We record the consequences when \(S_h\) is small. Fix \(\delta=10^{-5}\). In (5) take errors much smaller than \(\delta\), for example after absorbing all multiples take each total error less than \(10^{-3}\delta H_s+O(1)\). Equations (2) and (4) imply \(V,H,\mathcal R\ge(1-O(\epsilon))H_s-O_\epsilon(1)\) and \(h_{E_0}\le O(\epsilon)H_s+O_\epsilon(1)\). Also \(S_h\) is at most the same small multiple of \(H_s\) in the first case, and bounded in the second. By (3) all these cases, for sufficiently large \(\Lambda\), fall into the following range, with \(D\le\Lambda\le2D\):
\[
\begin{split}
 H_s&\le(1+\delta)\log D,\quad S_h\le\delta\log D,\quad
 h_{E_0}\le\delta\log D,\\
 \mathcal R&\ge(1-2\delta)\log D,\quad
 (1-2\delta)\log D\le V\le(1+2\delta)\log D.                      \tag{6}
\end{split}
\]
The same conclusion holds later whenever we have \(H_s+h_{E_0}\le\mathcal R+\epsilon H_s+O(1)\) and \(S_h\le10^{-2}\delta H_s+O(1)\).

## 3. Sieve at near equality

We exclude (6) at a cost \(o(D/\log D)\) primes among all primes in \([D,2D]\). By (1) there are \(O(\sqrt{\log D})\) possible labels. Omit from consideration as \(\Lambda\) all prime divisors of the numerators and denominators of their traces. This costs \(O((1+\log D)^{3/2})\) places even without restricting the prime size, by \(h(T_*)=O(1+m^2)\). Thus \(v_\Lambda(T_*)=0\). The \(\log\Lambda\) term in (3) is necessary in (6), so \(v_\Lambda(X)<0\). The height of F then forces \(v_\Lambda X=-1\), \(v_\Lambda F=-1\). Write
\[
             X=\frac{b}{\Lambda q},\quad q>0,\quad
             F=\frac{c_* T_* b^2}{\Lambda q^2}
\]
in lowest terms for X. We have \(q\le D^{2\delta}\), and \(|b|\le D^{1/2+3\delta}\) since the reduced denominator of F contains \(\Lambda\), so \(|F|\le D^\delta\), and \(T_*\ge2\).

In primitive plane coordinates \(G\) is divisible by \(\Lambda\), whereas N is a unit. The height bound on \(h_{E_0}\) precludes the single-line auxiliary points, and the large-prime lock precludes any ordinary isolated point of G. Thus the reduction is at \(G\cap A_i\) for one of \(0\le i\le4\). Use the unscaled equations \(A_j=x-\alpha_j F-\beta_j\), with \(\alpha_0=\beta_0=0\). Then
\[
                         y=x-\alpha_i F,\qquad h(y)\le2\delta\log D .
\]
Indeed both numerator and denominator of \((M-\alpha_i N)/G\) have a common factor \(\Lambda\) after clearing the fixed constant. Set
\[
               N_j=(\alpha_i-\alpha_j)c_*T_* b m+q(y-\beta_j),
                           \qquad 0\le j\le4.                       \tag{7}
\]
These five quantities are fixed once \(i,b,q,y,m\) are specified. At every counted prime of \(\mathcal R\), after removing primes in the supports of \(m,q\), the trace and the denominator of y, the prime divides \(b-\Lambda q m\) and the numerator of the corresponding \(N_j\). This follows by reducing \(X\equiv m\), \(A_j=0\), and \(F=c_*T_*X b/q\). The remaining mass is at least \((1-20\delta)\log D\), by the stated bounds on \(q,y\), and \(h(T_*)\le2\delta\log D\) from (1) and the upper trace height.

If none of the \(N_j\) vanishes, the remaining prime product is among the \(D^{o(1)}\) divisors of a fixed nonzero integer of size \(D^{O(1)}\). For each such product the congruence on \(\Lambda\) is one residue class modulo a number at least \(D^{1-20\delta}\), since \(qm\) is a unit there. The choices of \(i,b,q,y,m\) number at most \(D^{1/2+9\delta+o(1)}\), using the elementary \(O(B^2)\) bound for rational y of multiplicative height at most B. The total number of integers \(\Lambda\) in this case is at most \(D^{1/2+29\delta+o(1)}\).

Otherwise \(N_i=q(y-\beta_i)\ne0\), because \(A_i\ne0\) on the literal chart. A vanishing \(N_j\) with \(j\ne i\) forces \(|b|\le D^{6\delta}\) by (7), the bounded slopes and \(T_*\ge2,\ |m|\ge1\). The line \(x=\alpha_iF+y\) cannot pass through a crossing of two other contacts by the 74-line exclusions of the main proof §5, including the forbidden L case. Thus at most one \(N_j\) vanishes. Among the four indices \(k\ne i\) choose one with \(N_k\ne0\) and with the intersection of this line and \(A_k\) away from \(N,G,L,S\). In detail at most one index meets N, none meets G, and at most one meets S. An intersection on L for a primary would be a contact pair crossing, and the intersection \(M\cap L\) is already on S. The line itself cannot be S or L since those lines miss \(G\cap A_i\).

In the expression for \(A_k\), clear denominators in
\[
               (y-\beta_k) q^2\Lambda+
                   (\alpha_i-\alpha_k)c_*T_* b^2 .
\]
This gives a nonconstant integral linear polynomial in \(\Lambda\), with coefficients of size at most \(D^{30\delta}\) for large D. Outside a fixed list of primes for the current tuple \((i,b,q,y,m)\), a prime dividing the value exactly once gives a counted contact. For this statement omit all fixed bad primes, \(\Lambda\) itself, supports of \(b,q,m,T_*\), simultaneous poles, denominators of y and the nonzero resultants for the intersection just chosen. The simultaneous poles depend only on m and have logarithmic mass \(O(1+m^2)\), so their product, like all the other required integers, has size \(D^{O(1)}\). The prime \(\Lambda\) cannot divide the linear value, by the nonzero constant term of size \(<D\) and \(\Lambda\ge D\). Every remaining prime dividing the value exactly once divides the nonzero \(N_k\) after clearing denominators, by (7). Thus the product of all primes occurring to the first power is one of \(D^{o(1)}\) possibilities. On removing this product the value is powerful up to sign. There are \(O(B^{1/2})\) powerful positive integers at most B by writing them as \(a^2 b_1^3\) and summing \(b_1^{-3/2}\). Consequently the possible values of this linear polynomial, hence of \(\Lambda\), number \(O(D^{1/2+16\delta+o(1)})\) for each tuple. There are \(D^{12\delta+o(1)}\) such tuples. This proves the claimed sieve in both cases.

## 4. Sorting the projection exceptions

Work with the finite geometric components of the two first exceptions in §2. For a non-rational geometric component rational points lie on intersections with distinct conjugates of smaller dimension. Carry all omitted proper subsets of birational identifications through in the same way. On a component with proper projection to \(\mathcal A\), only finitely many labels m occur by the simplicity and Mordell–Lang argument from Smooth 38. At any fixed label the separate plane call in §2 and the fixed-curve argument below apply. On a fixed plane point or any curve with constant F the height of F is bounded, which is impossible for large \(\Lambda\).

For a component of dimension at most two dominating \(\mathcal A\), normalize \(\mathcal A\) in its function field on a common dense open. A ramified finite normalization has nondense rational points by the finite-cover consequence of Kawamata and Vojta in Smooth 38 §8, hence only finitely many projected labels. If it is étale, consider the nonzero rational function \(F/T_*\) on it. If some prime divisor has odd order, its reduced odd support Q is a nonempty effective divisor over \(\mathbf Q\) and is ample on this geometrically abelian surface, by simplicity of the Albanese over \(\mathbf Q\). Resolve all divisors, singularities and the base loci of the rational functions. Empty-boundary Vojta bounds the exceptional heights by \(\epsilon S_h+O_\epsilon(1)\), since the canonical divisor of a smooth abelian surface is trivial and the discrepancy is positive on each exceptional divisor. Thus away from a proper subset a reduced-boundary Vojta call for the odd support gives
\[
           h_Q\le N^{(1)}(Q)+\epsilon S_h+O_\epsilon(1)
                  \le \tfrac12 h_Q+\log\Lambda+\epsilon' S_h+O_{\epsilon'}(1).
\]
Indeed away from \(\Lambda\), fixed places, singularities and intersections with other zero and pole components, a simple hit would make \(F/T_*\) of odd order, contrary to \(F/T_*=c_*\Lambda X^2\). The extra codimension-two losses are paid by the same exceptional-height argument, and the lifts have heights \(O(1+S_h)\) by finiteness. By ampleness \(S_h\ll1+\log\Lambda\). Each of the resulting \(O(\sqrt{\log D})\) labels has only a bounded number of points in the finite fiber, and each point determines \(\Lambda\) by squareclass. Discard these primes. If the function has no odd component, adjoining its square root is finite étale on this smooth surface, including the split case, by taking local square roots of the unit part in local factorizations. A good prime outside the fixed coefficient supports cannot ramify in the pullback of a finite étale cover at an integral point of the proper surface. The actual square root would yield \(\sqrt{c_*\Lambda}\), a contradiction at \(\Lambda\). This handles every such dimension-two component, including any later ones arising inside the moving threefolds.

If a dimension-three component dominates \(\mathcal A\) and projects to a plane curve C, it is the product \(\mathcal A\times C\). The separate plane call may also give a fixed C. The following §§5–7 treat the remaining dimension-three components, dominant over both the plane and \(\mathcal A\), and §8 specifies the fixed-curve reduction.

## 5. Two residual divisors on a moving threefold

Let Y be a smooth projective resolution of a geometrically integral \(\mathbf Q\)-defined moving threefold, with \(f_s:Y\to X_s,\ g:Y\to\mathcal A\), resolved so that the supports of
\[
                       A_d=f_s^*D_s,\qquad Z_d=g^*Z
\]
have normal crossings together. Write \(A_{\rm red}\) for the reduced support of \(A_d\), T for the reduced union of the components of \(Z_d\) not in \(A_d\), and \(B_i\) for the reduced sum of components of \(A_d\) whose image under g is in the elliptic graph \(Z_i\). A component may occur in both \(B_i\). Define the effective divisors
\[
                      Q_i=g^*Z_i-B_i .
\]
Off a fixed proper subset of Y we have
\[
               h_{Q_1}+h_{Q_2}\le h_T+\epsilon S_h+O_\epsilon(1). \tag{8}
\]
Indeed \(Z_d-T-B_1-B_2\) is effective, and its height is bounded above by the excess of the full trace height above its truncated count plus \(O(1)\). At a good prime each hit of the trace support is counted at least once by \(T+B_1+B_2\), with the standard normalization over a splitting field. Use (1).

Let \(\eta_i\) be an invariant one-form vanishing along \(Z_i\). The two maps
\[
          f_s^*\Omega^2_{X_s}(\log D_s)\to
               \Omega^3_Y(\log A_{\rm red}),\qquad
                   \omega\longmapsto\omega\wedge g^*\eta_i
\]
are both nonzero, exactly as in the [single-residue argument](../smooth_trace38_20261212/precision_one.md). Otherwise conjugacy of the directions over \(\mathbf Q\) would make both zero, inconsistent with dominance over \(X_s\) and the generic immersivity into the product. They are regular by logarithmic pullback. Along \(B_i\) the corresponding regular one-form has zero restriction, hence is divisible by a local equation of \(B_i\) in the logarithmic cotangent sheaf. Subtract these zeros from their divisors to obtain two **effective** residual divisors
\[
         D_i'\sim K_Y+A_{\rm red}- f_s^*(K_{X_s}+D_s)-B_i .
\]
Their difference will be essential. In particular
\[
 g^*(Z_1-Z_2)\sim
             (D_2'+Q_1)-(D_1'+Q_2).                              \tag{9}
\]

Apply twice truncated Vojta with boundary \(A_{\rm red}+T\), subtracting the height of \(A_d+T\). The lower side before errors is
\[
   H_s+2h_{E_0}+ h_{B_1}+h_{B_2}+
                  h_{D_1'}+h_{D_2'}+h_T .                        \tag{10}
\]
Here \(h_{E_0}\) is evaluated at the plane point, as before. The upper side again needs only isolated simple contributions. An isolated T hit is impossible outside simultaneous poles and fixed support, since trace order one forces odd order of F and trace order greater than one is charged to \(E^+\). At \(\Lambda\) there is always a marked N or G hit. An isolated N or G hit away from the single-line auxiliary points and \(\Lambda\) forces odd trace order, and so, outside simultaneous poles, it must meet \(B_1+B_2\) since T is absent. Charge these hits to \(h_{B_1}+h_{B_2}\). The other charges are just as in §2, including \(h_{E_0}\) for simple hits at the auxiliary points and the exclusion at \(\Lambda\). This yields
\[
 H_s+h_{E_0}+h_{D'_1}+h_{D'_2}+h_T
              \le\mathcal R+\epsilon H_s+O_\epsilon(1).            \tag{11}
\]
By (2), (4) and (8) both effective divisors on the right of (9) have arbitrarily small height relative to \(H_s\), up to a constant.
\[
          h_{D'_1}+h_{D'_2}+h_{Q_1}+h_{Q_2}
                         \le\epsilon H_s+O_\epsilon(1).            \tag{12}
\]
One can decrease the initial errors for any desired final value. All effective divisors of which individual heights are used are evaluated off their supports. Points lying on them are handled on proper subsets, of dimension at most two as in §4.

## 6. A second call on the moving threefold

This time use \(Y\times\mathbf P^1_{u_0}\), with the reduced boundary given by \(A_{\rm red}+T\) and \(u_0=0,\infty\). Blow up comparison centers as follows. In the open locus where there is exactly one \(A_d\) component, of multiplicity one, representing a simple contact away from \(N,G,L,S\), and where the trace and F are regular units and \(u_0\) is a unit, blow up the center
\[
                   A_d=0,\qquad u_0 T_*=F.
\]
Use the union over the indicated components. On this open the centers are disjoint, smooth and of codimension two. The equation in the last coordinate has unit derivative. The open can be taken to include all points meeting these conditions, including all their good reductions, by the regularity of the morphisms and by the normal-crossings resolution already made. Take the closure of the centers and resolve it and the boundaries, retaining the smooth blowup on the indicated locus. Use the reduced inverse boundary but omit from it the exceptional components of these open blowups. If \(\pi\) denotes the resulting morphism and \(\Delta'\) this final reduced divisor, then
\[
 K+\Delta'\ \ge\
          \pi^*(K_{Y\times\mathbf P^1}+A_{\rm red}+T+0+\infty)
\]
up to linear equivalence. With the full reduced inverse boundary the log discrepancy is nonnegative by normal crossings, and on each omitted exceptional component it is exactly one, since the center lies on just one boundary component. This proves the inequality globally, even at any additional blowups over worse intersections.

Apply twice Vojta and subtract the **full** pullback of \(A_d+T\). Since the two u-boundaries cancel the canonical class of its line, the lower bound is still (10), with the same type of error by \(h(u_0)\ll1+H_s\). At a good simple comparison hit with \(u_0\) a unit, the congruence \(X\equiv m\) and the source identities give
\[
                           u_0 T_*\equiv F\bmod l.
\]
In this setting \(m,X,T_*,F\) are units, outside the errors from §1 and primes dividing m. Thus in the blowup a point with first generator of order one and second of order at least one does not meet the strict transform of the marked component. There is no positive contribution. A trace hit on a shared component cannot introduce another logarithmic component here at a good comparison hit, since the trace is a unit off simultaneous poles. Hits of \(u_0=0\) at primes dividing m cost \(O(\log(1+|m|))\), even using the bound 2 per prime. At \(\Lambda\), F has odd order so \(A_d\) is met. There is no charge from the u-boundary alone, and any isolated simple contribution is already excluded by the large-prime rule or paid by \(h_{E_0}\). This last observation avoids a \(\log\Lambda\) error in this call.

All other contributions are paid exactly as in (11), now **without** \(\mathcal R\). Consequently outside a proper subset of \(Y\times\mathbf P^1_{u_0}\),
\[
                       H_s\le\epsilon H_s+O_\epsilon(1),
\]
impossible for large \(\Lambda\). Project the resulting exceptions to the original threefold with the additional parameter \(u_0\). Their dimensions are at most three. A proper projection to the original moving threefold is treated by §4. If the image in \(\mathcal A\times\mathbf P^1_{u_0}\) is proper, apply Section 2 of the cover note. This gives either finitely many fixed labels or \(O(\sqrt{\log D})\) discarded primes. The remaining cases are dominant over both Y and \(\mathcal A\times\mathbf P^1_{u_0}\), hence generically finite over both.

## 7. Eliminating the generically finite threefold covers

Only the height reductions and elementary sieves of the cover note, not its fixed-curve mark count, are needed here. We give details of the different divisor argument on moving threefolds.

If \(S_h\le10^{-2}\delta H_s+O(1)\), (11) already gives (6) by taking its error sufficiently small. Thus we can suppose
\[
                        S_h\ge10^{-2}\delta H_s .                  \tag{13}
\]
As usual large constants can be absorbed by slightly decreasing the cutoff in (13). Under (13), (12) asserts that both effective divisors on the right of (9) have arbitrarily small height relative to \(S_h\). We exploit this after base change to the geometric generic surface over the \(u_0\)-line.

First consider a dominant cover in §6 with \(S_h>C(h(u_0)+1)\) for a sufficiently large fixed C. Apply the preliminary reduction of the cover note §2 to its finite normalization over \(\mathcal A\times\mathbf P^1_{u_0}\). If the finite normalization over the geometric generic \(\mathcal A\) is ramified, this range is impossible outside a proper subset, by the maximal Albanese and Vojta argument there. All proper subsets have proper image on the base and were accounted for in §6. Otherwise after passing to the Stein curve over the \(u_0\)-line, the geometric generic normalization is an abelian surface \(\mathcal A'\) with finite étale map to \(\mathcal A\).

Resolve the rational map to Y and pull back the two effective divisors in (9). Push them down to \(\mathcal A'\) on the geometric generic fiber. The difference is linearly equivalent to the pullback of \(Z_1-Z_2\), because the map to \(\mathcal A\) agrees through both projections and principal divisors push forward under the birational modification. This class is not numerically trivial. The two elliptic curves have self-intersection zero and positive mutual intersection, and the same inequality persists under finite pullback. Therefore at least one of the two effective divisors has a **nonzero** pushforward on the geometric generic surface.

For such a divisor the horizontal height estimates of §3 of the cover note give the lower bound
\[
                       c_1 S_h-O(h(u_0)+1)-\epsilon S_h            \tag{14}
\]
off a proper subset, with a fixed \(c_1>0\). To recall the argument, over a good open of the Stein curve the finite normalization is étale over the product with the abelian surface. The discrepancy on a resolution is effective there and positive on each horizontal exceptional divisor. Thus empty-boundary Vojta bounds the loss between the full pullback of the pushforward divisor and its strict transform by \(\epsilon S_h+O_\epsilon(h(u_0)+1)\). Vertical terms have heights \(O(1+h(u_0))\) away from their support. A nonzero effective divisor on the geometric generic abelian surface has an ample class on a nonzero quotient up to pullback. The associated quotient direction is constant after a fixed algebraic extension of the constants and is induced up to isogeny from a quotient of \(\mathcal A\). A multiple of the divisor minus the pullback of a fixed ample divisor on that quotient has a section on the geometric generic fiber. By base change for sections it exists over the function field with these constant extensions, and can be spread out at a cost of vertical poles. The image of the dense orbit on the nonzero quotient has positive quadratic height coefficient, giving (14). The common finite support and the field of the models used in these Vojta calls do not vary with \(\Lambda\).

Choose the errors in (14) first, and then C large enough that (14) is at least \(c_1 S_h/2\) in the stated range. Since the pulled-back divisors are the divisors of (9) evaluated at the actual point of Y, this contradicts (12), (13) with sufficiently small error.

We are left with \(S_h\ll1+h(u_0)\), so \(|m|\ll\sqrt{\log D}\). Apply §4 of the cover note to the finite covers of \(\mathcal A\times\mathbf P^1_{u_0}\). The primitive-generator determinant bound discards \(o(D/\log D)\) primes, leaving the components given by rational sections over the \(u_0\)-line at the individual labels. These sections are parametrized by finitely many generically finite varieties over \(\mathcal A\). After dealing with the nondominant and the ramified cases as in that proof, the varying-label cases are maps
\[
                         \mathcal A'\times\mathbf P^1_{u_0}
                                    \dashrightarrow Y
\]
where \(\mathcal A'\to\mathcal A\) is a fixed finite étale cover. The maps preserve the projection to \(\mathcal A\) and are dominant, as otherwise §4 applies. A finite list of fixed labels returns to the separate plane argument.

Apply (9) again. Pull back on a resolution of each of these maps and push forward to \(\mathcal A'\times\mathbf P^1_{u_0}\). Upon restriction to the geometric generic \(\mathcal A'\) the same nontrivial numerical difference shows that at least one effective pushforward has a nonzero effective such restriction. Its height is at least \(c_2 S_h-O(1)\) outside a proper subset for some \(c_2>0\). Indeed the Picard group of the product splits into the two factors, the degree on the line factor is nonnegative, and restriction to a general constant \(u_0\) gives a nonzero effective divisor on \(\mathcal A'\). One can sum the two residual divisors to use a divisor defined over \(\mathbf Q\), ample on \(\mathcal A'\) since its Albanese is \(\mathbf Q\)-simple. If individual components over a finite extension are used instead, take the conjugate sum. Heights of the conjugates agree at the rational points under consideration, up to \(O(1)\).

The loss upon birational pullback to the resolution is at most \(\epsilon\log D+O_\epsilon(1)\) after discarding \(o(D/\log D)\) primes. This is precisely the codimension-two sieve in §5 of the cover note, since the exceptional divisors over the smooth product have centers of codimension at least two. To see the required domination by ideal heights, take the reduced union of their centers, with its ideal sheaf. On a principalization after the given resolution the pullback ideal vanishes to order at least one on the strict transform of each designated exceptional divisor. Taking a sufficiently large fixed multiple pays their heights, including any further exceptional components arising from the pullback of the designated divisor. One may equivalently resolve this ideal and all maps simultaneously and compare the finitely many orders. Thus the original effective divisors on Y satisfy a lower bound of \(c_2 S_h-O(\epsilon\log D)-O_\epsilon(1)\) in this range. By (13) this also contradicts (12), after shrinking both errors.

There is no circular dependence of the error choices. Make the first calls in §2 with the fixed near-equality precision. After the finite lists and specialization, make the call in §6 with a fixed small error. On its resulting threefold covers carry out the reductions, choosing the errors and thresholds in (14), and record the finitely many positive constants for the rational-section maps in the bounded-label range. Choose the small error for (11) and (12) **last**, relative to these constants and (13). Any new exception to (11) lies in a proper subset of Y itself, so §4 suffices. In particular no new threefold cover and no new plane degree is required by that late choice.

## 8. Fixed curves and the coefficient order

For a fixed plane curve of genus at least two, there are only finitely many rational points on the normalization by fixed-field Vojta (or Faltings). The singular points contribute finitely many plane values as well, hence are excluded for large \(\Lambda\). If f has no odd zero or pole, \(v_\Lambda F\) cannot be odd. Otherwise there are at least two odd marks.

Take the product of \(\mathcal A\) with the smooth normalization of the genus-one curve and omit the extra comparison parameter. Mark **only** the odd zeros and poles of f and the divisor Z. Both factors have trivial canonical class. The same twice-Vojta comparison as in §2 gives
\[
             o\,h_C+S_h\le\log\Lambda+
                          \epsilon(h_C+S_h)+O_\epsilon(1).
\]
Indeed an odd-order mark hit simply must be accompanied by a trace zero except at simultaneous poles, fixed support or \(\Lambda\), and similarly a simple trace zero gives an odd-order mark hit. At \(\Lambda\) the odd-mark hit contributes at most one. For genus one with a rational point one can take \(h_C\) from a rational origin, allowing arbitrarily small error for divisor comparisons of the same degree. Without a rational point there are no smooth rational images. A proper projected subset of the product either projects properly to the carrier, giving finitely many labels, or is generically finite over it and handled by §4 with the same rational function \(F/T_*\). At fixed labels use the same odd-mark-only argument on the curve alone. This bounds \(h_C, S_h\ll1+\log\Lambda\) outside these subsets. There are only \(D^{o(1)}\) points of this height on a fixed elliptic curve over \(\mathbf Q\), by Mordell–Weil and positive-definite canonical height. Each point and each of the \(O(\sqrt{\log D})\) labels specify at most one prime \(\Lambda\) by squareclass, giving the required negligible exception. This count requires no effective determination of the rank. For an individual candidate \(\Lambda\), points of explicitly bounded projective height can be enumerated directly.

For a fixed rational curve the full comparison blowup on the product of its normalization with \(\mathcal A\times\mathbf P^1_{u_0}\) is the argument of the fixed-curve sieve. The separate fixed-label call is on the normalization times the \(u_0\)-line. These calls use the identity \(f/(u_0 T_*)=(X/m)^2\). The finite covers in their proper exceptions are exactly those of the cover note after adjoining this square root. The mixed odd mark and the degree conclusions needed for the sieve were proved in Geometry §3. The finitely many graphs left by the covers and by the low-degree sieves are excluded by the graph-locks note. All the graph functions are obtained before the multiplier w is chosen, since they are functions of \(u_0 T_*\) with the prescribed image values at the marked constant points.

In particular the proof uses the following order.

1. Choose the line data in the small-prime neighborhoods and carry out the first calls of §2 on the relative families as in Geometry §1. Specialize the final pair \(N,G\) with the finite incidence exclusions for all needed degrees.
2. Compute the fixed plane curves, the resolutions and the comparison calls in §6. Carry out the cover reductions needed for §7, then make the fine calls in §5. Project and treat all dimension-two, proper-carrier and fixed-label sets by §4 and the separate calls. The underlying algebraic closed sets and the list of curves are independent of w and \(\Lambda\).
3. Make the fixed-curve calls and record all graph functions, exceptional support data and the irreducible even polynomials requiring a derangement prime. Select the fresh primes of the graph locks, the S-line exclusion of Geometry §4, and the derangement primes, all distinct and outside the indicated fixed supports. Form the positive integer w with these prime powers. Only the graph-lock primes require the specified even large powers. Other odd prime factors use the compensation \(\Lambda\equiv w^{-1}\pmod{3\cdot19}\). Simultaneously choose the remaining local coefficients and the finite alternatives of the main proof §4, using weak approximation and avoiding the generic ordinary-prime equalities. The large-prime rescaling of \(\xi\) and a has no varying prime support away from \(\Lambda\).
4. All fixed supports and implied additive errors can now be enlarged, leaving the algebraic exceptional sets unchanged. Exclude the finitely many fixed-value conflicts, then the negligible prime sets of §§3,4,7, the genus-one step, the fixed-curve sieve and the cover note. Their finite union has cardinality \(o(D/\log D)\) in \([D,2D]\). By the prime number theorem for the specified fixed progression, there are arbitrarily large remaining primes. Choose one and choose the admissible one of the five coefficient pairs. This finishes the forward implication. The reverse implication is the local lift of the main proof §6.

The [coefficient procedure](coefficients.md) gives the terminating choices and verifies that the implied height thresholds needed for finite search are computable under the stated assumptions.
