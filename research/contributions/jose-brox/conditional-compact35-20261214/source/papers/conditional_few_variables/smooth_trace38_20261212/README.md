# Thirty-eight variables with a smooth contact chart, an affine source and a shifted trace

**12 December 2026.** The Astra 6.3 source agent developed the geometric argument and isogenous carrier below. They combine the paired points of Gabe Conant with Astra 6.2, the balanced receiver, the terminal agent's odd-order packet, the carrier agent's chord and the receiver agent's shifted trace. The lead proposed the transfer of that gate and its denominator adjustment.

**Theorem, conditional on Alpöge's.** There is an integer polynomial of exact degree four in **38 rational coordinates including the input** whose first-coordinate projection is precisely the integers. The argument below gives a qualitative choice of coefficients. The [companion procedure](effective.md) specifies them under the explicit assumptions. We use reduced-boundary truncated Vojta over fixed number fields in dimensions at most four, with the intended hypotheses and normalizations in the project review of the supplied archive. No numerical defining specialization is claimed. The analytic and arithmetic inputs of the shifted trace construction are retained, including the Frobenius refinement of [Sun v5 Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10), [Bhargava–Burungale v2 Lemma 2.2](https://arxiv.org/html/2611.16130v2#S2) and the saturated rank-one point in the compact-quartic audit. We also use the finite-cover consequence of Kawamata and fixed-field Vojta proved in Section 3 of the smooth 42 logarithmic argument.

The proof uses an auxiliary power of a fixed prime in the affine source. Treating that power as a coordinate of a variety in the proof supplies an extra graph in a Vojta inequality. It is a fixed coefficient of the polynomial.

The later [single-residue lemma](precision_one.md) shows that the comparison modulo the prime alone suffices. The construction below retains the original stronger comparison.

References to the source constructions use the following names.

* [Balanced](../balanced_quartic41_20261212/affine.md), including two.md and balanced.md.
* [Smooth](../smooth_quartic42_20261212/chart.md), including [log.md](../smooth_quartic42_20261212/log.md).
* [Audit](../../../docs/audits/compact_quartics_20261212/README.md), including [saturation.md](../../../docs/audits/compact_quartics_20261212/saturation.md).
* [Pole](../../pole_parameters/factored_scale_seven_witnesses_20261211/README.md).
* [Chord](../trace40_20261212/README.md) and [Shifted](../trace39_20261212/README.md).

## 1. Carrier and literal equations

Let \(K=\mathbf Q(\rho)\), \(\rho^2=2\), \(d_0=3-\rho\). Write \(E:y^2=x^3-d_0^2 x\) and \(R=(1+\rho,2\rho)\). In the actual polynomial use
\[
 E_1:\ y^2=x^3-Dx,\qquad D=-4d_0^2,\qquad
 R_1=(a_0,a_0b_0)=\phi(R),\qquad \delta=a_0-b_0^2,
\]
where \(\phi(x,y)=(x-d_0^2/x,y(1+d_0^2/x^2))\). This is the degree-two isogeny of Balanced/two.md. We have \(a_0\delta=D\ne0\).

Here \(E_1(K)=\mathbf Z R_1\oplus\{O,(0,0)\}\). Indeed the dual isogeny \(\psi:E_1\to E\) has abscissa \((x+4d_0^2/x)/4\), and \(\psi\phi=[2]\). These identities follow from the same degree-two formula followed by scaling by \(1/4,1/8\) in the two coordinates and the original duplication law. The standard descent map on \(E(K)\) sends ordinary points to the squareclass of \(x\), the identity to 1 and \((0,0)\) to the class of \(-d_0^2\). It is a homomorphism by the product of the three abscissae of intersections with a line, with the special value at zero given by the translation formula. Its image contains the independent classes \(-1,d_0,1+\rho\), since the last two norms are \(7,-1\), and \(-1\) is not square in \(K\). The audited group \(E(K)=\mathbf ZR\oplus E[2] (K)\) therefore has kernel exactly \(2E(K)\) under descent. The displayed abscissa of \(\psi\) is \((y/(2x))^2\) at ordinary points of \(E_1\), and the only rational torsion candidates with \(y=0\) are the kernel point and the identity. Thus \(\psi E_1(K)=2E(K)\), proving the claim by lifting through \(\phi\). The labels on \(E_1(K)\) are integers.

Use exactly the following coordinates, with each \(K\)-variable given two rational coordinates in the basis \(1,\rho\).

1. The input \(X\) and \(X_2\), with \(X_2=X^2\).
2. The nine \(K\)-variables \(x_0,x_1,W,s,t,h,w_s,a,z\). Write \(p_s=h+s+t\). The field equations are
\[
 x_0+x_1=W^2-a_0,\qquad x_0x_1=a_0(W+b_0)^2,\qquad
 a=hp_s,\quad D(h+p_s)w_s=(s-t)h-t^2,\quad
 z=w_s(s-t-Dw_s),\quad az=X_2^2 .
\]
3. The four rational contact coordinates \(z_c,T_c,Q,u\) of Section 2. Their supplied affine expression is
\[
 F=B_0+w+\Lambda\operatorname{Tr}\frac{a-Dz}{4d_0},
 \qquad w=p^k.
\]
Here \(B_0,w,\Lambda\) are fixed positive rational coefficients before the input is given. The integer \(p\) and exponent \(k\) will be prime.
4. The seven rational gate coordinates \(R_*,P_g,V_g,Y_g,Z_g,G_g,T_p\). Use \(\theta=1+\rho\), distinct from \(a_0=24-16\rho\). Put
\[
 \begin{split}
 \ell_s&=s+h,\quad r_s=-h-t-Dw_s,\qquad C_0'+\rho C_1'=\ell_s-W,\\
 D_0&=\operatorname{Tr}(\theta^2 x_0),\qquad D_1=\operatorname{Tr}(x_1),\qquad
 J_s=\operatorname{Tr}(h-\theta p_s),\\
 \gamma_s&=\rho/4+\theta r_s-\overline{r_s},\qquad
 \mathcal N=\operatorname{Nm}(J_s-\gamma_s)+29\operatorname{Nm}(w_s).
 \end{split}
\]
The shifted gate rows are
\[
 \begin{split}
 R_*D_0&=\mathcal N+u(D_0-D_1), & uP_g&=R_*^2,\\
 V_g&=P_g+(C_0')^2, & uY_g&=V_g^2,\\
 uZ_g&=(C_1')^2+u+R_*\operatorname{Tr}(W),\\
 G_g&=Y_g+Z_g^2+2u^2, & (T_p-u)G_g&=u^2.
 \end{split}
\]
5. The seven Pole variables \(P',Q',p',q',K',U',V'\), with \(L\) affine from Section 2. Impose
\[
 (p')^2=7uP',\quad (q')^2=7uQ',\quad U'V'=T_p^2-7uL,\quad
 (L+P')U'=(L+Q')K',\quad (L-P')V'=(L-Q')K'.
\]

The count is \(2+18+4+7+7=38\), with \(1+12+3+7+5=28\) rational quadratic rows. Clear each by the least positive common denominator and sum their squares. The sole literal input occurrence is in \(X_2-X^2\), giving coefficient one on \(X^4\).

For the reference, use the Chord factorization
\[
 x^3-Dx-\big(Wx-a_0(W+b_0)\big)^2=(x-a_0)(x-x_0)(x-x_1).
\]
The line through \(-R_1\) recovers \(H,H-R_1\) with abscissae \(x_0,x_1\) and ordinates the line value and its negative, respectively. This includes tangencies and zero ordinates. Conversely any \(H\ne O,R_1\) gives the nonvertical chord through \(H,-R_1\), taking the tangent for \(H=-R_1\).

For \(X\ne0\), use the secant identities in Balanced/two.md on \(E_1\). These identities use only the indicated curve equation and the exclusion of zero denominators forced by the rows. In particular \(az=X^4\ne0\) forces nonzero \(a,z,h,p_s,w_s\). Taking the two weighted reciprocals to be \(hw_s,p_sw_s\) and the old product \(aw_s\) gives the two equalities of the secant ratio, the reciprocal sum, and \(aw_s(s-t)-Dhp_s w_s^2=X^4\). Thus the original secant chart including its tangencies recovers \(U,V\) and \(A_*=U-V=[m]R_1+\tau\ne O,(0,0)\), with \(2\tau=O\). In particular \(m\ne0\). We have \(a=X^2 x(A_*),z=X^2/x(A_*)\). Consequently
\[
 A'=\psi(A_*)=[2m]R\ne O,\qquad
 F=B_0+w+\Lambda t_* X^2,\qquad t_*=\operatorname{Tr}(x(A')/d_0).
\]
Each real embedding of a nonidentity double has \(x\ge d_0\) in its embedding, so \(t_*\ge2\) and \(F\ge B_0+w\). This also follows from the dual abscissa being a nonzero square on this carrier. The label relation takes place on \(E_1\), so no division of the label by 2 is needed.

## 2. The smooth contact equations

Use \(\mathcal S=\mathbf P^1_x\times\mathbf P^1_y\) and the forms of Smooth/chart.md. In finite coordinates the following polynomials denote their homogeneous counterparts of bidegree \((1,1)\):
\[
 (a_1,a_2,a_3,a_4)=(1,2,4,3),\quad D_i=(x-a_i)(y-a_i),\quad L_0=5-x-y.
\]
Let \(\mathcal D\) be the reduced divisor of \(\prod_iD_i\). It consists of the eight grid fibres. Take a smooth graph \(G=0\) given by
\[
 y=5-r-\frac{x-r}{1+\gamma(x-r)},\qquad \gamma\ne0
\]
using \(G=(5-r-y)(1+\gamma(x-r))-(x-r)\). It is tangent to \(L_0=0\) at \(P=(r,5-r)\) and avoids the grid points. The tangency and additional choices in Section 3 precede every Vojta exception. Take a second point \(P_1^*\ne P\) on \(G\) off the contacts, after the first exceptions as in Section 7. Both have finite coordinates. Take \(N=(x-r)(y-y(P_1^*))\). The pair \(G,N\) has simple base points exactly \(P,P_1^*\). Complete \(G,N\) to a basis of bilinear forms by two coordinate monomials, in the first possible lexicographic choice. Invert this four by four change of basis at \((1,F,z_c,T_c)\) to obtain the four affine forms \(m_{ij}=X_iY_j/G\) where \(x=X_1/X_0,\ y=Y_1/Y_0\).

Put \(l_i=D_i/G,\ L=L_0/G,\ J=3l_4+l_1\), all affine via \(m_{ij}\), and \(C_*=\prod_i(r-a_i)(5-r-a_i)\ne0\). The three rows are
\[
 m_{00}m_{11}=m_{01}m_{10},\qquad
 LQ=l_1l_2,\qquad Lu=C_* Q(Q+J).
\]
Rank one and the \(G\) coordinate equal to one recover precisely a rational chart point with \(F=N/G\), including points at coordinate infinity. If \(L=0\), then \(l_1l_2=l_3l_4=0\) by \(l_3-l_1=3L,l_4-l_2=L\). This is a grid point and forces a fixed finite value of \(F\), excluded by \(F\ge B_0+w\) for the nonzero inputs under study. Also \(\mathcal N\ne0\) since the two nonzero norm terms before their multipliers have even valuations at the inert prime 29, and \(w_s\ne0\). If the first term vanishes the second still does not. If \(u=0\), the gate would give \(R_*=0\) and hence \(\mathcal N=0\), a contradiction. Thus \(uG_g\ne0\) without assuming \(D_0\ne0\). Thus contact components are excluded. We obtain the exact formulas
\[
 u=C_*\frac{\prod_iD_i}{G L_0^3},\qquad 7uL=7 C_*\frac{\prod_iD_i}{G^2 L_0^2}.
\]
An ordinary prime where exactly one contact fibre is met to order one and \(G\) is a unit in a primitive frame is a comparison prime. Indeed \(L_0\) is a unit since a contact on \(L_0\) is a double contact, and \(v(u)=v(7uL)=1\) off fixed support. The pole bound then gives \(v(T_p)\le0\).

## 3. Rational curves with few simple contacts

We specify the genericity and congruence conditions on \(G\) that will work for all later exceptional curves. This step uses only geometry in characteristic zero and three small finite fields.

For a geometric integral rational curve \(C\subset\mathcal S\) off the grid fibres, let \(e\) be the degree on its normalization of \(\mathcal O(1,1)\), and let \(s_0\) count the points of total multiplicity one in the pullback of \(\mathcal D\). For each fixed \(e\), curves with \(s_0\le3\) form a finite list, and those with \(s_0=4\) have parameter dimension at most one.

To prove this, use pairs of maps from the line of total degree \(e\) birational onto their image, modulo changes of parameter. These data have finite type for each bidegree. Stratify by the multiplicities of all preimages of the eight fibres and mark these finitely many points after a generically finite extension. At a general point of any moving family the tangent space to the family of images injects into the sections of
\[
 K_{\mathbf P^1}\otimes\varphi^*(-K_{\mathcal S})=\mathcal O(2e-2)
\]
by taking the determinant of \(d\varphi\) and the variation. Indeed on a smooth generic part of the image a zero determinant means the variation is tangent, so the first variation of the image equation vanishes along the image. Since the image equation is irreducible of fixed bidegree, the first variation is scalar times the equation. One may take a generically finite transverse slice to changes of parametrization and work in the space of image equations, using separability in characteristic zero.

At each marked point of total multiplicity \(j\), the determinant vanishes to order at least \(j-1\). In a local parameter centred at the varying marked point each vanishing coordinate has its fixed order. Differentiating with respect to the family preserves that order, while differentiating in the parameter loses at most one. A change back to a fixed parameter adds a tangential variation and leaves the determinant unchanged. The same calculation works at a crossing by adding the two coordinate orders. There are at most \(2e+s_0/2\) marked points since the total degree is \(4e\). After these prescribed zeros the remaining degree is at most \(s_0/2-2\). This rules out moving families for \(s_0\le3\) and bounds their dimension by one for \(s_0=4\).

Exclude the forbidden curve \(L_0=0\) throughout these choices, as Section 2 already rules it out. For all \(e\le16\) impose the following conditions on \(G\), in addition to those in Section 2.

* For \(s_0\le3\) require that \(P\) lie off the curves and that all intersections with \(G\) be transverse on the smooth parts, away from contacts. The finite list can be avoided this way. For fixed generic \(r\), varying \(\gamma\) gives a pencil with only the base point \(P\) on the surface. Restriction to each of the listed curves is base point free and nonconstant, so a generic member has the required property.
* For \(s_0=4\) require that an intersection with \(G\) at any simple contact be transverse on the normalization. At a fixed such point with its given immersed tangent, the set of possible \((r,\gamma)\) causing tangency is finite. For finite coordinates the passing condition determines \(\gamma\) as a rational function of \(r\) and the slope is \(-(5-r-y)^2/(x-r)^2\). It is nonconstant since a simple contact lies off \(L_0=0\). If the other coordinate is infinite use its reciprocal as local coordinate. For instance at \(x=\infty\) the passing condition is \(y=5-r-1/\gamma\) and the derivative in \(1/x\) is \(1/\gamma^2\), again nonconstant. The other case follows by interchanging \(x,y\), since the implicit equation is \(5-x-y+\gamma(x-r)(5-r-y)=0\). Thus the bad locus over the families has dimension at most one in the two parameters.

All of these exclusions are proper algebraic conditions, with finite-type stratifications as above. Simultaneously impose \(r\equiv10\) modulo \(29,197,421\) and \(\gamma\equiv1,1,2\), respectively. The resulting integer lattice is Zariski dense. Choose \(P_1^*\) later with \(y(P_1^*)\) integral at those primes. The following three graphs have no intersection with \(G\) over the corresponding residue field:
\[
\begin{array}{c|c|c}
 q& y &\text{discriminant of the binary quadratic}\\ \hline
 29&x&229\\
 197&(-5x+11)/(-2x+5)&12984\\
 421&(-5x+14)/(-2x+5)&49296
\end{array}
\]
The three discriminants are nonsquares at the indicated primes. Together with \(L_0=0\) these are exactly the graph automorphisms permuting the four grid values, as checked by the 24 permutations.

Write \(Q_*=29\cdot197\cdot421\) and choose \(B_0=B+1/Q_*\) with \(B\) a positive integer. Require \(p,\Lambda\) distinct from these three primes. At each of them \(v_q(t_*)\) is even by Section 4, so \(F\) has a pole since \(v_q(B_0+w)=-1\). Both \(N,G\) are integral in primitive frames, whence \(G\) must vanish on reduction. This excludes the three graphs in the table, and \(L_0=0\) is already excluded.


## 4. Trace, comparison and the uniform height budget

Use the audited simple abelian surface \(\mathcal A=\operatorname{Res}_{K/\mathbf Q} E\) for the points \(A'=[2m]R\). Write \(D_1^0,D_2^0\) for the geometric identity fibres and \(\mathcal P=2D_1^0+2D_2^0\). The trace \(t_*=\operatorname{Tr}(x/d_0)\) has
\[
 \operatorname{div}(t_*)=Z-\mathcal P
\]
where \(Z\) is the union of two smooth elliptic graphs meeting transversely at the four points of intersection over the two-torsion. In fact with \(d_1,d_2\) the conjugates of \(d_0\), the equations of the two graphs in the finite charts are
\[
 x_2=-(d_2/d_1)x_1,\qquad
 y_2=\pm(\sqrt{-7}/d_1)^3 y_1 .
\]
They extend to opposite isomorphisms of the curves. The zero divisor has multiplicity one on each by the equation of the trace at ordinary unramified abscissae, and has no vertical components. The Galois action on the pair is given by the quadratic character of \(-14\), since swapping the slots inverts the scaling isomorphism and introduces one extra minus sign. At the three good primes of Section 3, \(q\equiv5\bmod8,\ q\equiv1\bmod7\), the two graphs are exchanged by Frobenius. Their orders on a rational point are equal after unramified base change and the polar orders are even. This proves the claimed parity.

Let \(S_h\) be a height for \(\mathcal P\), as in Balanced/two.md. Count good primes of simultaneous poles of both slots by the logarithmic radical \(R_{\rm sim}\) and put \(E^+=\sum_\ell(v_\ell(t_*)-1)_+\log\ell\). For arbitrarily small \(\epsilon>0\),
\[
 R_{\rm sim}+E^+\le\epsilon S_h+O_\epsilon(1),\qquad
 h(t_*)\ge(1-\epsilon) S_h-O_\epsilon(1),\qquad
 m^2\ll S_h+1 .                                                   \tag{1}
\]
For the first two inequalities apply empty-boundary Vojta on the blowup of the common identity, whose discrepancy is its exceptional divisor, and reduced-boundary Vojta with boundary \(Z\) on the abelian surface. If required for strict normal crossings over the base field blow up all four intersections of the graphs. These blowups are log crepant for the reduced total boundary and retain the same truncated count. The latter inequality gives \(h_Z-N^{(1)}(Z)\le\epsilon' S_h+O(1)\). Positive valuations of the trace are paid by the local \(Z\) heights, with only bounded corrections at fixed places. At good primes a hit of \(Z\) is a positive valuation except possibly at a simultaneous pole. This gives (1) on shrinking the errors. All projected proper exceptional sets give only finitely many orbit points by simplicity and Mordell–Lang. The last estimate is the audited canonical height estimate at \([2m]R\).

At an ordinary comparison prime where \(F\) is integral, remove all simultaneous poles. For \(n=v_\ell(X)\ge0\), in either slot the signed half-depth \(\sigma=v(1/x(A_*))/2\) satisfies \(|\sigma|\le n\). Indeed a nonzero signed depth gives \(v(x(\psi(A_*)))=-2|\sigma|\), and a single such pole determines the valuation of the trace. The source and integrality of \(F\) imply the bound. Here and below ordinary primes omit fixed support, including \(\Lambda,p\), and all constants are fixed as \(k\) varies.

The shifted comparison transfers as follows. The bound just proved implies that \(a,z,r_s\) are integral in both slots, since \(v(a)=2(n-\sigma),\ v(z)=2(n+\sigma)\) and \(r_s^2=a-Dz\). The simple-prime gate puts \(v(G_g)\ge2\). The nonzero terms \(Y_g,Z_g^2\) have distinct valuation parities, so \(v(Y_g)\ge2,\ v(Z_g)\ge1\). Thus \(v(V_g)\ge2\) and the opposite parities in \(V_g\) give \(v(R_*)\ge2,\ v(C_0')\ge1\).

If neither reference were formal in either slot, \(W\) would be integral. Then the \(Z_g\) equation would imply \(v((C_1')^2)=1\), impossible. Let \(d\) be the largest reference formal depth. A given slot has at most one formal reference as their difference is a fixed nonformal step. The chord identity implies that a reference of depth \(i\) gives \(v(W)=-i\), with \(W\) agreeing to order \(i\) with the slope \(S_H=y(H)/x(H)\) for formal \(H\), or \(-S_{H-R_1}\) for formal \(H-R_1\). The \(Z_g\) row now gives \(2v(C_1')\ge\min(1,2-d)\), hence \(v(\ell_s-W)\ge2-d\) in each slot by rounding.

In a slot of depth \(d\), \(v(\ell_s)=-d\), so \(w_s(\ell_s+r_s)=z\) gives \(v(w_s)\ge d\). Also \(h+p_s=\ell_s-r_s-Dw_s,\ hp_s=a\) make one of \(h,p_s\) polar of depth \(d\) and the other integral. In the other slot \(\ell_s\) has pole depth at most \(d\). If \(w_s\) has a pole of depth \(j>d\) there, exactly one of \(h,p_s\) has a pole of depth \(j\) there, giving \(v(J_s)=-j\). The term \(\operatorname{Nm}(J_s-\gamma_s)\) would have valuation \(-2j\), below \(d-j,1-2d,2-2d\), lower bounds for the other three terms in the first gate row. This is impossible. Hence \(\operatorname{Nm}(w_s)\) is integral and that same row gives
\[
 v(J_s)\ge1-d,\qquad v(\mathcal N)\ge2-2d,\qquad v(D_0-D_1)\ge1-2d
\]
since the shifted norm has even depth \(2v(J_s)\) when \(J_s\) is polar. Thus both slots have a formal reference of the same depth \(d\), since a unique maximal abscissa would give valuation \(-2d\) in the difference of traces.

Let \(\beta_U,\beta_V\) be signed half-depths for the moving points in one slot. Then
\[
 v(h)=n-\sigma+\beta_U-\beta_V,\qquad
 v(p_s)=n-\sigma-\beta_U+\beta_V.
\]
At most one absolute depth exceeds \(n\), since the depth-\((n+1)\) formal group plus \(\{O,(0,0)\}\) is a subgroup. If none does, \(s,t,p_s-h\) and \(hp_s\) are integral, so \(s+h\) cannot have pole depth \(d\). If the deep point is near \((0,0)\), translation by it reverses the signed depth of the other point, as follows from \(x(P+(0,0))=-D/x(P)\). For deep \(U\) this makes \(p_s\) positive and \(p_s-t\) integral. For deep \(V\) it makes \(h\) positive and \(s+h\) integral. Both contradict the pole. Thus one point is formal at depth \(n+d\), with \(s+h\) agreeing to positive order with \(s\) for \(U\) or \(-t\) for \(V\). Write \(e_i\) for the nonzero reduction of \(\ell^d W_i\) in slot \(i\). Take \(t_i=\theta_i^2\) or \(-1\) according as \(H\) or \(H-R_1\) is formal, and \(j_i=-\theta_i\) or \(1\) according as \(U\) or \(V\) is formal. The two trace bounds give
\[
 t_1e_1^2+t_2e_2^2=0,\qquad j_1e_1+j_2e_2=0 .
\]
Indeed the formal abscissa agrees in leading residue with \(W_i^2\), and the polar one of \(h,p_s\) with \(W_i\). Since \(\theta_1\theta_2=-1,\ \theta_1^2+\theta_2^2=6\), the only opposite pairs among \(t_i/j_i^2=1,\theta_i^2,-1/\theta_i^2,-1\) away from 2 and 3 are the first with the fourth and the second with the third. Thus both assignments are opposite and the prime splits. The selected formal moving slope multiplied by \(\pm X\) agrees with its reference slope to order \(2-d\). Division by the moving slope, of depth \(-n-d\), gives precision \(n+2\). Conversion to formal logarithms has precision at least \(n+4d\) as in Shifted Section 3, giving
\[
                       X\equiv m\pmod{\ell^{n+2}}.                  \tag{2}
\]
The shape \(y^2=x^3-Dx\) retains the relative order-four logarithm estimate, regardless of the sign of \(D\). The logarithms are compared after clearing the two labels, with no inversion of a residue label. In the reversed assignment the multiplier is \(-X\) and the two moving labels exchange roles.

Write \(H=h(F)\), \(V=h(X)\). All heights are absolute logarithmic heights. Uniformly in the growing prime exponent \(k\), for fixed \(B_0,p,\Lambda\),
\[
 h(t_*)\le H+2V+O(1),\qquad H\ge V-E^+-O(1),\qquad H\ge\log w .     \tag{3}
\]
Indeed \(Q_*(B_0+w)\) is a positive integer, and positive integral translation cannot lower the height of a positive rational. Hence \(h(\Lambda t_* X^2)\le H+O(1)\). At a denominator depth \(j\) of \(X\) the baseline contribution \(2j\log\ell\) loses at most \(\max(0,v_\ell(t_*))\log\ell\) apart from the fixed factor \(\Lambda\). The first unit per prime costs at most \(V\), and the rest at most \(E^+\). At infinity \(\Lambda t_* X^2\ge X^2\), proving (3).

Let \(\mathcal R\) count once with logarithmic weights simple contacts with \(G\) a unit in the primitive frame, outside fixed places. At such a prime an input pole forces \(v_\ell(t_*)\ge2\), hence its cost is at most \(E^+\) in total. When \(X\ne m\) the remaining comparisons cost at most \((V+\log(1+|m|))/2\) by (2). Thus
\[
 \mathcal R\le \tfrac12 V+E^++R_{\rm sim}
                  +\tfrac12\log(1+|m|)+O(1).                       \tag{4}
\]
By (1)–(3) we can take \(V\le1.01H+O(1)\), \(S_h\le4H+O(1)\) and \(E^++R_{\rm sim}\le .001H+O(1)\). Any lower bound \(\mathcal R\ge .53H-O(1)\) is incompatible with a false comparison as \(k\) tends to infinity. Enlarging the fixed support after a Vojta call costs only a bounded term. In particular all geometric choices of exceptional sets below precede the choice of \(p,\Lambda\).

## 5. The first joint inequality

Blow up \(P\) on the contact surface, writing \(E_P\) for the exceptional divisor. Write \(H_s=h(x)+h(y)\), a height of \(\mathcal H=\mathcal O(1,1)\). Use the reduced total transform of \(\mathcal D+G\), which equals its full pullback since \(P\) is a smooth point of this boundary. Apply Vojta on the product of this surface with \(\mathcal A\), adding the reduced trace-zero boundary \(Z\). As necessary use its log crepant resolution from Section 4. Also apply it to the contact surface alone for later use at any fixed carrier point. These calls and their proper exceptions are independent of \(P_1^*,B_0,p,\Lambda\).

Twice Vojta minus the height of the **full pullback** of \(\mathcal D+G+Z\) gives the lower bound
\[
             H_s+2h_{E_P}+h_Z-\epsilon(H_s+S_h)-O(1)              \tag{5}
\]
for the sum of the positive good-prime contributions. Here \(2K_{\mathrm{Bl}_P\mathcal S}+\pi^*(\mathcal D+G)\sim\pi^*\mathcal H+2E_P\). At each good prime the local expression per \(\log\ell\) is \(2\mathbf 1_{j>0}-j\), with \(j\) the total original boundary multiplicity. A positive contribution requires exactly one simple hit. Fixed-place contributions are bounded above because the subtracted divisor is effective. In the separate surface call omit \(h_Z,S_h\) and the corresponding local terms.

A simple hit of \(Z\) alone costs at most \(h_Z+O(1)\) in total. If \(G\) is simple and \(N\) a unit, then \(F\) has a simple pole. At a good prime \(F-B_0-w=\Lambda t_* X^2\) forces odd valuation of \(t_*\). A positive valuation gives an additional \(Z\)-hit, and a negative odd valuation requires simultaneous poles. The latter cost is at most \(R_{\rm sim}\). For the separate contact-surface call at fixed \(A'\), all primes of its fixed trace can instead be removed. The simple \(G\)-hits with \(N\) also vanishing cost at most \(H_s-H+O(1)\) since on the blowup of the two simple base points
\[
           H_s-H=h_{E_P}+h_{E_1}+O(1),\qquad E_1=E_{P_1^*}.
\]
As in Smooth/chart.md, \(h_{E_1}\le\min(h(x),h(y))+O(1)\le H_s/2+O(1)\). The coordinate fibres through \(P_1^*\) have constant \(F\) on the chart and can be discarded. Thus \(H_s\le2H+2h_{E_P}+O(1)\). Substituting these bounds in (5) with sufficiently small error gives \(\mathcal R\ge .9H-O(1)\) away from the first proper exceptions. All applications can use the pullback of a big product polarization, or an ample class dominated on the birational open by a fixed multiple of this height. In the latter convention shrink \(\epsilon\) by that fixed multiple.

## 6. Adding an integral power on an exceptional family

Here is the second inequality in a form that also treats moving families of contact curves. The parameter \(w\) is a coordinate only in the proof. In all polynomial applications it has the value \(p^k\).

Let \(Y\) be smooth projective, \(A_d\) an effective divisor, \(T_d\) a reduced divisor with no component in \(A_d\), and \(A_{\rm red}+T_d\) simple normal crossings, where \(A_{\rm red}=(A_d)_{\rm red}\). Let \(f:Y\to\mathbf P^1\) be nonconstant. On \(Y\times\mathbf P^1_w\) use the vertical divisors \(A_{\rm red}+T_d\), the two unit-coordinate boundaries \(W_0,W_\infty\), and the graph
\[
                       \Gamma:\quad w=f-B_0.
\]
Choose \(B_0\) so \(f=B_0\) is smooth and transverse to all strata of the vertical boundary, using generic smoothness on the finite list of strata and avoiding strata with constant image. Only finitely many values are forbidden. The graph is smooth, and the total boundary is simple normal crossings away from \(W_\infty\). Resolve there, preserving this open, obtaining a smooth projective model \(\pi:\mathcal Y\to Y\times\mathbf P^1\) with reduced inverse boundary \(\Delta\), and write \(\Gamma'\) for the strict transform. We have the divisor inequality up to linear equivalence
\[
 2(K_{\mathcal Y}+\Delta)-\pi^*(A_d+T_d)-\Gamma'
     \ \ge\ \pi^*\left(2K_Y+2A_{\rm red}-A_d+T_d+f^*\infty\right).     \tag{6}
\]
We suppress the projections on the product.

For a proof let \(R_{\log}\ge0\) be the log discrepancy of the resolution relative to the normal-crossings divisor \(A_{\rm red}+T_d+W_0+W_\infty\), before adding the graph. The left side of (6) is linearly equivalent to
\[
 \pi^*(2K_Y+2A_{\rm red}-A_d+T_d)+2R_{\log}+\Gamma'
\]
because \(K_{\mathbf P^1}+0+\infty\sim0\). Now \(\Gamma\sim f^*\infty+W_\infty\). At a missing prime divisor set \(j=-v(w)>0\), \(b=\max(0,-v(f-B_0))\), \(z=v(\pi^*\Gamma)\). Then
\[
 z=v(w-(f-B_0))+b+j.
\]
If \(b\ne j\), \(z=\min(b,j)\le j\). In a tie, pull back a local logarithmic generator \(\eta_Y\wedge d\log w\) for the original normal-crossings boundary. Replace its last factor by \(d(w-(f-B_0))/w\) in the wedge. The logarithmic order is at least \(v(w-(f-B_0))+j=z-j\), because the pullback of \(\eta_Y\) has integral logarithmic coefficients. This gives \(v(R_{\log})\ge z-j\) in a tie. Hence \(2v(R_{\log})+j\ge z\) always, proving (6).

Apply twice truncated Vojta on \(\mathcal Y\), subtracting precisely \(\pi^*(A_d+T_d)+\Gamma'\). At good primes \(w=p^k\) is a unit. The model over this open is unchanged, and the positive local contributions require total multiplicity exactly one in \(A_d+T_d+\Gamma\). In particular a contact component of multiplicity two gives no positive term even on a resolution. The fixed-place contribution is bounded above. Use the big pullback of a product polarization of height at most a fixed multiple of \(1+H_s+S_h+h(w)\) on the relevant birational open, omitting unused terms. Since \(h(w)\le H\), this permits arbitrarily small coefficients of those heights. All deletions of a fixed proper subset of a birational open are included among the exceptions. Formula (6) gives the lower bound for this count.


## 7. Applying the second inequality

Project the two proper exceptions from Section 5 to \(\mathcal A\times\mathcal S\) and to \(\mathcal S\), respectively. A proper projection on \(\mathcal A\) allows only finitely many carrier values. The separate surface argument applies at any fixed carrier in any case. For the other components on the product, dimension at most two will be handled in Section 8. In dimension three a component dominating \(\mathcal A\) either dominates \(\mathcal S\) too or equals \(\mathcal A\times C\) for a fixed curve \(C\subset\mathcal S\). All lists are finite. One can take geometric components over a fixed finite extension. Points belonging to a component but not in an open on which its birational identification works are carried as lower-dimensional exceptions.

Choose \(P_1^*\) now, off all listed contact curves \(C\) and the separate contact-surface exception, omitting boundary components, with \(y(P_1^*)\) integral at the three primes in Section 3. This is possible on the rational graph \(G\). A fixed contact projection point or a curve with constant finite \(F\) produces no points for sufficiently large \(k\). Work off singular points of the fixed curves by the same reasoning. These finitely many fixed-value exclusions do not involve the parameter \(k\).

### Moving threefolds

For a threefold component dominating both surfaces, let \(Y\) be a smooth projective resolution that maps by \(f_s\) to \(X_s=\mathrm{Bl}_{P,P_1^*}\mathcal S\) and by \(g\) to \(\mathcal A\). Let \(D_s\) be the reduced total transform of \(\mathcal D+G\) on \(X_s\), again equal to the full pullback. Put \(A_d=f_s^*D_s\), take \(T_d\) to be the reduced union of components of \(g^*Z\) not in \(A_d\), and use a log resolution so the required vertical divisor is normal crossings. The definitions of \(A_d,T_d\) apply on this last model. Let \(f\) be the induced morphism to \(F\).

We have
\[
             K_Y+A_{\rm red}\ \ge\ f_s^*(K_{X_s}+D_s)               \tag{7}
\]
up to linear equivalence. Indeed a nonzero top form is obtained by wedging a pulled-back rational two-form on \(X_s\) with the pullback of a suitable invariant differential from \(\mathcal A\). Such a differential exists because the map to the product is generically immersive, \(f_s\) is dominant and the invariant differentials span the cotangent directions. A local generator of the logarithmic canonical sheaf for \((X_s,D_s)\) pulls back to a logarithmic two-form for \((Y,A_{\rm red})\). Its wedge with the regular differential has integral logarithmic coefficients. This proves (7) at every divisor.

Use (6). From (7) the resulting lower bound before the arbitrarily small error and bounded terms is
\[
           H_s+2h_{E_P}+2h_{E_1}+H+h_{T_d}.                        \tag{8}
\]
Here \(H_s=H+h_{E_P}+h_{E_1}+O(1)\). A hit of \(T_d\) alone costs at most \(h_{T_d}+O(1)\). An isolated simple graph hit has \(v(f-B_0-w)=1\) and hence odd \(v(t_*)\). Positive \(v(t_*)\) is impossible for an isolated graph hit, since \(g^*Z\) is supported on \(A_d+T_d\). Negative odd valuation costs at most \(R_{\rm sim}\) in total. Charge **every** simple \(G\)-hit by \(H_s+O(1)\). This deliberately permits a component shared by the trace-zero locus and the pullback of \(G\). The extra \(H\) in (8) comes from the graph with independent \(w\). Every other positive hit of \(A_d\) is a simple contact away from \(G\). Thus (8) leaves \(\mathcal R\ge .9H-O(1)\) outside a proper subset of \(Y\times\mathbf P^1_w\). Its original projected dimension is at most three.

### Fixed contact curves

This step applies to curves from either of the first exceptions. On the smooth normalization of \(C\), let \(d\) denote the positive degree of \(f=F\), \(g_C\) its genus, \(o\) the number of odd poles of \(f\) and \(s_g\) the number of simple grid contacts off \(G\). Count geometric points. Mark the \(o+s_g\) distinct points forming the last two sets. The second set consists of ordinary simple contacts on the ambient surface at every good reduction of a simple hit. This follows by spreading out the map from the normalization, the orders of the contact factors and their disjointness from \(G\).

Take \(Y=\mathcal A\times C\) with \(A_d\) the pulled-back marked divisor, \(T_d\) the reduced inverse of \(Z\), and \(f\) as above. Resolve the graph intersections on \(\mathcal A\) as in Section 4 if necessary. Also take \(Y=C\), \(T_d=0\) as a separate application for fixed carrier points. For a simple hit of an odd pole of \(f\), \(v(F-B_0-w)\) is negative odd. For a simple graph hit the valuation is 1. In either case the positive-trace alternative forces a hit of \(T_d\) as well, and the negative-odd alternative costs at most \(R_{\rm sim}\). In the separate fixed-carrier argument these alternatives lie in the omitted fixed trace support. A hit of \(T_d\) alone costs at most \(h_{T_d}+O(1)\). Since the abelian factor has effective canonical divisor on the blowup, (6) thus gives
\[
 \mathcal R \ \ge\
 \left(\frac{4g_C-4+d+o+s_g}{d}-\epsilon\right)H
                      -\epsilon S_h-R_{\rm sim}-O_\epsilon(1).      \tag{9}
\]
Here the height comparison on a curve follows from the degrees, with arbitrarily small loss by using positive-degree divisors. We have \(h(w)\le H\), and can shrink all errors separately for the finite list. For the fixed-carrier version omit the terms \(S_h,R_{\rm sim}\).

We verify that the leading fraction in (9) is at least \(5/9\). This is immediate in positive genus or \(d\ge9\). Otherwise \(C\) is rational and \(e\le2d\le16\). Indeed \(d=e-\operatorname{mult}_{P} C\), since \(P_1^*\) was chosen off \(C\) and the base ideal at \(P\) is the maximal ideal there. For a curve with two nonconstant projections the multiplicity is bounded by the smaller projection degree. A coordinate fibre through \(P\) has constant \(F\) and is already omitted.

For \(s_0\ge5\), a simple contact lost at \(G\) either gives an odd pole or costs at least two in the pole degree. Neither base point is a grid contact. Hence \(o+s_g\ge s_0-\lfloor d/2\rfloor\), which suffices. For \(s_0=4\) each removed simple contact gives a simple pole by Section 3, so \(o+s_g\ge4\). For \(s_0\le3\), \(d=e,\ o=d,\ s_g=s_0\) by our generic choice of \(G\). This suffices for \(d\ge3\). A coordinate fibre has four simple contacts. In degree two the curve is a graph of an automorphism and \(s_0\) is eight minus twice the number of grid points on it. If \(s_0=2\) the bound holds. If \(s_0=0\) the graph is excluded by Section 3. This proves the claimed bound in all cases. With small errors (9) gives \(\mathcal R\ge .53H-O(1)\).

In these applications a single \(B_0=B+1/Q_*\) works for the generic smoothness and finite exclusions of Section 6, after all vertical models and maps have been chosen. The proper exceptions in the product cases have dimension at most three. In the separate fixed-carrier call on \(C\times\mathbf P^1_w\) they are a finite list of curves and points independent of the actual fixed carrier value. This independence is essential.

## 8. The remaining small-dimensional exceptions

The coefficient choices so far are independent of \(p,\Lambda\). In the first product call an exception of dimension at most two can be multiplied by the entire \(w\)-line, still giving dimension at most three. Use this same convention for the omitted lower-dimensional loci of threefolds in Section 7. The other product exceptions there already have dimension at most three. We explain why the coefficient choices below exclude all possible failures with unbounded carrier label, and then treat every fixed label, including those arising only after these choices.

### Simultaneously unbounded labels and exponents

For each of the finitely many projected product exceptions of dimension at most three, work on its open where the original coordinates and identities are defined, \(f=F\) is finite, \(t_*\ne0\) finite, \(w\ne0,\infty\), and \(f-B_0-w\ne0\). Adjoin one coordinate in the proof only,
\[
                         \xi^2=(f-B_0-w)/t_* .
\]
This construction and each of its components are independent of \(p,\Lambda\). A tuple in question lifts with \(\xi=\sqrt{\Lambda}X\), in the fixed field \(\mathbf Q(\sqrt{\Lambda})\) after \(\Lambda\) is chosen. Project to \(\mathcal B=\mathcal A\times\mathbf G_m\) via the carrier and \(w\). Any component dominating \(\mathcal B\) is generically finite. Pass to the finite normalization over \(\mathcal B\) in its function field on a common dense open. The omitted smaller subsets have nondominant image.

For each finite normalization that is étale, exclude finitely many primes to spread out the finite étale morphism. Work over a single fixed number field defining all components and morphisms, also excluding its ramified primes. For a remaining prime \(\Lambda\ne p\), a tuple cannot occur on an étale component on the common open. Indeed \(\mathcal A\) is proper with good reduction and \(p^k\) is a \(\Lambda\)-unit. Pullback along this integral base point gives an unramified finite algebra at \(\Lambda\). The point field of a lift on the common open contains \(\sqrt{\Lambda}=\xi/X\), which is ramified there.

On each ramified finite normalization, for every fixed choice of \(p,\Lambda\), the points in question are nondense. This is precisely the finite-cover argument in Smooth/log.md Section 3. For clarity, over the fixed coefficient field enlarged by \(\sqrt{\Lambda}\), the lifts are integral outside fixed places by finiteness over the proper abelian factor and unit torus coordinate. Kawamata's structure theorem for finite morphisms to semiabelian varieties gives nonnegative log Kodaira dimension. Equality zero would make the finite map étale. In positive log Kodaira dimension a finite étale cover maps onto a positive-dimensional variety of log general type. The algebraic data can be taken over a fixed finite extension as in the cited argument. Integral lifts to that cover have bounded degree and ramification confined to a fixed finite set. Hermite–Minkowski puts them in a fixed number field. A dense set of such lifts would give dense integral points on the log general type quotient. On a log resolution the fixed-field Vojta inequality with big log canonical class, together with Kodaira's lemma and Northcott, contradicts this density. The dimension in this argument is at most three. Consequently all relevant projections from the remaining exceptions are contained in a proper closed subset of \(\mathcal B\) after \(p,\Lambda\) are fixed.

By Mordell–Lang for semiabelian varieties on the subgroup generated by \(([2]R,1),(O,p)\), the actual pairs \(([2m]R,p^k)\) there have either \(m\) or \(k\) in a finite list. Indeed a subgroup on which both indices vary contains an element with both indices nonzero. Its powers are dense in each factor by the audited simplicity and the infinite order of \(p\). Their connected algebraic closure is the full product because an abelian variety has no nontrivial torus quotient, as in Smooth/log.md Section 4. Thus no such coset lies in a proper closed subset. The finite lists here may depend on \(p,\Lambda\).

### Fixed carrier values

For each fixed \(m\ne0\), use the separate surface and fixed-curve calls already made in Sections 5 and 7. Their exceptional sets were chosen independently of \(m\), since only the upper bound on the local count discards the primes of the fixed trace. The remaining exceptional curves \(J\subset C\times\mathbf P^1_w\) have a fixed finite list. For a nonconstant projection to \(w\), pass to the normalization. Omitting singularities and fixed points costs only finitely many \(w\) values. If the genus is positive, or if at least three distinct points lie over \(0,\infty\) together, there are only finitely many \(w=p^k\), for each fixed \(p\). This follows by Vojta on the curve with reduced boundary above the two values, whose log canonical degree is positive, since the truncated count is bounded by the unit condition.

Otherwise the normalization is geometrically rational and \(w=c v^j\) in an appropriate rational parameter \(v\) over a fixed number field, with \(j=\deg(w)>0\). Choose \(p\) now outside the finitely many ramified primes and coefficient supports in these descriptions, excluding also \(29,197,421\). At a rational point with \(w=p^k\), unramified valuation gives \(j\mid k\). Choosing \(k\) prime and greater than all these degrees excludes \(j>1\). If a component is not defined over \(\mathbf Q\), rational points belong to its intersections with distinct conjugates and the finitely many resulting \(w\)-values may be omitted. For the remaining \(j=1\) curves the projection is an isomorphism on the rational normalization. We obtain finitely many rational functions
\[
                    g(w)=f(z(w))-B_0-w\in\mathbf Q(w).
\]
Ignore identically zero functions, impossible for nonzero \(X\).

If \(g\) has any odd zero or pole away from \(0,\infty\), Vojta on the \(w\)-line with that reduced Galois orbit and \(0,\infty\) gives only finitely many relevant \(w\) for each fixed \(m,p,\Lambda\). Indeed \(g(w)=\Lambda t_* X^2\) has even valuation outside fixed primes. At each good hit of a marked odd zero or pole the local order on the reduced mark is at least two. Twice Vojta minus the height of those marks has a positive leading coefficient equal to their degree, since the two unit-coordinate places have bounded truncated count. Its right side is bounded. This proves the assertion.

In all other cases \(g(w)=c w^a r(w)^2\) with rational nonzero \(c\), integer \(a\) and \(r\in\mathbf Q(w)\). At odd \(k\) such a tuple requires
\[
                   t_*([2m]R)\ \in\ (c p^a/\Lambda)\mathbf Q^{\times2}.
\]
There are only finitely many constants \(c p^a\), now fixed. For each, the simple positive valuations of the trace in this squareclass are confined to its fixed support and \(\Lambda\). Thus \(h(t_*)\le \log\Lambda+2E^++O(1)\), using \(\ell\)-depth \(j\le2(j-1)\) for \(j\ge2\) and \(t_*\ge2\) at infinity. By (1), \(m^2\ll1+\log\Lambda\). Among primes \(\Lambda\in[M,2M]\), only \(O(\sqrt{1+\log M})\) labels can arise, and each label and fixed constant determine at most one prime squareclass \(\Lambda\). By the prime number theorem one can choose a prime \(\Lambda\) outside these exclusions, all the finite exclusions in the étale argument, and the primes \(p,29,197,421\). This single choice handles every fixed \(m\), even those depending on \(\Lambda\).

Finally fix these coefficients. The preceding arguments leave only finitely many exceptional exponents \(k\) for false comparisons. The estimates off the exceptions exclude all large \(k\) by (3) and (4). Choose a sufficiently large prime \(k\). Every nonzero rational solution now has \(X=m\in\mathbf Z\). A zero input is already integral.


## 9. Ordered integer witnesses

For \(X=n\ne0\) choose \(A_*=[n]R_1\) and thus \(a=n^2x(A_*)\), \(z=n^2/x(A_*)\), before the prime packet. At zero take \(a=1,z=w_s=0\) so \(F=B_0+w+\Lambda\operatorname{Tr}(1/(4d_0))\) still satisfies the real lower bound. Increase \(k\) once if necessary to put all \(F\ge B_0+w\) off the finitely many singular pencil values and values at the grid. The member \(N-FG=0\) is then a smooth graph through \(P,P_1^*\), with eight distinct rational contact points away from both base points. These statements follow since \(G\) itself is smooth and the pencil has simple base points, neither on the contacts. The member is distinct from \(L_0=0\) since \(P_1^*\) is off that graph.

Use the parameter \(v\) with \(x=r+1/v\) on this graph, with both coordinate vectors linear in \(v\) and leading vectors \((1,r),(1,5-r)\). As in Smooth/chart.md Section 6, \(G(v),L_0(v)\) are nonzero polynomials of degree at most one since both vanish at \(P\), and their finite roots avoid the eight distinct rational roots \(r_i'\) of the contacts. Thus
\[
 \prod_i D_i(v)=C_*\prod_{i=1}^{8}(v-r_i'),\qquad
 7uL=7C_*^2\,\frac{\prod_{i=1}^{8}(v-r_i')}{G(v)^2L_0(v)^2}.
\]
Fix all support required by the Audit and Shifted, the new constants and graph data, the resultants at contacts, the given input when nonzero and the canonical difference. The preliminary congruences may use \(j=2\) on the reference label, with \(H=[j]R_1\) and moving points \([n]H,[n] (H-R_1)\) when \(n\ne0\). At \(j=2\) all coordinates are finite since \(x([2n]R_1)\ne x([n]R_1)\) and the chord is nonvertical. In particular \(D_0\ne0\), since every nonidentity nontorsion abscissa on \(E_1\) is strictly positive in both embeddings. On each real component of the progression choose a compact regular patch avoiding the origins, the two-torsion points and all other exact coordinate poles as in the Audit. The nontorsion projections on the two real factors permit this avoidance. On these patches \(1/D_0\) stays bounded. At zero use a preliminary \(p_s=1\) for the corresponding regularity conditions.

Apply Chord Section 5 with the eight rational shifts above, clearing denominators by a common square, and pad by a zero shift if needed to ensure numerator units at all prepared primes. The Frobenius refinement of Sun v5 Proposition 10.2 uses the same fixed admissible class at every position and works for any such fixed finite list. It gives \(v=N_0/(D_c w_0)^2\) with the eight shifted numerators distinct primes \(p_i\equiv1\bmod8\), avoiding the required supports, arbitrarily large with ratios tending to one. The parameter is arbitrarily large and positive at infinity and has arbitrarily deep poles at all prepared finite places. The reference label is selected **after** the packet. Use the original odd annihilators in Chord Section 5 on the two slots, since each annihilates \(R\) on the original curve and therefore \(R_1=\phi(R)\) on \(E_1\). Their coprimality is unchanged, and Hasse on the original groups makes them smaller than the smallest selected prime.

For clarity fix one selected prime \(\ell\). With these odd annihilators \(c_i\) take
\[
 \alpha_i=-c_i/\log_{E_1}([c_i]R_1),\quad
 d=\max_i(-v_\ell\alpha_i),\quad b_i'=\ell^d\alpha_i .
\]
Each \(-v_\ell\alpha_i\ge1\). Order the slots \(o,j'\) to make \(\theta_o b_o'+b_{j'}'\) a unit, possible since \(\theta_1\theta_2=-1\). Solve
\[
 b_{j'}'j+\theta_o b_o'(j-1)+\ell^d(\rho_o/4)j(j-1)\equiv0
                                    \pmod{\ell^{2d+1}}.
\]
The reduction is linear with unit derivative. The root gives \(v_\ell(j)=v_\ell(b_o')\), \(v_\ell(j-1)=v_\ell(b_{j'}')\) by evaluation at 0 and 1. Combine with \(j\equiv0\bmod c_o,\ j\equiv1\bmod c_{j'}\) and all preliminary conditions by the Chord CRT. The resulting reference \(H=[j]R_1\) can be taken in the required real patches. At each selected prime the corresponding reference depths are both \(d\), and
\[
 W_o=\alpha_o/j+O(\ell^d),\qquad W_{j'}=-\alpha_{j'}/(j-1)+O(\ell^d),
 \qquad \Delta=W_{j'}-\theta_o W_o\equiv\rho_o/4\bmod\ell .
\]
Indeed the division by \(\ell^d j(j-1)\) in the congruence costs at most \(2d-1\) units of precision. The approximations of the chord slope use the same formal logarithm as in Shifted Section 4.

At nonzero input take \(U=[n]H,\ V=[n] (H-R_1)\). Their difference is the already fixed \(A_*\), and the secant lift gives exactly the chosen \(a,z\). At zero choose a field element \(p_s\ne0\), put \(h=1/p_s,\ s=p_s+1,\ t=-h-1\). These identities give \(p_s=h+s+t,\ hp_s=1,\ (s-t)h-t^2=0\) and all moving field rows hold. By weak approximation choose \(p_s\) near \(W-1\) to depth \(d\) at each selected slot \(o\) and \(1/p_s\) near \(W-1\) to depth \(d\) at each slot \(j'\). Simultaneously stay in bounded reciprocal neighborhoods at all prepared and real places. This does not change \(a,z,F\) or any contact.

At each selected prime \(v(u)=1\) and \(L\) is a unit. In both integer branches \(v(C_i')\ge d,\ v_i(w_s)\ge d,\ v_o(h)\ge d,\ v_{j'}(p_s)\ge d\), by the formal slope estimates of Shifted Section 4 and the approximation just made. Thus
\[
 J_s=\Delta+\theta_o(r_s)_o-(r_s)_{j'}+O(\ell^d),\qquad
 v(\mathcal N)\ge1.
\]
The shifted term vanishes modulo \(\ell\) in slot \(o\) and is integral in both slots. Since \(D_0=\theta_o^2W_o^2+O(1)\), \(D_1=W_{j'}^2+O(1)\) with integral errors, \(v(D_0)=-2d\), \(v(R_*)\ge d+1\), and
\[
 \frac{(D_0-D_1)\operatorname{Tr}W}{D_0}
          \equiv -2\,\frac{1+\theta_o}{\theta_o}\,\frac{\rho_o}{4}=-1
                       \pmod \ell .
\]
It follows that \(v(u+R_*\operatorname{Tr}W)\ge2\) and \(v(Z_g)\ge1\). The other rows give \(v(P_g)\ge3,\ v(V_g)\ge2,\ v(Y_g)\ge3,\ v(G_g)\ge2\).

At prepared places and infinity, \(1/u\to0\) by the displayed contact formulas. The bounded entries and bounded \(1/D_0\) give \(R_*,P_g,V_g,Y_g=O(u),\ Z_g=O(1)\), hence \(G_g/u^2\to2\) and \(T_p/u\to1\). In particular \(G_g\ne0\) and \(T_p\ne0\) globally when the approximations are sufficiently strong. This argument allows either sign of \(u\). At selected primes \(v(T_p)=2-v(G_g)\le0\), so \(v(7uL/T_p^2)>0\). At prepared primes that score has arbitrarily high positive depth, and at infinity it is in \((0,1)\), since
\[
           \frac{7uL}{u^2}=\frac{7L_0(v)^4}{C_*\prod_iD_i(v)}
\]
tends to zero and is positive over the reals for large positive \(v\). The exact squareclass of the score is \(7\prod_i p_i\). All other denominator depths are even and its positive squarefree representative is 7 modulo 8. Bhargava–Burungale v2 Lemma 2.2 and Pole give the actual seven rational witnesses with \(L\ne0\). This proves the reverse inclusion, including the zero branch.

## 10. Scope

All choices are before the literal input. The first joint product and the second moving-family argument use dimension at most four. The finite-cover argument uses Vojta over fixed number fields, without a varying degree estimate. The qualitative argument uses Mordell–Lang and the finite-cover nondensity assertion without an effective bound on the resulting finite lists. The defining coefficients have not been evaluated. The companion exact script tests the equations and finite calculations only.


Run `python -B check38.py` under Python 3.12 and SymPy 1.14. The three illustrative fixtures each use all 38 coordinates in 28 quadratic residuals. The expanded quartics have 1,450 monomials and content one. The script tests the three nonsquare exclusions, the graph identities, 1,333 small-degree numerical cases, 7,260 graph orders, 15,000 denominator losses, 35,937 gate profiles, 208,080 signed depths, 16 flag pairs, 9,950 reference orders, 10,976 local congruences, the odd annihilators in the sample Frobenius class on the new curve and 75 modular evaluations. Separate soluble specializations adjust the additive constant to force contact coordinates \(x=-3,y=-1\) and square scale, checking all rows on 12 nonzero and 12 zero assignments. These adjusted constants are for algebraic testing only.


The [independent reconstruction](independent38.py) compares the
[coefficient digests](trace38_receipt.jsonl), using the coordinate
order in the [compiler](check38.py) and compact JSON serialization of
the sorted exponent and integer coefficient pairs. The
[local replay](padic38.py) checks actual multiples on the isogenous
curve at 176081 against the [recorded cases](padic38.json).
See the [independent review](../../../docs/audits/conditional_fibers_20261212/smooth38.md)
for the scope of these checks.

From this directory, the complete replay is

```sh
python -B check38.py | diff -u trace38_receipt.jsonl -
python -B independent38.py --receipt trace38_receipt.jsonl
python -B padic38.py | diff -u padic38.json -
```
