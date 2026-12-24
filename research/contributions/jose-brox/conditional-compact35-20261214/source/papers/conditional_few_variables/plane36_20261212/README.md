# A quartic in 36 variables from five lines in the plane

**Theorem, 12 December 2026, conditional on Alpöge's.** There is an integer polynomial of exact degree four in **36 rational coordinates including the input** whose first-coordinate projection is precisely \(\mathbf Z\). The [coefficient procedure](coefficients.md) specifies it under the explicit assumptions. No defining numerical specialization has been computed.

The contact calculation uses three coordinates. Four lines test the integer label of a point on an elliptic curve. A fifth line rules out a simple intersection by valuation alone. The comparison needs only one residue digit. Two more lines are the zero and pole of the source. They supply the extra height needed in the joint Vojta calculation. On exceptional families the proof uses the two different tangent directions of the zero divisor of a trace.

We use the [intended 41 statements](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/c117791329f07140dc2502f62b3ed51244c0e660/docs/alpoge_regime_20261208.md), including reduced-boundary truncated Vojta over fixed number fields. The first call with a family of ordered lines uses dimension at most eight, and all later calls after specialization use dimension at most four. The arithmetic inputs include the [saturated generator](../../../docs/audits/compact_quartics_20261212/saturation.md), [Sun v5 Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10) with the [ordered packet](../sextic26_20261212/packet.md), and [Bhargava–Burungale v2 Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2). The explicit Vojta statement in the supplied archive has body `sorry`. The theorem here treats it as an assumption.

The Astra 6.3 source agent developed the plane, the local and moving-family arguments and the consolidation. The Astra 6.3 conics agent developed the determinant used in [Norm 37](../norm37_20261212/README.md), the comparison blowup on fixed curves, the finite-cover argument, the prime sieves there and the exceptional graph exclusions. The checks agent independently reconstructed the polynomial, tested the local interpolation and found the need for the \(M^2\) term in the diagonal target. The construction builds on Gabe Conant's paired points, Astra 6.2, the team's [Smooth 38](../smooth_trace38_20261212/README.md), [single-residue argument](../smooth_trace38_20261212/precision_one.md), and [factored seven-variable terminal equations](../../pole_parameters/factored_scale_seven_witnesses_20261211/README.md).

The logical parts are as follows.

* This file gives the literal system, the local tests and the ordered integer lifts.
* [Geometry](geometry.md) treats the generic choices and rational curves with few marks.
* [Mass](mass.md) proves the forward implication and handles the moving threefolds.
* The [first curve sieve](first-curve-sieve.md), [exceptional covers](exceptional-covers.md) and [graph exclusions](graph-locks.md) handle the fixed rational curves in that implication.
* [Coefficients](coefficients.md) gives the order of the finite choices, height thresholds, and termination under the explicit assumptions.

## 1. Literal coordinates

Write \(K=\mathbf Q(\rho)\), \(\rho^2=2\), \(d_0=3-\rho\), \(D=-4d_0^2\), and use
\[
  E_{\rm ell}:y^2=x^3-d_0^2x,\qquad
  E_1:y^2=x^3-Dx,\qquad R_{\rm ell}=(1+\rho,2\rho).
\]
The two-isogeny \(\phi(x,y)=(x-d_0^2/x,y(1+d_0^2/x^2))\) sends \(R_{\rm ell}\) to \(R_1=(a_0,a_0b_0)\), with \(a_0=24-16\rho,\ b_0=-2+7\rho/2\). Its dual \(\psi\) has abscissa \((x+4d_0^2/x)/4\) and \(\psi\phi=[2]\). As proved in Smooth 38 §1, \(E_1(K)=\mathbf Z R_1\oplus\{O,(0,0)\}\).

The coordinate allocation is fixed in both input branches.

| Coordinates | Rational slots | Quadratic rows |
|---|---:|---:|
| \(X,X_2\) | 2 | 1 |
| \(x_0,x_1,W,s,t,h,w_s,a_s,z_s\) over K | 18 | 12 |
| \(x,T,u\) | 3 | 2 |
| \(R_g,U,P,V,G_g,Y\) | 6 | 6 |
| \(P',Q',p',q',K',U',V'\) | 7 | 5 |
| Total | 36 | 26 |

Every expression below other than these coordinates is either a fixed coefficient or a polynomial abbreviation. A field coordinate has two entries in the basis \(1,\rho\), in that order. A field equation contributes its two rational components.

### The carrier

Set \(p_s=h+s+t,\ \ell_s=s+h,\ r_s=-h-t-Dw_s\). Impose \(X_2=X^2\) and the six field equations
\[
\begin{split}
 x_0+x_1&=W^2-a_0,& x_0x_1&=a_0(W+b_0)^2,\\
 a_s&=hp_s,& D(h+p_s)w_s&=(s-t)h-t^2,\\
 z_s&=w_s(s-t-Dw_s),& a_sz_s&=X_2^2.
\end{split}
\]
The reference line \(y=Wx-a_0(W+b_0)\) passes through \(-R_1\), and its cubic intersection polynomial factors as \((x-a_0)(x-x_0)(x-x_1)\). It recovers \(H,H-R_1\) at the indicated abscissae, using the line value and its negative, including tangencies. Conversely each \(H\ne O,R_1\) gives the required finite chord or tangent.

For \(X\ne0\) the secant identities in [Smooth 38 §1](../smooth_trace38_20261212/README.md#1-carrier-and-literal-equations) and [the two-isogeny chart](../balanced_quartic41_20261212/two.md) apply verbatim, since \(a_sz_s=X^4\ne0\) forces \(a_s,z_s,h,p_s,w_s\ne0\). They recover moving points \(U_{\rm mov},V_{\rm mov}\) on \(E_1\) with difference \(A_*=[m]R_1+\tau\ne O,(0,0)\), \(m\in\mathbf Z\setminus\{0\}\), \(2\tau=O\). In particular
\[
 a_s=X^2x(A_*),\quad z_s=X^2/x(A_*),\quad
 r_s^2=a_s-Dz_s,\quad
 w_s(\ell_s+r_s)=z_s,\quad h+p_s=\ell_s-r_s-Dw_s .
\]
The slopes \(s,t\) are the two \(y/x\) slopes multiplied by X. Put \(P_m=\psi(A_*)=[2m]R_{\rm ell}\). Use a positive fixed integer w and a large prime \(\Lambda\) as in §4 and [Coefficients](coefficients.md), and put
\[
 F=57w\Lambda\,\operatorname{Tr}\frac{a_s-Dz_s}{4d_0}.
\]
It is affine in the literal coordinates. On the nonzero branch,
\[
                     F=57w\Lambda T_*X^2,\qquad
               T_*=t_*(P_m)=\operatorname{Tr}(x(P_m)/d_0)\ge2.
\]
The inequality follows because the abscissa of a nonidentity double lies on the unbounded real component in both slots.

### The five lines

Use homogeneous plane coordinates \([M:N:G]\), affine \(G=1,\ M=x,\ N=F\). Fix the seven lines
\[
                 \mathcal D=M+N+G+\ell_1+\ell_2+\ell_3+\ell_4
\]
with no triple points. Write \(A_i=x-\alpha_i F-\beta_i\), \(1\le i\le4\), for the unscaled equations of the four primary lines, and \(A_0=M=x\). Let \(L\) be the line through \(A_1\cap A_3\) and \(A_2\cap A_4\), with nonzero x-coefficient. Take \(\ell_1=A_1,\ell_2=A_2\), scaling the other two by nonzero rational constants so
\[
 \ell_3=\ell_1+c_3L,\qquad \ell_4=\ell_2+c_4L,\qquad
 J_c=c_3\ell_2+c_4\ell_1+c_3c_4 L .
\]
Let \(B=\kappa_L L,\ S=cB+\lambda M\) with fixed nonzero rational coefficients. Require \(B,S,B-S,B+S\) distinct with nonzero x-coefficients and impose the further incidences and approximations in §5 and [Geometry](geometry.md). Impose
\[
        LT=\ell_1\ell_2,\qquad M u=T(T+J_c).
\]
Write \(a=\kappa_a\Lambda^{-1001}u\). Whenever \(LM\ne0\),
\[
             u=\frac{\ell_1\ell_2\ell_3\ell_4}{L^2M}.
\]

### The six comparison variables

Use field coefficients \(\alpha,\mu,\nu,\lambda_W\in K^\times\) and \(\gamma=(1+\rho)\delta^2,\ \delta\in K^\times\). Put \(\xi=57\Lambda^{999}\). With rational coefficients \(\kappa,\delta_0,\varepsilon,\zeta,\chi_M\) put
\[
\begin{split}
 C+\rho K_c&=\alpha(\ell_s-W),\qquad
 J=\operatorname{Tr}(\mu h+\nu p_s),\qquad
 L_r=\operatorname{Tr}(\lambda_W W),\\
 \Delta&=\operatorname{Tr}(\nu^2x_0-\mu^2x_1),\qquad
 E=(57w\Lambda)^{-1}+\xi a+
                    \operatorname{Tr}\big(\gamma(\nu^2x_0-\mu^2x_1)\big).
\end{split}
\]
Impose exactly the rows
\[
\begin{split}
 R_g(L_r+\kappa)&=J^2+a(\Delta+\delta_0),\\
 UE&=K_c^2+P+JL_r,\\
 V&=C^2+PU+aB+\varepsilon R_g^2+\zeta R_gT+\chi_M M^2,\\
 aP&=S^2,\qquad B G_g+aY=R_g^2,\qquad P G_g+B Y=V^2 .
\end{split}
\]

### The seven terminal variables

With \(\mathscr H=(B-S)^2-2R_g V+G_gY\), impose
\[
\begin{split}
 (p')^2&=aP',\qquad(q')^2=aQ',\qquad U'V'=\mathscr H,\\
 (B+P')U'&=(B+Q')K',\qquad (B-P')V'=(B-Q')K'.
\end{split}
\]
Clear each rational residual separately by its least positive common denominator and add the 26 squares. Every residual has degree at most two and the only occurrence of the input is in \(X_2-X^2\), giving coefficient 1 on \(X^4\). Over the rationals the zero set is exactly the common zero set. Each slot appears, for the field slots already in the carrier, and for the remaining slots in the displayed rows. No inverses, selectors or denominators are quantified outside this list.

For nonzero X, §4 proves \(v_\Lambda F\) odd and hence \(h(F)\ge\log\Lambda\). In the zero branch the lift below has F a positive fixed multiple of \(w\Lambda\). A zero L forces two primary lines to meet by the first contact equation. A zero M with \(L\ne0\) forces a primary line through \(M=0\). A zero a forces \(S=0\) by the gate and a primary line by the contact equations. Each event gives only fixed finite values of F on the affine chart. We exclude these values by the final large-prime choice. Thus \(L,M,a,B\ne0\), and no contact component can hold identically at a nonzero solution. [Geometry §4](geometry.md#4-the-line-s-itself) separately excludes the line \(S=0\).

## 2. Local determinant pressure

Write \(r,v,c_0,k,j\) for the valuations of \(R_g,V,C,K_c,J\), and \(\beta=v_\ell B,\ \mu_a=v_\ell a,\ \delta_a=\mu_a-\beta\). Zero terms have infinite valuation. The fundamental identity is
\[
 (B-S)^2\mathscr H=((B-S)^2-R_g V)^2-aB A^2,\qquad
 A=Y+\frac Sa G_g,\qquad (B+S)A=V^2+\frac Sa R_g^2.
\]
Indeed \(R_g^2V^2=(B-S)^2G_gY+aBA^2\) by multiplying the two matrix equations and using \(aP=S^2\). If \(v_\ell(aB)\) is odd then \(\mathscr H\) has even valuation or is zero. To see this, multiply the two terminal cross equations to obtain
\[
  \mathscr H(B^2-(P')^2)=(K')^2(B^2-(Q')^2).
\]
Each of \(P'/B,Q'/B\) has odd or infinite valuation, so both differences of squares are nonzero of even valuation.

Suppose \(v_\ell S=\beta\) and \(\delta_a\) is odd. The terms in \((B+S)A\) have distinct valuation parities. If \(B+S=0\) both \(R_g,V\) must vanish, and the bounds below hold. If \(B-S=0\), the identity forces \(R_gV=A=0\), giving the same conclusion. In all other cases, unless \(R_g=V=0\), the odd second term cannot dominate or tie the first one. Thus
\[
 2\min(2\beta,r+v)<\delta_a+2\min(2v,2r-\delta_a)
\]
when \(v_\ell(B-S)=\beta\). More generally use \(v_\ell(B-S)\ge\beta,\ v_\ell(B+S)\ge\beta\) to retain this strict inequality. If \(r+v<2\beta\), the right side is at most \(2(r+v)\). Consequently
\[
     r>\beta+\tfrac14\delta_a,\quad
     v>\beta-\tfrac14\delta_a,\qquad
     p:=v_\ell(P)=\beta-\delta_a.                                 \tag{1}
\]

## 3. Ordinary positive and negative simple contacts

At an ordinary prime use the two slots over an unramified splitting field. We omit a fixed finite support and \(\Lambda\). Suppose exactly one of the five contact lines is met, simply, with G a unit in a primitive frame and off \(L,S\). The source is integral, including when N is also met. For this section remove simultaneous poles of the two slot abscissae of \(P_m\) and assume \(n=v_\ell(X)\ge0\). The signed half-depth \(\sigma=v_\ell(1/x(A_*))/2\) satisfies \(|\sigma|\le n\) in each slot by the dual isogeny. Indeed a nonzero depth gives an abscissa of order \(-2|\sigma|\) on \(P_m\), and a unique pole determines the trace order. Thus \(a_s,z_s,r_s\) are integral. As in Smooth 38 §4 write d for the greatest formal depth of either \(H,H-R_1\) in either slot, zero if neither is formal. The reference chord gives \(v_\ell(L_r),v_\ell(L_r+\kappa)\ge-d,\ v_\ell(E),v_\ell(\Delta)\ge-2d\). At these contacts \(T,M\) are integral, and (1) gives \(r\ge0\). Hence the last three summands in V after \(aB\) are integral.

Use generic \(\alpha\) so that if either \(c_0\) or \(k\) is strictly below both \(-d\) and the other, then \(j\) equals that lower value. Indeed both \(\ell_s\) slots then have the same polar depth with a fixed leading ratio. In each, \(w_s(\ell_s+r_s)=z_s\) makes \(w_s\) small, and \(h+p_s=\ell_s-r_s-Dw_s,\ hp_s=a_s\) give exactly one polar summand, with the leading term of \(\ell_s\). In the four flag choices the linear form \(J\) cannot kill that ratio for generic \(\alpha\). Explicitly for \(z=1,\rho\), \(t_1,t_2\in\{\mu,\nu\}\), require \(t_1z/\alpha+\overline{t_2z/\alpha}\ne0\). These are finitely many proper exclusions.

At a simple primary contact, \(\beta=0,\ \delta_a=1,\ p=-1,\ r\ge1,\ v\ge0\). If \(d=0\) then \(j\ge1\). If \(k\ge0\), then \(v(UE)=-1\), so \(PU\) has depth at most \(-2\). This forces \(c_0<0\), impossible by the preceding generic projection. If \(k<0\), then \(v(UE)=2k\), so cancellation forces \(c_0<k\), also impossible. This covers \(E=0\) too since then neither negative valuation of the right side is possible.

For \(d>0\), the \(R_g\) equation gives
\[
             j\ge1-d,\qquad v(\Delta)\ge1-2d
\]
since a bad \(\Delta\) term has odd order \(1-2d<1-d\), while \(2j\) is even. This forces both slots at depth \(d\). Choose \(\gamma\) with distinct conjugates. Then \(v(E)=-2d\) by the leading cancellation in \(\Delta\). If \(k\le-d\), the term \(K_c^2\) is uniquely lowest in \(UE\), and \(PU\) has negative odd valuation, impossible in \(V\). Thus \(k\ge1-d\). Now \(v(U)\ge1\), and \(V\) forces \(c_0\ge0\). Thus \(\ell_s-W\) has order at least \(1-d\) in both slots.

Here are the leading assignments, following Smooth 38 §4. Write \(e_i\ne0\) for the residue of \(\ell^d W_i\). A slot has at most one formal reference since the fixed step is nonformal. The leading formal abscissa is \(e_i^2\). In the moving pair one point is formal at depth \(n+d\). For clarity, write \(b_U,b_V\) for their signed half-depths. Then
\[
 v_\ell(h)=n-\sigma+b_U-b_V,\qquad
 v_\ell(p_s)=n-\sigma-b_U+b_V .
\]
At most one absolute depth exceeds n, by the subgroup of the formal group of depth \(n+1\) together with its translate by \((0,0)\). If neither exceeds n then \(s,t,p_s-h,hp_s\) are integral, inconsistent with the pole of \(\ell_s\). If the deep point is near \((0,0)\), translation by this point reverses the signed depth of the other point. For deep \(U_{\rm mov}\) this makes \(p_s\) small and \(p_s-t\) integral. For deep \(V_{\rm mov}\) it makes h small and \(s+h\) integral. Thus the deep point is formal, and \(\ell_s\) agrees to leading order with \(s\) for \(U_{\rm mov}\), or \(-t\) for \(V_{\rm mov}\).

Let \(t_i=\nu_i^2,-\mu_i^2\) according as \(H,H-R_1\) is formal, and let \(j_i=\nu_i,\mu_i\) according as \(U_{\rm mov},V_{\rm mov}\) is formal. Then
\[
  t_1e_1^2+t_2e_2^2=0,\qquad j_1e_1+j_2e_2=0.
\]
The possible ratios \(t_i/j_i^2\) in order are \(1,\ (\nu_i/\mu_i)^2,\ -(\mu_i/\nu_i)^2,\ -1\). Choose \(\nu/\mu\) so only 1 and \(-1\) can be opposite across the slots, with \(\operatorname{Nm}(\nu/\mu)^2\ne1\). These are proper exclusions, witnessed for the ratios by \(\nu/\mu=-2-\rho\). It follows that the prime splits and the formal references are respectively paired with \(U_{\rm mov},V_{\rm mov}\). Each moving slope multiplied by X agrees with its reference slope to order \(1-d\). Dividing by the unscaled moving slope of order \(-n-d\) gives precision \(n+1\). The relative order-four logarithm estimate of [Shifted §3](../trace39_20261212/README.md) applies unchanged to \(y^2=x^3-Dx\). Thus the ratio of the two formal logarithms, moving over reference, agrees with X modulo \(\ell^{n+1}\) in each slot. If the respective integer labels of the reference pair are \(b,b-1\) and those of the moving pair are \(c_1,c_2\), these ratios are \(c_1/b,c_2/(b-1)\) after clearing torsion and denominators by integer multiplication. Neither reference label is zero at its formal slot, since the finite chord excludes O and the nontrivial torsion point has nonformal reduction. Multiplying back by the integer labels and subtracting gives
\[
                           X\equiv c_1-c_2=m\bmod\ell .
\]

At an isolated simple hit of \(M\), one has \(\beta=0,\ \delta_a=-1,\ r\ge0,\ v\ge1,\ p=1\). If \(d=0\), the first row gives \(j\ge0\) since \(2j\le-2\) cannot tie \(a(\Delta+\delta_0)\). In this case \(v(E)=-1\) due to \(\xi a\). If \(k\ge0\), \(PU\) has positive order and the term \(aB\) of order \(-1\) excludes the equation for \(V\). If \(k<0\), then \(v(PU)=2k+2\). At \(k=-1\) this gives the same contradiction. At \(k\le-2\) one must have \(c_0=k+1\), contrary to generic projection. If \(d>0\), the first row gives \(v(\Delta)\ge1-2d,\ j\ge-d\), so \(v(E)=-2d\). When \(k\ge-d\), one has \(v(U)\ge0\), so \(aB\) alone has odd order \(-1\) against \(C^2\), impossible. When \(k<-d\), \(v(PU)=1+2k+2d\) is odd and at most \(-1\). If less than \(-1\) it cannot be canceled. At equality \(k=-d-1\), the necessary \(c_0\ge0\) violates generic projection.

## 4. The inert primes

Take \(w\) prime to \(3,19\), and \(\Lambda\) a sufficiently large prime satisfying
\[
  \Lambda\equiv3\bmod 8,\qquad
  \Lambda\equiv1\bmod 7,\qquad
  w\Lambda\equiv1\bmod 3\cdot19.
\]
Use \(\kappa,\delta_0\) integral at 3 and 19. At those two primes require the valuations of \(\varepsilon,\zeta,\chi_M\) to be at least 10000.

Take \(\gamma=\theta \delta^2\) with \(\theta=1+\rho,\ \delta\in K^\times\). At \(q=3,19,\Lambda\), choose the field constants integral units. The forms \(\operatorname{Tr}(\gamma b^2)\) are anisotropic on the residue quadratic field over \(\mathbf F_q\). Indeed the nonzero trace-zero residues are \(\rho\mathbf F_q^\times\), and \(\rho/\gamma\) is nonsquare by its norm, of squareclass 2. At a positive reference depth \(d\), both slots therefore have the same formal type and \(\operatorname{Tr}(\gamma(\nu^2x_0-\mu^2x_1))\) has depth exactly \(-2d\).

At the two small primes, there is a fixed unit direction \(w_q\in\mathbf F_{q^2}^{\times}\) for the slope leading terms of every \(K_q\)-formal point on the global subgroup \(\mathbf Z R_1+\{O,(0,0)\}\), up to a nonzero factor in \(\mathbf F_q\). Indeed one can clear a common integer sending the group into a subgroup where the formal logarithm is isometric and has leading the formal parameter \( -x/y\). At these odd primes with unit discriminant the logarithm on the depth-one formal group itself has this property by integration of the integral invariant differential, as \(j-v_q(j)>1\) for \(j\ge2\). The image of any such global point under the logarithm is a rational multiple of a fixed nonzero logarithm. Translation by \(T_0=(0,0)\) changes the slope sign and gives the same direction. Take \(\mu,\nu\) so that both \(\mu w_q,\nu w_q\) are nonzero rational residues. Then \(\Delta\) has valuation exactly \(-2d\) at positive depth, and a single polar \(h\) or \(p_s\) agreeing with a scaled moving slope up to higher order gives the same pole depth in \(J\). These choices over finitely many local fields permit the generic exclusions of §3 by weak approximation.

Use \(q=3\) for even \(m\), \(q=19\) for odd \(m\). In the first case \([2]R_{\rm ell}\) reduces to order two, and \(v_3(t_*([4]R_{\rm ell}))=-2\) with leading unit 2. The abscissa in each slot has depth \(-2\). The logarithm direction just described therefore shows that \(t_*([2m]R_{\rm ell})\) always has even valuation and nonsquare unit. In the second case the order of \([2]R_{\rm ell}\) is ten and the five odd residue labels give traces in \(\{6,17\}\) modulo 19, both squares. Thus for \(\Lambda\) in the stated class, \(v_q F\) is odd and \(F/q\) nonsquare at 3 and 19 in their respective cases. Indeed \(19\) is a square modulo 3 while \(3\) is nonsquare modulo 19. Put \(\beta=\min(v_q F,1)-1\), even and nonpositive. Then
\[
 v_q(a_s),v_q(z_s)\ge\beta,\qquad v_q(r_s)\ge\beta/2 .
\]
This follows from the dual isogeny as in Smooth 38 since the valuation of the trace equals the valuation of each abscissa of \(P_m\) at these two places. If \(v(\ell_s)<\beta/2\), the identity \(w_s(\ell_s+r_s)=z_s\) makes \(w_s\) of depth \(>\beta/2\), and \(hp_s=a_s\) with \(h+p_s=\ell_s-r_s-Dw_s\) makes one of \(h,p_s\) of exact order \(v(\ell_s)\), agreeing with \(\ell_s\) to higher order. Since \(s=\ell_s-h,\ t=p_s-\ell_s\), this agrees in leading residue with a signed scaled moving slope. The unscaled slope has a pole as \(v(X)\ge\beta/2\), so the preceding direction choice applies. We obtain the useful bound
\[
                   c_0,k\ \ge\ \min(\beta/2,-d,j).               \tag{2}
\]

### Uniform exclusion at the variable prime

At \(\Lambda\) we exclude every reduction on \(N\cup G\) off the five contacts and \(L,S\), including the pencil origin \(N\cap G\), at arbitrary height. Write \(k_*=1001\), so \(v_\Lambda(\xi)=k_*-2\).

As at the primes in [Graph locks](graph-locks.md), Frobenius squared acts by \([\Lambda]\) on both curves over the residue field of order \(\Lambda^2\), using \((7/\Lambda)=-1\) and \(\Lambda\equiv3\bmod4\). Thus \([2]R_{\rm ell}\) has odd reduction order and the abscissa of \([2m]R_{\rm ell}\) cannot reduce to zero. Since that abscissa is a square and \((-14/\Lambda)=-1\), its valuation equals \(v_\Lambda(T_*)\), which is therefore even and nonpositive. In particular \(v_\Lambda F\) is odd as required, so \(h(F)\ge\log\Lambda\).

Ensure \(v_\Lambda(\Delta+\delta_0)=-2d\) at any positive reference depth as follows. There is a common nonzero residue direction \(w_\Lambda\) for the leading terms of the formal slopes up to rational scalar, by the argument of the first part of §4. Fix in advance five alternative coefficient pairs \((\mu_j,\nu_j)=(1+jM_0\rho)(\mu,\nu)\), \(0\le j\le4\), where \(M_0\ne0\) is sufficiently divisible to retain all finite open conditions, including the prepared root and the new primes of Graph locks. All pairs can be made generically admissible by the original weak approximation, since there are finitely many alternatives and each rescaling is invertible. For instance first choose an admissible pair at the open conditions, then vary \(M_0\) among sufficiently divisible integers, avoiding the finite exceptional roots for the generic conditions since they hold at \(M_0=0\). There is no nonvanishing problem for the real choice in §6. For each of \(\mu,\nu\), the trace of the square of its product with \((1+jM_0\rho)w_\Lambda\) is a polynomial of degree at most two in j, not identically zero over the residue field. The independent directions \(1,M_0\rho\) span the residue extension, and the trace-square quadratic form is not identically zero. There are at most four bad indices in total. Choose one of the five pairs that avoids both. This finite choice is made only after \(\Lambda\) is known, and all later finite exclusions can include the supports and thresholds for all five. No local group data at any variable comparison prime are prescribed by this choice.

Suppose that the indicated reduction is on \(N\cup G\) alone. Write \(b=-v_\Lambda(G_{\rm prim})\le0\) in a primitive frame. All other contact, \(B,S,T\) orders in affine coordinates are b. We have
\[
  \mu_a=b-k_*,\quad p=v_\Lambda P=b+k_*,\quad r>b-k_*/4,\quad v>b+k_*/4.
\]
Also \(v_\Lambda F\ge b\). The signed-depth inequalities now give
\[
 v(a_s),v(z_s)\ge b-1,\qquad v(r_s)\ge (b-1)/2.
\]
Indeed \(v(T_*)=-2|\sigma|\) by the isogeny and the preceding trace argument. Thus \(2v(X)=v(F)-1+2|\sigma|\). It follows as in §3 that if \(k<\min((b-1)/2,-d)\), then \(c_0\le k\) or \(j=k\). For completeness, if \(c_0>k\) the polar leading term of \(\ell_s\) has fixed direction \(\rho/\alpha\). The identities \(w_s(\ell_s+r_s)=z_s\) and \(hp_s=a_s\) show that exactly one of \(h,p_s\) has that leading term and the other is smaller in absolute value. The generic traces of both \(\mu\rho/\alpha,\nu\rho/\alpha\) are nonzero and remain so at all sufficiently large primes for all five choices.

The first row gives \(2j\ge b-k_*-2d\). If \(b\) is even, \(d>0\) is impossible by odd parity of \(b-k_*-2d\) and the exact nonvanishing of the leading term of \(\Delta+\delta_0\). Consequently in all cases
\[
                  e=v(E)=\min(b-2,-2d).
\]
In fact the constant term has order \(-1\), the \(\xi a\) term has order \(b-2\), and the trace term at positive depth has exact order \(-2d\) by the same anisotropy of \(\gamma\) as at 3 and 19. At positive depth b is odd, so there is no tie. At zero depth the trace is integral.

If \(2k\ge b-k_*-2d\), the numerator of \(U\) has order at least \(b-k_*-2d\), since \(v(JL_r)\ge j-d\). Therefore \(v(PU)\ge2b\). All three added terms of \(V\) have orders strictly above the odd order \(2b-k_*\) of \(aB\). Thus \(C^2\) and \(aB\) cannot cancel, contradicting the lower bound for \(v\). In the other case \(2k<b-k_*-2d\), the generic projection forces \(c_0\le k\), and \(v(PU)=b+k_*+2k-e>2k\). Then the lower of \(C^2,aB\) is still uniquely lowest, again impossible. This proves the exclusion.

## 5. Choosing the two clustered arrangements

Use the unscaled equations \(A_i=x-\alpha_i F-\beta_i\), \(A_0=M=x\). Call an unordered pair \(i,j\) of indices in \(0,\ldots,4\) a contact pair. A line through two crossing points of the seven-line arrangement and distinct from its components is of one of these types.

* Two disjoint contact pairs.
* A contact pair and \(N\cap A_k\) or \(G\cap A_k\), with \(k\) outside that pair.
* \(N\cap A_i,\ G\cap A_j\) with \(i\ne j\).
* \(N\cap G\) and a contact pair, giving a constant value of \(F\).

The first two types, apart from the forbidden \(L=0\), give \(14+60=74\) lines. [Geometry §3](geometry.md#3-marks-and-the-mixed-point-forced-at-lambda) describes the incidence exclusions needed for the other lines and their proof.

For \(q=3,19\), use the following local values and then sufficiently close rational approximants, simultaneously at both primes. Let \(D_c=1501\), \(h=q^{D_c}\), and
\[
  \alpha_0=d_0'=0,\quad
  \alpha_i=1+q^{2e_i},\quad (e_1,e_2,e_3,e_4)=(2,6,3,4),
\]
\[
  (d'_1,d'_2,d'_3,d'_4)=(q^2,q^{10},q^2+q^{44},q^{10}+q^{54}),\qquad
  \beta_i=-q\alpha_i+h d'_i .
\]
Thus in \(z=(F-q)/h,\ y=x/h\), the equations are \(y=\alpha_i z+d_i'\). Let \(P_{ij}=(z_{ij},y_{ij})\) be their pair crossings. The line through \(P_{13},P_{24}\) is \(z+g y+\gamma_L=0\). Normalize \(L\) at \(q\) as \(F-q+g x+h\gamma_L\), and choose \(\kappa_L\) of order \(-1\). Take \(c\) a unit and \(\lambda\) of order at least 20 there. Normalize \(\kappa_a\) such that \(a\), expressed in terms of **unscaled** \(A_i\), has the same order as
\[
                q^{400}\frac{\prod_{i=1}^4 A_i}{L^2M}.
\]

Here are the finite tests used for the uniform valuation assertions. The [companion script](cluster36.py) computes every direction by rational cross products. At both primes \(v(g)=38\). The orders of \(\alpha_i-\alpha_j\) lie in \(\{0,4,6,8\}\). For distinct \(i,j,k\), the orders of \(r_{ijk}=y_{ij}-\alpha_k z_{ij}-d'_k\) lie in \(\{-4,-2,0,2,4,6,10,18\}\). For a diagonal of two disjoint contact pairs, other than the prescribed diagonal through \(P_{13},P_{24}\), write \(b\) for the slope in the \(z,y\) frame. The orders of \(b-\alpha_i\), including \(i=0\), lie in \(\{-8,0,4,6,8,10,20,22\}\). All relevant intercepts in that frame have order at least \(-100\), as follows directly by substituting the preceding bounds in the cross products. The listed differences and slopes are nonzero. These are open tests for \(q\)-adic approximation of the five lines.

Suppose \(\eta=v(F)\) is odd with \(F/q\) nonsquare. Put \(w_c=\min(\eta,1)=v(F-q)\), also odd. On an ordinary diagonal above, each \(v(A_i)\) equals \(w_c+v(b-\alpha_i)\). On the line through \(P_{ij}\) and \(G\cap A_k\), for each \(l\ne k\) it equals \(w_c+v(\alpha_k-\alpha_l)\), and \(v(A_k)=D_c+v(r_{ijk})\). For the line through \(P_{ij}\) and \(N\cap A_k\), the slope differs from \(\alpha_k\) by \(h r_{ijk}/(q+h z_{ij})\). The same formula holds for \(l\ne k\), and \(v(A_k)=\eta+D_c-1+v(r_{ijk})\). In all cases \(v(M)\ge w_c-8\), giving
\[
 v(L)=w_c,\quad v(B)=v(S)=w_c-1=\beta.
\]
Every \(v(A_i)\) is odd. The relative order \(\delta_a\) is odd, at least 377 on ordinary diagonals, at least 1913 on the mixed lines with \(k\ne0\), and at most \(-1095\) for \(k=0\). Indeed the ordinary expression is \(401+\sum_{i=1}^4 v(b-\alpha_i)-v(b)\). In the mixed expressions the excess order of \(A_k\) above \(w_c\) is at least \(1500+v(r_{ijk})\), regardless of the sign of \(\eta\). The direct script verifies the extrema of these piecewise linear expressions as well. We now exclude these 74 lines using the gate.

### Exclusion on the 74 lines

We have \(vB=vS=\beta\) and \(\delta_a\) odd with \(|\delta_a|\ge300\) at the indicated small prime. At 3,19, write \(b=\beta\), \(e=\delta_a\), \(p=b-e\), and keep \(r=v(R_g)\). By §4 the signed projection bound (2) holds. The line estimates give \(v(T)\ge b-15\) by the displayed formulas for \(A_1,A_2,L\), since each \(v(A_i)\ge b+1-8\), including \(A_0=M\). The three summands \(\varepsilon R_g^2,\zeta R_gT,\chi_M M^2\) in V have orders strictly greater than
\[
 10000+2b+e/2,\qquad 9985+2b+e/4,\qquad 9985+2b.
\]
When \(e<0\) they therefore exceed \(2b+e=v(aB)\). When \(0<e\le3000\) the same holds. For \(e>3000\) they exceed \(p\). To see the last statement, the inequalities follow at once for \(b=0\), and if \(b<0\) only the mixed \(G\cap A_k\) cases with \(k\ne0\) can have \(e>3000\). On these \(e+b\ge1000\) by the same formulas. In the positive case the comparisons below always use a least order at most \(\min(p,2b+e)\), so these three terms do not interfere. In the rest of the argument write e for \(v(E)\), returning to \(\delta_a\) for the relative order of a.

If \(d>0\), the distinct parities in the first equation give
\[
                  2j\ge r-d,\qquad \mu_a-2d\ge r-d,\qquad
                  d<3\delta_a/4.                                \tag{3}
\]
If \(d=0\) the general estimate \(2j\ge\min(r,\mu_a)\) suffices. For \(\delta_a<0\), (3) forces \(d=0\). One has \(v(E)=\mu_a+1<-1\) and \(2j,2k\ge\mu_a\). Hence \(v(U)\ge-1\), so \(v(PU)\ge\beta-\delta_a-1>2\beta+\delta_a\). The term \(aB\) has odd order \(2\beta+\delta_a\), below the required order of \(V\), and \(C^2\) cannot cancel it.

For \(\delta_a>0\), put \(p=\beta-\delta_a<0\), odd. Equations (1) and (3) yield \(j>p/2\). If \(2d<-p\), (2) gives \(c_0,k>p/2\), and \(P\) is uniquely lowest in \(UE\). Thus \(E\ne0\) and \(e=v(E)>p\), since \(-1,-2d,\mu_a+1>p\). Hence \(v(PU)=2p-e<p\), against \(v(C^2)>p\). A tie with \(v(aB)=2\beta+\delta_a\) would require \(e=-3\delta_a\). But the constant and trace terms of \(E\) have orders \(-1\) and at least \(-2d>-3\delta_a\), so a term of order \(-3\delta_a\) in \(E\) is possible only from \(\xi a\), whose order \(\mu_a+1\) is even. This proves impossibility in the first case.

If \(2d>-p\), we have \(v(E)=-2d\). At least one of \(c_0,k\) equals \(-d\), as a moving pole matching \(W\) would make \(j=-d\), contradicting \(j>p/2\). Both are \(\ge-d\), so \(v(U)\ge0\). If \(c_0=-d\), the term \(C^2\) is below \(p\) and cannot tie \(aB\). Otherwise \(k=-d\) gives \(v(U)=0\), so \(v(PU)=p\). The term \(aB\) cannot tie it since \(\beta=-2\delta_a\) would contradict \(d<3\delta_a/4\). This contradicts (1).

## 6. Ordered lifts and terminal normalization

The retained coefficient \(\kappa_a\) is free of any prescribed squareclass. This is possible because there are **five** finite shifts in the parameter below.

For an integer input \(X=n\ne0\), choose \(A_*=[n]R_1\) and the associated \(a_s,z_s,F\) before the packet. At zero take the branch \(a_s=1,\ z_s=w_s=0,\ h=1/p_s,\ s=p_s+1,\ t=-h-1\). These satisfy all moving equations and give \(F\) independently of the free nonzero field element \(p_s\). In both branches the lower bounds of §1 exclude all coincidences between the five shifts or with zero in the restrictions to the line \(F=\text{constant}\) for all sufficiently large \(\Lambda\). More explicitly every forbidden coincidence of two distinct fixed lines or zero leading coefficient of a nonconstant affine factor has fixed image, and \(h(F)\ge\log\Lambda-O(1)\). We require \(L\) and \(S\) to have nonzero coefficient at \(x\), and take \(\lambda\) and \(c\) generic subject to the specified approximations.

Set \(z=1/x\). For the current input
\[
                   aB=\chi(F)\frac{\prod_{i=1}^4(z-r_i)}
                                          {z^2(z-r_L)} ,
\]
where the five distinct finite rational shifts \(r_i,r_L\) never vanish, and the nonzero rational leading coefficient \(\chi(F)\) includes \(\kappa_a\Lambda^{-1001}\). Put \(z=\sigma v_0\) with \(\sigma=7/\chi(F)\). Then
\[
              aB=7\,\frac{\prod_{i=1}^4(v_0-r_i/\sigma)}
                                   {v_0^2(v_0-r_L/\sigma)}.
\]
Apply [Packet](../sextic26_20261212/packet.md) as in Smooth 38 §9 with the five shifts \(r_i/\sigma,r_L/\sigma\). Clear their denominators by a common square, require the square parameter divisible to prescribed orders at 2 and 7, and include a zero shift for numerator unit conditions if needed. Avoid the support of all constants, all coincidences and zeros of the shifts, and all finite exclusions in the interpolation below, including n and the fixed difference's bad support when \(n\ne0\). The five shifted numerators over the common square denominator are distinct primes \(p_i\equiv1\bmod8,\ 3\bmod7\), and
\[
                  j_0=\operatorname{sqf}(aB)=7\prod_{i=1}^5 p_i .
\]
The parameter \(v_0\) is arbitrarily large positive at infinity and has arbitrarily deep even poles at 2 and 7. Thus \(x\to0,\ B\to B_0\ne0,\ S/B\to c,\ |a|\to\infty\) locally. We take \(0<c<1/100,\ v_2(c),v_7(c)\ge10\).

### The four positive contacts

At each of the five primes \(l\) the odd annihilators \(c_t\) of Packet annihilate the reductions of \(R_1\) by the isogeny. They are coprime to one another over **all** slots, below the smallest chosen prime and prime to the preliminary modulus and to 7. Write \(b\) for the variable reference label, \(o,i\) for the two ordered slots, and take
\[
 \alpha'_t=-c_t/\log_{E_1}([c_t]R_1),\qquad
 d=\max_t(-v_l\alpha'_t),\qquad b_t'=l^d\alpha'_t .
\]
Each \(-v_l\alpha'_t\ge1\). Choose the orientation so that **both** \(\nu_o b'_o+\mu_i b'_i\) and \(\nu_o b'_o-\mu_i b'_i\) are units. At unequal raw depths this is automatic. At equal depths simultaneous failure of the two orderings would give \(\operatorname{Nm}(\nu/\mu)^2=1\) modulo \(l\), excluded. Choose \(\lambda_W\) so \(\lambda_{W,o}\pm\lambda_{W,i}\nu_o/\mu_i\ne0\) in either ordering, and exclude all primes dividing these fixed values.

Take \(b\equiv0\bmod c_o,\ b\equiv1\bmod c_i\). At the four positive contacts solve
\[
        \nu_o b'_o(b-1)-\mu_i b'_i b\equiv0\bmod l^{2d+1}.
\]
This linear equation with unit slope gives \(v_l(b)=v_l(b'_o),\ v_l(b-1)=v_l(b'_i)\). Both formal depths are d and the chord and logarithm estimates of Smooth 38 §9 give
\[
    W_o=\alpha_o'/b+O(l^d),\qquad W_i=-\alpha_i'/(b-1)+O(l^d).
\]
Thus \(\nu_o W_o+\mu_i W_i\) is integral, since division by \(l^d b(b-1)\) costs at most \(2d-1\) digits.

Take \(H=[b]R_1\) and for \(n\ne0\) take \(U_{\rm mov}=[n]H,\ V_{\rm mov}=[n]\left(H-R_1\right)\). Their difference is the already fixed \(A_*\), so the secant lift gives exactly the chosen \(a_s,z_s\). At zero choose \(p_s\) near \(W-1\) and \(1/p_s\) near \(W-1\), to depth d in slots \(o,i\) respectively. In both branches the same formal estimates give \(c_0,k\ge d,\ v_o(h),v_i(p_s)\ge d\). In slot o one has \(p_s=W+O(1)\), and in slot i one has \(h=W+O(1)\). Hence
\[
  j\ge0,\quad v_l(\Delta)\ge-d,\quad
  v_l(L_r)=v_l(L_r+\kappa)=-d,\quad v_l(E)=-2d.
\]
For the last two estimates use the noncancellation of the \(\lambda_W\)-weighted slopes and the distinct conjugates of \(\gamma\). Since \(P\) has order \(-1\), it follows that \(r\ge1,\ v_l(U)\ge d,\ v\ge0\). Here \(B,B\pm S\) are units by the shift exclusions, and \(A\) in §2 is integral. Thus \(\mathscr H\) is a square unit at each of these four primes.

### The diagonal contact

At the fifth selected prime \(l\) use a formal reference in the same orientation convention. The three roles of \(L\) at this prime are \(v(B)=1,\ v(S)=0,\ v(T)=-1\), hence \(v(a)=-2,\ v(P)=2\). All fixed new constants are units. Choose an \(l\)-adic unit \(R_*\) with
\[
 \varepsilon R_*^2+\zeta R_* T+aB+\chi_M M^2=0.
\]
After multiplication by \(l\), reduction is linear with nonzero constant term and nonzero derivative. It suffices to attain \(v(R_g-R_*)\ge2\).

Use the above annihilators and orientation at this fifth prime. Parametrize by \(b=l^{v(b_o')}z\) when \(b_o'\) is nonunit, \(b=1+l^{v(b_i')}z\) when \(b_i'\) is nonunit, and \(b=z\) when both are units. Use \(z\) reducing to a nonzero residue, also avoiding 1 in the last case. Then both formal depths are \(d\), and
\[
 W_o=\alpha_o'/b+O(l^d),\qquad W_i=-\alpha_i'/(b-1)+O(l^d).
\]
Consider the \(l\)-integral equation
\[
 l^{2d}\left(\Delta+\delta_0+(J^2-R_* (L_r+\kappa))/a\right)=0.            \tag{4}
\]
On each residue disk above, the quantities \(l^dW_t,l^{2d}x_0,l^{2d}x_1,l^d J,l^d L_r\) are integral analytic functions in the normalized variable \(z\). This follows by the formal expansions used in Smooth 38, since the argument of the formal exponential is \(l^d\) times a unit analytic function with integral coefficients. The inverses required on a fixed unit residue disk are expanded about that unit. The nonformal companion is a fixed good point translated by the same parameter. For \(n\ne0\) use the ordinary lift with \(U_{\rm mov}=[n]H,\ V_{\rm mov}=[n]\left(H-R_1\right)\). The selected primes avoid \(n\) and the finite support of the fixed difference. For \(n=0\), take \(p_s=W-1\) in the first slot and \(1/p_s=W-1\) in the second to define the local analytic substitute in (4), and then approximate to any needed precision by weak approximation.

Reduction of (4) is \((\nu_o b'_o/b)^2-(\mu_i b'_i/(b-1))^2=0\) with the common powers first canceled. Each sign has a simple root in the indicated units. At unequal depths one reduced term is constant and the other is a nonzero multiple of \(1/z^2\). At equal depths the two linear factors after multiplication by \(z^2(z-1)^2\) each have nonzero slope by the orientation just chosen. Hensel lifting gives any desired precision in (4), in particular \(v(R_g-R_*)\ge2\).

For \(d>1\), \(v(E)=-2d\) since the two \(\gamma\)-weighted abscissae no longer cancel. For \(d=1\), the two signs give distinct possible leading residues for that part of \(E\) after multiplication by \(l^2\). They are a common nonzero multiple of \((\nu_o b'_o\pm\mu_i b'_i)^2\), different since the raw depths then both equal one. The term \(\xi a\) is fixed independently of \(b\), so at least one sign gives \(v(E)=-2\). Use that sign.

In both branches \(c_0,k\ge d,\ j\ge-d\), hence \(v(U)\ge0\). We get \(r=0,\ v_l(V)\ge1\) by the defining choice of \(R_*\), and \(v_l(A)\ge2\) in the determinant identity. Consequently \(\mathscr H\) is a square unit at \(l\). All congruences in the normalized variable can be imposed by the same ordered CRT as for the other four primes.

### The real, 2-adic and 7-adic places

Every selected prime is 1 modulo 8 and 3 modulo 7 by the specified Gaussian ray. Thus \(aB\) has squareclass 7 at 2 and 21 at 7, and is positive real. Choose \(-\varepsilon>0\) in precisely those two local squareclasses. In this paragraph h is a new local parameter, separate from the secant coordinate. Put
\[
 h=(-aB/\varepsilon)^{-1/2}
\]
locally, so \(h\) tends to zero as the packet grows. In particular \(a=-\varepsilon/(B h^2)\). The parameter \(x\) tends to zero and \(T,B,S\) tend to finite limits with \(B_0\ne0\), \(S_0/B_0=c\).

Choose a fixed integer \(b_*\ne0,1\) and prepare the reference index near \(b_*\) at 2 and 7, working inside an arithmetic progression on which the local parameter is analytic. Require
\[
 L_r([b_*]R_1)+\kappa\ne0,\qquad
 \frac{d}{d b}\Delta([b]R_1)\big|_{b=b_*}\ne0
\]
at both places. These are simultaneous open nonvanishings after choosing \(b_*\). Indeed the analytic functions along any sufficiently fine progression are nonconstant for \(\Delta\) and not identically zero for \(L_r+\kappa\), since the global subgroup on the simple abelian surface is Zariski dense even on that progression. Alternatively choose any regular \(b_*\) and avoid the zeros by weak approximation of the coefficients, using the nonzero local logarithm tangent and the nonzero ordinate of \([b_*]R_1\). Choose \(\delta_0\) sufficiently close to \(-\Delta([b_*]R_1)\) at both places so \(\Delta+\delta_0\) has a simple local zero in the chosen disks. Keep the disks disjoint from \(b=0,1,1/2\). This avoids the moving chart singularities for every nonzero \(n\), since the three corresponding local logarithms of \(H,H-R_1,2H-R_1\) are nonzero. Thus all functions are bounded near the root for each fixed input. At zero take a regular nonzero \(p_s\) on the prepared disks, independently of the formal approximations.

The integer labels in any arithmetic progression are dense on the real two-torus. Indeed the two real groups of \(E_1\) are connected. An integral relation between the two normalized elliptic logarithms would give an integral dependence of the two elliptic points after identifying the curves by the real isomorphism with scaling \(\sqrt{d_2/d_1}\), where \(d_1,d_2\) are the conjugates of \(d_0\). Conjugating this isomorphism over \(K\) changes its sign since \(d_2/d_1\) has squareclass 7, and subtraction contradicts nontorsion unless both coefficients vanish. On the two real slots take \(H_o\) near the origin and \(H_i\) near \(R_1\), so \(\nu_o^2 x_0\) and \(-\mu_i^2 x_1\) have opposite unbounded leading signs. Varying the second slot gives a simple zero of \(\Delta+\delta_0\). Choose the first slot sufficiently close to the origin and choose the sign in the other slot to avoid \(L_r+\kappa=0\), since one of the two leading signs does not cancel. For each fixed input choose the points away from the finite coordinate poles. Here and at the finite places use one analytic local reference parameter \(b\) transverse to \(\Delta+\delta_0=0\).

Prescribe a finite nonzero local value \(V_0\) as below. Solve for \(b,z_r=hR_g\) by the equations
\[
 \begin{split}
 \Delta+\delta_0+J^2/a-z_r(L_r+\kappa)/(ha)&=0,\\
 \varepsilon(z_r^2-1)+\zeta h z_r T+h^2(C^2+PU+\chi_M M^2-V_0)&=0 .
 \end{split}
\]
These are analytic at \(h=0\). In particular \(P=O(h^2), E^{-1}=O(h^2), U=O(h^2)\), since \(\xi\ne0\) and the input is fixed. At \(h=0,x=0\) the simple root in \(b\) and \(z_r=1\) give invertible diagonal Jacobian. The local implicit function theorem supplies the desired roots at sufficiently small \(h,x\). This solves the exact local gate equations with \(V=V_0\). Use the ordered CRT followed by real density to approximate these open conditions as closely as necessary, including at the prepared primes, since the only deepening in the preliminary modulus is by powers of 2 and 7. At zero use weak approximation also for the local data of \(p_s\).

Now \(R_gV\) tends to infinity locally, and
\[
 t_0=\frac{aV^2}{B R_g^2}\longrightarrow -\varepsilon V_0^2/B_0^2.
\]
Choose \(V_0\) to put the real limit at \(c\), and at 2 and 7 to put its valuation strictly between 4 and \(2v_p(c)-4\). A fixed valuation parity still leaves an integer in the indicated open interval.

By the norm identity, up to a nonzero square, \(\mathscr H\) is
\[
  1-\frac{t_0+2S/B+(S/B)^2/t_0}{(1+S/B)^2}
       \left(1-\frac{(B-S)^2}{R_gV}\right)^{-2}.
\]
It is positive at infinity since \(4c/(1+c)^2<1\). The displayed expression is a square unit at both 2 and 7, by the preceding orders. The asymptotics mean that for fixed input the approximations can be made sufficiently strong at all places. The parameters have avoided \(B\pm S=0,E=0,L_r+\kappa=0\).

### Completing the two implications

Let \(k_0\) be the positive squarefree representative of \(\mathscr H\). Then \(j_0\equiv7\bmod8,\ k_0\equiv1\bmod8\). The local squares at divisors of \(j_0\) give coprimality and make \(k_0\) a square modulo each prime of \(j_0\). Conversely \(j_0\) is a square modulo each prime of \(k_0\), since a binary norm with nonsquare unit class has only even orders at nonzero values, contradicting §2 at such a prime.

When \(k_0=1\) put \(p'=q'=0\). Otherwise use Bhargava–Burungale v2 Theorem 2.3 exactly as in [Norm 37 §4](../norm37_20261212/README.md#4-seven-terminal-witnesses), taking \(\zeta'=aB\). For the two twists \(D'=n',n'k_0\) take the supplied point with \(y'\ne0,\ x'=\zeta' r'^2\). The values \(s_{D'}=y'/(r'(x'-D'))\) are finite and
\[
         s_{D'}^4-(\zeta')^2
          =\frac{4(\zeta')^2x'D'}{(x'-D')^2}\in\zeta'D'\mathbf Q^{\times2}.
\]
Take these as \(p',q'\). In either case define \(P'=(p')^2/a,\ Q'=(q')^2/a\). Choose a square root and put
\[
 K'^2=\mathscr H\frac{B^2-(P')^2}{B^2-(Q')^2},\qquad
 U'=\frac{(B+Q')K'}{B+P'},\qquad V'=\frac{(B-Q')K'}{B-P'} .
\]
The root is rational by the two squareclasses, and all denominators are nonzero since \(aB\) is positive and nonsquare. This supplies all 36 coordinates for every integer, including zero.

Conversely, any rational zero with \(X\ne0\) gives the nonzero integer label m of §1. Sections 2–5 give exactly the local conditions used in [Mass](mass.md). That proof and [Coefficients](coefficients.md) exclude \(X\ne m\) for the specified prime. Hence the projection is exactly \(\mathbf Z\).

## 7. Reproduction

Run these commands from the repository root with Python 3.12 and SymPy 1.14. The last two checks import the fixed isogenous arithmetic from the sibling Smooth 38 package.

```sh
cd papers/conditional_few_variables/plane36_20261212
python -B check36.py --compare independent36.json | diff -u plane36_receipt.json -
python -B independent36.py --compare plane36_receipt.json | diff -u independent36.json -
python -B rational36.py | diff -u rational36.json -
python -B cluster36.py | diff -u cluster36.txt -
python -B graph_sieve36.py | diff -u graph_sieve36.txt -
python -B padic36.py | diff -u padic36.json -
python -B padic36_deep.py | diff -u padic36_deep.json -
```

The three illustrative expansions in [the receipt](plane36_receipt.json) use \(L=x-2F-3,\ell_1=x-F-1,\ell_2=x+F-4,c_3=2,c_4=3\), \(\mu=1,\nu=-2-\rho,\alpha=1+2\rho,\gamma=1+\rho,\lambda_W=1-\rho\). The ordered parameters are \((\Lambda,w,\kappa_a\Lambda^{-1001},\kappa_L,c,\lambda,\xi,\kappa,\delta_0,\varepsilon,\zeta,\chi_M)\). These test the algebra independently of the global parameter conditions. Each rational residual is cleared by its least denominator and the integer polynomial is formed without dividing out content. The checks compare SHA-256 digests of the lexicographically sorted exponent-vector and coefficient pairs in compact JSON, in the slot order of §1. The three polynomials use 36 slots, have 26 quadratic residuals, degree four and content one, with 1,728, 1,731 and 1,731 terms.

The producer checks 48 evaluations and 24 adjusted exact rational lifts. The [independent audit](audit.md) includes a second set of 24 adjusted lifts and a [local replay](padic36.json) at 176081 using both orientations, all five positions and inputs \(0,1,2,-1\). All 120 cases pass at depth at least 149. An [unequal-depth replay at 47](deep-replay.md) gives another 142 local lifts, including both signs at the diagonal. It omits one primary chart meeting an excluded line in both orientations. The prime 47 serves only for the local test. The finite computations in [cluster36](cluster36.txt) and [graph_sieve36](graph_sieve36.txt) check the cluster constants and representative profiles. The arguments above and the linked proofs cover arbitrary depths. None of the sample runs computes the Vojta constants or specializes the defining prime.
