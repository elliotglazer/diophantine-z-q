# The centered carrier and its two projections

**12 December 2026.** The curve notation, the reference functions and the signed chord are in [Signed roots of odd multiples](odd_roots.md). Use \(\operatorname{Tr}\) and \(\operatorname{Nm}\) for the trace and norm from \(K=\mathbf Q(\rho)\). A quadratic row over this field means its two rational coefficient rows in \(1,\rho\).

## The thirteen carrier rows

Put \(W=2X+1\) for the affine expression in the rational input. Introduce a rational variable \(a\) and nine \(K\) variables
\[
            D,E_c,\lambda,f,g,Z,s,t,L.
\]
Use the rational row and the six field rows
\[
\begin{aligned}
 a&=W^2,\\
 D(D-a)&=E_c^2,& E_c&=d\lambda^2,\\
 fg&=-\lambda^2-4(\theta+d^2/\theta)\lambda Z,
 & (f+g)^2&=16b^2 Z(\lambda+4\theta Z),\\
 \theta s^2&=L(L+a),
 & \theta t^2&=L(L+2D)+aD.
\end{aligned}                                                    \tag{1}
\]
They cost twenty rational coordinates including the input. Write
\[
      u=s+t,\quad v=s-t,\quad
      w=D-a/2,\quad \ell_m=2L+D+a/2,\quad \kappa=W\lambda .
\]
The product \(\kappa\) is used only in the proof.

First suppose \(W\lambda\ne0\). Then \(D(D-a)\ne0\). Define
\[
 x_C=D/\lambda^2,\qquad S_C=W/\lambda,\qquad C=(x_C,x_C S_C).
\]
Since \(S_C^2=x_C-d^2/x_C\), the point \(C\) lies on \(E\) with nonzero abscissa and ordinate. Write
\[
 C=[m]R+\tau,\qquad m\ne0,\ \tau\in E[2].
\]
The center determines
\[
 \lambda=W/S_C,\qquad E_c=W^2d/S_C^2,\qquad D=W^2x_C/S_C^2.
\]
The normalized triple \(f/\lambda,g/\lambda,Z/\lambda\) satisfies the reference chart. It recovers \(H=[h]R_1+\tau_H\) and the two observed points \([2h+1]R,[2h-1]R\).

Direct expansion of (1) gives
\[
\begin{aligned}
 \theta(u^2+v^2)+w^2&=\ell_m^2,\\
 z=\theta uv+\ell_m w&=w^2-a^2/2,& z^2&=w^4-d^2\kappa^4.
\end{aligned}                                                    \tag{2}
\]
The moving-pair lemma recovers the signed lifts
\[
 U=[i]R_1+\tau_U,\qquad V_{\rm mov}=[j]R_1+\tau_V,\qquad
 u=\kappa F_0(U),\quad v=\kappa F_0(V_{\rm mov}).
\]
By (5) there, the abscissa and slope of \(U-V_{\rm mov}\) are \(a^2/\kappa^2,\,2w/\kappa\). These are exactly those of \(\phi C\), since
\[
 x(\phi C)=S_C^2,\qquad S(\phi C)=(x_C+d^2/x_C)/S_C .
\]
Consequently
\[
      U-V_{\rm mov}=\phi C,\qquad i-j=m,\qquad
      \tau_U-\tau_V=\phi\tau.                                   \tag{3}
\]
This includes all tangencies and the strata \(s=0,\ t=0,\ L=0,\ L=-a\).

Conversely, fix \(C,H,U,V_{\rm mov}\) as above with \(U-V_{\rm mov}=\phi C\). Take \(\lambda,E_c,D\) from \(C\), use \(\lambda(F_0,F_-,Z_0)(H)\) for \(f,g,Z\) and take the displayed \(u,v\). The signed secant or tangent gives \(w=\kappa S(\phi C)/2=D-a/2\) and \(z=w^2-a^2/2\). If its scaled slope is \(\ell_m\), set \(L=(\ell_m-D-a/2)/2,\ s=(u+v)/2,\ t=(u-v)/2\). The two identities in (2) for \(\ell_m^2\) and \(z\) are the sum and difference of the last two rows of (1), up to nonzero scalar factors. This proves the inverse without choosing square roots in the defining system.

## The contacts and the two characters

Write \(Q=-\operatorname{Nm} D\), a quadratic expression. For the contact use three rational variables \(A,P,B\) and two rows
\[
 AP=(\ell^2-Q)/4,\qquad
 B N_3=\kappa_B N_1N_2,\qquad N_i=\alpha_i A+P/\alpha_i+\ell.    \tag{4}
\]
Here \(\ell\) is a nonzero rational coefficient, for instance \(w_0\Lambda\) with fixed \(w_0>0\) a unit at \(\Lambda\). The \(\alpha_i\) are distinct nonzero rationals. Set \(\chi=\kappa_B\alpha_1\alpha_2/\alpha_3>0\), of odd order at both 3 and 5. Use \(\chi=15\Theta_0\) with \(\Theta_0\) coprime to 15 as in [Coefficients](coefficients.md). Use the identity
\[
                 4\alpha_i A N_i=(2\alpha_i A+\ell)^2-Q .     \tag{5}
\]

In the nonzero case above, \(D=\lambda^2x_C\). The abscissa classes of \(R,T_0,(d,0),(-d,0)\) on \(E\) are \(\theta,-1,d,-d\). Taking norms yields the rational squareclass
\[
 [Q]=[(-1)^{m+1}7^{\epsilon}],\qquad
 \epsilon=\begin{cases}
 0&\text{if }\tau=O,T_0,\\
 1&\text{if }\tau=(\pm d,0).
 \end{cases}                                                    \tag{6}
\]
At 5 the leading unit is nonsquare precisely for \(\epsilon=1\), and at 3 precisely for \(m\) even. Both primes are inert in \(K\). For either wrong class at \(q=3,5\), the valuation of \(Q\) is \(2v_q(D)\), using the unramified valuation in \(K\). All \(A,P,N_i,B\) are nonzero, and (5) implies
\[
 v_q(\alpha_i A N_i)=2\min(v_q(2\alpha_i A+\ell),v_q(D)).
\]
Hence \(v_q(AB)\equiv v_q(\chi)\equiv1\bmod2\). This conclusion is independent of the order of the free parameter and permits cancellation of any depth in \(2\alpha_i A+\ell\). The separate fixed-prime estimates exclude these two wrong classes. It follows that \(m\) is odd, \(Q\) is a nonzero rational square, and \(\tau_U=\tau_V\) by (3).

For clarity the exceptional cases of (1) are as follows.

* If \(W=0,\lambda\ne0\), then \(a=0,\ D=\pm d\lambda^2\), and \(Q\) has class \(-7\). The equation \(\theta s^2=L^2\) forces \(s=L=0\) and then \(t=0\). Thus the moving signals vanish. The reference chart is unchanged. Equation (5) again gives the odd order at 5, and the 5-adic exclusion uses zero moving signals on this branch.
* If \(\lambda=0\), then \(D=0\) or \(a\). The reference equations give \(fg=0,\ (f+g)^2=64b^2\theta Z^2\). Since \(\theta\) is nonsquare, \(f=g=Z=0\). For \(D=0\) the last row gives \(\theta t^2=L^2\), and for \(D=a\) it gives \(\theta t^2=(L+a)^2\). Accordingly \(L=0\) or \(-a\) and \(s=t=0\). In either case \(Q\le0\), so \(AP>0\). The row \(BT=\gamma^2 A^2\), with \(\gamma\ne0\), gives \(B\ne0\). No \(N_i\) vanishes. Indeed a vanishing in (5) requires \(Q=0,\ 2\alpha_i A=-\ell\), so at most one could vanish, contrary to (4). Thus \(\alpha_i A N_i>0\) for every \(i\), and \(AB>0\) by \(\chi>0\). Also \(AT>0\). For
\[
 \Phi=\mu A(B+T)+\xi(1+\Theta_0^2\operatorname{Nm}E_c+10c a^2),
       \qquad \mu,\xi>0,\ c>0,\ \Theta_0>0,                                        \tag{7}
\]
we have \(\Phi>0\), since \(E_c=0\). All four comparisons below vanish, contradicting the first comparison row. This also covers \(W=\lambda=0\).

## The scalar source

On the surviving components put \(h_c=(m-1)/2,\ H_c=[h_c]R_1,\ f_c=F_0(H_c)\). Then \(C=\psi H_c+R+\tau\). If \(\tau=O\), we have \(x_C=\theta f_c^2\). If \(\tau=T_0\), then \(x_C=-d^2/(\theta f_c^2)\). Define respectively
\[
 t(C)=\operatorname{Nm}(S_C/f_c),\qquad
 t(C)=\operatorname{Nm}(S_C f_c/d).
\]
In each case \(t(C)^2=-\operatorname{Nm}(S_C^2/x_C)\). Take
\[
            q_0=W^2/t(C),\qquad Q=q_0^2,\qquad
            F=q_0/\ell=W^2/(\ell t(C)).                           \tag{8}
\]
These choices enter the proof only. The functions before the norm have divisor the pullback under \(H_c\mapsto C\) of
\[
                     (d,0)+(-d,0)-2(T_0).
\]
Indeed their squares are nonzero constants times \(S_C^2/x_C=1-d^2/x_C^2\), a unit at \(O\). The map is étale of degree two on each geometric elliptic factor. Hence taking the norm gives the vertical and horizontal sums with all zeros simple and all poles double.

For every inert \(\Lambda\) the order of \(t(C)\) is even. When \(\Lambda\equiv3\bmod8\) and \(7\) is square modulo \(\Lambda\), away from the fixed bad primes it even has order zero uniformly. In fact \(d\) is square over \(\mathbf F_{\Lambda^2}\) since its norm is 7. The reduced curve is isomorphic there to \(y^2=x^3-x\), whose \(\Lambda\)-Frobenius has trace zero, by pairing \(x,-x\), and square \([-\Lambda]\). The group over \(\mathbf F_{\Lambda^2}\) is therefore the full \((\Lambda+1)\)-torsion. Its 2-primary part has exponent four. Since \(\operatorname{Nm}(\theta)=-1\) is nonsquare modulo \(\Lambda\), the reduction of \(R\) cannot be a double, by the duplication formula for the abscissa. Its 2-primary projection has order four. The same holds for \([m]R+\tau\) when \(m\) is odd, so \(C\) misses the identity and every point of order two. This proves the unit assertion.

Require \(v_\Lambda(\ell)\) odd and exclude from \(\Lambda\) the supports of the \(\alpha_i\), their differences and all their nonzero pairwise sums. Then \(v_\Lambda F\) is odd. Hence \(F\ne\pm1\), and the six numbers
\[
 r_{i,\pm}=(-\ell\pm q_0)/(2\alpha_i)
\]
are nonzero and distinct. A cross coincidence would give \(F=\pm(\alpha_i-\alpha_j)/(\alpha_i+\alpha_j)\) or \(F=\pm1\). If \(\alpha_i+\alpha_j=0\) the opposite-sign coincidence is impossible directly since \(\ell\ne0\). All finite values listed are units at \(\Lambda\). In particular \(AP\ne0\). As above \(BT=\gamma^2 A^2\) gives \(B\ne0\), and (4) excludes a single vanishing \(N_i\). Consequently
\[
 AB=\chi\,\frac{\prod_{i=1,2}\prod_{\pm}(A-r_{i,\pm})}
                   {\prod_{\pm}(A-r_{3,\pm})}.                  \tag{9}
\]
Equation (9) is valid at every surviving rational tuple.

## Comparison at an ordinary contact

Use \(\alpha,\beta\in K^\times\) and \(\eta\in\mathbf Q^\times\) and write
\[
\begin{aligned}
 J&=\operatorname{Tr}(\alpha(u-f)),&
 M&=\operatorname{Tr}(\rho\alpha(u+f)),\\
 K_c&=\operatorname{Tr}(\beta(v-g)),&
 N&=\operatorname{Tr}(\beta(g+\lambda)),\\
 R_g M&=J^2+\Phi,& V_g N&=K_c^2+\eta\Phi.
\end{aligned}                                                    \tag{10}
\]
For example take \(\mu=1/(15\Theta_0),\ \xi=\mu^3,\ \eta=2\) in (7) and (10), with \(\Theta_0\) the product of \(\Lambda\) and the additional split primes of [Split primes](split.md). The additional summand \(\lambda\) in \(N\) permits the prepared-place construction. We prove the comparison under the following local conditions at an odd prime \(p\) away from the coefficient supports and the fixed bad primes.

* \(W\) is a unit and \(D\) is integral at the two slots.
* \(v_p(\Phi)=-e\) for an odd \(e>0\), and \(v_p(R_g),v_p(V_g)>-e/4\).

For instance if \(v_p(A)=0,\ v_p(B)=\pm1\), the first hypothesis gives \(v_p(\Phi)=-1\) by \(BT=\gamma^2A^2\). For the first hypothesis when \(W,F\) are units, (8) gives \(v_p(\operatorname{Nm}D)=0\). A pole of \(D\) in one slot would require a zero in the other. By \(D=W^2/(1-d^2/x_C^2)\) these are simultaneous specializations to \((\pm d,0)\) and \(T_0\) respectively, a fixed finite set on the product. This describes exactly the deletion needed in that case.

Work in the unramified splitting field at \(p\), so the two slots are defined whether or not \(p\) splits. The rows (1) imply integrality of \(E_c,\lambda\), and \(w,z\) are integral. The roots \(u,v\) cannot both be polar in a slot. Otherwise the first row of (2) bounds the pole of \(\ell_m\) by the larger depth, contradicting integrality of \(z=\theta uv+\ell_m w\). The roots \(f,g\) cannot both be polar in a slot since their unscaled observed points differ by the fixed nonformal \([2]R\).

For either comparison row let \(m_0\) denote the order of its denominator \(M\) or \(N\), and \(j_0\) the order of its projection \(J\) or \(K_c\). Its right side has order exactly \(\min(2j_0,-e)\), since the two orders have opposite parity. Thus the denominator is nonzero and \(m_0<-3e/4\). Moreover \(j_0\le m_0\) is impossible. Indeed the output would have order
\[
 \min(2j_0,-e)-m_0\ \le\ \min(j_0,-e-j_0)\ \le\ -e/2 .
\]
This violates the assumed strict lower bound. Consequently each row has a polar denominator and a projection of strictly higher order.

Each comparison row needs at least two poles among its four entries over the two slots. With no pole the denominator would be integral. With exactly one pole, the projection would have the order of that entry and the denominator would have at least that order. At most four poles are possible in all, so each row has exactly two. In particular \(g\) has a pole as \(N\) does. If \(v\) had none, then \(K_c=-N+O(1)\), again impossible. Thus \(g,v\) have exactly one each. By the slot exclusions \(f,u\) also have one each.

If the poles of \(f,u\) were in different slots, then \(M=\pm\rho J+O(1)\), because the two embeddings of \(\rho\) have opposite signs. This makes the first row impossible. Thus \(f,u\) occur at a common slot \(o\), and \(g,v\) at its complement \(r\). In each pair the depths agree, since a unique deeper pole gives the same contradiction as a single pole. Write these depths as \(e_o,e_r>0\), with no equality between the two assumed. Since \(v_p(M)\ge-e_o,\ v_p(N)\ge-e_r\) and the projections have strictly higher orders,
\[
            v_o(u-f)>-e_o,\qquad v_r(v-g)>-e_r .
\]

Dividing by \(\lambda\) at each slot preserves strict improvement over the leading order. Since \(\lambda\) is integral the two unscaled pairs are still polar. Formula (7) of the signed-root lemma, first at \(H,U\), then at \(H-R_1,V_{\rm mov}\), gives
\[
 W(2h+1)\equiv\sigma(2i+1),\qquad
 W(2h-1)\equiv\sigma(2j+1)\pmod p ,
\]
where \(\sigma=\epsilon(\tau_H)\epsilon(\tau_U)=\epsilon(\tau_H)\epsilon(\tau_V)\) by (3) and (6). The sign is fixed for the rational tuple, in both orientations and at every such prime. Subtraction gives \(W\equiv\sigma m\bmod p\). Since \(m\) is odd, exact equality \(W=\sigma m\) implies \(X\in\mathbf Z\).
