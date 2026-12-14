# Signed roots of odd multiples

**12 December 2026.** This lemma gives the elliptic identities for the centered carrier and the sign in its comparison. It also covers tangencies and the points above the kernel of the dual isogeny. All points, roots, slopes and labels in the proofs are auxiliary to the verification.

## The reference pair

Use the curves and group calculation of [Smooth Trace 38](../smooth_trace38_20261212/README.md). Write \(K=\mathbf Q(\rho)\), \(\rho^2=2\), \(\theta=1+\rho\), \(d=3-\rho\), \(b=2\rho/\theta\), and
\[
  E\colon y^2=x^3-d^2x,\quad R=(\theta,\theta b),\qquad
  E_1\colon y^2=x^3+4d^2x,\quad R_1=\phi R=(a_0,a_0b_0).
\]
Here \(a_0=24-16\rho,\ b_0=-2+7\rho/2\). Put \(T_0=(0,0)\) on \(E\) and \(T_1=(0,0)\) on \(E_1\). The isogenies are
\[
 \phi(x,y)=(x-d^2/x,y(1+d^2/x^2)),\qquad
 \psi(x,y)=(S^2/4,Sq/8),\quad S=y/x,\quad q=x-4d^2/x.
\]
Use \(S\) on either curve. The quantity \(q\) here belongs to \(E_1\), where \(q^2=S^4-16d^2\). The composites in both orders are doubling. In these coordinates
\[
 E(K)=\mathbf Z R\oplus E[2],\qquad E_1(K)=\mathbf ZR_1\oplus\{O,T_1\}.
\]
In particular \(\psi E_1(K)=2E(K)\). The abscissa map to \(K^\times/K^{\times2}\) on \(E\), with values \(1,-1\) at \(O,T_0\), has kernel \(2E(K)\). Indeed the images of \(R,(d,0),T_0\) are the independent classes \(\theta,d,-1\), by their norms and real signs.

Define functions on \(E_1\) by
\[
 F_0=\frac{q-2bS}{S^2-4\theta},\qquad
 F_-=-\frac{q+2bS}{S^2-4\theta},\qquad
 Z_0=\frac1{S^2-4\theta}.
\]
A point \(H\) in \(E_1(K)\) cannot have \(S^2=4\theta\). The values of \((F_0,F_-,Z_0)\) extend at \(O,T_1\) to \((1,-1,0),(-1,1,0)\) respectively. Translation by \(T_1\) negates \(S,q\) and therefore both root functions. The addition formula, using \(b^2=\theta-d^2/\theta\), gives
\[
 \theta F_0(H)^2=x(\psi H+R),\qquad
 \theta F_-(H)^2=x(\psi H-R),\qquad
 F_-(H)=F_0(H-R_1).                                      \tag{1}
\]
For the last identity the squares agree since \(\psi R_1=[2]R\). Evaluating at \(H=R_1\) gives \(F_-(R_1)=1=F_0(O)\), fixing the sign of the rational-function identity.

The three functions give exactly the \(K\)-points of the affine chart
\[
       F_0 F_-=-1-4(\theta+d^2/\theta)Z_0,\qquad
       (F_0+F_-)^2=16 b^2 Z_0(1+4\theta Z_0).             \tag{2}
\]
Substitution proves both rows. For \(Z_0\ne0\) put \(S=-(F_0+F_-)/(4b Z_0)\) and \(q=(F_0-F_-)/(2Z_0)\). The rows give \(S^2=4\theta+1/Z_0\) and \(q^2=S^4-16d^2\). Hence \(x=(S^2+q)/2\) satisfies \(x(S^2-x)=4d^2\), and \(y=xS\) recovers \(H\). At \(Z_0=0\) the only solutions are the two extensions just given. For \(H=[h]R_1+\tau_H\), the points in (1) are \([2h+1]R,[2h-1]R\).

## The moving pair

Let \(\kappa\in K^\times\). Suppose \(u,v,w,\ell_m\in K\) satisfy
\[
 \theta(u^2+v^2)+w^2=\ell_m^2,\qquad
 z=\theta uv+\ell_m w,\qquad z^2=w^4-d^2\kappa^4.         \tag{3}
\]
Then \(w\ne0\), as \(-1\) is nonsquare. If \(u=0\), substitution gives \(\theta v^2w^2=-d^2\kappa^4\), impossible at the embedding with \(\theta>0\). This also excludes \(v=0\). Set \(B_m=\theta uvw\). The cubic identity
\[
 t^3-d^2\kappa^4 t-(\ell_m t+B_m)^2
    =(t-\theta u^2)(t-\theta v^2)(t-w^2)                 \tag{4}
\]
follows by expanding the coefficients with (3). Denote the intersections of the line \(\kappa^3 y=\ell_m\kappa^2x+B_m\) with \(E\) by \(P_u,-P_v,-A_m\), in the order of the three displayed roots \(t=\kappa^2 x\), with multiplicity. Thus \(P_u-P_v=A_m\). Their abscissa classes are \(\theta,\theta,1\), so none is a point of order two and for unique integers \(i,j\)
\[
 P_u=[2i+1]R,\qquad P_v=[2j+1]R,\qquad A_m=[2(i-j)]R,\quad i\ne j.
\]
There are unique lifts \(U=[i]R_1+\tau_U\) and \(V=[j]R_1+\tau_V\) with
\[
                  u=\kappa F_0(U),\qquad v=\kappa F_0(V).
\]
The two signs in each lift are exactly the translates by \(T_1\). For \(D_1=U-V\) one has
\[
            S(D_1)=2w/\kappa,\qquad x(D_1)=2(w^2-z)/\kappa^2.
                                                                    \tag{5}
\]

To prove the first sign in (5), initially take independent points \(U,V\) on \(E_1\) and put \(P_u=\psi U+R,\ P_v=\psi V+R\). Let \(B_0\) be the intercept of the line through \(P_u,-P_v\). By the product of the three abscissae, the two rational functions
\[
       B_0/(\theta F_0(U)F_0(V)),\qquad S(U-V)/2
\]
have equal squares on the integral surface \(E_1\times E_1\). At \(U=R_1,V=O\) one gets \(P_u=[3]R,\ P_v=R,\ F_0(U)=(1553+720\rho)/191,\ F_0(V)=1\). Direct addition gives \(B_0/(\theta F_0(U)F_0(V))=-1+7\rho/4=b_0/2\). This fixes the positive sign. The identity extends at a coincidence \(P_u=-P_v\) by the tangent. In fact the slope of the chord through \((x_1,y_1),(x_2,y_2)\) is also \((x_1^2+x_1x_2+x_2^2-d^2)/(y_1+y_2)\), regular there since \(y_1=y_2\ne0\). A vertical chord would give \(A_m=O\) and is excluded. In (4) the intercept is \(B_m/\kappa^3\), yielding the first formula in (5). Now \(y(A_m)=-w z/\kappa^3\) and \(\psi D_1=A_m\), so \(q(D_1)=-4z/\kappa^2\). Since \(2x(D_1)=S(D_1)^2+q(D_1)\), this proves (5).

Conversely any such \(U,V\) with \(i\ne j\) give (3). Take the indicated \(u,v\), put \(w=\kappa S(U-V)/2\) and let \(\ell_m\) be \(\kappa\) times the secant or tangent slope. The intercept identity and \(x(A_m)=w^2/\kappa^2\) give (4). Comparing coefficients gives (3) and hence (5).

## A uniform local sign

Use good odd primes outside a fixed finite set containing the supports of the coefficients and of their inverses. At each slot use the unramified valuation \(\nu(p)=1\), and write a point as formal if it reduces to \(O\). For \(H=[h]R_1+\tau_H\) define \(\epsilon(0)=1,\ \epsilon(T_1)=-1\). A pole of \(F_0(H)\) is equivalent by (1) to formality of \([2h+1]R\). In particular the order \(c\) of the reduction of \(R\) is odd. The reduced order of \(R_1\) is then also \(c\), by the two-element kernel of \(\phi\). Reducing \(H\) gives
\[
 H\equiv H_0+\tau_H,\qquad H_0=[(c-1)/2]R_1 .
\]
The rational function \(F_0(H)/S(\psi H+R)\) has square \(1/(\theta(1-d^2/x(\psi H+R)^2))\). It is regular and nonzero on the two points above \(-R\), since both numerator and denominator have simple poles there. Translation by \(T_1\) negates this quotient. The same statements hold after reduction away from a fixed finite set by good reduction of the curves, maps and divisors. Thus for \(\nu(F_0(H))=-e<0\)
\[
 F_0(H)=\epsilon(\tau_H)\gamma_0 S([2h+1]R)(1+O(p^{4e})),\qquad
 \gamma_0^2=1/\theta.                                      \tag{6}
\]
Here \(\gamma_0\) is the lift of the residue of that quotient at \(H_0\). It can depend on the slot. The relative precision follows by the formula for the square, \(\nu(x([2h+1]R))=-2e\) and odd residue characteristic. The same expansion at a pole of \(F_-(H)\) uses \([2h-1]R\) and the very same sign, by \(F_-(H)=F_0(H-R_1)\).

In particular suppose \(W\in\mathbf Q^\times\) is a unit at \(p\) and \(U=[i]R_1+\tau_U\). If the two values \(W F_0(U),F_0(H)\) have the same polar depth \(e\) and agree to order greater than \(-e\), then
\[
                  W(2h+1)\equiv
                    \epsilon(\tau_H)\epsilon(\tau_U)(2i+1)\pmod p.    \tag{7}
\]
Indeed \(z_E=-x/y=-1/S\) is the formal parameter and \(\log_E(z_E)/z_E\equiv1\bmod p\) there. Write \(L_U,L_H\) for the nonzero formal logarithms of \([2i+1]R,[2h+1]R\). Formula (6) gives \(W\equiv \epsilon(\tau_H)\epsilon(\tau_U)L_U/L_H\bmod p\). The exact equality \((2h+1)L_U=(2i+1)L_H\) proves (7) by multiplication. No label is inverted in the residue field. Replacing \(H\) by \(H-R_1\) gives the comparison with \(2h-1\).
