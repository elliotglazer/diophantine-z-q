# Nonunit simple-prime comparison in the 41-coordinate dimension-two construction

The source is the affine substitution
\[
 W=B+q^{-1}+cX_2+\operatorname{Tr}(\lambda(a-Dz)),
 \qquad D_F=1+W^2.
\]
For nonzero input this is \(W=B+q^{-1}+X^2t\), where \(t=c+\operatorname{Tr}(\lambda x'(\phi(A_*)))\). The contact map and its receiver are those of `balanced_quartic41_20261212/two.md`, with the source register replaced everywhere by the affine expression \(W\). The row \(D_F=1+W^2\) remains quadratic. The input square, twelve field-component rows, four contact rows, nine receiver rows, and five pole rows give 31 quadratic rows in \(2+18+5+9+7=41\) coordinates.

## Local comparison

Exclude the fixed bad primes, including \(2,3,5,7,q\), coefficient support, and bad places for the elliptic identities. Let \(\ell\) be a retained simple prime with \(v_\ell(W)\ge0\), and set \(n=v_\ell(X)\ge0\). The unchanged pole gate gives \(v_\ell(R_*)\ge0\), \(v_\ell(J)\ge0\), and \(v_\ell(C_i)\ge1\). The reference part is independent of \(X\): the prime splits, and we orient the slots so \(H\) is formal in slot 1 and \(H-R\) formal in slot 2, both at depth \(d\ge1\). For \(W_0=A+B_r+b\), both slots have \(v(W_0)=-d\). The differences \(W_0-S=A-E\) in slot 1 and \(W_0+T=B_r-E\) in slot 2 have positive valuation. Consequently \(\gamma=s+h=p_s-t\) has depth \(-d\) in each slot.

Discard the primes of simultaneous poles of the two isogenous abscissae, including the inert ones. Write \(\sigma=v(f(A_*))/2\) in either remaining slot. When \(\sigma\ne0\), \(x'(\phi(A_*))=x(A_*)-D/x(A_*)\) has valuation \(-2|\sigma|\), since \(D\) is a unit. Thus a single such slot with \(|\sigma|>n\) makes \(X^2t\), and hence \(W\), polar. The integrality of \(W\) guarantees \(|\sigma|\le n\) at every remaining slot. This reasoning pays only the simultaneous radical and loses no set of numerator primes.

For \(Y=U,V\), put \(\beta_Y=v(f(Y))/2\). A nonzero \(\beta_Y\) is a formal depth at \(O\) if positive or its negative at \(T_0\) if negative. At a good odd prime, if \(E_{n+1}\) is the subgroup of formal points of depth at least \(n+1\), then \(|\beta_Y|>n\) is exactly membership in \(E_{n+1}+\{O,T_0\}\). This is a subgroup. Since \(|\sigma|\le n\), at most one of \(U,V\) belongs to that subgroup. Also, subtracting a point in \(E_{n+1}\) preserves the signed depth of a point with \(|\beta|\le n\). This follows from preservation of residue away from \(O,T_0\) and the filtration of the formal group at either torsion coset. Translation by \(T_0\) reverses the signed depth.

From \(hp_s=X^2x(A_*)\), \(hw=X^2 f(U)\), \(p_sw=X^2 f(V)\), we obtain in each slot
\[
 v(h)=n-\sigma+\beta_U-\beta_V,\qquad
 v(p_s)=n-\sigma-\beta_U+\beta_V .
\]
The following list covers every case, including zero slope and coincident-depth cancellation.

* When both \(|\beta|\le n\), the slopes \(s,t\) are integral. Then \(p_s-h=s+t\) is integral and \(hp_s\) is integral by \(|\sigma|\le n\). A negative valuation of either factor would make both factors have the same negative valuation. Hence both factors and \(\gamma\) are integral, impossible.
* When \(\beta_U>n\), \(\sigma=\beta_V\), \(t\) is integral, and \(v(h)=n+\beta_U-2\beta_V\ge\beta_U-n>0\). Therefore \(\gamma\) agrees with \(s\) to positive depth, and \(p_s=\gamma+t\) has depth \(-d\). Since \(v(\gamma)=v(s)=-d\), \(\beta_U=n+d\).
* When \(\beta_U<-n\), \(\sigma=-\beta_V\), \(t\) is integral, and \(v(p_s)=n-\beta_U+2\beta_V\ge-\beta_U-n>0\). Then \(\gamma=p_s-t\) is integral, impossible.
* When \(\beta_V>n\), \(\sigma=\beta_U\), \(s\) is integral, and \(v(p_s)=n+\beta_V-2\beta_U\ge\beta_V-n>0\). Therefore \(\gamma\) agrees with \(-t\) to positive depth, and \(h=\gamma-s\) has depth \(-d\). We get \(\beta_V=n+d\).
* When \(\beta_V<-n\), \(\sigma=-\beta_U\), \(s\) is integral, and \(v(h)=n-\beta_V+2\beta_U\ge-\beta_V-n>0\). Then \(\gamma=s+h\) is integral, impossible.

The selected formal point in each slot has depth \(n+d\), and the other weighted slope is integral. If \(U\) were selected in both slots, \(p_s-B_r=C+t+A+b\) would be integral in slot 1 and polar in slot 2, where \(p_s\) has depth \(-d\) and \(B_r\) positive. If \(V\) were selected in both, \(p_s-B_r\) would be polar in slot 1 and integral in slot 2, since \(p_s\) is positive in both. Each would give a unique negative contribution to the trace \(J\). Thus the orientations are complementary. They give positive-depth agreements \(s-S,t-T\) in the direct orientation, and \(t+S,s+T\) in the swapped orientation, in their respective reference slots.

For a selected point \(Y\) and its reference \(Z\), put \(\xi=X\) or \(-X\) according to orientation. The agreement \(v(\xi S_Y-S_Z)\ge1\) gives
\[
 -1/S_Y\,/\,(-1/S_Z)=S_Z/S_Y\equiv\xi\pmod{\ell^{n+d+1}}.
\]
The displayed ratio is integral of depth \(n\). Replacing both formal parameters by logarithms changes its value by a term of depth at least \(n+4d\); the formal log for \(y^2=x^3-Dx\) agrees with the parameter through relative depth \(4d\) at these good primes. Both precisions are at least \(n+2\). If \(j,k'\) are the free labels of \(Y,Z\), then \(k'\log Y=j\log Z\), since the torsion dies after doubling. Multiplying the congruence by \(k'\) gives \(j\equiv\xi k'\bmod\ell^{n+2}\) without any inversion of that label. The direct orientation gives \(j_U\equiv Xk\), \(j_V\equiv X(k-1)\). The swapped orientation gives \(j_V\equiv-Xk\), \(j_U\equiv-X(k-1)\). In either case
\[
                         m=j_U-j_V\equiv X\pmod{\ell^{n+2}}.
\]
The familiar modulo-square conclusion is therefore valid even at good numerator primes and even for \(m=0\).

## Other dependencies of the candidate

At the fixed inert \(q\), give the weight valuation two. For a formal abscissa at depth \(j\) the trace then has even valuation \(2-2j\), with leading residue in a fixed rational square class. Make \(-c\) lie outside that class, with \(c\) a unit mod \(q\), for the only possible cancellation \(j=1\). Then \(v_q(t)\) is always even. The offset \(B+1/q\) has depth \(-1\), hence \(v_q(W)=\min(-1,2v_q(X)+v_q(t))<0\). This supplies the same inert exclusion for the compact contact exceptional curves: \(v_q(u)=1+2v_q(W)\) is negative odd and \(v_q(7uD_F/T_p^2)=-1\) would contradict the pole block. On the zero branch \(a=1,z=w=0\) gives \(W=B+1/q+\operatorname{Tr}\lambda\), with the same real lower bound and pole at \(q\). The ordered contact and weak-approximation lifts are unchanged.

The trace coefficient \(t\) has geometric double poles along the two identity fibres upstairs. Its strict zero transform is smooth and disjoint from the strict pole curves provided \(-c\) avoids the finite affine critical values. At their crossing the two distinct leading directions arise from \(\lambda_1v^2+\lambda_2u^2\). One blowup suffices. The reduced-boundary argument of `two.md` now uses \([Z]=\pi^*P-2E\) instead of \(2\pi^*P-4E\). It gives arbitrarily small bounds in terms of \(h(t)\) for the simultaneous radical and \(E^+=\sum\max(0,v(t)-1)\log\ell\), up to a constant. For the lower height comparison one may use \(h(t)\ge(1-4\epsilon)h_P-O(1)\) by paying the exceptional height twice in \([Z]\), paying the Vojta truncation error and then discarding the simultaneous radical.

Uniformly in the positive integer \(B\), positivity gives \(h(X^2t)\le h(W)+\log q\): write \(W=A_1/B_1\) in lowest terms, so the positive numerator before reducing \(X^2t\) is \(qA_1-(qB+1)B_1\le qA_1\) with denominator \(qB_1\). Thus \(h(t)\le h(W)+2h(X)+\log q\). At input denominator primes, a first unit of valuation loss from \(X^2\) costs at most \(h(X)\) and the rest lies in \(E^+\). Positivity at infinity then gives \(h(W)\ge h(X)-E^+-O(1)\). A retained denominator prime where \(W\) is integral in fact has \(v(t)\ge2\), so all such primes cost at most \(E^+\). All retained nonnegative-input primes except the simultaneous radical satisfy the new comparison, with no separate numerator cost. Using the usual squarefree mass of the numerator of \(X-m\), for a false comparison this gives
\[
 .99h(W)\le \tfrac12 h(X)+E^++R_{\mathrm{sim}}+\tfrac12\log(1+|m|)+O(1).
\]
Together these estimates retain linear slack for an arbitrarily large \(B\) and the usual logarithmic carrier-label bound. The improvement depends on the nonunit comparison above.
