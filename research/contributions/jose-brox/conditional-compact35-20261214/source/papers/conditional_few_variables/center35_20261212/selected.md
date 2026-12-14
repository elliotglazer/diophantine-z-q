# Five selected primes and the integer direction

**12 December 2026.** Use the [centered carrier](carrier.md), including the choice \(N=\operatorname{Tr}(\beta(g+\lambda))\). Denote the matrix and terminal value by
\[
 BT=S^2,\quad S=\gamma A,\quad AG+B Y_g=R_g^2,\quad
 TG+A Y_g=V_g^2,\qquad
 \mathscr H=(A-S)^2-2R_g V_g+G Y_g.
\]
Use the nonzero rational \(\gamma\ne\pm1\) specified by the prepared-place conditions.

## Fixing the center before the primes

For any integer \(X\), including zero, take \(W=2X+1\), \(m=W\) and \(C=[W]R\). This is a nontorsion point since \(W\) is odd. It fixes \(a,\lambda,D,E_c,Q,q_0\) and the six distinct nonzero shifts \(r_{i,\pm}\) of the carrier note. None depends on the later choice of the reference or moving labels. Use \(r_*=r_{1,+}\), and for the other five marks \(j\) put
\[
     a_*=\frac{7}{\chi\prod_{j\ne *}(r_*-r_j)},\qquad
     c_j=\frac{a_*}{r_*-r_j}.
\]
Thus the five nonzero \(c_j\) are distinct. Take a positive integer \(D_0\) clearing the denominators of \(c_j\). The [ordered packet with two odd orders](../sextic26_20261212/packet.md), applied to the integral shifts \(D_0^2 c_j\), gives
\[
 p_j=N_0+c_j w_0^2,\qquad w_0=D_0 w',\qquad
                 N_0/w_0^2\ \text{arbitrarily large and positive}.
\]
Here \(w_0\) is the square parameter of the packet, independent of any coefficient in \(\ell\). Require arbitrarily high fixed divisibility of \(w_0\) by 2 and 7. The five \(p_j\) are distinct primes as large as needed, \(1\bmod8\) and \(3\bmod7\). Exclude all fixed bad primes, including \(2,3,5,7,\Lambda\), and the supports of every fixed nonzero coefficient, \(\gamma\pm1\), the nonzero center data \(W,\lambda,D,E_c\), the marks and their pairwise differences, \(D_0,a_*,c_j\). For field elements use both slots. By the packet all ten odd parts \(c_{j,o}',c_{j,r}'\) of the two group orders at each \(p_j\) annihilate \(R\) in the corresponding slots, are pairwise coprime, are prime to \(2,7\) and are smaller than the smallest selected prime.

Both 2 and 7 are prime to \(N_0\) by the displayed prime equations and the divisibility of \(w_0\). No \(p_j\) divides \(w_0\) since it would divide all the positions. Each \(p_j\) is also prime to \(N_0\), since \(c_j\) is a unit there. Set
\[
 A=r_*+a_* w_0^2/N_0,\qquad
 P=(\ell^2-Q)/(4A),\qquad B=\kappa_B N_1N_2/N_3.
\]
For \(j\ne *\) one has \(A-r_j=(r_*-r_j)p_j/N_0\). In particular all \(N_i\) are nonzero. Taking the ratio sufficiently large also gives \(A\ne0\). Equation (9) in the carrier note yields
\[
    [AB]=\left[\chi\prod_j(A-r_j)\right]
         =\left[7\prod_{j\ne *}p_j\right].                       \tag{1}
\]
Indeed the product is over six marks, and the factor outside \(7\prod p_j\) is \(w_0^2/N_0^6\). Thus the positive squarefree representative \(j_0=7\prod p_j\) is \(7\bmod8\). The class of \(AB\) at 2 is 7, so \(-AB\) is a square there. Its class at 7 is 21 since \(3^5/3\) is square. At \(2,7,\infty\) the choices give \(A\to r_*\ne0\), \(B\to0\) to any required accuracy, by the simple numerator root in (9). At each selected prime \(p_j\), \(A\) is a unit and
\[
 b_j=v_{p_j}(B)=
 \begin{cases}
  1 &\text{for the three nonpivot numerator marks},\\
 -1 &\text{for the two denominator marks}.
 \end{cases}
\]
This change of parameter leaves \(\chi\) free to satisfy the fixed-prime character conditions.

## The simultaneous point lifts

Take \(H=[h]R_1,\ U=[i]R_1,\ V_{\rm mov}=[i-W]R_1\) with zero torsion choices. In particular (3) of the carrier note holds exactly for every pair of integer indices \(h,i\). At each selected prime \(p=p_j\), assign the two slots to \(o,r\) in either order. Write \(c_o,c_r\) for the corresponding odd annihilators in the packet, suppressing \(j\), and put
\[
 \epsilon_s=v_p(\log_E([c_s]R))\ge1\quad (s=o,r).
\]
These integers are finite by nontorsion and injectivity of the formal logarithm on the formal group at these large good primes. Prescribe
\[
  2h+1\equiv0\bmod c_o,\qquad 2h-1\equiv0\bmod c_r,\qquad
  2h+b_j\equiv p\bmod p^2 .
\]
The two reference depths are exactly
\[
 e_o=\epsilon_o+\mathbf1_{b_j=1},\qquad
 e_r=\epsilon_r+\mathbf1_{b_j=-1}.
\]
Indeed \(c_s\) is prime to \(p\) and the corresponding reference logarithm is \((2h\pm1)\log_E([c_s]R)/c_s\). At each of the two slots the other reference point is regular because the difference \([2]R\) is nonformal there.

Set \(k=2\max(e_o,e_r)+1\). Prescribe
\[
         i\equiv W h+(W-1)/2\pmod{c_o c_r p^k}.                \tag{2}
\]
The preferred value on the right is an integer because \(W\) is odd. Thus \(2i+1\equiv W(2h+1)\) and \(2(i-W)+1\equiv W(2h-1)\) modulo the indicated modulus. In the corresponding slots the moving logarithms differ from \(W\) times the reference logarithms by terms of order at least \(k+\epsilon_s\). In particular their depths are exactly \(e_s\).

For a formal point of depth \(e\) on this curve, \(S=-1/\log_E+O(p^{3e})\) at the selected primes. This follows by integrating the invariant differential in \(z_E=-1/S\), whose first correction has degree four. In (2) the product of the two denominators in the logarithm comparison has order \(2e_s\). Hence
\[
 v_o(u-f)\ge1,\qquad v_r(v-g)\ge1
\]
by the signed expansions (6) of the odd-root lemma. Here the two signs agree because the three torsion choices vanish. The factors \(W,\lambda\) are units. In each slot the other reference and moving signals are integral, the latter by integrality of \(D\) and (2) of the carrier note. Consequently \(J,K_c\) are integral. The leading two poles add in \(M\), with nonzero coefficient \(2\rho\alpha\) in the \(o\) slot, and only the pole of \(g\) contributes in \(N\). Thus
\[
               v_p(M)=-e_o,\qquad v_p(N)=-e_r.
\]
In particular both denominators are nonzero rational numbers. The expression \(\Phi\) has order \(-1\) because \(v_p(T)=-b_j\), \(A\) and \(\mu\) are units and the remaining correction is integral. Solving the two comparison rows gives
\[
             v_p(R_g)=e_o-1,\qquad v_p(V_g)=e_r-1.
\]
The lower bounds are \((1,0)\) for \(b_j=1\) and \((0,1)\) for \(b_j=-1\). Using
\[
 G=\frac{A R_g^2-B V_g^2}{A^2-S^2},\qquad
 Y_g=\frac{A V_g^2-T R_g^2}{A^2-S^2}
\]
shows that \(G,Y_g\) are integral and one is divisible by \(p\). Also \(p\mid R_g V_g\). Thus \(\mathscr H\equiv(A-S)^2\not\equiv0\bmod p\) is a square unit.

One can impose all these choices at once. In fact at a selected prime first choose the residue of \(h\) modulo the full \(c_oc_rp^k\) by any lift of the three displayed constraints, then fix the residue of \(i\) by (2). The ten annihilators and the five selected prime powers are pairwise coprime and avoid 2 and 7. The prepared-place congruences use only powers of 2 and 7 and agree on the common modulo-four conditions, so the two Chinese remainder problems are independent. The finite-place targets are open conditions at finite precision for the chosen packet. Finally both integer progressions are dense on the respective two real circles of \(E_1\) taken together, by the real-density argument of [Plane 36](../plane36_20261212/README.md). Indeed the real isomorphism identifying the two curves uses the scale \(\sqrt{d_2/d_1}\) for the two embeddings of \(d\), whose ratio has squareclass 7 over \(K\). Conjugating this isomorphism over \(K\) changes its sign. An integral dependence of the two normalized elliptic logarithms modulo the real period would give a relation of the two nontorsion points, and subtraction after conjugation forces both coefficients to vanish. This remains true in each finite-index progression. Thus the real boxes for \(h,i\) can be met last.

The prepared-place estimates give \(\mathscr H>0\) over the reals and a nonzero square at 2 and 7. Together with the five square units just proved these are exactly the local conditions at 2 and all prime divisors of \(j_0\). The identity
\[
 (A-S)^2\mathscr H=((A-S)^2-R_gV_g)^2-AB(Y_g+SG/B)^2
\]
supplies the other local square conditions for the terminal theorem, as in [Norm 37 §4](../norm37_20261212/README.md#4-seven-terminal-witnesses). At an odd prime dividing the squarefree representative of \(\mathscr H\), a nonsquare unit class of \(AB\) would give only even orders of the nonzero norm on the right. This proves the required reciprocity. The seven terminal witnesses then follow by the same theorem and equations. No separate input-zero chart is used.
