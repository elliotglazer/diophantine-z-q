# The three prepared places

Fix an integer input, so \(W=2X+1\) is nonzero and odd, and take
\(C=[W]R_{\rm ell}\) and \(\lambda=W/S(C)\). Use no torsion shifts
in the labels \(H=[h]R_1,\ U=[i]R_1,\ V_{\rm mov}=[i-W]R_1\).
Write \(f_0,g_0\) for the unscaled signed functions. Thus
\[
 f=\lambda f_0(H),\quad g=\lambda g_0(H),\quad
 u=W\lambda f_0(U),\qquad v=W\lambda f_0(V_{\rm mov}).
\]
The two denominators of the comparison are
\[
 M=\operatorname{Tr}(\rho\alpha(u+f)),\qquad
 N=\operatorname{Tr}(\beta(g+\lambda)),
 \qquad \alpha,\beta\in K^\times .
\]
At the prepared places take the packet limit
\(A\to r\ne0,\ B\to0\), with \(AB>0\) and
\(-AB\) square at 2. Write \(S=\gamma A\), where
\(0<\gamma<1/100\) and \(v_7(\gamma)\ge10\).
The rows are
\[
 BT=S^2,\quad MR=J^2+\Phi,\quad NV=K_c^2+\eta\Phi,\quad
 AG+BY_g=R^2,\quad TG+AY_g=V^2 .
\]
Here \(\eta\in\mathbf Q^\times\) and \(\Phi\sim\mu A T\)
with \(\mu\in\mathbf Q^\times\). Only this asymptotic and local
boundedness of \(J,K_c\) are required below.

## Local choices of indices

At the real place, vary the first real component of H near O with
the second fixed at O. At the formal parameter \(z=-x/y\) one has
\[
 f_0=1+2b z+4\theta z^2+O(z^3),\qquad
 g_0=-1+2b z-4\theta z^2+O(z^3),\qquad b=2\rho/\theta .
\]
Indeed the respective numerators after division by \(S(H)^2\)
are \(\pm\sqrt{1-16d^2z^4}+2bz\), with denominator
\(1-4\theta z^2\). Thus N has a simple zero at this initial
choice. Choose U independently near O with \(M\ne0\) by the
nonzero derivative in its first slot. All coordinate functions are
regular on sufficiently small neighborhoods. In particular at
\(U=O\) the translate \(V_{\rm mov}=[-W]R_1\) is a genuine
global point. Real target boxes in the two pairs of components
are available by density in any arithmetic progression.

At 7, denote the embeddings \(\rho\equiv3,-3\bmod7\) by
subscripts 1 and 2, respectively. Put
\(L_q=\log([28]R_1)_q\), using the formal logarithm. Then
\[
                       v_7(L_1)=1,\qquad v_7(L_2)=2.
\]
Indeed direct multiplication gives \(v_7(z([7]R_1)_1)=1\)
and \(v_7(z([4]R_1)_2)=1\), both formal. In the first slot
\([7]R_1\) has reduced coordinates O on the bad curve and in the
second slot \([4]R_1\) reduces to O on the good curve. The formal
logarithm preserves these positive orders. In the formal parameter
used here its derivative on \(E_1\) is
\((1-16d^2 z^4)^{-1/2}\), as also follows from the invariant
differential. Hence \(z([28t]R_1)_q=L_qt+O(t^5)\) analytically
near zero.

Set \(h=28t\) for \(t\) near zero in \(\mathbf Z_7\). The
first two coefficients of N are the traces of
\(2\beta\lambda bL\) and \(-4\beta\lambda\theta L^2\)
respectively, where \(L=(L_1,L_2)\). They cannot both vanish.
The two elements have nonzero entries and their componentwise ratio
\(-2\theta L/b\) has distinct component valuations. They are
therefore linearly independent over \(\mathbf Q_7\), while the
kernel of trace has dimension one. In particular
\[
                N=c t^j+O(t^{j+1}),\qquad c\ne0,\quad j=1,2.
\]
With \(h=0\), vary \(i=28s\) near zero. The same proof, using
the two nonconstant coefficients of \(f_0\) and replacing
\(\beta\lambda\) by \(\rho\alpha W\lambda\), shows that
M is nonconstant. Fix s sufficiently close to zero with \(M\ne0\).
Both translated and untranslated moving functions are regular near
these choices. On taking \(t=7^k\) for sufficiently large k the
order of N is \(v_7(c)+jk\), while that of M stays fixed.

At 2 fix ordinary integer values of \(h,i\) divisible by four
with \(M,N\ne0\). Such integers exist by the real argument and
density on these progressions. They give nonzero values over
\(\mathbf Q_2\) since both traces are rational. Prescribe
sufficiently deep 2-adic neighborhoods of these indices to keep
all coordinates bounded and M,N bounded away from zero. The
progressions are available since \([2]R_1\) is formal at 2
with \(v_2(z)=3/2\), using \(v_2(2)=1\). Their common
modulo-four conditions agree with the 7-adic choice.
The ordered packet avoids 2 and 7 in its annihilators, so these
conditions and the selected-prime approximations are simultaneous.
Density imposes the real boxes last.

## Checking the terminal value

Write \(\mathscr H=(A-S)^2-2RV+G Y_g\). At all three places
\[
 R\sim\mu AT/M,\qquad V\sim\eta\mu AT/N .
\]
At 2, \(V/R\) stays bounded and bounded away from zero. Thus
the matrix inverse gives
\[
 \mathscr H\sim GY_g\sim
   -AT R^4/(A^2-S^2)^2.
\]
Since \(-AT=-AB(\gamma A/B)^2\), the right side is a nonzero
square, and the same holds for \(\mathscr H\) for sufficiently deep
packet approximations.

At the other two places put \(t_0=B V^2/(A R^2)\). The exact norm
identity gives
\[
 \frac{(A-S)^2\mathscr H}{((A-S)^2-RV)^2}
  =1-\frac{t_0+2\gamma+\gamma^2/t_0}{(1+\gamma)^2}
      \left(1-\frac{(A-S)^2}{RV}\right)^{-2}.                \tag{1}
\]
At infinity choose \(N/M=\eta\sqrt{B/(A\gamma)}\)
by the simple zero of N and then approximate to relative error
tending to zero. Then \(t_0\to\gamma\). At 7 choose the integer k
above so
\[
                    4<v_7(t_0)<2v_7(\gamma)-4 .
\]
Indeed, for large k the order is
\(v_7(B/A)+2v_7(\eta M/c)-2jk\). This starts arbitrarily high
as B tends to zero, and reaches the desired interval with step at
most four, at a value of k tending to infinity. In all cases RV
tends to infinity locally. The right side of (1) is positive at the
real place, with limit \(1-4\gamma/(1+\gamma)^2\), and is a
square unit at 7 by the displayed inequalities. This proves the
three nonzero square assertions. Every target required only an open
condition at finite precision for the chosen packet.
