# A quartic in 37 variables using a determinant and a rational norm

**Theorem, 12 December 2026, conditional on Alpöge's.** There is an integer polynomial of exact degree four in **37 rational coordinates including the input** whose first-coordinate projection is precisely \(\mathbf Z\). There is a terminating prescription for the coefficients under the explicit assumptions. No defining numerical specialization has been computed.

The comparison now uses six variables. Two linear equations in the last two of these variables give a determinant with valuation one at every simple contact. A forbidden odd valuation in the terminal equations then forces both comparison inequalities. For integer witnesses, the same determinant represents the terminal product as a norm. This supplies one of the two reciprocal square conditions in [Bhargava–Burungale v2 Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2). The proof uses that theorem directly.

Write **Smooth** for the [38-variable proof](../smooth_trace38_20261212/README.md) and **Residue** for the [single-residue strengthening](../smooth_trace38_20261212/precision_one.md). Retain the [intended assumptions](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/c117791329f07140dc2502f62b3ed51244c0e660/docs/alpoge_regime_20261208.md), including reduced-boundary truncated Vojta over fixed number fields through dimension four. We use the [saturated generator](../../../docs/audits/compact_quartics_20261212/saturation.md), the isogenous carrier and the finite-cover consequence of Kawamata and Vojta in Smooth, and [Sun v5 Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10) with the [paired odd-order condition](../sextic26_20261212/packet.md).

The Astra 6.3 conics agent developed the matrix and local argument, building on the team's work with the paired points of Gabe Conant and Astra 6.2. The lead suggested using the reference abscissae in the divisor of the moving square. See the [independent review](../../../docs/audits/conditional_fibers_20261212/norm37.md).

## Coordinates and quadratic equations

Use exactly items 1–3 of [Smooth §1](../smooth_trace38_20261212/README.md#1-carrier-and-literal-equations), with the [contact equations of §2](../smooth_trace38_20261212/README.md#2-the-smooth-contact-equations). This retains 20 input and carrier coordinates and four contact coordinates, with 16 rational residuals. Replace items 4–5 by the following construction. The letter \(K\) in the formulas below denotes the second rational component of the slope difference. The underlying field remains \(\mathbf Q(\rho)\). The linear form \(B\) here is Smooth's \(L\), distinct from its source offset. Likewise \(G\) inside the gate is a coordinate, distinct from the fixed graph in the contact construction.

Write \(\rho^2=2,\ \theta=1+\rho\), and set
\[
\begin{gathered}
 A=7u,\qquad B=L,\qquad S=B+u,\qquad C+\rho K=\ell_s-W,\\
 J=\operatorname{Tr}(h-\theta p_s),\qquad L_r=\operatorname{Tr}W,\qquad
 \Delta=\operatorname{Tr}(\theta^2 x_0-x_1),\qquad
 E=u+\operatorname{Tr}\big(\rho(\theta^2 x_0-x_1)\big).
\end{gathered}
\]
The six rational gate variables \(R_g,P_g,U_g,V_g,G_g,Y_g\) are
abbreviated to \(R,P,U,V,G,Y\) for the next formulas only. In particular
\(R\) here is distinct from the fixed elliptic generator. Impose
\[
\begin{aligned}
 R E&=J^2+u\Delta, & A P&=S^2,\\
 U E&=K^2+P+J L_r,& V&=C^2+P U,\\
 B G+A Y&=R^2, & P G+B Y&=V^2 .
\end{aligned}                                                    \tag{1}
\]
Set \(\mathscr H=u^2-2RV+GY\) by direct substitution. The seven
rational terminal variables \(P',Q',p',q',K',U',V'\) satisfy
\[
\begin{aligned}
 (p')^2&=A P', & (q')^2&=A Q',& U'V'&=\mathscr H,\\
 (B+P')U'&=(B+Q')K',&
 (B-P')V'&=(B-Q')K'.
\end{aligned}                                                    \tag{2}
\]
Every row is quadratic. This gives
\(20+4+6+7=37\) coordinates and \(16+6+5=27\) rational rows.
Clear denominators in each row and sum their squares. The coefficient
on \(X^4\) is one as in Smooth.

## 1. Matrix identity and obstruction

For a nonzero input Smooth §§1–2 exclude \(B=0\) by the grid and the
real lower bound for \(F\). If \(u=0\) the second row in the top line
of (1) would force \(B=0\). Thus every contact component is excluded.
No division by E has been made here.

The identity
\[
 R^2V^2-u^2 GY
 =(BG+AY)(PG+BY)-(B-S)^2GY
 = AB(Y+SG/A)^2
\]
gives the exact norm representation
\[
 \mathscr H=(u-RV/u)^2-AB\left((Y+SG/A)/u\right)^2.              \tag{3}
\]
At a retained simple contact write \(v\) for the normalized valuation,
with \(v(0)=+\infty\). We have \(v(A)=v(u)=1,\ v(B)=0\) off fixed
support, as in Smooth. Therefore \(B^2-(P')^2\) and \(B^2-(Q')^2\)
are nonzero with even valuation. Indeed \(v(P'),v(Q')\) are odd or
infinite, by (2). The final two cross equations imply
\[
 \mathscr H(B^2-(P')^2)=(K')^2(B^2-(Q')^2).
\]
Thus a finite odd valuation of \(\mathscr H\) is impossible.

At this prime \(v(P)=-1\) and the matrix determinant
\(D_m=B^2-S^2=-u(2B+u)\) has valuation one. Put
\(r=v(R),\ s=v(V)\). Then
\[
 G=\frac{B R^2-A V^2}{D_m},\qquad
 Y=\frac{B V^2-P R^2}{D_m},\qquad
 v(GY)=\min(4r-1,4s+1)-2.                                    \tag{4}
\]
The last equality follows from the opposite parities in each numerator.
If \(r\le1\) or \(s\le0\), this minimum minus two is a finite odd
integer strictly below \(2\) and \(r+s\). To see it directly, for
\(r\le s\) the value is \(4r-3<2r\) when \(r\le1\); for \(s<r\)
it is \(4s-1<2s+1\) when \(s\le0\). This would be the valuation of
\(\mathscr H\), a contradiction. Hence
\[
                          v(R)\ge2,\qquad v(V)\ge1 .           \tag{5}
\]
This covers all zero-coordinate cases, including \(\mathscr H=0\).

## 2. Forward comparison

Retain a simple comparison prime of Smooth §4 away from simultaneous
poles, with \(v(X)\ge0\). The signed-depth inequalities in that proof
make \(a,z,r_s\) integral in both slots. Work over the unramified
splitting field when necessary. Let d be the largest formal depth of
either reference in either slot, zero if none is formal. The reference
chord gives \(v(E),v(\Delta)\ge-2d\) and \(v(L_r)\ge-d\). By (5)
the first equation of (1) gives
\[
                 v(J)\ge1-d,\qquad v(\Delta)\ge1-2d.           \tag{6}
\]
Indeed \(2v(J)\ge1-2d\) first, and rounding gives the claimed bounds.

Suppose \(d=0\). Since \(v(P)=-1\) and \(v(J L_r)\ge1\),
the valuation of \(K^2+P+J L_r\) is
\(\min(2v(K),-1)\), finite. Hence \(E\ne0\) in this case, and
\[
                 v(PU)\le\min(2v(K),-1)-1 .
\]
The V row and (5) now force \(v(C)<\min(v(K),0)\). Consequently
the two slots of \(\ell_s\) have a pole of that same depth with
the same leading coefficient, since \(W\) is integral. From
\(w_s(\ell_s+r_s)=z\), \(h+p_s=\ell_s-r_s-Dw_s\), \(hp_s=a\),
in each slot \(w_s\) has positive valuation and exactly one of
\(h,p_s\) has a pole with the same leading coefficient as \(\ell_s\).
The multiplier of that coefficient in J is one of
\(2,-2,\rho,-\rho\) according to the two choices of status.
It cannot vanish off the fixed support. This contradicts (6).

Thus \(d\ge1\). Each reference slot has at most one formal point since
the two points differ by a fixed nonformal step. A slot of depth d gives
a nonzero leading term at order \(-2d\) in the corresponding slot of
\(\theta^2 x_0-x_1\). The trace bound on \(\Delta\) in (6) therefore
forces both slots to have depth d, with opposite nonzero leading
coefficients. The trace weighted by \(\rho\) then has nonzero leading
coefficient, so
\[
                                v(E)=-2d.                     \tag{7}
\]
If \(v(K)\le-d\), the term \(K^2\) is strictly lowest in the U equation
since \(v(P)=-1\) and \(v(J L_r)\ge1-2d\). We obtain
\(v(PU)=2v(K)+2d-1\), negative and odd. This cannot cancel \(C^2\)
in the V equation. Therefore \(v(K)\ge1-d\), giving
\(v(U)\ge1\) by (7), \(v(PU)\ge0\) and \(v(C)\ge0\).
In particular both slots satisfy
\[
                         v_i(\ell_s-W)\ge1-d.
\]
Use the formal-status argument in Smooth §4 with this precision in
place of \(2-d\). All the slot identifications only require strictly
better order than \(-d\). The four possible leading ratios
\(t_i/j_i^2\) and their assignment check are unchanged, using (6).
The division by the moving slope now gives precision \(v(X)+1\),
sufficient for \(X\equiv m\bmod\ell\). By Residue the height argument
and the exceptional sets still force \(X=m\in\mathbf Z\). A zero
input is integral without this analysis.

## 3. Integer lifts

Use Smooth §9 for the carrier, both input branches, and the same
ordered packet and prepared patches. In particular the contact
parameter has arbitrarily deep poles at all prepared primes and
tends to positive infinity at the real place. We have
\[
                   AB=7uL\in\left(7\prod_i p_i\right)\mathbf Q^{\times2}.
\]
The p-adic reference-label adjustment needed for (1) is as follows.

At one selected prime \(\ell\), use the two odd annihilators of Smooth
and denote the corresponding local inverse formal logarithms by
\(\alpha_i\), with \(d=\max_i(-v(\alpha_i))\ge1\) and
\(b_i'=\ell^d\alpha_i\). Take the same orientation \(o,j'\)
with \(\theta_o b_o'+b_{j'}'\) a unit. The reference index is denoted
by \(j\). Choose its residue by
\[
 b_{j'}'j+\theta_o b_o'(j-1)+
           \ell^d \tau j(j-1)\equiv0\pmod{\ell^{2d+1}} .       \tag{8}
\]
Here \(\tau\) is integral and will only be prescribed modulo \(\ell\).
The reduction is linear with unit derivative. The root has
\(v(j)=v(b_o')\), \(v(j-1)=v(b_{j'}')\), as is seen by evaluating
at 0 and 1. Their sum is at most \(d-1\). The usual formal logarithm
calculation on the chosen residue progressions yields
\[
 W_o=\alpha_o/j+O(\ell^d),\qquad
 W_{j'}=-\alpha_{j'}/(j-1)+O(\ell^d),\qquad
 W_{j'}-\theta_o W_o\equiv\tau\bmod\ell .
\]
Thus \(v(L_r)=-d\), since \(1+\theta_o\) is a unit.
The leading slopes are in the usual ratio. The reference
abscissae have leading parts \(W_o^2,W_{j'}^2\) up to integral errors
in their formal slots, so \(v(\Delta)\ge-d\) and \(v(E)=-2d\).

At a nonzero input \(n\), the assigned moving points are
\([n]H,[n] (H-R_1)\) as in Smooth. At zero use the same free
\(p_s\) and weak approximation as there. In either case
\(v(C),v(K)\ge d\) and
\[
            J=W_{j'}-\theta_o W_o
                 +\theta_o(r_s)_o-(r_s)_{j'}+O(\ell^d).
\]
The two entries of \(r_s\) are fixed before the reference index is
chosen. At nonzero input the secant identities give the signed slope
of the already fixed difference multiplied by n, and at zero \(r_s=1\).
Thus \(J\) is integral. If \(d\ge2\) choose \(\tau=0\). If \(d=1\)
take
\[
 \tau\equiv -P/L_r-\theta_o(r_s)_o+(r_s)_{j'}\pmod\ell.         \tag{9}
\]
Here \(P=S^2/A\) is already fixed by the contact point. The residue
of \(P/L_r\) is independent of \(\tau\) because (8) modulo \(\ell\)
determines j, both j and \(j-1\) are units, and
\(\ell L_r\equiv (1+\theta_o)b_o'/j\bmod\ell\).
In particular (9) is a noncircular prescription. Combine (8) with
the old annihilator and prepared conditions by the same CRT.
For the zero input the independent choice of \(p_s\) afterward does
not change the stated residue for J.

We now solve (1) rationally. The formula for P is defined. The
prepared bounds below ensure \(E,D_m\ne0\), also clear from the
selected-prime orders. At a selected prime \(v(R)\ge d+1\).
For \(d=1\), (9) gives \(v(P+J L_r)\ge0\), hence \(v(U)\ge2\).
For \(d\ge2\) we have \(v(U)\ge 2d-d=d\) without the extra tuning.
Thus \(v(V)\ge1\). By (4), \(v(GY)\ge3\), and
\[
                  \mathscr H/u^2\equiv1\bmod\ell .             \tag{10}
\]

At prepared places and infinity, B and all carrier terms are bounded,
while \(1/u\to0\). In fact \(B=L_0(v)/G(v)\) is bounded by the
graph formulas in Smooth, since G has exactly the two simple roots
corresponding to the base points, one at the infinite parameter.
Then \(E/u\to1,\ D_m/u^2\to-1,\ P/u\to1/7,\ R=O(1)\),
\(U\to1/7,\ V/u\to1/49\). The formulas (4) yield \(G=O(u)\)
and \(Y=O(1)\). Hence \(\mathscr H/u^2\to1\), so
\(\mathscr H>0\) and the ratio belongs to \(1+8\mathbf Z_2\)
and to \(1+q\mathbf Z_q\) at every odd prepared prime q.
The limits hold uniformly on the fixed regular patches.

## 4. Seven terminal witnesses

Put \(\zeta=AB\), \(j_0=7\prod_i p_i\), and let \(k_0\) be the
positive squarefree representative of \(\mathscr H\). Then
\(j_0\equiv7\bmod8\), \(k_0\equiv1\bmod8\). The prime 7 is in
the prepared set. By preparation and (10), \(\mathscr H\) is a
nonzero local square at every divisor of \(j_0\). Hence \(j_0,k_0\)
are coprime and \(k_0\) is a square modulo each prime of \(j_0\).
Conversely (3) makes \(j_0\) a square modulo each prime of \(k_0\):
the norm from a nonsquare unit has even valuation at every nonzero
value, whereas the valuation of \(\mathscr H\) there is odd.

When \(k_0=1\) set \(p'=q'=0\). Otherwise apply Bhargava–Burungale
v2 Theorem 2.3 to \(j_0,k_0\). As in their proof of Lemma 2.2, for
the two twists \(D'=n',n'k_0\) take the supplied point with
nonzero ordinate and \(x'=\zeta r'^2\). Put
\(s_{D'}=y'/(r'(x'-D'))\); the denominators are nonzero and
\[
            s_{D'}^4-\zeta^2
             =\frac{4\zeta^2 x'D'}{(x'-D')^2}
                   \in\zeta D'\mathbf Q^{\times2}.
\]
Take these two values as \(p',q'\). In either case
\(P'=(p')^2/A,\ Q'=(q')^2/A\) satisfy
\[
                  \mathscr H\,\frac{B^2-(P')^2}{B^2-(Q')^2}
                         \in\mathbf Q^{\times2}.
\]
All factors are nonzero since \(\zeta\) is positive and nonsquare.
Choose \(K'\) to be a root of this expression, and put
\[
 U'=(B+Q')K'/(B+P'),\qquad V'=(B-Q')K'/(B-P').
\]
This gives (2) exactly. No square-denominator or size assertion
for a newly selected BB score is used.

## 5. Specifying the coefficients

Use the [coefficient procedure of Smooth](../smooth_trace38_20261212/effective.md), with the error constants and final threshold of [Residue §4](../smooth_trace38_20261212/precision_one.md#4-threshold-and-effectivity). Enlarge the fixed support by the primes of bad reduction of the displayed formulas, including the primes above two, three and seven and the finite exclusions in the flag computation. All additions are made before the final choice of the prime exponent. The six equations use no additional parameter search and the ordered witness choices occur only after the coefficients are fixed.

## 6. Reproduction

Run these commands from the repository root with Python 3.12 and SymPy 1.14.

```sh
python -B papers/conditional_few_variables/norm37_20261212/check37.py | diff -u papers/conditional_few_variables/norm37_20261212/norm37_receipt.jsonl -
python -B papers/conditional_few_variables/norm37_20261212/independent37.py --compare papers/conditional_few_variables/norm37_20261212/norm37_receipt.jsonl | diff -u papers/conditional_few_variables/norm37_20261212/independent37.json -
python -B papers/conditional_few_variables/norm37_20261212/padic37.py | diff -u papers/conditional_few_variables/norm37_20261212/padic37.json -
python -B papers/conditional_few_variables/norm37_20261212/padic37.py 47 7 6 8 1 | diff -u papers/conditional_few_variables/norm37_20261212/padic37_deep.json -
python -B papers/conditional_few_variables/norm37_20261212/rational37.py | diff -u papers/conditional_few_variables/norm37_20261212/rational37.json -
```

The compiler adapts the [earlier checker](../smooth_trace38_20261212/check38.py). It checks the matrix norm
identity and its sign, 6,724 norm valuation pairs including zero
entries, 1,891 regular and 10,050 polar comparison inequalities, the
four regular leading multipliers, and 10,976 CRT examples including
the extra residue in (9). It also repeats the source's contact,
carrier and comparison calculations. Each of three test fixtures has
37 used coordinates, 27 quadratic residuals, degree four, content one
and 1,428 nonzero coefficients. The script runs 75 modular comparisons
and checks 24 exact adjusted lifts, half at zero. These last lifts use
a square scale solely to test the literal rows. They do not model
the selected-prime proof or certify a defining specialization.

The independent rational replay checks 24 further adjusted lifts and a separate nonsquare terminal example from Bhargava–Burungale. At 176081 there are 48 local replays of the depth-one prescription. At 47 there are 48 of the depth-two prescription using a torsion translate to accommodate the local orders 6 and 8. This second prime tests the local algebra only. The ordered global packet uses coprime odd annihilators as before.
