# Three-label quartic on the original elliptic carrier

The [coefficient table](system.json) has 130 total rational variables, including its input, and 109 quadratic rows over integers in the constant parameter $C=193^N$. Squaring and adding the rows gives a quartic. For every sufficiently large fixed even $N$ its rational-zero projection is the integers, using the same modular and prime-supply inputs as the [two-slope predecessor](../joint_contact_pole_20261206/README.md). The threshold is ineffective. The [expanded polynomial](expanded-fixture.txt) at $N=20$ is a coefficient fixture. It has 2,120 monomials and 695 coefficient bits and occupies 54,150 bytes. Its arithmetic projection is asserted only in the sufficiently-large regime.

## Physical coordinates and the scalar comparison

Use $E:y^2=x^3-Dx$ over $K=\mathbb Q(\sqrt2)$, with $D=11-6\sqrt2$, $R_0=(1+\sqrt2,2\sqrt2)$, and $P=2R_0$. Each point is $mR_0+T$ with $T\in E[2]$; write $\nu=m/2$. Rows use the common reference $H$, $f=1/x(H)$, $S=y(H)/x(H)$, $T_H=y(H-P)/x(H-P)$, and $B_0=\overline{1/x(H-P)}$. The [source reference and finite-difference chart](https://github.com/elliotglazer/diophantine-z-q/blob/ebc772961adcfd9f0df0dbc5af719f7d3fa4860a/manuscripts/quartic_v22.tex) supplies the same two square definitions and six reference rows. In progenitor variable names $x_{50}+2\sqrt2 x_{51}=f^2$, $x_{19}+2\sqrt2 x_{20}=\overline{B_0}^2$.

There are three copies of the finite-difference chart:
$$
 d=(h+s+t)F=hG,\quad D(F+G)=(s-t)h-t^2,\quad 1=d(s-t)-DFG.
$$
They give $U=(1/F,s/F), V=(1/G,t/G)$, $Q=U-V$, and $x(Q)=h(h+s+t)$. The identities $Fs^2+DF^2=Gt^2+DG^2=1$ give $FG\ne0$. The tangent with $F=G$ has $t=-s\ne0$ and the same abscissa by duplication. The $d=0$ branch gives the finite difference $(0,0)$. Write $n=4\nu(Q_n), m=2\nu(Q_m), z=2\nu(Q_z)$ and $t=m+z$. All three labels are integers and $n$ is even.

Use $Y=2401+105\cdot2^{20}X^2$, $r=Y(Y-1)(32Y+343)$, $e=45441143/13824$, $g=1+2X(X-1)$, and $R=(7\cdot193 C^2)r/(r-e)$ from the [three-label arithmetic](../../papers/contact_heights/three_label_pell_20261206/README.md). In the present chart
$$
 \gamma=1+193\cdot3rg/32,\qquad k=2^{26}3^4 7^2 C^3,\qquad C=193^N,\quad 2\mid N .
$$
The coefficient 193 is one modulo four, so $\gamma$ is still a positive multiple of four on every integer input, and is now one modulo 193 there. It preserves integrality reflection at every prime other than 193. If $v_{193}(X)=-d<0$, then $v_{193}(Y)=-2d$, $v_{193}(r)=-6d$ and $v_{193}(g)=-2d$, whence $v_{193}(\gamma)=1-8d<0$. The specialized height still gives $h(\gamma)\ll 1+M\log(2M)$ for $X\ne0$, uniformly in $N$, where $M$ is the exterior scalar radical excluding 193. The two depressed cubic rows use the coefficient of $X^2$ divided by 49 relative to the [159-variable source](../seventh_power_scalar_20261206/README.md). All rational inputs have $R> K_*=7\cdot193 C^2$ and the row $RI=1$ pins $I$. The effective coefficient $\gamma$ has no quantified register. Since $1-K_*I=e/r$, its ordinary cleared error $N_{\rm in}$ is defined by two rational quadrics corresponding to the field identity
$$
 (N_{\rm in}-s_n+4S)(1-K_*I)=(193\cdot 3e/32)\,g\,s_n.
$$
Here $g$ is affine in the stored $X,X^2$, so the right side is quadratic. Division by the nonzero coefficient recovers exactly $N_{\rm in}=\gamma s_n-4S$.

In the scalar field put
$$
 Z=x(H)/x(Q_z),\qquad T=k\, x(Q_z)/x(Q_m),\qquad
 W_s=1+R^{-2}f^2+R^{-1}Z^2+R^{-3}T^2 .
$$
The stored field coordinates $Z,IT$ are pinned by $x(Q_z)Z=x(H)$ and $x(Q_m)(IT)=Ik x(Q_z)$. Since $x(H)=S^2+Df\ne0$, these equations force both abscissae nonzero. The scalar normalization uses the same reciprocal $I$ as the input comparison. For smaller coefficients the stored coordinates are $I_s=C^2/R$ and
$$
 J_s=C^2 R W_s=C^2(R+Z^2+(IT)^2)+I_s f^2.
$$
The physical rows give $R I_s=C^2$, $1-K_*I=1-1351I_s$, and the quotient row has right side $I_s(k/C^2)x(Q_z)$. Define $D_s=\operatorname{Nm}(J_s)$ and impose
$$
       (s_s-R)D_s=R C^2\operatorname{Tr}(J_s).
$$
Both real conjugates of $J_s$ are positive. Thus $D_s>0$ and $s_s=R+\Theta>0$, where $\Theta=\operatorname{Tr}(1/W_s)$. On the scalar block the associated pole value is
$$
 b_s=\frac{7R}{9 C^2 s_s^2}
     =\frac{7}{9 C^2 R(1+R^{-1}\Theta)^2}\in(0,1).
$$
The [seven-coordinate pole equations](../../papers/pole_parameters/projective_native_20261206/README.md) take $(R,7/(9C^2),s_s)$ as inputs. They force $2v_p(s_s)<v_p(7R/(9C^2))$ whenever the right side is odd. The same note lifts each prepared Bhargava–Burungale pole to this quadratic chart using witnesses in its dense open subset. The constant rescalings by $C$ are invertible over the rationals.

For $p\mid M$ and at 193 let $\mu=v_p(R)>0$ be odd. Every finite nonzero elliptic abscissa has even valuation, by the integral curve equation at a good unramified prime. The multiplier $k$ has even valuation at all these places, including 193 because $N$ is even. Hence the three nonconstant terms in $W_s$ have distinct nonzero valuation classes modulo four. For either odd sign of $v_p(R)$ this comparison makes $v(W_s)\le0$ and every unit reduces to one. In particular each reciprocal slot is integral.

For $p\mid M$ the multiplier $C$ in the pole is a unit. If both slots had $v(W_s)\le-\mu$ then $v_p(\Theta)\ge\mu$ and $v_p(b_s)$ would be negative odd, forbidden by the native equations. In a successful slot
$$
 v(f)>\mu/2,\qquad v(Z)>0,\qquad v(T)>\mu.
$$
The first two inequalities put $H,Q_z$ in the formal group, with $v_p(z)-v_p(\nu(H))=v(Z)/2>0$, so $p\mid z$. The last puts $Q_m$ deeper than $Q_z$ because $k$ is a unit. The formal logarithm gives $v_p(m/z)>0$ and $t/z\equiv1\pmod p$. Finite torsion translates disappear on taking the formal logarithm after a common integer multiple.

At 193 write $\mu=2N+1$. The numerator of the pole before the squared denominator has valuation $1-2\mu$. Its permitted odd valuation is positive. Hence $v_{193}(1+R^{-1}\Theta)\le-\mu$ and $v_{193}(\Theta)\le0$. Thus at least one slot of $W_s$ is a unit. All three nonconstant terms have strictly positive valuation there:
$$
 v(f)>\mu,\qquad v(Z)>\mu/2,\qquad v(x(Q_z)/x(Q_m))>3\mu/2-3N=3/2 .
$$
The finite exceptional reference abscissae in the [seventh-power recovery](../seventh_power_scalar_20261206/README.md) are 193-units at both embeddings. This excludes those strata prior to using the reference index. The formal group now yields $P_N\mid z$ for $P_N=193^{\lfloor\mu/4\rfloor+1}$ and $t/z\equiv1\pmod {193}$. The finite point $Q_z$ in the formal group is nontorsion, so $z\ne0$ and $|z|\ge P_N$.

## Ordinary comparison with two slopes

Write $s_i=y(U_i)/x(U_i), v_i=y(V_i)/x(V_i)$, $A_i=1/x(U_i), B_i=\overline{1/x(V_i)}$. The cleared quantities are $E_i=S\bar v_i-\bar T_H s_i$ and $N=\gamma s_n-4S$. Three field registers encode the remaining comparison via
$$
 s_m L=(s_m+2S)s_z+2S s_m,\qquad s_n G=4S^2,\qquad
 H_*=L^2-s_z^2+4S^2-4GL.
$$
Whenever the succeeded reciprocal tests make the $s_i$ nonzero,
$$
 H_*=s_z^2\,\Delta(4S/s_n,2S/s_m+2S/s_z,2S/s_z),\qquad
 \Delta(a,b,d)=(b+1)^2-2ad(b+1)+d^2-1 .
$$
The rational common receiver stores two slopes $t_0,t_1$ with
$$
 t_1-t_0=16+\tfrac14\operatorname{Tr}\bigl(x(Q_n)+x(Q_m)+x(Q_z)\bigr).
$$
The positive-trace height theorem of the predecessor applies to these three points: equivalently append a fixed fourth nontorsion point to its four-point bound, changing the shift and the maximum by fixed constants. Thus $B^2\ll 1+h(t_0)+h(t_1)$, where $B=\max(1,|n|,|t|,|z|)$. The size of $t=m+z$ is at most twice the maximum of the two directly represented indices. Finite torsion labels can be absorbed in the trace as fixed constants or removed, with finitely many sublists. The source handles torsion translates of the three moving points.

The physical slopes $t_j$ are stored directly. For each slope use the six finite positions whose numerators are $-77,23,21,-75,51,77$ over 32. The first five are one complete copy of the five modular contacts, including the projective contact at infinity. Indeed for
$$
 u=(1127-1568t)/(32t+77)
$$
their images in the same order are $\infty,0,1,2401,-343/32$. The sixth makes the list even in length. Work outside the fixed bad primes for the [projective change](../projective_contacts_20261126/README.md), its contact differences, and the source. Then this change has good projective reduction. An odd contact of $u$ with infinity is precisely an odd contact of $t$ with $-77/32$; an exterior prime in the denominator of $t$ reduces to $u=-49$, outside the five modular contacts. Thus the H4.1 radical of $u$ divides the six-position radical $M_j$ up to a fixed factor. The single-copy bound gives $h(t_j)\ll1+M_j^{7/3}$: its bound by a constant times $M_j^2(1+\log(2M_j))^2$ suffices. Slopes at the finite contact positions have bounded height.

Put $A=(32t+77)(32t-23)$, $B'=(32t-21)(32t+75)$ and $L'=(32t-51)(32t-77)$. These are affine in the stored $t,t^2$. The two quadrics
$$
 d v=L' B',\qquad (z_c-j)d=A v
$$
imply $(z_c-j)d^2=A B'L'$ by multiplication, including $d=0$. At any noncontact $d\ne0$ this implication reverses with $v=L'B'/d$. The six remaining factors form a subset of the predecessor's ten ordinary prime forms. In the canonical construction their numerators are the six prescribed distinct primes after common square-denominator clearing; their denominator has even exponent, including at infinity. The two disjoint lists therefore give pure prime squareclasses. In the original cross-symbol reciprocity calculation, the valuation at seven of every cross difference is the same, since the shift has negative valuation and all six positions are 7-integral. Its contribution to each cross product is one because there are six factors. The other primes and signs are covered by the predecessor's residue choices. At the fixed places and over the reals $A B'L'/(32t)^6\to1$. Thus both the prescribed local boxes and the Hasse conic argument still apply. Three rational coordinates per slope, $t^2,d,v$, suffice in addition to the slope itself.

Three field factors suffice at the common ordinary weight $c$. Each has the shape
$$
 W=1+cU^4-c^3V^4+c^2F^2+c^4G^4 .
$$
The following entries use $N=N_{\rm in}$ for the cleared input comparison.

| Factor | $U$ | $V$ | $F$ | $G$ |
| --- | --- | --- | --- | --- |
| 0 | $cE_n$ | $cE_m$ | $B_m$ | $A_n$ |
| 1 | $cH_*$ | $cE_z$ | $B_z$ | $B_0$ |
| 2 | $B_n+cA_z$ | $cN$ | $A_m$ | $f$ |

At a consumed prime put $v(c)=-\mu<0$ with $\mu$ odd. The $U,V,F$ terms have the three distinct nonzero valuation classes $-\mu,-3\mu,-2\mu\bmod4$, since the reciprocal abscissa $F$ has even valuation. The $G$ term has class four modulo eight, since $v(G)$ is even. None can tie with the constant, and consequently each factor has nonpositive valuation; unit factors reduce to one. The same residue argument works for positive odd $v(c)$. If either of the two constituents of $B_n+cA_z$ vanishes, its valuation is read as $+\infty$. The nonzero constituents have opposite parity of valuation for either odd sign of $v(c)$, so the valuation of that sum is their minimum.

Let $W$ denote the product of the three factors and write $a+b\sqrt2=W/c^2$. The ordinary rows pin $D_o=a^2-2b^2$ and $(s_o-1)D_o=2a/c$. Wherever $D_o\ne0$ one has $s_o=1+c\operatorname{Tr}(1/W)$. The seven-coordinate equations take $(c,7/9,s_o)$ as inputs. At a consumed prime their parity implication gives $2v_p(s_o)<-\mu$, so $v_p(\operatorname{Tr}(1/W))<\mu/2$. This forces one slot where $W$ has valuation $>-\mu/2$, exactly the comparison used in the [joint receiver](../joint_contact_pole_20261206/README.md). All factors have valuation at most zero, so each term of each factor has valuation $>-\mu/2$. In particular $v(U)>\mu/8$ and $v(V)>5\mu/8$. The first two factors and the third $V$ give $v(E_i),v(H_*),v(N)>\mu$, hence at least two. Every $F$ and $G$ has strictly positive valuation. In the third $U$, the parity minimum forces $v(B_n)>0$ and $v(A_z)>\mu>0$. This covers all reciprocal tests. At the successful slot the slopes $s_i,\bar v_i$ have negative valuation and only then are the corresponding divisions used.

At a consumed prime the product cannot vanish in either slot. The rational norm-and-trace equations therefore recover the physical receiver whenever it is used. A putative boundary with product zero can occur only when both slopes have empty exterior radicals or are fixed contact values. Both heights are then bounded, contradicting the scalar anchor and aggregate height bound for sufficiently large even $N$.

Use $k_n=4,k_m=k_z=2$. The same order-four formal logarithm and unit transfer between $\nu(H)$ and $\nu(H)-1$ as in the predecessor yield
$$
 k_i S/s_i\equiv k_i\nu(Q_i)\pmod {p^4}.
$$
Indeed the difference of the primary and alternate ratios is $k_i E_i/(s_i\bar v_i)$ of valuation at least four. On primary and alternate formal disks the logarithm equals its parameter to relative precision at least four. Multiplying the two local ratios by the indices $\nu(H)$ and $\nu(H)-1$ therefore gives the two respective numerator indices modulo $p^4$ after they are integral. One reference index is a unit; comparison first propagates integrality to the other ratio. Subtracting the two recovered products yields $k_i\nu(Q_i)$ modulo $p^4$. The local comparison yields integral ratios before relative formal precision is read as absolute precision. In particular the input numerator gives $\gamma\equiv n\pmod{p^2}$; $H_*/s_z^2$ gives $\Delta(n,t,z)\equiv0\pmod{p^4}$. These are simultaneous congruences for each good prime of either of the two ordinary radicals $M_j$, with no disjointness requirement. A slope equal to a contact has bounded height and can be omitted. For a nonconstant slope the single-copy height estimate gives $h(t_j)\ll1+M_j^{7/3}$. If $\Delta\ne0$, then $M_j^4\le |\Delta|\ll B^3$ gives $B^2\ll1+B^{7/4}$, contradicting the uniform 193 anchor for sufficiently large $N$. If $I=|\operatorname{num}(\gamma-n)|\ne0$ then $M_j^2\mid I\le(1+B)e^{h(\gamma)}$, so $B^2\ll1+((1+B)e^{h(\gamma)})^{7/6}$ and $\log B\ll1+h(\gamma)$. The [Pell descent](../../papers/contact_heights/three_label_pell_20261206/README.md) now uses the anchor as well as the exterior radical. Put $y=t+1-nz$ and $a=|n|$. Since $\Delta=0$ and $|z|>1$, the even integer $n$ has $a\ge2$. For every $p\mid193M$ one has $p\mid z$, $t/z\equiv1$, and $y\equiv1\pmod p$. It follows that $(y-1)/z=(n^2-1)z/(y+1)\equiv0\pmod p$, so $n\equiv1\pmod p$. Thus $a\ge M-1$.

Write $|z|=U_j(a)$, the second coefficient of $(a+\sqrt{a^2-1})^j$, with $j\ge1$. At the odd primes $p\ge5$ dividing $193M$, the binomial expansion gives $v_p(U_j(a))=v_p(j)$, since $p\mid a^2-1$ and $p\nmid a$. In detail the first term is $j a^{j-1}$, and each term with coefficient $\binom j{2l+1}$ for $l\ge1$ has strictly larger valuation by $l>v_p(2l+1)$. Consequently $P_N M\mid j$, with 193 excluded from $M$. For $j\ge2$, $U_j(a)\ge(a+\sqrt{a^2-1})^{j-1}$ by the geometric series. Hence
$$
 \log B\gg j\log a\gg P_N M\log(2M).
$$
Together with $h(\gamma)\ll 1+M\log(2M)$, this contradicts the upper bound from $I\ne0$ uniformly for sufficiently large even $N$. Therefore $\gamma=n$ and the input reflection gives $X\in\mathbb Z$. The case $X=0$ is already integral.

## Order of integer witnesses

For integral $X$, take $n=\gamma$ divisible by four. Choose a preliminary reference $H_0=[h_0]P$ deep in both slots at the positive scalar places and at 2, 3, 7, with the original carrier's fixed core divisibilities. The Pell exponent can simultaneously make $z,t$ divisible by any prescribed integer and make $t/z\to n$ in the selected completions. Use $Q_n=[n/4]P,\ Q_m=[(t-z)/2]P,\ Q_z=[z/2]P$, including an extra factor of two in each requested entry modulus. Both moving points become arbitrarily deep and $x(Q_z)/x(Q_m)\to(n-1)^2$. The code retains letter t in variable names for the point now representing $m=t-z$. The reference remains fixed during this choice. For an odd prime other than 193 with $\mu=v_p(R)>0$, one has $v_p(k(n-1)^2)>3\mu/2$. At $p\ne3,7$ the input is integral and $\mu\le v_p(r)$, while $v_p(n-1)\ge v_p(r)$. At 7 one has $\mu=1+v_7(r)$ and $v_7(k)=2$. At 3 one has $\mu=v_3(r)+3$, $v_3(n-1)\ge v_3(r)+1$ and $v_3(k)=4$. At 193, $v_{193}(k(n-1)^2)\ge3N+2>3\mu/2$. The other two tests can be made arbitrarily deep relative to $\mu$. Thus $W_s$ reduces to one in both slots and $\Theta$ is a unit. At positive depth the resulting valuation of $b_s$ is $\mu+v_p(7/9)$ away from 193, and exactly one at 193. At 2 the input has $v_2(R)=14$ and $R$ is a square. The factor $k$ has depth 26, so $R^{-3}T^2$ is divisible by $2^{10}$ in the prepared disks, and the reference and Pell power can ensure $W_s\equiv1\bmod16$. This gives $v_2(\Theta)=1$ and $v_2(b_s)=12$ with odd unit seven, unchanged by the odd square $C^2$. At all other even depths the valuation of the scalar pole is even. At negative odd scalar depth its two reciprocal slots are integral and $1+R^{-1}\Theta$ is a unit: here $p$ lies outside $2,3,7,193$, and the abscissa valuation test applies with the opposite odd sign. The denominator is therefore square. The real bound is automatic. These are the native integer-realization conditions of the scalar preparation.

At 7, $n\equiv1\bmod7$. As $m/z\to n-1$, its eventual 7-adic valuation is $v_7(n-1)>0$. In each of the two deep formal slots $Q_m$ is strictly deeper than $Q_z$. Its abscissa is the unique leading term from these two points at that slot, and its leading unit is a square by the formal expansion. If the depths of $Q_m$ at the two slots coincide, their leading terms do not cancel because $-1$ is a nonsquare modulo 7. The contribution of $Q_n$ is fixed. Thus the shift has negative 7-adic valuation on the chosen cofinal sequence. Over the reals every elliptic abscissa exceeds or equals $-3-\sqrt2$, so the shift exceeds the diameter $77/16$ of the six contact positions. Apply the original norm-seven Gaussian prime supplier to the predecessor lists and retain these six positions from each. The canonical slopes avoid the finitely many exact contact values. Apply the source CRT to $H$ last, preserving the scalar disks, and put $U_i=[k_i^{-1}\text{label}_i]H$, $V_i=[k_i^{-1}\text{label}_i](H-P)$. These coefficients are integers on the chosen progression. As in the [source's equal-depth preparation](../../papers/quartic/scalar_point163_179_20261120_v82.tex#L720), choose the ordinary primes in the short auxiliary interval avoiding all fixed nonzero label indices. Their elliptic groups contain full two-torsion and have order less than twice the least selected prime. Thus no selected odd prime divides any of those reduction orders. Raising the smaller primary or opposite reference depth by CRT gives a common $d\ge1$ while preserving all earlier congruences and boxes. The label indices are units there, so the corresponding canonical $U_i,V_i$ have that same depth. The relative order-four logarithm estimate now gives quotient errors in $p^{4d}$. Restoring the denominators yields $v(N)\ge3d$ and $v(E_i),v(H_*)\ge2d$. The latter Pell estimate uses the exact identity in the three integer labels. At $v(c)=-1$, every constituent reciprocal has valuation at least $2d$. The $cE_i,cH_*$ terms of the first two factors therefore give nonconstant terms of valuation at least $8d-7>0$. In the third factor the two terms in $B_n+cA_z$ have valuations at least $2d$ and $2d-1$, so $c(B_n+cA_z)^4$ has valuation at least $8d-5>0$. Its input term $-c^7 N^4$ has valuation at least $12d-7>0$. All $c^2F^2,c^4G^4$ terms also have positive valuation. The good-slot factor product consequently reduces to one at $v(c)=-1$. The opposite inverse product reduces to zero or one, so the reciprocal trace is a unit there. At positive odd $v(c)$ both inverse products are integral and $1+c\operatorname{Tr}(1/W)$ is a unit. These statements include a factor with all nonconstant terms of positive valuation. The canonical common conic and its remaining finite and real boxes are those of the [joint receiver](../joint_contact_pole_20261206/README.md). Choosing $H$ outside a finite set avoids the finite chart exclusions and zero slopes for the canonical assignments. This order keeps every ordinary shift fixed before its primes are selected.

## Coefficient reproduction

Run `python3 -B computation/three_label_abscissa_20261206/build.py` and `python3 -B computation/three_label_abscissa_20261206/check.py`. The symbolic [physical system](physical.py) uses the two ordinary field coordinates in the basis $(1,\sqrt2)$. [Integer weights](weights.json) describe a diagonal rescaling by the common nonzero $c$. Every physical variable equals $c^w$ times its stored coordinate. Each physical row is divided by its recorded power of $c$, with no additional lift coordinates. Each factor stores the sum and difference $U^2+cV^2,U^2-cV^2$ and uses their product for the difference of fourth powers. The composite argument in the third factor is substituted into those same equations. These operations are invertible throughout the guarded chart. Coefficients are cleared independently per row. The [census](census.json) includes the byte length and SHA-256 of the expanded text.
