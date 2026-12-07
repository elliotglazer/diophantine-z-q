# One fewer rational coordinate in each native pole

Fix nonzero rationals $d,R$. Let $s$ be a rational coordinate supplied by the corresponding trace equation. When $s\ne0$ the pole argument is $b=dR/s^2$. Its original equations are
$$
 e^2+bp^2=1,\qquad uv=e(1-b),\qquad u^2-v^2=bq^2. \tag{1}
$$
Use the seven coordinates $P,Z,p',q',X,U,V$ and impose five quadrics
$$
 RP=d(p')^2,\quad RZ=d(q')^2,\quad X=1-PZ,\quad UV=s^2-dR,
 \quad (X+P-Z)U=(X-P+Z)V. \tag{2}
$$
Here $X$ is internal to this display. The two copies in the whole system have different coordinates, including different $s$. Each copy uses eight rational registers including $s$. Its predecessor used nine, namely the trace multiplier, the pole value, the five coordinates of (1) and the two stored squares. The coefficients $d$ are constants once the family member is fixed.

## The two maps and the positive fibers

On $s\,e(1+e)(u+v)\ne0$, send an original witness to
$$
 P=\frac{1-e}{1+e},\quad Z=\frac{u-v}{u+v},\quad
 p'=\frac{Rp}{s(1+e)},\quad q'=\frac{Rq}{s(u+v)},\quad U=su,\quad V=sv/e,\quad X=1-PZ .
$$
Indeed $(1+e)^2P=bp^2$ and $(u+v)^2 Z=bq^2$. The last row of (2) uses the identities $X+P-Z=(1+P)(1-Z)$ and $X-P+Z=(1-P)(1+Z)$. The product row is exactly $s^2uv/e=s^2(1-b)$.

Conversely, on $sUV(1-P^2)(1-Z^2)\ne0$, set
$$
 e=\frac{1-P}{1+P},\quad p=(1+e)sp'/R,\quad
 u=U/s,\quad v=eV/s,\quad q=(u+v)sq'/R.
$$
The last row gives $u(1-Z)=v(1+Z)$, hence $u+v\ne0$. These formulas invert the previous ones and recover all of (1). If $UV\ne0$, the last row forces $P=Z=1$ or $P=Z=-1$ whenever either $P$ or $Z$ equals $1$ or $-1$. In either case $dR$ is a square up to sign by the first row. If $UV=0$, the product row gives $s^2=dR$. The valuation argument below also treats all these divisors directly.

For a prepared argument, $0<b<1$, $b\in7\mathbb Q_2^{\times2}$, $v_2(b)\ge4$, and the reduced denominator is a square. The source supplies (1). Its first row excludes $e=0$ because $b$ is a nonsquare. Changing $(e,v)$ to $(-e,-v)$ if needed makes $e>0$. Now $uv=e(1-b)>0$, so simultaneous negation of $u,v$ makes both positive. Every such witness is in the forward chart, including $e=1,p=q=0,u=v=\sqrt{1-b}$ when available. Thus both pole copies lift independently after the other integer-witness choices. [Original native-pole lemma](https://github.com/elliotglazer/diophantine-z-q/blob/ebc772961adcfd9f0df0dbc5af719f7d3fa4860a/manuscripts/quartic_v22.tex#L181-L236)

There are also Zariski-dense positive choices of $(e,u)$ for each prepared $b$, with $p q\ne0$. Put $1-b=k\eta^2$ with $k$ positive squarefree. For $k>1$, the squarefree representatives of $b,1-b$ meet the mutual residue and mod-eight hypotheses as in the source proof. The simultaneous point theorem gives positive $n$ and points with nonzero ordinate and abscissa in $b\mathbb Q^{\times2}$ on $E_n$ and $E_{nk}$, where $E_a$ is $y^2=x^3-a^2x$. Scaling the second by $(x,y)\mapsto(\eta^2x,\eta^3y)$ gives a point on $E_{n(1-b)}$. For $k=1$ take $e_0=(1-b)/(1+b)$, $p_0=2/(1+b)$ and $n=b e_0>0$. Then $(b,b^2p_0)$ lies on $E_n$, with nonzero ordinate, and the same scaling gives the second point. Nonzero ordinate implies infinite order on a rational congruent-number curve. This torsion fact also applies to rational $n$ by square scaling to a positive squarefree integer. [Bhargava–Burungale, Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2.Thmtheorem2.3) · [The congruent number theorem, §2](https://www.vetenskapenshus.se/wp-content/uploads/VH_GyA_2024_25.pdf#page=33)

Take independent positive odd multiples of these two points. Their abscissae remain in $b\mathbb Q^{\times2}$ by the abscissa squareclass homomorphism (the three intersections with a line of nonzero intercept have square product). Write the points $(ba_i^2,y_i)$ with $a_i>0$. Then
$$
 e=\frac{n}{ba_1^2},\quad p=\frac{y_1}{b^2a_1^3},\quad u=\frac{a_2}{a_1},\quad
 v=\frac{e(1-b)}u,\quad q=\frac{y_2}{b^2a_1^3u^2}
$$
satisfy (1) with $0<e<1$ and $u,v>0$. Each abscissa takes infinitely many values. There are infinitely many $e$, and for each fixed first point there are infinitely many $u$, giving the claimed density. This also gives density in the whole open native surface $eu\ne0$: its projection to the $(e,u)$-plane is finite there, with $v$ determined and $p,q$ each satisfying a monic quadratic. It is geometrically irreducible, since the conic $bp^2=1-e^2$ is irreducible, and over its function field the polynomial $u^4-e^2(1-b)^2$ has simple roots, so adjoining $q$ from $b u^2 q^2=u^4-e^2(1-b)^2$ is a quadratic field extension. A proper closed subset therefore has dimension at most one. Products of two such dense sets are dense in the product. The elementary sign argument already suffices for every denominator in the present maps.

## Local soundness on the entire affine zero set

Let $v$ be the normalized valuation at any finite rational prime, including 2, with $v(0)=+\infty$. For every solution of (2),
$$
 v(dR)\text{ odd}\quad\Longrightarrow\quad 2v(s)<v(dR). \tag{3}
$$
In fact $v(P),v(Z)$ are odd or infinite by the first two quadrics. Thus $1+P$ and $1-P$ have the same finite valuation, and so do $1+Z$ and $1-Z$. If $2v(s)>v(dR)$, then $UV=s^2-dR$ has finite odd valuation. Both factors are nonzero, but the last factored row gives $v(U)=v(V)$, a contradiction. Equality $2v(s)=v(dR)$ is impossible. This proves (3) even at $s=0$ without forming a quotient. It excludes a negative odd valuation of $b$ wherever that quotient is defined. If $s=0$ is possible at all, then $dR$ has even valuation at every prime, so there is no odd valuation to test.

## Substitution in the two trace equations

* **Scalar pole.** Take the scalar $R$ of the coefficient table and $d=7/(9C^2)$. Put $J_s=C^2J$. The table stores $D_s=\operatorname{Nm}(J_s)$ and replaces the old trace multiplier by $s$ with the link $(s-R)D_s=R C^2\operatorname{Tr}(J_s)$. Both real conjugates of $J_s$ are positive for every admissible input, so $D_s$ and $D_s+C^2\operatorname{Tr}(J_s)$ are strictly positive. Hence $s=R(1+\operatorname{Tr}(1/J))>0$ and $dR/s^2$ is exactly the original scalar argument. At 193 and at each consumed exterior prime the needed valuation exclusion is (3).
* **Ordinary pole.** Use $R=c$, $d=7/9$, and the already guarded $u_0=1/c$. Write $A+B\sqrt2=u_0^2 W$, $D=A^2-2B^2$. Impose $(s-1)D=2u_0 A$. Where $W\ne0$ this states $s=1+c\operatorname{Tr}(1/W)$. At every consumed prime the slot valuation argument for the three factors gives $W\ne0$ and $v(d c)$ odd. By (3), $s$ is nonzero and $v(d c/s^2)>0$, exactly the valuation conclusion used by the point comparison. An undefined trace with $D=0$ cannot meet such a consumed prime. If there are no consumed primes in either list, the contact height bound (including the fixed contact values) bounds both slopes, contradicting the scalar anchor for sufficiently large even $N$. Canonical integer choices have $D\ne0$ and $s\ne0$ by the original real disk $W\to1$, $c\to0^+$.

Thus the proof only takes the ordinary quotient on fibers where its denominator is secured. The two native copies have no coupled auxiliary choices. The separate coefficient census concerns the resulting complete quartic. [Three-label scalar and ordinary comparisons](../../../computation/three_label_abscissa_20261206/README.md) · [Original trace and common conic](../../../computation/joint_contact_pole_20261206/README.md)
