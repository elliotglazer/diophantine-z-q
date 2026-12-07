# A specified three-label quartic

At the fixed even exponent $N=108$, the [coefficient table](system.json) is a system of 120 integral quadratic equations in 142 rational variables, including the input. Squaring and adding them gives the [fully expanded quartic](expanded-specified.txt). Its rational zeros project exactly onto the integers under the arithmetic inputs documented for the parent constructions, including the local-global and weak approximation theorem used for the three-list surface. The polynomial has 2,280 monomials, with 3,368 bits in its largest absolute coefficient. Its decimal text occupies 94,943 bytes. [Coefficient receipt](census.json)

The [two-slope family](../three_label_abscissa_20261206/README.md) supplies the scalar equations, the three elliptic point pairs, the common field product and its projective pole. The specified version retains every scalar and elliptic equation from that construction. Its changes are the second reflected shift, the third list of six contacts, and the following replacement of the ordinary conic by the [three-list receiver](../joint_contact_pole_20261206/three_lists.md).

## Physical equations

Write $W_K=x(Q_n)+x(Q_m)+x(Q_z)=S_0+\sqrt2 S_1$. The two quadratic rows impose
$$
 t_1-t_0=32+S_0/2,\qquad t_2-t_1=32+(S_0-S_1)/2 .
$$
In particular $W_K$ is recoverable from the three rational slopes. This permits the effective height estimate for a sum of abscissas over the entire quadratic field. It replaces the ineffective estimate for its rational trace. For each slope take the six factors $32t-b$ with $b=-77,23,21,-75,51,77$. Their product is $G(t)$. The three existing expressions $A,B,L$ pair successive factors on that list.

Use $a=25/16$, $d(z)=(z-a)^3/[z(z-1)]$. The first two covers give $G(t_0)=z d_0^2$ and $G(t_1)=(z-1)d_1^2$. The added rows give
$$
 q=d(z),\qquad q Z=u^2,\qquad G(t_2)=(Z-1)d_2^2,\qquad Q=d(Z),
$$
$$
 (1+q)h=Z-1,\qquad (1+q)(S-1)=h,\qquad c=Q S^2 .
$$
For either argument $z$ or $Z$, pin its square and expand $16^3 z(z-1)d(z)=(16z-25)^3$ using this square. The constant numerator at each of 0 and 1 is nonzero. For the third cover the two quadrics $d_2 v=L B$ and $(Z-1)d_2=A v$ imply the displayed product identity even when a contact vanishes. Clearing the analogous first two covers has the same property. The unchanged inverse row for $c$ forces $c,Q,S$ nonzero. Also $q=-1$ would give $Z=1$, already excluded. If $q=0$, then $z=a$, so the first two lists have no exterior odd contacts unless they are fixed contact values; the third list still gives the needed test. Indeed $S=Z$ in this case. At positive odd $v(Z-1)$ one has $v(S)=0$, and at negative odd $v(Z-1)$ one has $v(S)=v(Z)<0$. In each case $v(c)<0$ is odd. For $q\ne0$, an odd first- or second-list contact gives $v(q)<0$ odd and $v(Z)$ odd. If $v(Z)>0$, the correction $S$ is a unit. If $v(Z)<0$, the odd valuation of $Z-1$ differs from the even valuation of $(1+q)^2$, so $v(S)\le0$. In both cases $v(d(Z))<0$ is odd and multiplication by $S^2$ preserves a negative odd valuation. This works even if the third slope is exactly a contact value. For a third-list contact the same inequality $v(S)\le0$ follows from odd $v(Z-1)$ and parity. These estimates include overlapping supports. Contacts at infinity of the modular coordinate are accounted for by the first finite position $-77/32$.

## Both projections

A successful ordinary slot gives $p^4\mid\Delta(n,t,z_{\rm Pell})$ and $p^2\mid\operatorname{num}(\gamma-n)$ by the unchanged three-label comparison. The complete fixed height inequalities are in the [effective endpoint proof](endpoint.md). They first force the Pell identity and then $\gamma=n$, which gives input integrality. A slope exactly equal to a contact has bounded height. If a reciprocal equation degenerates, no consumed prime can occur and all three slope heights are bounded. The same explicit endpoint excludes this possibility.

For an integer input choose the preliminary reference and the Pell powers in the parent order. Both real embeddings of $W_K$ are bounded below by $-3(3+\sqrt2)$. Both $S_0$ and $S_0-S_1$ are positive weighted averages of those embeddings, so the two consecutive separations exceed 25. At 7 take the Pell power sufficiently deep so that $m/z_{\rm Pell}\to n-1$, with $7\mid n-1$. In each slot the leading term of $W_K$ comes from $Q_m$, has an even negative valuation and a square leading unit. At the two split embeddings choose $\rho\equiv3\pmod7$ with $\rho^2=2$. In $2(kS_0-S_1)$ the slots have coefficients $k-1/\rho,k+1/\rho$. For $k=1$ their residues are 3 and 6, so tied leading orders cannot cancel. For $k=2$ their product is $7/2$ and their sum is 4, hence their valuations are 0 and 1. Even leading orders in $W_K$ then prevent a tie. For $S_0$ the corresponding coefficients are both one and $-1$ is nonsquare modulo 7. All three pairwise shift differences thus have negative 7-adic valuation on the chosen progression. Each product of six opposite-list differences contributes an even 7-adic valuation. Applying the original Gaussian prime supplier to the full ten positions, then retaining six from each list, gives the required cross-list quadratic residue symbols. At the real and fixed places, $G(t)/(32t)^6$ tends to one. The [three-list realization](../joint_contact_pole_20261206/three_lists.md) supplies the tower and a common ordinary weight of depth $-1$ at every designated prime. It realizes the fixed and real boxes after the scalar and elliptic choices. The parent equal-depth preparation and projective native equations then supply rational witnesses. The argument includes the integer input zero.

## Reproduction

Run `python3 -B computation/three_label_specified_20261206/build.py` and `python3 -B computation/three_label_specified_20261206/check.py` from the repository root. The latter matches all inherited rows to the independently checked parent and certifies each new quadratic by exact interpolation of its constant, diagonal and mixed coefficients. It separately expands the complete quartic and compares every coefficient with the decimal file.
