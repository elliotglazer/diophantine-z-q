# Three integer labels for the two quartic comparisons

This note replaces the four-label Lucas source by three labels in the point-based [first-order construction](../ordinary_contact_conic_20261206/complete_source.md). It gives a new scalar test in abscissas. Its real sign holds for *all* point choices, so the Pell sequence can be chosen by finite congruences alone. The cubic discrepancy and the Pell transfer are adaptations of the [Sun–Li refinement](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/244832f9dce5c83ef479517808c14102c5912dad/papers/pole_parameters/sun_li_shared_cover_20261202/cubic_and_transfers.md). The following source uses the norm-31 carrier and the existing project modular, elliptic height, prime-supply and Bhargava–Burungale inputs. The exponent threshold is ineffective.

## The input and the scalar

For input $X$ and fixed nonnegative exponent $N$ put
$$
 Y=2401+105\,2^{20}X^2,\qquad r=Y(Y-1)(32Y+343),\quad e=45441143/13824,
$$
$$
 K_N=7\cdot193^{2N+1},\quad R=K_N r/(r-e),\quad s=1/R,\quad
 k_N=2^{20}3^3\cdot7\cdot193^{2N+2},
$$
$$
 g=1+2X(X-1),\qquad \gamma=1+3rg/32 .
$$
Here $R>K_N>100$ and $g>0$. The scalar is the [split specialization](../../../computation/seventh_power_scalar_20261206/README.md) with its old input replaced by $X/7$. Thus $v_{193}(R)=2N+1$ for every rational input. For $X\ne0$, the same specialized height theorem gives $h(Y)\ll 1+M\log(2M)$ for the squarefree product $M$ of the scalar contact primes outside the predecessor's finite exceptions, 193, and the chosen carrier's fixed exceptions. For $p\mid M$, $v_p(R)>0$ is odd. Constants here and below are independent of $N,X$. We have $h(\gamma)\le4h(Y)+O(1)$ by the height inequalities for polynomials and $2h(X)=h(Y)+O(1)$. The two old rows still pin $R$, and $(\gamma-1)(R-K_N)=3eRg/32$ pins $\gamma$ because $R>K_N$.

For integral $X$, the value $r/32$ is an integer congruent to $1\bmod4$ and $g\equiv1\bmod4$, so $4\mid\gamma$. For a denominator prime $p$ of $X$, write $v_p(X)=-a<0$. At odd $p$, $v_p(Y)=v_p(105)-2a<0$, whence $v_p(r)=3v_p(Y)$ and $v_p(g)=-2a$. Therefore $3rg/32$ has negative valuation. At 2 put $k=20-2a$. If $k>0$, $v_2(Y)=0$ and $v_2(Y-1)=\min(5,k)$. If $k=0$, $Y\equiv2\bmod8$. If $k<0$, $v_2(Y)=v_2(Y-1)=k$ and $v_2(32Y+343)=\min(5+k,0)$. In all three cases $v_2(r/32)\le0$, whereas $v_2(g)=1-2a<0$. Thus $\gamma$ is integral exactly on the integers.

## A guarded point source

Use the [norm-31 group](../../elliptic_divisibility/norm31_carrier_20261206/README.md), with $K=\mathbf Q(\sqrt2)$, $d=9+5\sqrt2$ and $E:y^2=x^3-d^2x$. Its coefficient $\nu$ is relative to the displayed generator $P$. Take seven points $H,U_i,V_i$ for $i=n,t,z$, with $Q_i=U_i-V_i$. Use the affine chord, nonzero abscissa, nonzero ordinate and denominator guards of the parent, including $H-P$. Abbreviate the proof integers by $n=2\nu(Q_n)$, $t=\nu(Q_t)$ and $z=\nu(Q_z)$. Define
$$
 F=1/x(H),\quad U=s^2x(H)/x(Q_z),\quad V=k_N\bigl(x(Q_z)/x(Q_t)-1\bigr),\quad
 D_s(a,b)=a^2+s b^2 ,
$$
$$
 E_s=D_s(D_s(F,U),V),\quad W_s=1+sE_s^2,\quad
 \Theta_s=\operatorname{Tr}_{K/\mathbf Q}(1/W_s),\quad
 b_s=\frac{7s}{9(1+s\Theta_s)^2}.
$$
Impose the three [native equations](../../quartic/bb_native_quartics_20261124.tex) at $b_s$. In both real embeddings $W_s\ge1$, so all these last inversions are defined and $0<b_s\le 7/(9R)<1$.

Use the parent's two separate twenty-contact ordinary gates with these three pairs in place of four. In the [first-order tests](../ordinary_contact_conic_20261206/first_order.md) replace the two discrepancy tests by $\gamma-2A_n$ and
$$
 \Delta(2A_n,A_t,A_z),\qquad \Delta(n,t,z)=(t+1)^2-2nz(t+1)+z^2-1 .
$$
Keep the three pairs of ratio tests and their formal-point tests, with the references unchanged. One may pad the shorter test list with zero leaves in the existing binary tree. Use the aggregate $T=7+\operatorname{Tr}\sum_{i=n,t,z}(x(Q_i)+d)$ and the two slopes $t_0,t_1=t_0+T$. Use the same slope exclusions and normalized four-list contact weights as the parent. All operations on $K$ use the basis $1,\sqrt2$. Clearing guarded denominators, imposing one reciprocal of their product, and taking a sum of squares gives an integer polynomial after clearing fixed coefficients. No integer index is a witness in these equations.

## Extraction at the scalar and ordinary primes

At $p\mid M$ or $p=193$ put $\mu=v_p(R)>0$, odd. In either normalized slot the two nonzero summands of $D_s$ have opposite valuation parity. A leaf with nonpositive valuation forces every ancestor to have nonpositive valuation. If each slot has a failed leaf, then $v(1/W_s)\ge\mu$ in both slots. This includes an inert prime counted twice. It would follow that $v_p(1+s\Theta_s)\ge0$ and $v_p(b_s)<0$ odd. The native obstruction therefore gives one slot with $v(F),v(U),v(V)>0$. For an inert slot the extension is unramified at the good primes used here.

In that slot $H$ is formal and $v(x(H)/x(Q_z))>2\mu$, so $Q_z$ is formal as well. For a formal point $D$ write $l_D$ for its formal logarithm in the parameter $-x/y$. Then $v(x(D))=-2v(l_D)$ and $x(D)l_D^2\equiv1\bmod p$. The point label relations give $l_{Q_z}/l_H=\nu(Q_z)/\nu(H)$, since doubling kills the torsion. Both formal points are nontorsion by reduction injectivity on 2-torsion. Thus $p^{\mu+1}\mid z$, including $193^{2N+2}\mid z$, with $z\ne0$. For $p\mid M$, $k_N$ is a unit, so $x(Q_z)/x(Q_t)\equiv1\bmod p$. Hence $Q_t$ is formal and $(t/z)^2\equiv1\bmod p$ by the same logarithm identity. In particular $M^2\mid z$.

Let $B=\max(1,|n|,|t|,|z|)$. The constant-weight trace theorem on this carrier gives $B^2\ll1+h(t_0)+h(t_1)$ as in the parent. Its positive-weight argument applies to any nonempty sublist, or repeat all three entries equally in that argument. The change in the first label by a fixed factor two affects only the constant. Every consumed ordinary prime gives both discrepancy congruences, because $A_i\equiv\nu(Q_i)\bmod p$ in one slot. The radical $M_i$ of either slope divides any nonzero discrepancy. The ordinary height estimate gives $h(t_i)\ll1+M_i^{1/4}\log(2M_i)$. If $\Delta\ne0$ then $|\Delta|\ll B^3$. This would imply $B^2\ll1+B^{3/4}\log(2B)$, impossible for sufficiently large $N$ by the anchor. Soundness at $X=0$ is immediate.

## Pell descent and the input discrepancy

Now $y=t+1-nz$ satisfies $y^2-(n^2-1)z^2=1$. Since $n$ is even and $|z|>1$, $|n|\ge2$. With $m=|n|$, the least norm-one unit above one in $\mathbf Z[\sqrt{m^2-1}]$ is $m+\sqrt{m^2-1}$, because the positive second coefficient is at least one. Dividing by a power of this least unit gives, up to sign and conjugation,
$$
 |y|+|z|\sqrt{m^2-1}=(m+\sqrt{m^2-1})^j,\qquad j\ge1 .
$$
In particular $\log(2B)\gg j$, uniformly in $m$, by the recurrence for $|z|$ or the binomial expansion. At $p\mid M$, $p\mid z$, $t/z$ is integral, and $y\equiv1\bmod p$. The identity
$$
 t/z-n=(n^2-1)z/(y+1)
$$
forces $n^2\equiv1\bmod p$. In the binomial expansion for the second coordinate of the unit power, the initial term $jm^{j-1}$ has valuation $v_p(j)$, and the term numbered $\ell\ge1$ has valuation at least $v_p(j)+\ell-v_p(2\ell+1)>v_p(j)$ for $p\ge5$. Hence $v_p(j)=v_p(z)$ and $M^2\mid j$. It follows that $h(\gamma)\ll1+\sqrt j\log(2j)$.

If $J=|\operatorname{num}(\gamma-n)|\ne0$, the two ordinary radicals divide $J$, whence $B^2\ll1+J^{1/2}$, using $M_i^{1/4}\log(2M_i)\ll M_i^{1/2}$. As $J\le(B+1)\exp(h(\gamma))$, this bounds $\log(2B)\ll1+h(\gamma)\ll1+\sqrt j\log(2j)$. The Pell lower bound first bounds $j$ and then $B$ by absolute constants, contradicting the fixed anchor for large $N$. Thus $\gamma=n$, and $X$ is integral.

## Ordered integer witnesses

Fix an integer $X$ and set $n=\gamma$. In particular $n\ge4$, $4\mid n$, and $v_2(R)=14$ with $R$ a dyadic square. Choose $H_0=[h_0]P$ sufficiently deep in both formal slots at every $p$ with $v_p(R)>0$ and the fixed places 2,3,7, with $64\mid h_0$. Include any ordinary core divisibility conditions on this preliminary reference. At 2 one works inside a sufficiently deep disk for the logarithm at this bad place. Use positive powers of $n+\sqrt{n^2-1}$ giving coefficients $y,z$, and put $t=nz+y-1$. These powers can be chosen with $y$ arbitrarily close to 1 and $z$ arbitrarily close to 0 simultaneously at all those primes, and with $y-1,z$ divisible by any preset integer: in the ring $(\mathbf Z/L\mathbf Z)[w]/(w^2-n^2+1)$ the norm-one element is a unit in a finite group. Include orders for entry of $[z]P,[t]P$ into all required formal disks, raising the prime powers afterwards. The identity for $t/z$ gives $t/z\to n$ there, including at 2. On these disks the formal logarithms have ratio $t/z$ and $x(D)l_D^2\to1$. Consequently $x(Q_z)/x(Q_t)\to n^2$ for the canonical $Q_t=[t]P,Q_z=[z]P$. Set $Q_n=[n/2]P$. The reference $H_0$ is held fixed while choosing the sufficiently deep Pell power.

If $\mu=v_p(R)>0$ and $p$ is odd, $k_N(n^2-1)$ is divisible by $p^\mu$. Indeed $n-1=3rg/32$, while $\mu=v_p(K_N)+v_p(r)-v_p(r-e)$ and $v_p(r-e)\ge0$ for odd $p\ne3$. The fixed multipliers of $k_N$ cover $K_N$, and at 3 they cover the extra denominator $v_3(r-e)=-3$. At 2, $v_2(k_N(n^2-1))=20$. Thus one may achieve $v(V)\ge\mu$ in each slot and $v(F),v(U)\ge\mu$ by the ordered choices just described. At 2 take $v(F),v(U)\ge20$ and $v(V)\ge20$ (using ordinary rational normalization of $v_2$). At positive odd $\mu$ the inner tree and $W_s$ give $1/W_s\equiv1\bmod p$, hence $\Theta_s\equiv2\bmod p$. This also works for even positive $\mu$. Therefore $v_p(b_s)=\mu+v_p(7/9)\ge0$, since at 3 one always has $\mu\ge3$. At 2 the inequalities give $v_2(W_s-1)\ge38$ in both embeddings into an algebraic closure, so $v_2(\Theta_s)=1$ and $v_2(b_s)=12$. Its dyadic squareclass is seven. At 7 integer inputs have $7\mid r$ and $e$ is a unit, so $v_7(R)>0$. At any other prime with $v_p(R)<0$ odd, $v_p(s)>0$ is odd. The two terms of $W_s$ have opposite parity at unramified places. Thus $1/W_s$ is integral and $v_p(b_s)=v_p(s)>0$. At all remaining primes a negative valuation of $b_s$ must be even. This proves the square reduced denominator condition. The real positivity bound already checked supplies the remaining hypothesis of the native realization theorem.

The finite reference neighborhoods are open after $Q_n,Q_t,Q_z$ are fixed. Choose a reference progression preserving them and satisfying the ordinary core conditions as in the [ordered CRT](../../elliptic_divisibility/norm31_carrier_20261206/prime_supplier.md). At both real embeddings $x(Q_i)\ge-d$, so $T\ge7$ separates the lists. The reference's real neighborhoods can now be chosen freely away from the finitely many forbidden point positions. Use the ordinary prime supplier and set $H=[h]P$, $U_i=[\nu(Q_i)]H$, $V_i=[\nu(Q_i)](H-P)$. All split formal comparisons hold as in the parent. The three nonzero canonical labels and the arbitrarily large $h$ avoid all affine and chord guards. The ordinary conics and native poles then exist by the parent's proofs. This works for $X=0$ as well. All uses of analytic, modular and prime-supply theorems here have the same hypotheses as the cited construction.

The [130-variable construction](../../../computation/three_label_abscissa_20261206/README.md) provides the separate reconstruction and second-order ordinary comparison on the original carrier. That construction multiplies $\gamma-1$ by 193, uses the index $t-z$, and extracts a divisor of the Pell exponent at the fixed prime 193 for sufficiently large even $N$. Removing the input pair directly [admits nonintegers](root_deletion.md). A [different shifted norm](shifted_norm.md) detects every denominator on integral labels and exhibits the obstruction to enforcing it with a second independent polynomial. Run `python3 -B papers/contact_heights/three_label_pell_20261206/check.py` to verify the input identities, finite anchor calculation and a finite audit of the Pell identities.
