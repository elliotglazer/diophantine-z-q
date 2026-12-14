# Making both reductions of the step have odd order

This application of [Sun v5 Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10) is common to the [quartic](../trace40_20261212/README.md) and [sextic](README.md). It retains the [ordered packet](../../../docs/audits/compact_quartics_20261212/README.md) with an additional finite Frobenius prescription. Given distinct integer shifts, arbitrary fixed divisibilities of the square parameter, an archimedean lower bound on the ratio, and a finite odd order-avoidance support, we can require **both** reductions of the actual generator \(R\) to have odd order. This allows either ordering of the two slots independently at each selected prime.

## A fixed base conjugacy class

Use \(K=\mathbf Q(\sqrt2)\), \(E:y^2=x^3-(3-\rho)^2x\), \(R=(1+\rho,2\rho)\). Form the compositum \(F_0\) of \(K\), the splitting fields of the fibres of \([64]\) above \(R\) and its conjugate on the two conjugate curves, and the Gaussian ray field of modulus \(16\cdot7\). The field is Galois over \(\mathbf Q\) and unramified outside 2 and 7. Both curves have good reduction away from those primes. The sections extend by properness and their preimages are finite étale there. At an unramified prime split in \(K\), a Frobenius element fixing a point in each of the two finite sets is equivalent to divisibility by 64 in the respective reduced groups. The simultaneous condition is conjugacy-invariant, including the exchange of the sets.

Take the class of the prime
\[
 p_0=111303377=(-9911)^2+(-3616)^2,\qquad \pi_0=-9911-3616i .
\]
This generator is \(9\bmod16\) and \(1+3i\bmod 7\). At the roots \(54819087,56484290\) of 2 the order norms and their odd parts are respectively
\[
                    (111323200,1739425),\qquad (111283556,27820889).
\]
Direct multiplication by the displayed odd parts kills \(R\) at both roots, as verified in [the checker](check26.py). Thus both reductions have odd order and are divisible by 64. Another example is [\(176081\)](../trace40_20261212/README.md). Every prime in the chosen class has the indicated Gaussian ray up to conjugation, splits in \(K\) and has a preimage in both slots. By the order formulas in Sun §7 the group orders have 2-adic valuations 6 and 2 in some order. Hence their 2-primary subgroups are killed by 64, so the odd part of each group order annihilates the corresponding reduction of \(R\).

## The added congruences

Choose a squarefree product \(M\) of odd primes other than 7 containing the odd order-avoidance support apart from 7 and all such small primes up to the fixed cutoff in Sun. Include any further required odd primes of a prescribed modulus in this choice. Put \(H_0=16\cdot7\cdot M\) and let \(K_0\) be its pure Gaussian ray field. The ray-class exact sequence identifies the kernel over the ray field of modulus \(16\cdot7\) with
\[
                       \prod_{l\mid M}(\mathbf Z[i]/l)^\times .
\]
Indeed the global units are already distinguished modulo 16. The inertia groups over each \(l\) generate its entire factor, so the intersection with \(F_0\) is exactly the old ray field. Thus a representative of the chosen Frobenius class, oriented to the ray \(\pi_0\), extends to the fixed Galois field \(F_0K_0\) with Gaussian residue \(i\) at every \(l\mid M\). Both order norms are then 2 modulo each such \(l\) and already units at 7. All ramification lies over primes of \(H_0\).

Use the conjugacy class of that extension at every position in Sun Proposition 10.2. Choose a conductor multiple \(D'\) for the abelian subfield supported on the primes of \(H_0\), and a unit \(b'\bmod D'\) inducing the indicated abelian restriction by cyclotomic surjectivity. Prescribed fixed divisibilities on the square parameter can first be absorbed by dilating every shift by the same square, as in Sun §7. The pair \((b',0)\bmod D'\) makes every position a unit of strictly positive conditional density in Sun (8.1), since the chosen class contains the specified element. Thus all the hypotheses of that proposition hold.

We obtain primes \(p_j=N+c_jw^2\) with \(N/w^2\) arbitrarily large, above any fixed exclusion, with the indicated rays and with pairwise coprime odd parts across **all** group orders, including the two above one prime. Their ratios tend to one. Demand that the largest prime be less than twice the smallest. By Hasse each odd part is then smaller than the smallest prime for sufficiently large choices, since both group orders are divisible by four. For the contact constructions first clear the rational shifts by a common denominator \(D_0\) and take \(c_j=-D_0^2\theta_j\), just as for the original ordered packet. The primes are distinct and none divides \(D_0w\), since that would make it divide every position.

## The sextic index

At a selected prime \(p\) let \(c_i'\) be the odd parts annihilating the two reductions. Define
\[
 \alpha_i=-c_i'/\log_E([c_i']R),\qquad
 \epsilon_i=-v_p(\alpha_i)\ge1,\qquad d=\max(\epsilon_1,\epsilon_2).
\]
These logarithms are nonzero since the points are formal and nontorsion, and the \(c_i'\) are prime to \(p\). Choose an ordering \(o,r\) of the slots with \(v(2\alpha_o-\alpha_r)=-d\). Unequal valuations allow either ordering. At equal depths failure in both orders would give \(2\alpha_1=\alpha_2,\ 2\alpha_2=\alpha_1\) on their leading units, impossible for \(p>3\). The \(p\)-adic integer
\[
                         k_0=\frac{2\alpha_o}{2\alpha_o-\alpha_r}
\]
satisfies \(v(k_0)=d-\epsilon_o,\ v(k_0-1)=d-\epsilon_r\). Prescribe
\[
              k\equiv0\bmod c_o',\quad k\equiv1\bmod c_r',\quad
              k\equiv k_0\bmod p^{2d+1}.
\]
All such congruences across all the primes are compatible with the preliminary patch congruence, by oddness, pairwise coprimality and avoidance of its modulus and of the selected primes. The real patches remain available on the resulting finite-index progression. In particular there is no bound required on the initial formal depths.

For \(H=[k]R\) the formal depths of \(H\) at \(o\) and \(H-R\) at \(r\) both equal \(d\). The formal logarithm through relative order four gives
\[
          S_H(o)=\alpha_o/k+O(p^{3d}),\qquad
          S_{H-R}(r)=\alpha_r/(k-1)+O(p^{3d}) .
\]
The difference \(2\alpha_o/k-\alpha_r/(k-1)\) is integral. Its numerator over \(k(k-1)\) is \((2\alpha_o-\alpha_r)(k-k_0)\), of valuation at least \(d+1\), and the denominator has valuation at most \(d-1\). Thus \(2S_H(o)-S_{H-R}(r)\) is integral. At \(o\), \(V_r,B_r\) agree with \(S_H\) to integral precision. At \(r\), \(V_r\) agrees with \(-S_{H-R}\) to integral precision and \(B_r\) is small. This proves
\[
                       v_p(\operatorname{Tr}(V_r+B_r))\ge0
\]
in either orientation. The [quartic index](../trace40_20261212/README.md) uses the same primes with a different linear condition on the two logarithms.
