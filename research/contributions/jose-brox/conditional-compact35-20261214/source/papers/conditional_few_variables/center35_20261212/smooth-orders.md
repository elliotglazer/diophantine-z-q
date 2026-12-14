# Simultaneous smoothness of the elliptic orders

**12 December 2026.** This estimate lets one use many split primes in the [fixed-curve exclusion](split.md) without a large joint period. The set of allowed Frobenius classes there can have arbitrarily small *fixed* positive density. The estimate below holds after imposing any such finite splitting requirement. It uses no independence assumption on the elliptic orders.

## 1. Statement

Let \(\mathcal Q\) be a Chebotarev set of positive density consisting of primes \(q\equiv1\bmod4\), outside any prescribed finite set. Put
\[
                        Z=Y/(\log Y)^4 .
\]
For \(Y/2\le q\le Y\) consider the curve \(y^2=x^3-u^2x\) over \(\mathbf F_q\), allowing **all** nonzero \(u\in\mathbf F_q\). For all but
\[
                     O\big(Y\log\log Y/(\log Y)^2\big)
\]
of the primes in that interval, *every* prime factor of each of these group orders is at most Z. In fact we bound the exceptional set for all primes \(1\bmod4\), before imposing the splitting conditions.

By the prime number theorem for the fixed Chebotarev set this leaves \(L\gg_{\mathcal Q}Y/\log Y\) primes in the interval. Use both slots of the reduction of \(R_{\rm ell}\) at each prime in the application, and let M be the least common multiple of the resulting orders. By Hasse these orders are at most \(2Y\) for large Y. Thus
\[
 \log M\ \le\ \sum_{p\le Z}\log(2Y)\ \le\ Z\log(2Y)=o(L).
\]
In particular \(2^L>4M\) eventually. One can find a suitable finite list by testing actual orders and this last inequality. A computable analytic threshold for the prime number theorem is unnecessary.

## 2. Reduction to simultaneous Gaussian primes

Write \(\operatorname N\) for the Gaussian norm. As recalled in [Split primes](split.md), each order is of the form
\[
                     \operatorname N(\pi-\zeta),\qquad
         \operatorname N\pi=q,\qquad \zeta\in\{1,-1,i,-i\}.
\]
It suffices to count all the possibilities on the right, with repetitions allowed. Suppose a rational prime \(p>Z\) divides an order. Since the order is at most \(2Y\), for large Y we have \(p^2>2Y\). The prime p splits in \(\mathbf Z[i]\), and a Gaussian prime \(\beta\) of norm p divides \(\pi-\zeta\). Therefore
\[
        \pi=\zeta+\alpha\beta,\qquad
        0<d=\operatorname N\alpha\le 2(\log Y)^4,\qquad
        \operatorname N\beta\le 2Y/d .
\]
For fixed \(\alpha,\zeta\) put \(R^2=2Y/d\). We count Gaussian integers \(b\) in the disk of radius R for which both \(\operatorname N b\) and \(\operatorname N(\zeta+\alpha b)\) are rational primes exceeding Z. The variable b in this count is independent of the elliptic coefficient b.

## 3. A two-dimensional upper bound sieve

Here are details to make the uniformity in the small cofactor explicit. Set \(D=Y^{1/100}\). Use rational primes \(l\equiv1\bmod4\) with \(5\le l\le D\) and \(l\nmid d\). At such a prime the two coordinates of \(b\bmod l\) in
\(\mathbf F_l\times\mathbf F_l\) must each avoid two distinct values, zero and the corresponding entry of \(-\zeta/\alpha\). Thus the excluded fraction is
\[
                   g(l)=1-(1-2/l)^2.
\]
Extend g multiplicatively to squarefree products of the sieving primes. For such a product m the simultaneous excluded conditions occupy \(g(m)m^2\) ordinary residue classes by the Chinese remainder theorem. The count in those classes is
\[
             \pi_{\rm real} R^2g(m)+O(Rm+m^2),
\]
where \(\pi_{\rm real}\) is the area of the unit disk. This follows by counting lattice squares of side m along the boundary of the disk for each residue class.

For clarity, take weights \(\lambda_a\) on these products \(a\le D\), with \(\lambda_1=1\). Square the sum of \(\lambda_a\) over those a for which all prime factors give excluded conditions. On an integer surviving the sieve the square is one. The quadratic form multiplying the area is
\[
 \sum_{a,b}\lambda_a\lambda_b g([a,b])
  =\sum_{m\le D}\frac1{h(m)}
               \left(\sum_{a:\,m\mid a}\lambda_a g(a)\right)^2,
       \qquad h(l)=\frac{g(l)}{1-g(l)}
\]
with h extended multiplicatively. This follows from
\(1/g((a,b))=\sum_{m\mid(a,b)}1/h(m)\).
Choose the inner sums equal to \(\mu_{\rm M}(m)h(m)/J\) where
\[
                       J=\sum_{m\le D}h(m)
\]
and \(\mu_{\rm M}\) is the Möbius function. Inversion over multiples gives \(\lambda_1=1\), a main factor \(1/J\) and
\[
 |\lambda_a|\le h(a)/g(a)=\prod_{l\mid a}(1-g(l))^{-1}\le a .
\]
The bound follows by factoring h on multiples of a, and the final inequality holds at every sieving prime, including 5. The total error in the count is
\[
            O(RD^6+D^8)
\]
from at most \(D^2\) pairs, coefficients bounded by \(D^2\) and moduli at most \(D^2\). The products in this paragraph with upper cutoffs use only squarefree products of the indicated primes, including one. Since \(D<Z\), every pair of primes under consideration survives.

## 4. Lower bound on J and summation

Let \(D_0=D^\kappa\) for a sufficiently small fixed \(\kappa>0\). The unrestricted product over sieving primes up to \(D_0\) is
\[
        J_0=\prod_{l\le D_0}(1+h(l))
       \ \gg\ (\log D)^2\prod_{\substack{l\mid d\\ l\equiv1\bmod4}}
                                   (1-2/l)^2 .
\]
Indeed \(\log(1+h(l))=4/l+O(1/l^2)\) and Mertens' estimate for the progression \(1\bmod4\) gives the exponent two. Omitting factors only for divisors of d has the stated cost. In this product weight, the mean of \(\log m\) is
\[
                 \sum_{l\le D_0} g(l)\log l
                          \ \ll\ 1+\log D_0
\]
by the ordinary prime sum estimate. Choose \(\kappa\) so this is at most \(\tfrac12\log D\) for large D. At least half the weight then lies on \(m\le D\), proving \(J\ge J_0/2\).

Let \(U=2(\log Y)^4\) and
\[
               B(d)=\prod_{\substack{l\mid d\\ l\equiv1\bmod4}}
                                  (1-2/l)^{-2}.
\]
Writing \(r_2(d)\) for the number of Gaussian integers of norm d, one has
\[
               \sum_{d\le U}\frac{r_2(d) B(d)}{d}
                             \ll 1+\log U .
\]
To see this, \(r_2(d)/4\) is multiplicative by Gaussian factorization. Majorize the sum by the Euler product over primes up to U. At \(l\equiv1\bmod4\) the local factor is \(1+2/l+O(1/l^2)\), since \(r_2(l^j)/4=j+1\) and \(B(l)=1+O(1/l)\). At primes \(3\bmod4\) only the even exponents occur, with local factor \(1+O(1/l^2)\). The factor at 2 is bounded. The same progression estimate proves the claim.

The main terms for all four units and all \(\alpha\) are now
\(O(Y(1+\log U)/(\log Y)^2)\). There are \(O(U)\) choices of \(\alpha\) by the elementary disk count. The sum of the sieve errors is \(O(U(Y^{1/2}D^6+D^8))\), smaller than the claimed bound. This proves §1.
