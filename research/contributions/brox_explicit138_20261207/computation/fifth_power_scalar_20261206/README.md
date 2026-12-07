# A fifth-power scalar pole gives quartics in 160 and 174 variables

The 160-variable family defines the rational integers for every sufficiently large fixed exponent \(N\). The 174-variable polynomial uses the explicit exponent **38**. Counts include the rational input \(x_1\). The constructions retain the parent's elliptic group, height, prime-progression and Bhargava–Burungale inputs. Their scalar height estimate uses the [quadratic-twist multiplicity argument](../../papers/contact_heights/quadratic_twist_multiplicity_20261206/proof.tex) for the same five contacts. Neither construction assumes abc, OM or WM.

The change is to test the physical pole argument \(b_s=R^5\tau^2\). It allows the trace coordinate to serve also as a coefficient in the three native conics. Integer completeness requires a new finite preparation, and soundness requires a sharper height estimate because a simple scalar prime now supplies only its square in the growth index.

## Scalar soundness at arbitrary rational zeros

Keep \(s_0=2^{20}X^2\), \(u=s_0/(1+s_0)\), \(\beta=51X^2+2504\) and the strictly positive \(R=Kr/(r-e)\) of the [reciprocal depressed scalar](../reciprocal_depressed_scalar_20261126/README.md). Here \(K=56\cdot331^{2N+1}\). The two source equations define this \(R>100\) for all rational \(X\); in particular every division by \(R\) below is guarded. The scalar field expression and trace equation are
\[
 J=Z^2/R^5+f^2/R^4,\qquad
 \tau\operatorname{Tr}(Z^2/R^5)=\operatorname{Nm}(J)
\]
over \(\mathbb Q(\sqrt2)\). At a good scalar prime or the anchor 331 write \(\mu=v_p(R)>0\), odd. The native pole at \(7R^5\tau^2/9\) excludes negative odd valuation by the elementary [native obstruction](../../papers/quartic/bb_native_quartics_20261124.tex). Since these primes are coprime to 42, \(v_p(\tau)>-5\mu/2\).

In either valuation slot, the two summands of \(J\) have respective valuations \(a_i=2v_i(Z)-5\mu\) and \(b_i=2v_i(f)-4\mu\) of opposite parity. Hence \(v_i(J)=w_i=\min(a_i,b_i)\). The reference chart and positivity at the real embeddings ensure \(f,Z,\tau\ne0\) as in [v82, Sections 2–3](../../papers/quartic/scalar_point163_179_20261120_v82.tex). Counting an unramified inert slot twice,
\[
 v_p(\tau)\le w_1+w_2-\min(a_1,a_2)\le\max(w_1,w_2).
\]
The successful slot therefore satisfies
\[
          v_i(Z)>5\mu/4,\qquad v_i(f)>3\mu/4 .
\]
Positive depth of \(f\) at 331 excludes the finite exceptional reference strata by the same unit-norm checks as in the [depressed scalar proof](../depressed_scalar_20261125/README.md). The unchanged point chart then recovers \(Z=2z(Q_2)/z(H)\) and the nonzero integer \(a=2\nu(Q_2)\). Positive depth of \(f(H)\) gives formality at the chosen slot. The good-prime formal isometry, together with translation by the zero-abscissa two-torsion point if required, gives \(v_p(a)\ge v_i(Z)>5\mu/4\), exactly the extraction in v82 with its new successful-slot threshold. Neither the exclusion of reference strata nor this formal isometry requires the former stronger depth of \(f\).

For \(X\ne0\) take \(M\) to be the scalar odd-contact radical outside the parent exceptional set augmented by \(47,331,1019,2053\). Its primes have positive odd \(v_p(R)\); \(v_{331}(R)=2N+1\) for every rational \(X\). Thus, writing \(A=|a|\),
\[
         P_N M^2\mid A,\qquad P_N=331^{L_N},
         \qquad L_N=\lfloor 5(2N+1)/4\rfloor+1 .
\]

## Recovering both integer discrepancies

The cited twist estimate gives \(h(u)<2^{237}M_S^2(1+\log M_S)\) for the original v68 exceptional set. Since \(M_S\le D M\) with \(D=47\cdot331\cdot1019\cdot2053<2^{35}\), we have
\[
 h(u)<2^{320} M^2(1+\log M)
       \le (2^{320}/P_N) A(1+\tfrac12\log A).
\]
Here \(1+\log(DM)\le(1+\log D)(1+\log M)\). Also \(h(\beta)\le h(u)+30\) and \(h(R)\le3h(u)+\log K+50\) by the [depressed scalar height calculation](../depressed_scalar_20261125/README.md).

For the two-contact route use \(B_0=\max(1,A,|n|,|b|,|t|)\), where \(n,b,t\) are the other labels of the parent. As \(N\) grows, \(A\ge P_N\to\infty\), \(h(R)=o(B_0^2)\) and \(h(\beta)=o(A\log A)\), uniformly in every rational zero. The aggregate-height inequality and the ordinary comparison divisibility \(M_j^3\mid a\Delta\), for the unchanged integer Lucas discrepancy \(\Delta\ne0\), give \(B_0^2/2\le C B_0^{35/18}\) after absorbing the scalar height and constant terms. This is the [two-contact height calculation](../harmonic_scalar_20261125/README.md), which uses \(|a\Delta|\le14B_0^5\). It contradicts \(B_0\ge P_N\) for all sufficiently large \(N\). For \(\Delta=0\) the original Lucas descent gives \(\log B_0\ge(A-6)\log(A-3)\). If the ordinary input error \(J_X=|\operatorname{num}(\beta-n)|\) is nonzero, the retained two-contact argument gives \(\log B_0\le (7/5)h(\beta)+O(1)\), contradicting that lower bound. Therefore \(\beta=n\in\tfrac12\mathbb Z\). The reduced denominator of \(X\) has square dividing the squarefree integer 102, which proves integrality. The case \(X=0\) already has integer input.

For the three-contact route choose \(N=38\). Then \(L_N=97\), \(P_N>2^{810}\), and \(K<2^{710}\). Since \(A\ge P_N\), the displayed height bounds give both \(h(\beta)<A\log A/1000\) and \(h(R)<A\log A/1000\). In particular \(360h(R)+2500<B_0^2/2\) by \(\log A\le A\). The effective weighted trace estimate now gives \(B_0^2/2<40\sum_{j=0}^2 h(t_j)\). The explicit [projective-contact calculation, Section 2](../projective_contacts_20261126/README.md) uses this inequality, \(B_0\ge 2^{810}\), and the unchanged ordinary discrepancy divisibility to rule out \(\Delta\ne0\). For nonzero \(J_X\) the coarse contact bound gives
\[
 \log B_0 < \frac{23}{22}\log(960\cdot529\cdot2^{304})
                 +\frac{12}{11}h(\beta)
          <240+\frac{12}{11}h(\beta)
\]
by the [effective input-error calculation](../weighted_explicit178_20261124/README.md). For \(A\ge2^{810}\) this is less than \(A\log A/4\), whereas \((A-6)\log(A-3)\ge A\log A/4\). This proves soundness at the stated numerical exponent.

## Integer completeness

Fix an integer input, including zero, and the parent's value of \(R\). Before choosing any ordinary comparison primes, prepare every prime where \(v_p(R)\) is odd, the fixed primes \(2,3,7,17\), and the parent's other finite places. Odd denominator valuations of \(R\) must also be treated. At each prepared prime [v82, Section 7](../../papers/quartic/scalar_point163_179_20261120_v82.tex) gives the precise local formula
\[
             v_p(\tau)=2t_p-5v_p(R)-v_p(2).
\]
Choose the lower bound on the integer depth \(t_p\) to ensure \(5v_p(R)+2v_p(\tau)\ge0\), strengthened to at least 4 at 2 and 2 at 3. These finite lower bounds depend only on the already fixed \(R\). Choosing the reference first sufficiently deep makes the permitted upper endpoint for \(t_p\) arbitrarily large at both slots. The parent's exact-depth congruences, CRT and real recurrence therefore apply in their original order. Outside the prepared set the valuation of \(R^5\tau^2\) is even. The original dyadic calculation gives \(v_2(R)=12\) and square odd unit for integer inputs. Thus \(7R^5\tau^2/9\) has square reduced denominator, dyadic squareclass seven and dyadic depth at least four. For the real condition the original neighborhoods give
\[
 0<R^5\tau^2\le (R+9)^4/(4R^5)<1
\]
since \(R>100\). Bhargava–Burungale v2, via the [prepared native realization](../../papers/quartic/bb_native_quartics_20261124.tex), supplies the rational conic witnesses. The scalar root is fixed before the later Lucas roots and comparison primes. No ordinary comparison condition is altered.

## Complete quartic chart and finite reproduction

In the old coordinate numbering let \(\sigma=1/\tau\), \(\widehat\tau=R^4\tau=x_{86}\) and \(B=b_s/\tau\). The old scalar input and inverse equations become \(B\sigma=R^5\), \(\widehat\tau\sigma=R^4\). Thus \(B/R=\widehat\tau\). Divide all the old native coordinates \(x_{11},x_{12},x_{13},x_{14},x_{79},x_{81},x_{82},x_{83}\) by \(R\) to obtain the new coordinates. The five conic and square-register rows are homogeneous of degree two in these coordinates together with \(x_{80}=B\). After dividing each row by \(R^2\), replace \(x_{80}\) by \(x_{86}\), delete the scalar input row, and replace the inverse row by \(x'_{79}x_{86}=x_{87}x_{88}=R^3\). All remaining indices above 80 decrease by one. These are the only occurrences of the rescaled registers. Multiplication by the nonzero \(R\) reconstructs all physical source witnesses in the reverse direction. The complete systems consist of ordinary quadrics over the rational numbers; their sums of squares are integer polynomials with the same zero projections.

The source ordinary gate is the [homogeneous-gate snapshot, Section 2](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/a90471a146aabf305f6e538fd239bbad6ecac264/computation/homogeneous_gate_20261127/README.md), applied to the integrated projective-contact tables. The six replacement rows per table are stored in `mixed_rows.json` and reconstructed field component by field component in the independent checker.

| Variables | Exponent | Quadratic rows | Quartic monomials | Largest coefficient, bits | Expanded bytes |
|---:|---|---:|---:|---:|---:|
| 160 | 21, algebraic fixture | 134 | 2,809 | 802 | 64,623 |
| 174 | 38, specified defining member | 146 | 3,159 | 1,371 | 74,561 |

Run `python3 computation/fifth_power_scalar_20261206/build.py` and `python3 computation/fifth_power_scalar_20261206/check.py`. The first reconstructs both complete tables and decimal polynomials. The second independently reconstructs the mixed field equations and scalar coordinate maps, expands all ordered pairs of terms in every squared residual, parses each ASCII polynomial and checks the equality of every coefficient. Both polynomials are primitive of exact degree four, since the coefficient of \(x_1^4\) is one. The two-contact numerical fixture does not give an effective defining threshold.
