# Quartics in 159 variables and a specified member in 173

The rational zero projection of the 159-variable quartic is exactly the integers for all sufficiently large fixed exponents \(N\). The 173-variable quartic has the same projection at **\(N=71\)**. The count includes the rational input \(X=x_1\). Both constructions use the [linear conductor bound on a quadratic specialization](../../papers/contact_heights/split_contact_specialization_20261206/README.md) and the original projective-contact arithmetic inputs. The 173-member uses the quantitative version of that height bound. The parent dependencies include the elliptic carrier, the aggregate height and simultaneous prime results, and Bhargava–Burungale v2 for native-pole realization. Neither route introduces abc, OM or WM.

## Scalar with three split contacts

Put
\[
 y=2401+5145\cdot2^{20}X^2,\quad r=y(y-1)(32y+343),\quad
 e=45441143/13824,\quad K=7\cdot193^{2N+1},\quad R=Kr/(r-e).
\]
Keep the actual input comparison \(\beta=51X^2+2504\), all ordinary contact positions and the ordinary comparison equations. Since \(y\ge2401\), \(r>e>0\); thus \(R>K>100\) for every rational input. For nonzero \(X\), \(y\) lies off all five branch points. At a prime of its contact radical outside \(S=\{2,3,5,7,11,13,17,37,41,2399\}\), the contacts at infinity and 2401 have even order. Thus the prime meets precisely one of the three factors of \(r\), with positive odd depth. Outside the additional primes \(193,311,359\), \(e\) is a unit, \(r-e\) is a unit, and \(v_p(R)=v_p(r)>0\) is odd. Indeed \(45441143=11\cdot37\cdot311\cdot359\) and \(13824=2^9 3^3\). Denote by \(M\) the contact radical outside this enlarged set.

For 193-integral \(X\), none of the 193 residues makes \(r=0\) or \(r=e\pmod {193}\), as verified by the exact checker. For nonintegral \(X\), \(v_{193}(y)=2v_{193}(X)<0\) and the leading cubic gives equal negative valuations of \(r,r-e\). Hence \(v_{193}(R)=2N+1\) for every rational \(X\).

The new scalar still uses only two quadratic rows. With \(W=96y+311\), \(T=x_{76}\), they are
\[
 WT=1,\qquad (W-388947T)(R-K)-90882286K T^2=0.
\]
Indeed \(27648r=W^3-388947W+90882286\) and \(27648e=90882286\). Since \(W>0\), multiplying the second row by \(W^2\) gives \((r-e)(R-K)=eK\), proving equivalence for every rational input. The field and scalar-point expressions retain the meanings in the [fifth-power proof](../fifth_power_scalar_20261206/README.md).

## Seventh-power native pole and extraction

Use \(b_s=R^7\tau^2\) and the native test at \(7b_s/9\). If \(\mu=v_p(R)>0\) is odd at a consumed prime or the anchor, the obstruction to a negative odd valuation gives \(v_p(\tau)>-7\mu/2\). For
\[
 J=Z^2/R^5+f^2/R^4,\qquad
 \tau\operatorname{Tr}(Z^2/R^5)=\operatorname{Nm}(J)
\]
the two summands have opposite valuation parity at each slot. The norm and trace comparison in the [fifth-power proof](../fifth_power_scalar_20261206/README.md) yields a common slot where
\[
                    v_i(Z)>3\mu/4,\qquad v_i(f)>\mu/4.
\]
At 193 all four fixed nonzero norm exclusions \(41^2/64,17^2/64,63^2/64,7\) are units. Thus the positive depths exclude the reference strata before the scalar point is recovered. The same finite-point recovery, local formality and formal isometry of [v82](../../papers/quartic/scalar_point163_179_20261120_v82.tex) now give the nonzero integer \(a=2\nu(Q_2)\) with \(v_p(a)\ge v_i(Z)>3\mu/4\). In particular, for \(A=|a|\),
\[
 P_N M\mid A,\qquad P_N=193^{L_N},\qquad
 L_N=\lfloor 3(2N+1)/4\rfloor+1 .
\]
This weaker first power of \(M\) is sufficient precisely because the specialized height bound is linear in its radical.

On this specialization the quantitative form of the cited height theorem gives \(h(y)<2^{237}M_S(y)(1+\log M_S(y))\). With \(D=193\cdot311\cdot359<2^{25}\), one has \(M_S(y)\le D M\) and hence
\[
 h(y)<2^{270}M(1+\log M)
      \le (2^{270}/P_N) A(1+\log A).
\]
The identity \(\beta=2504+17(y-2401)/(1715\cdot2^{20})\) gives \(h(\beta)\le h(y)+30\) by its coefficient row sums. Likewise \(h(R)\le3h(y)+\log K+18\) from the homogenized integer cubics \(13824r,13824r-45441143\). For instance their coefficient one-norms are at most \(13824(32+311+343)+45441143<\exp(18)\).

As \(N\to\infty\), \(A\ge P_N\to\infty\) uniformly. Consequently \(h(\beta)=o(A\log A)\) and \(h(R)=o(B_0^2)\), with \(B_0\) the maximum absolute label or one. All ordinary comparisons are physically the same as in the 160-variable family. Its unchanged divisibility \(M_j^3\mid a\Delta\) and \(|a\Delta|\le14B_0^5\) give the same contradiction \(B_0^2/2\le C B_0^{35/18}\) if the integer Lucas residual \(\Delta\ne0\). Then \(\Delta=0\) implies \(\log B_0\ge(A-6)\log(A-3)\). If the input error is nonzero the ordinary height bound gives \(\log B_0\le(7/5)h(\beta)+O(1)\), again impossible for sufficiently large fixed \(N\). Thus \(\beta\) is half-integral and \(X\) is integral by squarefreeness of 102. Soundness at \(X=0\) is immediate.

For the specified route take \(N=71\), so \(L_N=108\), \(P_N>2^{810}\), and \(K<2^{1150}\). The displayed inequalities give \(h(\beta),h(R)<A\log(A)/1000\). Therefore \(360h(R)+2500<B_0^2/2\), and the explicit ordinary [810-bit endpoint](../projective_contacts_20261126/README.md) excludes \(\Delta\ne0\). If the input error were nonzero the [specified-route estimate](../weighted_explicit178_20261124/README.md) would give \(\log B_0<240+(12/11)h(\beta)< A\log A/4\), contradicting the same Lucas lower bound. No choice of exponent based on the rational input is made.

## Ordered completeness, including zero

For integer \(X\), \(y\equiv2401\pmod{2^{20}}\). Direct reduction gives \(v_2(r)=5\), \(r/2^5\equiv5\pmod8\) and \(2^9(r-e)\equiv3\pmod8\). Hence \(r/(r-e)\) has depth 14 and unit 7 modulo 8. The odd multiplier \(K\equiv7\pmod8\) makes \(R\) a dyadic square of depth 14.

After fixing \(R\), prepare all primes of odd valuation of \(R\), including denominator primes, and the parent's fixed places. The original exact-depth relation \(v_p(\tau)=2t_p-5v_p(R)-v_p(2)\) allows the lower bounds on \(t_p\) to force \(7v_p(R)+2v_p(\tau)\ge0\), raised to 4 at 2 and 2 at 3. The reference is chosen sufficiently deep before the choice of these compatible exact depths. At other primes \(v_p(b_s)\) is even. Thus \(7b_s/9\) has square reduced denominator, class 7 in \(\mathbb Q_2^\times/\mathbb Q_2^{\times2}\), and dyadic depth at least four.

For the real condition, the bound \(|f(H)|\le1\) alone would be insufficient. On the connected real orbit torus choose \(H_*\) sufficiently close to the identity, nonzero in both embeddings, with \(|f(H_*)|<R^{-1/2}\), and set \(Q_*=H_*\) as in v82. Since the scalar ratio at the target pair is 2, open neighborhoods give \(1\le|Z|\le3\) and \(|f(H)|\le R^{-1/2}\) at both real embeddings. The finite-index recurrence still supplies these returns together with the finite preparation. Consequently \(0<J^{(i)}\le10/R^5\) and \(\operatorname{Tr}(Z^2/R^5)\ge2/R^5\). It follows that \(0<\tau\le50/R^5\) and \(0<b_s\le2500/R^3<1\). Bhargava–Burungale's prepared realization therefore supplies all scalar conic coordinates. The remaining roots, primes, ordinary poles and chart guards are prepared in the parent's order. The old required real shift separation holds because \(R>100\) and the comparison input \(\beta\) is unchanged. This constructs rational witnesses for every integer.

## Removal of two old coordinates and exact verification

Use the original 161/175 numbering before any deletion in this description. The scalar inverse is \(\sigma=1/\tau\), \(\widehat\tau=R^4\tau=x_{86}\), \(x_{87}=R^2\) and \(x_{88}=R\). With \(B=b_s/\tau\) the key identity is now \(B/R^3=\widehat\tau\). Divide \(x_{11},x_{12},x_{13},x_{14},x_{79},x_{81},x_{82},x_{83}\) by \(R^3\). The five homogeneous native equations then use \(x_{86}\) in place of the deleted \(x_{80}=B\). The inverse row becomes \(x'_{79}x_{86}=R\).

Delete also \(x_{87}\) and its square row. On the two-contact route divide the old \(x_5,x_6,x_{10},x_{109},x_{110}\) by \(R\). On the three-contact route divide \(x_3,x_5,x_6,x_7,x_9,x_{67},x_{75}\) by \(R^2\), \(x_4,x_8,x_{10},x_{66},x_{74}\) by \(R\), and \(x_{65},x_{73}\) by \(R^4\). All other variables are retained and densely renumbered. The full row-by-row checks divide the affected rows by their common power of \(R\) and verify that every term has total degree at most two. For every rational input \(R>0\), so multiplication by the recorded powers recovers all old physical coordinates, including tangent and zero-ordinate branches. Only the scalar source and pole argument are changed arithmetically.

| Variables | Exponent | Quadratic rows | Quartic monomials | Largest coefficient, bits | Expanded bytes |
|---:|---|---:|---:|---:|---:|
| 159 | 21, algebraic fixture | 133 | 2,799 | 737 | 63,984 |
| 173 | 71, specified defining member | 145 | 3,154 | 2,255 | 77,704 |

The defining polynomial in each case is the sum of squares of the complete stored rows. The input fourth-power coefficient is one. Run `python3 -B computation/seventh_power_scalar_20261206/build.py` and `python3 -B computation/seventh_power_scalar_20261206/check.py`. The first reconstructs the full integer systems, sizes and expansions. The second starts with the earlier 161/175 projective tables, independently reconstitutes the mixed ordinary gate, checks the identities for the entire parameter family on the guarded Laurent chart, verifies the new cubic and local calculations, and parses and checks every coefficient of both expanded polynomials. The 159-variable fixture is not certified to be at a sufficient exponent.
