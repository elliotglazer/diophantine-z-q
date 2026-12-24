# Smaller coefficient representation of the alternate 35-variable quartic

14 December 2026. **Same width (35), conditional on the inherited fixed-field truncated Vojta hypotheses and the arithmetic inputs of the alternate carrier.** This is an exact algebraic equivalence, not a 34-variable result. It applies to every admissible specialization, including the defining specialization supplied by the inherited argument. No defining numerical specialization has been found.

## Source and statement

Use the alternate carrier in the [pinned source](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/f744192c8497255a6a7f31808a253ae886bba063/papers/conditional_few_variables/alternate_carrier_20261213/transfer.md), with its stated arithmetic and height hypotheses, not a modified local or unscaled carrier. The original source includes the [compiler](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/f744192c8497255a6a7f31808a253ae886bba063/papers/conditional_few_variables/alternate_carrier_20261213/compile_alternate.py). Write ell for the large prime and q for the product of auxiliary primes. Both are positive integers. Put M=ell*q. Use the same shifts (1,3,7), gamma=7^10/(1+120*7^10), and field Q(rho), rho^2=2, Gamma=3(7-4rho)^2, b=12-7rho. Write c_i=i+1+1/(4i) for i in {1,3,7}, b_*=7c_1c_3/(3c_7), t_*=gamma^2/b_*.

Replace the old auxiliary a by M*a, the old D by D+M*a/2, the old L by L-M*a/2, and the old s,t by (s+t)/2,(s-t)/2, respectively. All other coordinates, especially X, stay fixed. These substitutions give an invertible rational linear map for every positive ell,q.

The transformed six field rows, before the final elementary row operations, are
- D^2-M^2*a^2/4-Gamma*E^2;
- E-lambda^2;
- f*g+lambda^2-4(1+Gamma)*lambda*Z;
- (f+g)^2+16*b^2*Z*(4Z-lambda);
- s^2+t^2+4D*L+4L^2;
- 2s*t-4D*L-M^2*a^2.

The last two are twice the sum and twice the difference of the original last two field rows after substitution. Each field row is split in the basis (1,rho). The first rational residual is M*a-X^2. The two contact rows are 4AP+Nm(D+M*a/2)-ell^2 and ell*B*N_7-(7/3)q*N_1*N_3, where N_i=iA+P/i+ell.

Set J=Tr(f-s), Kc=Tr(g-t), Mt=Tr(-rho(s+f)), N=Tr(-lambda-g). The two comparison rows are
M*q*(Mt*R-J^2)-Phi and M*q*(N*V-Kc^2)-2Phi-qX, where
Phi=q(A(B+T)+a^2)-b_*ell*q^2-t_*ell^3.
Indeed the old coefficient mu=1/M, Bzero=b_*q, Tzero=t_*ell^2/q, Czero=-mu*ell*(Bzero+Tzero). Multiplying each transformed comparison row by M*q gives exactly the new form. The other eight rows (reciprocal, matrix, terminal) are unchanged; in particular this does not use a new BB lifting assertion.

Index the 25 rational rows from zero, in the order of the accompanying checker. Before primitive normalization make the following sequential elementary operations:
r1 += (81/56)r2; r5 += r3; r7 -= 2r5; r8 -= 2r6.
All of these operations have determinant one. Clearing each row's constant denominators after specializing the parameters, dividing by its integer content, and summing the squares gives a quartic with exactly the original rational projection onto X. The coefficient of X^4 is one; the only other occurrence of X is linear in the second comparison, so the quartic is primitive and has exact degree four.

## Uniform size bounds

The union of the supports of the squares of the 25 transformed formal rows has at most 365 monomials in the 35 actual variables (ell,q are fixed coefficients). The checker counts this union exactly, dropping parameter exponents before taking Minkowski sums; specialization and primitive division cannot enlarge it. Clear constant rational denominators in the formal rows and let C be the sum of squares of their integer coefficient one-norms, counting ell,q as formal variables. Every coefficient monomial in ell,q is bounded by max(M^2,ell^3) for positive integer parameters: its exponent pair is componentwise at most (2,2) or (3,0). Consequently

    H_new <= C max(M^4,ell^6),
    C = 1220777796338994099378236082050341110905886680189516.

This is a rigorous parameter-dependent coefficient height bound, not a numerical bound for an unspecified defining prime. For comparison, after the original comparison row is multiplied by M^3, its a^2 coefficient is -1, so primitive integral normalization cannot scale that row by a factor less than one. Its constant term is b_*M^3+t_*ell^5*q, both summands positive. Thus the original square sum has H_old >= max(b_*^2 M^6,t_*^2 ell^10 q^2). In particular H_new/H_old <= max(C/b_*^2,C/t_*^2)/M^2. The new representation is strictly smaller in height at every sufficiently large admissible pair. An optional deterministic rule picks the smaller-height representation for any fixed defining pair. The uniform support cap concerns the new representation alone.

At the original nondefining fixture ell=307,q=1249 the support decreases 427 -> 362 and the largest coefficient bit length 279 -> 224. No claim that this fixture defines Z is made. The exact height and digests are recorded in receipt.json. The algebraic proof applies without any assumption about the distribution of admissible primes.

## Verification and scope

Run python -B check_compact35.py (SymPy 1.14-compatible). The checker verifies all 25 formal row identities, support bound, height constant, the original and new polynomial expansion independently by convolution and polynomial arithmetic, degree, primitivity, coordinate occurrence and the zero-input lift at three illustrative parameter pairs. It does not test the original height argument, the elliptic group or a numerical defining specialization. The original arithmetic proof and independent source review must be retained for any upstream adoption.

## OpenAI theorem interface (provisional)

The December 12 independent verification report at https://math.mit.edu/~drew/vojta/ checks openai/math commit 0a7d702ba75d (Lean 4.34.1, Mathlib d13f23b7). Its truncated_height_inequality has a fixed number field, smooth proper integral scheme, normal-crossings divisor, big line bundle, counting model, positive degree bound and epsilon; the conclusion has a proper closed exceptional locus and an additive constant. This is the intended theorem needed in the qualitative Center 35 and alternate proofs: use degree one over the fixed field, absorb its discriminant and fixed-model count differences into the constant, resolve normal crossings as necessary, and use the empty boundary for the canonical-height calls. The maximum dimension is four. No stronger relative theorem is needed for these already fixed models.

The report records eight successful checks for each of the three challenges and a lake comparator mismatch of auxiliary proof terms; other statement comparisons and kernels pass. This does not independently establish the interpretation of every challenge definition. The source-to-consumer semantic audit (counting model, heights, boundary, field and quantifier order) remains required. EffectiveVojta additionally needs a bridge from its encoded instances and solver guarantees to the enumerated geometric operations of the project's coefficient procedure. A local kernel replay was not performed here.

Therefore, at the level of intended mathematical statements, OpenAI's qualitative truncated theorem supplies the missing conjectural height input. The conditional implication to existence is immediate if the statement has that interpretation and the inherited arithmetic inputs hold. Do not yet label the result an unconditional certified record: retained Sun v5 Proposition 10.2, Bhargava–Burungale v2 Theorem 2.3, the exact generator certificate and assembled proof still need their own review. Ordinary abc alone does not supply these surface and threefold estimates. The unconditional/effective record must not be changed merely on the basis of the announcement or the coefficient fixtures.

## Next steps

Complete the theorem-definition and effective-encoding audit; independently review the retained arithmetic and geometric sources before an official upstream adoption. Seek a genuine joint comparison/terminal coordinate elimination rather than a new coefficient transformation. The 34-variable four-mark conic admits actual rational false positives under its own lifting hypotheses (research/coupled-receiver34-20261213, 22933a3447ca9ddd8a0dd1145baf57e51a069472). Neither this compression nor the OpenAI theorem resolves that rational-lifting obstruction. The 35/25/11 width records are unchanged.

## Source-bundle and theorem-interface follow-up

See the expanded [source map](SOURCE-MAP.md) and [OpenAI qualitative/effective audit](source/docs/audits/openai_vojta_interface_20261214.md). The latter supersedes the earlier provisional interface discussion, while retaining the distinction between the verified algebraic transformation, inherited theorem applications and final independent proof certification. The unresolved Sun v5 primary-source access is explicitly recorded. The request is for independent research review, not unconditional record adoption or an override.
