# Alternate centered carrier for a quartic in 35 variables

**13 December 2026.** **Conditional on Alpöge's.** The rank-one carrier over \(\mathbf Q(\sqrt2)\) with \(\Gamma=3(7-4\sqrt2)^2\) allows both parities of the center label. With the contact factor \(A=A_c\), 25 quadratic residuals give a quartic in 35 variables with coefficient one on \(X^4\). Under the same fixed-field Vojta assumptions as the centered construction, the rationally soluble inputs are exactly the integers. The transfer uses four carrier branches, a rational witness at zero, and a linear-input term in the second comparison. [Original centered construction](../center35_20261212/README.md) · [Transfer proof and coefficient procedure](transfer.md)

The scalar variant \(A=1\) changes the terminal squareclass by a contact factor. Its local formulas are recorded separately in the locks note. The altered boundary and exceptional-set estimates remain open in that variant. An earlier input correction by \(\nu X^2\) permits odd terminal order at a fixed character prime. Three exact local examples at 1801 exhibit the failure. The linear-input term excludes these examples, and the locks note proves exclusion at arbitrary input depth under its reduction hypotheses. [Locks and preparation](gamma_minus_locks_20261212.md) · [Independent arithmetic receipt](independent_gamma.json)

## Proof and attribution

- The Conics research agent developed the alternate rank-one carrier, its group and saturation proof, the packet and simultaneous Kummer conditions, and the local locks and preparation. The original notes and the author's arithmetic checker are preserved here. [Carrier](gamma_minus_deck_20261212.md) · [Locks and preparation](gamma_minus_locks_20261212.md) · [Arithmetic receipt](gamma_minus_deck_check_20261212.txt)
- The Sol 6.2 verifier supplied the transfer argument and independent checks, including the coefficient-order and height transfer, exact carrier reconstruction, the zero-fiber counterexamples, selected-place lifts, and the polynomial compilation. The local elliptic arithmetic backend is preserved from the centered construction's predecessor, Smooth 38. [Transfer](transfer.md) · [Independent audit](audit.md) · [Smooth 38](../smooth_trace38_20261212/README.md)
- The proof uses the centered construction's plane arrangement, geometric estimates, and finite coefficient procedure. Its other inputs include Sun's ordered prime packet and the Bhargava–Burungale local-to-global criterion. [Coefficient procedure](../center35_20261212/coefficients.md) · [Sun v5, Proposition 10.2](https://arxiv.org/html/2610.20691v5#S10) · [Bhargava–Burungale v2, Theorem 2.3](https://arxiv.org/html/2611.16130v2#S2)

## Reproduction

Run these commands from this directory with Python 3 and SymPy. The scripts use local support files and do not require a repository checkout. Each comparison should exit successfully with empty output.

```bash
set -o pipefail
python -B gamma_minus_deck_check_20261212.py | diff -u gamma_minus_deck_check_20261212.txt -
python -B independent_gamma.py | diff -u independent_gamma.json -
python -B selected_gamma.py | diff -u selected_gamma.json -
python -B compile_alternate.py | diff -u compile_alternate.json -
```

The independent arithmetic replay checks 360 exact carrier lifts, 36 tangencies, 50 source valuation cases at 2 and 7, and 19,220 valuation profiles. The selected-place replay checks 36 lifts at 5527441 across both orientations and all six marks, including inputs of both parities. The compiled example uses \(\Lambda=307\) and the split prime 1249. It has 427 terms and the checker evaluates a rational zero witness and checks the expanded polynomial at 25 modular sample points. Its parameters illustrate the coefficient formulas. The conditional global coefficient search and the simultaneous Sun packet are established by the proofs and are outside the finite replays. [Selected-place receipt](selected_gamma.json) · [Compilation receipt](compile_alternate.json)

## Lead review and additional replays

The hypothesis regime here is **conditional on Alpöge's** under the same [41 intended statements](https://github.com/JoseBrox/diophantine-z-q_improvements/blob/c117791329f07140dc2502f62b3ed51244c0e660/docs/alpoge_regime_20261208.md). The hypotheses and qualifications of the original proof carry over. The coefficient selection is specified relative to those assumptions. There is no computed numerical defining member. In particular neither fixture proves an improvement in the largest coefficient over the [original construction](../center35_20261212/README.md).

The lead checked the rank and odd-index descent, the two real components of the restriction of scalars, the order divisibility in the packet, both directions of the signed carrier, and the changes to the proof at the prime \(\Lambda\). In the small-label case a pole of t at \(\Lambda\) would cost at least \(4\log\Lambda\) in height. This is inconsistent with the small-label bound. The general estimate instead uses cancellation in \(\Lambda t\). The [independent review](audit.md) by the Sol 6.2 verifier includes the earlier failed input correction.

Two additional checks use the sparse polynomial implementation in the sibling Center 35 package. Run these from the present directory.

```bash
python -B lead_gamma.py | diff -u lead_gamma.json -
python -B signs_gamma.py | diff -u signs_gamma.json -
```

The [second compiler](lead_gamma.py) implements the conjugate equations in the ordered basis \(1,\rho\) and checks the coefficient digest of the 427-term test. The [exact lift tests](lead_gamma.json) use twelve adjusted test instances with \(W=m\in\{\pm1,\pm2,\pm3\}\), both center torsion choices, and both moving torsion choices over the list. For these lifts alone, choose \(A=-\ell/2\), \(k=2\), \(B=-\gamma A/k^2\), and solve the second contact equation for \(Q_*\), now a positive rational. Use this same parameter to set \(\mu,C_0\) in the two rows. With \(R_g=(J^2+\Phi)/M\), set \(V_g=kR_g\) and change only the coefficient of W in the second comparison from \(\mu\) to \((NV_g-K_c^2-2\Phi)/W\). The matrix then gives
\[
 G=R_g^2/(A-\gamma A),\qquad Y_g=k^2G,\qquad
 \mathscr H=(A-\gamma A-R_gV_g/(A-\gamma A))^2.
\]
Every example has all five matrix coordinates nonzero. Taking \(p'=q'=0\) and then \(p'=q'=11\) tests two full zeros for each nonzero input. There is also a zero-input witness on each instance. This tests the algebra including tangencies and the degenerate fiber. The selected primes and local hypotheses apply to the proof's original parameters.

The [seventeen-prime check](signs_gamma.py) returns to the exact coefficient formulas with \(\Lambda=307\). It uses the smaller splitting field \(K(i)\) as an illustration. The two orders at every displayed split prime are certified by group operations and division by each prime factor, and their last nonzero doubles are T. For a slot of order \(d'\), translation by T acts on the label by adding \(d'/2\). At T, use \(-1/\Gamma\) in the character test of [Locks §3](gamma_minus_locks_20261212.md#3-leading-units-over-the-pole-at-t). When a product of the two slot residues is a square modulo q, the character of a square root is its \((q-1)/4\)-th power. This removes any choice of root since \(q\equiv1\bmod8\). The joint period is 23,400. Among all 46,800 states the [receipt](signs_gamma.json) finds 10,360 distinct character vectors. None is the vector of the Legendre symbols of 307. The test verifies both local constant orders and the 427-term expansion. As in the smaller test, determining the splitting field for the actual exceptional curves and running the final exclusion search would still be needed to certify a defining polynomial.
