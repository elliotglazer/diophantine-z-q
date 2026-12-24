# Transfer for the contact factor \(A=A_c\)

**13 December 2026.** This note uses the same fixed-field Vojta assumptions and algebraic operations as the [centered proof](../center35_20261212/README.md) and its [coefficient procedure](../center35_20261212/coefficients.md). The elliptic group, packet, local character locks, and selected-place preparation are proved in the [alternate carrier](gamma_minus_deck_20261212.md) and [locks and preparation](gamma_minus_locks_20261212.md). We set the first matrix factor equal to the contact coordinate, \(A=A_c\), throughout. The scalar choice \(A=1\) uses a different determinant divisor and is outside this transfer.

## 1. Literal rows and the degenerate fiber

Put \(K=\mathbf Q(\rho)\), \(\rho^2=2\), \(d=7-4\rho\), \(\Gamma=3d^2\), \(\theta=-1\), \(b=12-7\rho\), \(W=X\), \(a=W^2\). The field pairs \(D,E_c,\lambda,f,g,Z,s,t,L\) use the six field rows
\[
\begin{aligned}
 D(D-a)&=\Gamma E_c^2,& E_c&=\lambda^2,\\
 fg&=-\lambda^2-4(\theta+\Gamma/\theta)\lambda Z,
 & (f+g)^2&=16b^2 Z(\lambda+4\theta Z),\\
 \theta s^2&=L(L+a),&\theta t^2&=L(L+2D)+aD.
\end{aligned}
\]
Use \(Q=\operatorname{Nm}D\), positive parameters \(\ell,\kappa_B\) and shifts \((\alpha_1,\alpha_2,\alpha_3)=(1,3,7)\). The contact rows are
\[
 A P=(\ell^2-Q)/4,\qquad
 B N_3=\kappa_B N_1N_2,\qquad
 N_i=\alpha_i A+P/\alpha_i+\ell.
\]
Write \(u_m=s+t,\ v_m=s-t\) and use the linear expressions
\[
 J=\operatorname{Tr}(\theta(u_m-f)),\quad
 M=\operatorname{Tr}(\rho\theta(u_m+f)),\quad
 K_c=\operatorname{Tr}(\theta(v_m-g)),\quad
 N=\operatorname{Tr}(\theta(g+\lambda)).
\]
To distinguish the proof parameter used later from the moving coordinate, all unadorned \(u\) below refer to the proof parameter. With \(S_0=\gamma A\) the matrix and comparison rows are
\[
 \begin{aligned}
 B T_g&=S_0^2,& A G+B Y_g&=R_g^2,&T_g G+A Y_g&=V_g^2,\\
 M R_g&=J^2+\Phi,&N V_g&=K_c^2+2\Phi+\mu W,\qquad
 \Phi=\mu A(B+T_g)+\mu^3a^2+C_0 .
 \end{aligned}
\]
The seven terminal slots and five rows are those in [the published polynomial](../center35_20261212/README.md#1-polynomial), with \(\mathscr H=(A-S_0)^2-2R_gV_g+G Y_g\). The coordinate and row counts are \(20+3+5+7=35\) and \(13+2+5+5=25\). All literal residuals have degree at most two. To compile the integer polynomial, multiply each rational residual separately by its least positive denominator, divide by its positive content and sum the resulting squares. A rational zero therefore enforces all the rows and conversely. The row \(a-X^2\) is primitive with coefficient \(-1\) on \(X^2\); the only other occurrence of \(X\) is the linear summand \(\mu W\). Thus the primitive integer square sum has degree four and coefficient one on \(X^4\).

If \(W=0\), nonsquareness of \(\Gamma\) in \(K\) gives \(D=\lambda=E_c=0\). Conversely, if \(\lambda=0\), then \(D=0\) or \(D=a\). The reference equations have \(fg=0\) and \((f+g)^2=64b^2\theta Z^2\); since \(\theta=-1\) is nonsquare, \(f=g=Z=0\). The second moving equation gives either \(\theta t^2=L^2\) or \(\theta t^2=(L+a)^2\); the first then gives \(s=0\) as well. Hence \(M,N,J,K_c\) vanish, and the two comparisons force \(\Phi=0\) and \(\mu W=0\). Every such tuple has input zero. The rational zero witness in [Locks §5](gamma_minus_locks_20261212.md#5-coefficients-and-a-single-zero-contact) takes \(A_0=\ell,\ P_0=\ell/4\) and
\[
 B_0=\kappa_B\ell\,c_1c_2/c_3,\quad
 c_i=\alpha_i+1+1/(4\alpha_i),\quad
 T_{g,0}=\gamma^2 A_0^2/B_0,\quad C_0=-\mu A_0(B_0+T_{g,0}).
\]
Its four outputs \(R_g,V_g,G,Y_g\) are zero. The terminal square is \((1-\gamma)^2 A_0^2\), with \(P',Q',p',q'=0\) and \(K',U',V'=(1-\gamma)A_0\).

This fiber is the reason for the linear-input correction. In the superseded variant, modifying only the constant in \(\Phi\) and adding \(\nu a\) in the second row leaves nonzero local solutions with odd determinant order. At a regular zero contact of odd \(v_q(AB)\), keep \(A=A_0\) and fix a nondegenerate center and fixed labels while \(W\to0\) in \(\mathbf Q_q\). The two scales are \(O(W)\) and \(O(W^2)\); \(D=O(W^2)\), \(Q=O(W^4)\). The tuned \(\Phi\) is \(O(W^4)\). For generic labels \(M,N\) have nonzero linear terms in \(W\), and both comparison outputs are \(O(W)\). The determinant order persists, while the terminal value approaches the nonzero square at zero and is locally square for sufficiently small \(W\). The [explicit replay](independent_gamma.json) at 1801 shows this despite orders divisible by four in both slots. It also checks that the present linear-input gate excludes those examples.

## 2. Source branches and all-depth parity

From now on \(W\lambda\ne0\). Set
\[
 C=(D/\lambda^2,DW/\lambda^3)=[m]R+\tau,\qquad
 R=(-1,-b),\qquad \tau\in\{O,T\},\quad m\ne0.
\]
The [carrier calculation](gamma_minus_deck_20261212.md#5-the-moving-signs) gives \(U-V_{\rm mov}=\phi C=[m]R_1\) and equal moving torsion labels. Each slot comparison uses the same sign \(\sigma\), as in the published comparison. Put \(n=\sigma m\) and replace \(C\) by its negative when needed. The abscissa and \(Q\) are unchanged. In fact the rational function value \(t(C)\) from [Deck §6](gamma_minus_deck_20261212.md#6-the-four-source-functions) is unchanged by replacing \(C\) by its negative: the slope changes sign, and the chosen square root of the free abscissa can change only by sign, both of norm one. The primary divisor is also invariant under the sign of \(F\).

Work on each of the four branches indexed by \(e=n\bmod2\) and \(\tau\). Its proof point is \(a_n=[(n-e)/2]R_1\) on \(\mathcal A=\operatorname{Res}_{K/\mathbf Q} E_1\). On that branch \(t\) is the fixed rational function of the deck note. With \(Z_i,P_i\) the reduced zero and pole directions it satisfies
\[
 (t)=Z_1+Z_2-2P_1-2P_2,\qquad
 E_1\ni H_c\longmapsto C=\psi H_c+[e]R+\tau
\]
on the geometric factors. Each \(Z_i\) has four parallel fibers and each \(P_i\) two. The two directions are exchanged by conjugacy, have self-intersection zero, and intersect one another positively. On each branch the orbit is geometrically dense by simplicity over \(\mathbf Q\) and Mordell–Lang, and \(n^2\) is comparable to \(1+h_Z(a_n)\). The new plane point and all contact forms remain
\[
 [x:F:1]=[A/\ell:W^2/(\ell t):1],\qquad
 D_{i,\pm}=1+2\alpha_i x\pm F .
\]
They satisfy \(Q=W^4/t^2\) and
\[
 4\alpha_i A N_i=(2\alpha_i A+\ell)^2-Q .
\]
At the inert \(\Lambda\) of [Locks §4](gamma_minus_locks_20261212.md#4-a-chebotarev-choice-of-the-large-inert-prime), \(v_\Lambda t\) is even and is either zero or at most \(-4\). Thus \(v_\Lambda F\) is odd when \(\ell=\Lambda\). In particular \(F=\pm1\) and the collision values \(F=\pm(\alpha_i-\alpha_j)/(\alpha_i+\alpha_j)\) are excluded, since those constants are units. Consequently \(AP\ne0\), all six contact roots are distinct and nonzero, \(B\ne0\) by the matrix, and the contact equations exclude a single vanishing \(N_i\). This verifies that no primary form can vanish identically at a surviving tuple.

At every good prime where this parity is used,
\[
 v_p(AB)\equiv v_p(\chi)+\sum_{i,\pm}v_p(D_{i,\pm})\pmod2,\qquad
 \chi=\kappa_B\alpha_1\alpha_2/\alpha_3 .
\]
This follows by multiplying the three contact identities and eliminating \(N_3\) modulo squares. Changing to a primitive integral plane frame changes the total by a multiple of six. In particular it holds at poles, at a multiple contact, and at intersections of the primary lines. At each split auxiliary prime and at \(\Lambda\), [Locks §1](gamma_minus_locks_20261212.md#1-the-hypotheses-on-an-auxiliary-prime) forces \(v_q(AB)\) even at arbitrary depths, using that the last order-two double of the reduced generator is \(T\) in each slot. The prescribed odd \(v_q\chi\) forces the primary sum odd in every case. The split source order is even, even when a slot approaches \(T\); its leading character then depends only on \(n\bmod M\) and \(\tau\), as proved in [Locks §3](gamma_minus_locks_20261212.md#3-leading-units-over-the-pole-at-t).

Here are the order inequalities for the parity lock. In this paragraph set \(s_q=v_q(A)\), \(e_q=v_q(B)-s_q\), \(w_q=v_q(W)\), \(h_q=\min(w_q,2w_q)\), and \(L_q=s_q-|e_q|/4\). The raw odd reference and moving points are nonformal, since the reduced generator has even order. The center can approach \(O\) or \(T\); neither is a zero of its slope. Consequently \(v_q(\lambda)\ge w_q\), and all four comparisons \(J,K_c,M,N\) have order at least \(h_q\) at either split or inert q. Assume for contradiction that \(e_q\) is odd. If \(r=v_q(R_g)\), \(v=v_q(V_g)\), inverse matrix substitution gives
\[
 v_q(GY_g)=\min(4r-e_q,4v+e_q)+2s_q-2v_q(A^2-S_0^2).
\]
For at least one nonzero output, this integer is odd. If \(m_0=\min(r-s_q-e_q/4,v-s_q+e_q/4)<0\), it is also strictly below both \(2s_q\) and \(r+v\). This contradicts the terminal requirement that \(\mathscr H\) have even or infinite order. The value \(m_0=0\) is impossible for odd \(e_q\). Hence \(r,v>L_q\), including the case of two zero outputs, and both comparison left sides have order \(>h_q+L_q\).

At these primes \(v_q(\mu)=-1\) and \(v_q(C_0)\ge-2\). The contact summand has exact even order \(t_q=2s_q-|e_q|-1<2L_q\). For \(w_q<0\), the order of \(\mu^3a^2\) is \(2h_q-3\le-7\), an odd integer. The first comparison right side therefore has order \(\min(t_q,2h_q-3)<h_q+L_q\). For \(w_q\ge0\) and \(L_q\le-1\), the contact term is uniquely lowest, since \(t_q\le-4\), again below \(h_q+L_q\). Finally, for \(w_q\ge0\) and \(L_q>-1\), subtract twice the first comparison from the second. The summand \(\mu W\) then has order \(w_q-1<\min(2h_q,h_q+L_q)\), strictly below both squares. These contradictions require no lower bound for \(w_q\) or upper bound for \(v_q(\lambda)\), and no division by a comparison row. They also allow zero comparison denominators.

## 3. Ordinary comparisons

Here take a good odd prime away from all fixed coefficient supports, the fixed primes at which \([2]R\) is formal, and \(\Lambda\). In particular \(\ell,\chi,\gamma,\mu,2\) are units. Assume the carrier avoids the two zero and pole divisors in both slots, the primary sum is odd, and the plane reduction is outside \([0:\pm1:1]\). Write \(w_p=v_p(W)\) and \(b_p=1\) when \(w_p\ge0\), \(b_p=W^2\) otherwise. Then \(v_p(F)=2w_p\) since \(t\) is a unit. The least order of \(1,2\alpha_i x,F\) cannot be attained just once, since otherwise all six primary forms have equal order. If \(v_p(F)<0\) this gives \(v_p(x)=v_p(F)\); if \(v_p(F)>0\) it gives \(v_p(x)=0\). If \(F\) is a unit and \(v_p(x)>0\), odd primary order would force \(F\equiv\pm1\) with \(x\equiv0\), contrary to the excluded reduction. Thus \(v_p(A)=v_p(b_p)\). At the ordinary isolated simple hits in [Mass](../center35_20261212/mass.md) all of these conditions hold after the stated small simultaneous-incidence losses.

Divide \(A,B,T_g,S_0,R_g,V_g,G,Y_g\) and the four linear tests by \(b_p\), and divide \(\Phi\) and the second correction by \(b_p^2\). The rescaled \(\lambda/b_p\) and \(W\lambda/b_p\) are integral because \(1/S(C)\) is integral at the two slots off the zero divisor. The scaled \(D/b_p\) is integral since
\[
 x(C)/S(C)^2=(1-\Gamma/x(C)^2)^{-1}
\]
is integral off that divisor, including at the identity, and \(W^2/b_p\) is integral. The moving chord difference coordinates \(D-a/2\) and \((D-a/2)^2-a^2/2\), divided by \(b_p\) and \(b_p^2\) respectively, are integral. The rescaled shifts \(\mu^3 W^4/b_p^2,\ C_0/b_p^2,\ \mu W/b_p^2\) are integral as well, even when \(W\) has a pole.

Write \(e_p=v_p(B)-v_p(A)\), which is odd by the primary sum. The two terms in \(B+T_g\) have different orders. In the rescaled equations the common contact marker therefore has exact order \(-|e_p|\), while the two shifts are integral. Both comparison right sides have order \(\min(2j,-|e_p|)\), where \(j\) is the corresponding projection order. Each rescaled output has order \(>-|e_p|/4\) by the matrix inequality. If a projection order \(j\) were at most its denominator order, the output would have order at most \(\min(j,-|e_p|-j)\le-|e_p|/2\), impossible. At most one root in each reference pair and one in each moving pair can be polar in a slot, since the reference step is nonformal and the rescaled moving chord has integral difference coordinates. The second row therefore forces a \(g\) pole and a matching \(v_m\) pole of equal depth. The first row forces equal-depth \(f,u_m\) poles, and the \(\rho\)-weighted denominator in that row excludes the two being in opposite slots, exactly as in the [published local comparison](../center35_20261212/carrier.md#comparison-at-an-ordinary-contact). These arguments depend only on the dominant negative odd marker, which the new shifts preserve.

After canceling the common rescaling, the two unscaled formal-logarithm comparisons give \(W L_H/L_U\equiv\sigma\bmod p\) as a unit quotient, and likewise in the other slot. Here the local odd labels refer to the observation on \(E\). Their exact linear relations give \(W(2h+1)\equiv\sigma(2i+1)\) and \(W(2h-1)\equiv\sigma(2j+1)\) when \(w_p\ge0\), hence \(W\equiv n\bmod p\). For \(w_p<0\) use \(1/W\) instead. Both \(2h+1\) and \(2h-1\) would vanish modulo an odd prime, which is impossible. The mass argument requires only the \(W\)-unit simple-primary case.

## 4. Height transfer and order of choices

Write \(H=h(F)\), \(H_s=h([x:F:1])\), \(V=h(W)\), \(S=h_Z(a_n)\). The [carrier estimates of Mass §2](../center35_20261212/mass.md#2-carrier-heights) apply to the four functions just described. The simple positive \(t\)-primes have total weight \(\ge S-\epsilon S-O_\epsilon(1)\), and \(h(t)\le S+O(1)\). Discarding simultaneous zero and pole incidences uses the blowup of a finite carrier set. The simple \(t\)-primes away from \(\Lambda\), and \(\Lambda\) itself, all give odd valuation of \(F\). Thus \(S+\log\Lambda\le 2H+\epsilon S+O_\epsilon(1)\) and \(H\ge\log\Lambda\). The product identity gives
\[
 2V\le H+S+\log\Lambda+O(1).
\]
If \(v_\Lambda t=0\), include \(\Lambda\) among the unit-depth positive primes of \(\Lambda t\) in the cancellation argument of Mass §2. If \(v_\Lambda t<0\), multiplying a reduced rational representation of \(t\) by \(\Lambda\) decreases its denominator and leaves its numerator unchanged, hence \(h(\Lambda t)\le h(t)\). Use the simple positive \(t\)-primes alone. In either case all but weight \(H\) of the relevant primes have \(v_p(F)<0\). Canceling at those primes gives \(V\le H+\epsilon S+O_\epsilon(1)\). If \(v_\Lambda t=0\) and \(v_\Lambda F<0\), the first product inequality may also subtract \(\log\Lambda\). In the small-label range of [Mass §4](../center35_20261212/mass.md#4-the-small-label-sieve), its preliminary bounds give \(S\le\delta\log D+O(1)\). The case \(v_\Lambda t<0\) is then impossible since \(h(t)\ge4\log\Lambda\). Thus the small-label sieve again has \(v_\Lambda t=0\), and uses exactly the published slopes, primitive coordinates, and two arithmetic branches.

The plane arrangements, exceptional divisors, and normalizations of plane projections in Mass §§3–5 are unchanged. At \(\Lambda\), odd orders of \(F\) and of the primary sum imply the same two marked hits, even if \(t\) is nonunit there. The nonunit case contributes no isolated upper charge. At other primes the parity argument uses \(W^2=F\Lambda t\) and the ordinary comparison above. On the moving threefolds in Mass §§6–8, both conjugate positive directions \(Z_i\) and the corresponding parallel directions \(P_i\) have the same numerical relationship after finite étale pullback. The logarithmic differential sections and the nonzero effective pushforward comparison use only this relationship, not the specific translates defining \(t\). The comparison blowup uses \(u t F=1\) on each primary, with \(u\) an independent coordinate. After \(u=\Lambda/n^2\), its use is justified by \(W\equiv n\) at the retained primes. The proof of the [moving-cover estimates](../center35_20261212/exceptional-covers.md) uses \(n\ne0\), the height of its carrier point, and the odd order \(v_\Lambda u=1-2v_\Lambda n\), all intact for even n. In particular the bounded-degree monic specialization and the codimension-two ideal estimates are unchanged. The separate surface Vojta call handles fixed labels and has the same algebraic exceptional locus independently of the label. Every proper plane projection is retained for the fixed-curve exclusion.

Here is the order for the effective reading, using the operations and error choices in [the published coefficient procedure](../center35_20261212/coefficients.md).

1. Fix the shifts and the four rational carrier maps, and make the carrier, product, and separate surface calls on their fixed models. Keep all lower-dimensional omissions. Make the coarse comparison blowups before making the finer calls on the resulting moving threefolds and covers. As in the original order, new fine-error exceptional sets on those threefolds project to lower-dimensional components or to proper finite-fiber projections; they do not generate another comparison blowup. In choosing tolerances and bounds take the maximum of the finite constants for the four branches. The algebraic operations for covers, models, generic sections and positive canonical-height coefficients remain the same. Positivity on nonzero geometric carrier quotients follows from geometric density of the new orbit.
2. Collect the finite plane list, the models of its normalized curves, and their primary and source marks. Include the square roots of the leading units as in [Split §1](../center35_20261212/split.md#1-leading-coefficients-on-the-curves). Accumulate the corresponding splitting field \(L_{\rm fix}\) and all fixed bad supports. Fix the stated positive \(\gamma=7^{10}/(1+120\cdot7^{10})\). Exclude its support and that of \(\gamma\pm1\), the small primes and the supports of the shifts and the \(c_i\). Exclude 17 from all auxiliary and active large primes. These exclusions are fixed.
3. Search for a finite set \(\mathcal Q\) splitting completely in \(L_{\rm fix}\supset K(i)\), where each reduced generator has even order and last nonzero double \(T\), in both slots. The group-order and last-double conditions are finite-field tests. Stop when \(2^{|\mathcal Q|}>4M\) with \(M\) the joint order lcm. The full translation argument of [Locks §2](gamma_minus_locks_20261212.md#2-simultaneous-control-at-split-primes) and the [Gaussian sieve](../center35_20261212/smooth-orders.md) give termination. Enumerate *all* residues of \(n\) modulo \(M\) and both torsion choices. A residue represented by zero may instead use any nonzero multiple of \(M\). For each slot use the finite residue of \(1-\Gamma/x(C)^2\) unless it reduces to \(T\), in which case use \(-1/\Gamma\). The product differs from the leading unit of \(t^2\) by a fourth power. Its square-root character is well-defined because \(-1\) is a square. Thus at most \(2M\) vectors occur. Choose a missing vector in a fixed ordering and a nonzero residue for \(\Lambda\) at each q giving that character.

   For this step the Gaussian sieve applies to every nonzero quartic twist of \(y^2=x^3-x\), even in slots where \(\Gamma\) is nonsquare. Over an algebraic closure, an isomorphism through a fourth root of \(\Gamma\) conjugates Frobenius to the untwisted Frobenius times an automorphism in \(\{1,-1,i,-i\}\). For \(q\equiv1\bmod4\) the Gaussian formula for the order is therefore \(\operatorname{Nm}(\pi-\zeta)\) for some \(\zeta\) in that set, as in the sieve. Its proof already counts all four possibilities.
4. To choose \(\Lambda\), use the fixed inert Chebotarev class of [Locks §4](gamma_minus_locks_20261212.md#4-a-chebotarev-choice-of-the-large-inert-prime), intersected with these split-prime residue conditions. The finite division compositum there is unramified outside \(2,3,17\), so its intersection with the cyclotomic field of \(\prod q\) is trivial. The joint condition has fixed positive density. It is also possible to test eligibility directly by finite fields: \(\Lambda\equiv3\bmod8\), \((17/\Lambda)=1\), and the last nonzero double of \(R\) over \(\mathbf F_{\Lambda^2}\) equals \(T\), with the prescribed residues at the split primes. The Chebotarev class supplies a positive-density subset of these eligible primes. Require \(\Lambda\) off the fixed support and different from all split primes.
5. For each eligible candidate, set
   \[
    Q_*=\prod_{q\in\mathcal Q}q,\quad
    \ell=\Lambda,\quad \chi=Q_*/\Lambda,\quad
    \kappa_B=7\chi/3,\quad \mu=(\Lambda Q_*)^{-1}
   \]
   and use the zero constant of §1. At \(\Lambda\) one has \(v_\Lambda B_0=0\), \(v_\Lambda A_0=1\) and \(v_\Lambda C_0=0\). At every split q one has \(v_q(B_0)=1,\ v_q(A_0)=0,\ v_q(C_0)=-2\). Thus the same local gate applies at all of them. In fact \(B_0\) is a fixed rational multiple of \(Q_*\), independent of \(\Lambda\), and \(C_0=-(B_0+\gamma^2\Lambda^2/B_0)/Q_*\). Its denominator support is fixed. Its numerator primes need not be excluded from ordinary comparison. All late enlargements of the omitted-prime support in earlier truncated counts cost fixed additive terms; \(\Lambda\) itself is handled by the odd source and primary orders.
6. Apply the [finite tests in Coefficients §§4–5](../center35_20261212/coefficients.md#4-bounds-for-the-finite-test), with all nonzero signed labels \(n\) in the height box, using their branch \(e=n\bmod2,\tau\). The transfer of the height inequalities above gives the same coarse box \(n^2+H_s+V\ll 1+\log\Lambda\) and the same finite-fiber tests. A genuine false comparison passes the parity and ordinary-contact tests. Conversely the mass and cover estimates and the split-prime fixed-curve exclusion use only those arithmetic tests, regardless of whether a tuple came from the polynomial. On a fixed curve the odd primary sum forces the normalized leading unit of \(F\) to be square at q: the hit depth must be odd, so the even order of \(F\) forces even source order at the normalization mark. This gives exactly the excluded character vector of \(\ell=\Lambda\). The remaining tests reject \(o(D/\log D)\) primes in each dyadic interval; the positive-density Chebotarev subset gives termination. Choose the first surviving candidate and expand the square sum.

This is conditional effectivity in the same sense as the original procedure. The geometric bounds and finite-label lists use the supplied fixed-field explicit Vojta operations. The Chebotarev and smooth-order arguments guarantee that finite searches terminate; implementing an effective threshold for those counting estimates is unnecessary. The numerical compilation and local lifts bundled here do not execute the global exceptional-set and coefficient search.

## 5. Integer lifts

The zero fiber in §1 gives the input zero. For any nonzero integer \(W\), fix \(m=W\), \(\tau=O\), and zero torsion choices for both moving points and the reference. The packet of [Deck §4](gamma_minus_deck_20261212.md#4-a-packet-with-both-orders-odd) applies to the five distinct shifts of the numerator-root pivot in [Locks §6](gamma_minus_locks_20261212.md#6-the-selected-and-prepared-places), giving \(AB\) squareclass \(7\prod p_j\). The supports omitted in the packet now include those of the new fixed coefficients and of the chosen nonzero center data. The odd index congruence specifies \(2i+1\equiv W(2h+1)\) in an odd modulus; it applies for even \(W\) and simultaneously gives \(2(i-W)+1\equiv W(2h-1)\). The decomposition into one shallow and one deep formal slot, with the deep slot chosen by the sign of \(v_p(B)\), is unchanged. At each selected p both correction shifts are integral and the contact marker has order \(-1\). The inverse matrix therefore gives the same square unit as in the published selected-place argument. [Finite replay](selected_gamma.json)

For this fixed input the center and \(\lambda\) are fixed and nonzero. Taking \(A\to r_*\ne0\), \(B\to0\) at \(2,7,\infty\) makes the contact marker grow beyond the fixed new summands with no uniform bound on \(\lambda\) required. At 7, multiplication by the fixed nonzero \(\beta\lambda\) does not affect the independence of the first two Taylor coefficient vectors, since the ratio of their components is determined by the two different formal logarithm depths of \([4]R_1\). Thus the choices of the reference index realize the needed order window even for an arbitrarily small nonzero \(\lambda\). At 2 take fixed nonzero denominators on the formal neighborhoods of indices divisible by four; at infinity use the simple real zero of \(N\) and keep \(M\) nonzero. The odd packet moduli are coprime to the 2-adic and 7-adic moduli. The simultaneous real targets remain possible on the resulting progressions. The prepared norm computation of [Locks §6](gamma_minus_locks_20261212.md#6-the-selected-and-prepared-places) then gives positive \(\mathscr H\) and the required nonzero squares at 2 and 7. As in [the published terminal argument](../center35_20261212/README.md#4-every-integer-is-represented), its norm identity gives the reciprocal local conditions and Bhargava–Burungale supplies the rational terminal witnesses.

These arguments transfer the 35-variable construction for \(A=A_c\) under the published assumptions. For \(A=1\), the parity of the terminal class has an additional \(A_c\) factor, and an isolated boundary contact can change its status. The changed boundary and the corresponding height and exceptional-set estimates remain outside the scope of this argument.
