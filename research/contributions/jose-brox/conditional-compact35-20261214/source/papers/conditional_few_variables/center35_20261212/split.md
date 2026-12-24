# Excluding every fixed plane curve with the same finite set of primes

**12 December 2026.** Fix the three shifts and a finite list of proper
closed subsets of the plane over \(\overline{\mathbf Q}\). The list
precedes the choices at the extra primes in this argument. We will
exclude every point of the list occurring in a solution, including
points on curves of arbitrary genus. We use only the ordinary
normalizations of the geometric curve components.

Use the plane coordinates \([x:F:G_0]\) and define
\[
           f=F/G_0,\qquad
           \delta=\prod_{i=1}^{3}\prod_{\sigma=\pm1}
                  (1+2\alpha_i x/G_0+\sigma f).
\]
Here \(f\) denotes a plane function, independently of the signed
reference root in the polynomial. By [the carrier](carrier.md) and
the exclusions at 3 and 5, every surviving tuple has
\(G_0 F\ne0,\ \delta\ne0\) and
\[
 \begin{split}
 C&=[n]R_{\rm ell}+\tau,\qquad n\ \text{odd},\quad
                    \tau\in\{O,T_0\},\\
 t(C)^2&=-\operatorname{Nm}\!\left(S(C)^2/x(C)\right),
     \qquad f=\frac{W^2}{\ell t(C)},\\
 v_q(AB)&\equiv v_q(\chi)+v_q(\delta)\pmod 2 .
 \end{split}                                                     \tag{1}
\]
The sign of \(n\) may incorporate the comparison sign. Reversing the
sign of the chosen square root in the plane just permutes the paired
lines. One can include both reflected lists of curves if needed.

For \(y\in\mathbf Q_q^\times\) write
\(\epsilon_q(y)=(q^{-v_q(y)}y\bmod q\mid q)\) for the quadratic
character of its leading unit. We construct a finite set of split
primes at which membership in the list would imply
\[
                       \epsilon_q(f)=1
                       \quad\text{for every such }q.             \tag{2}
\]
The number of possible vectors of these characters coming from the
center labels will be smaller than the number of choices available in
the coefficient \(\ell\).

## 1. Leading coefficients on the curves

Discard components contained in the excluded lines. Keep the finite
set of isolated points, singularities and intersections of distinct
components separately. At every such point still in the open set,
\(\delta\) is a fixed nonzero algebraic number, so it is a unit away
from finitely many rational primes.

Take a finite Galois field \(L/\mathbf Q\) containing \(\mathbf Q(i,\rho)\)
and fields of definition of all the components, their smooth projective
normalizations, the normalization maps and the full supports of the
divisors of \(f,\delta\) there. Enlarge \(L\) as follows. At each
geometric place \(P\) of odd \(\delta\)-order and even \(f\)-order
choose a local uniformizer \(z_P\) defined over the field, and write
\[
                 f=z_P^{2e_P}u_P,\qquad u_P(P)\ne0
\]
with \(u_P\) regular and invertible at \(P\). Adjoin square roots of
all \(u_P(P)\), and take the Galois closure. This includes \(e_P=0\)
and negative \(e_P\). A change of uniformizer changes the leading
coefficient by a square.

Off a finite set of bad primes the curves have smooth proper models
with the listed divisor supports disjoint sections, the two functions
having precisely the prescribed divisors, and the chosen local
expansions valid with unit leading terms. This follows by spreading
out the finite data, discarding the primes of bad reduction, vertical
divisor components, collisions, and zeros or poles of the recorded
leading coefficients. At a prime q split completely in \(L\), a
rational plane point in the list outside the finite set above lifts
to a \(\mathbf Q_q\)-point of the corresponding normalization by the
isomorphism over the smooth locus. Properness supplies its reduction.

Suppose that \(v_q(\delta)\) is odd and \(v_q(f)\) even at this
point. The reduction must meet a unique point \(P\) of the divisor
of \(\delta\) with both the order of \(\delta\) there and the local
intersection multiplicity odd. In fact the valuation is their product.
Evenness of \(v_q(f)\) then forces even order of \(f\) at the same
\(P\). In the displayed expansion, \(z_P^{2e_P}\) is a square
and the leading unit of \(u_P\) is a square modulo q by the splitting
condition. Thus \(\epsilon_q(f)=1\). The finite exceptional points
cannot occur since there \(\delta\) is a unit. The argument also covers
constant nonzero functions and uses no bound on the intersection
multiplicity.

## 2. Split primes with both orders divisible by four

We show that for **any** such finite Galois \(L\) there is a positive
density Chebotarev class of primes q which split completely in \(L\)
and for which the order of \(R_{\rm ell}\) is divisible by four in
each of the two reductions over \(\mathbf F_q\). The following direct
Kummer argument also permits an arbitrary finite further enlargement
of \(L\).

Put \(L_0=\mathbf Q(i,\rho)\) and let \(L_\infty\) be the compositum
over \(L_0\) of all the \(2\)-power torsion fields of \(E\) and of
its \(\rho\)-conjugate \(\bar E\). On both 2-adic Tate modules there
is a simultaneous scalar \([-3]\) in
\(\operatorname{Gal}(L_\infty/L_0)\). Indeed a prime over 3 in
\(L_0\) has residue field \(\mathbf F_9\). The two twisting parameters
\(3\mp\rho\) have norm \(7\equiv1\bmod3\), so they are squares there.
Both curves reduce to curves isomorphic over \(\mathbf F_9\) to
\(y^2=x^3-x\). The latter has four points over \(\mathbf F_3\),
so its Frobenius squared is \([-3]\) by the Frobenius polynomial.
Good reduction identifies this action with arithmetic Frobenius on
all the prime-to-3 torsion used here. The element is central because
the simultaneous representation is faithful and both actions are
scalar.

For either curve let \(P=[2]R_{\rm ell}\), using the conjugate point
on the conjugate curve. Choose \(P_0=P,\ [2]P_{j+1}=P_j\). Write
\[
                   c(g)=(gP_j-P_j)_{j\ge1}\in T_2 E
\]
for the corresponding cocycle of the absolute Galois group of \(L_0\),
with the conjugate notation understood. On the subgroup fixing
\(L_\infty\) this is a homomorphism, and it is nonzero. Indeed, if
it vanished it would factor through
\(\operatorname{Gal}(L_\infty/L_0)\). Applying the cocycle identity
in the two orders to \(g\) and the central element \(\zeta\) above
would give
\[
                       -4c(g)=(g-1)c(\zeta).
\]
Then \([-4]P_j-c_j(\zeta)\) would lie over \(L_0\) for every \(j\),
giving division by \(2^j\) of the fixed nontorsion point \([-4]P\)
in the finitely generated group \(E(L_0)\). This is impossible.

Each of the two homomorphisms remains nonzero on the subgroup fixing
\(L_\infty L\), by finite index and torsion-freeness of the Tate
modules. A group is not the union of two proper subgroups, so one
element of this subgroup acts by a nonzero translation for both
curves. Take a common finite level \(2^j\) where both translations
are nonzero. In the finite Galois extension generated by \(L\), both
sets of \(2^j\)-torsion and both sets of preimages of \([2]R_{\rm ell}\)
under \([2^j]\), take the conjugacy class of that element. It fixes
\(L\) and the torsion and has no fixed point on either preimage set.
Conjugation may exchange the curves and preserves the simultaneous
condition.

Chebotarev gives a positive density of primes in this class and
\(\gg Y/\log Y\) of them in \([Y/2,Y]\) for all sufficiently large
\(Y\). Away from bad reduction the torsion and preimage sets reduce
as finite étale schemes. Neither reduced \([2]R_{\rm ell}\) can have
odd order, since multiplication by \(2^j\) on a cyclic group of odd
order is bijective and would supply a rational preimage. This proves
divisibility by four in both slots. Also \(q\equiv1\bmod8\) because
\(L\) contains \(\mathbf Q(i,\rho)\).

## 3. The matrix at these primes

Choose the primes away from the finite bad supports above and the
small primes. Include each q once in \(\Theta_0\). Impose
\[
 v_q(\ell)=0,\quad v_q(\chi)=1,\quad
 v_q(\gamma)=0,\quad (-10c\mid q)=-1,
\]
with \(\alpha,\beta\) integral in both slots. These conditions are
compatible with the choices at the other primes by the Chinese
remainder theorem, in particular with \(c\equiv1\bmod12\).
Thus \(v_q(\mu)=-1\).

In either residue group every odd multiple of \(R_{\rm ell}\),
even after adding a point of order dividing two, has order divisible
by four. Its double has even order. Consequently \(x(C)\) and
\(S(C)\) are units in both slots, \(t(C)\) is a unit and
\(v_q(f)=2v_q(W)\). All four unscaled signed roots are integral by
their abscissa formulas in [Signed roots](odd_roots.md). For
\(w=v_q(W)\) and \(h=\min(0,2w)\), each slot of \(\lambda\) has
order w and each slot of \(E_c\) has order \(2w\). The projections
\(J,M,K_c,N\) therefore have order at least h. The three terms of
\[
                        1+\Theta_0^2\operatorname{Nm}(E_c)+10c a^2
\]
have orders \(0,2+4w,4w\). The only possible minimal tie is between
the first and last, and cancellation is excluded by the prescribed
character. The total order is \(2h\).

If \(v_q(AB)\) were odd, put \(s=v_q(A)\), \(e=v_q(B)-s\), so
e is odd. The inverse matrix estimate in [Locks](locks.md) gives
\(v_q(R_g)>s-|e|/4\). By \(BT=\gamma^2 A^2\),
\[
  v_q(\Phi)=\min(2s-|e|-1,2h-3)<2\min(h,s-|e|/4).
\]
Here the two candidate orders have distinct parity. In the first
comparison row \(R_g M=J^2+\Phi\), the right side thus has exactly
this order, and the left side has strictly larger order, including
when it vanishes. This contradiction proves that \(v_q(AB)\) is even.
By (1), \(v_q(\delta)\) is odd. Section 1 now proves (2). The
argument uses only one of the two comparison rows at these split
primes.

## 4. Group orders and the simultaneous signs

For each of our split primes let \(\pi\) be either Gaussian prime of
norm q. Each of the two reduced group orders is one of
\[
                   \operatorname{Nm}_{\mathbf Q(i)/\mathbf Q}
                   (\pi-\zeta),\qquad \zeta\in\{1,-1,i,-i\}.
\]
For example, on the rational 3-adic Tate module the endomorphism
\(I:(x,y)\mapsto(-x,iy)\) has square \(-1\), and its centralizer is
\(\mathbf Q_3[I]\) since \(X^2+1\) is irreducible over \(\mathbf Q_3\).
Frobenius commutes with I, hence is \(a_0+b_0 I\) in this algebra.
The traces of Frobenius and its composition with I are integers
\(2a_0,-2b_0\), by the integral characteristic polynomial of an
elliptic endomorphism. Its determinant is \(q=a_0^2+b_0^2\).
Reduction of \(4q=(2a_0)^2+(2b_0)^2\) modulo four makes both
coefficients integral. Thus the group order is the Gaussian norm
of \(a_0+b_0 i-1\). Unique factorization and conjugation give the
four asserted possibilities. In particular every prime divisor of
the order of \(R_{\rm ell}\) divides one of these four norms.

By the [Gaussian sieve](smooth-orders.md) one can choose a finite
set \(\mathcal Q\) of the above primes for which
\[
   2^{|\mathcal Q|}>4M,\qquad
   M=\operatorname{lcm}_{q\in\mathcal Q,\ \text{both slots}}
                     \operatorname{ord}_q(R_{\rm ell}).
\]
Only the finite tests of splitting, good reduction, the orders and
this inequality are needed to search for the set. The Kummer level
and the density constant do not have to be computed.

For a fixed \(\tau\) the reductions of \(C\) in both slots depend
only on \(n\bmod M\). Formula (1) determines \(t(C)^2\bmod q\)
from these reductions, and it is nonzero. Either square root has
the same character, since \(-1\) is square. Thus the vector
\((\epsilon_q(t(C)))_{q\in\mathcal Q}\) has at most \(2M\) possible
values, including the two torsion choices. These values can be
computed by finite group arithmetic and reduction of the displayed
square. The labels can be negative, and no choice of root sign
can enlarge the list.

If a point belonged to the fixed list then (1) and (2) would give
\[
                  \epsilon_q(\ell)=\epsilon_q(t(C))
                         \qquad(q\in\mathcal Q).
\]
Choose a vector of signs outside the finite list and prescribe it
for \(\ell=k_*\Lambda\) at the primes in \(\mathcal Q\). With the
fixed factor \(k_*\) a unit there, this amounts to nonzero residue
classes of \(\Lambda\) modulo those primes. This excludes every
point on every fixed component simultaneously.
