# Arithmetic equivalence and prescribed degrees from Gross–Kuz'min cofactors

Fix a rational prime $p$. For a number field $F$, write $L_F$ for the
field generated over $k=\overline{\mathbb Q}\subset\mathbb C_p$ by
its Gross–Kuz'min cofactors as the generators of its principal prime
powers vary. The precise choices are described below.

**Recognition from one number.** Suppose $[F:\mathbb Q]>1$ and $p$
splits completely in a common normal envelope of $F$ and $H$. Choose
any **one** cofactor $z$ of $F$. The following are equivalent.

1. $z$ is algebraic over $L_H$.
2. $L_F=L_H$.
3. $F$ and $H$ have equal permutation characters on embeddings.

The third condition is the Gassmann criterion for arithmetic equivalence.
Lean proves the character formulation. For its classical equivalence
with equality of Dedekind zeta functions see
[Sutherland, Theorem 1.5](https://math.mit.edu/~drew/ArithmeticEquivalenceLectureNotes.pdf#page=3).
The implication from equal characters to equal cofactor fields holds
at **every** $p$, including ramified primes.

**Prescribed degrees.** Fix *any* prime $p$ and *any* quadratic $F$ in
which $p$ splits. For every $n\geq 1$ there is a finite family $H_i$
of quadratic and biquadratic fields, all split at $p$, with the
following property. Over the compositum $L$ of the $L_{H_i}$, every
cofactor $z$ of $F$ has minimal polynomial

$$ X^n-z^n. $$

In particular $z^n\in L$. The same family works for all generators,
exponents and deletions at once. The proof includes existence of split
quadratic fields for each prime, including $2$.

Both results come from a description of the fields and their relative
algebraic extensions in terms of finite group actions.

## The values and the fields

Write $S_F$ for the primes of $F$ above $p$. Delete any row $r$ and
any column $s$ from a matrix indexed by $S_F$. They can be different.
Choose arbitrary orderings of the retained rows and columns. For each
retained column $w$ choose a positive integer $m_w$ making
$\mathfrak p_w^{m_w}$ principal. Put

$$
z(x)=\det\big(\log_p N_{F_v/\mathbb Q_p}(x_w)\big)_{v\ne r,\ w\ne s},
\qquad (x_w)=\mathfrak p_w^{m_w}.
$$

The determinant convention omits an external cofactor sign. The orders
of the rows and columns are part of the input. All values are nonzero.
Let $L_F=k(z(x):x)$ and $Y_F=k(z(x)/z(y):x,y)$, ranging over all
generators of the specified ideals. The choices in distinct columns
are independent. **Both fields are unchanged** by altering the two
deletions, the orderings or the positive principalizing exponents. The
sets of generating numbers themselves can change. If there is only one
prime above $p$, the empty determinant is $1$.

The prime ideal, completion, norm and logarithm in this definition are
literal. [PrimeCofactors.lean](PrimeCofactors.lean) gives
`Deletion.generators`, `value`, `field` and `ratios`.
[Invariance.lean](Invariance.lean) gives `Deletion.admissible`
and `Deletion.invariance`. A `System p` packages a number field with
one such set of choices and a proof of principality.

## Exact comparison at an arbitrary prime

Take a finite family of number fields inside a common normal envelope
$E$ in $\mathbb C_p$. More precisely $E$ contains the images of every
embedding of every field. Write $G=\operatorname{Gal}(E/\mathbb Q)$,
$D$ for the decomposition group at the chosen place of $E$, and
$P_F(g)$ for the number of embeddings of $F$ fixed by $g$.
Define the rational vector

$$
w_F(g)=\frac{1}{|D|}\sum_{d\in D}P_F(dg)-1,\qquad g\in G.
$$

Equivalently, for each prime above $p$, take the fraction of embeddings
in its fibre which stay there under $g$. Add these fractions and
subtract one. In particular $w_F(1)=|S_F|-1$.

For a comparison subfamily $B$ put
$\Lambda_B=\sum_{H\in B}\mathbb Z w_H$ and let $L_B$ be the compositum
of its cofactor fields. For any one actual cofactor $z$ of $F$,

$$
\begin{aligned}
z\in L_B
&\iff L_F\subseteq L_B
\iff w_F\in\Lambda_B,\\
z\text{ is algebraic over }L_B
&\iff L_BL_F/L_B\text{ is algebraic}
\iff w_F\in\mathbb Q\Lambda_B.
\end{aligned}
$$

The middle condition on the second line is expressed in Lean by
algebraicity of every element of $L_F$ over $L_B$. In the algebraic
case let $n$ be the order of $w_F$ modulo $\Lambda_B$. Then the
minimal polynomial of $z$ over $L_B$ is exactly $X^n-z^n$. The integer
lattice is essential even when all the fields have degree at most four.

For a pair of fields $L_F=L_H$ holds precisely when $w_F=w_H$.
At a completely split prime these vectors are the reduced permutation
characters. For a nontrivial transitive action the reduced character
has positive maximum at the identity and minimum $-1$ on a derangement.
Rational proportionality of two such characters forces equality.
This proves the recognition assertion.

| Lean file | Main declarations in `TruthMines.RegulatorFields` |
| --- | --- |
| [FixedCount](FixedCount.lean) | `trace_average`, `trace_split` |
| [Detection](Detection.lean) | `System.value_mem_iff`, `System.value_algebraic_iff` |
| [Subfamilies](Subfamilies.lean), [AlgebraicContainment](AlgebraicContainment.lean) | `System.compositum_le`, `System.compositum_algebraic` |
| [RelativeDegree](RelativeDegree.lean) | `System.traceOrder_pos`, `System.value_minpoly`, `System.value_degree` |
| [Equality](Equality.lean), [Gassmann](Gassmann.lean) | `System.field_eq_iff`, `System.gassmann`, `System.split_eq`, `System.split_recognition` |
| [Prescribed](Prescribed.lean) | `prescribed_degree`, `split_quadratic` |

Here `traceOrder` is zero in the infinite-order case, matching the
natural degree of Lean's zero minimal polynomial for a transcendental
element. The positive-order result explicitly supplies the constant
as an element of the comparison field.

## Common coordinates and intersections

Let $U_F$ be the rational span in $\mathbb C_p$ of the **scalar**
numbers $\log_p N_{F_v/\mathbb Q_p}(u)$ for all ordinary units $u$
and all $v$ over $p$. Set $U_B=\sum_{F\in B} U_F$ and let $Y_B$ be
the compositum of the $Y_F$.

There is one multiplicative map $\eta$ on the total lattice and one
rational-linear map $\chi$ on the total unit space, valid simultaneously
for every subfamily $B$. They give

$$
Y_B=k\big(\chi(U_B)\big),\qquad
L_B=k\big(\chi(U_B),\eta(\Lambda_B)\big).
$$

The images of any rational basis and any integral basis, respectively,
are jointly algebraically independent. Thus both fields are rational,
of transcendence degrees $\dim_{\mathbb Q} U_B$ and
$\dim_{\mathbb Q} U_B+\operatorname{rank}_{\mathbb Z}\Lambda_B$.
If $|S_F|>1$, any particular cofactor $z$ of $F$ can replace the
multiplicative generator in a transcendence basis generating $L_F$.

For two subfamilies the same coordinates give

$$
L_B\cap L_C=
k\big(\chi(U_B\cap U_C),\eta(\Lambda_B\cap\Lambda_C)\big).
$$

The two fields are linearly disjoint over this intersection. For the
ratio fields the same assertions hold with zero lattices. Containment
of ratio fields is equivalent to inclusion of unit spaces. For cofactor
fields, **lattice inclusion alone suffices**.

See [Joint.lean](Joint.lean) for `System.rational`, `trdeg` and
`ratio_trdeg`, [Invariance.lean](Invariance.lean) for
`Deletion.rational` and `Deletion.trdeg`, and
[Subfamilies.lean](Subfamilies.lean) for the intersections, disjointness
and containment tests. [Intersection.lean](Intersection.lean) defines
`DisjointOver` using Mathlib's `IntermediateField.LinearDisjoint`
after extending scalars to the indicated intersection.

## Why the trace controls even the unit contribution

Write $M$ for one retained matrix and $b(u)$ for the local norm
logarithms of a unit on its rows. Varying the generator in a single
column recovers the corresponding entry of $M^{-1}b(u)$ from a ratio
of determinants. Conversely all the ratios follow from these entries.
The issue in comparing fields is to control the change of inverse as
both the field and the lifts vary.

1. In the envelope, principalize one prime and use its conjugates to
   split the centered valuations. Clear denominators in an equivariant
   product and descend to the original field. The error is a rational
   multiple of a single unit column, simultaneously at all embeddings.
   This step is [Envelope.split_unit](Splitting.lean). It gives a
   matrix $R_F$ common to the different choices of lifts, up to the
   choice of coordinates on the sum-zero space. A rational invertible
   change of columns and addition of rational unit columns relate it
   to $M$. In particular $z/\det R_F\in Y_F$.
2. The $R_F$ are linear combinations of rational matrices with the
   **same** coefficients throughout the family. Their rational
   matrices have traces $w_F(g)$. The simultaneous inverse in
   [SimultaneousAction.lean](SimultaneousAction.lean) gives one scalar
   map $\chi$ carrying the entries of every unit column $b$ to those
   of $R_F^{-1}b$. The logarithmic derivatives of $\det R_F$ for any
   derivation factor through the traces. A common specialization sends
   all $R_F$ to the identity, so a product with zero weight is exactly
   one. This defines $\eta(w_F)=\det R_F$.
3. The algebraic independence theorem for $p$-adic logarithms supplies
   derivations extending rational-linear assignments on scalar logs.
   [Differential.lean](Differential.lean) prescribes the logarithmic
   derivatives of the multiplicative coordinates and the derivatives
   of the additive coordinates independently. This gives joint
   algebraic independence. An Euler derivation separates weights over
   the additive field. Clearing denominators then separates distinct
   lattice cosets over a comparison field. Together with monomials in
   a basis modulo the comparison unit space, these representatives
   give the disjointness theorem.
4. A separate descent argument controls the unit spaces. For any
   mean-zero $t:G\to\mathbb Q$, write $[g\sigma\mid v]$ for the
   indicator that $g\sigma$ induces the prime $v$, and
   $d_v=[F_v:\mathbb Q_p]$. The identity in
   [PrimeGram.lean](PrimeGram.lean) gives

$$
\sum_{g,h}t(g)t(h)w_F(hg^{-1})
=\sum_{\sigma,v}\frac{1}{d_v}
  \left(\sum_g t(g)[g\sigma\mid v]\right)^2.
$$

Apply a rational-linear functional annihilating the comparison unit
space to the logs of the conjugates of a unit of $F$. This produces
such a $t$. Norm descent makes each sum on the right vanish for the
comparison fields. The left side is linear in $w_F$. If
$w_F\in\mathbb Q\Lambda_B$, each square must therefore vanish for
$F$ too. Separation by linear functionals gives
$U_F\subseteq U_B$ in [System.unit_support](UnitSupport.lean).
Consequently $z/\eta(w_F)$ already belongs to $L_B$ in the algebraic
case. The first $n$ powers of $z$ are independent by separation of
cosets, and the $n$th power belongs to $L_B$.

## How to prescribe the order

The proof in [Prescribed.lean](Prescribed.lean) realizes an integral
lattice by small split fields. Work with signs of $G$ trivial on $D$.
Each nontrivial sign $a$ is the trace vector for the quadratic fixed
field of its kernel. The triple $a+b+ab$ for distinct nontrivial
signs is the vector for the biquadratic fixed field of the intersection
of the two kernels. [SmallFields.lean](SmallFields.lean) verifies
normality, degree, exponent dividing two, and the full prime count.

The original quadratic field gives a sign $u$. Enlarge the envelope
to supply enough further signs by adjoining square roots of primes
$q\equiv1\pmod{4p}$. The two roots have different distances from $1$
and hence are fixed by $D$. Coincident signs for distinct primes would
make their product a rational square.

Choose a subgroup avoiding $u$ and distinct signs $v_0,\ldots,v_n$
in a fresh coset. Choose a further sign $y$ and put
$d_i=v_i y v_{i+1}$. [SignLabels.lean](SignLabels.lean) arranges the
cosets so that the following integral labels are consistent.

| Sign | $u$ | $y$ | $v_i$ | $yv_i$ | $d_i$ | $ud_i$ |
| --- | --- | --- | --- | --- | --- | --- |
| Label | $1$ | $0$ | $-i$ | $i$ | $-1$ | $0$ |

Include all singleton and triple vectors whose total label is divisible
by $n$. Independence of distinct signs makes the labels a linear test
showing that every multiple of $u$ in the lattice is divisible by $n$.
In the quotient, $y,ud_i,v_0,v_n$ vanish. The triples then give
$[yv_i]=-[v_i]$, $[d_i]=-[u]$ and $[v_{i+1}]=[v_i]-[u]$.
Telescoping gives the opposite divisibility. This is the exact-order
argument of [SignLattice.lean](SignLattice.lean).

## Comparison with previous work

[OpenAI, *The conjectures of Leopoldt and Gross–Kuz'min*, §15](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-conjectures-of-Leopoldt-and-Gross-Kuzmin-December-11-2026/paper.pdf)
determines the relations among normalized subfield regulators for a
single common equivariant section over a base already containing unit
logarithms (Theorem 15.1). For one separately chosen cofactor per
field Corollary 15.5 gives a lower bound for transcendence degree over
that base. Here the object is the field of the whole variation over
algebraic numbers. Independent unit changes reveal the inverse
coordinates, and controlling their overlap makes possible the
single-value tests and exact finite degrees above.

The proof uses the shared $p$-adic logarithm and Gross–Kuz'min
foundations. The Apache-2.0 adaptation of the local norm comparison is
in [Regulators.lean](../Core/NumberTheory/Transcendence/PadicLogarithms/Regulators.lean).
