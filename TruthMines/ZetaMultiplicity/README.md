# High multiplicities of Dedekind zeta zeros

Let $M$ be a number field admitting a faithful action by
$\mathrm{SL}_2(\mathbf F_q)$ with $q\ge4$ even. Write $N_M(X)$ for the
number of nontrivial zeros with $|\operatorname{Im}s|\le X$, and
$N_{M,\ge n}(X)$ for the count restricted to zeros of order at least
$n$. Both counts weight each zero by its order. Then

$$
\liminf_{X\to\infty}\frac{N_{M,\ge q+1}(X)}{N_M(X)}
\ \ge\ \frac{(q+1)(q-2)}{2q(q-1)}.
$$

[Density.lean](Density.lean) proves this as `Split.density`. In particular,
`Split.high_zeros` gives zeros of order at least $q+1$ at unbounded
height. For $q=4$ the bound is $5/12$ for multiplicity at least five.
The bound tends to $1/2$ as $q$ grows.

There are also many **distinct** zeros. For every $H\le G=\mathrm{SL}_2(\mathbf F_q)$
in even characteristic, let $n$ be the multiplicity of any irreducible
constituent of the action on $G/H$. For the Dedekind zeta function of
$M^H$, [CriticalOrders.lean](CriticalOrders.lean) proves both conclusions
of `Split.frequent_constituent` for zeros of order at least $n$.

* At every sufficiently large height bound $T$ there are
  $\gg T\log T$ such zeros on the critical line with $|\gamma|\le T$
  whose ordinates $\gamma$ are pairwise at least $1/\log T$ apart.
* For every sufficiently large $t$, those in
  $|\gamma-t|\le A/\log\log t$ have **total order**
  $\gg \log t/\log\log t$. The constants may depend on the field and
  the threshold. This second assertion counts multiplicities.

These statements apply to any continuation satisfying the series
specification in [FormalConjectures.lean](../Core/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean).
The proof uses the extended Riemann hypothesis proved there.
`zeta_specification` verifies the specification for the function used
to count orders. Uniqueness away from the pole identifies both the
values and the orders for every other such continuation.

For odd $q>3$ and an action of the larger group
$\mathrm{PGL}_2(\mathbf F_q)$, the [odd projective case](#odd-projective-general-linear-groups)
also reaches the largest irreducible degree $q+1$ whenever $q$ is
one modulo four or a power of three.

## Relation to the open problem

[Hu, Kaneko, Martin and Schildkraut, Conjecture 6.2](https://arxiv.org/abs/2107.03269)
asks for infinitely many nontrivial zeros of order at least $m$ when a
Galois group has an irreducible representation of degree $m$. In this
even characteristic family $\mathrm{SL}_2=\mathrm{PSL}_2$ and $q+1$ is
the largest irreducible degree. The Borel subgroup used in their
Lemma 5.5 gives the threshold $q-1$. The argument below exploits
the normalizer of the split torus as well. It requires neither
Artin holomorphy on the critical line nor a zero location hypothesis.

[Transport.lean](Transport.lean) passes to the field fixed by the given
action. The ground field may vary, and the full automorphism group can
be larger. [Continuation.lean](Continuation.lean) identifies the orders
in the proof with those of any meromorphic continuation of the
ideal-counting series.

More generally, [AllMultiplicities.lean](AllMultiplicities.lean) treats
**every intermediate field** $M^H$ and every complex irreducible $V$
of this group. A positive lower proportion of the zeros of $\zeta_{M^H}$
have order at least $\dim V^H$. This is the multiplicity of $V$ in the
permutation representation on $G/H$. In particular this proves the
prediction of Conjecture 6.1 of the same paper in this family, even
when $M^H$ has no nontrivial automorphisms. The proof for all $H$ is
[outlined below](#full-multiplicity-in-every-intermediate-field).

## Fixed fields

Write $B,T,D$ for the upper triangular, diagonal and monomial subgroups
of $\mathrm{SL}_2(\mathbf F_q)$. Write $P_H$ for the permutation character on
cosets of $H$. The calculation in [Permutation.lean](Permutation.lean) gives

$$
P_1+qP_B=2P_D+(q-1)P_T .
$$

It uses conjugation by translations to remove an upper-right entry
when the diagonal entries are distinct. All nonidentity unipotents
are conjugate, including the antidiagonal matrices.

With $m_H$ the order of the zeta function of the corresponding fixed
field, the quadratic extension from the $D$-field to the $T$-field
gives $m_T\ge m_D$ away from the pole. Hence

$$
m_1=m_B+(q+1)(m_D-m_B)+(q-1)(m_T-m_D)
\ \ge\ m_B+(q+1)(m_D-m_B).
$$

[FixedFields.lean](FixedFields.lean) proves this inequality and the
relevant field degrees in the class field theory and Artin formalism
of the arithmetic library. A positive integer excess $m_D-m_B$ forces
a zero of order at least $q+1$ upstairs. At every point of the open
strip the contribution to $N_{M,\ge q+1}$ is at least
$(q+1)(m_D-m_B)$, including when the right side is negative.
[Excess.lean](Excess.lean) sums this inequality.

## Counting zeros

[ZeroProduct.lean](ZeroProduct.lean) estimates a three-point difference
of log moduli using a finite product over the zeros of an entire
function. Subtracting the affine part makes a subquadratic growth
hypothesis sufficient. [Tauberian.lean](Tauberian.lean) converts convergence
on the functions $t\mapsto\log(1+b/t^2)$ for every $b>0$ to convergence
on a sharp interval cutoff. The constant follows by integrating the
Stieltjes kernels on the positive half-line.


[RiemannVonMangoldt.lean](RiemannVonMangoldt.lean) proves
$N_M(X)\sim([M:\mathbf Q]/\pi)X\log X$. For the analytic input we use
a centered Tate integral, multiplying the completed zeta function by
$(1-e^{-s})(1-e^{1-s})$. The integral is entire and bounded on the
middle strip. Local Fourier transforms and the gamma factors control
the exterior. The same counting argument applied to the auxiliary
factor shows that its zeros contribute $o(X\log X)$. Nonvanishing
on the boundary and a finite correction at $0,1$ leave precisely the
nontrivial count.

The two fixed fields have degrees $[M:\mathbf Q]/(2(q-1))$ and
$[M:\mathbf Q]/(q(q-1))$ for $D$ and $B$ respectively. Taking the
difference of their main terms gives the stated lower bound.

## Semilinear extensions

The largest-degree conclusion extends to **every**
$\mathrm{PSL}_2(2^f)\le G\le\mathrm{Aut}(\mathrm{PSL}_2(2^f))$
with $f\ge3$. Write $q=2^f$ and $d=[G:\mathrm{PSL}_2(q)]$.
By [White, Theorem A](https://www.math.kent.edu/~white/papers/autpsl2.pdf),
the largest irreducible degree is $d(q+1)$.
[FieldActions.lean](FieldActions.lean) gives

$$
\liminf_{X\to\infty}
\frac{N_{M,\ge d(q+1)}(X)}{N_M(X)}
\ \ge\ \frac{(q+1)\varphi(q-1)}{2q(q-1)}.
$$

Here $\varphi$ is Euler's totient. The Lean hypothesis is slightly
weaker than the group description. For every $a\in\mathbf F_q^\times$
the determinant-one diagonal matrices with first entries $a$ and
$a^{2^{f/d}}$ must act by conjugate automorphisms of $M$.
The conjugating element can depend on $a$. The identification of
the largest character degree is a comparison with White's theorem,
external to the zero-counting proof.

There is a shorter argument for the full semilinear group when $f$
is an odd prime. Write $m,b,c,d_0$ for the orders belonging to
$M$ and the fixed fields of $B,T,D$. The field automorphism acts
freely on $T\setminus\{1\}$. Thus $f\mid m-c$ by the Frobenius
subgroup identity below. The class sum gives

$$2(d_0-b)=m-c+(q-2)(b-c).$$

Fermat's theorem gives $f\mid q-2$, hence $f\mid d_0-b$.
Positive excess now forces a multiplicity of at least $f(q+1)$ upstairs.
[Semilinear.lean](Semilinear.lean) proves the stronger bound
$(q+1)(q-2)/(2q(q-1))$ at this threshold. For $q=8$ this is
$27/56$ at multiplicity at least $27$.

For arbitrary $f$, attach to each character $\chi$ of the split
torus the order $w_\chi$ of the corresponding linear Artin factor
over $M^B$, using inflation to $B$. Three facts suffice.

* [Fourier.lean](Fourier.lean) and
  [FiniteCharacter.lean](FiniteCharacter.lean) express $w_\chi$
  as a coefficient of the local Heilbronn character and prove
  $w_\chi\in\mathbb Z_{\ge0}$ in the open strip.
* [PrincipalBound.lean](PrincipalBound.lean) expands twice the
  regular character as a positive sum of induced linear characters.
  In particular $2m\ge(q+1)\sum_{\chi\ne1}w_\chi$.
* [CharacterMass.lean](CharacterMass.lean) proves that a set $S$
  of characters closed under replacing a character by another
  generator of the same cyclic subgroup contributes
  $|S|[M:\mathbb Q]/|B|$ to the coefficient of $X\log X/\pi$.
  Indeed for a subgroup sum, orthogonality leaves just a fixed-field
  order. Subtraction over the subgroup lattice isolates generators.

Take $S$ to consist of those $\chi$ with $2d$ distinct nontrivial
powers $\chi^{\pm2^{j f/d}}$, $0\le j<d$. Conjugation preserves their
orders since every upper triangular element with distinct diagonal
entries is conjugate to its diagonal part. Thus $w_\chi>0$ for any
$\chi\in S$ forces $m\ge d(q+1)$. Counting only $S$ gives the bound
with $|S|$ in place of $\varphi(q-1)$. The signed exponents are
distinct and nonzero modulo $q-1$ by
[BinaryPowers.lean](BinaryPowers.lean), so $S$ contains every
faithful character.

## Direct powers and wreath products

Let $q$ be even. Suppose $G=\mathrm{SL}_2(\mathbf F_q)^r$ acts
faithfully on $M$. Suppose also that permuting the $r$ entries of
any $g\in G$ yields a conjugate automorphism of $M$. This holds, for
instance, if $M$ admits the full wreath product with $S_r$.

[WreathDensity.lean](WreathDensity.lean) gives

$$
\liminf_{X\to\infty}
\frac{N_{M,\ge r! (q+1)^r}(X)}{N_M(X)}
\ \ge\
\left(\frac{q+1}{2q(q-1)}\right)^r
\prod_{j=0}^{r-1}(q-2-2j)
\qquad (2r\le q-2).
$$

For fixed $r$ the lower bound tends to $2^{-r}$. At $q=8$ and $r=2$
it is $243/1568$ for zeros of order at least 162.
The degree comparison in this application uses ordinary complex
character theory. Restriction to $G$ gives the upper bound $r!(q+1)^r$
on the degree of any irreducible representation of the wreath product,
by inducing one constituent back up. Take a tensor product of $r$
pairwise inequivalent principal series of degree $q+1$ from the
$(q-2)/2$ available. Its conjugates under the $r!$ permutations are
pairwise inequivalent, so induction gives an irreducible representation
attaining this degree.

[Slices.lean](Slices.lean) proves that taking a linear-character
coefficient in one factor preserves the positivity needed in the other
factors. [ProductCharacters.lean](ProductCharacters.lean) iterates
the single-factor bound. Every element of $\mathrm{SL}_2(\mathbf F_q)$
is conjugate to its inverse, so permuting and independently inverting
coordinates does not change the order detected by a tuple of linear
Borel characters. [SignedTuples.lean](SignedTuples.lean) counts the
tuples with $2^r r!$ distinct images. Their weighted contribution yields
the displayed formula. Neither the irreducibility argument nor any
analytic properties of the induced higher-degree factors enter the
Lean proof.

## A bound for distinct zeros and primitive subfield actions

For even $q$ and $G=\mathrm{SL}_2(\mathbf F_q)$ acting faithfully on $M$,
[EvenDistinct.lean](EvenDistinct.lean) gives

$$
\limsup_{X\to\infty} \frac{N_M^{\mathrm{distinct}}(X)}{N_M(X)}
\le \frac{q^2}{|G|},
\qquad
\liminf_{X\to\infty} \frac{N_{M^H,\ge n+1}(X)}{N_{M^H}(X)}
\ge 1-|H|\left(\frac n q+\frac{1}{|G|}\right).
$$

The second estimate holds for every subgroup $H$ and has positive
right hand side whenever $1\le n$ and $n|H|<q$.
[EvenConstituent.lean](EvenConstituent.lean) and
[SubfieldDensity.lean](SubfieldDensity.lean) show that
the permutation representation on $G/H$ then has a constituent
of multiplicity at least $n+1$.

The proof uses the translation subgroup $U$ of order $q$. Write $m,a,b$
for the orders at the same point for $M,M^U,M^G$. The quotient
$w=(m-a)/(q-1)$ is a nonnegative integer. When it vanishes, all
intermediate orders equal $m$. Thus $w+b$ counts every distinct zero
at least once. Moreover $nw+b$ dominates the order for $M^H$ at every
point where that order is at most $n$. Summing these inequalities
gives both bounds.

For $q=a^r$ with $r\ge 3$ consider $H=\mathrm{SL}_2(\mathbf F_a)$.
Take $n=\lfloor(q-1)/(a^3-a)\rfloor$. For $r=3$ this gives
multiple zeros of lower proportion at least $(aq-1)/(q^2-1)$,
including $17/273$ at $a=4$. For $a=4$ and $r=5$ the order threshold
is 18. If $a>2$ and $r$ is prime,
[SubfieldMaximal.lean](SubfieldMaximal.lean) proves that $M^H/M^G$
is primitive and nonnormal.

The maximality proof recovers a field from the translations in an
overgroup. For a matrix $g$ with lower left entry $c\ne0$,
[TraceExtraction.lean](TraceExtraction.lean) first extracts the
translation of parameter $\operatorname{tr}(g)/c$. After translating
$g$ to trace zero, its product with the unit translation has odd
order and its square belongs to the subgroup. This recovers the
product itself. Scaling by a ground-field diagonal matrix separates
the two diagonal entries in the trace quotient. Applying the result
to lower translations gives inversion, and
[TranslationField.lean](TranslationField.lean) obtains all the
field operations.

## Every stabilizer in even characteristic

[EvenAll.lean](EvenAll.lean) proves the assertion of Hu, Kaneko, Martin
and Schildkraut Conjecture 6.1 for every subgroup of
$G=\mathrm{SL}_2(\mathbf F_q)$ with $q$ even. The center is trivial,
so this is the even-characteristic projective family. Suppose $G$
acts faithfully on $M$. If the complex permutation representation
on $G/H$ has a repeated irreducible constituent, then

$$
\liminf_{X\to\infty}
\frac{N_{M^H,\ge 2}(X)}{N_{M^H}(X)} > 0.
$$

The result is unconditional. Here $H$ can have any order, and the
action need not be primitive. [EvenCriterion.lean](EvenCriterion.lean)
also gives three equivalent tests.

* The permutation representation has a repeated constituent.
* Some coset of $H$ contains no solution of $x^2=1$.
* Either $|H|<q$, or up to an automorphism of $G$ one has
  $U\le H<B$, where $U$ is the translation group and $B$ is the
  upper triangular group.

The two alternatives in the last test give explicit lower bounds
$1-|H|q^2/|G|$ and $1-|H|/|B|$, respectively.

For the second alternative write $C=H\cap T$ with $T$ diagonal.
The affine character identities for $C$ and $T$ reduce modulo two
to $P_H-P_B\equiv P_C-P_T$, where $P_J$ denotes the coset character.
Adjoining the same reflection to each of $C,T$ shows that $P_C-P_T$
is twice a difference of permutation characters. Consequently
$\operatorname{ord}\zeta_{M^H}$ and $\operatorname{ord}\zeta_{M^B}$
have the same parity at every point of the strip. Wherever the former
order is one, the latter is at least one. The zero-count asymptotics
give the claim. The same parity computation for the representation
multiplicities forces a repetition by comparison of dimensions.

The proof of exhaustiveness is elementary. If every coset contains
a solution of $x^2=1$, every pair of cosets can be interchanged.
All equivariant matrices are then symmetric, which implies
multiplicity one by [Gelfand.lean](Gelfand.lean). Assume $|H|\ge q$.

* In odd order, conjugation on the commuting classes of nonidentity
  elements forces $H$ to be abelian. A coset $gH$ missing the solutions
  would give an injection $x\mapsto\operatorname{tr}(x)/
  \operatorname{tr}(gx)$ from $H$ to the field, impossible by parity.
* If an involution has centralizer of order two in $H$, its conjugacy
  class has size $|H|/2$. Its complement is an abelian subgroup inverted
  by that involution. For $|H|>2$ the trace bound on centralizer size
  implies that this subgroup is a full torus.
  [TorusReflection.lean](TorusReflection.lean) constructs the required
  coset representatives by normalizing the difference of two conjugate
  matrices or the difference with the inverse.
* Otherwise normalize one involution to the unit translation. If $H$
  moves infinity it has two independent translations. After changing
  the origin, [OppositeGroup.lean](OppositeGroup.lean) identifies $H$
  with a subfield group. The size condition forces field degree at most
  two. [QuadraticKernel.lean](QuadraticKernel.lean) gives an invertible
  ground-field solution of the trace equation in these degrees.
* In the upper triangular case the fixed point sum for the action on
  the affine line is $q+|H|-|H\cap U|$. For $|H|\ge q$ the orbit count
  forces $U\le H$. The full Borel satisfies the coset test for
  multiplicity one.

## Multiple zeros in non-Galois extensions

Now take $G=\mathrm{PSL}_2(\mathbf F_q)$ acting faithfully on $M$, with
$q\equiv7\pmod8$. Use the projective images of $B,T,D$ above, let $U$
be the translation subgroup, and put $L=M^D$. Then
[OddDensity.lean](OddDensity.lean) gives

$$
\liminf_{X\to\infty}\frac{N_{L,\ge 2}(X)}{N_L(X)}
\ \ge\ \frac{q-1}{2q}.
$$

In this action $D$ stabilizes an unordered pair on the projective line.
For $q\ge23$ it is maximal, so $L/M^G$ has no intermediate fields
apart from its endpoints. This is the primitive setting singled out
in the discussion of Conjecture 6.1 of Hu et al. For the classical
maximality statement see [Giudici, Theorem 2.2](https://arxiv.org/abs/math/0703685).
The density estimate itself includes $q=7$ and does not use maximality.

Write $t=(q-1)/2$ and let $V$ be a Klein four subgroup.
[OddCharacters.lean](OddCharacters.lean) proves

$$
2P_1+2tP_B=2P_U+2tP_T,\qquad
6P_D+P_1=3P_T+4P_V.
$$

For the first identity one cancels the upper triangular matrices with
distinct eigenvalues. For the second, the three involutions in $V$ are
conjugate to each element of $D\setminus T$ by [the trace-zero
calculation](TraceZero.lean). [FixedAction.lean](FixedAction.lean)
transports these identities to the zeta orders of the given fixed fields.

Eliminating $m_1$ gives

$$
3(2m_D-m_U-m_B)=4(m_V-m_U)+(3-t)(m_T-m_B).
$$

Since $t\equiv3\pmod4$, this forces $4\mid 2m_D-m_U-m_B$.
At a simple zero of $\zeta_L$ in the open strip we therefore have
$m_U+m_B\ge2$. The total contribution from such zeros is at most
$(N_{M^U}(X)+N_{M^B}(X))/2$. The ratio of this upper bound to $N_L(X)$
tends to $(q+1)/(2q)$ by the field degrees. This proves the claimed
lower bound on the complementary count.

[Constituents.lean](Constituents.lean) checks the representation-theoretic
hypothesis of Conjecture 6.1 in the same family. Apply the congruence to
the multiplicity of each complex irreducible constituent in place of
the order of a zero. The degree of $2P_D-P_U-P_B$ is positive, so
some irreducible occurs in this virtual character with coefficient at
least four. Its multiplicity in $P_D$ is at least two.

[Maximal.lean](Maximal.lean) and [NonGalois.lean](NonGalois.lean) give
a direct proof of primitivity for $q\ge23$. In the inverse image of
a putative proper overgroup of $D$, take a matrix $g$ outside the
monomial subgroup. Write $a,d$ for its diagonal entries and $u$ for
the product of its off-diagonal entries. An elementary-matrix argument
and a double-coset calculation restrict all such products, including
those for monomial matrices, to $0,-1,u,-1-u$. For the matrices
$g\operatorname{diag}(x,x^{-1})g$, this product is $u(ax+d/x)^2$.
Each value occurs at most four times, so $q-1\le16$, a contradiction.

## Unbounded multiplicities in tetrahedral fixed fields

Now take $G=\mathrm{PSL}_2(\mathbf F_q)$ with $q\equiv13\pmod{24}$.
[TetrahedralDensity.lean](TetrahedralDensity.lean) constructs a subgroup
$H$ of order twelve, generated by two commuting involutions and a
rotation cycling the three nonidentity elements of their four group.
For $L=M^H$ we obtain

$$
\begin{aligned}
\liminf_{X\to\infty}
\frac{N_{L,\ge \lfloor q/24\rfloor+1}(X)}{N_L(X)}
  &\ge \frac{q-1}{2q},\\
\liminf_{X\to\infty}
\frac{N_{L,\ge \lfloor q/48\rfloor+1}(X)}{N_L(X)}
  &\ge 1-\frac{13}{q}.
\end{aligned}
$$

For instance at $q=157$ the first bound gives order at least seven
for at least $78/157$ of the zero mass in the limit inferior. The
second gives order at least four for at least $144/157$. The proof
also exhibits a lower bound of $\lfloor q/24\rfloor+1$ for the
largest multiplicity of an irreducible in $P_H$.

Here is a general form of the argument. Write $h=|H|$, $t=|T|$.
Suppose the nonidentity elements of $H$ partition into $k$ pieces,
each given by the nonidentity elements of a subgroup $C_i\le T$
up to conjugation. We only need this equality of class sums.
By [Affine.lean](Affine.lean), for any $C\le T$,

$$
 |C|P_C+P_U=P_1+|C|P_{UC}.
$$

Indeed every element of $Uc$ for $c\in C$ other than the identity
of $C$ is conjugate to $c$ by a translation. Hence

$$
 hP_H+kP_U=P_1+\sum_i |C_i|P_{UC_i}.
$$

Denote the orders at the same point for $M,M^U,M^H$ by $m,a,l$.
The case $C=T$ of the first formula gives $t\mid m-a$.
The second yields $m\le hl+ka$. If $l\le n$, $hn<t$ and $k\ge1$,
then $(t-hn)m\le(kt-hn)a$. To see this in the only interesting
case $m>a$, use $m-a\ge t$ to eliminate the constant $hn$ in
$m\le hn+ka$. Thus for $d=t-hn$ and $b=kt-hn$,

$$
 dh\,l\,\mathbf 1_{l\ge n+1}\ \ge\ dm-ba.
$$

[ToralDensity.lean](ToralDensity.lean) sums this inequality to obtain
the lower proportion $1-b/(dq)$. The same character identities apply
to the multiplicity of any irreducible. If every such multiplicity
in $P_H$ were at most $n$, the degree inequality would give $dq\le b$.

[Rotation.lean](Rotation.lean) and [TetrahedralPieces.lean](TetrahedralPieces.lean)
supply three cyclic subgroups of order two and four of order three,
all conjugate into $T$. Then $t=(q-1)/2$ and $k=7$. At
$n=\lfloor q/24\rfloor$ the gap $d$ is six, which gives the first
bound. At $n=\lfloor q/48\rfloor$ we have $b\le13d$.

For prime $q$ with the additional condition $q\equiv2,3\pmod5$,
[TetrahedralMaximal.lean](TetrahedralMaximal.lean) proves that $H$
is maximal and that $L/M^G$ is primitive and non-Galois.
For an overgroup of $H$ there are two possibilities.

* If it contains a nonidentity unipotent, conjugate that element to
  a translation. It generates all translations over a prime field.
  The two involutions have no common eigenline, so at least one moves
  infinity. This generates the whole group.
* Otherwise let the overgroup act on trace-zero matrices of determinant
  one or a fixed nonsquare. Every nonidentity element fixes exactly two
  such matrices. No orbit can have fewer than three elements, since the
  rotations of order three would fix it pointwise and so would both
  involutions. [Exceptional.lean](Exceptional.lean) uses orbit counting
  to show that the only possible orders are 12, 24 and 60.
  The congruences exclude the last two by Lagrange's theorem.

## Doubling the threshold

For $q\equiv1\pmod4$ let $C$ be the index-two subgroup of $T$, and
let $V,W$ be the corresponding and full dihedral subgroups.
All the reflections in both groups belong to a single conjugacy class.
[TorusParity.lean](TorusParity.lean) cancels their contributions to give

$$
 2P_V+P_T=2P_W+P_C.
$$

Put $e=m_{UC}-m_{UT}$. This is nonnegative because the two affine
fixed fields form a quadratic extension. Combining the last identity
with the two affine identities for $C$ and $T$ gives

$$
 m-a-te=2t(m_V-m_W-e).
$$

Thus the previous argument works with $m'=m-te$ and the doubled
modulus $2t=q-1$. The sum of $te$ costs only $1/q$ of the total mass
asymptotically. With $d=2t-hn>0$ and $b=2kt-hn$ the lower proportion
in $M^H$ at order $n+1$ is now at least $1-(b+d)/(dq)$.
[Counting.lean](Counting.lean) records main terms for signed sums
of zero counts, and [RefinedDensity.lean](RefinedDensity.lean)
proves the bound.

* With $H=1$, $k=1$ and $n=q-2$, [OddRegular.lean](OddRegular.lean)
  gives a lower proportion of $1-2/q$ at order $q-1$ in the top field.
* For every $q\equiv1\pmod{12}$ the tetrahedral construction applies.
  The two bounds in [TetrahedralRefined.lean](TetrahedralRefined.lean)
  are
  $$
  \begin{aligned}
  \liminf_{X\to\infty}
  \frac{N_{L,\ge \lfloor q/12\rfloor}(X)}{N_L(X)}
    &\ge \frac{q-3}{2q},\\
  \liminf_{X\to\infty}
  \frac{N_{L,\ge \lfloor q/24\rfloor+1}(X)}{N_L(X)}
    &\ge 1-\frac{14}{q}.
  \end{aligned}
  $$
  For instance $q=157$ gives $77/157$ at order thirteen and $143/157$
  at order seven in a primitive non-Galois extension.
  [RefinedConstituent.lean](RefinedConstituent.lean) also proves
  that an irreducible occurs at least $\lfloor q/12\rfloor$ times
  in $P_H$. Here $e$ is a difference of dimensions of invariant
  spaces and the same proof works with degrees in place of counts.

## The remaining odd fields

When $q\equiv3\pmod4$ the split torus has odd order. Write
$m,a,b,c,d$ for the zeta orders in $M$ and the fixed fields of
$U,B,T,D$ respectively. Define $w=d$ for $q\equiv7\pmod8$ and
$w=c-d$ for $q\equiv3\pmod8$. These are the two factors from the
quadratic extension $M^T/M^D$, so $0\le w\le c$ at nontrivial zeros.
Their counts have identical main terms.

The same two relations used for the dihedral fixed field give
$m=a+t(c-b)$ and force one of $2w-a-b$ and $2w-a-3b$ to be divisible
by four. In either case $a+b$ is even. If $2w-a-3b>0$, then
$2(c-b)>a+b$, forcing $c-b\ge2$ unless $a=b=0$. In the latter case
$w$ is positive and even, so $c\ge2$ as well.
Hence $m\ge2t=q-1$ whenever $2w-a-3b>0$.

[OddComplement.lean](OddComplement.lean) and [OddAll.lean](OddAll.lean)
sum $t(2w-a-3b)\le2m\,\mathbf 1_{m\ge q-1}$ to give
$$
 \liminf_{X\to\infty}\frac{N_{M,\ge q-1}(X)}{N_M(X)}
 \ \ge\ \frac{q-5}{4q}.
$$
Together with the index-two argument this holds for every odd $q$
and is positive for $q\ge7$. This reaches $q-1$ in odd characteristic,
leaving the larger degrees $q$ and $q+1$ in Conjecture 6.2 open in
general.

## Odd projective general linear groups

Suppose now that $M$ has a faithful action of $\mathrm{PGL}_2(\mathbf F_q)$,
where $q>3$ is odd. [ProjectiveZeros.lean](ProjectiveZeros.lean) gives
the following lower proportions at **order at least $q+1$**.

| Hypothesis | Weighted lower proportion |
| --- | --- |
| $q\equiv1\pmod4$ | $1/q$ |
| $q$ a power of three | $(q-3)/(q(q-1))$ |

Both hypotheses give the separated count and short-interval mass stated
above, now for $M$. The proof of `Odd.frequent_irreducible` treats
every irreducible degree. The larger group matters here. For instance,
the argument uses the conjugacy of all nonidentity translations in
$\mathrm{PGL}_2$, which need not hold in $\mathrm{PSL}_2$.

Let $U$ be the translations, $C$ the square dilations, and $B=CU$.
These last two are the split torus and Borel of $L=\mathrm{PSL}_2$.
Write $m$ for the upstairs order and $a,c,b,\ell$ for the orders in
the fixed fields of $U,C,B,L$. At each point of the open strip,
[ProjectiveOrders.lean](ProjectiveOrders.lean) gives

$$
m=a+(q-1)w,\quad c=b+2w,\quad 0\le b\le a,\quad 2\mid a-b
$$

for a nonnegative integer $w$. The two Frobenius subgroups with
kernel $U$ give the first two relations. The outside coset of $C$
in its dihedral extension consists of conjugate reflections, giving
$c\equiv m\pmod2$.

When $q\equiv1\pmod4$, let $e$ be the order for the involution
in $C$ and $n$ the order for a nonsplit torus of $L$. The two
torus averages satisfy

$$
 c+n=4w+2\ell.
$$

[TraceFibers.lean](TraceFibers.lean) counts matrices of a given trace
in $\mathrm{SL}_2$. For each trace, the characteristic roots lie in
the split or the norm-one torus, with both tori contributing at
traces $\pm2$. Separating the central matrices from the other matrices
at those two traces gives the [average identity](TraceAverages.lean)
and hence [the relation for orders](ProjectiveSums.lean).

The involution inverts the nonsplit torus, giving $m\le2e+n$.
The affine comparison gives $m-a\le2(e-b)$. Thus
$d=b+m-2e-2\ell$ is at most both $a-b$ and $2w$. If $d>0$, then
$a\ge2$ by parity and $w\ge1$, so $m\ge q+1$. The same bounds
give $(q+1)d\le2m$. Summing this minorant with its degree weights
gives the [first bound](SquareOrders.lean).

In characteristic three, a nonzero translation rotates the three
involutions of a Klein four group. The [tetrahedral comparison](TetrahedralRotation.lean)
bounds $a$ above by the order $r$ for the Weyl involution. Since
$2r-m\le c$, the case $w=0$ forces $a=b$. Consequently $a-b>0$
again forces $w\ge1$ and $a\ge2$. Summing the minorant $a-b$ gives
the [second bound](TernaryOrders.lean).

### Why the threshold is the maximum degree

[ProjectiveDegree.lean](ProjectiveDegree.lean) proves that the largest
complex irreducible degree is $q+1$ for every odd $q>3$. Here $m,a,b$
stand for the dimensions of the representation and its $U$- and
$B$-invariants. If $a>0$, some line of $U$-invariants is stable under
the full affine group. Frobenius reciprocity bounds $m$ by its index
$q+1$. If $a=0$, the indicator bound gives $m\le q-1$.

For the latter bound, the [square-map calculation](ProjectiveSquare.lean)
uses $A\mapsto[A+I]$ for $A\in\mathrm{SL}_2$ of trace different
from $-2$. Its square is $[A]$, and its image consists of all classes
of nonzero trace. Subtracting the exceptional trace fiber in
[ProjectiveIndicator.lean](ProjectiveIndicator.lean) gives the indicator
$\dim V^L+(m-a)/(q-1)$. Finally, $|U|<|B|$ forces an irreducible
with $a>b$. Parity implies $a\ge2$, and triviality on $U$ would imply
triviality on $B$ by normal generation. The positive drop $m-a$ is
therefore at least $q-1$, giving equality in the index bound.

## Arbitrary stabilizers

A general form of the argument applies to every finite group $G$
containing subgroups $C,U$ such that $C$ normalizes $U$ and each
nonidentity element of $C$ acts without fixed points on
$U\setminus\{1\}$. Put $t=|C|$ and $q=|U|$. For **any** subgroup
$H\le G$, put $h=|H|$ and $L=M^H$. Then for $0\le n\le t$,

$$
 \liminf_{X\to\infty}\frac{N_{L,\ge n+1}(X)}{N_L(X)}
 \ \ge\ 1-\frac{h\big(n(q-1)+t\big)}{tq}.
$$

In particular, when $G$ contains $\mathrm{PSL}_2(\mathbf F_q)$ use
the projective split torus and translations in that subgroup. The
lower bound becomes $1-h(n+1)/q$ for even $q$ and $1-h(2n+1)/q$
for odd $q$. The subgroup $H$ can intersect the Frobenius subgroup
arbitrarily. Whenever the general bound is positive, the permutation
character on $G/H$ has a complex irreducible constituent with
multiplicity at least $n+1$.

Here is the proof. [Frobenius.lean](Frobenius.lean) gives
$t P_C+P_U=P_1+tP_{CU}$ by using the bijective commutator map on $U$.
Writing $m,a,l$ for the zeta orders of $M,M^U,L$ gives $t\mid m-a$.
The Aramata–Brauer inequality $l\le m$ is proved in
[Aramata.lean](Aramata.lean) by restricting a Heilbronn character
to cyclic subgroups and bounding its average. If $l\le n$ then

$$
 t l \le n m+(t-n)a.
$$

Indeed this follows from $l\le m$ for $m\le a$, and from $m\ge t$
for $m>a$. Thus $tl-nm-(t-n)a\le tl\,\mathbf 1_{l\ge n+1}$ everywhere.
Summing gives the claimed bound in
[FrobeniusDensity.lean](FrobeniusDensity.lean).
[FrobeniusConstituent.lean](FrobeniusConstituent.lean) makes the
parallel argument with dimensions of invariant subspaces.

## Rigidity and Artin holomorphy at low orders

In even characteristic, let $G=\mathrm{SL}_2(\mathbf F_q)$ act
faithfully on $M$. If $0<\operatorname{Re}s<1$ and
$m=\operatorname{ord}_s\zeta_M<q-1$, then

$$
 \operatorname{ord}_s\zeta_{M^H}=m\qquad(H\le G).
$$

For a Galois extension $M/K$ with this group, any complex representation
$\rho$ of $G$ and any finite set $S$ of omitted primes, this gives the
exact order

$$
 \operatorname{ord}_s L^S(s,\rho)=m\dim V^G.
$$

In particular every Artin factor is holomorphic there, and every
factor with no invariants is nonzero. The criterion applies on the
critical line, including the central point. It gives no assertion
of holomorphy at orders $m\ge q-1$.

The proof uses the classical local Heilbronn character
$\theta_s=\sum_\chi \operatorname{ord}_s L(s,\chi)\,\chi$.
For background on low-order criteria see
[Wong](https://www.math.nsysu.edu.tw/~pjwong/stuff/LowOrderZero.pdf).
For the group-theoretic perspective on kernels of restrictions see
[Ginsberg](https://doi.org/10.1017/S0013091512000168).
Here is a direct proof that avoids any classification of minimal
counterexamples.

* Write $a=\operatorname{ord}_s\zeta_{M^U}$ for the translations $U$.
  The affine relation gives $(q-1)\mid m-a$ and $0\le a\le m$.
  Thus $a=m$ under the low-order hypothesis.
* Every element of $G$ is contained in some $D$ with a subgroup $C$
  of index two whose outside coset consists of involutions. In
  [StronglyReal.lean](StronglyReal.lean), an upper or lower translation
  reverses a nondiagonal matrix, and the Weyl element reverses a
  diagonal matrix. All involutions are conjugate. For $c,d$ the orders
  belonging to $C,D$, counting this conjugacy class gives
  $2(q-1)d+m=(q-1)c+qa$. Since $d\le c\le m$, the equality $a=m$
  forces $d=m$.
* The average of $\theta_s$ on $D$ is $d$ and each value has norm at
  most $m$. Therefore $\theta_s=m$ throughout $D$. These subgroups
  cover $G$, so all subgroup averages equal $m$. Pairing the constant
  character with $\rho$ gives the asserted order. See
  [Rigidity.lean](Rigidity.lean) and [ArtinOrder.lean](ArtinOrder.lean).
* [ArtinLocal.lean](ArtinLocal.lean) gives existence for the complex
  Euler factors and proves the formula for any meromorphic continuation
  in normal form whenever the base and top zeta orders coincide.
  [EvenArtin.lean](EvenArtin.lean) supplies the equality in this family
  and states the critical-line obstruction using any meromorphic
  continuation of the Dedekind zeta function.

The weighted zero count below $q-1$ in $M$ is bounded above by the
entire count in $M^G$. Thus [EvenOrders.lean](EvenOrders.lean) gives

$$
 \liminf_{X\to\infty} \frac{N_{M,\ge q-1}(X)}{N_M(X)}
 \ \ge\ 1-\frac1{|G|}.
$$

For example, at $q=4$ the bound is $59/60$ at order three, in addition
to $5/12$ at order five. More generally
[InvolutionDensity.lean](InvolutionDensity.lean) gives a lower
proportion of $1-h\big(n+(q-1-n)/|G|\big)/(q-1)$ for $M^H$ at order
at least $n+1$ for $n\le q-1$.

The basic arbitrary-stabilizer bounds also hold when the projective
group embeds into a larger group acting faithfully on $M$, with $H$
any subgroup of the larger group. See
[ProjectiveDensity.lean](ProjectiveDensity.lean). For $q\equiv1\pmod4$
the index-two correction improves that bound to
$1-h\big(n/(q-1)+1/q\big)$ at order at least $n+1$ for $n<q$.
See [SparseRefined.lean](SparseRefined.lean).

## Distinct zeros at the mean spacing

[Abundance.lean](Abundance.lean) gives a way to turn a positive lower
proportion **weighted by order** into a lower bound for **distinct**
zeros. By `onLine` in [CriticalOrders.lean](CriticalOrders.lean) all
nontrivial zeros of $\zeta_K$ lie on the critical line. For fixed $n$,
if the weighted lower proportion
of zeros of order at least $n$ is positive, at every sufficiently large
$T$ one can select at least $cT\log T$ such zeros up to absolute
height $T$, with all ordinates separated by at least $1/\log T$.
Here $c>0$ may depend on $K$ and $n$. The same argument bounds the
sum of squared orders by $O_K(T\log T)$.

Take $s=3/2+it$, and put $J_j(f,s)=(-1)^j(f'/f)^{(j)}(s)/j!$.
For $u=\log|f|$ we use the additive functional
[defined in Probe.lean](Probe.lean)

$$
100N\big(u(s+2)-u(s)+2u(-2)-2u(-1)\big)
+\operatorname{Re}\sum_{j=0}^{N-1}(N-j)
  \big(J_j(f,s)-J_j(f,s+2)\big).
$$

It vanishes on exponentials of affine functions. Applied to the
linear factor at $\rho=1/2+i\gamma$, it gives a nonnegative kernel
which is at least $N^2/4$ if $N|t-\gamma|\le1/2$.
[Kernel.lean](Kernel.lean) proves this by a triangular sum of powers
of $(s-\rho)^{-1}$. On finite products these estimates add.
[FlatLog.lean](FlatLog.lean) controls the zero-free remainder by
Cauchy estimates after removal of the affine part of its logarithm.

Write $M(t)$ for the total order in that short interval. Applying this
to the completed zeta function with its poles accounted for, shifting
the gamma factors by two, and truncating the logarithmic derivative
series gives, for $|t|\ge2$,

$$
N^2 M(t) \ll_K N\log(3+|t|) +
\left|\sum_{m\le e^{32N}} b_m m^{-it}\right|,
\qquad
b_m=\Lambda_K(m)(1-m^{-2})m^{-3/2}
\sum_{j=0}^{N-1}\frac{(N-j)(\log m)^j}{j!}.
$$

Here $\Lambda_K$ groups prime ideal powers by norm. The last sum in
$b_m$ is bounded by both $Nm$ and $N4^N m^{1/4}$. The latter pays
for the tail and the former, together with the simple pole of the
logarithmic derivative at one, gives $\sum b_m^2\ll_K N^4$.
See [Taper.lean](Taper.lean) and [Truncate.lean](Truncate.lean).

Take $N=\lfloor(\log T)/64\rfloor$ and sample at spacing $1/(64N)$.
For distinct $m,n$ the difference of the logarithms is at least
$e^{-32N}$ in absolute value, and at most $32N$. A geometric sum
therefore bounds the off-diagonal terms without aliasing.
[MeanSquare.lean](MeanSquare.lean) and [Energy.lean](Energy.lean)
give an $O_K(T\log T)$ bound for the sum of the squared cell counts.
Cauchy–Schwarz now forces $\gg_{K,n}T\log T$ occupied cells.
[Selection.lean](Selection.lean) keeps one parity class of cells and
one zero per retained cell, giving the claimed spacing.

## Every sufficiently high short interval

A global lower density by itself allows large gaps. The proof in
[ShortIntervals.lean](ShortIntervals.lean) uses the pointwise inequality
that produced the density bound. Write $m_K(z)$ for the order at a
nontrivial zero and zero elsewhere. A certificate in
[Certified.lean](Certified.lean) gives a rational linear combination
$m=\sum_i a_i m_{K_i}$ with $w=\sum_i a_i[K_i:\mathbf Q]>0$ such that

$$
m(z)\le \ell\,m_K(z)\,\mathbf1_{m_K(z)\ge n}
$$

for a fixed positive integer $\ell$. Negative values of $m$ are allowed.
[LocalMass.lean](LocalMass.lean) evaluates the signed sum against

$$
Q_N(y)=\operatorname{Re}\sum_{j=0}^{N-1}(N-j)(1+iy)^{-j-1}.
$$

With $N\to\infty$ and $4^N=o(\log t)$, the sum of
$m(\rho)Q_N(t-\operatorname{Im}\rho)$ divided by $N\log t$ tends to
$w/2$. Here one takes $t$ sufficiently large and then sums in every
sufficiently large disk, whose radius may depend on $t$.

For the normalization, [PoissonComparison.lean](PoissonComparison.lean)
compares the logarithmic increment from $1/2+a+it$ to $1/2+a+2+it$
with the kernel $a/(a^2+y^2)$ times $2+O(1/a)$. The first logarithmic
derivative compares Poisson sums at $a$ and $a+2$ with bounded error.
Taking arbitrarily large fixed even $a$ determines the leading term
at $a=2$. [LocalLimit.lean](LocalLimit.lean) then bounds the error in
passing to $Q_N$ by $O_K(N4^N+\log t)$.

Choose a sufficiently large fixed integer $k$ and put
$M=\lfloor\log\log t/(8k)\rfloor$, $N=kM$. By
[Vertical.lean](Vertical.lean), $0\le Q_N\le N^2$, and when
$M|y|\ge4$ we have

$$
M Q_N(y) \le 4\sum_{j=1}^M Q_j(y).
$$

[WindowBound.lean](WindowBound.lean) uses the shorter sums for $K$ to
bound the contribution outside the window by $O_K(M\log t)$. Increasing
$k$ makes this less than half the lower bound from the signed sum
after division by $\ell$. The bound $Q_N\le N^2$ now gives the claimed
total order inside the window.

## Irreducible degrees and the Gelfand model

[EvenMaximum.lean](EvenMaximum.lean) gives the statement with an
arbitrary complex irreducible of the even group as input. For $q>2$
the maximum degree is exactly $q+1$. The Lean proof also computes
the degree sum appearing in the distinct-zero estimate.

Write $d$ for the degree, $a$ for the dimension of translation
invariants, and $z$ for that of group invariants. Averaging the
alternating part of the tensor square in [Indicator.lean](Indicator.lean)
gives the Frobenius–Schur upper bound. Outside the $q^2$ solutions of
$g^2=1$ the square map permutes the elements, by odd order.
[SquareSum.lean](SquareSum.lean) then evaluates the indicator as
$z+(d-a)/(q-1)$. The Frobenius relation gives integrality, and the
translations normally generate the whole group. It follows that

$$
d+(q-1)z=q-1+a.
$$

Thus every irreducible occurs once in the Gelfand model given by the
difference of the regular and translation coset representations divided
by $q-1$, plus the trivial representation. In particular the degree sum
is $q^2$. Twice the dimension of dihedral invariants equals $a$ plus
the dimension of Borel invariants. The dihedral subgroup is
multiplicity-free, so $a\le2$. For $q>2$ the larger index of the
dihedral subgroup forces a constituent with $a=2$ and no Borel
invariants. This attains $d=q+1$.

## Full multiplicity in every intermediate field

[AllMultiplicities.lean](AllMultiplicities.lean) proves
`Split.constituent_density`. For every $H\le G=\mathrm{SL}_2(\mathbf F_q)$
in even characteristic and every complex irreducible $V$, write
$n=\dim V^H$. Then

$$
\liminf_{X\to\infty}
\frac{N_{M^H,\ge n}(X)}{N_{M^H}(X)}>0.
$$

This recovers the Galois threshold by taking $H=1$ and gives the full
permutation multiplicity in the non-Galois case, even when it grows
with $q$. The proof uses no location hypothesis on the zeros.

Here is the argument for $n\ge2$ and $q>2$. Put $h=|H|$ and let $j$
count the involutions in $H$. For a class function $v$ let $a_J$ denote
its average on $J$, and put $w=(v(1)-a_U)/(q-1)$. The two applications
are the character of $V$ and the local Heilbronn character at a zero.
In the latter case $a_J$ is the order for $M^J$.

[TwoTori.lean](TwoTori.lean) partitions the nonidentity semisimple
elements of $H$ using their centralizers in $H$. Each such centralizer
$C$ of order $c$ is abelian, and its normalizer has order $c$ or $2c$.
Its conjugates account for $(c-1)/|N_H(C)|$ of the group. Distinct
orbits account for disjoint sets. Since $c\ge3$ and the identity is
left over, one can list the representatives as $C,D$, counting an
orbit twice if its normalizer equals the centralizer, and filling an
empty position with the trivial group. Writing $d=|D|$, this gives

$$
h(1/c+1/d)=2(1+j),\qquad
2h a_H=h(a_C+a_D)-2jqw .
$$

For the character of $V$ we have $w=1$. If $C$ lies in a split torus,
it yields an affine subgroup $U\le K\le B$ with
$a_C=(q-1)w/c+a_K$ in both applications. If both tori split, write $K,J$
for their affine subgroups. The two affine multiplicities for $V$ are
at most two and have equal parity. When their sum is at most two,
the difference of the orders for $M^B$ and $M^G$ detects enough zeros.
Otherwise both multiplicities are two. Then $K$ and $J$ each fix all
of $V^U$, and their join $L$ is proper in $B$. The difference of the
orders for $M^L$ and $M^B$ works by parity. In both cases the difference,
when positive, forces order at least $n$ and is bounded above by that
order. See [SplitDensity.lean](SplitDensity.lean).

If $C$ does not split, [NonsplitMultiplicity.lean](NonsplitMultiplicity.lean)
proves $c\dim V^C\le q+1$. Apply the same partition to the whole
group and the squared absolute character. The split and nonsplit
maximal tori have orders $q-1$ and $q+1$. The sum of the two squared
restriction norms is $2(\dim V+\dim V^U)$. The split torus contributes
at least $\dim V+2\dim V^U$ by $r^2\ge3r-2$ on integer multiplicities.
Thus restriction to the nonsplit torus is multiplicity-free.

When only $D$ splits, [MixedSizes.lean](MixedSizes.lean) proves $d<c$
by counting involutions over their fixed points. Substitution then gives
$h(n-1)\le q+(h/2)(1/c-1/d)<q$. When neither splits, the bound is
$h(n-1)\le q+1+j-h<q$. The fixed-field estimate applies in either
case. For $q=2$ the sum of squares of the irreducible degrees is six,
so the result at threshold two already suffices.
