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
The bound tends to $1/2$ as $q$ grows. It says nothing about the
proportion among *distinct* zeros.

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
