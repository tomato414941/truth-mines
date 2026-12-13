# High multiplicities of Dedekind zeta zeros

This is work in progress on [Hu, Kaneko, Martin and Schildkraut,
Conjecture 6.2](https://arxiv.org/abs/2107.03269). The goal is a lower
density theorem for zeros of multiplicity at least $q+1$ when the
automorphism group of a number field contains $\mathrm{SL}_2(\mathbf F_q)$,
for even $q\ge4$. No assertion of that theorem is made at this checkpoint.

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
at least $q+1$ vanishing upstairs.

## Counting zeros

[ZeroProduct.lean](ZeroProduct.lean) estimates a three-point difference
of log moduli using a finite product over the zeros of an entire
function. Subtracting the affine part makes a subquadratic growth
hypothesis sufficient. [Tauberian.lean](Tauberian.lean) converts convergence
on the functions $t\mapsto\log(1+b/t^2)$ for every $b>0$ to convergence
on a sharp interval cutoff. The constant follows by integrating the
Stieltjes kernels on the positive half-line.
