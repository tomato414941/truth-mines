# Marcus–de Oliveira, complex order four (early review)

**Target, not a proved theorem.** `Questions.lean` states the unrestricted complex order-four conjecture as `OrderFourConjecture`. For arbitrary complex eigenvalue quartets and arbitrary unitary transition matrix, the determinant must lie in the **real** convex hull of the 24 permutation products. No assumption of real, circular, distinct, or disjoint spectra occurs in the target. The target is a proposition, not an axiom.

This is an independent formalization route, not a claim of priority for order four. [Zheng, Theorem 1.1](https://www.researchgate.net/publication/416773999_The_Marcus-de_Oliveira_conjecture_for_n_4) claims precisely that result and uses supporting contacts on the cone of eight-point invariants. We have not independently certified all of that proof. [Asiryan](https://arxiv.org/abs/2612.28466) treats real normal matrices, not all complex quartets. [Drury and Cload](https://doi.org/10.1016/0024-3795(92)90319-6) rule out a stronger polynomial/common-weights approach; a failure of fixed weights is not a counterexample here.

## What the Lean files currently check

`Flattening.lean` and `Coordinates.lean` verify the two-by-two axes, the spin Gram factorizations, and the signed sums of the 24 permutation products. `Pencil.lean` defines the nine-by-nine pencil **as a linear expression in those vertex values** and proves its exact entrywise identity with the Gram matrix after multiplication by the discriminant. `Affine.lean` checks linearity, constant shifts and real projections. `Definite.lean` proves that each positive or negative definite subspace has dimension at most four for distinct spectra, not just that the rank is at most eight. `Limits.lean` proves that the actual projected vertex pencil is singular for *all* quartets, including repetitions, and that a strict separator can be perturbed to distinct spectra without changing the unitary or direction. None of these lemmas assumes the target.

## How the lift connects the 24 vertices to the obstruction

Work in the difference convention by negating the second quartet. For a quartet $a$, put $r_i=(a_0-a_i)(a_j-a_k)$ for cyclic $(i,j,k)$ in $(1,2,3)$. For the split $0i\mid jk$, let $s,p$ and $t,q$ be the respective sums and products. Define

$$X_i=\begin{pmatrix}p-q&qs-pt\\s-t&q-p\end{pmatrix}.$$

Write $Y_i,r'_i$ for the other quartet. In cyclic order, $X_iX_j=-r_kX_k$, the reverse product has the opposite sign, and $\det X_i=r_jr_k$. The nine two-by-two columns are $Z_{ij}=r'_ir_jY_iX_j$.

Use the ordered tetrahedral vertices $(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)$. Let $R_\sigma$ carry vertex $i$ to vertex $\sigma(i)$, and let $J$ have rows $(0,1,-1),(-1,0,1),(1,-1,0)$. For heights $g_\sigma=\prod_i(a_i-b_{\sigma(i)})$, set $M=3\operatorname{avg}(g_\sigma R_\sigma)$ and $K=2\operatorname{avg}(g_\sigma J|R_\sigma|J^t)$, where the average is over all 24 permutations and $|R_\sigma|$ is entrywise. The coordinate formulas are

$$4M_{ij}=-\operatorname{tr}(Y_iX_j),\qquad 2K_{ij}=r'_ir_j.$$

For a three-by-three matrix $N$, let $\operatorname{cof}N$ mean the cofactor matrix, **without** transposition. The height pencil $L(g)$ has quadratic form

$$Q_g(N)=2\sum_{ij}M_{ij}(\operatorname{cof}N)_{ij}+\sum_{ij}K_{ij}N_{ij}^2.$$

Adding a constant to all heights changes neither $M$ nor $K$. Writing $\Delta=(\prod_i r_i)(\prod_i r'_i)$, the direct paper identity is

$$\det\left(\sum_{ij}N_{ij}Z_{ij}\right)=2\Delta\,Q_g(N).$$

The diagonal coefficient uses the axis determinants. A mixed term with a common row or common column vanishes by tracelessness and anticommutation. For distinct rows and columns, the polar determinant of $Y_iX_j,Y_kX_l$ is $\operatorname{tr}(Y_iY_kX_lX_j)$, producing the signed complementary cofactor. Thus the complex Gram matrix is $4\Delta L(g)$. When $\Delta\ne0$ this transfers its rank bound to the height pencil; the polynomial rank identities extend to repeated eigenvalues by continuity. For a real projection, absorb the **complex** factor $\Delta$ into the phase. For the inertia estimate, read off the four real coordinates of the first row of the summed two-by-two matrix. On the kernel of that map its determinant vanishes. A definite subspace injects into those four coordinates, so it has dimension at most four. To test a strict separation it suffices to use distinct spectra by `strict_separator_has_distinct_spectra`; division by a vanishing discriminant is never used. This calculation avoids the Hessian of the skew cubic. For the geometry of the original invariants and their secants, see [Howard–Millson–Snowden–Vakil](https://arxiv.org/abs/1103.5255).

`SpectralRectangles.lean` proves necessary matching-binomial constraints using one common imaginary profile for every row ordering and both independent swaps. If three rectangle vertices have real part `m` and imaginary parts `a,b,c` (the first the common corner), the fourth real-part excess times `m²+a²` is `−m(b−a)(c−a)`. Four distinct-eigenvalue matching vertices in one such rectangle cannot all have the same nonzero real part. At zero real part, if a corner is nonzero, both mixed four-mark orientations must vanish (their cross ratios are real when defined). `SpectralOrientation.lean` proves that the signed sum of the 24 squared projected heights equals `−2 ‖η‖² det V(a) det V(b)`, independently of the support offset, where the rows of `V` are `(1, Re z, Im z, |z|²)`. A nonzero signed moment now excludes the four-contact pattern without taking distinctness as a hypothesis. This excludes a class of contact patterns, not all putative separators.

## Physical reduction and outstanding mathematical step

[Gaps.md](Gaps.md) derives the thirteen-coordinate normalization from the squared minors of a *single* unitary, identifies the previously known 82-facet result used for coverage, and specifies all thirteen pencil matrices. It gives exact characteristic polynomials and a physical example for the open region excluded by the identity metric. The six-dimensional symmetric subspace and its restricted quadratic form are displayed separately for the W-free boundary; its five-negative-direction argument is not formalized.

`PhysicalCoordinates.lean` identifies the thirteen masses with the actual entries and minors of the orthogonal matrix of quaternion multiplication; `PhysicalAxes.lean` proves that a positive center forces a common strict ordering of the squared rotation diagonals on all three axes. `PhysicalCap.lean` gives an explicit sum-of-squares identity: the product of the three signed principal minors equals `h + 2 h² + R`, where `h` is the center and `R` is a sum of eight squares. In particular `h + 2 h² ≤ |n₁ n₂|`. `WeakGap.lean` uses the same identity to prove a bound with an active incident weak minor: if `s,w > 0` and `s + w ≤ 4 d s w`, the combined cost `d n² + w m² + s x²` is at least `h + 2 h²`, where `n,m,x` are a signed principal minor, an incident weak minor, and its endpoint diagonal entry. At a pair of opposite zero weak minors the half-weighted principal square already covers the center, with no sign hypothesis on the two rotations. These are constraints on actual quaternionic transitions, not a characterization of spectral heights or an unrestricted containment proof.

What remains is to prove that **every** physically realizable strict separator is incompatible with the spectral pencil or other spectral identities, especially when weak-minor gaps are active. The positive-metric test is only sufficient; it has not been proved for all unitaries. This is an early draft for that unrestricted problem, not a claim that an open region or a necessary invariant solves it.
