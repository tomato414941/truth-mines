# Marcus–de Oliveira, complex order four (early review)

**Target, not a proved theorem.** `Questions.lean` states the unrestricted complex order-four conjecture as `OrderFourConjecture`. For arbitrary complex eigenvalue quartets and arbitrary unitary transition matrix, the determinant must lie in the **real** convex hull of the 24 permutation products. No assumption of real, circular, distinct, or disjoint spectra occurs in the target. The target is a proposition, not an axiom.

This is an independent formalization route, not a claim of priority for order four. [Zheng, Theorem 1.1](https://www.researchgate.net/publication/416773999_The_Marcus-de_Oliveira_conjecture_for_n_4) claims precisely that result and uses supporting contacts on the cone of eight-point invariants. We have not independently certified all of that proof. [Asiryan](https://arxiv.org/abs/2612.28466) treats real normal matrices, not all complex quartets. [Drury and Cload](https://doi.org/10.1016/0024-3795(92)90319-6) rule out a stronger polynomial/common-weights approach; a failure of fixed weights is not a counterexample here.

## What the Lean files currently check

`Flattening.lean` verifies the determinant and anticommutation identities of the three traceless two-by-two matrices attached to a quartet. It then gives explicit rectangular matrix factorizations: the polarized determinant Gram matrix of any list of two-by-two complex matrices has complex rank at most four, and its entrywise real part, after any complex phase, has real rank at most eight. In particular the real nine-by-nine Gram determinant vanishes for the nine columns constructed from *any two spectral quartets*, without a genericity hypothesis. `Coordinates.lean` verifies the signed sums of the actual permutation products for the two coordinate blocks and their nine cyclic relabelings. No theorem in these modules assumes the target.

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

The diagonal coefficient uses the axis determinants. A mixed term with a common row or common column vanishes by tracelessness and anticommutation. For distinct rows and columns, the polar determinant of $Y_iX_j,Y_kX_l$ is $\operatorname{tr}(Y_iY_kX_lX_j)$, producing the signed complementary cofactor. Thus the complex Gram matrix is $4\Delta L(g)$. When $\Delta\ne0$ this transfers its rank bound to the height pencil; the polynomial rank identities extend to repeated eigenvalues by continuity. For a real projection, absorb the **complex** factor $\Delta$ into the phase. This calculation avoids the Hessian of the skew cubic. For the geometry of the original invariants and their secants, see [Howard–Millson–Snowden–Vakil](https://arxiv.org/abs/1103.5255).

## Strategy and outstanding mathematical step

1. Complete the Lean bridge from the signed permutation-product coordinates and the Gram matrix to the full linear pencil, including the exact scalar normalization, real projection, and repeated-root extension.
2. Use Cauchy–Binet and the canonical signed representation of squared minors to normalize a strict supporting separation. The gap coordinates satisfy $p_j\ge0$; physical excess masses $\beta_j\ge0$ and the negative mass $-h<0$ satisfy $\sum_j\beta_j p_j<h$. These must be the masses of **one unitary**, not arbitrary incidence-compatible values.
3. A genuinely spectral real height has at most four positive and four negative directions in the pencil. Prove that a physically strict separator is incompatible with this condition or with the remaining spectral identities. A concrete sufficient test writes the normalized pencil, after multiplication by its constant inverse, as $I+2\sum_j p_j A_j$. If a common $G\succ0$ satisfies $A_j^tG+GA_j+(\beta_j/h)G\succeq0$ for each of the thirteen directions, the strict budget makes the pencil invertible. A fixed metric works on an open region; such a metric has **not** been established in general. A separate boundary argument, when all six weak-minor gaps vanish, exhibits five negative directions on the symmetric three-by-three matrices. The general weak-minor-active region remains open on this route.

The formalized Gram statement alone does not prove the full pencil identity, the unitary/cap reduction, or the final exclusion. The purpose of this draft is early review of the unrestricted proof route, not merging these pieces as a resolution.
