# From one unitary to the thirteen gap coordinates

This is the paper reduction used by the draft, not a claim to have excluded every strict separator. The facet list and the normalization of a bad center are prior work. The new pencil is applied **after** this reduction.

## Which quantities are physical?

Use zero-based indices throughout. For equal-sized subsets $I,J\subseteq\{0,1,2,3\}$ put
$\chi_{I,J}(\sigma)=1_{\sigma(I)=J}$. For one fixed unitary $U$, define a real functional $\Lambda_U$ using signed (not necessarily nonnegative) weights
$$
w_\sigma=\operatorname{Re}\frac{\operatorname{sgn}(\sigma)\prod_i U_{i,\sigma(i)}}{\det U}.
$$
Their sum is one. Summing over the permutations taking $I$ onto $J$ factorizes the determinant sum into two complementary minors; Jacobi's complementary-minor identity for a unitary gives
$$
\Lambda_U(\chi_{I,J})=\sum_\sigma w_\sigma\chi_{I,J}(\sigma)=|\det U[I,J]|^2.
$$
Expanding the vertex product in the two spectra gives a linear combination of the $\chi_{I,J}$. Cauchy–Binet gives **the same coefficients** for the actual determinant after replacing these indicators by their squared minors. Thus evaluating its projected vertex heights by $\Lambda_U$ evaluates the projected determinant. This neither claims nor needs nonnegative weights valid for all spectra.

If the determinant lies outside the convex hull, choose a direction and a constant between the projected determinant and the smallest projected vertex. The resulting real gap function $g$ is nonnegative on the permutations and $\Lambda_U(g)<0$. Constants do not change the pencil. The matrix and the direction can be held fixed while both quartets are perturbed to distinct entries; all 24 inequalities are strict and survive together. This last assertion is formalized in `Limits.lean`.

## The facet and its complete normalization

Number the permutations 0–23 in lexicographic order on the words $\sigma(0)\sigma(1)\sigma(2)\sigma(3)$. Consider the following thirteen vertices $j$, and use the displayed incidence function $\chi_j$ for each. Each such indicator is one on its own vertex and zero on the other twelve. Digits in a subset name its elements, not a decimal bit mask.

| $j$ | Type | $I\to J$ | $j$ | Type | $I\to J$ |
|---:|:---|:---|---:|:---|:---|
|4|S|$0\to0$|7|D|$01\to01$|
|8|S|$3\to3$|9|W|$12\to23$|
|10|W|$01\to13$|13|W|$01\to02$|
|15|S|$1\to1$|16|D|$02\to02$|
|17|W|$02\to12$|18|W|$12\to01$|
|19|S|$2\to2$|22|W|$02\to03$|
|23|D|$12\to12$||||

Set $F=(\sum_j\chi_j-1)/6$. It is one at the identity, one half at vertices $1,2,3,5,6,11,12,14,20,21$, and zero at the thirteen listed vertices. The fourteen functions $F,\chi_j$ are a basis of the incidence space: evaluating at these thirteen vertices and at the identity gives a triangular invertible matrix. The remaining incidences belong to their span; this can equally be checked by evaluating their unique interpolation on the other ten permutations.

The classification of the thirteen-dimensional minor polytope gives exactly 82 facets. The corresponding nonnegative rays are the 16 singleton indicators, 18 distinct double-minor indicators (complements agree), and the 48 relabelings of $F$. This is [Kovačec–Ribeiro, §1](https://arxiv.org/abs/1604.06112), not a new computational claim. For the explicit inequalities see [Zheng, Proposition 4.1](https://www.researchgate.net/publication/416773999_The_Marcus-de_Oliveira_conjecture_for_n_4); a related proof using the signed coordinates is [Asiryan, §3](https://arxiv.org/html/2612.28466v1). Earlier cone and incidence formulations include [Kovačec (1999)](https://doi.org/10.1016/S0024-3795(97)10004-0) and [Drury (2004), Proposition 4.1](https://journals.uwyo.edu/index.php/ela/article/download/263/263/263).

In particular, if any nonnegative gap has negative $\Lambda_U$-value, some relabeling of $F$ has negative value: $\Lambda_U$ is nonnegative on every minor indicator. Relabel to that orientation. Set
$$
\beta_j=|\det U[I_j,J_j]|^2,\qquad h=-\Lambda_U(F)=\frac{1-\sum_j\beta_j}{6}>0.
$$
To see why this one fixed cap suffices, expand the **original** separator in this basis:
$$
g=\alpha F+\sum_jg(j)\chi_j.
$$
Since all $g(j),\beta_j$ are nonnegative and $\Lambda_U(g)<0$, necessarily $\alpha>0$. After positive rescaling one has
$$
g/\alpha=F+\sum_j p_j\chi_j,\qquad p_j=g(j)/\alpha\ge0,\qquad\sum_jp_j\beta_j<h.
$$
There is no assumption that the original separator is an extreme ray. The physical coefficients $\beta_j$ are thirteen minors **of the same matrix**, not independent nonnegative coordinates.

## All thirteen pencil directions and a reproducible sufficient test

Let $P$ be the integer-normalized linear map `vertexPencil` in `Pencil.lean`. Explicitly set $H_0=P(F), H_j=P(\chi_j)$ for the table above, and $A_j=H_0^{-1}H_j/2$. Together with the twenty-four integer coefficients in `pairingEntry` and the eight in `signedEntry`, this specifies every entry of all thirteen matrices. $H_0$ has eigenvalues $12,-6,-6$ and three copies of each of $6\sqrt{2},-6\sqrt{2}$. Thus
$$
H_0^{-1} P(g/\alpha)=I+2\sum p_j A_j .
$$
If one positive definite real symmetric $G$ satisfies $A_j^tG+GA_j+(\beta_j/h)G\succeq0$ for all thirteen $j$, no kernel vector is possible: its real quadratic pairing with $G(I+2\sum p_jA_j)$ is at least $(1-\sum p_j\beta_j/h)x^tGx>0$. But the projected pencil of genuine spectral data is singular, including repeated entries (proved in `Limits.lean`).

For example take $G=I$. In each of the three following classes the characteristic polynomial of $A_j+A_j^t$ is proportional to the displayed polynomial. They follow directly by substituting the table into $P$; even simultaneous relabelings permute each class by orthogonal signed changes of coordinates.

|Type|Characteristic polynomial, up to its leading factor|Sufficient lower bound on $\beta_j/h$|
|:--|:--|:--|
|D|$x^5(x^2-2)(x^2-2x-1)$|$3/2$|
|S|$x^2(2x^2-4x-1)^2(16x^3-32x^2-14x+27)$|$1$|
|W|$x^5(x^2-2x-1)(2x^2-4x-3)$|$3/5$|

The eigenvalue estimates can be checked without rounding: after substituting $x=-3/2-y,-1-y,-3/5-y$ respectively, each factor has a fixed nonzero sign for $y\ge0$. A physical matrix satisfying all three estimates strictly is
$$
U=\frac1{\sqrt{13}}\begin{pmatrix}-1&2&-2&2\\2&1&2&2\\-2&-2&1&2\\-2&2&2&-1\end{pmatrix}.
$$
Here $169h=3$ and $169\beta_j=25,13,4$ for types D,S,W respectively. This is an open exclusion in the physical variables, **not** coverage of the full class.

## What remains

The positive-metric test is only sufficient. In the boundary calculation referred to in the README, the test subspace is the six-dimensional space $N=N^t$ inside the nine matrix coordinates; it is not the first four columns of a rank factorization. When $p_j=0$ for all six W indices, put $a_i=2p_{D_i}$ in axis order $D=(7,16,23)$. For the four singleton indices use $s_r=p_j$ at the fixed vertex $r$ ($r=0,1,2,3$); let $t_r$ be the ordered tetrahedron vertices of the README. On this subspace the pencil quadratic form, after division by six, is
$$
 2\langle B,\operatorname{cof}N\rangle+
 \sum_{\mathrm{cyc}(i,j,k)}a_i(n_{jj}-n_{kk})^2,\qquad
 B=\operatorname{diag}(1+2a_i)+\sum_r s_rt_rt_r^t .
$$
[WeakFreeFace.md](WeakFreeFace.md) proves on paper that all seven nonnegative parameters on this face are excluded after the orthogonal reduction: either the principal physical cost is already large enough, or the restricted pencil has five negative directions. The local scalar inequalities are kernel-checked; the matrix restriction and singleton monotonicity are not yet formalized. [CyclicFace.md](CyclicFace.md) excludes a complementary ten-parameter family: all six W prices are arbitrary, but the four singleton prices agree. [BorderReduction.md](BorderReduction.md) constructs a single three-dimensional rank-and-inertia test throughout the thirteen-parameter cone. The remaining goal is to exclude mixed W-active, unequal-singleton profiles that can arise from a strict physical violation, or construct a genuine counterexample.
