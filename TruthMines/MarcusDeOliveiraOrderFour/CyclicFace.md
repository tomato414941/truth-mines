# The cyclic six-space and all six active weak prices

Use the price normalization of [Gaps.md](Gaps.md) after reducing to a real orthogonal transition. The spectra remain complex. The weak-free paper in [WeakFreeFace.md](WeakFreeFace.md) allowed all four singleton prices to differ but required zero weak prices. Here **all six weak prices may be arbitrary and independent**, with no size bound. The four singleton prices take a common value $s\ge0$, also unbounded; the three principal prices are arbitrary. No profile in this ten-parameter family is both physically violating and a genuine spectral gap.

## A common negative square for each weak direction

Take cyclic $(i,j,k)$ in $(1,2,3)$ and restrict the three-by-three matrix coordinate to
$$N=\begin{pmatrix}x_1&u_3&0\\0&x_2&u_1\\u_2&0&x_3\end{pmatrix}.$$
Write $a_i=2d_i$ where $d=(p_7,p_{16},p_{23})$, and use $(P_i,Q_i)=(p_{22},p_{17}),(p_9,p_{18}),(p_{13},p_{10})$. On this six-space the quadratic form of the vertex pencil divided by six is
$$
2(1+4s)\sum_{\rm cyc}x_jx_k+\sum_i a_i(x_j+x_k)^2
-\sum_i(1+a_i)u_i^2
-2\sum_i [P_i(x_i+u_i)^2+Q_i(x_i-u_i)^2].
$$
Specifically, $F$ gives $2\sum x_jx_k-\sum u_i^2$; a principal indicator with price $d_i$ adds $a_i[(x_j+x_k)^2-u_i^2]$. The two weak prices on each axis give the last two negative squares, even if all other prices are active. For one singleton with tetrahedral sign vector $e_r$, let $y_i=e_{ri}u_i$. Its contribution per unit price is
$$(\sum x_i)^2+(\sum y_i)^2-\sum_i(x_i+y_i)^2.$$
It need not be nonpositive individually. Sum over the four equal prices, using $\sum_r e_r=0$ and $\sum_r e_re_r^t=4I$, to obtain $8s\sum x_jx_k$.

[CyclicRestriction.lean](CyclicRestriction.lean) verifies each coefficient against the actual complex-valued height pencil and proves the generator formula for arbitrary real variables. The finite integer coefficient comparison is reduced by the Lean kernel; there is no external certificate. [CyclicPrices.lean](CyclicPrices.lean) proves linearity for arbitrary real prices and the displayed common-singleton formula. The integral profiles in Lean have been multiplied by six to avoid rational table entries; their unnormalized pencil values are 36 times the displayed form.

## Principal physical budget and exclusion

Let $h>0$ be the bad physical deficit. If the largest $a_i=a$ and the other two are $b,c$, then $a(b+c)\ge1$ implies the three actual principal-minor costs alone cover $h$: use the signed product from [PhysicalCap.lean](PhysicalCap.lean), $|n_j|,|n_k|\le1$, and the arithmetic–geometric mean as in [WeakFreeFace.md](WeakFreeFace.md). Thus a strict violation forces $a(b+c)<1$.

Set $\lambda=1+4s$. In the $x$ variables the displayed form before subtracting the weak part is $\lambda$ times the principal-only diagonal form with prices $a_i/\lambda$. Its largest scaled price times the sum of the other two is still below one. The explicit two-plane formulas in [ZeroWeakAlgebra.lean](ZeroWeakAlgebra.lean) give two strictly negative directions, using different planes according as the largest scaled price is below or above one. The three freely varying $u_i$ give another three strictly negative directions. The six weak terms cannot shrink this negative space, whatever their coefficients. A genuine projected pencil cannot have five negative directions.

[CyclicFace.lean](CyclicFace.lean) constructs the five-parameter linear space and proves incompatibility with the actual projected pencil of distinct complex quartets. [CyclicPhysical.lean](CyclicPhysical.lean) proves the physical-budget implication for the entries and minors of a single quaternionic transition and composes it with the spectral exclusion, writing a largest principal price first. Putting that price first is an axis cyclic relabeling. [CyclicLimits.lean](CyclicLimits.lean), `physical_equal_singleton_excludes_all`, proves the same physical exclusion for all complex quartets, including repeated entries. Negativity is uniform on the compact unit sphere of the five-plane; perturb the quartets to distinct entries without requiring the perturbed prices to remain fixed.

The conclusion does **not** set the four singleton masses or entries of the transition equal: only their four coefficients in the separating functional are equal. Conversely, unequal singleton prices are not covered by the negative-squares argument alone. For a test that also applies to the remaining mixed cone, see [BorderReduction.md](BorderReduction.md).
