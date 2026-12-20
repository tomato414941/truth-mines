# The entire weak-free face after the orthogonal reduction

**Statement and scope.** Use the normalized facet coordinates in [Gaps.md](Gaps.md). Suppose the three principal costs $d=(p_7,p_{16},p_{23})$ and four singleton costs $s=(p_4,p_{15},p_{19},p_8)$ are arbitrary nonnegative reals and all six weak-minor costs are zero. No such profile can be both a projected complex-spectral gap and a strict physical violation at a real orthogonal transition. The reduction to orthogonal transitions is the one in [Zheng, Theorem 1.2](https://www.researchgate.net/publication/416773999_The_Marcus-de_Oliveira_conjecture_for_n_4); this argument imposes no reality condition on the two spectra. It is a boundary result inside an independent approach, not a proof of unrestricted order four or a priority claim.

## 1. The physical alternative

Let $a_i=2d_i$ and take $a=a_i$ largest, writing $b=a_j$ and $c=a_k$ for the other two. Write $n_i$ for the signed principal minor on the same axis (not the largest minor in magnitude). Let $h>0$ be the height deficit of the bad facet. The signed product identity in [PhysicalCap.lean](PhysicalCap.lean) implies
$$h\leq |n_1n_2n_3|,\qquad |n_i|\leq1.$$
If $a(b+c)\geq1$, the nonnegative principal costs alone cover the physical deficit:
$$
\sum_\ell d_\ell n_\ell^2
\ \geq\ d_i n_i^2+(d_j+d_k)(n_jn_k)^2
\ \geq\ \sqrt{a(b+c)}\,|n_1 n_2 n_3|
\ \geq\ h.
$$
The first inequality uses $n_j^2,n_k^2\leq1$; the second is the arithmetic–geometric mean inequality. Extra nonnegative singleton or weak costs never invalidate this alternative. Hence a strict violation requires $a(b+c)<1$.

## 2. Five negative directions without the singletons

Use indices $1,2,3$ for the complementary pairs of axes. For a symmetric three-by-three variable $N$, division of the tracked vertex pencil by six gives the following quadratic form:
$$
Q(N)=2\,\mathrm{tr}(B\,\operatorname{cof}N)+
\sum_{\rm cyc} a_i (N_{jj}-N_{kk})^2,\qquad
B=\operatorname{diag}(1+2a_i)+\sum_{r=0}^3 s_r v_r v_r^t ,
$$
where $v_r$ are the four tetrahedral sign vectors in the [README](README.md). Cofactors here are not transposed. This formula follows by substitution of the seven indicator directions in [Gaps.md](Gaps.md) into [Pencil.lean](Pencil.lean); in particular a singleton changes only $B$ by its rank-one matrix.

First set $s=0$. The three off-diagonal directions are orthogonal to the diagonal directions for $Q$; their coefficients are $-2(1+2a_i)<0$. In the invertible diagonal coordinates $y_i=N_{jj}+N_{kk}$ the remaining matrix is
$$T=\operatorname{diag}(a_i-1)+\tfrac12\mathbf1\mathbf1^t.$$
Indeed the diagonal form before substitution is $2\sum_{\rm cyc}N_{jj}N_{kk}+\sum_i a_i y_i^2$. If $a<1$, the plane $\sum_i y_i=0$ is strictly negative, and a positive direction is given by $N=I$. If $a\geq1$ and $a(b+c)<1$, one has $b+c<1$. In the order $(a,b,c)$, $T$ is positive on $(1,0,0)$ and negative on $(0,1,-1)$. Also
$$2\det T=1-a(b+c)+(2a-1)bc>0.$$
Its remaining eigenvalue therefore has negative sign. Together these give inertia $(1,5)$ (one positive, five negative) on $\mathrm{Sym}_3$. The scalar two-plane arguments also have direct square-completion proofs in [ZeroWeakAlgebra.lean](ZeroWeakAlgebra.lean).

## 3. An exact two-dimensional test for singleton additions

More generally replace $a_i$ in the squared differences by arbitrary real $c_i$ and assume $B$ positive definite. Put $\Delta=\det B$, $D_1=\operatorname{diag}(0,1,-1)$, $D_2=\operatorname{diag}(-1,0,1)$ and $D_3=-D_1-D_2$. The squared differences depend only on the two readouts $z_i=\mathrm{tr}(D_iN)$; their coefficient matrix is
$$C=\begin{pmatrix}c_1+c_3&c_3\\ c_3&c_2+c_3\end{pmatrix}.$$
Define
$$
M_{ij}=\frac{\mathrm{tr}(B D_i B D_j)-\tfrac12\mathrm{tr}(B D_i)\mathrm{tr}(B D_j)}{\Delta},
\qquad i,j=1,2.
$$
The symmetric pencil has five negative directions **if and only if** $M^{-1}-C$ is positive definite.

To prove this, use $N=B^{1/2}XB^{1/2}$ with the real trace pairing on symmetric matrices. Its cofactor term becomes $\Delta[(\mathrm{tr}X)^2-\mathrm{tr}(X^2)]$, of inertia $(1,5)$. The inverse of its representing operator sends $A$ to $[-A+(\mathrm{tr}A)I/2]/\Delta$. Applied to the two readouts, represented by $B^{1/2}D_iB^{1/2}$, it therefore gives a two-dimensional subspace with Gram $-M$. Positivity of $M$ is proved below. Its cofactor-orthogonal complement lies in the kernel of both readouts and has inertia $(1,3)$. On the complementary two-dimensional subspace the cofactor quadratic form in readout coordinates is $-z^t M^{-1}z$; the perturbation adds $z^t C z$. This proves the criterion. In particular the coefficient is $1/2$, because no five-plane was selected in advance.

For a tetrahedral sign vector $v$ and $t\geq0$, set $B_t=B+t vv^t$. We claim $0\prec M(B_t)\preceq M(B)$. Test a nonzero traceless diagonal $D$ in the span of $D_1,D_2$. Then $v^t Dv=0$, since each $v_i^2=1$. Set $E=B^{1/2}DB^{1/2}$, $y=B^{-1/2}v$. In an orthonormal basis starting with $y/\|y\|$, write
$$E=\begin{pmatrix}0&u^t\\u&H\end{pmatrix}.$$
Here $u\ne0$: $Ey=B^{1/2}Dv\ne0$. The numerator on this direction is
$$G=\mathrm{tr}(E^2)-(\mathrm{tr}E)^2/2
=2\|u\|^2+(H_{11}-H_{22})^2/2+2H_{12}^2>0.$$
This proves $M(B)\succ0$ for every positive definite $B$. Also $2v^t DBDv=2\|Ey\|^2\leq G\|y\|^2$. Under the update the numerator becomes $G+2t v^t DBDv$ (use $v^tDv=0$), whereas the determinant becomes $\Delta(1+t\,v^t B^{-1}v)$. Their ratio cannot increase. Matrix inversion reverses this order; consequently $M(B)^{-1}-C\succ0$ persists when a nonnegative singleton is added, even if $C$ is indefinite.

Iterate over the four singleton directions, keeping $c_i=a_i$ for our face. The physical alternative or the five-negative-direction obstruction now applies to **every** nonnegative choice of the seven coefficients. A genuine projected complex-spectral pencil cannot have a five-dimensional negative subspace by [Definite.lean](Definite.lean) for distinct quartets. The same obstruction holds for repeated spectra by continuity: negative definiteness on a fixed five-plane is open, and distinct quartets are dense. No perturbation is required to stay on the weak-free face for this final continuity argument.

**Verification boundary.** The spectral index bound for distinct quartets, the physical signed-minor identity and the scalar boundary inequalities are formalized. The symmetric tensor restriction, inverse-form argument, and iterated rank-one conclusion above are a paper proof, not a single compiled Lean theorem. In particular this does not settle the weak-active cone: its restricted $B$ can be indefinite, and its $c_i$ need not equal $2d_i$.
