# Universal three-dimensional residual for the order-four height pencil

**Scope.** For every normalized profile $g=F+\sum_j p_j\chi_j$ with all thirteen $p_j\ge0$, its nine-dimensional real vertex pencil is congruent to three hyperbolic planes plus an explicit symmetric three-by-three residual. This is an exact reduction of the existing spectral rank **and** inertia tests, not a proof that every physical violation fails them. It requires neither a positive definite auxiliary matrix nor a weak-free, singleton-free, or bounded-cost assumption.

## A fixed row and column flag

Let $M=\operatorname{vertexPencil}(g)/6$ act on real three-by-three matrices; vectorize in row-major order. Write $e=(1,1,1)^t$, $f_1=(1,-1,0)^t$, $f_2=(0,1,-1)^t$. Both $\{ex^t\}$ and $\{ye^t\}$ are totally isotropic: all cofactors of a rank-one matrix vanish, and the centered pairing matrix has zero row and column sums while the entries of $e$ have equal square. Use the ordered nine-vector basis
$$
U_i=e f_i^t,\quad V_i=f_i e^t,\quad T=e e^t,\quad W_{ij}=f_i f_j^t,
$$
in the order $(U_1,U_2,V_1,V_2,T,W_{11},W_{12},W_{21},W_{22})$. Let $C_{ij}=U_i^t M V_j$ and $L_{ij}=T^t M W_{ij}$, where the expressions denote vectorized bilinear pairing.

Introduce the other singleton prices $(s_1,s_2,s_3)=(p_{15},p_{19},p_8)$, principals $(d_1,d_2,d_3)=(p_7,p_{16},p_{23})$, incident edge prices $P=(p_{22},p_9,p_{13})$, and opposite edge prices $Q=(p_{17},p_{18},p_{10})$. The singleton price $p_4$ at vertex zero is arbitrary. Put $t_i=s_i+d_i$ and
$$
D=6\begin{pmatrix}1&-1\\0&1\end{pmatrix},
\qquad h_1=(1,-2)^t,\quad h_2=(1,1)^t,\quad h_3=(-2,1)^t .
$$
Direct substitution of the thirteen incidence generators in [Gaps.md](Gaps.md) into [Pencil.lean](Pencil.lean), or polarization of the full cofactor form, gives
$$
C=-D-4\sum_i s_i h_i h_i^t+4\sum_{\rm cyc}Q_i h_j h_k^t,\qquad
L=D+4\sum_i t_i h_i h_i^t+4\sum_{\rm cyc}P_i h_k h_j^t .
$$
In particular the two nonzero pivots required below are **uniform throughout the entire cone**. Writing $E_2(x)=\sum_{i<j}x_i x_j$,
$$
\det C=36[1+2\sum_i(s_i+Q_i)+4(E_2(s)+E_2(Q)+s\mathbin{\cdot}Q)]\ge36,
\qquad L_{12}-L_{21}=-6-12\sum_i P_i<0.
$$
For comparison, $\det L/36=1+2\sum_i t_i+4(E_2(t)+E_2(P)-t\mathbin{\cdot}P)$ can vanish or change sign; no division by $\det L$ is permitted or needed.

## Constructing the residual

In this basis the first four variables have invertible block $H=\begin{pmatrix}0&C\\C^t&0\end{pmatrix}$, of inertia $(2,2)$. They pair trivially with $T$. Write $K$ for their $4\times4$ cross block with the four $W$ coordinates and $S$ for the $W$ block. Removing these two hyperbolic planes replaces $S$ by $S'=S-K^t H^{-1}K$. The five dimensions left have block form $\begin{pmatrix}0&\ell\\\ell^t&S'\end{pmatrix}$, where $\ell=(L_{11},L_{12},L_{21},L_{22})$.

Take $a=(0,1,-1,0)^t$ and the three columns of $D_0$ to be $(1,0,0,0)^t,(0,1,1,0)^t,(0,0,0,1)^t$. Since $\ell a<0$, the columns of
$$E=D_0-a(\ell D_0)/(\ell a)$$
form a basis of $\ker\ell$. The $T,a$ coordinates supply the last hyperbolic plane. Their coupling to $E$ changes no residual quadratic term: $T$ pairs to zero with $E$ and the bottom-right entry of the inverse $T,a$ block is zero. The desired three-by-three matrix is therefore
$$R=E^t S'E.$$
This is rational in the thirteen prices with nonzero denominators on the closed nonnegative cone. In particular the positive and negative indices of the original pencil are exactly $3+i_+(R)$ and $3+i_-(R)$, and its nullity is that of $R$.

Thus a genuine projected complex spectral gap in this normalized cone must satisfy **both**
$$
\det R=0,\qquad
\frac{(\mathrm{tr}R)^2-\mathrm{tr}(R^2)}2\le0 .
$$
For a real symmetric three-by-three matrix with zero determinant the second condition says precisely that its two potentially nonzero eigenvalues are not strictly of the same sign. These two conditions are equivalent to the existing rank-and-index screen in this cone, not to actual spectral realizability. The previously verified index limit concerns distinct quartets; by continuity any five-dimensional strict definite subspace also excludes coincident spectral limits.

**Checks and limits.** Each generator of the displayed pivot formulas and every coefficient of the two quadratic determinants were checked exactly against the integer-normalized pencil. The frame has integer determinant $729$; the full determinant/Schur identity was reproduced rationally at the facet, at an indefinite symmetric-block mixed profile, and with all thirteen prices positive. These checks illustrate the algebra; the proof is the uniform congruence above. The new three-dimensional congruence is a paper result, not a full compiled Lean statement. In particular positivity of $\det C$ at all four tetrahedral vertices alone is not an exclusion: actual distinct Gaussian-integer quartets can have all four positive. The remaining task is to control $R$ on the physically violating mixed cone or use stronger simultaneous spectral constraints.
