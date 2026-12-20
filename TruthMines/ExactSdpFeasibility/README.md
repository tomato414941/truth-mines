# Negative resolution of the Pataki–Touzov regular facial reduction question

## Question and scope

Gábor Pataki and Aleksandr Touzov, [How Do Exponential Size Solutions Arise in Semidefinite Programming?](https://doi.org/10.1137/21M1434945), *SIAM Journal on Optimization* 34(1):977–1005 (2024), Section 4, p. 1003 ([arXiv:2103.00041v2](https://arxiv.org/abs/2103.00041)); related background problem [TCS-6574](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6574) on exact polynomial-time semidefinite feasibility.

For a semidefinite feasibility problem

$$
(P) \qquad \sum_{i=1}^m x_i A_i + B \succeq 0
$$

with real symmetric $n \times n$ matrices $A_1, \dots, A_m, B$, Pataki and Touzov (Lemma 1) apply invertible linear changes of variables and matrix congruences $A_i \leftarrow T^\top A_i T$, $B \leftarrow T^\top B T$ (Definition 2) to place $(P)$ into a regularized form $(P')$ whose leading $k$ constraint matrices $(A'_1, \dots, A'_k)$ form a *regular facial reduction sequence* (Definition 1) with identity-block sizes $r_1, \dots, r_k$, where $n - (r_1 + \dots + r_k)$ equals the maximum rank in the dual homogeneous system $\{Y \succeq 0 : \operatorname{tr}(A_i Y) = 0\ \forall i\}$ and $k$ is the dual singularity degree. When $(P')$ is strictly feasible and $k \ge 1$, Figure 2 of Pataki and Touzov eliminates the large leading variables $x_1, \dots, x_k$ without computing their numerical values. In Section 4 (p. 1003), they ask:

> *Are all SDPs with exponentially large solutions in the form of $(P')$ (perhaps after a similarity transformation)? In other words, can we always certify large size solutions in SDPs using a regular facial reduction sequence?*

(Here "similarity transformation" is explicitly parenthesized in Section 4 as *operation (3) in Definition 2*, namely invertible matrix congruence $A_i \leftarrow T^\top A_i T$, $B \leftarrow T^\top B T$.)

The answer is **no**—both under congruence transformations alone and under arbitrary Definition 2 linear-plus-congruence reformulations $(M, T) \in \mathrm{GL}_m(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R})$, and even if arbitrary affine variable shifts $B \leftarrow B + \sum_{j=1}^m c_j A_j$ (as in [Pataki, *SIAM Review* 61(4):839–859, 2019](https://doi.org/10.1137/19M1243870)) are also permitted. For every integer $r \ge 2$, we construct an explicit integer semidefinite program $(P_r)$ in $m = 3r + 5$ variables and matrix order $n = 4r + 7$ with all entries of $A_i$ and $B$ in $\{-2, -1, 0, 1, 2\}$, linearly independent $A_1, \dots, A_m$, an explicit integer strictly feasible primal point $\hat{z} \in \mathbb{Z}^m$ ($S(\hat{z}) \succ 0$, primal singularity degree $0$), an explicit integer strictly positive definite dual-orthogonal matrix $Y_0 \in \mathcal{S}_{++}^n(\mathbb{Z})$ ($\operatorname{tr}(A_i Y_0) = 0$ for all $i$, so $L \cap \mathcal{S}_+^n = \{0\}$ and dual singularity degree $k = 0$), and a compact real feasible set $F(P_r) \subset \mathbb{R}^m$, in which every real feasible solution satisfies

$$
2^{2^{r-1}} \le \|x\|_\infty \le 2^{10 \cdot 2^r} \le 2^{2^{r+4}},
$$

and every rational feasible solution $q \in \mathbb{Q}^m$ has Schrijver / Pataki–Touzov bit-size at least $2^{r-1} + 3m + 1$.

We further identify the quantitative dual invariant governing forced large solutions when $k = 0$: for **every** strictly positive definite dual-orthogonal matrix $Y \in L^\perp \cap \mathcal{S}_{++}^n(\mathbb{R})$ of $(P_r)$, its spectral condition number satisfies

$$
\frac{\lambda_{\max}(Y)}{\lambda_{\min}(Y)} \ge \frac{2^{2^{r-1}}}{2(4r + 7)^2}.
$$

This result resolves the regular facial reduction certification question of Pataki and Touzov (2024, §4) in the negative; it does **not** decide whether general integer SDP feasibility ([TCS-6574](https://vaclavrozhon.github.io/TCS500/index.html#TCS-6574)) belongs to $\mathrm{P}$ or $\mathrm{NP} \cap \mathrm{coNP}$.

## Relation to prior work

- **Unbounded Khachiyan and SOS examples ([Porkolab–Khachiyan 1997](https://doi.org/10.1023/A:1008276131150); [Pataki–Touzov 2024, §§2–3](https://doi.org/10.1137/21M1434945)):** Khachiyan's classical cascade $x_1 \ge 2$, $x_{j+1} \ge x_j^2$ has unbounded recession directions in $L \cap \mathcal{S}_+^n$ and positive dual singularity degree $k = m$, so it is already in the regularized form $(P')$.
- **Ramana's exact dual ([Ramana 1997](https://doi.org/10.1007/BF02614433); [Pataki, arXiv:2510.07271, 2025](https://arxiv.org/abs/2510.07271)):** Feasible solutions of Ramana's exact dual encode regular facial reduction sequences; when $(P)$ is strictly primal-feasible and $L^\perp \cap \mathcal{S}_{++}^n \neq \emptyset$ ($k = 0$), all facial-reduction variables vanish identically.
- **Degenerate singleton projections ([Bodirsky et al., arXiv:2411.09646, Theorem 5.3, 2024](https://arxiv.org/abs/2411.09646)):** Zero-gap primal-dual equality constraints can force a variable onto a singleton $\{2^N\}$, which has empty interior (not strictly feasible; positive primal singularity degree). By contrast, $(P_r)$ has nonempty bounded interior in $\mathbb{R}^m$ ($S(\hat{z}) \succ 0$) as well as dual interior ($Y_0 \succ 0$ in $L^\perp$).

## Construction and proof

Fix $d \ge 0$ and write $r = d + 2 \ge 2$. The $m = 3r + 5$ variables are $x_0, \dots, x_{r-1}$, $p_0$, $q_0, \dots, q_r$, $s_0, \dots, s_r$, $w$, and $\tilde{w}$. The symmetric pencil $S(z) = B + \sum_{i=1}^m z_i A_i$ of order $n = 4r + 7$ is block-diagonal with $1 \times 1$ and $2 \times 2$ blocks whose coefficients all lie in $\{-2, -1, 0, 1, 2\}$:

1. **Upward squaring tower ($B_1$ and $B_{2,j}$ for $j = 0, \dots, r-2$):**
   $$x_{r-1} - 2 \ge 0, \qquad \begin{pmatrix} x_j & x_{j+1} \\ x_{j+1} & 1 \end{pmatrix} \succeq 0.$$
   Any feasible point satisfies $x_{r-1} \ge 2$ and $x_j \ge x_{j+1}^2$, forcing $x_0 \ge 2^{2^{r-1}}$, while $B_{5d}$ imposes $w - x_0 \ge 0$, so $w \ge x_0 \ge 2^{2^{r-1}}$ and $2 \le x_j \le x_0 \le w$ for all $j$.

2. **Bounded geometric-mean cap ($B_3$, $B_{4,\ell}$ for $\ell = 0, \dots, r$, and $B_{5a\text{--}c}$):**
   $$2p_0 - 1 \ge 0, \quad 2 - p_0 \ge 0, \quad \begin{pmatrix} P_\ell & q_\ell \\ q_\ell & s_\ell \end{pmatrix} \succeq 0 \quad (P_0 = p_0,\ P_\ell = 2q_{\ell-1}\text{ for }\ell \ge 1),$$
   $$2q_r - w \ge 0, \qquad 2w - \tilde{w} \ge 0, \qquad 1 + 2\tilde{w} - \sum_{\ell=0}^r s_\ell \ge 0.$$
   For any feasible solution, $1/2 \le p_0 \le 2$, $q_\ell \ge 0$, and $0 \le s_\ell \le 1 + 4w \le 5w \le 8w$ (since $w \ge 4$). Raising $4 q_{\ell+1}^2 \le 4(2q_\ell)(8w) = 2^5 w (2q_\ell)$ to natural-number powers $2^{\ell+1}$ inductively yields
   $$(2q_k)^{2^{k+1}} \le 2^{5 \cdot 2^{k+1} - 4}\, w^{2^{k+1} - 1} \qquad (0 \le k \le r).$$
   At $k = r$, substituting $w \le 2q_r$ gives $w^{2^{r+1}} \le 2^{10 \cdot 2^r - 4} w^{2^{r+1}-1}$, hence $w \le 2^{10 \cdot 2^r - 4}$ and $\|z\|_\infty \le 16w \le 2^{10 \cdot 2^r} \le 2^{2^{r+4}}$. Thus $F(P_r)$ is closed and bounded, hence compact.

3. **Pure-integer primal interior witness ($\hat{z} \in \mathbb{Z}^m$, $S(\hat{z}) \succ 0$):**
   Define $\hat{x}_{r-1} = 3$ and $\hat{x}_j = \hat{x}_{j+1}^2 + 1$ (so $\hat{x}_0 \le 2^{2^r} - 2$), $\hat{p}_0 = 1$, $M_d = 2^r - r + 1 \ge 3$, $\hat{s}_\ell = 2^{M_d + \ell}$, and $\hat{q}_\ell = 2^{k_\ell}$ where $k_\ell = M_d + \ell - (2^{r-1-\ell} + 1)$ for $\ell < r$ and $k_r = M_d + r - 2 = 2^r - 1$, together with $\hat{w} = 2^{2^r} - 1$ and $\hat{\tilde{w}} = 2\hat{w} - 1$. Every $1 \times 1$ block of $S(\hat{z})$ is at least $1$ (with $1 + 2\hat{\tilde{w}} - \sum_{\ell=0}^r \hat{s}_\ell = 2^{M_d} - 5 \ge 3$) and every $2 \times 2$ block has positive upper-left entry and determinant $\ge 1$.

4. **Pure-integer dual interior witness ($Y_0 \in \mathcal{S}_{++}^n(\mathbb{Z})$, $A_i \bullet Y_0 = 0$):**
   Setting the dual blocks on $B_1$, $B_{2,j}$, $B_3$, $B_{4,\ell}$, and $B_5$ to
   $$2^{r-1}, \quad \begin{pmatrix} 2^j & -2^j \\ -2^j & 2^j + 1 \end{pmatrix}, \quad (1,\ d_0 + 2), \quad \begin{pmatrix} d_\ell & -e_\ell \\ -e_\ell & 1 \end{pmatrix}, \quad (5,\ 2,\ 1,\ 1)$$
   with backward integer tower $e_r = 5$ and $d_\ell = e_\ell^2 + 1$ ($e_{\ell-1} = d_\ell$), every $2 \times 2$ block has determinant $2^j \ge 1$ or $d_\ell - e_\ell^2 = 1 > 0$, while $\operatorname{tr}((z_1 A_1 + \dots + z_m A_m) Y_0) = 0$ identically in $z$ by two telescoping sums. Notice that $d_0$ grows doubly-exponentially in $r$, matching our general dual condition-number lower bound $\operatorname{tr}(S(x)) \cdot \lambda_{\min}(Y) \le \operatorname{tr}(B Y) \le 2 n^2 \lambda_{\max}(Y)$.

5. **Obstruction to regular facial reduction under all reformulations:**
   In [Duality.lean](Duality.lean), `regularFacialReduction_zero_of_posSemidef` proves by induction on the staircase blocks of Definition 1 (allowing completely arbitrary $\times$ entries in earlier rows and columns) that any $Y \succeq 0$ orthogonal to $(C_1, \dots, C_k)$ vanishes on its first $r_1 + \dots + r_k$ rows and columns. Since $Y_0 \succ 0$ transforms to $(T^{-1}) Y_0 (T^{-1})^\top \succ 0$ in $(L')^\perp$ under any affine reformulation $(M, T, c) \in \mathrm{GL}_m(\mathbb{R}) \times \mathrm{GL}_n(\mathbb{R}) \times \mathbb{R}^m$, every regular facial reduction sequence extracted from any reformulation $(P')$ satisfies $\sum_{i=1}^k r_i = 0$.

## Verification map

| File | Main declarations | Role |
| --- | --- | --- |
| [`Defs.lean`](Defs.lean) | `RealSDP`, `IntSDP`, `IsRegularFacialReductionSeq`, `RealSDP.Reformulation`, `RealSDP.CongruenceReformulation`, `RealSDP.AffineReformulation`, `ratBitSize`, `vecBitSize` | Exact formalization of integer/real SDP feasibility, Schrijver / Pataki–Touzov rational bit-size, Definition 1 regular facial reduction (with unrestricted $\times$ blocks), and Definition 2 / affine reformulations |
| [`Duality.lean`](Duality.lean) | `posSemidef_trace_mul_nonneg`, `RealSDP.StrictlyDualFeasible.trivialLinearPSDIntersection`, `regularFacialReduction_blocks_zero_of_posDef`, `RealSDP.StrictlyDualFeasible.not_hasNontrivialRegularFacialReduction_of_affineReformulation`, `dual_spectral_condition_bound` | Proposition 1, reformulation invariance of $L^\perp \cap \mathcal{S}_{++}^n \neq \emptyset$, vanishing of all regular facial reduction block sizes, compactness criterion, and general dual spectral condition-number bound |
| [`Pencil.lean`](Pencil.lean) | `compactKhachiyanSDP`, `compactKhachiyanSDP_entryBound`, `compactKhachiyanSDP_indep`, `posDef_of_rowBlockDiag` | Explicit block-diagonal integer pencil $(P_r)$ ($r = d + 2$), entry bound $\le 2$, linear independence of $A_1, \dots, A_m$, and $1\times 1 / 2\times 2$ block positive-definiteness criterion |
| [`Witnesses.lean`](Witnesses.lean) | `strictPrimalIntWitness`, `compactKhachiyanSDP_strictlyIntFeasible`, `strictDualIntWitness`, `compactKhachiyanSDP_strictlyDualFeasible` | Closed-form pure-integer primal ($S(\hat{z}) \succ 0$) and dual ($Y_0 \succ 0$, $\operatorname{tr}(A_i Y_0) = 0$) interior witnesses |
| [`Bounds.lean`](Bounds.lean) | `compactKhachiyanSDP_lower_bounds`, `compactKhachiyanSDP_upper_bounds`, `compactKhachiyanSDP_isCompact_feasibleSet`, `compactKhachiyanSDP_ratBitSize_lower_bound` | Pure integer-exponent inductive lower bound ($\ge 2^{2^{r-1}}$), coordinatewise upper bound ($\le 2^{10 \cdot 2^r}$), compactness of $F(P_r)$, and rational bit-size bound |
| [`Main.lean`](Main.lean) | `compactKhachiyanSDP_main_properties`, `pataki_touzov_question_counterexample_family`, `asymptotic_counterexample_to_pataki_touzov`, `pataki_touzov_regular_facial_reduction_false` | Unified parameterized theorem for all $r \ge 2$, asymptotic dimension-unbounded theorem, and refutation of `PatakiTouzovRegularFacialReductionHypothesis` |
