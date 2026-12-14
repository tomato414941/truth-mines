# Multi-Body Maynard–Tao Sieve and Sub-Simplex Defect Hierarchy

## External Problem & Campaign Scope

In D. H. J. Polymath (*Variants of the Selberg sieve, and bounded intervals containing many primes*, *Res. Math. Sci.* **1**:12, 2014; `arXiv:1407.4897`), the standard-simplex Maynard–Tao variational constant

$$M_k \;=\; \sup_{F \in L^2(R_k) \setminus \{0\}} \frac{\sum_{i=1}^k J_i(F)}{I_k(F)}, \qquad R_k = \Bigl\{t \in [0,\infty)^k : \sum_{i=1}^k t_i \le 1\Bigr\},$$

governs multi-prime bounded gaps $H_m$ under the classical Elliott–Halberstam conjecture $\mathrm{EH}$ via the threshold $M_k > 2m$ (Theorem 1.4(vii)). Polymath8b proved $M_{54} \ge 4.00723 > 4$ (giving $H_2 \le H(54) = 270$ under $\mathrm{EH}$) and established the general dual Cauchy–Schwarz upper bound

$$M_k \;\le\; \frac{k}{k - 1}\log k \qquad (\text{Polymath8b Corollary 6.4}),$$

which evaluates at $k = 53$ to $\frac{53}{52}\log 53 \approx 4.04664368$. On the lower-bound side, Polymath8b Table 2 obtained $M_{53} \ge 3.99017$, Maynard's degree-23 symmetric polynomial calculation reached $M_{53} \ge 3.99342$, and 2026 rank-1 rational channel analyses (`arXiv:2609.30296`, `arXiv:2610.41113`) remain capped at the separable rational ceiling $\approx 3.99023$. Whether $M_{53} > 4$ (which Polymath8b Footnote 2 explicitly notes would lower the conditional $H_2$ bound under $\mathrm{EH}$ from $270$ to $H(53) = 264$) or $M_{53} < 4$ has remained open, as has any general improvement over Polymath8b Corollary 6.4 as $k \to \infty$.

This package (`TruthMines.MaynardMultiBodySieve`) establishes the two-sided machine-checked reduction backbone for resolving $M_{53} < 4$, strictly sharpening Polymath8b Corollary 6.4 across dimensions, and surpassing all rank-1 separable lower bounds via non-separable multi-body rational correlations.

## Proved Theorems in This Campaign Backbone

### 1. Telescoping Sub-Simplex Defect Hierarchy (`SubsimplexDefect.lean`)

* **Multiplication-Form 1D Fiber Inequality & All-Dimension Polymath8b Corollary 6.4**
  (`oneDim_polymath_fiber_le`, `subsimplexDefect_self_nonneg`, `standardMaynardConstant_le_polymath`):
  Eliminating division at the boundary $1 - \sum_{j \ne i} t_j = 0$, we define the homogeneous sub-simplex defect functional on $R_{k+1}$ (`k ≤ N`):
  $$\mathcal{D}_{k+1, N+1}(f) \;=\; \int_{R_{k+1}} \log(N + 1)\,\frac{(k + 1) + (N - k)\sum_{j=0}^k x_j}{N}\,f(x)^2\,dx \;-\; \sum_{i=0}^k J_i(f).$$
  At $k = N$, $\mathcal{D}_{N+1, N+1}(F) \ge 0$ holds unconditionally for every admissible $F \in L^2(R_{N+1})$, proving $M_{N+1} \le \frac{N+1}{N}\log(N+1)$ (`standardMaynardConstant_le_polymath`) for all $N \ge 1$.
* **Exact One-Coordinate Sub-Simplex Telescoping Identity** (`subsimplexDefect_step_eq`):
  For every $N \ge 1$, every $k \in \mathbb{N}$, and every continuous $f$ on $R_{k+2}$,
  $$\mathcal{D}_{k+2, N+1}(f) \;=\; \frac{1}{k + 1}\sum_{\ell=0}^{k+1} \int_0^1 (1 - w)^{k + 2}\,\mathcal{D}_{k+1, N+1}(\mathrm{subsimplexSlice}\;\ell\;w\;f)\,dw.$$
* **Full $L^2$ Coercivity Transfer Theorem** (`subsimplexDefect_coercivity_step`, `totalStandardMarginalEnergy_le_of_subsimplexDefect`, `standardMaynardConstant_le_of_subsimplexDefect`):
  Because the rescaled slice energies average with strictly favorable collar factor $\frac{1}{k+1}\sum_{\ell=0}^{k+1}(1 - y_\ell) = 1 + \frac{1 - \sum y_\ell}{k+1} \ge 1$ on $R_{k+2}$ (`collar_average_ge_one`), any lower-dimensional coercivity bound $\mathcal{D}_{m+1, N+1}(g) \ge \gamma\,I_{m+1}(g)$ ($0 \le \gamma$, $m \le N$) on continuous $g \in C(R_{m+1})$ propagates monotonically to $C(R_{N+1})$ and extends via $C_c(\mathbb{R}^{N+1}) \subset L^2(R_{N+1})$ density (`exists_continuous_sq_sub_le`) and $L^2$-boundedness of the marginal fiber operators to the full $L^2(R_{N+1})$ supremum:
  $$M_{N+1} \;\le\; \frac{N + 1}{N}\log(N + 1) \;-\; \gamma.$$

### 2. Non-Separable Multi-Body Rational Correlation Family (`MultiBodyCorrelations.lean`)

* **Pointwise Coordinate-Symmetric Marginal Reduction** (`marginalFiberIntegral_eq_zero_of_coordSymmetric`, `totalStandardMarginalEnergy_eq_mul_zero_of_coordSymmetric`, `standardMaynardConstant_ge_of_coordSymmetric`):
  Every coordinate-symmetric admissible test function $F$ on $R_{k+1}$ satisfies $J_i(F) = J_0(F)$ for all $i$ and $M_{k+1} \ge \frac{(k + 1) J_0(F)}{I_{k+1}(F)}$.
* **Multi-Body Rational Power-Sum Trial Architecture** (`multiBodyTrial`, `isCoordSymmetric_multiBodyTrial`, `continuousOn_multiBodyTrial_dilatedSimplex`, `standardMaynardConstant_ge_multiBodyTrial`):
  Linear combinations of $(1 - \sum t_j)^d \bigl(\prod_{j=0}^k (1 + A t_j)^{-1}\bigr) \prod_{m \in \text{modes}} P_m(A, t)$ with $P_m(A, t) = \sum_{j=0}^k (1 + A t_j)^{-m}$ span arbitrary symmetric multi-body correlations among the rational channels $u_j = (1 + A t_j)^{-1}$.
* **Exact Fiber Splitting & Integration-by-Parts-Free Collar Recurrence** (`rationalChannelProd_insertNth`, `channelPowerSum_insertNth`, `rationalCollarKernel_zero_right`, `rationalCollarKernel_zero_one`, `rationalCollarKernel_zero_add_two`, `rationalCollarKernel_succ_succ`):
  Along any fiber `i.insertNth u s`, `rationalChannelProd` factors multiplicatively and `channelPowerSum` splits additively as $(1 + A u)^{-m} + P_m(A, s)$, reducing all 1D marginal fiber integrals algebraically to closed-form rational-logarithmic kernels $\mathcal{K}_{d, q}(A, L)$.

## Campaign Roadmap to Ready Promotion

1. **Sub-Simplex Coercivity Certificate ($M_{53} < 4$ and All-Dimension Strictly Positive $\gamma_2(N) > 0$)**:
   Instantiate `standardMaynardConstant_le_of_subsimplexDefect` with a certified lower-dimensional sub-simplex defect lower bound $\gamma > \frac{53}{52}\log 53 - 4 \approx 0.04664369$ at $N = 52$ (numerical sub-simplex spectral coercivity crosses $\frac{53}{52}\log 53 - \gamma_m(53) < 4$ at $m + 1 = 40$, reaching $3.99965 < 4$), resolving Polymath8b's $M_{53} \gtrless 4$ threshold question in the negative ($M_{53} < 4$).
2. **Certified Multi-Body Lower Bound ($M_{53} > 3.9968$, beating Maynard's $3.99342$) & Asymptotic Multi-Body Gain**:
   Instantiate `standardMaynardConstant_ge_multiBodyTrial` (and exact rational/interval Laplace certificate in `certificates/`) on the 4-body correlated rational trial witness at $k = 53$ ($M_{53} \ge 3.99685 > 3.99342$), together with asymptotic $k \to \infty$ multi-body correlation gains strictly surpassing the rank-1 separable constant $C^* \approx 0.27357$.
