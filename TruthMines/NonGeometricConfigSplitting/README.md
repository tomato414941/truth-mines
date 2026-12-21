# Non-Geometric and Directed-Overlap Naive-Refinement Splitting for Higher-Rank Coherent Configurations

## Overview and Contribution to the Graph Isomorphism in P (`GI ∈ P`) Core Route

In Babai's combinatorial symmetry-breaking program for Graph Isomorphism (`GI ∈ P`) and primitive
coherent configurations (PCCs), Split-or-Johnson reduces large homogeneous coherent configurations
to uniprimitive coherent configurations $\mathfrak{X} = (V, c)$ on $n = |V|$ vertices with a
dominant symmetric color $\mathrm{domColor}$ ($n_{\mathrm{dom}} = \max_e n_e$) and nondominant
color set $J$ of total valency $\rho = \sum_{e \in J} n_e = n - 1 - n_{\mathrm{dom}}$.

For general non-exceptional PCCs of rank $r = |C| \ge 3$ (including asymmetric/oriented
configurations with $e^* \ne e$ and non-Schurian schemes), the best-known naive 1-dimensional
individualization-refinement (`1-WL` / `cfgWlColor`) splitting bounds in the literature are due to
Sun and Wilmes (*STOC 2015*, [`arXiv:1510.02195`](https://arxiv.org/abs/1510.02195)):

1. **Large-$\rho$ distinguishing regime ($\rho \ge n^{2/3} (\log n)^{-1/3}$, Lemma 3.1)**:
   $O(n^{1/3} (\log n)^{4/3})$ individualizations via 1-step distinguishing numbers
   $O((n / D_{\min}) \log n)$ (tight for 1-step distinguishing at $\rho = \Theta(n^{2/3})$ due to
   the rank-4 Cameron schemes $J(m, 3)$ and $H(3, m)$, while Babai, *J. Algebra* 2015, Theorem 2.4
   gives $O((n / \rho) \log n)$ for bounded rank).
2. **Diameter-2 regime ($\rho = o(n^{2/3})$, Lemmas 3.2 and 3.4)**:
   $O(n^{1/4} (\log n)^{1/2})$ individualizations via Spielman-style 1-round good triples, split at
   $\lambda_i \lessgtr \varepsilon \sqrt{n}$ into:
   - **High-$\lambda$ clique-geometric PCCs ($\forall i \in J,\, \lambda_i \ge \varepsilon \sqrt{n}$,
     Theorem 2.4 and Lemma 3.4(b))**:
     upgraded in [`TruthMines.CliqueGeometrySplitting`](../CliqueGeometrySplitting/README.md) to
     $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ individualizations ($O(\log n)$ for
     $\lambda_{\min} = \Omega(\sqrt{n})$).
   - **Low-$\lambda$ non-geometric PCCs ($\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$,
     Lemma 3.4(a))**:
     resolved to $O(\log n)$ for **rank-3 symmetric strongly regular graphs (SRGs) only** by Dbouk,
     Germany, Mouawad, and Najem ([`arXiv:2612.24914`](https://arxiv.org/abs/2612.24914), Dec. 15,
     2026) and Novotný ([`arXiv:2612.29404`](https://arxiv.org/abs/2612.29404), Theorem 1.3, Dec. 17,
     2026), leaving higher-rank ($r \ge 4$) symmetric and asymmetric PCCs at Sun and Wilmes's
     $O(n^{1/4} (\log n)^{1/2})$ bound (explicitly posed as an open problem in Novotný,
     `arXiv:2612.29404`, §9).

This package establishes **eigenvalue-free logarithmic $O(\log |V|)$ naive 1-dimensional
configuration-refinement (`cfgWlColor`) splitting and $|V|^{O(\log |V|)}$ configuration
automorphism bounds** across higher-rank non-geometric regimes where SRG spectral methods and
constituent/fusion reductions fail:

1. **Symmetry-Free Directed Peak-to-Average Overlap Splitting for Arbitrary-Rank Configurations
   (`coherentConfig_directed_overlap_splitting`, `coherentConfig_directed_overlap_card_aut_bound`,
   and `pcc_asymmetric_low_lambda_card_aut_bound` in `DirectedProgress.lean`)**:
   - Generalizes randomized witness-list potential decay (`ListProgress.lean`:
     `exists_discrete_pins_of_col_progress`) from symmetric neighborhoods to any reflexive
     configuration-visible directed relation $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$.
   - For **any** arbitrary-rank homogeneous coherent configuration (with **no** $\rho = o(|V|^{2/3})$
     restriction, **no** valency-balance restriction, and **no** symmetry or $\lambda_{k^*}$ bound)
     possessing a non-diagonal color $k$ with peak-to-average in-neighbor overlap
     $|V| \cdot \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$ and directed
     separation $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$, naive 1-WL splits the
     configuration in `directedOverlapPinBound |V| K₀`, which equals $0$ for $|V| \le 1$ and
     $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ uniformly for all $|V| \ge 2$.
   - Combined with a finite, non-asymptotic proof of Sun and Wilmes's diameter-2 constituent sphere
     bound (`pcc_valency_sq_ge_dom_of_cube_lt`, formalizing Lemma 3.2:
     $\rho^3 < n_{\mathrm{dom}}^2 \implies \forall i \in J,\, n_{\mathrm{dom}} \le n_i^2$), this
     yields $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ splitting in the asymmetric low-$\lambda_k$
     regime $|V| \lambda_k \le K_0 n_k n_{\min}$ even when the transpose color $k^*$ has
     $\lambda_{k^*} = \Omega(n_k)$.
2. **General-$h$ Multiscale Capped Neighbor-Averaging Splitting Across Unbounded Correlation
   $r_k \to \infty$ (`coherentConfig_multicolor_averaging_splitting` and
   `coherentConfig_multicolor_averaging_card_aut_bound` in `MultiColorAveraging.lean`)**:
   - Applies to **any** homogeneous coherent configuration with a symmetric dominant color
     ($2(1 + \rho) \le |V|$) and a **symmetric** nondominant color $k \in J$ ($k^* = k$) satisfying
     $\rho \le A_0 n_k$ (on the active color $k$ alone, **without** global valency balance across
     other colors $j \in J$), separation $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k, k} + 2 \le n_k$,
     $\frac{7}{8} \frac{n_k^2}{|V|} \le \mu_k$, $h$-intersection window
     $\frac{1}{A_0} \le |V| p_k^h$ and $(|V| p_k^h)^4 \le A_0^2 + r_k / U^{37}$ ($h \ge 2$,
     $U = (A_0 + 2) 2^h$), and multi-color $(h - 1)$-moment bounds $\Phi_h \le A_0 r_k$,
     $p_k r_k^2 \le A_0$, and $\mathcal{K}_h(z, w) \le A_0 p_k r_k$ ($z \ne w$).
   - Proves discrete `cfgWlColor` splitting within
     `averagingPinBound h A₀ |V| = (((A₀ + 2) * 2^h)^250) * (⌊log |V|⌋ + 1) = O_{h, A₀}(log |V|)`
     individualizations uniformly as $r_k = (\max_{\ell \in J} p^\ell_{k, k}) / \mu_k \to \infty$.
3. **Certified Non-SRG Rank-4 Unbounded-Correlation Witness: Bilinear Forms Scheme $H_p(3, 4)$
   (`bilinear3x4Rank4PCC`, `bilinear3x4Rank4PCC_fusion_not_srg`,
   `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`
   in `BilinearThreeByFourWitness.lean`)**:
   - Constructs the classical rank-4 bilinear forms association scheme $H_p(3, 4)$ on
     $V = M_{3 \times 4}(\mathbb{F}_p)$ ($|V| = p^{12}$, prime $p \ge 3$) colored by
     $\operatorname{rank}(X - Y) \in \{0, 1, 2, 3\}$, computes all $4^3 = 64$ intersection numbers
     $p^c_{i, j}$ in closed polynomial form (`bilinear3x4_p_eq`), and verifies primitivity.
   - **Strict non-reducibility to SRG results (`bilinear3x4Rank4PCC_fusion_not_srg`)**: proves that
     **no constituent graph and no proper non-empty symmetric color-fusion graph** ($S \subsetneq
     \{1, 2, 3\}$, $S \ne \emptyset$) of $H_p(3, 4)$ is strongly regular ($\neg \operatorname{IsSRGWith}$
     for all parameters). Thus neither Novotný (`arXiv:2612.29404`, Theorem 1.3) nor Dbouk et al.
     (`arXiv:2612.24914`) applies to any constituent or fusion of $H_p(3, 4)$.
   - **Non-geometric, multiscale, and diverging correlation (`bilinear3x4Rank4PCC_enters_averaging_regime`)**:
     $H_p(3, 4)$ has unbounded valency ratio $n_2 / n_1 \sim p^4 \to \infty$, $\rho \sim p^{10} =
     \Theta(|V|^{5/6})$ (where Babai's bounded-rank $O((|V| / \rho) \log |V|)$ gives
     $\Omega(|V|^{1/6} \log |V|)$ and Sun–Wilmes Lemma 3.1 gives $O(|V|^{1/3} (\log |V|)^{4/3})$),
     falls far below `CliqueGeometrySplitting`'s threshold ($\lambda_2^2 = \Theta(p^{16}) \ll
     \rho \mu_2 = \Theta(p^{18})$), satisfies all hypotheses of
     `coherentConfig_multicolor_averaging_splitting` on color $k = 2$ at $(h = 6, A_0 = 256)$, and
     has diverging correlation $r_2 = p^1_{2, 2} / p^3_{2, 2} \ge p - 1 \to \infty$ entering the
     genuine unbounded-correlation capped-averaging branch ($r_2 > U^{40}$) for infinitely many
     primes $p$, splitting in `averagingPinBound 6 256 (p ^ 12) = O(log |V|)` pins.
4. **Bounded-Rank Diameter-2 Non-Geometric PCC Dichotomy Across Unbounded $r_k \to \infty$
   (`pcc_nongeometric_low_lambda_splitting` and `pcc_nongeometric_low_lambda_card_aut_bound` in
   `MultiColorNonGeometric.lean`, via `WalkAndPairCriterion.lean` and `SpreadAndGrowth.lean`)**:
   - In the finite diameter-2 PCC regime `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2` with balanced
     nondominant valencies $\rho \le \beta n_j$ ($\forall j \in J$) and a symmetric nondominant
     color $k \in J$ ($k^* = k$) below the Metsch local-clique threshold
     $\lambda_k^2 \le \Gamma_0 n_k \mu_k$, proves discrete `cfgWlColor` splitting within
     `nonGeometricPinBound β Γ₀ |V| = O_{β, Γ₀}(log |V|)` individualizations, exponentially
     improving Sun and Wilmes (*STOC 2015*, Lemma 3.4(a)) from $O(|V|^{1/4} (\log |V|)^{1/2})$ to
     $O_{\beta, \Gamma_0}(\log |V|)$ uniformly across unbounded correlation $r_k \to \infty$.
   - *Bounded-rank scope*: summing $\rho \le \beta n_j$ over $j \in J$ yields $|J| \le \beta$
     (hence configuration rank $r \le \beta + 2$), so for fixed $(\beta, \Gamma_0)$ this theorem is
     a **bounded-rank** result with explicit polynomial dependence on $(\beta, \Gamma_0)$ (whereas
     `coherentConfig_multicolor_averaging_splitting` above requires no lower bound on
     $\min_{j \in J} n_j$).

## Direct Technical Comparison with Novotný (`arXiv:2612.29404`, Proposition 5.2 and Sections 6–7)

Novotný's rank-3 SRG proof (`arXiv:2612.29404`, §§5–7) relies throughout on undirected rank-3 SRG
identities: the quadratic adjacency equation $A^2 = d I + \lambda A + \mu(J - I - A)$, the spectral
parametrization $d = \mu + m(\lambda - \mu + m)$ with least eigenvalue $-m$, Neumaier's claw bound
$\mu \le 2 m^4$, and the Rayleigh quotient $v^{\mathsf{T}} A v \ge -m \|v\|^2$ in the Section 6
rich-line branch. None of these hold in rank $r \ge 4$, where non-edges split into $|J| = r - 2$
constituents with distinct overlaps $p^\ell_{k, k}$ and directed intersection numbers $p^j_{a, b}$.
Our proof replaces every rank-3 spectral step by purely combinatorial coherent-configuration
machinery:

| Component | Rank-3 SRG Proof (Novotný, `arXiv:2612.29404`) | Higher-Rank Coherent Configuration Proof (This Package) |
| :--- | :--- | :--- |
| **Random-Density Pair Criterion** | **Proposition 5.2**: uniform complement codegree $\mu$ across all non-edges; symmetric graph 1-WL `wlColor G`. | **`config_pair_criterion` (`WalkAndPairCriterion.lean`)**: uses single dominant-color overlap $\mu_k = p^{\mathrm{domColor}}_{k, k} \ge \frac{7}{8} \frac{n_k^2}{|V|}$, bounds total nondominant mass $(1 + \rho)\kappa \le |V|/16$, and drives full multi-color `cfgWlColor` via `exists_discrete_pins_of_col_progress`. |
| **Off-Diagonal 3-Walk Bound** | **Eq. (5.4)**: expands $(A^3)_{x, y}$ immediately via $A^2 = d I + \lambda A + \mu(J - I - A)$. | **`pcc_multicolor_offdiag_walk_bound` (`WalkAndPairCriterion.lean`)**: bounds $\frac{1}{n_k^2} |\{(z, w) \in \mathfrak{X}_k(x) \times \mathfrak{X}_k(y) : c(z, w) \in J\}| \le (16 \Gamma_0 + 26 + 6 \beta^3) p_k$ ($x \ne y$) purely combinatorially via coherent double-counting (`valency_mul_p_transpose_eq`) and Sun–Wilmes's triple-count inequality (`triple_count_bound`). |
| **Capped Neighbor Averaging** | **Section 7 (`Lemma 7.1–7.3`)**: single non-edge overlap ratio $r = \lambda / \mu$; $h$-tuple moment seed. | **`one_mark_seed_h` & `coherentConfig_multicolor_averaging_splitting` (`MultiColorAveraging.lean`)**: introduces valency-weighted $(h - 1)$-correlation $\Phi_h = \sum_{b \in J} \frac{n_b}{n_k} (p^b_{k, k} / \mu_k)^{h - 1}$ and $(h - 1)$-weighted walk kernel $\mathcal{K}_h(z, w)$, seeding on a `domColor`-pair plus $(h - 2)$ uniform pins and contracting in 3 capped averaging rounds ($4h \le 32h$ pins/round) across multiscale valencies. |
| **Set-Growth Complementary Regime** | **Section 6 (`Lemma 6.4`)**: splits into sparse set growth vs. a dense rich-line branch requiring least-eigenvalue Rayleigh bound $v^{\mathsf{T}} A v \ge -m \|v\|^2$ and Neumaier's $\mu \le 2 m^4$. | **`unique_neighbor_growth_step` & `two_mark_growth_splitting` (`SpreadAndGrowth.lean`)**: at $h = 2$ in the diameter-2 PCC regime, `domColor`-pair intersections $S_1 = \mathfrak{X}_k(u_1) \cap \mathfrak{X}_k(u_2)$ have **exact deterministic size** $\mu_k$ and spread $K_1 = 2$ (eliminating the dense rich-line / least-eigenvalue branch completely), and when $(|V| p_k^2)^4 > A_0^2 + r_k / U^{37}$ ($r_k < 2 U^{37} \mu_k^4$), at most 3 unique-$k$-neighbor intersection steps $S' = \mathrm{Unique}_k(S) \cap \mathfrak{X}_k(u)$ ($u \in \mathrm{domCone}(S)$, $\le 5$ pins/round) reach $|S| \ge r_k / U^{38}$ without eigenvalues. |

## Comparison Against Closest Prior Art

| Result | Structure Class & Rank | Exact Hypotheses / Parameter Regime | Individualizations for Discrete `1-WL` | Proof Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| Babai (*Ann. Math.* 1981; *J. Algebra* 2015, Thm. 2.4) | Arbitrary-rank / bounded-rank PCC ($r \ge 3$) | General $n$; or bounded rank with nondominant valency $\rho$ | $O(\sqrt{n} \log n)$ general; $O((n / \rho) \log n)$ bounded rank ($\Omega(n^{1/6} \log n)$ on $H_p(3, 4)$) | 1-step distinguishing number $D_{\min}$ |
| Sun & Wilmes (*STOC 2015*, `arXiv:1510.02195`, Thm. 1.1, Lem. 3.1 & Lem. 3.4(a)) | Arbitrary-rank PCC ($r \ge 3$, incl. oriented) | Lem. 3.1: $\rho \ge n^{2/3} (\log n)^{-1/3}$; Lem. 3.4(a): $\rho = o(n^{2/3})$ and $\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$ | $O(n^{1/3} (\log n)^{4/3})$ (Lem. 3.1); $O(n^{1/4} (\log n)^{1/2})$ (Lem. 3.4(a)) | 1-round Spielman good triples |
| Dbouk et al. (`arXiv:2612.24914`) & Novotný (`arXiv:2612.29404`, Thm. 1.3, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$; excludes all constituents and proper fusions of $H_p(3, 4)$) | Primitive non-geometric SRGs ($\lambda \le 3 m \mu$) | $O(\log n)$ | SRG eigenvalues ($-m$, Neumaier $\mu \le 2 m^4$) + multi-mark / moment masks |
| `TruthMines.CliqueGeometrySplitting` (#947) | Arbitrary-rank PCC ($r \ge 3$) | **High-$\lambda$ geometric** ($64 \rho \mu \le \lambda_{\min}^2$, $8 \rho^3 \le \lambda_{\min}^4$) | $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ | Emergent partial linear space + line-list transfer |
| **This package (`DirectedProgress.lean`)** | **Arbitrary-rank homogeneous CC / PCC ($r \ge 3$, incl. asymmetric $k^* \ne k$)** | $k \ne \mathrm{diag}$, $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$, and **directed separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$ | **$0$ ($|V| \le 1$); $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ ($|V| \ge 2$)** | Symmetry-free directed fiber list transfer $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$ |
| **This package (`MultiColorAveraging.lean` & `BilinearThreeByFourWitness.lean`)** | **Multiscale homogeneous CC / PCC ($r \ge 3$, witnessed by non-SRG rank-4 $H_p(3, 4)$ with $n_2 / n_1 \sim p^4$, $r_2 \ge p - 1 \to \infty$)** | Symmetric $\mathrm{domColor}$ ($2(1 + \rho) \le |V|$), **symmetric** $k \in J$ ($k^* = k$), $\rho \le A_0 n_k$, **separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k, k} + 2 \le n_k$, $\frac{7}{8} \frac{n_k^2}{|V|} \le \mu_k$, $\frac{1}{A_0} \le |V| p_k^h$, $(|V| p_k^h)^4 \le A_0^2 + r_k / U^{37}$, $\Phi_h \le A_0 r_k$, $p_k r_k^2 \le A_0$, $\mathcal{K}_h(z, w) \le A_0 p_k r_k$ | **$O_{h, A_0}(\log |V|)$** (`averagingPinBound h A₀ |V|`) | General-$h$ valency-weighted multi-color one-mark seed + 3-step capped neighbor averaging |
| **This package (`MultiColorNonGeometric.lean`)** | **Bounded-rank PCC ($r \le \beta + 2$ via $\rho \le \beta n_j$)** | Symmetric $\mathrm{domColor}$ ($2 \rho + 2 \le |V|$), `Denom * ρ^3 ≤ |V|^2`, $\rho \le \beta n_j$ ($\forall j \in J$), **symmetric** $k \in J$ ($k^* = k$), $\lambda_k^2 \le \Gamma_0 n_k \mu_k$ (unbounded $r_k \to \infty$) | **$O_{\beta, \Gamma_0}(\log |V|)$** (`nonGeometricPinBound β Γ₀ |V|`) | $h = 2$ capped averaging + dense-branch-free 3-step unique-$k$-neighbor set growth |

*(Scope note: when a rank-$r \ge 4$ PCC with $\rho = o(|V|^{2/3})$ has only **asymmetric** low-$\lambda$
colors with unbounded correlation $r_k \to \infty$, highly unbalanced diameter-2 valencies
$n_{\min} \ll \rho$ outside the general-$h$ averaging window, or mixed intermediate colors with
$\Gamma_0 n_k \mu_k < \lambda_k^2 < 64 \rho \mu$, closing those remaining regimes toward Babai and
Eberhard's general quasipolynomial PCC sandwich conjecture remains open.)*

## Module Structure

- `DirectedProgress.lean`: `maxInOverlap`, `directedOverlapPinBound`,
  `pcc_valency_sq_ge_dom_of_cube_lt`, `coherentConfig_directed_overlap_splitting`,
  `coherentConfig_directed_overlap_card_aut_bound`, and `pcc_asymmetric_low_lambda_card_aut_bound`.
- `WalkAndPairCriterion.lean`: `cfgWalkAvg`, `IsRandomCfgDensity`,
  `pcc_multicolor_offdiag_walk_bound`, and `config_pair_criterion`.
- `MultiColorAveraging.lean`: `averagingPinBound`, `nondomMaxOverlap`, `multiColorWeightedCorr`,
  `multiColorWeightedWalk`, `coherentConfig_multicolor_averaging_splitting`, and
  `coherentConfig_multicolor_averaging_card_aut_bound`.
- `BilinearThreeByFourWitness.lean`: `Bilinear3x4Vertex`, `matRank3x4`, `bilinear3x4ParamZ`,
  `bilinear3x4_p_eq`, `bilinear3x4Rank4PCC`, `bilinear3x4FusionGraph`,
  `bilinear3x4Rank4PCC_fusion_not_srg`, `bilinear3x4Rank4PCC_satisfies_averaging_hypotheses`,
  `bilinear3x4Rank4PCC_logarithmic_splitting`, `bilinear3x4Rank4PCC_card_aut_bound`, and
  `bilinear3x4Rank4PCC_enters_averaging_regime`.
- `SpreadAndGrowth.lean`: `nonGeomW`, `nonGeomDensityDenom`, `nonGeomBase`,
  `nonGeometricPinBound`, `pcc_nongeom_regime_bounds`, and `two_mark_growth_splitting`.
- `MultiColorNonGeometric.lean`: `pcc_nongeometric_low_lambda_splitting` and
  `pcc_nongeometric_low_lambda_card_aut_bound`.
