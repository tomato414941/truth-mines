# Non-Geometric and Directed Overlap Naive-Refinement Splitting for Arbitrary-Rank Coherent Configurations

## Overview and Contribution to the Graph Isomorphism in P (`GI ∈ P`) Core Route

In Babai's combinatorial symmetry-breaking program for Graph Isomorphism (`GI ∈ P`) and primitive
coherent configurations (PCCs), Split-or-Johnson reduces large homogeneous coherent configurations
to uniprimitive coherent configurations $\mathfrak{X} = (V, c)$ on $n = |V|$ vertices with a
dominant symmetric color $1$ ($n_1 = \max_e n_e$) and nondominant color set $J$ of total valency
$\rho = \sum_{e \in J} n_e = n - 1 - n_1$.

For general non-exceptional PCCs of arbitrary rank $r = |C| \ge 3$ (including asymmetric/oriented
configurations with $e^* \ne e$ and non-Schurian association schemes), the best-known naive
1-dimensional individualization-refinement (`1-WL`) splitting bounds in the literature are due to
Sun and Wilmes (*STOC 2015*, [`arXiv:1510.02195`](https://arxiv.org/abs/1510.02195)):

1. **Large-$\rho$ distinguishing regime ($\rho \ge n^{2/3} (\log n)^{-1/3}$, Lemma 2.1)**:
   $O(n^{1/3} (\log n)^{4/3})$ individualizations via 1-step distinguishing numbers
   $O((n / D_{\min}) \log n)$ (tight at $\rho = \Theta(n^{2/3})$ due to the rank-4 Cameron schemes
   $J(m, 3)$ and $H(3, m)$, while Babai, *J. Algebra* 2015, Theorem 2.4 gives
   $O((n / \rho) \log n)$ for bounded rank when $\rho = \Theta(n)$).
2. **Diameter-2 regime ($\rho = o(n^{2/3})$, Lemma 2.4)**:
   $O(n^{1/4} (\log n)^{1/2})$ individualizations via Spielman-style 1-round good triples, split at
   $\lambda_i \lessgtr \varepsilon \sqrt{n}$ into:
   - **Branch (b) — High-$\lambda$ clique-geometric PCCs ($\forall i \in J,\, \lambda_i \ge \varepsilon \sqrt{n}$)**:
     upgraded in [`TruthMines.CliqueGeometrySplitting`](../CliqueGeometrySplitting/README.md) to
     $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ individualizations ($O(\log n)$ for
     $\lambda_{\min} = \Omega(\sqrt{n})$).
   - **Branch (a) — Low-$\lambda$ non-geometric PCCs ($\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$)**:
     resolved to $O(\log n)$ for **rank-3 symmetric strongly regular graphs (SRGs) only** by Dbouk,
     Germany, Mouawad, and Najem ([`arXiv:2612.24914`](https://arxiv.org/abs/2612.24914), Dec. 15,
     2026) and Novotný ([`arXiv:2612.29404`](https://arxiv.org/abs/2612.29404), Dec. 17, 2026),
     leaving all **rank $r \ge 4$** symmetric and asymmetric PCCs at Sun and Wilmes's
     $O(n^{1/4} (\log n)^{1/2})$ bound (explicitly posed as an open question in Novotný,
     `arXiv:2612.29404`, §9).

This package establishes **logarithmic $O(\log |V|)$ naive 1-dimensional vertex-refinement
(`cfgWlColor`) splitting and $|V|^{O(\log |V|)}$ configuration automorphism bounds** across two
complementary non-geometric arbitrary-rank regimes where SRG spectral methods do not apply:

1. **Directed Peak-to-Average Overlap Splitting for Arbitrary-Rank Oriented Configurations
   (`coherentConfig_directed_overlap_splitting`, `coherentConfig_directed_overlap_card_aut_bound`,
   and `pcc_asymmetric_low_lambda_card_aut_bound` in `DirectedProgress.lean`)**:
   - Eliminates symmetry of the witness-list transfer relation $\Gamma$ in randomized potential
     decay, passing lists along a single **directed** constituent fiber
     $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$.
   - For **any** arbitrary-rank homogeneous coherent configuration (with **no** $\rho = o(|V|^{2/3})$
     bound, **no** valency-balance bound, and **no** symmetry or $\lambda_{k^*}$ bound) possessing a
     non-diagonal color $k$ with peak-to-average in-neighbor overlap
     $|V| \cdot \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$ and
     $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$, naive 1-WL splits the
     configuration in `directedOverlapPinBound |V| K₀ = O(K₀^4 log |V|)` pins.
   - Combined with a finite, non-asymptotic proof of Sun and Wilmes's diameter-2 constituent sphere
     bound (`pcc_valency_sq_ge_dom_of_cube_lt`: $\rho^3 < n_1^2 \implies \forall i \in J,\, n_1 \le n_i^2$),
     this yields $O(K_0^4 \log |V|)$ splitting in Sun and Wilmes's asymmetric low-$\lambda$ regime
     $|V| \lambda_k \le K_0 n_k n_{\min}$ even when the transpose color $k^*$ has $\lambda_{k^*} = \Omega(n_k)$.
2. **Eigenvalue-Free Multi-Color Two-Mark Growth and 3-Step Capped Averaging for Unbounded
   Correlation $r_k \to \infty$ (`pcc_nongeometric_low_lambda_splitting` and
   `pcc_nongeometric_low_lambda_card_aut_bound` in `MultiColorNonGeometric.lean`)**:
   - When $1 \ll r_k = (\max_{\ell \in J} p^\ell_{k, k}) / p^{\mathrm{domColor}}_{k, k} \to \infty$
     is unbounded (all the way up to the Metsch local-clique threshold
     $\lambda_k^2 \le \Gamma_0 n_k \mu_k$), single-vertex random labels fail ($\kappa_k \asymp r_k \to \infty$),
     while Novotný's rank-3 SRG proof (`arXiv:2612.29404`, §§5–7) relies on SRG quadratic
     eigenvalue identities ($d = \mu + m(\lambda - \mu + m)$), Neumaier's claw bound $\mu \le 2 m^4$,
     and the least-eigenvalue Rayleigh quotient $v^{\mathsf{T}} A v \ge -m \|v\|^2$, none of which
     hold in higher-rank coherent configurations whose non-edges split into $r - 2$ colors.
   - In the finite diameter-2 PCC regime `nonGeomDensityDenom β Γ₀ * ρ^3 ≤ |V|^2` with balanced
     nondominant valencies $\rho \le \beta n_{\min}$, two structural simplifications eliminate all
     spectral arguments:
     1. **`h = 2` collapse of the dense rich-line branch**: $n_k p_k^2 \le \varepsilon^2$ holds
        already for two-vertex intersections $X = \mathfrak{X}_k(u_1) \cap \mathfrak{X}_k(u_2)$, and
        $M \le (2 + 4 \beta \Gamma_0) \mathbb{E}[|X|]$ rules out the dense branch (`Lemma 6.4(b)`)
        completely; for $M \ge r_k^{1/5}$, 6 single-neighbor set-growth rounds (`≤ 8` pins per step)
        with linear spread growth reach $|S| \ge r_k$.
     2. **Multi-color triple-count walk inequality and 3-step capped neighbor averaging**: Sun and
        Wilmes's coherent triple-count inequality across all $j \in J$ replaces $(A^3)_{x, y}$ to
        prove $(P_k A_J P_k)_{x, y} \le C(\beta, \Gamma_0) p_k$ ($x \ne y$) and
        $(P_k A_J P_k)_{x, x} \le 2 \beta p_k r_k$ purely combinatorially; for $M < r_k^{1/5}$,
        seeding $f_1$ on the deterministic-size $k$-common neighborhood of a random $\ell_*$-colored
        pair ($|S| = \Lambda_k$, $\mathbb{E}[(f_1)_x] = 1$) and applying 3 capped averaging steps
        (`≤ 5` pins per step) contracts $\mathbb{E}[(P_k f)_x (P_k f)_y]$ to $O_{\beta, \Gamma_0}(1)$,
        yielding `nonGeometricPinBound β Γ₀ |V| = O_{β, Γ₀}(log |V|)` individualizations.
3. **Certified Infinite Rank-4 Non-SRG Non-Geometric Witness (`bilinearLineRank4PCC` and
   `bilinearLineRank4PCC_exists_discrete_pins` in `RankFourWitness.lean`)**:
   - Constructs an infinite family of genuine **rank-4** primitive coherent configurations on
     $V = (\mathbb{F}_p^2)^2$ ($|V| = p^4$, prime $p \ge 5$) with $\rho = (p + 1)(p^2 - 1) = \Theta(|V|^{3/4})$
     and $D_{\min} \le 2 \rho + 2 = O(|V|^{3/4})$:
     - Babai's 1-step distinguishing bound $O((|V| / D_{\min}) \log |V|)$ and bounded-rank
       $O((|V| / \rho) \log |V|)$ bound give only $\Omega(|V|^{1/4} \log |V|)$ pins;
     - Sun and Wilmes (*STOC 2015*, Lemma 2.1 for $\rho \ge |V|^{2/3}$) gives only
       $O(|V|^{1/3} (\log |V|)^{4/3})$ pins;
     - Rank-3 SRG theorems do not apply (`rank = 4`), and `CliqueGeometrySplitting` does not apply
       because $\lambda_3^2 = (2 p^2 - 3 p)^2 < 64 \rho \mu = \Theta(p^5)$;
     - `coherentConfig_directed_overlap_splitting` certifies discrete `cfgWlColor` splitting within
       `directedOverlapPinBound (p ^ 4) 3 = O(log |V|)` individualizations.

## Comparison Against Closest Prior Art

| Result | Structure Class & Rank | Parameter Regime | Individualizations for Discrete `1-WL` | Proof Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| Babai (*Ann. Math.* 1981; *J. Algebra* 2015) | Arbitrary-rank PCC ($r \ge 3$) | General / bounded-rank $\rho$ | $O(\sqrt{n} \log n)$ general; $O((n / \rho) \log n)$ bounded rank ($\Omega(n^{1/4} \log n)$ on `bilinearLineRank4PCC`) | 1-step distinguishing number $D_{\min}$ |
| Sun & Wilmes (*STOC 2015*, `arXiv:1510.02195`, Thm. 1.1 & Lem. 2.4(a)) | Arbitrary-rank PCC ($r \ge 3$, incl. oriented) | $\rho \ge n^{2/3} (\log n)^{-1/3}$ or ($\rho = o(n^{2/3})$ and $\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$) | $O(n^{1/3} (\log n)^{4/3})$ / $O(n^{1/4} (\log n)^{1/2})$ | 1-round Spielman good triples |
| Dbouk et al. (`arXiv:2612.24914`) & Novotný (`arXiv:2612.29404`, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$) | Primitive non-geometric SRGs ($\lambda \le 3 m \mu$) | $O(\log n)$ | Undirected SRG eigenvalues ($-m$, Neumaier $\mu \le 2 m^4$) + multi-mark / moment masks |
| `TruthMines.CliqueGeometrySplitting` (#947) | Arbitrary-rank PCC ($r \ge 3$) | **High-$\lambda$ geometric** ($64 \rho \mu \le \lambda_{\min}^2$, $8 \rho^3 \le \lambda_{\min}^4$) | $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ | Emergent partial linear space + line-list transfer |
| **This package (`DirectedProgress.lean`)** | **Arbitrary-rank CC / PCC ($r \ge 3$, incl. asymmetric $k^* \ne k$)** | **Bounded directed overlap** $|V| \max(1, \Lambda_k^*) \le K_0 n_k^2$ (any $\rho$; includes `bilinearLineRank4PCC` at $\rho = \Theta(n^{3/4})$ and asymmetric low-$\lambda_k$ with unrestricted $\lambda_{k^*}$) | **$O(K_0^4 \log |V|)$** | Symmetry-free directed fiber list transfer $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$ |
| **This package (`MultiColorNonGeometric.lean`)** | **Arbitrary-rank PCC ($r \ge 3$)** | **Diameter-2 non-geometric across unbounded $r_k \to \infty$** (`Denom * ρ^3 ≤ |V|^2`, $\rho \le \beta n_{\min}$, $\lambda_k^2 \le \Gamma_0 n_k \mu_k$) | **$O_{\beta, \Gamma_0}(\log |V|)$** | Eigenvalue-free $h = 2$ dense-branch collapse + multi-color triple-count walk bound + 6-step linear-spread growth / 3-step capped averaging |

*(Scope note: when a rank-$r \ge 4$ PCC with $\rho = o(|V|^{2/3})$ has mixed geometric and
non-geometric constituent colors with $\Gamma_0 n_k \mu_k < \lambda_k^2 < 64 \rho \mu$ or highly
unbalanced nondominant valencies $n_{\min} \ll \rho$ and unbounded $\kappa_k$, neither
`CliqueGeometrySplitting` nor `MultiColorNonGeometric` yet covers that intermediate mixed-color
window; closing it remains open toward Babai and Eberhard's general quasipolynomial PCC sandwich
conjecture.)*

## Module Structure

- `DirectedProgress.lean`: `maxInOverlap`, `directedOverlapPinBound`,
  `pcc_valency_sq_ge_dom_of_cube_lt`, `coherentConfig_directed_overlap_splitting`,
  `coherentConfig_directed_overlap_card_aut_bound`, and `pcc_asymmetric_low_lambda_card_aut_bound`.
- `MultiColorNonGeometric.lean`: `nonGeomDensityDenom`, `nonGeometricPinBound`,
  `pcc_nongeometric_low_lambda_splitting`, and `pcc_nongeometric_low_lambda_card_aut_bound`.
- `RankFourWitness.lean`: `BilinearLineVertex`, `bilinearLineColor`, `bilinearLineStructConst`,
  `bilinearLineRank4PCC`, and `bilinearLineRank4PCC_exists_discrete_pins`.
