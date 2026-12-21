# Multicolor Capped-Averaging and Directed-Overlap Naive-Refinement Splitting for Higher-Rank Coherent Configurations

## Overview and Contribution to the Graph Isomorphism in P (`GI ∈ P`) Core Route

In Babai's combinatorial symmetry-breaking program for Graph Isomorphism (`GI ∈ P`) and primitive
coherent configurations (PCCs), Split-or-Johnson reduces large homogeneous coherent configurations
to uniprimitive coherent configurations $\mathfrak{X} = (V, c)$ on $n = |V|$ vertices with a
dominant symmetric color $\mathrm{domColor}$ ($n_{\mathrm{dom}} = \max_e n_e$) and nondominant
color set $J$ of total valency $\rho = \sum_{e \in J} n_e = n - 1 - n_{\mathrm{dom}}$.

For general non-exceptional PCCs of rank $r = |C| \ge 3$ (including asymmetric/oriented
configurations with $e^* \ne e$ and non-Schurian schemes), the best-known naive 1-dimensional
individualization-refinement (`1-WL` / `cfgWlColor`) splitting bounds in the literature come from
Babai (*Ann. of Math.* 113 (1981), 553–568; *J. Algebra* 444 (2015), Theorem 2.4) and Sun and
Wilmes (*STOC 2015*, [`arXiv:1510.02195v2`](https://arxiv.org/abs/1510.02195)):

1. **Large-$\rho$ distinguishing regime ($\rho \ge n^{2/3} (\log n)^{-1/3}$, Sun & Wilmes
   Definition 3.2 and Lemma 3.1)**:
   $O(n^{1/3} (\log n)^{4/3})$ individualizations via 1-step distinguishing numbers
   $O((n / D_{\min}) \log n)$, while Babai (*Ann. of Math.* 1981; *J. Algebra* 2015, Theorem 2.4)
   gives $O((n / \rho) \log n)$ for bounded rank. (At $\rho = \Theta(n^{2/3})$, the rank-4 Cameron
   schemes $H(3, m)$ and $J(m, 3)$ admit $O(m) = O(n^{1/3})$ resolving sets/bases, witnessing
   tightness of the **$n^{1/3}$ polynomial exponent**—though not the logarithmic factor—when those
   geometric exceptions are included.)
2. **Diameter-2 regime ($\rho = o(n^{2/3})$, Sun & Wilmes Lemma 2.2 and Lemma 3.4)**:
   $O(n^{1/4} (\log n)^{1/2})$ individualizations via Spielman-style 1-round good triples, split at
   $\lambda_i \lessgtr \varepsilon \sqrt{n}$ into:
   - **High-$\lambda$ clique-geometric PCCs ($\forall i \in J,\, \lambda_i \ge \varepsilon \sqrt{n}$,
     Theorem 2.4 and Lemma 3.4(b))**:
     upgraded in [`TruthMines.CliqueGeometrySplitting`](../CliqueGeometrySplitting/README.md) to
     $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ individualizations ($O(\log n)$ for
     $\lambda_{\min} = \Omega(\sqrt{n})$).
   - **Low-$\lambda$ non-geometric regime ($\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$,
     Lemma 3.4(a))**:
     for **rank-3 symmetric strongly regular graphs (SRGs)**, Dbouk, Germany, Mouawad, and Najem
     ([`arXiv:2612.24914`](https://arxiv.org/abs/2612.24914), Theorem 2.1, Dec. 15, 2026) proved
     $O(\log n)$ base size and $O(\log n)$-dimensional WL identification (using restricted-walk /
     counting-logic predicates in general and ordinary `1-WL` refinement in specified parameter
     ranges), and Novotný ([`arXiv:2612.29404v1`](https://arxiv.org/abs/2612.29404), Theorem 1.3
     and §1.5, Dec. 17, 2026) proved that **ordinary `1-WL` colour refinement** after $O(\log n)$
     individualizations produces a discrete coloring across all non-geometric primitive SRGs.

In Section 9 (*Concluding remarks*, p. 33) of `arXiv:2612.29404v1`, Novotný poses the direct
higher-rank question:

> "A more conceptual question is whether the methods extend to other classes of highly regular
> structures, such as primitive coherent configurations of bounded rank or distance-regular graphs
> of bounded diameter, whose automorphism groups have been studied, for instance, in [SW15, Wil16]."

Meanwhile, on the permutation-group side, Kivva (*J. Comb. Theory Ser. B* 149 (2021), 115–151,
[`arXiv:1802.06959`](https://arxiv.org/abs/1802.06959); *J. Comb. Theory Ser. B* 164 (2024),
245–298, [`arXiv:2110.13861`](https://arxiv.org/abs/2110.13861)) and Pyber and Skresanov
(*J. Comb. Theory Ser. B* 172 (2025), 94–114, [`arXiv:2312.00383`](https://arxiv.org/abs/2312.00383))
established linear and quasi-linear **minimal degree (motion)** lower bounds
$\operatorname{motion}(\mathfrak{X}) \ge \gamma n$ for non-Cameron rank-4 PCCs and
$\operatorname{motion}(G) \ge C n / d^6$ for non-Johnson/Hamming/crown distance-regular graphs of
diameter $d \ge 3$. However, linear motion yields only an $O(1)$ one-step distinguishing bound for
$\operatorname{Aut}(\mathfrak{X})$ (and Pyber–Skresanov Theorem 1.6 obtains $(\log n)^{O(1)}$
permutation-group base size only under the group-theoretic assumption that $\operatorname{Aut}(G)$
acts edge-transitively on both $G$ and $G_2$), providing **no** $O(\log n)$ splitting bound for
combinatorial naive `1-WL` (`cfgWlColor`) individualization-refinement.

This package gives an **eigenvalue-free $O_{h, A_0}(\log |V|)$ naive 1-dimensional
configuration-refinement (`cfgWlColor`) splitting theorem** for multiscale higher-rank homogeneous
coherent configurations across unbounded correlation $r_k \to \infty$, together with a
**kernel-checked non-SRG rank-4 PCC and diameter-3 distance-regular witness family $H_p(3, 4)$**:

1. **General-$h$ Multiscale Capped Neighbor-Averaging Splitting Across Unbounded Correlation
   $r_k \to \infty$ (`coherentConfig_multicolor_averaging_splitting` in `MultiColorAveraging.lean`,
   built on `DirectedProgress.lean` and `WalkAndPairCriterion.lean`)**:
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
     individualizations uniformly as $r_k = (\max_{\ell \in J} p^\ell_{k, k}) / \mu_k \to \infty$
     (packaged with the one-line discreteness consequence
     `coherentConfig_multicolor_averaging_card_aut_bound` via `card_configAut_le_pow_of_isDiscrete`).
   - Its bounded-correlation branch ($r_k \le U^{40}$) is discharged by a standalone symmetry-free
     directed-overlap splitting engine (`coherentConfig_directed_overlap_splitting` in
     `DirectedProgress.lean`): for any homogeneous coherent configuration and any non-diagonal color
     $k$ satisfying $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$ and
     directed separation $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$, naive
     `cfgWlColor` splits the configuration in `directedOverlapPinBound |V| K₀` ($0$ for $|V| \le 1$
     and $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ for $|V| \ge 2$). While this lemma imposes no
     explicit symmetry hypothesis $k^* = k$ or pointwise out-overlap assumption, Frobenius norm
     equality $\|A_k^{\mathsf{T}} A_k\|_F^2 = \|A_k A_k^{\mathsf{T}}\|_F^2$ still bounds the average
     transpose overlap whenever $K_0$ is fixed.
2. **Certified Non-SRG Rank-4 PCC & Diameter-3 DRG Witness: Bilinear Forms Scheme $H_p(3, 4)$
   (`bilinear3x4Rank4PCC`, `bilinear3x4Rank4PCC_fusion_not_srg`,
   `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`
   in `BilinearThreeByFourWitness.lean`)**:
   - Constructs the classical rank-4 bilinear forms association scheme (and diameter-3
     distance-regular graph) $H_p(3, 4)$ on $V = M_{3 \times 4}(\mathbb{F}_p)$ ($|V| = p^{12}$,
     prime $p \ge 3$) colored by $\operatorname{rank}(Y - X) \in \{0, 1, 2, 3\}$, computes all
     $4^3 = 64$ intersection numbers $p^c_{i, j}$ in closed polynomial form (`bilinear3x4_p_eq`),
     and proves primitivity.
   - **Strict non-reducibility to SRG results (`bilinear3x4Rank4PCC_fusion_not_srg`)**: proves that
     **no constituent graph and no proper non-empty symmetric color-fusion graph** ($S \subsetneq
     \{1, 2, 3\}$, $S \ne \emptyset$) of $H_p(3, 4)$ is strongly regular ($\neg \operatorname{IsSRGWith}$
     for all parameters). Consequently, neither Novotný (`arXiv:2612.29404v1`, Theorem 1.3) nor
     Dbouk et al. (`arXiv:2612.24914`) applies to any constituent or fusion of $H_p(3, 4)$.
   - **Why `1-WL` splitting (rather than `|Aut|`) is the substantive advance on $H_p(3, 4)$**:
     algebraically, Hua's fundamental theorem of rectangular matrix geometry over $\mathbb{F}_p$
     classifies rank-1-preserving bijections as $X \mapsto T X S + R$, so
     $|\operatorname{Aut}(H_p(3, 4))| = O(p^{37}) = |V|^{O(1)}$ is already polynomial. However,
     Hua's algebraic classification gives no bound on how many individualizations **combinatorial
     naive `1-WL` (`cfgWlColor`)** requires to split $H_p(3, 4)$, where $\rho \sim p^{10} =
     \Theta(|V|^{5/6})$ causes Babai's general bounded-rank `1-WL` upper bound $O((|V| / \rho) \log |V|)$
     to evaluate to $O(|V|^{1/6} \log |V|)$ and Sun–Wilmes Lemma 3.1 to give
     $O(|V|^{1/3} (\log |V|)^{4/3})$, while $\lambda_2^2 = \Theta(p^{16}) \ll \rho \mu_2 =
     \Theta(p^{18})$ falls far below `CliqueGeometrySplitting`.
   - **Multiscale diverging correlation & asymptotic regime note
     (`bilinear3x4Rank4PCC_enters_averaging_regime`)**:
     $H_p(3, 4)$ has unbounded valency ratio $n_2 / n_1 \sim p^4 \to \infty$, satisfies all
     hypotheses of `coherentConfig_multicolor_averaging_splitting` on color $k = 2$ at
     $(h = 6, A_0 = 256)$, and has diverging correlation $r_2 = p^1_{2, 2} / p^3_{2, 2} \ge p - 1
     \to \infty$, entering the genuine unbounded-correlation capped-averaging branch
     ($r_2 > U^{40} = 16512^{40}$) for infinitely many primes $p$ and splitting in
     `averagingPinBound 6 256 (p ^ 12) = O(log |V|)` pins. Explicitly, the unoptimized constant
     `16512^250 ≈ 10^1054` in `averagingPinBound 6 256` makes this logarithmic bound purely
     **asymptotic as $p \to \infty$** (dropping below $|V| = p^{12}$ once $p \gtrsim 10^{88}$ and
     entering the $r_2 > U^{40}$ branch once $p \gtrsim 10^{169}$).

## Direct Technical Comparison with Novotný (`arXiv:2612.29404v1`, Proposition 5.2 and Section 7)

While the Rayleigh inequality $v^{\mathsf{T}} A_k v \ge \lambda_{\min}(A_k) \|v\|^2$ holds for every
real symmetric constituent matrix $A_k$ and some higher-rank PCCs do contain an SRG constituent (for
instance, the rank-4 split-lattice configuration in
`TruthMines/CliqueGeometrySplitting/CoherentCliqueEmergence.lean`), a non-SRG constituent $A_k$ in
rank $r \ge 4$ splits non-edges into $r - 2 \ge 2$ distinct colors with unequal common-neighbor
overlaps $p^\ell_{k, k}$. In particular, the 3-term SRG quadratic equation
$A_k^2 = d_k I + \lambda A_k + \mu(J - I - A_k)$, the rank-3 spectral formula
$d_k = \mu + m(\lambda - \mu + m)$, and Neumaier's SRG claw bound $\mu \le 2 m^4$ are unavailable
for non-SRG constituents, and on $H_p(3, 4)$ every constituent and proper nonempty symmetric fusion
fails `IsSRGWith` (`bilinear3x4Rank4PCC_fusion_not_srg`). Our multicolor averaging proof replaces
the SRG-specific steps as follows:

| Component | Rank-3 SRG Proof (Novotný, `arXiv:2612.29404v1`) | Higher-Rank Coherent Configuration Proof (This Package) |
| :--- | :--- | :--- |
| **Witness-List Transfer** | **Section 3 (`Lemma 3.3`)**: undirected closed neighborhood $N[u]$ on a single graph $G$. | **`exists_discrete_pins_of_col_progress` (`ListProgress.lean`) & `coherentConfig_directed_overlap_splitting` (`DirectedProgress.lean`)**: arbitrary reflexive `cfgWlColor`-visible directed fiber $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$. |
| **Random-Density Pair Criterion** | **Proposition 5.2**: uniform complement codegree $\mu$ across all non-edges; symmetric graph `1-WL`. | **`config_pair_criterion` (`WalkAndPairCriterion.lean`)**: uses dominant-color overlap $\mu_k = p^{\mathrm{domColor}}_{k, k} \ge \frac{7}{8} \frac{n_k^2}{|V|}$, bounds total nondominant mass $(1 + \rho)\kappa \le |V|/16$, and drives full multi-color `cfgWlColor`. |
| **One-Mark Seed & Capped Neighbor Averaging** | **Section 7 (`Lemmas 7.1–7.3`)**: single overlap ratio $r = \lambda / \mu$ and single-edge walk term $r^{h - 1}(P A P)_{x, y}$ evaluated via $A^2 = d I + \lambda A + \mu(J - I - A)$. | **`one_mark_seed_h` & `coherentConfig_multicolor_averaging_splitting` (`MultiColorAveraging.lean`)**: introduces valency-weighted $(h - 1)$-correlation $\Phi_h = \sum_{b \in J} \frac{n_b}{n_k} (p^b_{k, k} / \mu_k)^{h - 1}$ and $(h - 1)$-weighted walk kernel $\mathcal{K}_h(z, w)$, contracting in 3 capped averaging rounds ($4h - 3$ pins/round) across multiscale valencies ($n_2 / n_1 \sim p^4$ on $H_p(3, 4)$). |

## Comparison Against Closest Prior Art

| Result | Structure Class & Rank | Exact Hypotheses / Parameter Regime | Bound Established | Proof Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| Babai (*Ann. of Math.* 1981; *J. Algebra* 2015, Thm. 2.4) | Arbitrary-rank / bounded-rank PCC ($r \ge 3$) | General $n$; or bounded rank with nondominant valency $\rho$ | $O(\sqrt{n} \log n)$ general; $O((n / \rho) \log n)$ bounded-rank `1-WL` ($O(n^{1/6} \log n)$ on $H_p(3, 4)$) | 1-step distinguishing number $D_{\min}$ |
| Sun & Wilmes (*STOC 2015*, `arXiv:1510.02195v2`, Thm. 1.1, Lem. 3.1 & Lem. 3.4(a)) | Arbitrary-rank PCC ($r \ge 3$, incl. oriented) | Lem. 3.1: $\rho \ge n^{2/3} (\log n)^{-1/3}$; Lem. 3.4(a): $\rho = o(n^{2/3})$ and $\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$ | $O(n^{1/3} (\log n)^{4/3})$ (Lem. 3.1); $O(n^{1/4} (\log n)^{1/2})$ (Lem. 3.4(a)) `1-WL` | 1-round Spielman good triples |
| Kivva (`arXiv:1802.06959`, `arXiv:2110.13861`) & Pyber–Skresanov (`arXiv:2312.00383`, Thm. 1.6) | Non-Cameron rank-4 PCCs & diameter-$d \ge 3$ DRGs (incl. $H_p(3, 4)$) | Non-Johnson/Hamming/crown DRGs; Thm. 1.6 additionally assumes $\operatorname{Aut}(G)$ is edge-transitive on $G$ and $G_2$ | $\operatorname{motion} \ge \gamma n$ or $C n / d^6$; group base $O((\log n)^9)$ under edge-transitivity (**no `1-WL` bound**) | Geodesic/metric classification & motion-to-base lemma |
| Dbouk et al. (`arXiv:2612.24914`, Thm. 2.1, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$) | Primitive non-geometric SRGs | $O(\log n)$ base size & $\dim_{\mathrm{WL}}$ (ordinary `1-WL` in sub-ranges; stronger walk predicates in general) | Restricted-walk counting + SRG spectrum |
| Novotný (`arXiv:2612.29404v1`, Thm. 1.3, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$; excludes all constituents and proper fusions of $H_p(3, 4)$) | Primitive non-geometric SRGs ($\lambda \le 3 m \mu$) | $O(\log n)$ ordinary `1-WL` pins | SRG quadratic identity + eigenvalues ($-m$, Neumaier $\mu \le 2 m^4$) + witness lists |
| `TruthMines.CliqueGeometrySplitting` (#947) | Arbitrary-rank PCC ($r \ge 3$) | **High-$\lambda$ geometric** ($64 \rho \mu \le \lambda_{\min}^2$, $8 \rho^3 \le \lambda_{\min}^4$) | $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ `cfgWlColor` pins | Emergent partial linear space + line-list transfer |
| **This package (`DirectedProgress.lean`)** | **Arbitrary-rank homogeneous CC ($r \ge 3$, no explicit $k^* = k$ assumption)** | $k \ne \mathrm{diag}$, $1 \le K_0$, $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$, and **directed separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$ | **$0$ ($|V| \le 1$); $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ ($|V| \ge 2$) `cfgWlColor` pins** | Symmetry-free directed fiber list transfer $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$ |
| **This package (`MultiColorAveraging.lean` & `BilinearThreeByFourWitness.lean`)** | **Multiscale homogeneous CC / PCC ($r \ge 3$, witnessed asymptotically by non-SRG rank-4 PCC & diameter-3 DRG $H_p(3, 4)$ with $n_2 / n_1 \sim p^4$, $r_2 \ge p - 1 \to \infty$)** | Symmetric $\mathrm{domColor}$ ($2(1 + \rho) \le |V|$), **symmetric** $k \in J$ ($k^* = k$), $\rho \le A_0 n_k$, **separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k, k} + 2 \le n_k$, $\frac{7}{8} \frac{n_k^2}{|V|} \le \mu_k$, $\frac{1}{A_0} \le |V| p_k^h$, $(|V| p_k^h)^4 \le A_0^2 + r_k / U^{37}$, $\Phi_h \le A_0 r_k$, $p_k r_k^2 \le A_0$, $\mathcal{K}_h(z, w) \le A_0 p_k r_k$ | **$O_{h, A_0}(\log |V|)$** (`averagingPinBound h A₀ |V|`) `cfgWlColor` pins (asymptotic as $p \to \infty$ on $H_p(3, 4)$) | General-$h$ valency-weighted multi-color one-mark seed + 3-step capped neighbor averaging |

## Module Structure

- `DirectedProgress.lean`: `maxInOverlap`, `directedOverlapPinBound`, coherent double-counting
  identities, and `coherentConfig_directed_overlap_splitting`.
- `WalkAndPairCriterion.lean`: `cfgWalkAvg`, `IsRandomCfgDensity`, walk operator stability lemmas,
  and `config_pair_criterion`.
- `MultiColorAveraging.lean`: `averagingPinBound`, `nondomMaxOverlap`, `multiColorWeightedCorr`,
  `multiColorWeightedWalk`, `coherentConfig_multicolor_averaging_splitting`, and its packaging
  corollary `coherentConfig_multicolor_averaging_card_aut_bound`.
- `BilinearThreeByFourWitness.lean`: `Bilinear3x4Vertex`, `matRank3x4`, `bilinear3x4ParamZ`,
  `bilinear3x4_p_eq`, `bilinear3x4Rank4PCC`, `bilinear3x4FusionGraph`,
  `bilinear3x4Rank4PCC_fusion_not_srg`, `bilinear3x4Rank4PCC_satisfies_averaging_hypotheses`,
  `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`.
