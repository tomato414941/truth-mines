# Multicolor Capped-Averaging and Directed-Overlap Naive-Refinement Splitting for Higher-Rank Coherent Configurations

## Overview and Contribution to the Graph Isomorphism in P (`GI ∈ P`) Core Route

In Babai's quasipolynomial-time Graph Isomorphism framework ([`arXiv:1512.03547`](https://arxiv.org/abs/1512.03547)),
the **Split-or-Johnson theorem (Theorem 7.3.1, p. 45)** takes a **uniprimitive** coherent
configuration $\mathfrak{X} = (V, c)$ on $n = |V|$ vertices as input and produces either a
symmetry-breaking invariant partition (or smaller UPCC reduction) or a giant embedded Johnson
scheme. In the combinatorial individualization-refinement (`1-WL` / `cfgWlColor`) analysis of
primitive coherent configurations (PCCs) of rank $r = |C| \ge 3$ (Sun & Wilmes, *STOC 2015*,
[`arXiv:1510.02195v2`](https://arxiv.org/abs/1510.02195), §2, p. 10), configurations divide into
those without a dominant color ($\rho \ge n / 2$) and those with a **dominant color**
$\mathrm{domColor}$ of valency $n_{\mathrm{dom}} \ge n / 2$ (automatic whenever
$2(1 + \rho) \le n$, where $\rho = \sum_{e \in J} n_e = n - 1 - n_{\mathrm{dom}}$ is the total
nondominant valency, in which case $\mathrm{domColor}^* = \mathrm{domColor}$ is necessarily
symmetric). Within this package, `coherentConfig_directed_overlap_splitting` applies to **any**
homogeneous coherent configuration without assuming primitivity, color symmetry, or a dominant
color, whereas `coherentConfig_multicolor_averaging_splitting` works in the symmetric
dominant-color regime ($2(1 + \rho) \le |V|$, $\mathrm{domColor}^* = \mathrm{domColor}$) on a
symmetric active nondominant color $k \in J$ ($k^* = k$).

For general non-exceptional PCCs of rank $r = |C| \ge 3$ (including asymmetric/oriented
configurations with $e^* \ne e$ and non-Schurian schemes), the best-known naive 1-dimensional
individualization-refinement (`1-WL` / `cfgWlColor`) splitting bounds in the literature come from
Babai (*Ann. of Math.* (2) 113 (1981), 553–568) and Sun and Wilmes (*STOC 2015*,
[`arXiv:1510.02195v2`](https://arxiv.org/abs/1510.02195)):

1. **Large-$\rho$ distinguishing regime ($\rho \ge n^{2/3} (\log n)^{-1/3}$, Sun & Wilmes
   Definition 3.2 and Lemma 3.1; Babai 1981)**:
   $O(n^{1/3} (\log n)^{4/3})$ individualizations via 1-step distinguishing numbers
   $O((n / D_{\min}) \log n)$ (Babai 1981, Lemma 5.4), while for **bounded rank $r$**, Babai
   (*Ann. of Math.* 113 (1981), Theorem 2.4; cf. Sun & Wilmes `arXiv:1510.02195v2`, §3 p. 14 and
   §10) gives $O((n / \rho) \log n)$ individualizations (and $O(\sqrt{n} \log n)$ for arbitrary-rank
   non-complete PCCs). At $\rho = \Theta(n^{2/3})$, the rank-4 Cameron schemes $H(3, m)$ and
   $J(m, 3)$ admit $O(m) = O(n^{1/3})$ resolving sets/bases, witnessing tightness only of the
   **$n^{1/3}$ polynomial exponent**—not the logarithmic factor—when those geometric exceptions are
   included.
2. **Diameter-2 regime ($\rho = o(n^{2/3})$, Sun & Wilmes Lemma 2.2 and Lemma 3.4)**:
   $O(n^{1/4} (\log n)^{1/2})$ individualizations via Spielman-style 1-round good triples, split at
   $\lambda_i \lessgtr \varepsilon \sqrt{n}$ into:
   - **High-$\lambda$ clique-geometric PCCs ($\forall i \in J,\, \lambda_i \ge \varepsilon \sqrt{n}$,
     Theorem 2.4 and Lemma 3.4(b))**:
     formalized in [`TruthMines.CliqueGeometrySplitting`](../CliqueGeometrySplitting/README.md)
     (`pcc_high_lambda_dichotomy`), which under $\lambda_{\min} \ge 32$,
     $\forall i \in J,\, \lambda_{\min} \le \lambda_i$, $64 \rho \mu \le \lambda_{\min}^2$, and
     $8 \rho^3 \le \lambda_{\min}^4$ proves that **either** $\mathfrak{X}$ is a rank-3 triangular
     or square-lattice exception (`|C| = 3` and `IsTriangularOrSquareLattice`, which requires
     $\Omega(\sqrt{n})$ pins) **or** `cfgWlColor` splits in
     $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ individualizations ($O(\log n)$ for
     $\lambda_{\min} = \Omega(\sqrt{n})$).
   - **Low-$\lambda$ non-geometric regime ($\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$,
     Lemma 3.4(a))**:
     for **rank-3 symmetric strongly regular graphs (SRGs)**, Dbouk, Germany, Mouawad, and Najem
     ([`arXiv:2612.24914`](https://arxiv.org/abs/2612.24914), Dec. 15, 2026) proved $O(\log n)$
     base size and $\dim_{\mathrm{WL}}(G) = O(\log n)$ across all primitive non-geometric SRGs
     (**Theorem 1.1**, p. 4, and **Corollary 1.1**, p. 8, using restricted-walk / counting-logic
     predicates via Theorem 1.2) and established ordinary `1-WL` colour-refinement splitting in
     three specific SRG parameter ranges (**Theorem 2.1**, p. 13); Novotný
     ([`arXiv:2612.29404v1`](https://arxiv.org/abs/2612.29404), **Theorem 1.3**, p. 2, and §1.5,
     p. 5, Dec. 17, 2026) proved that **ordinary `1-WL` colour refinement** after $O(\log n)$
     individualizations produces a discrete coloring across **all** primitive SRGs outside the
     triangular and square-lattice graphs and their complements (building on his internal
     bounded-clique subcase **Theorem 5.1**, p. 14, for $d \le (n - 1)/2$ and
     $\lambda \le 3 m \mu$).

In Section 9 (*Concluding remarks*, p. 33) of `arXiv:2612.29404v1`, Novotný poses the higher-rank
open question:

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

As a **partial step toward** Novotný's higher-rank question, this package formalizes an
**eigenvalue-free $O_{h, A_0}(\log |V|)$ naive 1-dimensional configuration-refinement
(`cfgWlColor`) splitting theorem** for multiscale higher-rank homogeneous coherent configurations
across unbounded correlation $r_k \to \infty$, together with a **kernel-checked non-SRG rank-4
association-scheme witness family $H_p(3, 4)$**:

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
     individualizations uniformly as $r_k = (\max_{\ell \in J} p^\ell_{k, k}) / \mu_k \to \infty$.
   - Its bounded-correlation branch ($r_k < U^{40}$) is discharged by a symmetry-free
     directed-overlap splitting engine (`coherentConfig_directed_overlap_splitting` in
     `DirectedProgress.lean`): for any homogeneous coherent configuration and any non-diagonal color
     $k$ satisfying $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$ and
     directed separation $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$, naive
     `cfgWlColor` splits the configuration in `directedOverlapPinBound |V| K₀` ($0$ for $|V| \le 1$
     and $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ for $|V| \ge 2$), without assuming primitivity,
     a dominant color, or $k^* = k$.
2. **Kernel-Checked Non-SRG Rank-4 Association-Scheme Witness: Bilinear Forms Scheme $H_p(3, 4)$
   (`bilinear3x4Rank4PCC`, `bilinear3x4Rank4PCC_fusion_not_srg`,
   `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`
   in `BilinearThreeByFourWitness.lean`)**:
   - **Machine-checked scope vs. classical distance-regular interpretation**:
     `BilinearThreeByFourWitness.lean` machine-checks the rank-4 homogeneous association scheme and
     primitive coherent configuration $H_p(3, 4)$ (`bilinear3x4Rank4PCC`) on
     $V = M_{3 \times 4}(\mathbb{F}_p)$ ($|V| = p^{12}$, prime $p \ge 3$) colored by
     `matRank3x4 (Y - X) ∈ {0, 1, 2, 3}` (characterized by row-space cardinality
     `Fintype.card (rowSpace3x4 A) = p ^ r`), derives all $4^3 = 64$ intersection numbers
     $p^c_{i, j}$ in closed polynomial form (`bilinear3x4_p_eq`), and proves color-1 reachability
     and primitivity across all non-diagonal colors. Classically (Brouwer, Cohen & Neumaier,
     *Distance-Regular Graphs*, §9.5A, reflected in the tridiagonal $p^c_{1, j}$ entries of
     `bilinear3x4_p_eq`), the color-1 constituent graph of $H_p(3, 4)$ is the diameter-3
     bilinear-forms distance-regular graph; graph-distance identification with `matRank3x4 (Y - X)`
     and `SimpleGraph` distance-regularity are not separately formalized here.
   - **Strict non-reducibility to SRG results (`bilinear3x4Rank4PCC_fusion_not_srg`)**: proves that
     **no constituent graph and no proper non-empty symmetric color-fusion graph** ($S \subsetneq
     \{1, 2, 3\}$, $S \ne \emptyset$) of $H_p(3, 4)$ is strongly regular ($\neg \operatorname{IsSRGWith}$
     for all parameters). Consequently, neither Novotný (`arXiv:2612.29404v1`, Theorem 1.3) nor
     Dbouk et al. (`arXiv:2612.24914`) applies to any constituent or fusion of $H_p(3, 4)$.
   - **Why `1-WL` splitting (rather than `|Aut|`) is the substantive advance on $H_p(3, 4)$, and
     asymptotic constant caveat**:
     algebraically, Hua's fundamental theorem of rectangular matrix geometry over $\mathbb{F}_p$
     classifies rank-1-preserving bijections as $X \mapsto T X S + R$, so
     $|\operatorname{Aut}(H_p(3, 4))| = O(p^{37}) = |V|^{O(1)}$ is already polynomial. However,
     Hua's algebraic classification gives no bound on how many individualizations **combinatorial
     naive `1-WL` (`cfgWlColor`)** requires to split $H_p(3, 4)$, where $\rho \sim p^{10} =
     \Theta(|V|^{5/6})$ causes Babai's (1981, Theorem 2.4) general bounded-rank `1-WL` upper bound
     $O((|V| / \rho) \log |V|)$ to evaluate to $O(|V|^{1/6} \log |V|)$ and Sun–Wilmes Lemma 3.1 to
     give $O(|V|^{1/3} (\log |V|)^{4/3})$, while $\lambda_2^2 = \Theta(p^{16}) \ll \rho \mu_2 =
     \Theta(p^{18})$ falls far below `CliqueGeometrySplitting`. Our witness theorem
     `bilinear3x4Rank4PCC_logarithmic_splitting` proves `averagingPinBound 6 256 (p ^ 12) =
     O(log |V|)` `cfgWlColor` splitting as $p \to \infty$ (with multiscale valency ratio
     $n_2 / n_1 \sim p^4 \to \infty$ and diverging correlation $r_2 = p^1_{2, 2} / p^3_{2, 2} \ge
     p - 1 \to \infty$); **caveat**: because `averagingPinBound 6 256` carries the unoptimized
     constant `16512^250 ≈ 10^1054`, this improvement over Babai's $O(|V|^{1/6} \log |V|)$ and
     Sun–Wilmes's $O(|V|^{1/3} (\log |V|)^{4/3})$ bounds is **purely asymptotic as $p \to \infty$**
     (dropping below $|V| = p^{12}$ only for $p \gtrsim 10^{88}$, and entering the large-correlation
     branch $r_2 > U^{40} = 16512^{40}$ in `bilinear3x4Rank4PCC_enters_averaging_regime` once
     $p \gtrsim 10^{169}$).
   - **Informal reach beyond $H_p(3, 4)$ among bilinear-forms schemes $H_q(d, e)$ ($3 \le d \le e$)**:
     while only $H_p(3, 4)$ (prime $p \ge 3$) is formalized in Lean here, parameter scaling on the
     active color $k = d - 1$ against dominant color $d$ ($|V| = q^{d e}$,
     $p_{d - 1} = \Theta(q^{-(e - d + 1)})$) indicates that square schemes $H_q(d, d)$ ($d \ge 3$,
     rank $d + 1$) have bounded correlation $r_{d - 1} = \Theta(1)$ (covered by
     `coherentConfig_directed_overlap_splitting`), and near-square schemes $H_q(d, d + 1)$ for every
     fixed $d \ge 3$ (rank $d + 1 \ge 4$) match the $h$-window and moment scaling at
     $h = d(d + 1) / 2$ with diverging correlation $r_{d - 1} = \Theta(q) \to \infty$ and
     $p_{d - 1} r_{d - 1}^2 = \Theta(1)$, whereas wider rectangular schemes $H_q(d, e)$ with
     $e \ge d + 2$ have $p_{d - 1} r_{d - 1}^2 = \Theta(q^{e - d - 1}) \to \infty$ and fall outside
     hypothesis `hPR2`.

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
| **One-Mark Seed & Capped Neighbor Averaging** | **Section 7 (`Lemmas 7.1–7.3`)**: single overlap ratio $r = \lambda / \mu$ and single-edge walk term $r^{h - 1}(P A P)_{x, y}$ evaluated via $A^2 = d I + \lambda A + \mu(J - I - A)$. | **`one_mark_seed_h` & `coherentConfig_multicolor_averaging_splitting` (`MultiColorAveraging.lean`)**: introduces valency-weighted $(h - 1)$-correlation $\Phi_h = \sum_{b \in J} \frac{n_b}{n_k} (p^b_{k, k} / \mu_k)^{h - 1}$ and $(h - 1)$-weighted walk kernel $\mathcal{K}_h(z, w)$, contracting via an $h$-pin seed plus three $(h - 1)$-pin capped averaging steps ($h + 3(h - 1) = 4h - 3$ pins per progress trial) across multiscale valencies ($n_2 / n_1 \sim p^4$ on $H_p(3, 4)$). |

## Comparison Against Closest Prior Art

| Result | Structure Class & Rank | Exact Hypotheses / Parameter Regime | Bound Established | Proof Mechanism |
| :--- | :--- | :--- | :--- | :--- |
| Babai (*Ann. of Math.* 113 (1981), Thm. 2.4 & Lem. 5.4; cf. Sun–Wilmes §3, p. 14) | Arbitrary-rank / bounded-rank PCC ($r \ge 3$) | Non-complete PCC on $n$ vertices; or bounded rank $r$ with nondominant valency $\rho$ | $O(\sqrt{n} \log n)$ general; $O((n / \rho) \log n)$ bounded-rank `1-WL` ($O(n^{1/6} \log n)$ on $H_p(3, 4)$) | 1-step distinguishing number $D_{\min}$ |
| Sun & Wilmes (*STOC 2015*, `arXiv:1510.02195v2`, Thm. 1.8, Lem. 3.1 & Lem. 3.4(a)) | Arbitrary-rank non-exceptional PCC ($r \ge 3$, incl. oriented) | Lem. 3.1: $\rho \ge n^{2/3} (\log n)^{-1/3}$; Lem. 3.4(a): $\rho = o(n^{2/3})$ and $\exists k \in J,\, \lambda_k < \varepsilon \sqrt{n}$ | $O(n^{1/3} (\log n)^{4/3})$ (Lem. 3.1); $O(n^{1/4} (\log n)^{1/2})$ (Lem. 3.4(a)) `1-WL` | Distinguishing spheres (Lem. 3.1) & 1-round Spielman good triples (Lem. 3.4(a)) |
| Kivva (`arXiv:1802.06959`, `arXiv:2110.13861`) & Pyber–Skresanov (`arXiv:2312.00383`, Thm. 1.6) | Non-Cameron rank-4 PCCs & diameter-$d \ge 3$ DRGs (incl. classical $H_p(3, 4)$ graph) | Non-Johnson/Hamming/crown DRGs; Thm. 1.6 additionally assumes $\operatorname{Aut}(G)$ is edge-transitive on $G$ and $G_2$ | $\operatorname{motion} \ge \gamma n$ or $C n / d^6$; group base $O((\log n)^9)$ under edge-transitivity (**no `1-WL` bound**) | Geodesic/metric classification & motion-to-base lemma |
| Dbouk et al. (`arXiv:2612.24914`, Thm. 1.1, Cor. 1.1 & Thm. 2.1, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$) | Primitive non-geometric SRGs (Thm. 1.1 / Cor. 1.1); three SRG sub-ranges (Thm. 2.1) | $O(\log n)$ base size & $\dim_{\mathrm{WL}}$ via restricted-walk predicates (Thm. 1.1 / Cor. 1.1); ordinary `1-WL` in three sub-ranges (Thm. 2.1) | Restricted-walk counting + SRG spectrum |
| Novotný (`arXiv:2612.29404v1`, Thm. 1.3 & Thm. 5.1, Dec. 2026) | **Rank-3 symmetric SRGs only** ($r = 3$; excludes all constituents and proper fusions of $H_p(3, 4)$) | Thm. 1.3: all primitive SRGs except $T(m), L_2(m)$ and complements (Thm. 5.1 subcase: $d \le (n - 1)/2,\, \lambda \le 3 m \mu$) | $O(\log n)$ ordinary `1-WL` pins | SRG quadratic identity + eigenvalues ($-m$, Neumaier $\mu \le 2 m^4$) + witness lists |
| `TruthMines.CliqueGeometrySplitting` (#947, `pcc_high_lambda_dichotomy`) | Arbitrary-rank PCC ($r \ge 3$) | **High-$\lambda$ geometric**: $\lambda_{\min} \ge 32$, $\forall i \in J,\, \lambda_{\min} \le \lambda_i$, $64 \rho \mu \le \lambda_{\min}^2$, $8 \rho^3 \le \lambda_{\min}^4$ | Either rank-3 $T(m)$ / $L_2(m)$ exception ($\Omega(\sqrt{n})$ pins), or $O\bigl((1 + n / \lambda_{\min}^2)^4 \log n\bigr)$ `cfgWlColor` pins | Emergent partial linear space + line-list transfer |
| **This package (`DirectedProgress.lean`)** | **Arbitrary-rank homogeneous CC ($r \ge 3$; no primitivity, dominant color, or $k^* = k$ required)** | $k \ne \mathrm{diag}$, $1 \le K_0$, $|V| \max(1, \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k}) \le K_0 n_k^2$, and **directed separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k^*, k} + 2 \le n_k$ | **$0$ ($|V| \le 1$); $O\bigl((\min(K_0, |V|))^4 \log |V|\bigr)$ ($|V| \ge 2$) `cfgWlColor` pins** | Symmetry-free directed fiber list transfer $\Gamma(u) = \{u\} \cup \mathfrak{X}_{k^*}(u)$ |
| **This package (`MultiColorAveraging.lean` & `BilinearThreeByFourWitness.lean`)** | **Multiscale homogeneous CC / PCC ($r \ge 3$, witnessed by kernel-checked non-SRG rank-4 PCC $H_p(3, 4)$ with $n_2 / n_1 \sim p^4$, $r_2 \ge p - 1 \to \infty$)** | Symmetric $\mathrm{domColor}$ ($2(1 + \rho) \le |V|$), **symmetric** $k \in J$ ($k^* = k$), $\rho \le A_0 n_k$, **separation** $2 \max_{\ell \ne \mathrm{diag}} p^\ell_{k, k} + 2 \le n_k$, $\frac{7}{8} \frac{n_k^2}{|V|} \le \mu_k$, $\frac{1}{A_0} \le |V| p_k^h$, $(|V| p_k^h)^4 \le A_0^2 + r_k / U^{37}$, $\Phi_h \le A_0 r_k$, $p_k r_k^2 \le A_0$, $\mathcal{K}_h(z, w) \le A_0 p_k r_k$ | **$O_{h, A_0}(\log |V|)$** (`averagingPinBound h A₀ |V|`) `cfgWlColor` pins (**purely asymptotic** on $H_p(3, 4)$: constant `16512^250 ≈ 10^1054`, non-trivial for $p \gtrsim 10^{88}$, $r_2 > U^{40}$ for $p \gtrsim 10^{169}$) | General-$h$ valency-weighted multi-color one-mark seed ($h$ pins) + 3-step capped neighbor averaging ($3(h - 1)$ pins) |

## Module Structure

- `DirectedProgress.lean`: `maxInOverlap`, `directedOverlapPinBound`, coherent double-counting
  identities, and `coherentConfig_directed_overlap_splitting`.
- `WalkAndPairCriterion.lean`: `cfgWalkAvg`, `IsRandomCfgDensity`, walk operator stability lemmas,
  and `config_pair_criterion`.
- `MultiColorAveraging.lean`: `averagingPinBound`, `nondomMaxOverlap`, `multiColorWeightedCorr`,
  `multiColorWeightedWalk`, and `coherentConfig_multicolor_averaging_splitting`.
- `BilinearThreeByFourWitness.lean`: `Bilinear3x4Vertex`, `matRank3x4`, `bilinear3x4ParamZ`,
  `bilinear3x4_p_eq`, `bilinear3x4Rank4PCC`, `bilinear3x4FusionGraph`,
  `bilinear3x4Rank4PCC_fusion_not_srg`, `bilinear3x4Rank4PCC_satisfies_averaging_hypotheses`,
  `bilinear3x4Rank4PCC_logarithmic_splitting`, and `bilinear3x4Rank4PCC_enters_averaging_regime`.
