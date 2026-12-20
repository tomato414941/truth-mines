# Finite Clique-Geometry Emergence and Logarithmic Naive-Refinement Splitting for Arbitrary-Rank Coherent Configurations

## Overview and Contribution to the Graph Isomorphism / Canonization Frontier

Combinatorial partitioning algorithms for Graph Isomorphism and Graph Canonization—from Weisfeiler–Leman refinement (1968) and Babai's uniprimitive group bound (*Annals of Math.* **113**:553–568, 1981) to Sun & Wilmes (*STOC 2015*, pp. 693–702 / `arXiv:1510.02195`) and Babai (*STOC 2016*, *STOC 2019*)—reduce symmetry breaking to splitting **primitive coherent configurations (PCCs)** via individualization and 1-dimensional naive vertex refinement.

In Sun & Wilmes (*STOC 2015*), the entire dominant-color regime $\rho = o(n^{2/3})$ divides into a low-overlap branch and a **high-$\lambda$ clique-geometric branch** (Theorem 3.3, Lemma 2.3(b), Theorem 3.4, and Lemma 2.5):

* Sun & Wilmes proved **only asymptotically** (`as n → ∞`, using `o(·)` and `∼`) that when $\lambda_i = \Omega(\sqrt{n})$ for all nondominant colors $i$, the nondominant graph $G(\mathfrak{X})$ admits an *asymptotically uniform clique geometry* (where different color types can induce lines of arbitrarily different sizes and oriented colors $i^* \ne i$ are allowed).
* Because Spielman-style good-triple counting (`Lemma 5.2` / `Lemma 5.4` of `arXiv:1510.02195`) required hitting pairs inside common neighborhoods simultaneously, Sun & Wilmes obtained only **$O(n^{1/4} (\log n)^{1/2})$** individualizations and **$|\operatorname{Aut}(\mathfrak{X})| \le \exp(O(n^{1/4} (\log n)^{3/2}))$** automorphisms in the $m \ge 3$ clique-geometric branch (`Lemma 2.3(b)`).
* Very recently, Dbouk, Germany, Mouawad & Najem (`arXiv:2612.24914`, Dec. 15, 2026) and Novotný (`arXiv:2612.29404`, Dec. 17, 2026) proved $O(\log n)$ individualization bounds for **rank-3 symmetric PCCs (strongly regular graphs)**, where the geometric case relies on the Koolen–Lv–Markowsky–Park (2025) classification of SRGs with $\lambda > 3 m \mu$ into **uniform nets and Steiner $2$-designs** (all lines of identical size $t$, single symmetric edge color, and $t^2 / n \in [1, 3/2]$).

This package establishes **explicit finite non-asymptotic multi-color clique-geometry emergence** and **exponentially improves the entire high-$\lambda$ clique-geometric half of Sun & Wilmes (*STOC 2015*)** from $O(n^{1/4} (\log n)^{1/2})$ down to **$O(\log n)$** individualizations (and $|\operatorname{Aut}(\mathfrak{X})|$ from $\exp(O(n^{1/4} (\log n)^{3/2}))$ down to **$n^{O(\log n)}$**, together with a sound and complete combinatorial canonical form over $O(\log n)$-tuples) for **arbitrary-rank (including asymmetric/oriented) primitive coherent configurations**, with zero external literature hypotheses.

## Non-Trivial Mathematical Differences from Prior Work

| Aspect | Sun & Wilmes (*STOC 2015*, `arXiv:1510.02195`) | Dbouk et al. (`arXiv:2612.24914`) & Novotný (`arXiv:2612.29404`, Dec. 2026) | This Package (`TruthMines/CliqueGeometrySplitting`) |
| :--- | :--- | :--- | :--- |
| **Configuration class** | Arbitrary-rank PCCs (asymmetric colors allowed), asymptotic $\rho = o(n^{2/3})$ | Rank-3 symmetric PCCs (**strongly regular graphs** only) | **Arbitrary-rank PCCs** (asymmetric colors & non-SRG multi-type geometries), **explicit finite thresholds** |
| **Emergence of clique geometry** | Asymptotic (`o(·)`, `∼`), relies on Metsch (1999); point-degree only asymptotic `∼ n_i / λ_i` | Assumes external KLMP (2025) / Neumaier (1979) classification into uniform nets or Steiner $2$-designs | **100% self-contained finite proof** (`pcc_emergent_pointRegularCliqueGeometry`) + **exact integer point-degree pinning** `m ≥ 2` across non-Schurian multi-type cliques |
| **Non-uniform line sizes `[t_min, t_max]`** | Allowed asymptotically, but only split in $O(n^{1/4} (\log n)^{1/2})$ via Spielman triples | **Fails when $t_{\max} \gg t_{\min}$**: uniform random-edge sampling biases lines by $|\ell|^2$, degrading transfer reach by $(t_{\min}/t_{\max})^2$ | **Decoupled 3-pin step** (`y₀ ~ Unif(V)` + `(x₀, x₁)` on `ℓ₀ ~ Unif(L)`) + universal bound $1 + (m-1)|\ell| \le |\mathcal{L}|$ removes **all** $t_{\max}$ dependence |
| **`m = 2` line-graph dichotomy** | Asymptotic proof via `diam2.tex` + `spheres.tex` that rank $\le 4$ and oriented $T(s)$ splits in $O(\log n)$ | Rank 3 only ($T(s)$ and $L_2(s)$ excluded as exceptions; $m - 2 = 0$ breaks `Γ_{ℓ₀}` transfer) | **Direct finite proof** (`|J|^2 ≤ μ ≤ 4`) unifying $m \ge 3$ and $m = 2$ rank-4 asymmetric oriented-$T(s)$ into one dichotomy (`pcc_high_lambda_dichotomy`) |
| **Splitting & `|Aut|` bound ($\lambda_{\min} = \Omega(\sqrt{n})$)** | $O(n^{1/4} (\log n)^{1/2})$ pins; $\exp(O(n^{1/4} (\log n)^{3/2}))$ | $O(\log n)$ pins; $n^{O(\log n)}$ (SRGs only) | **$O(\log n)$ pins; $n^{O(\log n)}$; complete `canonicalForm` (`Nonempty (G ≃g H) ↔ canonicalForm G s = canonicalForm H s`)** |

## Main Formalized Declarations

* `Defs.lean` (**100% proved, 0 `sorry`**):
  * `wlColor G pins`, `wlColor_stable`, `wlColor_minimal`, `wlColor_iso`: canonical isomorphism-equivariant 1-dimensional naive color refinement.
  * `aut_eq_refl_of_isDiscrete`, `card_aut_le_pow_of_isDiscrete`: discrete naive refinement yields an automorphism base and bounds `|Aut(G)| ≤ |V|^|pins|`.
  * `canonicalForm G s`, `nonempty_iso_iff_canonicalForm_eq`: explicit combinatorial canonical form over `s`-tuples, proved sound and complete.
  * `EdgeConfig`, `ConfigAut`, `isGraphStable_of_isConfigStable`: arbitrary-rank edge-colored configurations and stability transfer to symmetric color-union graphs.
* `ListProgress.lean`:
  * `progress_lemma`, `exists_discrete_pins_of_progress`: randomized witness-list progress over arbitrary finite witness carriers `R` and bounded-length pin tuples.
* `PointRegularGeometry.lean`:
  * `PointRegularCliqueGeometry`, `pointRegularCliqueGeometry_exists_discrete_pins`, `pointRegularCliqueGeometry_card_aut_le`, `pointRegularCliqueGeometry_canonicalForm_complete`: decoupled 3-pin logarithmic splitting (`O((1 + |V|/t_min^2)^4 log |V|)`) for non-uniform partial linear spaces with `m ≥ 3` and `t_min ≥ 2 m^2 + 3`.
* `CoherentCliqueEmergence.lean`:
  * `pcc_emergent_pointRegularCliqueGeometry`: finite non-asymptotic emergence of exact point-regular multi-type clique geometries (`m ≥ 2`, `t_min ≥ 15 λ_min / 16 + 2 ≥ 2 m^2 + 3`) on `G(𝔛)`.
  * `pcc_high_lambda_dichotomy`, `pcc_high_lambda_card_aut_dichotomy`: unified splitting and automorphism dichotomy across all arbitrary-rank high-$\lambda$ PCCs (`T(s)` / `L_2(s)` rank-3 exceptions vs. logarithmic `cfgWlColor` splitting covering both `m ≥ 3` and `m = 2` asymmetric rank-4).
  * `nonUniformSlopedGeometry`, `nonUniformSlopedGraph_not_isSRGWith`, `nonUniformSlopedGraph_exists_discrete_pins`: explicit infinite witness family on `Fin (2q) × Fin q` with unequal line sizes `{q, 2q}`, proved strictly non-SRG (`¬ IsSRGWith`) and split in `O(log q)` pins.
