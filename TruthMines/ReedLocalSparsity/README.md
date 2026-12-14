# Locally Sparse Graph Coloring and Unconditional Bounds on Reed's Conjecture

Bruce Reed conjectured in 1998 that every finite simple graph $G$ satisfies

$$\chi(G) \le \left\lceil \frac{\Delta(G) + 1 + \omega(G)}{2} \right\rceil,$$

interpolating halfway between the greedy upper bound $\Delta(G) + 1$ and the trivial clique lower
bound $\omega(G)$. Reed (1998) proved that some tiny universal $\varepsilon_0 > 0$ satisfies
$\chi(G) \le \lceil (1 - \varepsilon_0)(\Delta(G) + 1) + \varepsilon_0 \omega(G) \rceil$. Through
the local-sparsity reductions of King (2009), King–Reed (2016), Bonamy–Perrett–Postle (2018/2022),
Kelly–Postle (2021), and Delcourt–Postle (2017), convex-combination bounds on Reed's conjecture
reduce to upper-bounding the chromatic number of *$\sigma$-locally sparse* graphs — graphs in which
every vertex neighborhood induces at most $\frac{1}{2}(1 - \sigma)\Delta^2$ edges. Using a
priority-ordered coupon-collector nibble, Hurley, de Joannis de Verclos, and Kang (2021/2022)
obtained the saving curve

$$s_{\mathrm{HJK}}(\sigma) = \frac{\sigma}{2} - \frac{\sigma^{3/2}}{6},$$

yielding $\chi(G) \le \lceil 0.881(\Delta(G) + 1) + 0.119\,\omega(G) \rceil$ ($\zeta = 0.119 < 1 / 8$;
$0.113$ via Kelly–Postle 2020) when combined with Delcourt–Postle critical sparsity and Reed's
1998 high-clique theorem.

This module family establishes a self-contained, axiom-clean formalization in Lean 4 of:

1. **General reusable probabilistic-combinatorics and extremal-graph-theory foundations** under
   `TruthMines/Core/`:
   - the asymmetric Lovász Local Lemma (`LovaszLocalLemma.lean`),
   - Talagrand's product-space convex-distance concentration inequality with asymmetric
     weighted-Hamming certificates (`Talagrand.lean`), and
   - the Ahlswede–Katona star–clique extremal cherry-density envelope (`AhlswedeKatona.lean`).
2. **A 3-branch priority-sampled semi-random nibble** (`Defs.lean`, `PrioritySampler.lean`,
   `IteratedNibble.lean`) achieving a saving curve `prioSaving σ` that **strictly exceeds**
   $s_{\mathrm{HJK}}(\sigma)$ across the entire open interval $0 < \sigma < 1$
   (`hjkSaving_lt_prioSaving`), proving that for every $\iota > 0$ there exists a $\sigma$-uniform
   degree threshold $\Delta_0(\iota)$ such that every $\sigma$-locally sparse graph $G$ with
   $\Delta(G) \ge \Delta_0(\iota)$ satisfies
   $$\chi(G) \le \left\lceil \bigl(1 - \mathrm{prioSaving}(\sigma) + \iota\bigr)\Delta(G) \right\rceil.$$
3. **Delcourt–Postle critical-graph local sparsity and King's maximum-clique transversal theorem**
   (`CriticalSparsity.lean`), proved unconditionally from Hall's marriage theorem on $K_n - M$,
   Kelly–Postle re-coloring induction on critical graphs, Aharoni–Berger–Ziv augmenting chains for
   independent systems of representatives, Hajnal's maximum-clique intersection–union lemma, and
   Kostochka's equivalence-relation decomposition of maximum cliques when
   $\omega(G) > \frac{2}{3}(\Delta(G) + 1)$.
4. **Unconditional bounds on Reed's Conjecture surpassing $1 / 8$ (`ζ = 5001 / 40000 = 0.125025`)
   together with Reed's 1998 $\varepsilon$-theorem for all finite simple graphs**
   (`ReedBound.lean`, `Questions.lean`):
   - `reed_bound_five_thousand_one_over_forty_thousand`: $\exists g_0 \in \mathbb{N}$ such that
     every finite simple graph $G$ with $\omega(G) + g_0 \le \Delta(G)$ satisfies
     $$\chi(G) \le \left\lceil \frac{34999}{40000}\bigl(\Delta(G) + 1\bigr) + \frac{5001}{40000}\omega(G) \right\rceil$$
     with **zero additive constant**;
   - `reed_bound_five_thousand_one_over_forty_thousand_of_clique_ratio`: for every $\eta > 0$,
     $\exists \Delta_0 \in \mathbb{N}$ such that every finite simple graph $G$ with
     $\Delta(G) \ge \Delta_0$ and $\omega(G) \le (1 - \eta)(\Delta(G) + 1)$ satisfies the same
     zero-additive-constant $\zeta = 5001 / 40000$ bound;
   - `reed_bound_five_thousand_one_over_forty_thousand_universal`: $\exists C_0 \in \mathbb{N}$
     such that **every** finite simple graph $G$ satisfies
     $$\chi(G) \le \left\lceil \frac{34999}{40000}\bigl(\Delta(G) + 1\bigr) + \frac{5001}{40000}\omega(G) \right\rceil + C_0;$$
   - `reed_conjecture_epsilon_all_graphs`: $\exists \varepsilon_0 > 0$ ($\varepsilon_0 \le 5001 / 40000$)
     such that **every** finite simple graph $G$ satisfies
     $$\chi(G) \le \left\lceil (1 - \varepsilon_0)\bigl(\Delta(G) + 1\bigr) + \varepsilon_0 \omega(G) \right\rceil$$
     unconditionally with zero extra hypotheses and zero additive constant.

## Module Structure

### Reusable Core Foundations (`TruthMines/Core/`)

- `TruthMines/Core/ProbabilisticCombinatorics/LovaszLocalLemma.lean`:
  dependency-graph framework and the general asymmetric Lovász Local Lemma on finite probability
  spaces (`lovasz_local_lemma_asymmetric`, `exists_good_point_of_lll`), proved by strong subset
  induction on conditioned intersection events.
- `TruthMines/Core/ProbabilisticCombinatorics/Talagrand.lean`:
  Talagrand's convex-distance inequality on finite product probability spaces
  `∀ i, α i` via two-point interpolation (`talagrand_convex_distance_moment`,
  `talagrand_median_concentration`, `talagrand_weighted_cert_lower_tail`,
  `talagrand_cert_concentration`), handling asymmetric coordinate weights directly.
- `TruthMines/Core/ExtremalGraphTheory/AhlswedeKatona.lean`:
  exact cherry-counting identity $\sum_v \binom{d_v}{2} - \binom{d - d_v}{2} = \frac{1}{2}(d - 1)(2m - \binom{d}{2})$
  and the Ahlswede–Katona (1978) piecewise convex envelope (`ahlswede_katona_cherry_lower_bound`,
  `ahlswede_katona_nonadj_pairs_lower_bound`), bounding Induced non-edges across neighborhoods of
  prescribed edge density.

### Project Modules (`TruthMines/ReedLocalSparsity/`)

- `Defs.lean`:
  local-sparsity predicate `IsLocallySparse G σ`, the HJK benchmark curve `hjkSaving`,
  Delcourt–Postle critical sparsity `criticalSparsity α ε`, the Ahlswede–Katona density envelope
  `akDensityEnv`, the 3-branch priority saving function `prioSaving` (`cherryCancelBranch`,
  `reedBarrierBranch`, `hjkPlusBranch`), strict dominance `hjkSaving_lt_prioSaving` on $(0, 1)$,
  monotonicity `prioSaving_mono`, global $1$-Lipschitz continuity `prioSaving_lipschitz` on
  $[0, 1]$, and rational certificate bounds on $[1 / 3, 1]$.
- `PrioritySampler.lean`:
  discrete uniform priority-permutation list-coloring sampler over finite grids `Fin q`, third- and
  fourth-order inclusion–exclusion collision savings with Ahlswede–Katona non-edge cancellation,
  Talagrand concentration of list-size and residual-degree drops, and the single-step semi-random
  nibble theorem `exists_priority_nibble_step` proved via the asymmetric Lovász Local Lemma.
- `IteratedNibble.lean`:
  regular supergraph embedding `exists_regular_locallySparse_embed` preserving local sparsity
  exactly (`IsLocallySparseAt`), multi-step degree/list-size/sparsity tracking across $O(\iota^{-1})$
  priority nibble rounds, greedy list-coloring completion, and the $\sigma$-uniform main coloring
  theorems `colorable_of_isLocallySparse` and `chromaticNumber_le_of_isLocallySparse`.
- `CriticalSparsity.lean`:
  complement matchings `ComplMatchingOn G A`, Delcourt–Postle's $K_n - M$ list-coloring lemma
  `delcourt_postle_list_coloring` via Hall's marriage theorem, Kelly–Postle critical-graph
  non-edge quadratic bound `critical_induce_orderedNonEdges_ge`, Delcourt–Postle critical-graph
  local sparsity `delcourt_postle_critical_sparsity`, Aharoni–Berger–Ziv augmenting chains
  `aharoni_berger_ziv_isr_step`, lopsided independent systems of representatives
  `exists_isr_of_lopsided_part_degree`, Hajnal's lemma `hajnal_maxClique_inter_union_card`,
  Kostochka's maximum-clique equivalence relation `kostochka_maxClique_inter_trans`, King's
  maximum-clique transversal theorem `exists_indepSet_hitting_maxCliques`, and King's peeling step
  `exists_peeling_indepSet_of_large_cliqueNum`.
- `ReedBound.lean`:
  extension of the $\zeta = 5001 / 40000$ strict priority-saving margin down to $\alpha \in [19 / 100, 1]$
  (`reed_prioSaving_strict_margin_on_nineteen_hundredths_to_one`), post-peeling coloring
  `colorable_reed_post_peeling`, iterated King peeling decomposition, and the four unconditional
  Reed-conjecture theorems (`reed_bound_five_thousand_one_over_forty_thousand`,
  `reed_bound_five_thousand_one_over_forty_thousand_of_clique_ratio`,
  `reed_bound_five_thousand_one_over_forty_thousand_universal`, and
  `reed_conjecture_epsilon_all_graphs`).
- `Questions.lean`:
  registers both the settled milestones and the open frontier conjectures (`ReedConjecture`,
  `ReedConjectureAsymptotic`, `ReedConjectureOneQuarterGap`,
  `ReedConjectureTwoThirdsCliqueThreshold`) with `@[open_question]`.

## References

- R. Ahlswede and G. O. H. Katona, *Graphs with maximal number of adjacent pairs of edges*,
  Acta Math. Acad. Sci. Hungar. **32** (1978), 97–120.
- R. Aharoni, E. Berger, and R. Ziv, *Independent systems of representatives in weighted graphs*,
  Combinatorica **27** (2007), 253–267.
- M. Bonamy, T. Perrett, and L. Postle, *Colouring graphs with sparse neighbourhoods: Bounds and
  applications*, J. Combin. Theory Ser. B **155** (2022), 278–317 (`arXiv:1810.06704`).
- M. Delcourt and L. Postle, *On the list coloring version of Reed's conjecture*, Lecture Notes in
  Comput. Sci. **10393** (EuroComb 2017).
- A. Hajnal, *A theorem on $k$-saturated graphs*, Canad. J. Math. **17** (1965), 720–724.
- E. Hurley, R. de Joannis de Verclos, and R. J. Kang, *An improved procedure for colouring graphs
  of bounded local density*, Adv. Comb. (2022), Paper No. 7 (`arXiv:2007.07874`).
- T. Kelly and L. Postle, *A local epsilon version of Reed's conjecture*, J. Combin. Theory Ser. B
  **141** (2020), 181–222 (`arXiv:1911.02672`).
- A. D. King, *Claw-free graphs and two conjectures on $\omega$, $\Delta$, and $\chi$*, PhD Thesis,
  McGill University (2009).
- A. D. King and B. A. Reed, *A short proof that $\chi$ can be bounded $\epsilon$ away from
  $\Delta + 1$ toward $\omega$*, J. Graph Theory **81** (2016), 30–34 (`arXiv:1211.1410`).
- A. V. Kostochka, *Degree, density, and chromatic number of graphs*, Metody Diskret. Analiz.
  **35** (1980), 45–70.
- B. Reed, *$\omega$, $\Delta$, and $\chi$*, J. Graph Theory **27** (1998), 177–212.
- M. Talagrand, *Concentration of measure and isoperimetric inequalities in product spaces*,
  Publ. Math. Inst. Hautes Études Sci. **81** (1995), 73–205.
