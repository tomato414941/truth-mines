# Locally Sparse Graph Coloring and Breaking the `1/8` Barrier on Reed's Conjecture

This package develops a self-contained formalization of improved chromatic bounds for locally
`σ`-sparse graphs and finite simple graphs in the high-degree regime of Reed's Conjecture (1998),
building on the finite-product probabilistic combinatorics foundation in
`TruthMines/Core/ProbabilisticCombinatorics/`.

## Target Results and Literature Baseline

1. **Improved Local-Sparsity Chromatic Saving (Eliminating the `O(σ^(3/2))` Deficit)**:
   Hurley, de Joannis de Verclos, and Kang (*Advances in Combinatorics*, 2022; `arXiv:2007.07874`,
   Theorem 1.2 — cited unchanged as the best known local-sparsity chromatic bound in Davey,
   Hurley, Kang (`arXiv:2607.17421`, Theorem 2.1, July 2026)) proved that locally `σ`-sparse graphs
   of sufficiently large maximum degree `Δ` satisfy
   `χ(G) ≤ ⌈(1 - ε_HJK(σ) + ι) Δ⌉` with `ε_HJK(σ) = σ / 2 - σ^(3/2) / 6`.
   Our priority-sampling analysis eliminates the `O(σ^(3/2))` deficit (`σ / 2 + O(σ²)` as
   `σ → 0⁺`, strictly improving `ε_HJK(σ)` for every `σ ∈ (0, 1)`) with a maximum-degree threshold
   `Δ₀(ι)` uniform across `σ ∈ [0, 1]`.

2. **Breaking the `1/8` Barrier on Reed's Conjecture**:
   Combining uniform local-sparsity coloring on `σ ∈ [0.196, 0.297]` with the Delcourt–Postle
   `K_n - M` critical-graph sparsity bound (`arXiv:1911.02672`, Section 4), King's maximum-clique
   hitting-set theorem (`ω(G) > (2/3)(Δ(G) + 1)`), and fixed-deficit near-clique coloring
   (`ω(G) > Δ(G) - 2 Δ_sparse`) improves the 2022/2026 record
   `χ(G) ≤ ⌈0.881(Δ(G) + 1) + 0.119 ω(G)⌉` (`arXiv:2007.07874`, Theorem 1.7) past the `1/8 = 0.125`
   convex-combination threshold.

## Module Architecture & Status

- `TruthMines/Core/ProbabilisticCombinatorics/LovaszLocalLemma.lean` (**Verified**):
  Finite uniform product spaces (`unifExpect`, `unifProb`), coordinate-support independence
  (`piSplitEquiv`, `unifProb_and_eq_mul_of_disjoint`), and the Variable-Model Asymmetric &
  Symmetric Lovász Local Lemma (`exists_avoiding_of_symmetric_lll`).
- `TruthMines/Core/ProbabilisticCombinatorics/Talagrand.lean` (**Verified**):
  Talagrand's convex-distance MGF inequality (`𝔼[exp(f_A² / 4)] ≤ 1 / ℙ(A)`) proved by coordinate
  induction via the convex-hull minimum `quadCoordDiscrepancy`, together with the Bruhn–Joos
  upward `(s, c)`-certificate concentration inequality
  (`unifProb_abs_sub_expect_ge_le_of_upwardCertificates`).
- `TruthMines/ReedLocalSparsity/Defs.lean` (**Verified**):
  `IsLocallySparse`, `hjkSaving`, `cherrySaving`, `criticalSparsity`, strict dominance
  `hjkSaving_lt_cherrySaving`, and `reed_ratio_strict_margin_on_third_to_one`.
- `TruthMines/ReedLocalSparsity/PrioritySampler.lean` (**Next**):
  Discrete finite-product priority sampler on `Π v, Fin k × Fin Q`, exact bijective outside-`P₃`
  coupling reduction, corrected finite-parameter pair/triple integral bounds (fixing the swapped
  integration domain in Claim 2.4 and signed exponent in Claim 2.5 of `arXiv:2007.07874`),
  the universal `Δ₈` triple-to-pair separation (`c₁ = 5/6` and `(c₁, c₂) = (4/5, 3/5)`),
  priority-conditioned coordinate-disjoint telescoping, and Ahlswede–Katona cherry majorization.
- `TruthMines/ReedLocalSparsity/IteratedNibble.lean` (**Planned**):
  Initial `Δ`-regular locally `σ`-sparse supergraph embedding, colour-regular `(N / k)`-blowup,
  one-nibble LLL + Talagrand step with polynomial deviations `Δ^(3/4)` and multiplicity threshold
  `⌈Δ^(1/8)⌉`, quasirandom sparsity maintenance, and uniform-in-`σ` iterated nibble.
- `TruthMines/ReedLocalSparsity/CriticalSparsity.lean` & `ReedBound.lean` (**Planned**):
  `K_n - M` Hall list-coloring, Delcourt–Postle `(m - s)(n - m - s)` critical-graph sparsity,
  King's theorem, fixed-deficit near-clique reduction, and the unconditional Reed chromatic bound.
