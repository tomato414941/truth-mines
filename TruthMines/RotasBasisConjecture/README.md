# Rota's Basis Conjecture (`TruthMines.RotasBasisConjecture`)

Pure-kernel Lean 4 formalization of all-length circulant rank-`3` rectangular Rota decompositions
and offline increment-`≤ 3` common-flag Rota basis theorems for arbitrary abstract matroids
(`Matroid α`, without field-representability or ground-set finiteness assumptions). All proofs are
kernel-verified on the three standard axioms `[propext, Classical.choice, Quot.sound]` (`0 sorry`,
`0 native_decide`).

## Main Machine-Checked Results

1. **All-Length Circulant Rank-3 Rectangular Rota Decomposition via Local `2 × 2` Splice**
   (`Defs.lean`, `Rank3Splice.lean`):
   - `rank3_2x2_splice`, `circulant_rank3_rectangular_rota`: proves `HasCirculantBandDecomposition M 3 n`
     for every abstract matroid `M : Matroid α` and every `n : ℕ` (`m = n + 1` rows of rank-`3`
     bases). Here `m = 1` (`n = 0`) and `m = 2` (`n = 1`, via `2 × 3` symmetric basis exchange) are
     degenerate cyclic wrap-around base cases where a `3`-element window revisits a row, `m = 3`
     (`n = 2`) is a pure-kernel Lean 4 re-proof of Wendy Chan's `3 × 3` rank-`3` matroid theorem
     (`chan_rank3_rotas_basis`, *Discrete Math.* 146 (1995), 299–302), and for every `m = n + 1 ≥ 4`
     the local `2 × 2` inductive splice `rank3_2x2_splice` produces `m` distinct-row circulant
     `3`-band bases `s ↦ A ((j - s) mod m) (π ((j - s) mod m) s)`.
   - **Comparison with prior rectangular and partial-transversal Rota theorems**:
     Vadim Ponomarenko (*Houston J. Math.* 30 (2004), 27–33) established a non-cyclic rectangular
     `k × m` Rota theorem via jump systems only for `m > C(k + 1, 2)` (`m > 6` at `k = 3`), leaving
     `m ∈ {4, 5, 6}` uncovered and not enforcing circulant `3`-band row support; Dani Kotlar and
     Ran Ziv (*J. Graph Theory* 73 (2013), 296–304; *SIAM J. Discrete Math.* 27 (2013), 1274–1286)
     proved partial transversal / partition results for general rank `r` that do not yield `m`
     circulant `3`-band bases across arbitrary `m ≥ 4`. `circulant_rank3_rectangular_rota` both
     closes `m ∈ {4, 5, 6}` at rank `3` and supplies the exact circulant `3`-band structure across
     all `m ≥ 3` needed for multi-step common-flag gluing.
   - **Non-disjoint rows**: `MatroidRotasBasisProp` and `HasCirculantBandDecomposition` take
     injective row enumerations `B i : Fin r → α` without requiring `Set.range (B i)` to be pairwise
     disjoint across distinct rows `i ≠ i'`, recovering Rosa Huang and Gian-Carlo Rota's classical
     disjoint-bases formulation (*Discrete Math.* 128 (1994), 225–236) when the rows are disjoint.
2. **Offline All-Bases-Adapted Common-Flag Rota Theorem for Quotient Rank Increments `≤ 3`**
   (`CommonFlagCirculantBands.lean`):
   - `minor_quotient_isBase_iff`, `restrict_minor_splitting`, `isBase_iUnion_of_quotient_bases`:
     minor-quotient basis splitting and multi-step flag basis gluing for arbitrary `Matroid α`.
   - `common_flag_rank_increment_le3_rotas_basis`: Eren Ercan (*"Rota's basis conjecture in
     dimension and characteristic p"*, `arXiv:2612.11136`, December 2026, §5.2, Theorem 28) proved
     an **online, irrevocable, unrestricted-last-basis** common-flag theorem for matroids when all
     quotient rank increments satisfy `r_s ∈ {1, 2}`, and showed that increment `3` fails in that
     online unrestricted-last-basis setting even over `ℂ`. In contrast, when **all** `n + 1` bases
     of an arbitrary abstract matroid `M : Matroid α` are adapted offline to a common flag
     `∅ = F_0 ⊆ F_1 ⊆ ⋯ ⊆ F_k` whose minor quotients `(M ↾ F_{s+1}) ／ F_s` have rank increments
     `r_s ∈ {1, 2, 3}`, offset-shifted circulant band gluing yields a full `(n + 1) × (n + 1)` Rota
     transversal basis decomposition, with explicit odd-rank specializations
     `rank5_flag_3_2_rotas_basis` (`5 = 3 + 2`), `rank7_flag_3_2_2_rotas_basis` (`7 = 3 + 2 + 2`),
     `rank7_flag_3_3_1_rotas_basis` (`7 = 3 + 3 + 1`), and `rank9_flag_3_3_3_rotas_basis`
     (`9 = 3 + 3 + 3`).
3. **Frontier Registration** (`Questions.lean`):
   - Settled headlines `AllLengthCirculantRank3RotaDecomposition` and
     `OfflineCommonFlagRankIncrementLe3Rota`, alongside open frontier questions
     `GeneralMatroidRotasBasisConjecture` (`n ≥ 4`), `Rank5LinearRotasBasisConjecture`
     (`ringChar F ≠ 5`), and `CirculantRank4BandConjecture`.
