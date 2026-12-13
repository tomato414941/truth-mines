# Rota's Basis Conjecture (`TruthMines.RotasBasisConjecture`)

Pure-kernel Lean 4 formalization of all-length circulant rectangular Rota decompositions and
offline common-flag Rota basis theorems for arbitrary abstract matroids and paving matroid families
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
3. **Multi-Matroid and All-Length Circulant Rectangular Rota Decompositions for Paving Matroids**
   (`PavingCirculantBands.lean`):
   - `IsPaving`, `isPaving_iff_indep_of_isBase`, `IsPaving.contract_singleton_restrict`,
     `paving_cyclic_daisy_chain`, `universal_one_row_twist`, `multi_paving_rank3_circulant`.
   - `multi_paving_circulant_band_rota`: for every rank `r ≥ 3`, every cyclic length `m = n + 1 ≥ 1`,
     every `n + 1` pairwise disjoint `r`-element rows `A`, and every `(n + 1)`-tuple of rank-`r`
     paving matroids `M : Fin (n + 1) → Matroid α` containing all rows in their ground sets with
     `(M i).IsBase (Set.range (A i))`, there exist row permutations `π` making every circulant
     `r`-window `s ↦ A (cycSub j s.1) (π (cycSub j s.1) s)` an injective base of `M j`.
   - **Comparison with Geelen–Humphries (2006) and Ponomarenko (2004)**:
     Jim Geelen and Peter J. Humphries (*SIAM J. Discrete Math.* 20 (2006), 1042–1045, Theorem 1.1)
     proved the square (`m = r`) single-matroid Rota's Basis Conjecture for disjoint bases of a
     paving matroid via circuit-hyperplane relaxation without circulant band indexing, while
     Ponomarenko (*Houston J. Math.* 30 (2004), 27–33) left the rectangular regime
     `r < m ≤ C(r + 1, 2)` open for `r ≥ 4`. `multi_paving_circulant_band_rota` closes Ponomarenko's
     `r < m ≤ C(r + 1, 2)` gap for paving matroids across all `r ≥ 3`, bypasses circuit-hyperplane
     relaxation via `universal_one_row_twist`, and yields the single-matroid all-rank theorems
     `paving_disjoint_circulant_band_rota` (`r ≥ 1`, all `m ≥ 1`) and `paving_disjoint_rotas_basis`
     (`r × r`, arbitrary possibly infinite ground sets).
4. **Unbounded-Increment Offline Common-Flag Gluing and Non-Paving Vámos–Fano Witnesses**
   (`CommonFlagPavingGluing.lean`):
   - `common_flag_paving_or_le3_rotas_basis`, `common_flag_paving_or_le3_disjoint_rotas_basis`:
     lifts `common_flag_rank_increment_le3_rotas_basis` to arbitrary unbounded positive increments
     `r_s ≥ 1` whenever every step `s` with `r_s ≥ 4` has a paving minor quotient
     `IsPaving ((M ↾ F_{s+1}) ／ F_s)` and pairwise disjoint step-`s` row slices.
   - `sparsePavingOnUniv`, `vamosMatroid`, `vamosMatroid_isPaving_and_nonUniform`,
     `extendedVamosFanoSumMatroid`, `vamosFano_nonPaving_commonFlag_witness`: certifies non-vacuity
     on the classical non-representable, non-base-orderable rank-`4` Vámos matroid `V_8` and on a
     rank-`7` direct sum `extendedVamosFanoSumMatroid` proved to satisfy
     `¬IsPaving extendedVamosFanoSumMatroid` while decomposing `7` concrete pairwise disjoint
     `(4, 3)`-flag-adapted bases via `common_flag_paving_or_le3_disjoint_rotas_basis`.
5. **Frontier Registration** (`Questions.lean`):
   - Settled headlines `AllLengthCirculantRank3RotaDecomposition`,
     `OfflineCommonFlagRankIncrementLe3Rota`, `AllLengthMultiPavingCirculantBandRota`, and
     `OfflineCommonFlagPavingOrLe3Rota`, alongside open frontier questions
     `GeneralMatroidRotasBasisConjecture` (`n ≥ 4`), `Rank5LinearRotasBasisConjecture`
     (`ringChar F ≠ 5`), and `CirculantRank4BandConjecture`.
