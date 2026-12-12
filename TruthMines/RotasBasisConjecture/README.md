# Rota's Basis Conjecture (`TruthMines.RotasBasisConjecture`)

Pure-kernel Lean 4 formalization of matroidal, online/offline common-flag, and modular Zappa
determinant theorems on **Rota's Basis Conjecture** (Rota 1989; Huang–Rota 1994). All results are
kernel-verified on the three standard axioms `[propext, Classical.choice, Quot.sound]` (`0 sorry`,
`0 native_decide`).

## Main Machine-Checked Results

1. **All-Length Circulant Rank-3 Rectangular Rota Decomposition and Local `2 × 2` Splice**
   (`Rank3Splice.lean`):
   - `rank3_2x2_splice`, `circulant_rank3_rectangular_rota`: proves `HasCirculantBandDecomposition M 3 n`
     for every abstract matroid `M : Matroid α` (without field-representability or ground-set
     finiteness assumptions) and every cyclic length `m = n + 1 ≥ 1` via a local `2 × 2` inductive
     splice. Whereas Ponomarenko (*Houston J. Math.* 30 (2004), 27–33) established a non-cyclic
     rectangular `k × m` Rota theorem via jump systems only for `m > C(k + 1, 2)` (`m > 6` at
     `k = 3`), `circulant_rank3_rectangular_rota` covers **all** cyclic lengths `m ≥ 1`—including
     the small rectangular lengths `m ∈ {4, 5, 6}`—with explicit circulant `3`-band indexing.
   - `rank3_symmetric_exchange`, `chan_rank3_rotas_basis`: pure-kernel Lean 4 re-proof of Chan's
     known 1995 rank-3 matroid theorem (*Discrete Math.* 146, 299–302), serving as the `m = 3` base
     case of the circulant induction.
2. **Online Increment-`≤ 2` and Offline Increment-`≤ 3` Common-Flag Theorems for Abstract Matroids**
   (`CommonFlagCirculantBands.lean`):
   - `minor_quotient_isBase_iff`, `restrict_minor_splitting`, `isBase_iUnion_of_quotient_bases`:
     reusable minor-quotient basis splitting and multi-step flag gluing for arbitrary `Matroid α`.
   - **Online Abstract-Matroid Common-Flag Theorem for Rank Increments `≤ 2`**
     (`online_common_flag_rank_increment_le2_rotas_basis`): strictly generalizes Ercan's online
     common-flag theorem (`arXiv:2612.11136v1`, §5.2, Theorem 28) from vector spaces over fields to
     **arbitrary abstract matroids** `M₀ : Matroid α` (including all non-representable matroids).
     Given `m + 1` bases adapted to a common flag with quotient rank increments `r_s ∈ {1, 2}`
     (`∑_s r_s = m + 2`), there exists a single online placement `σ_init` (chosen before seeing the
     extension or final basis) that accepts **every** unconstrained `(m + 2)`-nd basis `B_last` in
     **every** rank-preserving matroid extension `M` (`M ↾ F_k = M₀ ↾ F_k`).
   - **Offline All-Bases-Adapted Common-Flag Theorem for Rank Increments `≤ 3`**
     (`common_flag_rank_increment_le3_rotas_basis`): in contrast to the online setting above
     (where grade `3` fails online over `ℂ`), when **all** `n + 1` bases of an arbitrary abstract
     matroid `M : Matroid α` are adapted to a common flag with quotient rank increments
     `r_s ∈ {1, 2, 3}`, offset-shifted circulant band gluing yields a full `(n + 1) × (n + 1)`
     Rota decomposition, with explicit odd-rank specializations `rank5_flag_3_2_rotas_basis`
     (`5 = 3 + 2`), `rank7_flag_3_2_2_rotas_basis` (`7 = 3 + 2 + 2`),
     `rank7_flag_3_3_1_rotas_basis` (`7 = 3 + 3 + 1`), and `rank9_flag_3_3_3_rotas_basis`
     (`9 = 3 + 3 + 3`).
3. **Odd-Dimension Determinant-Product Annihilator, Rank-5 Positive-Characteristic Hyperplane
   Theorem, and Modular Zappa Obstructions** (`HyperplaneCoatomZappa.lean`,
   `Rank5HyperplaneAndChar3.lean`):
   - `hyperplane_coatom_zappa_identity`, `zat5_eq_neg_576`,
     `rank5_hyperplane_coatom_unconstrained_5th_basis`,
     `rank5_hyperplane_coatom_vanishes_of_char2_or_char3`: proves the `(m + 1) × (m + 1)`
     hyperplane-coatom determinant identity with an arbitrary `(m + 1)`-st matrix `B_m` and
     certifies `ZAT(5) = -576 = -2^6 · 3^2` in the pure kernel. While Ercan (`arXiv:2612.11136v1`)
     already establishes characteristic-`0` unrestricted-tail results for `(p - 1)`-increments
     (`4 = 5 - 1`, `1 = 2 - 1`), `ZAT(5) = -576` extends the `(4, 1)` hyperplane theorem to **all
     positive characteristics `p ≥ 5`** and proves exact identical vanishing of the Zappa
     hyperplane polynomial in characteristics `2` and `3`.
   - `odd_dim_alternating_coset_annihilator`, `rank3_char3_colDet_quotient_identity`,
     `rank3_det_prod_in_colDet_span_iff_char3`, `linear_rotas_basis_rank3_of_char3`,
     `rank5_char3_no_colDet_identity`: proves the universal odd-dimension `((n! / 2)^n)`
     determinant-product annihilator and characterizes when `∏_i det(B_i)` lies in the span of
     column-determinant products (noting that rank-`3` RBC itself holds for all matroids by Chan
     1995; the determinant-span dichotomy isolates the characteristic-`3` polynomial-span identity
     at `n = 3` that fails across all `120^5` weights at `n = 5` over `𝔽_3`).
4. **Open Frontier** (`Questions.lean`):
   - `GeneralMatroidRotasBasisConjecture` (`n ≥ 4`),
   - `Rank5LinearRotasBasisConjecture` (`∀ (F : Type) [Field F], ringChar F ≠ 5 → LinearRotasBasisProp F 5`,
     excluding `ringChar F = 5` which is settled by Ercan `arXiv:2612.11136`), and
   - `CirculantRank4BandConjecture` (`HasCirculantBandDecomposition Q 4 n`).
