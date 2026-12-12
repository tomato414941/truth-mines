import Mathlib.Algebra.CharP.Defs
import TruthMines.Frontier
import TruthMines.RotasBasisConjecture.CommonFlagCirculantBands

/-!
# Named Questions and Frontier for Rota's Basis Conjecture

This module registers our two unconditional pure-kernel matroid theorems on Rota's Basis Conjecture
(Rota 1989; Huang–Rota 1994) alongside the sharpest remaining open frontier conjectures:

* **Settled results**:
  - `AllLengthCirculantRank3RotaDecomposition` (`circulant_rank3_rectangular_rota`): every abstract
    matroid `M` and every cyclic length `m = n + 1` satisfy `HasCirculantBandDecomposition M 3 n`
    via the local `2 × 2` splice `rank3_2x2_splice` from Chan's 1995 `m = 3` base case, settling
    the nontrivial rectangular lengths `m ∈ {4, 5, 6}` below Ponomarenko's bound
    `m > C(3 + 1, 2) = 6` (*Houston J. Math.* 30 (2004), 27–33) and establishing circulant `3`-band
    indexing across all `m ≥ 3` (`m = 1, 2` being cyclic wrap-around base cases).
  - `OfflineCommonFlagRankIncrementLe3Rota` (`common_flag_rank_increment_le3_rotas_basis`): whenever
    all `n + 1` bases of an arbitrary abstract matroid `M` are adapted to a common flag whose minor
    quotients `(M ↾ F_{s+1}) ／ F_s` have rank increments `r_s ∈ {1, 2, 3}`, offset-shifted
    circulant band gluing yields a full `(n + 1) × (n + 1)` Rota transversal basis decomposition.
* **Open frontier questions**:
  - `GeneralMatroidRotasBasisConjecture` (`MatroidRotasBasisProp M n` for all `n ≥ 4`),
  - `Rank5LinearRotasBasisConjecture` (`LinearRotasBasisProp F 5` for all fields `F` with
    `ringChar F ≠ 5`, complementing Eren Ercan `arXiv:2612.11136` at `ringChar F = 5`), and
  - `CirculantRank4BandConjecture` (`HasCirculantBandDecomposition Q 4 n` for all `n : ℕ`).
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-! ## Settled matroid Rota decomposition theorems -/

/-- **All-Length Circulant Rank-3 Rectangular Rota Decomposition**:
every abstract matroid `M` and every cyclic length `m = n + 1` admit a circulant `3`-band Rota
decomposition `HasCirculantBandDecomposition M 3 n`. -/
@[open_question, search_keys "Rota's basis conjecture" "rectangular Rota conjecture" "Ponomarenko 2004" "circulant 3-band matroid"]
def AllLengthCirculantRank3RotaDecomposition : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition M 3 n

theorem allLengthCirculantRank3RotaDecomposition_proved :
    AllLengthCirculantRank3RotaDecomposition :=
  fun M n => circulant_rank3_rectangular_rota M n

/-- **Offline Common-Flag Rota Basis Theorem for Quotient Rank Increments `≤ 3`**:
for every abstract matroid `M`, every contiguous block decomposition `D` into increments
`1 ≤ r_s ≤ 3`, and every `n + 1` bases of `M` adapted to a common `k`-step flag, `B` admits a full
`(n + 1) × (n + 1)` Rota transversal basis decomposition in `M`. -/
@[open_question, search_keys "Rota's basis conjecture" "common flag matroid" "Ercan 2026 Theorem 28" "arXiv:2612.11136"]
def OfflineCommonFlagRankIncrementLe3Rota : Prop :=
  ∀ (M : Matroid ℕ) {k n : ℕ} {r : Fin k → ℕ} (D : ContiguousBlockDecomp k r n),
    (∀ s : Fin k, 1 ≤ r s ∧ r s ≤ 3) →
    ∀ {F : Fin (k + 1) → Set ℕ}, F 0 = ∅ →
      (∀ s : Fin k, F s.castSucc ⊆ F s.succ) →
      ∀ (B : Fin (n + 1) → Fin (n + 1) → ℕ),
        M.IsBase (Set.range (B 0)) →
        Set.range (B 0) ⊆ F (Fin.last k) →
        (∀ (i : Fin (n + 1)) (s : Fin k),
          Function.Injective (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)) ∧
          ((M ↾ F s.succ) ／ F s.castSucc).IsBase
            (Set.range (fun u : Fin (r s) => B i (D.equiv ⟨s, u⟩)))) →
        ∃ σ : Fin (n + 1) → Equiv.Perm (Fin (n + 1)),
          ∀ j : Fin (n + 1),
            Function.Injective (fun i : Fin (n + 1) => B i (σ i j)) ∧
            M.IsBase (Set.range (fun i : Fin (n + 1) => B i (σ i j)))

theorem offlineCommonFlagRankIncrementLe3Rota_proved :
    OfflineCommonFlagRankIncrementLe3Rota :=
  fun M {_ _ _} D hr {_} hF0 hF_mono B hB0 hB0_sub hAdapt =>
    common_flag_rank_increment_le3_rotas_basis M D hr hF0 hF_mono B hB0 hB0_sub hAdapt

/-! ## Open frontier questions -/

/-- **General Matroid Rota's Basis Conjecture for Rank `n ≥ 4`**:
Does every matroid `M` and every rank `n ≥ 4` satisfy `MatroidRotasBasisProp M n`? -/
@[open_question, search_keys "Rota's basis conjecture" "Huang Rota 1994" "disjoint bases matroid" "MatroidRotasBasisProp"]
def GeneralMatroidRotasBasisConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (M : Matroid ℕ), MatroidRotasBasisProp M n

/-- **Rank-5 Linear Rota's Basis Conjecture Across All Non-Characteristic-5 Fields**:
Since Eren Ercan (`arXiv:2612.11136`, 2026) proved Linear Rota's Basis Conjecture in prime dimension
`p` over every field of characteristic `p` (settling `ringChar F = 5` at dimension `5`), does
`LinearRotasBasisProp F 5` hold over **every** field `F` with `ringChar F ≠ 5`? -/
@[open_question, search_keys "Rota's basis conjecture rank 5" "LinearRotasBasisProp" "Alon Tarsi rank 5" "Glynn 2010 Rota"]
def Rank5LinearRotasBasisConjecture : Prop :=
  ∀ (F : Type) [Field F], ringChar F ≠ 5 → LinearRotasBasisProp F 5

/-- **Offline Common-Flag Circulant Rank-4 Band Conjecture**:
Does the all-length circulant rectangular Rota decomposition `HasCirculantBandDecomposition Q 4 n`
hold for every rank-4 matroid `Q` and every `n : ℕ`? -/
@[open_question, search_keys "Rota's basis conjecture common flag" "circulant rectangular Rota" "rank 4 rectangular Rota"]
def CirculantRank4BandConjecture : Prop :=
  ∀ (Q : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition Q 4 n

end TruthMines.RotasBasisConjecture
