import TruthMines.Frontier
import TruthMines.RotasBasisConjecture.CommonFlagCirculantBands
import TruthMines.RotasBasisConjecture.Rank5HyperplaneAndChar3

/-!
# Open Frontier Questions for Rota's Basis Conjecture

This module registers the remaining open frontier questions around Rota's Basis Conjecture
(Rota 1989; Huang–Rota 1994), narrowed by the results proved in this package:

* `circulant_rank3_rectangular_rota` (`Rank3Splice.lean`):
  building on a pure-kernel re-proof of Chan's known 1995 rank-3 theorem (`chan_rank3_rotas_basis`),
  proves an all-length circulant rank-3 rectangular Rota decomposition (`HasCirculantBandDecomposition M 3 n`
  for every `n : ℕ` and arbitrary `M : Matroid α`) via the local `2 × 2` splice `rank3_2x2_splice`,
  covering all cyclic lengths `m = n + 1 ≥ 1` including `m ∈ {4, 5, 6}` below Ponomarenko's
  non-cyclic jump-system bound `m > C(3 + 1, 2) = 6` (*Houston J. Math.* 30 (2004), 27–33).
* `online_common_flag_rank_increment_le2_rotas_basis` and
  `common_flag_rank_increment_le3_rotas_basis` (`CommonFlagCirculantBands.lean`):
  (1) extends Ercan's online unrestricted-last-basis common-flag theorem (`arXiv:2612.11136v1`,
  §5.2, Theorem 28) from vector spaces over fields to **arbitrary abstract matroids** `M₀ : Matroid α`
  (any `m + 1` bases adapted to a common flag with increments `r_s ∈ {1, 2}` admit a single online
  placement accepting every unconstrained `(m + 2)`-nd basis in every rank-preserving matroid
  extension `M`); and (2) in the **offline all-bases-adapted** setting, proves Rota's Basis
  Conjecture for arbitrary abstract matroids with flag quotient rank increments `r_s ∈ {1, 2, 3}`
  (with explicit odd-rank specializations at `5 = 3 + 2`, `7 = 3 + 2 + 2`, `7 = 3 + 3 + 1`, and
  `9 = 3 + 3 + 3`).
* `odd_dim_alternating_coset_annihilator`, `rank3_det_prod_in_colDet_span_iff_char3`,
  `rank5_char3_no_colDet_identity`, and `hyperplane_coatom_zappa_identity` (`HyperplaneCoatomZappa.lean`),
  together with `zat5_eq_neg_576`, `rank5_hyperplane_coatom_unconstrained_5th_basis`, and
  `rank5_hyperplane_coatom_vanishes_of_char2_or_char3` (`Rank5HyperplaneAndChar3.lean`):
  characterizes odd-dimension determinant-product spans (contrasting rank `3` in characteristic `3`
  with the universal weight exclusion at rank `5` over `𝔽_3`), extends the `(4, 1)` hyperplane-coatom
  unrestricted-5th-basis theorem from characteristic `0` (Ercan `arXiv:2612.11136v1`) to all
  positive characteristics `p ≥ 5` via `ZAT(5) = -576 ≠ 0`, and establishes exact Zappa polynomial
  vanishing `-576 = -2^6 * 3^2 = 0` in characteristics `2` and `3`.
-/

set_option autoImplicit false

namespace TruthMines.RotasBasisConjecture

open Matroid

/-- **General Matroid Rota's Basis Conjecture for Rank `n ≥ 4`**:
Does every matroid `M` and every rank `n ≥ 4` satisfy `MatroidRotasBasisProp M n` (rearranging any
`n` disjoint-indexed bases of size `n` into an `n × n` grid whose columns are also `n` bases)? -/
@[open_question, search_keys "Rota's basis conjecture" "Huang Rota 1994" "disjoint bases matroid" "MatroidRotasBasisProp"]
def GeneralMatroidRotasBasisConjecture : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (M : Matroid ℕ), MatroidRotasBasisProp M n

/-- **Rank-5 Linear Rota's Basis Conjecture Across All Non-Characteristic-5 Fields**:
Since Ercan (`arXiv:2612.11136`, 2026) proved Linear Rota's Basis Conjecture in dimension `p` over
every field of characteristic `p` (settling `ringChar F = 5` at dimension `5`), does
`LinearRotasBasisProp F 5` hold over **every** field `F` with `ringChar F ≠ 5` (including `ℚ, ℝ, ℂ`,
all algebraic and transcendental extensions, and all fields of characteristics `2`, `3`, and primes
`p ≥ 7`)? -/
@[open_question, search_keys "Rota's basis conjecture rank 5" "LinearRotasBasisProp" "Alon Tarsi rank 5" "Glynn 2010 Rota"]
def Rank5LinearRotasBasisConjecture : Prop :=
  ∀ (F : Type) [Field F], ringChar F ≠ 5 → LinearRotasBasisProp F 5

/-- **Offline Common-Flag Circulant Rank-4 Band Conjecture**:
Does the all-length circulant rectangular Rota decomposition `HasCirculantBandDecomposition Q 4 n`
hold for every rank-4 matroid `Q` and every `n : ℕ` (which would extend the offline common-flag
theorem `common_flag_rank_increment_le3_rotas_basis` to rank increments `≤ 4`)? -/
@[open_question, search_keys "Rota's basis conjecture common flag" "circulant rectangular Rota" "Ercan 2026 Theorem 28" "arXiv:2612.11136"]
def CirculantRank4BandConjecture : Prop :=
  ∀ (Q : Matroid ℕ) (n : ℕ), HasCirculantBandDecomposition Q 4 n

/-- Specializing `CirculantRank4BandConjecture` to cyclic length `n + 1 = 4` (`n = 3`) yields
rank-4 Matroid Rota's Basis Conjecture for every `M : Matroid ℕ`. -/
theorem circulantRank4BandConjecture_implies_rank4_rotas_basis
    (h4 : CirculantRank4BandConjecture) (M : Matroid ℕ) :
    MatroidRotasBasisProp M 4 := by
  intro B hB
  obtain ⟨π, hπ⟩ := h4 M 3 B hB
  refine ⟨fun i => (cycDiffEquiv i).trans (π i), fun j => ?_⟩
  let e : Equiv.Perm (Fin 4) :=
    { toFun := fun s => cycSub j s.1
      invFun := fun i => cycDiffEquiv i j
      left_inv := fun s => cycDiffEquiv_cycSub j s
      right_inv := fun i => cycSub_of_cycDiffEquiv i j }
  have hfun : (fun i : Fin 4 => B i (((cycDiffEquiv i).trans (π i)) j)) =
      (fun s : Fin 4 => B (cycSub j s.1) (π (cycSub j s.1) s)) ∘ e.symm := by
    funext i
    change B i (π i (cycDiffEquiv i j)) =
      B (cycSub j (cycDiffEquiv i j).1) (π (cycSub j (cycDiffEquiv i j).1) (cycDiffEquiv i j))
    rw [cycSub_of_cycDiffEquiv i j]
  have hrange : Set.range (fun i : Fin 4 => B i (((cycDiffEquiv i).trans (π i)) j)) =
      Set.range (fun s : Fin 4 => B (cycSub j s.1) (π (cycSub j s.1) s)) := by
    rw [hfun]; ext x; simp only [Set.mem_range, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨e.symm i, hi⟩, fun ⟨s, hs⟩ => ⟨e s, by simpa using hs⟩⟩
  rw [hrange]
  exact ⟨by rw [hfun]; exact (hπ j).1.comp e.symm.injective, (hπ j).2⟩

end TruthMines.RotasBasisConjecture
