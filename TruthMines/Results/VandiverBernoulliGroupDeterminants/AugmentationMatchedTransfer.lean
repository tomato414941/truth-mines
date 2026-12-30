module

public import TruthMines.Core.GroupTheory.AugmentationTransfer
public import TruthMines.Results.VandiverBernoulliGroupDeterminants.Statement

/-!
# Higher-rank full tails from an augmentation-matched rank-two witness

The group transfer and its arithmetic recurrence are shared Core results.
This file retains the problem-specific induction and full-tail realization in
the existing integer group determinant set.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.VandiverBernoulliGroupDeterminants

open scoped BigOperators
open Finset Matrix TruthMines.Core.GroupTheory

/-- Inductive propagation of an augmentation-matched `C_p^2` witness (`∑ v = p^2`,
`groupDet v = p^{e₂}`) to augmentation-matched `C_p^{m + 2}` witnesses for all `m : ℕ`. -/
theorem exists_augmentation_matched_witness_higher_rank {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₂ : ℕ}
    (v₂ : ElemAbelianGroup p 2 → ℤ)
    (hsum₂ : ∑ x : ElemAbelianGroup p 2, v₂ x = (Fintype.card (ElemAbelianGroup p 2) : ℤ))
    (hdet₂ : groupDet v₂ = (p : ℤ) ^ e₂) :
    ∀ m : ℕ, ∃ v : ElemAbelianGroup p (m + 2) → ℤ,
      (∑ x : ElemAbelianGroup p (m + 2), v x = (Fintype.card (ElemAbelianGroup p (m + 2)) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ higherRankTransferExponent p e₂ m := by
  intro m
  induction m with
  | zero =>
    exact ⟨v₂, hsum₂, by simpa [augmentationTransferExponent_zero] using hdet₂⟩
  | succ m ih =>
    rcases ih with ⟨vm, hsum_m, hdet_m⟩
    let e := finLastAddEquiv (A := ZMod p) (m + 2)
    let w : ElemAbelianGroup p (m + 2) × ZMod p → ℤ := transferVec p vm 1
    refine ⟨w ∘ e, ?_, ?_⟩
    · have hsum_w := sum_transferVec_one p hp_odd vm hsum_m
      have heq_sum : ∑ x : ElemAbelianGroup p (m + 3), (w ∘ e) x =
          ∑ y : ElemAbelianGroup p (m + 2) × ZMod p, w y :=
        Fintype.sum_equiv e.toEquiv (fun x => w (e x)) w (fun _ => rfl)
      rw [heq_sum, hsum_w, Fintype.card_congr e.toEquiv]
    · rw [(show groupDet (w ∘ e) = groupDet w from det_circulant_comp_addEquiv e w), (show groupDet (transferVec p vm 1) = 1 * (p : ℤ) ^ 2 * (groupDet vm) ^ p from
        det_circulant_transferVec_eq hp hp_odd vm hsum_m 1),
        hdet_m, one_mul, ← pow_mul, mul_comm (higherRankTransferExponent p e₂ m) p,
        ← pow_add, add_comm 2, ← (show higherRankTransferExponent p e₂ (m + 1) = p * higherRankTransferExponent p e₂ m + 2 from
        augmentationTransferExponent_succ (by omega) e₂ m)]

/-- **Universal Higher-Rank Full-Tail Realization from a Rank-2 Augmentation-Matched Witness**:
Whenever `v₂ : C_p^2 → ℤ` satisfies `∑ v₂ = p^2` and `groupDet v₂ = p^{e₂}` for an odd prime `p`,
every rank `n ≥ 3` satisfies
`p^{p^{n - 2} * e₂ + 2 * ((p^{n - 2} - 1) / (p - 1))} ℤ ⊆ S(C_p^n)`. -/
theorem higherRank_full_tail_from_rank2_witness {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₂ : ℕ}
    (v₂ : ElemAbelianGroup p 2 → ℤ)
    (hsum₂ : ∑ x : ElemAbelianGroup p 2, v₂ x = (Fintype.card (ElemAbelianGroup p 2) : ℤ))
    (hdet₂ : groupDet v₂ = (p : ℤ) ^ e₂)
    {n : ℕ} (hn : 3 ≤ n) (k : ℤ) :
    ((p : ℤ) ^ (p ^ (n - 2) * e₂ + 2 * ((p ^ (n - 2) - 1) / (p - 1))) * k) ∈
      groupDetSet (ElemAbelianGroup p n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨vm, hsum_m, hdet_m⟩ :=
    exists_augmentation_matched_witness_higher_rank hp hp_odd v₂ hsum₂ hdet₂ m
  let e := finLastAddEquiv (A := ZMod p) (m + 2)
  let w : ElemAbelianGroup p (m + 2) × ZMod p → ℤ := transferVec p vm k
  refine ⟨w ∘ e, ?_⟩
  rw [(show groupDet (w ∘ e) = groupDet w from det_circulant_comp_addEquiv e w), (show groupDet (transferVec p vm k) = k * (p : ℤ) ^ 2 * (groupDet vm) ^ p from
        det_circulant_transferVec_eq hp hp_odd vm hsum_m k),
    hdet_m, ← pow_mul, mul_comm (higherRankTransferExponent p e₂ m) p]
  have hsub : m + 3 - 2 = m + 1 := by omega
  rw [hsub]
  calc
    k * (p : ℤ) ^ 2 * (p : ℤ) ^ (p * higherRankTransferExponent p e₂ m)
      = ((p : ℤ) ^ (p * higherRankTransferExponent p e₂ m) * (p : ℤ) ^ 2) * k := by ring
    _ = (p : ℤ) ^ higherRankTransferExponent p e₂ (m + 1) * k := by
        rw [← pow_add, ← (show higherRankTransferExponent p e₂ (m + 1) = p * higherRankTransferExponent p e₂ m + 2 from
        augmentationTransferExponent_succ (by omega) e₂ m)]
    _ = (p : ℤ) ^ (p ^ (m + 1) * e₂ + 2 * ((p ^ (m + 1) - 1) / (p - 1))) * k := rfl

end TruthMines.VandiverBernoulliGroupDeterminants
