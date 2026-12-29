module

public import Mathlib.Analysis.Normed.Group.AddCircle

set_option autoImplicit false

/-! # Distance to the integer lattice

The common distance used in finite integer-frequency problems is the
norm on Mathlib's genuine unit additive circle. In particular its
nearest-integer and fractional-part normal forms agree exactly. This
module centralizes the integer-shift and half-period identities used
by several of the existing lonely-runner proofs.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.UnitCircleDistance

/-- Real-coordinate view of the native unit additive circle norm. -/
noncomputable abbrev distInt (x : ℝ) : ℝ := ‖(x : UnitAddCircle)‖

private theorem distInt_eq_round (x : ℝ) : distInt x = |x - (round x : ℝ)| :=
  UnitAddCircle.norm_eq

theorem distInt_eq_fract (x : ℝ) : distInt x =
    min (Int.fract x) (1 - Int.fract x) := by
  rw [distInt_eq_round, abs_sub_round_eq_min]

lemma distInt_nonneg (x : ℝ) : 0 ≤ distInt x := norm_nonneg _

lemma distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  rw [distInt_eq_round]
  exact abs_sub_round x

lemma distInt_le_abs_sub_int (x : ℝ) (z : ℤ) : distInt x ≤ |x - (z : ℝ)| := by
  rw [distInt_eq_round]
  exact round_le x z

lemma exists_abs_sub_int_eq_distInt (x : ℝ) : ∃ z : ℤ, |x - (z : ℝ)| = distInt x :=
  ⟨round x,(distInt_eq_round x).symm⟩

lemma le_distInt_iff_forall_int {δ x : ℝ} :
    δ ≤ distInt x ↔ ∀ z : ℤ, δ ≤ |x - (z : ℝ)| := by
  constructor
  · intro h z
    exact le_trans h (distInt_le_abs_sub_int x z)
  · intro h
    rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
    rw [← hz]
    exact h z

lemma abs_distInt_sub_distInt_le (x y : ℝ) : |distInt x - distInt y| ≤ |x - y| := by
  rw [abs_sub_le_iff]
  constructor
  · rcases exists_abs_sub_int_eq_distInt y with ⟨z, hz⟩
    have h1 : distInt x ≤ |x - (z : ℝ)| := distInt_le_abs_sub_int x z
    have h2 : |x - (z : ℝ)| ≤ |x - y| + |y - (z : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - (z : ℝ))
    linarith
  · rcases exists_abs_sub_int_eq_distInt x with ⟨z, hz⟩
    have h1 : distInt y ≤ |y - (z : ℝ)| := distInt_le_abs_sub_int y z
    have h2 : |y - (z : ℝ)| ≤ |y - x| + |x - (z : ℝ)| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - x) (x - (z : ℝ))
    rw [abs_sub_comm x y]
    linarith

lemma continuous_distInt : Continuous distInt := by
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε, hε, fun y hy ↦ ?_⟩
  rw [Real.dist_eq] at hy ⊢
  exact lt_of_le_of_lt (abs_distInt_sub_distInt_le y x) hy

lemma distInt_add_int (x : ℝ) (z : ℤ) : distInt (x + (z : ℝ)) = distInt x := by
  rw [distInt_eq_round,distInt_eq_round,round_add_intCast]
  push_cast
  congr 1
  ring

lemma distInt_sub_int (x : ℝ) (z : ℤ) : distInt (x - (z : ℝ)) = distInt x := by
  rw [distInt_eq_round,distInt_eq_round,round_sub_intCast]
  push_cast
  congr 1
  ring

lemma distInt_int_cast (z : ℤ) : distInt (z : ℝ) = 0 := by
  simp [distInt_eq_round]

lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  simp [distInt]

lemma distInt_sub_half (x : ℝ) : distInt (x - 1 / 2) = 1 / 2 - distInt x := by
  have hper : distInt (x - 1 / 2) = distInt (Int.fract x - 1 / 2) := by
    have heq : x - 1 / 2 = (Int.fract x - 1 / 2) + (⌊x⌋ : ℝ) := by
      linarith [Int.floor_add_fract x]
    rw [heq, distInt_add_int]
  rw [hper]
  have hf0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hf1 : Int.fract x < 1 := Int.fract_lt_one x
  by_cases hlt : Int.fract x < 1 / 2
  · have hdx : distInt x = Int.fract x := by
      rw [distInt_eq_fract, min_eq_left (by linarith)]
    have hsh : distInt (Int.fract x - 1 / 2) = distInt (Int.fract x + 1 / 2) := by
      have heq : Int.fract x - 1 / 2 = (Int.fract x + 1 / 2) - ((1 : ℤ) : ℝ) := by
        push_cast; ring
      rw [heq, distInt_sub_int]
    rw [hsh, hdx]
    simp only [distInt_eq_fract]
    have hfr : Int.fract (Int.fract x + 1 / 2) = Int.fract x + 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr, min_eq_right (by linarith)]
    ring
  · have hge : 1 / 2 ≤ Int.fract x := not_lt.mp hlt
    have hdx : distInt x = 1 - Int.fract x := by
      rw [distInt_eq_fract, min_eq_right (by linarith)]
    rw [hdx]
    simp only [distInt_eq_fract]
    have hfr : Int.fract (Int.fract x - 1 / 2) = Int.fract x - 1 / 2 :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith, ⟨0, by push_cast; ring⟩⟩
    rw [hfr, min_eq_left (by linarith)]
    ring

lemma distInt_add_half (x : ℝ) : distInt (x + 1 / 2) = 1 / 2 - distInt x := by
  have heq : x + 1 / 2 = (x - 1 / 2) + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [heq, distInt_add_int, distInt_sub_half]

lemma distInt_pos_iff_not_int (x : ℝ) : 0 < distInt x ↔ ¬ ∃ z : ℤ, x = (z : ℝ) := by
  constructor
  · rintro hpos ⟨z, rfl⟩
    rw [distInt_int_cast] at hpos
    exact lt_irrefl 0 hpos
  · intro hnot
    have hf_pos : 0 < Int.fract x := by
      rcases lt_or_eq_of_le (Int.fract_nonneg x) with h | h
      · exact h
      · exfalso
        apply hnot
        refine ⟨⌊x⌋, ?_⟩
        linarith [Int.floor_add_fract x, h]
    simp only [distInt_eq_fract]
    exact lt_min hf_pos (by linarith [Int.fract_lt_one x])


/-- The exact integer interval in which the circle norm is at least a given distance. -/
lemma distInt_ge_of_Icc {u δ : ℝ} (m : ℤ)
    (h1 : (m : ℝ) + δ ≤ u) (h2 : u ≤ (m : ℝ) + 1 - δ) :
    δ ≤ distInt u := by
  rw [le_distInt_iff_forall_int]
  intro z
  by_cases hzm : z ≤ m
  · have hzr : (z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hzm
    exact le_trans (by linarith) (le_abs_self (u - (z : ℝ)))
  · have hmz : m + 1 ≤ z := by omega
    have hzr : (m : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hmz
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self ((z : ℝ) - u))

lemma le_distInt_iff_exists_int_Icc {δ u : ℝ} :
    δ ≤ distInt u ↔ ∃ m : ℤ, (m : ℝ) + δ ≤ u ∧ u ≤ (m : ℝ) + 1 - δ := by
  constructor
  · intro h
    simp only [distInt_eq_fract] at h
    have hf : (⌊u⌋ : ℝ) + Int.fract u = u := Int.floor_add_fract u
    refine ⟨⌊u⌋, ?_, ?_⟩
    · linarith [le_trans h (min_le_left _ _)]
    · linarith [le_trans h (min_le_right _ _)]
  · rintro ⟨m, h1, h2⟩
    exact distInt_ge_of_Icc m h1 h2

end TruthMines.Core.Geometry.UnitCircleDistance
