module

public import TruthMines.GenericCubics.Cross
public import TruthMines.GenericCubics.Overlap
public import TruthMines.GenericCubics.Transfer

/-! The quadratic mean after a single first shift, with no logarithmic losses. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open ZMod
open SevenQuadratics (norm_ofReal_of_nonneg)

variable {L X T : ℕ} [NeZero L]

lemma cross_vanish (Q : Form) (k : ZMod L) (X T : ℕ) (h : Vec I)
    (u : ModVec J L) (hu : ¬allowed k (Q.mixed h) T u) :
    cross Q k X T h u = 0 := by
  obtain ⟨c,_,he⟩ := cross_factor Q k X T h u
  rw [he]
  by_cases hi : Short T (fun i ↦ signal k (Q.mixed h) u (.inl i))
  · have hj : ¬Short (T+T) (fun j ↦ signal k (Q.mixed h) u (.inr j)) :=
      fun hj ↦ hu (short_join hi hj)
    have hh := ((smooth_limited X T).translate u).mul (smooth_limited X T)
    rw [sndCoeff,hh.vanish hj,mul_zero]
  · rw [fstCoeff,(major_limited T).vanish hi,mul_zero,zero_mul]

lemma cross_bound (p : Period X T L) (Q : Form) (k : ZMod L) (h : Vec I)
    (u : ModVec J L) :
    ‖cross Q k X T h u‖ ≤ (mass I * (X:ℝ)^10) *
      ∑ y : ModVec J L, smooth X T (y+u) * smooth X T y := by
  obtain ⟨c,hc,he⟩ := cross_factor Q k X T h u
  rw [he,norm_mul,norm_mul,hc,one_mul]
  apply mul_le_mul _ _ (norm_nonneg _) (mul_nonneg (mass_pos _).le (by positivity))
  · change _ ≤ mass I * (X:ℝ)^Fintype.card I
    rw [← major_mass (α := I) p,fstCoeff]
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun x _ ↦ by
      rw [norm_mul,AddChar.norm_apply,mul_one,norm_ofReal_of_nonneg (major_nn _ _)]
  · unfold sndCoeff
    apply (norm_sum_le _ _).trans
    exact sum_le_sum fun y _ ↦ by
      rw [norm_mul,AddChar.norm_apply,mul_one,norm_mul,
        norm_ofReal_of_nonneg (smooth_nn _ _ _),norm_ofReal_of_nonneg (smooth_nn _ _ _)]

lemma energy (p : Period X T L) (Q : Form) (k : ZMod L) (h : Vec I) :
    ∑ x : ModVec I L, major T x * ‖corr Q k X T h x‖^2 ≤
    mass I * (mass J)^2 * (score k (Q.mixed h) X T)^2 * (X:ℝ)^46 := by
  have hp := sum_nonneg (s := univ) fun x _ ↦
    mul_nonneg (major_nn T x) (sq_nonneg ‖corr Q k X T h x‖)
  rw [← norm_ofReal_of_nonneg hp,second_difference]
  have he : ∑ u, cross Q k X T h u =
      ∑ u with allowed k (Q.mixed h) T u, cross Q k X T h u := by
    symm
    apply sum_subset (filter_subset _ _)
    intro u hu hn
    exact cross_vanish _ _ _ _ _ _ (fun h ↦ hn (mem_filter.mpr ⟨hu,h⟩))
  rw [he]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (fun u _ ↦ cross_bound p Q k h u)).trans
  rw [← mul_sum,sum_comm]
  simp_rw [← sum_mul]
  calc
    _ ≤ (mass I * (X:ℝ)^10) * ∑ y : ModVec J L,
        ((#(near k (Q.mixed h) X T):ℝ) * mass J) * smooth X T y := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mass_pos _).le (by positivity))
      exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right
        (smooth_sieve p k (Q.mixed h) y) (smooth_nn _ _ _)
    _ = _ := by
      rw [← mul_sum,smooth_mass p,← score_sq _ _ _ _ p.x,show Fintype.card J = 18 by rfl]
      ring

end TruthMines.GenericCubics
