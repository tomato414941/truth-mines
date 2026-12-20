module

public import TruthMines.GenericCubics.FirstShift
public import TruthMines.GenericCubics.Scales

/-! From the sum with bounded weights on both blocks to an average of short-vector counts. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {L X T H : ℕ} [NeZero L]

omit [NeZero L] in
lemma score_sum (Q : Form) (k : ZMod L) (X T : ℕ) {r : Vec I} (hr : r ∈ block I H) :
    ∑ s ∈ block I H, score k (Q.mixed (r-s)) X T ≤ aggregate Q k X T H := by
  have hi : Set.InjOn (fun s ↦ r-s) (block I H) := fun _ _ _ _ ↦ sub_right_inj.mp
  have ha : (block I H).image (fun s ↦ r-s) ⊆ cube H := by
    intro x hx
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hx
    exact mem_cube.mpr (block_sub hr hs)
  have he := sum_le_sum_of_subset_of_nonneg (f := fun h ↦ score k (Q.mixed h) X T) ha
    (fun _ _ _ ↦ score_nn _ _ _ _)
  rw [sum_image hi] at he
  exact he

lemma all_pairs (p : Period X T L) (Q : Form) (k : ZMod L) (H : ℕ)
    {f : Vec I → ℂ} (hf : UnitOn (block I X) f) :
    ∑ r ∈ block I H, ∑ s ∈ block I H, ∑ z ∈ cube (α := I) X,
      pairWeight Q k X T f (z+r) (z+s) ≤
    (H:ℝ)^10 * (pairCost * (X:ℝ)^28 * aggregate Q k X T H) := by
  calc
    _ ≤ ∑ _ ∈ block I H, pairCost * (X:ℝ)^28 * aggregate Q k X T H := by
      apply sum_le_sum
      intro r hr
      apply (sum_le_sum (fun s _ ↦ pair_sum p Q k hf r s)).trans
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (score_sum Q k X T hr)
        (mul_nonneg pairCost_nn (by positivity))
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_block,Nat.cast_pow]; rfl

def raw (Q : Form) (k : ZMod L) (X : ℕ) (f : Vec I → ℂ) (g : Vec J → ℂ) :=
  ∑ y ∈ block J X, g y * row Q k X f (reduce L y)

lemma differencing (p : Period X T L) (hH : 0 < H) (hH' : H ≤ X)
    (Q : Form) (k : ZMod L) {f : Vec I → ℂ} {g : Vec J → ℂ}
    (hf : UnitOn (block I X) f) (hg : UnitOn (block J X) g) :
    ‖raw Q k X f g‖^2 * (H:ℝ)^10 ≤
    3^10 * pairCost * (X:ℝ)^56 * aggregate Q k X T H := by
  have he := major_cs (block J X) (reduce L) (block_inj p.long.1)
    (smooth X T) (smooth_nn X T) (fun _ h ↦ smooth_ge p (by decide) h) g hg (row Q k X f)
  rw [card_block,show Fintype.card J = 18 by rfl,Nat.cast_pow] at he
  have hd := (first_difference hH' Q k T f).trans
    (mul_le_mul_of_nonneg_left (all_pairs p Q k H hf) (Nat.cast_nonneg _))
  have hc : (#(cube (α := I) X):ℝ) ≤ 3^10 * (X:ℝ)^10 := by exact_mod_cast shift_card p.x
  have ha : 0 ≤ aggregate Q k X T H := sum_nonneg fun _ _ ↦ score_nn _ _ _ _
  have hp := pairCost_nn
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (H:ℝ)^10 by positivity)
  calc
    _ = ((H:ℝ)^10)^2 * ‖raw Q k X f g‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    _ = (X:ℝ)^18 * (((H:ℝ)^10)^2 * ∑ y, smooth X T y * ‖row Q k X f y‖^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (X:ℝ)^18 * (3^10 * (X:ℝ)^10 * ((H:ℝ)^10 *
        (pairCost * (X:ℝ)^28 * aggregate Q k X T H))) := by gcongr
    _ = _ := by ring

def minorCost (Q : Form) (C : ℕ) :=
  Real.sqrt (3^10 * pairCost * (modBudget C + archBudget Q C))

lemma minorCost_nn (Q : Form) (C : ℕ) : 0 ≤ minorCost Q C := Real.sqrt_nonneg _

lemma Full.decay {Q : Form} {C M s : ℕ} (hQ : Full Q C) (k : ZMod L)
    (p : Period X (M*X^2) L) (hs : 0 < s) (hk : ¬Exceptional (cutoff Q M) X s k)
    {f : Vec I → ℂ} {g : Vec J → ℂ}
    (hf : UnitOn (block I X) f) (hg : UnitOn (block J X) g) :
    ‖raw Q k X f g‖ * (s:ℝ)^45 ≤ minorCost Q C * (X:ℝ)^28 := by
  obtain ⟨H,hH,hH',hh⟩ := hQ.minor p hs hk
  have hp := pairCost_nn
  have := modBudget_nn C
  have := archBudget_nn Q C
  apply (sq_le_sq₀ (by positivity) (mul_nonneg (minorCost_nn Q C) (by positivity))).mp
  rw [mul_pow,mul_pow,minorCost,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (H:ℝ)^10 by positivity)
  calc
    _ = ‖raw Q k X f g‖^2 * (H:ℝ)^10 * (s:ℝ)^90 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (differencing p hH hH' Q k hf hg) (by positivity)
    _ = 3^10 * pairCost * (X:ℝ)^56 * (aggregate Q k X (M*X^2) H * (s:ℝ)^90) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end TruthMines.GenericCubics
