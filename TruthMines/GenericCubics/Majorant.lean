module

public import TruthMines.GenericCubics.Spectrum

/-! A positive majorant on the full product group and its average over box translations. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open ZMod
open SevenQuadratics (expand_sq char_sub)

variable {α : Type} [Fintype α] [DecidableEq α] {L X T : ℕ} [NeZero L]

def mass (α : Type) [Fintype α] : ℝ := 4 * (4096:ℝ)^Fintype.card α

lemma mass_pos (α : Type) [Fintype α] : 0 < mass α := by unfold mass; positivity

def major (T : ℕ) (y : ModVec α L) : ℝ :=
  4 / ((T:ℝ)^Fintype.card α)^2 * ‖kernel T y‖^2

lemma major_nn (T : ℕ) (y : ModVec α L) : 0 ≤ major T y := by unfold major; positivity

lemma major_ge (p : Period X T L) (ha : Fintype.card α ≤ 28) {y : ModVec α L}
    (hy : Short X y) : 1 ≤ major T y := by
  have hh := kernel_lower (R := T) (T := X) ha (by rw [p.eq]; nlinarith)
    (hy.mono (by omega))
  have ht := p.t
  calc
    (1:ℝ) = 4 / ((T:ℝ)^Fintype.card α)^2 * ((T:ℝ)^Fintype.card α / 2)^2 := by
      field_simp
      norm_num
    _ ≤ _ := by unfold major; gcongr

lemma major_mass (p : Period X T L) :
    ∑ y : ModVec α L, major T y = mass α * (X:ℝ)^Fintype.card α := by
  unfold major mass
  rw [← mul_sum,kernel_mass p.long.2]
  have ht := p.t
  rw [p.eq]
  push_cast
  rw [mul_pow,mul_pow]
  field_simp

lemma major_limited (T : ℕ) : Limited T (fun y : ModVec α L ↦ (major T y:ℂ)) := by
  simp only [major,kernel,Complex.ofReal_mul,expand_sq,← char_sub,← dotProduct_sub,← reduce_sub]
  apply Limited.scale
  refine Limited.sum _ (fun t y ↦ ∑ s ∈ block α T,
    stdAddChar (y ⬝ᵥ reduce L (t-s))) ?_
  intro t ht
  exact Limited.sum _ (fun s y ↦ stdAddChar (y ⬝ᵥ reduce L (t-s)))
    fun s hs ↦ .atom _ ⟨_,block_sub ht hs,rfl⟩

def smooth (X T : ℕ) (y : ModVec α L) : ℝ :=
  ((X:ℝ)^Fintype.card α)⁻¹ * ∑ z ∈ block α X, major T (y - reduce L z)

lemma smooth_nn (X T : ℕ) (y : ModVec α L) : 0 ≤ smooth X T y :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ major_nn _ _)

lemma smooth_ge (p : Period X T L) (ha : Fintype.card α ≤ 28) {y : Vec α}
    (hy : y ∈ block α X) : 1 ≤ smooth X T (reduce L y) := by
  have hx := p.x
  calc
    (1:ℝ) = ((X:ℝ)^Fintype.card α)⁻¹ * ∑ _ ∈ block α X, (1:ℝ) := by
      rw [sum_const,nsmul_eq_mul,card_block,mul_one,Nat.cast_pow,inv_mul_cancel₀ (by positivity)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun z hz ↦ major_ge p ha ⟨_,block_sub hy hz,reduce_sub _ _ _⟩

lemma smooth_mass (p : Period X T L) :
    ∑ y : ModVec α L, smooth X T y = mass α * (X:ℝ)^Fintype.card α := by
  unfold smooth
  rw [← mul_sum,sum_comm]
  have hs (z : Vec α) : ∑ y : ModVec α L, major T (y-reduce L z) =
      mass α * (X:ℝ)^Fintype.card α := by
    rw [← major_mass (α := α) p]
    exact Fintype.sum_equiv (Equiv.subRight _) _ _ fun _ ↦ rfl
  simp_rw [hs]
  rw [sum_const,nsmul_eq_mul,card_block,Nat.cast_pow,← mul_assoc]
  have hx := p.x
  rw [inv_mul_cancel₀ (by positivity),one_mul]

lemma smooth_limited (X T : ℕ) : Limited T (fun y : ModVec α L ↦ (smooth X T y:ℂ)) := by
  simp only [smooth,Complex.ofReal_mul,Complex.ofReal_sum,sub_eq_add_neg]
  exact Limited.scale _ (Limited.sum _ (fun z y ↦ (major T (y+ -reduce L z):ℂ))
    (fun z _ ↦ (major_limited T).translate (-reduce L z)))

end TruthMines.GenericCubics
