module

public import TruthMines.GenericCubics.Energy

/-! A pair of first shifts costs the square root of the normalized number of near-solutions. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (real_cs)
open scoped ComplexConjugate

variable {L X T : ℕ} [NeZero L]

def pairCost := Real.sqrt (mass I) * mass J

lemma pairCost_nn : 0 ≤ pairCost := mul_nonneg (Real.sqrt_nonneg _) (mass_pos _).le

lemma corr_bound (p : Period X T L) (Q : Form) (k : ZMod L) (h : Vec I) :
    ∑ x ∈ block I X, ‖corr Q k X T h (reduce L x)‖ ≤
      pairCost * (X:ℝ)^28 * score k (Q.mixed h) X T := by
  apply (sq_le_sq₀ (sum_nonneg fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (mul_nonneg pairCost_nn (by positivity)) (score_nn _ _ _ _))).mp
  apply (real_cs _ _).trans
  have hh := compare_sq (block I X) (fun x ↦ corr Q k X T h (reduce L x))
    _ (block_inj p.long.1) (major T) (major_nn T) (corr Q k X T h)
    (fun x hx ↦ le_mul_of_one_le_left (sq_nonneg _)
      (major_ge p (by decide) ⟨x,block_height hx,rfl⟩))
  apply (mul_le_mul_of_nonneg_left (hh.trans (energy p Q k h)) (Nat.cast_nonneg _)).trans
  rw [card_block,show Fintype.card I = 10 by rfl,Nat.cast_pow,pairCost,mul_pow,mul_pow,
    mul_pow,Real.sq_sqrt (mass_pos _).le]
  exact le_of_eq (by ring)

def UnitOn {α : Type} (s : Finset α) (f : α → ℂ) := ∀ x ∈ s, ‖f x‖ ≤ 1

def term (Q : Form) (k : ZMod L) (X : ℕ) (f : Vec I → ℂ) (x : Vec I) (y : ModVec J L) :=
  if x ∈ block I X then f x * phase Q k (reduce L x) y else 0

def pairWeight (Q : Form) (k : ZMod L) (X T : ℕ) (f : Vec I → ℂ) (x z : Vec I) :=
  ‖∑ y : ModVec J L, (smooth X T y:ℂ) * (term Q k X f x y * conj (term Q k X f z y))‖

lemma pairWeight_le (Q : Form) (k : ZMod L) (T : ℕ) {f : Vec I → ℂ}
    (hf : UnitOn (block I X) f) (x z : Vec I) :
    pairWeight Q k X T f x z ≤
      if z ∈ block I X then ‖corr Q k X T (x-z) (reduce L z)‖ else 0 := by
  by_cases hz : z ∈ block I X
  swap
  · simp [pairWeight,term,hz]
  rw [ite_eq_left hz]
  by_cases hx : x ∈ block I X
  swap
  · simp [pairWeight,term,hx]
  have he : pairWeight Q k X T f x z =
      ‖f x * conj (f z) * corr Q k X T (x-z) (reduce L z)‖ := by
    unfold pairWeight corr
    rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro y _
    simp only [term,hx,hz,↓reduceIte,diffPhase,reduce_sub,add_sub_cancel,map_mul]
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((mul_le_of_le_one_left (norm_nonneg _) (hf _ hx)).trans (hf _ hz))

lemma pair_sum (p : Period X T L) (Q : Form) (k : ZMod L) {f : Vec I → ℂ}
    (hf : UnitOn (block I X) f) (r s : Vec I) :
    ∑ z ∈ cube X, pairWeight Q k X T f (z+r) (z+s) ≤
      pairCost * (X:ℝ)^28 * score k (Q.mixed (r-s)) X T := by
  apply le_trans _ (corr_bound p Q k (r-s))
  apply (sum_le_sum (s := cube X) (fun z _ ↦ pairWeight_le Q k T hf (z+r) (z+s))).trans
  simp only [add_sub_add_left_eq_sub]
  rw [← sum_filter]
  let a := (cube X).filter (fun z : Vec I ↦ z+s ∈ block I X)
  have hi : Set.InjOn (fun z ↦ z+s) a := fun _ _ _ _ ↦ add_right_cancel
  have ha : a.image (fun z ↦ z+s) ⊆ block I X := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hz).2
  have hb := sum_le_sum_of_subset_of_nonneg (f := fun x ↦ ‖corr Q k X T (r-s) (reduce L x)‖)
    ha (fun _ _ _ ↦ norm_nonneg _)
  rw [sum_image hi] at hb
  exact hb

end TruthMines.GenericCubics
