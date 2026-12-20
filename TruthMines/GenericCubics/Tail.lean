module

public import TruthMines.GenericCubics.Exceptions

/-! Summability of the exceptional layers by telescoping reciprocal scales. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {M B L X t N : ℕ} {D Y : ℝ} [NeZero L]

def layer (B X t : ℕ) (L : ℕ) [NeZero L] : Finset (ZMod L) :=
  univ.filter (Exceptional B X (t^2))

@[simp] lemma mem_layer {k : ZMod L} : k ∈ layer B X t L ↔ Exceptional B X (t^2) k :=
  mem_filter.trans (and_iff_right (mem_univ _))

def tailCost (M B : ℕ) (D : ℝ) := (budget M B:ℝ) * 2^88 * D

lemma reciprocal_step {x : ℝ} (hx : 1 ≤ x) : 1/x^3 ≤ 2*(1/x-1/(x+1)) := by
  have hp : 0 < x := by linarith
  field_simp
  nlinarith

lemma next_layer (p : Period X (M*X^2) L) (ht : 0 < t) (hd : 0 ≤ D) (hy : 0 ≤ Y)
    (F : ZMod L → ℝ)
    (h : ∀ k, ¬ Exceptional B X (t^2) k → F k * (t:ℝ)^90 ≤ D*Y) :
    (∑ k ∈ layer B X (t+1) L \ layer B X t L, F k) ≤
      tailCost M B D * Y * (1/(t:ℝ) - 1/((t:ℝ)+1)) := by
  let s := layer B X (t+1) L \ layer B X t L
  have hh : #s ≤ budget M B * (t+1)^87 :=
    exceptional_count p (Nat.succ_pos t) (fun _ hk ↦ mem_layer.mp (mem_sdiff.mp hk).1)
  have hc : (#s:ℝ) ≤ (budget M B:ℝ) * (2*(t:ℝ))^87 := by
    exact_mod_cast hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : t+1 ≤ 2*t) _))
  calc
    _ ≤ ∑ _ ∈ s, D*Y/(t:ℝ)^90 := by
      exact sum_le_sum fun k hk ↦ (le_div_iff₀ (by positivity)).mpr
        (h k (fun e ↦ (mem_sdiff.mp hk).2 (mem_layer.mpr e)))
    _ ≤ (budget M B:ℝ) * (2*(t:ℝ))^87 * (D*Y/(t:ℝ)^90) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (budget M B:ℝ) * 2^87 * D * Y / (t:ℝ)^3 := by field_simp
    _ ≤ _ := by
      have hh : 1 ≤ (t:ℝ) := by exact_mod_cast ht
      have he := reciprocal_step hh
      apply le_trans _ (le_of_eq (show
        (budget M B:ℝ)*2^87*D*Y * (2*(1/(t:ℝ)-1/((t:ℝ)+1))) =
        tailCost M B D * Y * (1/(t:ℝ)-1/((t:ℝ)+1)) by unfold tailCost; ring))
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left he (by positivity)

lemma sdiff_cap {α : Type} [DecidableEq α] (s t : Finset α) :
    s \ (s ∩ t) = s \ t := by
  ext i
  simp only [mem_sdiff,mem_inter]
  exact ⟨fun h ↦ ⟨h.1,fun ht ↦ h.2 ⟨h.1,ht⟩⟩,fun h ↦ ⟨h.1,fun h' ↦ h.2 h'.2⟩⟩

lemma sum_layers (p : Period X (M*X^2) L) (hN : 0 < N) (hB : 0 < B)
    (hd : 0 ≤ D) (hy : 0 ≤ Y) (F : ZMod L → ℝ) (hf : ∀ k, 0 ≤ F k)
    (h : ∀ t : ℕ, 0 < t → ∀ k, ¬Exceptional B X (t^2) k → F k * (t:ℝ)^90 ≤ D*Y) :
    ∑ k, F k ≤ ∑ k ∈ layer B X N L, F k + tailCost M B D * Y / (N:ℝ) := by
  have hh (t) (ht : N ≤ t) :
      ∑ k ∈ layer B X t L, F k + tailCost M B D * Y / (t:ℝ) ≤
      ∑ k ∈ layer B X N L, F k + tailCost M B D * Y / (N:ℝ) := by
    induction t, ht using Nat.le_induction with
    | base => exact le_rfl
    | succ t ht ih =>
      have hp := hN.trans_le ht
      have hd' := next_layer p hp hd hy F (h t hp) (B := B)
      have hs := sum_le_sum_of_subset_of_nonneg (f := F)
        (inter_subset_right (s₁ := layer B X (t+1) L) (s₂ := layer B X t L))
        (fun k _ _ ↦ hf k)
      have he := sum_sdiff (f := F)
        (inter_subset_left (s₁ := layer B X (t+1) L) (s₂ := layer B X t L))
      rw [sdiff_cap] at he
      rw [← he,Nat.cast_succ]
      rw [mul_sub,← div_eq_mul_one_div,← div_eq_mul_one_div] at hd'
      linarith only [hd',hs,ih]
  let n := N + X^2 + 1
  have hn : N ≤ n := by unfold n; omega
  have he : layer B X n L = univ := by
    apply eq_univ_of_forall
    intro k
    rw [mem_layer]
    apply Or.inl
    exact (show X^2 < n by unfold n; omega).trans_le
      ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
        ((Nat.le_self_pow (by decide : 29 ≠ 0) (n^2)).trans (Nat.le_mul_of_pos_left _ hB)))
  have hb := hh n hn
  rw [he] at hb
  exact (le_add_of_nonneg_right (by unfold tailCost; positivity)).trans hb

end TruthMines.GenericCubics
