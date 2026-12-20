module

public import TruthMines.GenericCubics.Tail
public import TruthMines.GenericCubics.MajorSample

/-! Uniform smallness of the entire sampled Fourier mass with a single progression-uniform input. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

variable {Q : Form} {X M L B N : ℕ} {f : W → ℤ → ℂ} {ε δ : ℝ}

def frontCost (Q : Form) (R : ℕ) := (R:ℝ) * lineCost Q R

lemma front_bound [NeZero L] (p : Period X (M*X^2) L) (Q : Form) (B : ℕ) (hN : 0 < N)
    (hδ : 0 ≤ δ) (hf : Inputs X f) (hi : ∃ i, Cancels X (f i) δ) :
    ∑ k ∈ layer B X N L, ‖sample Q k X f‖ ≤
    frontCost Q (budget M B * N^87) * δ * (X:ℝ)^28 := by
  let R := budget M B * N^87
  have hh : #(layer B X N L) ≤ R :=
    exceptional_count p hN (fun _ hk ↦ mem_layer.mp hk)
  calc
    _ ≤ ∑ _ ∈ layer B X N L, lineCost Q R * δ * (X:ℝ)^28 :=
      sum_le_sum fun k hk ↦ known_sample p Q (exceptional_known p hN (mem_layer.mp hk)) hδ hf hi
    _ ≤ (R:ℝ) * (lineCost Q R * δ * (X:ℝ)^28) := by
      rw [sum_const,nsmul_eq_mul]
      have := lineCost_nn Q R
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    _ = _ := by unfold frontCost R; ring

lemma sample_mass (hQ : Q.Generic) (hM : 0 < M) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X L : ℕ} [NeZero L], Period X (M*X^2) L →
      ∀ {f : W → ℤ → ℂ}, Inputs X f → (∃ i, Cancels X (f i) δ) →
        ∑ k : ZMod L, ‖sample Q k X f‖ ≤ ε * (X:ℝ)^28 := by
  obtain ⟨C,hC⟩ := hQ.full
  let B := cutoff Q M
  let D := minorCost Q C
  have hb : 0 < B := (show 0 < 8*Q.op+1 by positivity).trans_le (cutoff_ge Q hM).1
  have hd : 0 ≤ D := minorCost_nn _ _
  have ht : 0 ≤ tailCost M B D := by unfold tailCost; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (tailCost M B D / (ε/2))
  have hn : 0 < N := by exact_mod_cast (show 0 ≤ tailCost M B D / (ε/2) by positivity).trans_lt hN
  have hn' : tailCost M B D / (N:ℝ) ≤ ε/2 := by
    exact (div_le_iff₀' (by positivity)).mpr ((div_lt_iff₀ (by positivity)).mp hN).le
  let R := budget M B * N^87
  let F := frontCost Q R
  let δ := (ε/2)/(F+1)
  have hc : 0 ≤ F := mul_nonneg (Nat.cast_nonneg _) (lineCost_nn _ _)
  have hδ : 0 < δ := by unfold δ; positivity
  have he' : F*δ ≤ ε/2 := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans
    unfold δ
    rw [mul_div_cancel₀ _ (by positivity)]
  refine ⟨δ,hδ,?_⟩
  intro X L _ p f hf hi
  apply (sum_layers p hn hb hd (by positivity : 0 ≤ (X:ℝ)^28)
    (fun k ↦ ‖sample Q k X f‖) (fun _ ↦ norm_nonneg _)
    (fun _ ht k hk ↦ hC.decay_product k p ht hk hf)).trans
  apply (add_le_add_left (front_bound p Q B hn hδ.le hf hi) _).trans
  rw [mul_div_right_comm (tailCost M B D),← add_mul]
  exact mul_le_mul_of_nonneg_right ((add_le_add he' hn').trans
    (le_of_eq (by ring))) (by positivity)

end TruthMines.GenericCubics
