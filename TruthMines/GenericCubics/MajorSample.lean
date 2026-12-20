module

public import TruthMines.GenericCubics.Weights
public import TruthMines.GenericCubics.MajorLine

/-! Average over fixed coordinate lines and use discrepancy on one input. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (wave interval card_interval)

variable {L X M R : ℕ} {f : W → ℤ → ℂ} {δ : ℝ}

lemma update_sum (F : Vec W → ℂ) (X : ℕ) (i : W) :
    (X:ℂ) * ∑ p ∈ block W X, F p =
    ∑ p ∈ block W X, ∑ x ∈ interval X, F (Function.update p i x) := by
  let swap (z : Vec W × ℤ) := (Function.update z.1 i z.2,z.1 i)
  have he (z) : swap (swap z) = z := by simp [swap]
  have hs (z) (hz : z ∈ block W X ×ˢ interval X) : swap z ∈ block W X ×ˢ interval X := by
    obtain ⟨hp,hx⟩ := mem_product.mp hz
    refine mem_product.mpr ⟨mem_block.mpr ?_,mem_block.mp hp i⟩
    intro j
    by_cases hj : j = i
    · simpa [swap,hj]
    simpa only [swap,Function.update_of_ne hj] using mem_block.mp hp j
  calc
    _ = ∑ p ∈ block W X ×ˢ interval X, F p.1 := by
      rw [sum_product]
      simp only [sum_const,nsmul_eq_mul,card_interval,mul_sum]
    _ = ∑ p ∈ block W X ×ˢ interval X, F (swap p).1 :=
      sum_nbij' swap swap hs hs (fun z _ ↦ he z) (fun z _ ↦ he z)
        (fun z _ ↦ by rw [he])
    _ = _ := sum_product _ _ _

lemma weight_update (f : W → ℤ → ℂ) (p : Vec W) (i : W) (x : ℤ) :
    weight f (Function.update p i x) =
    (∏ j ∈ univ.erase i, f j (p j)) * f i x := by
  rw [weight,← prod_erase_mul _ _ (mem_univ i),Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (mem_erase.mp hj).1]

variable [NeZero L]

lemma known_sample (p : Period X (M*X^2) L) (Q : Form)
    {k : ZMod L} (hk : Known k R R) (hδ : 0 ≤ δ)
    (hf : Inputs X f) (hi : ∃ i, Cancels X (f i) δ) :
    ‖sample Q k X f‖ ≤ lineCost Q R * δ * (X:ℝ)^28 := by
  obtain ⟨i,hc⟩ := hi
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < X by exact_mod_cast p.x)
  rw [← Complex.norm_natCast X,← norm_mul,sample,update_sum _ _ i,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _v ∈ block W X, lineCost Q R * δ * X := by
      apply sum_le_sum
      intro v hv
      simp only [weight_update,mul_assoc,← mul_sum]
      rw [norm_mul,← mul_assoc (lineCost Q R) δ]
      have he : ‖∏ j ∈ univ.erase i, f j (v j)‖ ≤ 1 := by
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
          (fun j _ ↦ hf j _ (mem_block.mp hv j))
      exact (mul_le_of_le_one_left (norm_nonneg _) he).trans (hc.known hδ p Q hk hv i)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_block,Nat.cast_pow,show Fintype.card W = 28 by rfl]
      ring

end TruthMines.GenericCubics
