module

public import TruthMines.GenericCubics.Differencing

/-! Pass between product weights on all variables and bounded weights on the two blocks. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (interval card_interval wave)

variable {α : Type} [Fintype α] {L X : ℕ}

def weight (f : α → ℤ → ℂ) (p : Vec α) := ∏ i, f i (p i)

def Inputs {α : Type} (X : ℕ) (f : α → ℤ → ℂ) := ∀ i, UnitOn (interval X) (f i)

lemma Inputs.unit [DecidableEq α] {f : α → ℤ → ℂ} (h : Inputs X f) :
    UnitOn (block α X) (weight f) := by
  intro p hp
  rw [weight,norm_prod]
  exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ h i _ (mem_block.mp hp i))

lemma join_sum (F : Vec W → ℂ) (X : ℕ) :
    ∑ p ∈ block W X, F p = ∑ y ∈ block J X, ∑ x ∈ block I X, F (joinVec x y) := by
  rw [sum_comm,← sum_product']
  symm
  refine sum_nbij' (fun p ↦ joinVec p.1 p.2)
    (fun p ↦ (fun i ↦ p (.inl i),fun j ↦ p (.inr j))) ?_ ?_ (fun _ _ ↦ rfl) ?_
    (fun _ _ ↦ rfl)
  · intro p hp
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    apply mem_block.mpr
    intro i
    cases i with
    | inl i => exact mem_block.mp hx i
    | inr j => exact mem_block.mp hy j
  · intro p hp
    exact mem_product.mpr ⟨mem_block.mpr (fun i ↦ mem_block.mp hp (.inl i)),
      mem_block.mpr (fun j ↦ mem_block.mp hp (.inr j))⟩
  intro p _
  funext i; cases i <;> rfl

variable [NeZero L]

def sample (Q : Form) (k : ZMod L) (X : ℕ) (f : W → ℤ → ℂ) :=
  ∑ p ∈ block W X, weight f p * wave k (Q.eval p)

lemma sample_raw (Q : Form) (k : ZMod L) (X : ℕ) (f : W → ℤ → ℂ) :
    sample Q k X f = raw Q k X (weight (fun i ↦ f (.inl i))) (weight (fun j ↦ f (.inr j))) := by
  rw [sample,join_sum,raw]
  apply sum_congr rfl
  intro y _
  rw [row,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [phase_reduce,weight,Fintype.prod_sum_type]
  simp only [weight,joinVec,Sum.elim_inl,Sum.elim_inr]
  ring

lemma Full.decay_product {Q : Form} {C M t : ℕ} (hQ : Full Q C) (k : ZMod L)
    (p : Period X (M*X^2) L) (ht : 0 < t)
    (hk : ¬Exceptional (cutoff Q M) X (t^2) k)
    {f : W → ℤ → ℂ} (hf : Inputs X f) :
    ‖sample Q k X f‖ * (t:ℝ)^90 ≤ minorCost Q C * (X:ℝ)^28 := by
  rw [sample_raw,show 90=2*45 by decide,pow_mul,← Nat.cast_pow]
  exact hQ.decay k p (pow_pos ht _) hk
    (Inputs.unit (fun i ↦ hf (.inl i))) (Inputs.unit (fun j ↦ hf (.inr j)))

end TruthMines.GenericCubics
