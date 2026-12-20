module

public import TruthMines.GenericCubics.Inversion
public import TruthMines.SevenQuadratics.Balanced

/-! Replace indicators by their density in each coordinate. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (interval ind avg bal UniformAP ind_norm avg_norm bal_norm residue_bal)

variable {X : ℕ} {A : Finset ℤ} {Q : Form} {n : ℤ} {δ E : ℝ}

lemma indicators (Q : Form) (hA : A ⊆ interval X) (n : ℤ) :
    weighted Q X (fun _ ↦ ind A) n = (reps Q A n : ℂ) := by
  have he (p : Vec W) : weight (fun _ ↦ ind A) p = if p ∈ box A then 1 else 0 := by
    simp [weight,ind,prod_boole,box,Fintype.mem_piFinset]
  have hs : box (ι := W) A ⊆ block W X :=
    fun p hp ↦ mem_block.mpr fun i ↦ hA (Fintype.mem_piFinset.mp hp i)
  simp only [weighted,he,sum_boole,reps]
  congr 2
  ext p
  simp only [mem_filter]
  exact ⟨fun h ↦ ⟨h.2,h.1.2⟩,fun h ↦ ⟨⟨hs h.1,h.2⟩,h.1⟩⟩

lemma constants (Q : Form) (X : ℕ) (A : Finset ℤ) (n : ℤ) :
    weighted Q X (fun _ ↦ avg A X) n =
      (((A.card : ℝ)/X)^28 * reps Q (interval X) n : ℝ) := by
  simp only [weighted,weight,avg,prod_const,card_univ,show Fintype.card W = 28 by rfl,
    sum_const,nsmul_eq_mul,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,reps,block]
  ring

def varying (A : Finset ℤ) (X : ℕ) (s : Finset W) (i : W) :=
  if i ∈ s then ind A else avg A X

lemma change_one (s : Finset W) (i : W) (hi : i ∉ s) (Q : Form) (X : ℕ)
    (A : Finset ℤ) (n : ℤ) :
    weighted Q X (varying A X (insert i s)) n - weighted Q X (varying A X s) n =
    weighted Q X (fun j ↦ if j = i then bal A X else varying A X s j) n := by
  unfold weighted
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  have hx : (∏ j ∈ univ.erase i, varying A X (insert i s) j (p j)) =
      (∏ j ∈ univ.erase i, varying A X s j (p j)) :=
    prod_congr rfl fun j hj ↦ by simp [varying,(mem_erase.mp hj).1]
  have hy : (∏ j ∈ univ.erase i,
      (if j = i then bal A X else varying A X s j) (p j)) =
      (∏ j ∈ univ.erase i, varying A X s j (p j)) :=
    prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]
  simp only [weight,← mul_prod_erase univ _ (mem_univ i),hx,hy,ite_true,bal]
  simp [varying,hi,sub_mul]

lemma telescope_weights [NeZero X] (hA : A ⊆ interval X) (hu : UniformAP A X (δ/2))
    (h : ∀ {f : W → ℤ → ℂ}, Inputs X f → (∃ i, Cancels X (f i) δ) →
      ‖weighted Q X f n‖ ≤ E) (s : Finset W) :
    dist (weighted Q X (varying A X s) n) (weighted Q X (fun _ ↦ avg A X) n) ≤ (#s:ℝ) * E := by
  induction s using Finset.induction_on with
  | empty =>
    have he : varying A X ∅ = fun _ ↦ avg A X := by funext i; simp [varying]
    simp [he]
  | insert i s hi ih =>
    apply (dist_triangle _ (weighted Q X (varying A X s) n) _).trans
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ E]
    apply add_le_add _ ih
    rw [dist_eq_norm,change_one s i hi]
    apply h
    · intro j x _
      dsimp [varying]
      split_ifs
      · exact bal_norm hA _
      · exact ind_norm _ _
      · exact avg_norm hA _
    · refine ⟨i,?_⟩
      simp only [ite_true]
      exact fun _ _ _ _ ↦ residue_bal hu _ _

end TruthMines.GenericCubics
