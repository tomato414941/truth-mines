module

public import Mathlib.FieldTheory.ChevalleyWarning
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset

/-!
# A binary block-defect dimension bound

In a binary linear solution space in which every nonzero solution is
deficient (weight one or two) in at least two blocks, the dimension is
at most twice the number of blocks minus two.
-/

public section

namespace TruthMines.ErdosGyarfasPowerTwoCycles

open MvPolynomial
open scoped BigOperators

abbrev BinaryCube (d : ℕ) := Fin d → ZMod 2

private noncomputable def linearPolynomial {d : ℕ} (L : BinaryCube d →ₗ[ZMod 2] ZMod 2) :
    MvPolynomial (Fin d) (ZMod 2) :=
  ∑ i, C (L (Pi.single i 1)) * X i

private theorem eval_linearPolynomial {d : ℕ} (L : BinaryCube d →ₗ[ZMod 2] ZMod 2) (v : BinaryCube d) :
    eval v (linearPolynomial L) = L v := by
  classical
  have hv : (∑ i : Fin d, v i • Pi.single i (1 : ZMod 2)) = v := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hv, map_sum]
  simp [linearPolynomial, map_smul, mul_comm]

private theorem linearPolynomial_degree {d : ℕ} (L : BinaryCube d →ₗ[ZMod 2] ZMod 2) :
    (linearPolynomial L).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

private noncomputable def defectPolynomial {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : I → BinaryCube d →ₗ[ZMod 2] ZMod 2) : MvPolynomial (Fin d) (ZMod 2) :=
  (∑ i, linearPolynomial (L i)) +
    ∑ s ∈ (Finset.univ : Finset I).powersetCard 2, ∏ i ∈ s, linearPolynomial (L i)

private theorem defectPolynomial_degree {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : I → BinaryCube d →ₗ[ZMod 2] ZMod 2) : (defectPolynomial L).totalDegree ≤ 2 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply totalDegree_finsetSum_le
    intro i _
    exact (linearPolynomial_degree (L i)).trans (by decide)
  · apply totalDegree_finsetSum_le
    intro s hs
    apply (totalDegree_finsetProd s _).trans
    have hcard := (Finset.mem_powersetCard.mp hs).2
    calc
      _ ≤ ∑ _i ∈ s, (1 : ℕ) := Finset.sum_le_sum fun i _ => linearPolynomial_degree (L i)
      _ = 2 := by simp [hcard]

/-- The number of nonzero incidences selected in one linear block. -/
def binaryBlockWeight {d : ℕ} {I : Type*} [Fintype I]
    (L : I → BinaryCube d →ₗ[ZMod 2] ZMod 2) (v : BinaryCube d) : ℕ :=
  (Finset.univ.filter fun i => L i v = 1).card

private theorem eval_defectPolynomial {d : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (L : I → BinaryCube d →ₗ[ZMod 2] ZMod 2) (v : BinaryCube d) :
    eval v (defectPolynomial L) =
      (binaryBlockWeight L v : ZMod 2) + ((binaryBlockWeight L v).choose 2 : ZMod 2) := by
  classical
  let T : Finset I := Finset.univ.filter fun i => L i v = 1
  have ht : ∀ i, L i v = if i ∈ T then 1 else 0 := by
    have hb : ∀ x : ZMod 2, x = if x = 1 then 1 else 0 := by decide
    intro i
    simpa [T] using hb (L i v)
  have hp (s : Finset I) : (∏ i ∈ s, L i v) = if s ⊆ T then 1 else 0 := by
    by_cases h : s ⊆ T
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i hi => by rw [ht, ite_eq_left (h hi)]
    · rw [ite_eq_right h]
      obtain ⟨i, hi, hnot⟩ := Finset.not_subset.mp h
      exact Finset.prod_eq_zero hi (by rw [ht, ite_eq_right hnot])
  have hfilter :
      ((Finset.univ : Finset I).powersetCard 2).filter (fun s => s ⊆ T) = T.powersetCard 2 := by
    ext s
    simp [Finset.mem_powersetCard]
    tauto
  rw [defectPolynomial, (eval v).map_add, eval_sum, eval_sum]
  simp only [eval_linearPolynomial, eval_prod, hp]
  conv_lhs =>
    arg 1
    rw [show (∑ i, L i v) = ∑ i : I, if i ∈ T then (1 : ZMod 2) else 0 by
      exact Finset.sum_congr rfl fun i _ => ht i]
  rw [Finset.sum_boole, Finset.sum_boole, hfilter, Finset.card_powersetCard]
  simp [binaryBlockWeight, T]

/-- If every nonzero response in a binary cube has weight one or two
in at least two different linear blocks, there are at most two variables
per block after omitting one block. This uses the exact field cardinality
two and the total-degree form of Chevalley–Warning. -/
theorem binary_dimension_le_of_two_deficient_blocks {d : ℕ} {B : Type*}
    [Fintype B] [Nonempty B] {I : B → Type*} [∀ b, Fintype (I b)]
    (L : ∀ b, I b → BinaryCube d →ₗ[ZMod 2] ZMod 2)
    (h : ∀ v ≠ 0, ∃ a b, a ≠ b ∧
      (binaryBlockWeight (L a) v = 1 ∨ binaryBlockWeight (L a) v = 2) ∧
      (binaryBlockWeight (L b) v = 1 ∨ binaryBlockWeight (L b) v = 2)) :
    d ≤ 2 * (Fintype.card B - 1) := by
  classical
  let b₀ : B := Classical.arbitrary B
  let A : Finset B := Finset.univ.erase b₀
  let f b := defectPolynomial (L b)
  have hf (b : B) (v : BinaryCube d)
      (hv : binaryBlockWeight (L b) v = 1 ∨ binaryBlockWeight (L b) v = 2) :
      eval v (f b) ≠ 0 := by
    change eval v (defectPolynomial (L b)) ≠ 0
    rw [eval_defectPolynomial]
    rcases hv with hv | hv <;> rw [hv] <;> decide
  have hnz (v : BinaryCube d) (hv : v ≠ 0) : ∃ b ∈ A, eval v (f b) ≠ 0 := by
    obtain ⟨a, b, hab, ha, hb⟩ := h v hv
    by_cases he : a = b₀
    · exact ⟨b, by simpa [A, he] using hab.symm, hf b v hb⟩
    · exact ⟨a, by simp [A, he], hf a v ha⟩
  have hz (b : B) : eval (0 : BinaryCube d) (f b) = 0 := by
    change eval (0 : BinaryCube d) (defectPolynomial (L b)) = 0
    rw [eval_defectPolynomial]
    simp [binaryBlockWeight]
  by_contra! hl
  have hdeg : (∑ b ∈ A, (f b).totalDegree) < Fintype.card (Fin d) := by
    rw [Fintype.card_fin]
    have hsum : (∑ b ∈ A, (f b).totalDegree) ≤ 2 * A.card := by
      simpa [Nat.mul_comm] using
        (Finset.sum_le_sum (s := A) fun b _ => defectPolynomial_degree (L b))
    exact hsum.trans_lt (by simpa [A] using hl)
  have hcw := char_dvd_card_solutions_of_sum_lt (K := ZMod 2) 2 hdeg
  let S := {v : BinaryCube d // ∀ b ∈ A, eval v (f b) = 0}
  have hSub (v : S) : v.1 = 0 := by
    by_contra he
    obtain ⟨b, hb, hbn⟩ := hnz v.1 he
    exact hbn (v.2 b hb)
  let : Unique S :=
    ⟨⟨⟨0, fun b _ => hz b⟩⟩, fun v => Subtype.ext (hSub v)⟩
  have hcard (F : Fintype S) : @Fintype.card S F = 1 := by
    let : Fintype S := F
    exact Fintype.card_unique
  rw [hcard _] at hcw
  omega

end TruthMines.ErdosGyarfasPowerTwoCycles
