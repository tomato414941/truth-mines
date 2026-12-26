module

public import TruthMines.Results.ProjectiveChordalCompression.SupportWitness
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-! Nonlinear obstructions with a diameter pair, including the extra determinant
constraint in odd dimension. The even case does not require singularity. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression

open scoped MatrixOrder CStarAlgebra Classical

noncomputable def oddDet {k : ℕ} (e : ℕ) (A : Square k) : Fin e → ℝ :=
  fun _ => if Odd k then A.det else 0

private theorem oddDet_neg {k : ℕ} (e : ℕ) (A : Square k) : oddDet e (-A) = -oddDet e A := by
  funext j
  by_cases h : Odd k
  · simp [oddDet,h,Matrix.det_neg,h.neg_one_pow]
  · simp [oddDet,h]

private theorem oddDet_cont {k : ℕ} (e : ℕ) : Continuous (@oddDet k e) := by
  by_cases h : Odd k
  · exact continuous_pi (fun _ => by simp only [oddDet,h,ite_true]; fun_prop)
  · exact continuous_pi (fun _ => by simp only [oddDet,ite_eq_right h]; exact continuous_const)

private theorem collision_parameter {k m : ℕ} [NeZero k] (e : ℕ)
    (hc : k * (k+1)/2 = m+1+e+1) (f : Lines k → Coord m)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    ∃ A : Square k, A ≠ 0 ∧ IsSelfAdjoint A ∧ columnMass A⁺ = columnMass A⁻ ∧
      columnImage (fun u => f (lineOf u)) A⁺ = columnImage (fun u => f (lineOf u)) A⁻ ∧
      (0<e → Odd k → A.det = 0) := by
  have hnon : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul (by simpa using hf)
  let g := fun u : UnitVector k => f (lineOf u)
  have hg : Continuous g := hnon.continuous.comp lineOf_continuous
  obtain ⟨A,hA,hs,hW,hD⟩ := equal_statistics (J := Option (Fin m)) (L := Fin e)
    (by simpa [Fintype.card_option] using hc) (weightedStatistics g) (weightedStatistics_continuous hg)
    (oddDet e) (oddDet_cont e) (fun T _ => oddDet_neg e T)
  refine ⟨A,hA,hs,congrFun hW none,?_,?_⟩
  · ext j; exact congrFun hW (some j)
  · intro he ho
    simpa [oddDet,ho] using congrFun hD (⟨0,he⟩ : Fin e)

theorem first_nonlinear_witness {k : ℕ} (hk : 3 ≤ k) (f : Lines k → Coord (compressedDim k))
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    ∃ x y, dist x y ^ 2 = 2 ∧ dist (f x) (f y)^2 ≤ 2*optimalSquaredFactor k := by
  have : NeZero k := ⟨by omega⟩
  have hb : 6 ≤ k*(k+1)/2 := by
    have h := Nat.mul_le_mul hk (show 4 ≤ k+1 by omega)
    omega
  obtain ⟨A,hA,hs,hM,hI,_⟩ := collision_parameter 0 (by unfold compressedDim; omega) f hf
  obtain ⟨x,y,hd,hm⟩ := support_witness f hf A hA hs hM hI (support_rank_budget A)
  refine ⟨x,y,hd,?_⟩
  unfold optimalSquaredFactor
  have h1 : 0 < k/2 := by omega
  have h2 : 0 < (k+1)/2 := by omega
  convert hm using 1
  field_simp

theorem second_nonlinear_witness {k : ℕ} (hk : 3 ≤ k) (f : Lines k → Coord (compressedDim k - 1))
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) :
    ∃ x y, dist x y ^ 2 = 2 ∧ dist (f x) (f y)^2 ≤ 2*secondSquaredFactor k := by
  have : NeZero k := ⟨by omega⟩
  have hb : 6 ≤ k*(k+1)/2 := by
    have h := Nat.mul_le_mul hk (show 4 ≤ k+1 by omega)
    omega
  obtain ⟨A,hA,hs,hM,hI,hdet⟩ := collision_parameter 1 (by unfold compressedDim; omega) f hf
  have hr : Module.finrank ℝ (columnSpan A⁺) + Module.finrank ℝ (columnSpan A⁻) ≤ 2*(k/2) := by
    rcases Nat.even_or_odd k with h|h
    · obtain ⟨b,hb⟩ := h
      have := support_rank_budget A
      omega
    · have := singular_support_rank_budget A hs (hdet (by decide) h)
      obtain ⟨b,hb⟩ := h
      omega
  obtain ⟨x,y,hd,hm⟩ := support_witness f hf A hA hs hM hI hr
  refine ⟨x,y,hd,?_⟩
  have h1 : 0 < k/2 := by omega
  have h2 : (2*(k/2)+1)/2 = k/2 := by omega
  have h3 : 2*(k/2)/2 = k/2 := by omega
  rw [h2,h3] at hm
  unfold secondSquaredFactor
  push_cast at hm
  convert hm using 1
  field_simp

end TruthMines.Results.ProjectiveChordalCompression
