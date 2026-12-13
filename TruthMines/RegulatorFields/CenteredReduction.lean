module

public import TruthMines.RegulatorFields.Reduction
public import TruthMines.RegulatorFields.LocalNorm

/-!
# Reduction of normalized determinants

Extend the centered specialization from logarithms to their rational
span over the field of algebraic constants. In particular any matrix
of these linear forms specializing to the identity has based determinant.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Transcendence.PadicLogarithms Matrix

variable {p : ℕ} [Fact p.Prime]

lemma log_reduction (ν : ℂ_[p] →ₗ[ℚ] ℚ) :
    ∃ r : Reduction (cpAlg p) ℂ_[p], ∀ x ∈ Submodule.span ℚ (logs p),
      ∃ z : r.B, z.val = x ∧ r.eval z = (ν x : ℂ_[p]) := by
  let w := (Algebra.linearMap ℚ ℂ_[p]).comp ν
  obtain ⟨φ,hφ⟩ := Specialization.assembled p (cpAlg p)
    (fun x => mem_algebraicClosure_iff.mp x.property) (AddMonoidHom.id _) w.toAddMonoidHom
    (fun x hx => by change x = 0 at hx; rw [hx, map_zero])
  let B := logRing p (cpAlg p)
  refine ⟨⟨algebraicClosure.algebraicClosure_eq_bot _ _, B, φ⟩, fun x hx => ?_⟩
  change ∃ z : B, B.val z = x ∧ φ z = _
  rw [← eq_ratCast (algebraMap ℚ ℂ_[p])]
  change ∃ z : B, B.val z = x ∧ φ z = w x
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨⟨x,Algebra.subset_adjoin hx⟩,rfl,hφ x hx⟩
  | zero => exact ⟨0,map_zero _,by rw [map_zero,map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,hu,hu'⟩ := hx
    obtain ⟨v,hv,hv'⟩ := hy
    exact ⟨u+v,by rw [map_add,hu,hv],by rw [map_add,hu',hv',map_add]⟩
  | smul a x _ hx =>
    obtain ⟨u,hu,hu'⟩ := hx
    exact ⟨a • u,by rw [map_rat_smul,hu],by rw [map_rat_smul,hu',map_rat_smul]⟩

lemma centered_reduction (ν : ℂ_[p] →ₗ[ℚ] ℚ) :
    ∃ r : Reduction (cpAlg p) ℂ_[p], ∀ {I : Type} [Fintype I] [DecidableEq I]
      (M : Matrix I I ℂ_[p]), (∀ i j, M i j ∈ Submodule.span ℚ (logs p)) →
        M.map ν = 1 → r.Based M.det := by
  obtain ⟨r,hr⟩ := log_reduction ν
  refine ⟨r, ?_⟩
  intro I _ _ M hm he
  refine r.determinant fun i j => ?_
  obtain ⟨z,hz,hz'⟩ := hr _ (hm i j)
  refine ⟨z,hz,hz'.trans ?_⟩
  have hc := congrArg (fun A => A i j) (congrArg (algebraMap ℚ ℂ_[p]).mapMatrix he)
  rw [map_one] at hc
  exact hc

end TruthMines.RegulatorFields
