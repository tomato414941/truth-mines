module

public import TruthMines.ZetaMultiplicity.SubfieldDensity
public import TruthMines.ZetaMultiplicity.TorusReflection
import TruthMines.ZetaMultiplicity.QuadraticKernel

/-!
# Multiplicity one for a quadratic subfield

A nonsingular solution over the ground field of the trace equation
can be scaled to determinant one. In degree at least three, the
subfield subgroup instead has order smaller than the size of the
field of definition.
-/

@[expose] public noncomputable section

open Matrix
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity.Split

variable {F k : Type} [Field F] [Fintype F] [CharP F 2]
    [Field k] [Fintype k] [CharP k 2] [Algebra k F]

theorem quadratic_case (h : Module.finrank k F ≤ 2) : Reflected (subfieldGroup k F) := by
  intro g
  have hd : g.val 0 0 * g.val 1 1 ≠ g.val 0 1 * g.val 1 0 := by
    have hg := g.prop
    rw [det_fin_two] at hg
    exact sub_ne_zero.mp (by rw [hg]; exact one_ne_zero)
  obtain ⟨x,y,z,w,he,hn⟩ := QuadraticKernel.nonsingular h hd
  let m := !![x,z;y,w]
  have hm : m.det ≠ 0 := by
    simpa [m,det_fin_two,mul_comm z y] using sub_ne_zero.mpr hn
  obtain ⟨c,v,hv⟩ := scale_to_sl hm
  let i := SpecialLinearGroup.map (n := Fin 2) (algebraMap k F)
  refine ⟨i v,⟨v,rfl⟩,(tr_zero _).mp ?_⟩
  simp only [tr, i, SpecialLinearGroup.coe_mul, SpecialLinearGroup.map_apply_coe,
    hv, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  simp [m]
  linear_combination (algebraMap k F c) * he

theorem subfield_cases (k F : Type) [Field k] [Fintype k] [CharP k 2]
    [Field F] [Fintype F] [CharP F 2] [Algebra k F] :
    Nat.card (subfieldGroup k F) < Fintype.card F ∨ Reflected (subfieldGroup k F) := by
  rcases le_or_gt (Module.finrank k F) 2 with h|h
  · exact Or.inr (quadratic_case h)
  · exact Or.inl (subfield_small k F h)

end TruthMines.ZetaMultiplicity.Split
