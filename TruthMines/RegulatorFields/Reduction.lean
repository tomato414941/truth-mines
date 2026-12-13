module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Specialization of ratios

A specialization sending determinants to one gives the same normalization
on their Laurent monomials. This determines any algebraic constant that
appears when integrating a vanishing logarithmic derivative.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open IntermediateField Matrix

structure Reduction (k K : Type) [Field k] [Field K] [Algebra k K] where
  closed : algebraicClosure k K = ⊥
  B : Subalgebra k K
  eval : B →ₐ[k] K

namespace Reduction

variable {k K : Type} [Field k] [Field K] [Algebra k K] (r : Reduction k K)

/-- Ratios of elements that both specialize to one. -/
def Based (x : K) : Prop :=
  ∃ y z : r.B, r.eval y = 1 ∧ r.eval z = 1 ∧ x * (z : K) = y

lemma one : r.Based 1 := ⟨1,1,map_one _,map_one _,one_mul _⟩

lemma determinant {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I K}
    (h : ∀ i j, ∃ z : r.B, z.val = M i j ∧ r.eval z = (1 : Matrix I I K) i j) :
    r.Based M.det := by
  choose z hz he using h
  let N := Matrix.of z
  have hn : r.B.val.toRingHom.mapMatrix N = M := Matrix.ext hz
  have hs : r.eval.toRingHom.mapMatrix N = 1 := Matrix.ext he
  refine ⟨N.det, 1, ?_, map_one _, ?_⟩
  · change r.eval.toRingHom N.det = 1
    rw [RingHom.map_det, hs, det_one]
  · change M.det * 1 = r.B.val.toRingHom N.det
    rw [mul_one, RingHom.map_det, hn]

variable {r} {x y : K}

lemma Based.ne_zero (hx : r.Based x) : x ≠ 0 := by
  obtain ⟨u,v,hu,-,he⟩ := hx
  rintro rfl
  rw [zero_mul] at he
  have hz : u = 0 := Subtype.ext he.symm
  rw [hz, map_zero] at hu
  exact zero_ne_one hu

lemma Based.mul (hx : r.Based x) (hy : r.Based y) : r.Based (x*y) := by
  obtain ⟨a,b,ha,hb,hx⟩ := hx
  obtain ⟨c,d,hc,hd,hy⟩ := hy
  exact ⟨a*c,b*d,by rw [map_mul,ha,hc,one_mul], by rw [map_mul,hb,hd,one_mul],
    (mul_mul_mul_comm _ _ _ _).trans (congrArg₂ (· * ·) hx hy)⟩

lemma Based.inv (hx : r.Based x) : r.Based x⁻¹ := by
  have hn := hx.ne_zero
  obtain ⟨a,b,ha,hb,he⟩ := hx
  exact ⟨b,a,hb,ha,by rw [← he, inv_mul_cancel_left₀ hn]⟩

lemma Based.eq_one (hx : r.Based x) (ha : IsAlgebraic k x) : x = 1 := by
  have hxk := (mem_algebraicClosure_iff (F := k) (E := K)).mpr ha
  rw [r.closed] at hxk
  obtain ⟨a,rfl⟩ := mem_bot.mp hxk
  obtain ⟨u,v,hu,hv,he⟩ := hx
  have h : algebraMap k r.B a * v = u := Subtype.ext he
  rw [← h,map_mul,r.eval.commutes,hv,mul_one] at hu
  exact hu

end Reduction
end TruthMines.RegulatorFields
