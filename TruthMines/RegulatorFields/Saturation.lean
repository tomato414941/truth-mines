module

public import TruthMines.RegulatorFields.Cosets
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Algebraic characters and rational saturation

The lattice decides membership of a character in a parameter field.
Its rational span decides algebraicity over the same field.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Parameters

open IntermediateField Core.NumberTheory.Transcendence.FieldDerivation

variable {k K V : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  [AddCommGroup V] [Module ℚ V] {Λ : Submodule ℤ V} {W : Submodule ℚ K}
  (C : Parameters k Λ W) {s : Set V} {U : Submodule ℚ K}

lemma clear_weights {v : V} (hv : v ∈ Submodule.span ℚ s) :
    ∃ n : ℕ, 0 < n ∧ n • v ∈ Submodule.span ℤ s := by
  induction hv using Submodule.span_induction with
  | mem v hv => exact ⟨1,one_pos,by rw [one_smul]; exact Submodule.subset_span hv⟩
  | zero => exact ⟨1,one_pos,by rw [one_smul]; exact Submodule.zero_mem _⟩
  | add v w _ _ ih jh =>
    obtain ⟨m,hm,hv⟩ := ih
    obtain ⟨n,hn,hw⟩ := jh
    refine ⟨m*n,mul_pos hm hn,?_⟩
    rw [smul_add, mul_smul m n w, mul_comm, mul_smul]
    exact Submodule.add_mem _ (nsmul_mem hv n) (nsmul_mem hw m)
  | smul a v _ ih =>
    obtain ⟨m,hm,hv⟩ := ih
    refine ⟨m*a.den,mul_pos hm a.den_pos,?_⟩
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ a.den, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul, smul_comm]
    exact Submodule.smul_mem _ _ hv

theorem eta_algebraic (hL : Submodule.span ℤ s ≤ Λ) (hU : U ≤ W)
    {v : V} (hv : v ∈ Λ) :
    IsAlgebraic (C.field (Submodule.span ℤ s) U) (C.η v) ↔ v ∈ Submodule.span ℚ s := by
  constructor
  · intro h
    let T := Submodule.span ℚ s
    by_contra hn
    obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ
      (mt (Submodule.Quotient.mk_eq_zero T).mp hn)
    let t := (Algebra.linearMap ℚ K).comp (l.comp T.mkQ)
    have ht : t v = 1 := by
      rw [show t v = algebraMap ℚ K (l (Submodule.Quotient.mk v)) from rfl, hl, map_one]
    obtain ⟨D,h₁,h₂⟩ := C.vary t 0
    have hz : D (C.η v) = 0 := by
      apply deriv_zero_of_isAlgebraic_adjoin h
      rintro _ (⟨w,hw,rfl⟩ | ⟨x,hx,rfl⟩)
      · have he : Submodule.span ℤ s ≤ T.restrictScalars ℤ :=
          Submodule.span_le.mpr fun _ h => Submodule.subset_span h
        have hw' : T.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero T).mpr (he hw)
        rw [h₁ _ (hL hw)]
        simp only [t, LinearMap.comp_apply, hw', map_zero, mul_zero]
      · exact h₂ _ (hU hx)
    rw [h₁ _ hv, ht, mul_one] at hz
    exact C.ne v hv hz
  · intro h
    obtain ⟨n,hn,hm⟩ := clear_weights h
    apply IsAlgebraic.of_pow hn
    have he : C.η v ^ n = C.η (n • v) := by
      simpa only [natCast_zsmul, zpow_natCast] using (C.zsmul hv n).symm
    rw [he]
    exact isAlgebraic_algebraMap (A := K) (⟨_, C.eta_mem hm⟩ : C.field (Submodule.span ℤ s) U)

end TruthMines.RegulatorFields.Parameters
