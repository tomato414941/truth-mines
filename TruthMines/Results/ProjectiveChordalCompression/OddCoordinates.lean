module

public import TruthMines.Results.ProjectiveChordalCompression.OddZero
import Mathlib.Tactic

/-! The finite-dimensional odd zero theorem with intrinsically indexed domain
and range, as used for unordered pairs of matrix indices. -/

@[expose] public section
namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

theorem coordinate_odd_zero {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (hc : Fintype.card I = Fintype.card J + 1) (F : (I → ℝ) → (J → ℝ))
    (hf : Continuous F) (ho : ∀ x, F (-x) = -F x) : ∃ x, x ≠ 0 ∧ F x = 0 := by
  classical
  let n := Fintype.card J
  have : NeZero n := ⟨Fintype.card_ne_zero⟩
  let e : I ≃ Fin (n+1) := Fintype.equivFinOfCardEq hc
  let d : J ≃ Fin n := Fintype.equivFin J
  let a : (Fin (n+1) → ℝ) → (I → ℝ) := fun x i => x (e i)
  let b : (J → ℝ) → (Fin n → ℝ) := fun y j => y (d.symm j)
  have ha : Continuous a := continuous_pi (fun i => continuous_apply (e i))
  have hb : Continuous b := continuous_pi (fun j => continuous_apply (d.symm j))
  obtain ⟨x,hx,hz⟩ := cube_odd_zero n (fun x => b (F (a x)))
    ((hb.comp (hf.comp ha)).continuousOn) (by
      intro x _
      change b (F (-(a x))) = -b (F (a x))
      rw [ho]
      rfl)
  refine ⟨a x,?_,?_⟩
  · intro hx0
    have hzero : x = 0 := by
      ext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun hx0 j
    simp [hzero] at hx
  · ext j
    simpa only [b,Equiv.symm_apply_apply,Pi.zero_apply] using congrFun hz (d j)

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
