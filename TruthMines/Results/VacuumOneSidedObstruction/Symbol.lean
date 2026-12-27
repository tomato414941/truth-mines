module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement.Clock
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp

/-! # The principal symbol imposed by variation of one scalar jet -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

def contract (v w : Vec) := ∑ i, v i * w i

theorem contract_axis (i : I) (w : Vec) : contract (axis i) w = w i := by
  simp [contract,axis,Pi.single_apply]

theorem contract_rate {f g : ℝ → Vec} {v w : Vec} {s : ℝ} (hf : HasDerivAt f v s)
    (hg : HasDerivAt g w s) :
    HasDerivAt (fun a => contract (f a) (g a)) (contract v (g s) + contract (f s) w) s := by
  have proj {u : ℝ → Vec} {z : Vec} (i : I) (h : HasDerivAt u z s) :
      HasDerivAt (fun a => u a i) (z i) s :=
    (ContinuousLinearMap.proj i : Vec →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s h
  unfold contract
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (proj i hf).fun_mul (proj i hg)

theorem contract_smul (v w : Vec) (a : ℝ) : contract v (a • w) = a * contract v w := by
  simp only [contract,Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {m : ℕ}

theorem power_smooth (m : ℕ) : ContDiff ℝ ∞ (power m) := by
  unfold power
  fun_prop

theorem sym_power (v : Vec) : sym m (power m v) = power m v := by
  have he : euclid m (power m v) ∈ symmetric m :=
    Submodule.subset_span (mem_range_self v)
  change (euclid m).symm ((symmetric m).starProjection (euclid m (power m v))) = _
  rw [Submodule.starProjection_eq_self_iff.mpr he, ContinuousLinearEquiv.symm_apply_apply]

theorem sym_mem (T : ArrayR m) : sym m T ∈ Submodule.span ℝ (range (power m)) := by
  have hh : (symmetric m).map (euclid m).symm.toLinearEquiv.toLinearMap ≤
      Submodule.span ℝ (range (power m)) := by
    apply (Submodule.map_span_le _ _ _).mpr
    rintro _ ⟨v,rfl⟩
    change (euclid m).symm (euclid m (power m v)) ∈ _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact Submodule.subset_span (mem_range_self v)
  exact hh (Submodule.mem_map.mpr ⟨_,(symmetric m).starProjection_apply_mem (euclid m T),rfl⟩)

/-- On the realizable fiber, the contraction of the highest derivative
with the same covector that generates the perturbation must vanish. -/
structure Symbol (S : Set (ArrayR m)) (F : ArrayR m → Vec) : Prop where
  diff : Differentiable ℝ F
  stable : ∀ T ∈ S, ∀ (v : Vec) (a : ℝ), T + a • power m v ∈ S
  future : ∀ T ∈ S, causal (F T)
  zero : ∀ T ∈ S, ∀ v, contract v (fderiv ℝ F T (power m v)) = 0

variable {S : Set (ArrayR m)} {F : ArrayR m → Vec}

theorem Symbol.constant (h : Symbol S F) {T : ArrayR m} (ht : T ∈ S) (v : Vec) (a : ℝ) :
    contract v (F (T + a • power m v)) = contract v (F T) := by
  let u := fun t : ℝ => T + t • power m v
  let f := fun t => contract v (F (u t))
  have hd (t : ℝ) : HasDerivAt f 0 t := by
    have hu : HasDerivAt u (power m v) t := by
      simpa [u] using ((hasDerivAt_id' t).smul_const (power m v)).const_add T
    have he := (h.diff (u t)).hasFDerivAt.comp_hasDerivAt t hu
    have hw := h.zero (u t) (h.stable _ ht v t) v
    have hz : contract 0 (F (u t)) = 0 := by simp [contract]
    have hv := contract_rate (hasDerivAt_const t v) he
    rw [hw,Function.comp_apply,hz,zero_add] at hv
    exact hv
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
  simpa [f,u] using hc a 0

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
