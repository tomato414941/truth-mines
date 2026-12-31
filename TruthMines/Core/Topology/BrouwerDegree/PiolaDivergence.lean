/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Piola Identity, Divergence Theorem, and Ball/Box Divergence Surjectivity

This module provides the PDE and calculus infrastructure for Heinz's analytic proof of Brouwer
degree invariance (Fonseca–Gangbo Ch. 1; Deimling Ch. 1; Outerelo–Ruiz Ch. IV §1):

1. `divergence`: the divergence `∑ i, ∂_i v_i(x)` of a vector field on `EuclideanSpace ℝ (Fin n)`.
2. `integral_divergence_eq_zero`: for any compactly supported `C¹` vector field `v`,
   `∫ x, divergence v x = 0`, derived directly from Mathlib's box divergence theorem
   `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`.
3. `piola_adjugate_divergence_eq_zero` and `piola_identity`: for `f ∈ C²` and `v ∈ C¹`,
   `divergence (cofactorVector f v) x = divergence v (f x) * (fderiv ℝ f x).det`, proved from
   `Matrix.mul_adjugate`, `Matrix.adjugate_apply`, and `ContDiffAt.isSymmSndFDerivAt`.
4. `exists_divergence_eq_on_box` and `exists_divergence_eq_on_ball`: on any open box or open ball,
   every smooth compactly supported scalar function `φ` with `∫ φ = 0` is the divergence of a
   smooth compactly supported vector field `v` supported in the same box or ball.
-/

set_option autoImplicit false

open Bornology MeasureTheory Metric Set
open scoped Classical _root_.Topology

@[expose] public section

namespace TruthMines.Core.Topology.BrouwerDegree

/-- The divergence `∑ i, (Df(x) e_i)_i` of a vector field on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def divergence {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ v x (EuclideanSpace.single i 1)) i

/-- The Jacobian matrix `J(x)_{i,j} = ∂_j f_i(x)` of `f` at `x`. -/
noncomputable def jacobianMatrix {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (fderiv ℝ f x (EuclideanSpace.single j 1)) i

/-- The Piola cofactor vector field `x ↦ adj(Df(x)) · v(f(x))`. -/
noncomputable def cofactorVector {n : ℕ}
    (f v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j => ∑ i : Fin n, (jacobianMatrix f x).adjugate j i * v (f x) i)

lemma divergence_add {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun z => u z + v z) x = divergence u x + divergence v x := by
  simp only [divergence, fderiv_fun_add hu hv, FunLike.coe_add, Pi.add_apply,
    PiLp.add_apply, Finset.sum_add_distrib]

lemma divergence_smul {n : ℕ} (c : ℝ)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ v x) :
    divergence (fun z => c • v z) x = c * divergence v x := by
  simp only [divergence, fderiv_fun_const_smul hv, FunLike.coe_smul, Pi.smul_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]

lemma divergence_zero {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    divergence (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
  simp [divergence]

lemma divergence_eq_sum_fderiv_coord {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hv : DifferentiableAt ℝ v x) :
    divergence v x = ∑ i : Fin n, fderiv ℝ (fun z => v z i) x (EuclideanSpace.single i 1) := by
  apply Finset.sum_congr rfl
  intro i _
  have hcomp : HasFDerivAt (fun z => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v z))
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp (fderiv ℝ v x)) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp x hv.hasFDerivAt
  change ((fderiv ℝ v x) (EuclideanSpace.single i 1)) i =
    (fderiv ℝ (fun z => (EuclideanSpace.proj i) (v z)) x) (EuclideanSpace.single i 1)
  rw [hcomp.fderiv]
  rfl

lemma divergence_congr_of_eventuallyEq {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (h : u =ᶠ[𝓝 x] v) :
    divergence u x = divergence v x := by
  simp only [divergence, h.fderiv_eq]

lemma jacobianMatrix_det {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    (jacobianMatrix f x).det = (fderiv ℝ f x).det := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have heq : jacobianMatrix f x =
      LinearMap.toMatrix b b ((fderiv ℝ f x : EuclideanSpace ℝ (Fin n) →L[ℝ] _) :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) := by
    ext i j
    simp [jacobianMatrix, LinearMap.toMatrix_apply, b, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr]
  rw [heq]
  exact LinearMap.det_toMatrix b _

/-- **Divergence Theorem for Compactly Supported `C¹` Vector Fields**:
If `v : ℝⁿ → ℝⁿ` is `C¹` with compact support, then `∫ x, divergence v x = 0`.
Derived from Mathlib's `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`. -/
theorem integral_divergence_eq_zero {n : ℕ}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hv_diff : ContDiff ℝ 1 v) (hv_supp : HasCompactSupport v) :
    ∫ x, divergence v x = 0 := by
  cases n with
  | zero =>
    simp [divergence]
  | succ m =>
    let e : EuclideanSpace ℝ (Fin (m + 1)) ≃L[ℝ] (Fin (m + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (m + 1)) ℝ
    have he_symm_mp : MeasurePreserving e.symm volume volume :=
      PiLp.volume_preserving_toLp (Fin (m + 1))
    let w : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun x => e (v (e.symm x))
    obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R > 0, tsupport v ⊆ Metric.ball 0 R := by
      obtain ⟨R₀, hR₀⟩ := hv_supp.isBounded.subset_closedBall 0
      refine ⟨max R₀ 0 + 1, by positivity, hR₀.trans (Metric.closedBall_subset_ball ?_)⟩
      linarith [le_max_left R₀ 0]
    let a : Fin (m + 1) → ℝ := fun _ => -(R + 1)
    let b : Fin (m + 1) → ℝ := fun _ => R + 1
    have hle : a ≤ b := fun _ => by dsimp [a, b]; linarith
    have hw_zero_of_coord : ∀ x : Fin (m + 1) → ℝ, (∃ i, R + 1 ≤ |x i|) → w x = 0 := by
      intro x ⟨i, hi⟩
      have hnorm : R + 1 ≤ ‖e.symm x‖ := by
        calc R + 1 ≤ |x i| := hi
          _ = ‖(e.symm x) i‖ := by simp [e, Real.norm_eq_abs]
          _ ≤ ‖e.symm x‖ := PiLp.norm_apply_le (e.symm x) i
      have hnot : e.symm x ∉ tsupport v := fun hmem => by
        have hlt : ‖e.symm x‖ < R := by simpa [mem_ball, dist_eq_norm] using hR_sub hmem
        linarith
      have hv0 : v (e.symm x) = 0 := image_eq_zero_of_notMem_tsupport hnot
      simp [w, hv0]
    have hdiv_eq : ∀ x : Fin (m + 1) → ℝ,
        divergence v (e.symm x) = ∑ i : Fin (m + 1), (fderiv ℝ w x (Pi.single i 1)) i := by
      intro x
      have hv_at : DifferentiableAt ℝ v (e.symm x) := hv_diff.differentiable one_ne_zero _
      have hw_fderiv : HasFDerivAt w ((e.toContinuousLinearMap.comp (fderiv ℝ v (e.symm x))).comp
          e.symm.toContinuousLinearMap) x :=
        e.hasFDerivAt.comp x (hv_at.hasFDerivAt.comp x e.symm.hasFDerivAt)
      rw [hw_fderiv.fderiv, divergence]
      apply Finset.sum_congr rfl
      intro i _
      have hsingle : e.symm (Pi.single i 1) = EuclideanSpace.single i 1 := by
        ext j
        simp [e, EuclideanSpace.single]
      simp [ContinuousLinearMap.comp_apply, hsingle, e]
    have hdiv_zero_compl : ∀ x ∉ Icc a b,
        ∑ i : Fin (m + 1), (fderiv ℝ w x (Pi.single i 1)) i = 0 := by
      intro x hx
      rw [← hdiv_eq x]
      have hnot_tsupp : e.symm x ∉ tsupport v := by
        intro hmem
        have hlt : ‖e.symm x‖ < R := by simpa [mem_ball, dist_eq_norm] using hR_sub hmem
        apply hx
        refine ⟨fun i => ?_, fun i => ?_⟩
        · have hle_i : |x i| ≤ ‖e.symm x‖ := by
            simpa [e, Real.norm_eq_abs] using PiLp.norm_apply_le (e.symm x) i
          have := (abs_le.mp (hle_i.trans hlt.le)).1
          dsimp [a]; linarith
        · have hle_i : |x i| ≤ ‖e.symm x‖ := by
            simpa [e, Real.norm_eq_abs] using PiLp.norm_apply_le (e.symm x) i
          have := (abs_le.mp (hle_i.trans hlt.le)).2
          dsimp [b]; linarith
      have hv_ev0 : v =ᶠ[𝓝 (e.symm x)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
      rw [divergence_congr_of_eventuallyEq hv_ev0, divergence_zero]
    have hpull : ∫ z, divergence v z = ∫ x, divergence v (e.symm x) := by
      rw [← he_symm_mp.integral_comp e.symm.toHomeomorph.measurableEmbedding]
    rw [hpull]
    simp_rw [hdiv_eq]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hdiv_zero_compl]
    have hw_cont : ContDiff ℝ 1 w :=
      e.contDiff.comp (hv_diff.comp e.symm.contDiff)
    have hdiv_cont : Continuous (fun x => ∑ i : Fin (m + 1), (fderiv ℝ w x (Pi.single i 1)) i) := by
      refine continuous_finsetSum _ fun i _ => ?_
      have h1 : Continuous (fderiv ℝ w) := hw_cont.continuous_fderiv one_ne_zero
      have h2 : Continuous (fun x => fderiv ℝ w x (Pi.single i 1)) :=
        (ContinuousLinearMap.apply ℝ (Fin (m + 1) → ℝ) (Pi.single i 1)).continuous.comp h1
      exact (continuous_apply i).comp h2
    have hbox := integral_divergence_of_hasFDerivAt_off_countable a b hle w (fderiv ℝ w)
      ∅ countable_empty hw_cont.continuous.continuousOn
      (fun x _ => (hw_cont.differentiable one_ne_zero x).hasFDerivAt)
      (hdiv_cont.continuousOn.integrableOn_compact isCompact_Icc)
    rw [hbox]
    apply Finset.sum_eq_zero
    intro i _
    have hfront : ∀ x, w (i.insertNth (b i) x) i = 0 := fun x => by
      have h0 : w (i.insertNth (b i) x) = 0 := hw_zero_of_coord _ ⟨i, by
        simp [b, abs_of_pos (by linarith : (0 : ℝ) < R + 1)]⟩
      simp [h0]
    have hback : ∀ x, w (i.insertNth (a i) x) i = 0 := fun x => by
      have h0 : w (i.insertNth (a i) x) = 0 := hw_zero_of_coord _ ⟨i, by
        rw [Fin.insertNth_apply_same]
        dsimp [a]
        rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < R + 1)]⟩
      simp [h0]
    simp [hfront, hback]

/-! ### Piola Identity -/

/-- Product rule for `HasFDerivAt` on a finite product of scalar functions. -/
private lemma hasFDerivAt_finset_prod {ι E : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {g : ι → E → ℝ} {g' : ι → E →L[ℝ] ℝ} {x : E}
    (hg : ∀ i ∈ s, HasFDerivAt (g i) (g' i) x) :
    HasFDerivAt (fun z => ∏ i ∈ s, g i z)
      (∑ i ∈ s, (∏ j ∈ s.erase i, g j x) • g' i) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasFDerivAt_const (1 : ℝ) x
  | insert a s ha ih =>
    have hga : HasFDerivAt (g a) (g' a) x := hg a (Finset.mem_insert_self a s)
    have hgs := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hmul := hga.fun_mul hgs
    have hfun : (fun z => ∏ i ∈ insert a s, g i z) = fun z => g a z * ∏ i ∈ s, g i z := by
      ext z; exact Finset.prod_insert ha
    rw [hfun]
    convert hmul using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.smul_sum, add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ a := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert (by simp [ha]), smul_smul]

/-- Explicit Leibniz expansion of the `(j, i)` entry of `A.adjugate`. -/
private lemma adjugate_apply_eq_sum_filter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A.adjugate j i =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
        (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, A r (σ r) := by
  rw [Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply']
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun r => A.updateRow i (Pi.single j 1) r (σ r))
    (Finset.mem_univ i)]
  rw [Matrix.updateRow_self]
  by_cases h : σ i = j
  · simp only [h, ↓reduceIte, Pi.single_eq_same, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    exact congr_fun (Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)) _
  · simp only [h, ↓reduceIte, Pi.single_eq_of_ne h, zero_mul, mul_zero]

/-- Derivative of a Jacobian matrix entry `(jacobianMatrix f · r k)` at `x` for `f ∈ C²`. -/
private lemma hasFDerivAt_jacobianMatrix_entry {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (r k : Fin n) :
    HasFDerivAt (fun z => jacobianMatrix f z r k)
      (((EuclideanSpace.proj r).comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single k 1))).comp
        (fderiv ℝ (fderiv ℝ f) x)) x := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  exact (((EuclideanSpace.proj r).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single k 1))).hasFDerivAt).comp
    x hf'.hasFDerivAt

/-- **Column-Divergence-Free Piola Identity**: For any `f ∈ C²` at `x` and every `i : Fin n`,
`∑ j, ∂_j (adj(Df(x))_{j,i}) = 0`. -/
theorem piola_adjugate_divergence_eq_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    ∑ j : Fin n,
      fderiv ℝ (fun z => (jacobianMatrix f z).adjugate j i) x (EuclideanSpace.single j 1) = 0 := by
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun z => (jacobianMatrix f z).adjugate j i) x (EuclideanSpace.single j 1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) *
                (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single (σ s) 1)) s := by
    intro j
    have hfun : (fun z => (jacobianMatrix f z).adjugate j i) =
        fun z => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jacobianMatrix f z r (σ r) := by
      ext z; exact adjugate_apply_eq_sum_filter (jacobianMatrix f z) i j
    rw [hfun]
    have hfd : HasFDerivAt
        (fun z => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jacobianMatrix f z r (σ r))
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) •
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) •
                (((EuclideanSpace.proj s).comp
                  (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n))
                    (EuclideanSpace.single (σ s) 1))).comp
                  (fderiv ℝ (fderiv ℝ f) x))) x := by
      apply HasFDerivAt.fun_sum
      intro σ _
      exact (hasFDerivAt_finset_prod (Finset.univ.erase i)
        (fun r _ => hasFDerivAt_jacobianMatrix_entry hf r (σ r))).const_mul _
    rw [hfd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rfl
  simp_rw [hterm]
  have hcollapse :
      ∑ j : Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) *
                (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)
                  (EuclideanSpace.single (σ s) 1)) s =
      ∑ σ : Equiv.Perm (Fin n),
        ∑ s ∈ Finset.univ.erase i,
          (Equiv.Perm.sign σ : ℝ) *
            (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) *
              (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single (σ i) 1)
                (EuclideanSpace.single (σ s) 1)) s := by
    have h1 : ∀ j : Fin n,
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ s ∈ Finset.univ.erase i,
              (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) *
                (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1)
                  (EuclideanSpace.single (σ s) 1)) s =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          ∑ s ∈ Finset.univ.erase i,
            (Equiv.Perm.sign σ : ℝ) *
              (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) *
                (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single (σ i) 1)
                  (EuclideanSpace.single (σ s) 1)) s := by
      intro j
      apply Finset.sum_congr rfl
      intro σ hσ
      have hσi : σ i = j := (Finset.mem_filter.mp hσ).2
      rw [hσi, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    simp_rw [h1]
    exact Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin n) => σ i)
      (fun _ _ => Finset.mem_univ _) _
  rw [hcollapse, Finset.sum_comm]
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  apply Finset.sum_eq_zero
  intro s hs
  have hsi : s ≠ i := Finset.ne_of_mem_erase hs
  let T : Equiv.Perm (Fin n) → ℝ := fun σ =>
    (Equiv.Perm.sign σ : ℝ) *
      (∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r)) *
        (fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single (σ i) 1)
          (EuclideanSpace.single (σ s) 1)) s
  change ∑ σ : Equiv.Perm (Fin n), T σ = 0
  let sw : Equiv.Perm (Fin n) := Equiv.swap i s
  have hT_swap : ∀ σ : Equiv.Perm (Fin n), T (σ * sw) = - T σ := by
    intro σ
    dsimp only [T]
    have hsign : (Equiv.Perm.sign (σ * sw) : ℝ) = -(Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hsi.symm]
      push_cast
      ring
    have hprod : ∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r ((σ * sw) r) =
        ∏ r ∈ (Finset.univ.erase i).erase s, jacobianMatrix f x r (σ r) := by
      apply Finset.prod_congr rfl
      intro r hr
      have hrs : r ≠ s := Finset.ne_of_mem_erase hr
      have hri : r ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)
      simp [Equiv.Perm.mul_apply, sw, Equiv.swap_apply_of_ne_of_ne hri hrs]
    have hi_val : (σ * sw) i = σ s := by simp [Equiv.Perm.mul_apply, sw]
    have hs_val : (σ * sw) s = σ i := by simp [Equiv.Perm.mul_apply, sw]
    have hderiv_eq :
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single ((σ * sw) i) 1)
          (EuclideanSpace.single ((σ * sw) s) 1) =
        fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single (σ i) 1)
          (EuclideanSpace.single (σ s) 1) := by
      rw [hi_val, hs_val]
      exact hsymm (EuclideanSpace.single (σ s) 1) (EuclideanSpace.single (σ i) 1)
    rw [hsign, hprod, hderiv_eq]
    ring
  have hsum_eq : ∑ σ : Equiv.Perm (Fin n), T (σ * sw) = ∑ σ : Equiv.Perm (Fin n), T σ :=
    Fintype.sum_equiv (Equiv.mulRight sw) _ _ (fun _ => rfl)
  have hneg : ∑ σ : Equiv.Perm (Fin n), T σ = -(∑ σ : Equiv.Perm (Fin n), T σ) := by
    calc ∑ σ : Equiv.Perm (Fin n), T σ
        = ∑ σ : Equiv.Perm (Fin n), T (σ * sw) := hsum_eq.symm
      _ = ∑ σ : Equiv.Perm (Fin n), - T σ := Finset.sum_congr rfl (fun σ _ => hT_swap σ)
      _ = -(∑ σ : Equiv.Perm (Fin n), T σ) := Finset.sum_neg_distrib (f := T)
  linarith

/-- **Piola Identity** (Fonseca–Gangbo Lemma 1.15; Deimling Ch. 1; Outerelo–Ruiz Ch. IV):
If `f` is `C²` at `x` and `v` is `C¹` at `f x`, then
`divergence (cofactorVector f v) x = divergence v (f x) * (fderiv ℝ f x).det`. -/
theorem piola_identity {n : ℕ}
    {f v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hv : ContDiffAt ℝ 1 v (f x)) :
    divergence (cofactorVector f v) x = divergence v (f x) * (fderiv ℝ f x).det := by
  have hf_diff : DifferentiableAt ℝ f x := hf.differentiableAt two_ne_zero
  have hv_diff : DifferentiableAt ℝ v (f x) := hv.differentiableAt one_ne_zero
  have hadj_diff : ∀ j i : Fin n,
      DifferentiableAt ℝ (fun z => (jacobianMatrix f z).adjugate j i) x := by
    intro j i
    have hfun : (fun z => (jacobianMatrix f z).adjugate j i) =
        fun z => ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j),
          (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, jacobianMatrix f z r (σ r) := by
      ext z; exact adjugate_apply_eq_sum_filter (jacobianMatrix f z) i j
    rw [hfun]
    exact (HasFDerivAt.fun_sum fun σ _ =>
      (hasFDerivAt_finset_prod (Finset.univ.erase i)
        (fun r _ => hasFDerivAt_jacobianMatrix_entry hf r (σ r))).const_mul _).differentiableAt
  have hvf_diff : ∀ i : Fin n, DifferentiableAt ℝ (fun z => v (f z) i) x := by
    intro i
    exact ((EuclideanSpace.proj i).differentiableAt.comp (f x) hv_diff).comp x hf_diff
  have hcof_diff : DifferentiableAt ℝ (cofactorVector f v) x := by
    have heq : cofactorVector f v = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        fun z j => ∑ i : Fin n, (jacobianMatrix f z).adjugate j i * v (f z) i := rfl
    rw [heq]
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.differentiableAt.comp x ?_
    exact differentiableAt_pi.mpr fun j =>
      DifferentiableAt.fun_sum fun i _ => (hadj_diff j i).mul (hvf_diff i)
  rw [divergence_eq_sum_fderiv_coord hcof_diff]
  have hcoord : ∀ j : Fin n,
      fderiv ℝ (fun z => cofactorVector f v z j) x (EuclideanSpace.single j 1) =
        ∑ i : Fin n,
          (fderiv ℝ (fun z => (jacobianMatrix f z).adjugate j i) x (EuclideanSpace.single j 1) *
              v (f x) i +
            (jacobianMatrix f x).adjugate j i *
              ((fderiv ℝ v (f x) (fderiv ℝ f x (EuclideanSpace.single j 1))) i)) := by
    intro j
    have hfun : (fun z => cofactorVector f v z j) =
        fun z => ∑ i : Fin n, (jacobianMatrix f z).adjugate j i * v (f z) i := rfl
    rw [hfun]
    have hterm_fd : ∀ i : Fin n,
        HasFDerivAt (fun z => (jacobianMatrix f z).adjugate j i * v (f z) i)
          (((jacobianMatrix f x).adjugate j i) •
              ((EuclideanSpace.proj i).comp ((fderiv ℝ v (f x)).comp (fderiv ℝ f x))) +
            (v (f x) i) • fderiv ℝ (fun z => (jacobianMatrix f z).adjugate j i) x) x := by
      intro i
      have hvf_fd : HasFDerivAt (fun z => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (v (f z)))
          ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).comp
            ((fderiv ℝ v (f x)).comp (fderiv ℝ f x))) x :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt.comp (f x)
          hv_diff.hasFDerivAt).comp x hf_diff.hasFDerivAt
      exact (hadj_diff j i).hasFDerivAt.fun_mul hvf_fd
    have hsum_fd := HasFDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => hterm_fd i)
    rw [hsum_fd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (jacobianMatrix f x).adjugate j i *
        ((fderiv ℝ v (f x)) ((fderiv ℝ f x) (EuclideanSpace.single j 1))) i +
      v (f x) i * (fderiv ℝ (fun z => (jacobianMatrix f z).adjugate j i) x) (EuclideanSpace.single j 1) = _
    ring
  simp_rw [hcoord, Finset.sum_add_distrib]
  have hpartA :
      ∑ j : Fin n, ∑ i : Fin n,
        fderiv ℝ (fun z => (jacobianMatrix f z).adjugate j i) x (EuclideanSpace.single j 1) *
          v (f x) i = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [← Finset.sum_mul, piola_adjugate_divergence_eq_zero hf i, zero_mul]
  rw [hpartA, zero_add]
  have hexpand : ∀ j : Fin n,
      fderiv ℝ f x (EuclideanSpace.single j 1) =
        ∑ k : Fin n, jacobianMatrix f x k j • EuclideanSpace.single k 1 := by
    intro j
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (fderiv ℝ f x (EuclideanSpace.single j 1))
    rw [← h]
    apply Finset.sum_congr rfl
    intro k _
    simp [jacobianMatrix, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  have hpartB : ∀ j i : Fin n,
      (jacobianMatrix f x).adjugate j i *
        (fderiv ℝ v (f x) (fderiv ℝ f x (EuclideanSpace.single j 1))) i =
      ∑ k : Fin n, (fderiv ℝ v (f x) (EuclideanSpace.single k 1)) i *
        (jacobianMatrix f x k j * (jacobianMatrix f x).adjugate j i) := by
    intro j i
    rw [hexpand j]
    change (jacobianMatrix f x).adjugate j i *
        (EuclideanSpace.proj i) ((fderiv ℝ v (f x))
          (∑ k : Fin n, jacobianMatrix f x k j • EuclideanSpace.single k 1)) = _
    rw [map_sum, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, map_smul, smul_eq_mul]
    change (jacobianMatrix f x).adjugate j i *
        (jacobianMatrix f x k j * ((fderiv ℝ v (f x)) (EuclideanSpace.single k 1)) i) = _
    ring
  simp_rw [hpartB]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin n,
      ∑ j : Fin n, ∑ k : Fin n,
        (fderiv ℝ v (f x) (EuclideanSpace.single k 1)) i *
          (jacobianMatrix f x k j * (jacobianMatrix f x).adjugate j i) =
      (fderiv ℝ v (f x) (EuclideanSpace.single i 1)) i * (jacobianMatrix f x).det := by
    intro i
    rw [Finset.sum_comm]
    have hmul : ∀ k : Fin n,
        ∑ j : Fin n, (fderiv ℝ v (f x) (EuclideanSpace.single k 1)) i *
          (jacobianMatrix f x k j * (jacobianMatrix f x).adjugate j i) =
        (fderiv ℝ v (f x) (EuclideanSpace.single k 1)) i *
          if k = i then (jacobianMatrix f x).det else 0 := by
      intro k
      rw [← Finset.mul_sum]
      have hentry : ∑ j : Fin n, jacobianMatrix f x k j * (jacobianMatrix f x).adjugate j i =
          (jacobianMatrix f x * (jacobianMatrix f x).adjugate) k i := rfl
      rw [hentry, Matrix.mul_adjugate]
      simp [Matrix.one_apply]
    simp_rw [hmul]
    simp
  simp_rw [hinner, ← Finset.sum_mul, jacobianMatrix_det, divergence]

end TruthMines.Core.Topology.BrouwerDegree
