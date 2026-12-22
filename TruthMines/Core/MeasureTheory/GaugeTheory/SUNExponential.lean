/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import TruthMines.Core.LinearAlgebra.Unitary
public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNHaar

/-!
# The special-unitary matrix exponential

A traceless Hermitian matrix generates a one-parameter group in the
existing `SUN N` model. These are the determinant and exponential
constructions already used by the Wilson weak-coupling comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open Finset Matrix
open scoped BigOperators Matrix

/-- Determinant of the unitary exponential, before imposing the
tracelessness condition for special unitarity. -/
theorem det_unitaryExp_eq_exp_trace {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (t : ℝ) :
    (TruthMines.Core.unitaryExp B t).det = Complex.exp ((t : ℂ) * Complex.I * B.trace) := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hBH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU_mem : U ∈ Matrix.unitaryGroup (Fin N) ℂ := hBH.eigenvectorUnitary.2
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU_mem
  let lam : Fin N → ℂ := Complex.ofReal ∘ hBH.eigenvalues
  have hB_spec : B = U * Matrix.diagonal lam * Uᴴ := by
    have hs := hBH.spectral_theorem
    simpa [U, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hs
  let g : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s =>
    U * Matrix.diagonal (fun k => Complex.exp ((s : ℂ) * Complex.I * lam k)) * Uᴴ
  have hg_mul : ∀ s₁ s₂ : ℝ, g s₁ * g s₂ = g (s₁ + s₂) := by
    intro s₁ s₂
    dsimp only [g]
    calc
      (U * Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)) * Uᴴ)
          = U * (Matrix.diagonal (fun k => Complex.exp ((s₁ : ℂ) * Complex.I * lam k)) *
              ((Uᴴ * U) *
                Matrix.diagonal (fun k => Complex.exp ((s₂ : ℂ) * Complex.I * lam k)))) * Uᴴ := by
            simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k =>
            Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
            rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
            have hdiag : (fun i => Complex.exp ((s₁ : ℂ) * Complex.I * lam i) *
                Complex.exp ((s₂ : ℂ) * Complex.I * lam i)) =
                (fun k => Complex.exp (((s₁ + s₂ : ℝ) : ℂ) * Complex.I * lam k)) := by
              funext k
              rw [← Complex.exp_add]
              push_cast
              ring_nf
            rw [hdiag]
  have hg_zero : g 0 = 1 := by
    dsimp only [g]; simp [hUUh]
  have hg_deriv : ∀ (s : ℝ) (i j : Fin N),
      HasDerivAt (fun r => g (-r) i j) ((-((Complex.I • B) * g (-s))) i j) s := by
    intro s i j
    have hprod : (Complex.I • B) * g (-s) =
        U * Matrix.diagonal (fun k =>
          Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
      dsimp only [g]
      rw [Matrix.smul_mul, hB_spec]
      calc
        Complex.I • ((U * Matrix.diagonal lam * Uᴴ) *
            (U * Matrix.diagonal (fun k =>
              Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ))
            = Complex.I • (U * (Matrix.diagonal lam *
                ((Uᴴ * U) * Matrix.diagonal (fun k =>
                  Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)))) * Uᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal (fun k =>
              Complex.I * lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ := by
              rw [hUhU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
              have hsm : Complex.I • (U * Matrix.diagonal (fun k =>
                  lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) * Uᴴ) =
                  U * (Complex.I • Matrix.diagonal (fun k =>
                    lam k * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k))) * Uᴴ := by
                rw [Matrix.mul_smul, Matrix.smul_mul]
              rw [hsm]
              congr 2
              ext a b
              simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite, mul_zero]
              split_ifs <;> ring
    have hentry : ∀ r : ℝ, g (-r) i j =
        ∑ k : Fin N, U i k * Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) * (Uᴴ) k j := by
      intro r; dsimp only [g]; simp [Matrix.mul_apply, Matrix.diagonal_apply]
    simp_rw [hentry]
    have hrhs : (-((Complex.I • B) * g (-s))) i j =
        ∑ k : Fin N, U i k *
          ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) *
          (Uᴴ) k j := by
      rw [Matrix.neg_apply, hprod, Matrix.mul_apply, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hrhs]
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hexp : HasDerivAt (fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k))
        ((-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k)) s := by
      have h1 := hasDerivAt_exp_smul_const (-Complex.I * lam k) s
      have hfn : (fun r : ℝ => NormedSpace.exp (r • (-Complex.I * lam k))) =
          fun r : ℝ => Complex.exp (((-r : ℝ) : ℂ) * Complex.I * lam k) := by
        funext r
        rw [Complex.exp_eq_exp_ℂ]
        congr 1
        simp only [Complex.real_smul]
        push_cast; ring
      have hval : NormedSpace.exp (s • (-Complex.I * lam k)) * (-Complex.I * lam k) =
          (-Complex.I * lam k) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I * lam k) := by
        rw [Complex.exp_eq_exp_ℂ, mul_comm]
        congr 2
        simp only [Complex.real_smul]
        push_cast; ring
      rwa [hfn, hval] at h1
    simpa [mul_assoc] using (hexp.const_mul (U i k)).mul_const ((Uᴴ) k j)
  have hf_eq_g : TruthMines.Core.unitaryExp B t = g t := by
    let H : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r => TruthMines.Core.unitaryExp B r * g (-r)
    have hH_const : ∀ i j : Fin N, H t i j = H 0 i j := by
      intro i j
      have hH_deriv : ∀ s : ℝ, HasDerivAt (fun r => H r i j) 0 s := by
        intro s
        have hentry : (fun r => H r i j) =
            fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j := by
          funext r; simp [H, Matrix.mul_apply]
        rw [hentry]
        have hsum : HasDerivAt
            (fun r => ∑ k : Fin N, TruthMines.Core.unitaryExp B r i k * g (-r) k j)
            (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) s := by
          refine HasDerivAt.fun_sum fun k _ => ?_
          have hd1 : HasDerivAt (fun r => TruthMines.Core.unitaryExp B r i k)
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k) s := by
            have hcurve := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B i k s
            simpa [TruthMines.Core.unitaryExpCurve] using hcurve
          exact hd1.mul (hg_deriv s k j)
        have hzero : (∑ k : Fin N,
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j +
                TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j)) = 0 := by
          rw [Finset.sum_add_distrib]
          have hleft : (∑ k : Fin N,
              (TruthMines.Core.unitaryExp B s * (Complex.I • B)) i k * g (-s) k j) =
              ((TruthMines.Core.unitaryExp B s * (Complex.I • B)) * g (-s)) i j := by
            simp only [Matrix.mul_apply]
          have hright : (∑ k : Fin N,
              TruthMines.Core.unitaryExp B s i k * (-((Complex.I • B) * g (-s))) k j) =
              -(TruthMines.Core.unitaryExp B s * ((Complex.I • B) * g (-s))) i j := by
            simp [Matrix.mul_apply, ← Finset.sum_neg_distrib]
          rw [hleft, hright, Matrix.mul_assoc, add_neg_cancel]
        rwa [hzero] at hsum
      exact is_const_of_deriv_eq_zero (𝕜 := ℝ) (fun s => (hH_deriv s).differentiableAt)
        (fun s => (hH_deriv s).deriv) t 0
    have hH_eq : H t = 1 := by
      ext i j; rw [hH_const i j]; simp [H, hg_zero, TruthMines.Core.unitaryExp_zero]
    calc
      TruthMines.Core.unitaryExp B t = TruthMines.Core.unitaryExp B t * (g (-t) * g t) := by
        rw [hg_mul, neg_add_cancel, hg_zero, Matrix.mul_one]
      _ = H t * g t := by rw [← Matrix.mul_assoc]
      _ = g t := by rw [hH_eq, Matrix.one_mul]
  rw [hf_eq_g]
  dsimp only [g]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hUUh, Matrix.det_one,
    one_mul, Matrix.det_diagonal, ← Complex.exp_sum]
  have hsum_lam : (∑ k : Fin N, lam k) = B.trace := by
    rw [hB_spec, Matrix.trace_mul_cycle, hUhU, Matrix.one_mul, Matrix.trace_diagonal]
  have hexp_sum : (∑ k : Fin N, (t : ℂ) * Complex.I * lam k) =
      (t : ℂ) * Complex.I * (∑ k : Fin N, lam k) := by
    rw [Finset.mul_sum]
  rw [hexp_sum, hsum_lam]

/-- A traceless Hermitian matrix generates determinant-one unitary matrices. -/
theorem det_unitaryExp_eq_one_of_trace_eq_zero {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) :
    (TruthMines.Core.unitaryExp B t).det = 1 := by
  rw [det_unitaryExp_eq_exp_trace hBH, hBtr, mul_zero, Complex.exp_zero]

/-- `exp(t i B)` as an element of `SU(N)` for traceless Hermitian `B`. -/
noncomputable def sunExp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) : SUN N :=
  ⟨TruthMines.Core.unitaryExp B t, Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨TruthMines.Core.unitaryExp_mem_unitaryGroup hBH t,
      det_unitaryExp_eq_one_of_trace_eq_zero hBH hBtr t⟩⟩

@[simp]
theorem sunExp_neg_time {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ)
    (hBH : B.IsHermitian) (hBtr : B.trace = 0) (t : ℝ) :
    sunExp B hBH hBtr (-t) = (sunExp B hBH hBtr t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change TruthMines.Core.unitaryExp B (-t) * TruthMines.Core.unitaryExp B t = 1
  rw [← TruthMines.Core.unitaryExp_add, neg_add_cancel, TruthMines.Core.unitaryExp_zero]

end TruthMines.Core.MeasureTheory.GaugeTheory
