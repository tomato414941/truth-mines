module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TruthMines.BlackHoleUniqueness.Calculus4
public import TruthMines.BlackHoleUniqueness.LegendrePoly

/-!
# 4D Near-Horizon Extremal Kerr vacuum verification and Palatini linearized Ricci reduction

This module proves:
1. **Exact 4D NHEK pure-vacuum background (`satisfiesEinsteinVacuum4_nhekMetric4`)**: for every
   `a₀ > 0`, `nhekMetric4 a₀` is a smooth 4D Lorentzian pure-vacuum (`Ric(g) = 0`) spacetime on
   `nhekDomain4 = {|y| < 1}`.
2. **Exact 4D Palatini linearized Ricci formula (`linearizedRicci4_eq_palatiniRicci4`)**: for any
   `C²` background metric `g₀` with nonsingular matrix at `x` and any `C²` perturbation `H` on an
   open domain `Ω ⊆ ℝ⁴`, `(d/dε)|_{ε=0} ricci4 (g₀ + ε H) x μ ν = palatiniRicci4 g₀ H x μ ν`.
3. **All-order non-axisymmetric transverse Ricci reduction around NHEK**: evaluates
   `linearizedRicciNHEK4` on general non-axisymmetric order-`n` (`n ≥ 1`) boosted Gaussian-null
   horizon deformations `nhekTransversePert4`, reducing the 4D linearized vacuum system to the
   spin-2 transverse horizon operator `nhekTransverseSpin2Op`, and constructs the globally
   pole-regular 2-parameter 4D vacuum eigenmodes `nhekSpin2EigenPert4` solving all 16 components
   of `linearizedRicciNHEK4 = 0` for every `n ≥ 2`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-- Numeral-clean `Fin 4` case split substituting literal `0, 1, 2, 3` (avoiding `⟨k, _⟩`). -/
lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ### 1. Exact 4D NHEK inverse metric, Christoffel symbols, and vacuum horizon geometry -/

lemma isOpen_nhekDomain4 : IsOpen nhekDomain4 := by
  have hcont : Continuous (fun x : Vec4 => |x 2|) :=
    continuous_abs.comp (coordCLM4 2).continuous
  exact isOpen_lt hcont continuous_const

lemma one_sub_sq_pos_of_mem_nhekDomain4 {x : Vec4} (hx : x ∈ nhekDomain4) :
    0 < 1 - (x 2) ^ 2 := by
  have hlt : -1 < x 2 ∧ x 2 < 1 := abs_lt.mp hx
  nlinarith [hlt.1, hlt.2]

lemma one_add_sq_pos (y : ℝ) : 0 < 1 + y ^ 2 := by positivity

lemma extKerrGamma0_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (y : ℝ) :
    0 < extKerrGamma0 a₀ y := by
  unfold extKerrGamma0
  positivity

lemma extKerrGyy_pos {a₀ : ℝ} (ha₀ : 0 < a₀) {x : Vec4} (hx : x ∈ nhekDomain4) :
    0 < extKerrGyy a₀ (x 2) := by
  unfold extKerrGyy
  have h1 := one_sub_sq_pos_of_mem_nhekDomain4 hx
  positivity

lemma extKerrGpp_pos {a₀ : ℝ} (ha₀ : 0 < a₀) {x : Vec4} (hx : x ∈ nhekDomain4) :
    0 < extKerrGpp a₀ (x 2) := by
  unfold extKerrGpp
  have h1 := one_sub_sq_pos_of_mem_nhekDomain4 hx
  positivity

lemma isSymm_nhekMetric4 (a₀ : ℝ) (x : Vec4) :
    (nhekMetric4 a₀ x).IsSymm := by
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [nhekMetric4]

lemma det_nhekMetric4 (a₀ : ℝ) {x : Vec4} (hx : x ∈ nhekDomain4) :
    (nhekMetric4 a₀ x).det = -4 * a₀ ^ 8 * (1 + (x 2) ^ 2) ^ 2 := by
  have hy : 1 + (x 2) ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos (x 2))
  have h1 : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, nhekMetric4, Matrix.det_fin_three]
  unfold extKerrGamma0 extKerrGyy extKerrGpp
  field_simp [hy, h1]

lemma isLorentzianMetric4_nhekMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    IsLorentzianMetric4 (nhekMetric4 a₀) nhekDomain4 := by
  intro x hx
  have hgam : 0 < extKerrGamma0 a₀ (x 2) := extKerrGamma0_pos ha₀ (x 2)
  have hgyy : 0 < extKerrGyy a₀ (x 2) := extKerrGyy_pos ha₀ hx
  have hgpp : 0 < extKerrGpp a₀ (x 2) := extKerrGpp_pos ha₀ hx
  have hgam_ne : extKerrGamma0 a₀ (x 2) ≠ 0 := ne_of_gt hgam
  refine
    { isSymm := isSymm_nhekMetric4 a₀ x
      det_neg := by
        rw [det_nhekMetric4 a₀ hx]
        have h1 : 0 < (1 + (x 2) ^ 2) ^ 2 := by positivity
        have ha8 : 0 < a₀ ^ 8 := by positivity
        nlinarith
      timelike_exists := by
        let C : ℝ := ((x 1) ^ 2 * extKerrGpp a₀ (x 2)) / extKerrGamma0 a₀ (x 2) + 1
        refine ⟨basisVec4 0 - C • basisVec4 1, ?_⟩
        have hval : quadForm4 (nhekMetric4 a₀ x) (basisVec4 0 - C • basisVec4 1) =
            -extKerrGamma0 a₀ (x 2) * (x 1) ^ 2 - (x 1) ^ 2 * extKerrGpp a₀ (x 2) -
              2 * extKerrGamma0 a₀ (x 2) := by
          unfold quadForm4 bilinForm4
          simp only [nhekMetric4, Fin.sum_univ_four, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            basisVec4_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.cons_val_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
          dsimp only [C]
          field_simp [hgam_ne]
          ring
        rw [hval]
        have hr2 : 0 ≤ (x 1) ^ 2 := sq_nonneg _
        nlinarith
      spacelike3_exists := by
        let e₁ : Vec4 := basisVec4 2
        let e₂ : Vec4 := basisVec4 3
        let e₃ : Vec4 :=
          basisVec4 0 + ((1 + (x 1) ^ 2) / 2) • basisVec4 1 - (x 1) • basisVec4 3
        refine ⟨e₁, e₂, e₃, fun c₁ c₂ c₃ hc => ?_⟩
        have hsum_sq :
            quadForm4 (nhekMetric4 a₀ x) (c₁ • e₁ + c₂ • e₂ + c₃ • e₃) =
              extKerrGyy a₀ (x 2) * c₁ ^ 2 + extKerrGpp a₀ (x 2) * c₂ ^ 2 +
                extKerrGamma0 a₀ (x 2) * c₃ ^ 2 := by
          unfold quadForm4 bilinForm4
          simp only [e₁, e₂, e₃, nhekMetric4, Fin.sum_univ_four, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq]
          ring
        rw [hsum_sq]
        have h1 : 0 ≤ extKerrGyy a₀ (x 2) * c₁ ^ 2 := mul_nonneg (le_of_lt hgyy) (sq_nonneg _)
        have h2 : 0 ≤ extKerrGpp a₀ (x 2) * c₂ ^ 2 := mul_nonneg (le_of_lt hgpp) (sq_nonneg _)
        have h3 : 0 ≤ extKerrGamma0 a₀ (x 2) * c₃ ^ 2 := mul_nonneg (le_of_lt hgam) (sq_nonneg _)
        rcases hc with hc₁ | hc₂ | hc₃
        · have : 0 < extKerrGyy a₀ (x 2) * c₁ ^ 2 := mul_pos hgyy (sq_pos_of_ne_zero hc₁)
          linarith
        · have : 0 < extKerrGpp a₀ (x 2) * c₂ ^ 2 := mul_pos hgpp (sq_pos_of_ne_zero hc₂)
          linarith
        · have : 0 < extKerrGamma0 a₀ (x 2) * c₃ ^ 2 := mul_pos hgam (sq_pos_of_ne_zero hc₃)
          linarith }

/-- Explicit inverse matrix `(nhekMetric4 a₀ x)⁻¹` on `nhekDomain4`. -/
def nhekInvMat4 (a₀ : ℝ) (x : Vec4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 1
  let y := x 2
  let gam0 := extKerrGamma0 a₀ y
  let gyy := extKerrGyy a₀ y
  let gpp := extKerrGpp a₀ y
  !![0,        1 / gam0,      0,       0;
     1 / gam0, r ^ 2 / gam0,  0,       -r / gam0;
     0,        0,             1 / gyy, 0;
     0,        -r / gam0,     0,       1 / gpp]

lemma inv_nhekMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : Vec4} (hx : x ∈ nhekDomain4) :
    (nhekMetric4 a₀ x)⁻¹ = nhekInvMat4 a₀ x := by
  have hgam : extKerrGamma0 a₀ (x 2) ≠ 0 := ne_of_gt (extKerrGamma0_pos ha₀ (x 2))
  have hgyy : extKerrGyy a₀ (x 2) ≠ 0 := ne_of_gt (extKerrGyy_pos ha₀ hx)
  have hgpp : extKerrGpp a₀ (x 2) ≠ 0 := ne_of_gt (extKerrGpp_pos ha₀ hx)
  apply Matrix.inv_eq_right_inv
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [nhekMetric4, nhekInvMat4, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    field_simp [hgam, hgyy, hgpp]
    ring

lemma contDiffAt_nhekMetric4 (a₀ : ℝ) {x : Vec4} (hx : x ∈ nhekDomain4) (μ ν : Fin 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun z => nhekMetric4 a₀ z μ ν) x := by
  have h1y : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos (x 2))
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 1) x := contDiffAt_coord4 1 x
  have hy : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) x := contDiffAt_coord4 2 x
  have hgam : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGamma0 a₀ (z 2)) x :=
    contDiffAt_const.mul (contDiffAt_const.add (hy.pow 2))
  have hgyy : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGyy a₀ (z 2)) x :=
    (contDiffAt_const.mul (contDiffAt_const.add (hy.pow 2))).div
      (contDiffAt_const.sub (hy.pow 2)) h1y
  have hgpp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => extKerrGpp a₀ (z 2)) x :=
    (contDiffAt_const.mul (contDiffAt_const.sub (hy.pow 2))).div
      (contDiffAt_const.add (hy.pow 2)) h1p
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [nhekMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    first
    | exact contDiffAt_const
    | exact hgam
    | exact hgyy
    | exact hgpp
    | exact hr.mul hgpp
    | exact ((hgam.neg.add hgpp).mul (hr.pow 2))

lemma contDiffOn_nhekMetric4 (a₀ : ℝ) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => nhekMetric4 a₀ z μ ν) nhekDomain4 :=
  fun _ hx => (contDiffAt_nhekMetric4 a₀ hx μ ν).contDiffWithinAt

/-- Explicit scale-free Christoffel symbols of `nhekMetric4 a₀` on `nhekDomain4`. -/
def nhekChristoffel4 (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  let r := x 1
  let y := x 2
  match σ, μ, ν with
  | 0, 0, 0 => r * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2
  | 0, 0, 2 | 0, 2, 0 => y / (y ^ 2 + 1)
  | 0, 0, 3 | 0, 3, 0 => 2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
  | 1, 0, 0 => r ^ 3 * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2
  | 1, 0, 1 | 1, 1, 0 => -r * (y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
  | 1, 0, 3 | 1, 3, 0 => 2 * r ^ 2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
  | 1, 1, 2 | 1, 2, 1 => y / (y ^ 2 + 1)
  | 1, 1, 3 | 1, 3, 1 => -2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
  | 2, 0, 0 => -r ^ 2 * y * (y ^ 2 - 1) * (y ^ 4 + 2 * y ^ 2 + 9) / (y ^ 2 + 1) ^ 3
  | 2, 0, 1 | 2, 1, 0 => y * (y ^ 2 - 1) / (y ^ 2 + 1)
  | 2, 0, 3 | 2, 3, 0 => -8 * r * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3
  | 2, 2, 2 => -2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1))
  | 2, 3, 3 => -8 * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3
  | 3, 0, 0 => -r ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2
  | 3, 0, 1 | 3, 1, 0 => 1 / 2
  | 3, 0, 2 | 3, 2, 0 => -r * y * (y ^ 2 - 3) / ((y ^ 2 - 1) * (y ^ 2 + 1))
  | 3, 0, 3 | 3, 3, 0 => -2 * r * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
  | 3, 2, 3 | 3, 3, 2 => 2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1))
  | _, _, _ => 0

lemma pderiv4_extKerrGamma0 (a₀ : ℝ) (x : Vec4) (μ : Fin 4) :
    pderiv4 μ (fun z : Vec4 => extKerrGamma0 a₀ (z 2)) x =
      if μ = 2 then 2 * a₀ ^ 2 * x 2 else 0 := by
  have hf : DifferentiableAt ℝ (fun z : Vec4 => extKerrGamma0 a₀ (z 2)) x :=
    (contDiff_const.mul (contDiff_const.add ((contDiff_coord4 (n := 1) 2).pow 2))).differentiable
      one_ne_zero x
  revert μ
  refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 0 2 t
      simpa [extKerrGamma0] using congr_arg (extKerrGamma0 a₀) h
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 1 2 t
      simpa [extKerrGamma0] using congr_arg (extKerrGamma0 a₀) h
  · simp only [Fin.isValue, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hf ?_
    have hsh : (fun t : ℝ => extKerrGamma0 a₀ ((x + t • basisVec4 2) 2)) =
        fun t : ℝ => a₀ ^ 2 * (1 + (x 2 + t) ^ 2) := by
      ext t
      have h := shift_basisVec4_apply x 2 2 t
      simp [extKerrGamma0, h]
    rw [hsh]
    have hd : HasDerivAt (fun t : ℝ => a₀ ^ 2 * (1 + (x 2 + t) ^ 2))
        (a₀ ^ 2 * (0 + 2 * (x 2 + 0) ^ 1 * 1)) 0 :=
      (((hasDerivAt_const 0 (1 : ℝ)).add
        (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2)).const_mul (a₀ ^ 2))
    convert hd using 1; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 3 2 t
      simpa [extKerrGamma0] using congr_arg (extKerrGamma0 a₀) h

lemma pderiv4_extKerrGyy (a₀ : ℝ) {x : Vec4} (hx : x ∈ nhekDomain4) (μ : Fin 4) :
    pderiv4 μ (fun z : Vec4 => extKerrGyy a₀ (z 2)) x =
      if μ = 2 then 4 * a₀ ^ 2 * x 2 / (1 - (x 2) ^ 2) ^ 2 else 0 := by
  have h1y : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  have hf : DifferentiableAt ℝ (fun z : Vec4 => extKerrGyy a₀ (z 2)) x :=
    (contDiffAt_nhekMetric4 a₀ hx 2 2).differentiableAt (by simp)
  revert μ
  refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 0 2 t
      simpa using congr_arg (extKerrGyy a₀) h
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 1 2 t
      simpa using congr_arg (extKerrGyy a₀) h
  · simp only [Fin.isValue, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hf ?_
    have hsh : (fun t : ℝ => extKerrGyy a₀ ((x + t • basisVec4 2) 2)) =
        fun t : ℝ => (a₀ ^ 2 * (1 + (x 2 + t) ^ 2)) / (1 - (x 2 + t) ^ 2) := by
      ext t
      have h := shift_basisVec4_apply x 2 2 t
      simp [extKerrGyy, h]
    rw [hsh]
    have hnum : HasDerivAt (fun t : ℝ => a₀ ^ 2 * (1 + (x 2 + t) ^ 2))
        (a₀ ^ 2 * (0 + 2 * (x 2 + 0) ^ 1 * 1)) 0 :=
      (((hasDerivAt_const 0 (1 : ℝ)).add
        (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2)).const_mul (a₀ ^ 2))
    have hden : HasDerivAt (fun t : ℝ => 1 - (x 2 + t) ^ 2)
        (0 - 2 * (x 2 + 0) ^ 1 * 1) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).sub (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2)
    have hdiv := hnum.div hden (by simpa using h1y)
    convert hdiv using 1
    simp only [add_zero]
    field_simp [h1y]
    ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 3 2 t
      simpa using congr_arg (extKerrGyy a₀) h

lemma pderiv4_extKerrGpp (a₀ : ℝ) (x : Vec4) (μ : Fin 4) :
    pderiv4 μ (fun z : Vec4 => extKerrGpp a₀ (z 2)) x =
      if μ = 2 then -16 * a₀ ^ 2 * x 2 / (1 + (x 2) ^ 2) ^ 2 else 0 := by
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos (x 2))
  have hyc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) x := contDiffAt_coord4 2 x
  have hf : DifferentiableAt ℝ (fun z : Vec4 => extKerrGpp a₀ (z 2)) x :=
    ((contDiffAt_const.mul (contDiffAt_const.sub (hyc.pow 2))).div
      (contDiffAt_const.add (hyc.pow 2)) h1p).differentiableAt (by simp)
  revert μ
  refine forall_fin4 ?_ ?_ ?_ ?_
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 0 2 t
      simpa using congr_arg (extKerrGpp a₀) h
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 1 2 t
      simpa using congr_arg (extKerrGpp a₀) h
  · simp only [Fin.isValue, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hf ?_
    have hsh : (fun t : ℝ => extKerrGpp a₀ ((x + t • basisVec4 2) 2)) =
        fun t : ℝ => (4 * a₀ ^ 2 * (1 - (x 2 + t) ^ 2)) / (1 + (x 2 + t) ^ 2) := by
      ext t
      have h := shift_basisVec4_apply x 2 2 t
      simp [extKerrGpp, h]
    rw [hsh]
    have hnum : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 2 * (1 - (x 2 + t) ^ 2))
        (4 * a₀ ^ 2 * (0 - 2 * (x 2 + 0) ^ 1 * 1)) 0 :=
      (((hasDerivAt_const 0 (1 : ℝ)).sub
        (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2)).const_mul (4 * a₀ ^ 2))
    have hden : HasDerivAt (fun t : ℝ => 1 + (x 2 + t) ^ 2)
        (0 + 2 * (x 2 + 0) ^ 1 * 1) 0 :=
      (hasDerivAt_const 0 (1 : ℝ)).add (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2)
    have hdiv := hnum.div hden (by simpa using h1p)
    convert hdiv using 1
    simp only [add_zero]
    field_simp [h1p]
    ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hf fun t => by
      have h := shift_basisVec4_apply x 3 2 t
      simpa using congr_arg (extKerrGpp a₀) h

lemma pderiv4_nhekMetric4 (a₀ : ℝ) {x : Vec4} (hx : x ∈ nhekDomain4) (lam μ ν : Fin 4) :
    pderiv4 lam (fun z => nhekMetric4 a₀ z μ ν) x =
      let r := x 1
      let y := x 2
      let gam0 := extKerrGamma0 a₀ y
      let gpp := extKerrGpp a₀ y
      let dgam0 := 2 * a₀ ^ 2 * y
      let dgyy := 4 * a₀ ^ 2 * y / (1 - y ^ 2) ^ 2
      let dgpp := -16 * a₀ ^ 2 * y / (1 + y ^ 2) ^ 2
      match lam, μ, ν with
      | 1, 0, 0 => 2 * r * (-gam0 + gpp)
      | 1, 0, 3 | 1, 3, 0 => gpp
      | 2, 0, 0 => (-dgam0 + dgpp) * r ^ 2
      | 2, 0, 1 | 2, 1, 0 => dgam0
      | 2, 0, 3 | 2, 3, 0 => r * dgpp
      | 2, 2, 2 => dgyy
      | 2, 3, 3 => dgpp
      | _, _, _ => 0 := by
  have hr_diff : DifferentiableAt ℝ (fun z : Vec4 => z 1) x := differentiableAt_coord4 1 x
  have hr2_diff : DifferentiableAt ℝ (fun z : Vec4 => (z 1) ^ 2) x := hr_diff.pow 2
  have hgam_diff : DifferentiableAt ℝ (fun z : Vec4 => extKerrGamma0 a₀ (z 2)) x :=
    (contDiffAt_nhekMetric4 a₀ hx 0 1).differentiableAt (by simp)
  have hgpp_diff : DifferentiableAt ℝ (fun z : Vec4 => extKerrGpp a₀ (z 2)) x :=
    (contDiffAt_nhekMetric4 a₀ hx 3 3).differentiableAt (by simp)
  have hdr : ∀ u : Fin 4, pderiv4 u (fun z : Vec4 => z 1) x = if (1 : Fin 4) = u then 1 else 0 :=
    fun u => pderiv4_coord u 1 x
  have hdr2 : ∀ u : Fin 4, pderiv4 u (fun z : Vec4 => (z 1) ^ 2) x =
      if (1 : Fin 4) = u then 2 * x 1 else 0 := by
    intro u
    have hsq : (fun z : Vec4 => (z 1) ^ 2) = fun z : Vec4 => z 1 * z 1 := by ext z; ring
    rw [hsq, pderiv4_mul hr_diff hr_diff u, hdr u]
    split_ifs <;> ring
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [nhekMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  -- (0, 0)
  · have hngam : DifferentiableAt ℝ (fun z : Vec4 => -extKerrGamma0 a₀ (z 2)) x := hgam_diff.neg
    have hsum : DifferentiableAt ℝ
        (fun z : Vec4 => -extKerrGamma0 a₀ (z 2) + extKerrGpp a₀ (z 2)) x := hngam.add hgpp_diff
    rw [pderiv4_mul hsum hr2_diff lam, pderiv4_add hngam hgpp_diff lam, pderiv4_neg,
        pderiv4_extKerrGamma0 a₀ x lam, pderiv4_extKerrGpp a₀ x lam, hdr2 lam]
    revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> (simp; try ring)
  -- (0, 1)
  · rw [pderiv4_extKerrGamma0]; revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  -- (0, 2)
  · exact pderiv4_const lam 0 x
  -- (0, 3)
  · rw [pderiv4_mul hr_diff hgpp_diff lam, hdr lam, pderiv4_extKerrGpp a₀ x lam]
    revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  -- (1, 0)
  · rw [pderiv4_extKerrGamma0]; revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  -- (1, 1)
  · exact pderiv4_const lam 0 x
  -- (1, 2)
  · exact pderiv4_const lam 0 x
  -- (1, 3)
  · exact pderiv4_const lam 0 x
  -- (2, 0)
  · exact pderiv4_const lam 0 x
  -- (2, 1)
  · exact pderiv4_const lam 0 x
  -- (2, 2)
  · rw [pderiv4_extKerrGyy a₀ hx lam]; revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  -- (2, 3)
  · exact pderiv4_const lam 0 x
  -- (3, 0)
  · rw [pderiv4_mul hr_diff hgpp_diff lam, hdr lam, pderiv4_extKerrGpp a₀ x lam]
    revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp
  -- (3, 1)
  · exact pderiv4_const lam 0 x
  -- (3, 2)
  · exact pderiv4_const lam 0 x
  -- (3, 3)
  · rw [pderiv4_extKerrGpp]; revert lam; refine forall_fin4 ?_ ?_ ?_ ?_ <;> simp

lemma nhekInvMat4_apply (a₀ : ℝ) (x : Vec4) (σ ρ : Fin 4) :
    nhekInvMat4 a₀ x σ ρ =
      match σ, ρ with
      | 0, 1 | 1, 0 => 1 / extKerrGamma0 a₀ (x 2)
      | 1, 1 => (x 1) ^ 2 / extKerrGamma0 a₀ (x 2)
      | 1, 3 | 3, 1 => -(x 1) / extKerrGamma0 a₀ (x 2)
      | 2, 2 => 1 / extKerrGyy a₀ (x 2)
      | 3, 3 => 1 / extKerrGpp a₀ (x 2)
      | _, _ => 0 := by
  revert σ ρ
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp [nhekInvMat4]

set_option maxHeartbeats 600000 in
lemma christoffel4_nhekMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) {x : Vec4} (hx : x ∈ nhekDomain4)
    (σ μ ν : Fin 4) :
    christoffel4 (nhekMetric4 a₀) x σ μ ν = nhekChristoffel4 x σ μ ν := by
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + (x 2) ^ 2 ≠ 0 := ne_of_gt (one_add_sq_pos (x 2))
  have h1p' : (x 2) ^ 2 + 1 ≠ 0 := by linarith [one_add_sq_pos (x 2)]
  have h1y : 1 - (x 2) ^ 2 ≠ 0 := ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hx)
  have h1y' : (x 2) ^ 2 - 1 ≠ 0 := by linarith [one_sub_sq_pos_of_mem_nhekDomain4 hx]
  unfold christoffel4
  rw [inv_nhekMetric4 ha₀ hx, Fin.sum_univ_four]
  revert σ μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · rw [nhekInvMat4_apply, nhekInvMat4_apply, nhekInvMat4_apply, nhekInvMat4_apply]
    simp only [pderiv4_nhekMetric4 a₀ hx, nhekChristoffel4,
      mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    try (dsimp only [extKerrGamma0, extKerrGyy, extKerrGpp];
         field_simp [ha_ne, h1p, h1p', h1y, h1y']; try ring)

lemma differentiableAt_nhekChristoffel4 {x : Vec4} (hx : x ∈ nhekDomain4)
    (σ μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => nhekChristoffel4 z σ μ ν) x := by
  have h1 : (0 : ℝ) < 1 := zero_lt_one
  have hdet : ∀ z ∈ nhekDomain4, (nhekMetric4 1 z).det ≠ 0 := fun z hz =>
    ne_of_lt ((isLorentzianMetric4_nhekMetric4 h1 z hz).det_neg)
  have hcd := (contDiffOn_christoffel4 isOpen_nhekDomain4 (contDiffOn_nhekMetric4 1) hdet
    σ μ ν).contDiffAt (isOpen_nhekDomain4.mem_nhds hx)
  have hev : (fun z => christoffel4 (nhekMetric4 1) z σ μ ν) =ᶠ[nhds x]
      (fun z => nhekChristoffel4 z σ μ ν) := by
    filter_upwards [isOpen_nhekDomain4.mem_nhds hx] with z hz
    exact christoffel4_nhekMetric4 h1 hz σ μ ν
  exact (hcd.differentiableAt (by simp)).congr_of_eventuallyEq hev.symm

lemma sum_nhekChristoffel4_trace {z : Vec4} (hz : z ∈ nhekDomain4) (μ : Fin 4) :
    (∑ σ : Fin 4, nhekChristoffel4 z σ σ μ) =
      if μ = 2 then 2 * z 2 / ((z 2) ^ 2 + 1) else 0 := by
  have h1p' : (z 2) ^ 2 + 1 ≠ 0 := by linarith [one_add_sq_pos (z 2)]
  have h1y' : (z 2) ^ 2 - 1 ≠ 0 := by linarith [one_sub_sq_pos_of_mem_nhekDomain4 hz]
  revert μ
  refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [Fin.sum_univ_four, nhekChristoffel4, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [h1p', h1y']
    ring

lemma pderiv4_sum_nhekChristoffel4_trace {x : Vec4} (hx : x ∈ nhekDomain4) (ν μ : Fin 4) :
    pderiv4 ν (fun z => ∑ σ : Fin 4, nhekChristoffel4 z σ σ μ) x =
      if ν = 2 ∧ μ = 2 then -2 * ((x 2) ^ 2 - 1) / ((x 2) ^ 2 + 1) ^ 2 else 0 := by
  have hev : (fun z => ∑ σ : Fin 4, nhekChristoffel4 z σ σ μ) =ᶠ[nhds x]
      (fun z : Vec4 => if μ = 2 then 2 * z 2 / ((z 2) ^ 2 + 1) else 0) := by
    filter_upwards [isOpen_nhekDomain4.mem_nhds hx] with z hz
    exact sum_nhekChristoffel4_trace hz μ
  rw [pderiv4_eq_of_eventuallyEq hev ν]
  by_cases hμ : μ = 2
  · subst hμ
    simp only [↓reduceIte, and_true]
    have h1p' : (x 2) ^ 2 + 1 ≠ 0 := by linarith [one_add_sq_pos (x 2)]
    have hyc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Vec4 => z 2) x := contDiffAt_coord4 2 x
    have hf : DifferentiableAt ℝ (fun z : Vec4 => 2 * z 2 / ((z 2) ^ 2 + 1)) x :=
      ((contDiffAt_const.mul hyc).div ((hyc.pow 2).add contDiffAt_const) h1p').differentiableAt
        (by simp)
    revert ν
    refine forall_fin4 ?_ ?_ ?_ ?_
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact pderiv4_eq_zero_of_indep hf fun t => by simp [basisVec4_apply]
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact pderiv4_eq_zero_of_indep hf fun t => by simp [basisVec4_apply]
    · simp only [Fin.isValue, ↓reduceIte]
      refine pderiv4_eq_of_hasDerivAt hf ?_
      have hsh : (fun t : ℝ => 2 * (x + t • basisVec4 2) 2 / (((x + t • basisVec4 2) 2) ^ 2 + 1)) =
          fun t : ℝ => (2 * (x 2 + t)) / ((x 2 + t) ^ 2 + 1) := by
        ext t; simp [basisVec4_apply]
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => 2 * (x 2 + t)) (2 * 1) 0 :=
        ((hasDerivAt_id (0 : ℝ)).const_add (x 2)).const_mul 2
      have hden : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 + 1) (2 * (x 2 + 0) ^ 1 * 1 + 0) 0 :=
        (((hasDerivAt_id (0 : ℝ)).const_add (x 2)).pow 2).add (hasDerivAt_const 0 (1 : ℝ))
      convert hnum.div hden (by simpa using h1p') using 1
      simp only [add_zero]; field_simp [h1p']; ring
    · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
      exact pderiv4_eq_zero_of_indep hf fun t => by simp [basisVec4_apply]
  · simp [hμ, pderiv4_const]

lemma pderiv4_diag_nhekChristoffel4 {x : Vec4} (hx : x ∈ nhekDomain4) (σ ν μ : Fin 4) :
    pderiv4 σ (fun z => nhekChristoffel4 z σ ν μ) x =
      let r := x 1
      let y := x 2
      match σ, ν, μ with
      | 1, 0, 0 => 3 * r ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2
      | 1, 0, 1 | 1, 1, 0 => -(y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
      | 1, 0, 3 | 1, 3, 0 => 4 * r * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
      | 2, 0, 0 => -r ^ 2 * (y ^ 8 + 6 * y ^ 6 - 16 * y ^ 4 + 66 * y ^ 2 - 9) / (y ^ 2 + 1) ^ 4
      | 2, 0, 1 | 2, 1, 0 => (y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2
      | 2, 0, 3 | 2, 3, 0 => 8 * r * (3 * y ^ 4 - 8 * y ^ 2 + 1) / (y ^ 2 + 1) ^ 4
      | 2, 2, 2 => 2 * (3 * y ^ 4 + 1) / (((y ^ 2 - 1) * (y ^ 2 + 1)) ^ 2)
      | 2, 3, 3 => 8 * (3 * y ^ 4 - 8 * y ^ 2 + 1) / (y ^ 2 + 1) ^ 4
      | _, _, _ => 0 := by
  have h1p' : (x 2) ^ 2 + 1 ≠ 0 := by linarith [one_add_sq_pos (x 2)]
  have h1y' : (x 2) ^ 2 - 1 ≠ 0 := by linarith [one_sub_sq_pos_of_mem_nhekDomain4 hx]
  have hdf : DifferentiableAt ℝ (fun z => nhekChristoffel4 z σ ν μ) x :=
    differentiableAt_nhekChristoffel4 hx σ ν μ
  revert σ
  refine forall_fin4 ?_ ?_ ?_ ?_
  -- σ = 0: independent of z 0
  · intro hdf0
    rw [pderiv4_eq_zero_of_indep hdf0]
    · clear hdf0; revert ν μ; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
    · intro t
      have h1 : (x + t • basisVec4 0) 1 = x 1 := by simp [basisVec4_apply]
      have h2 : (x + t • basisVec4 0) 2 = x 2 := by simp [basisVec4_apply]
      dsimp only [nhekChristoffel4]
      rw [h1, h2]
  -- σ = 1: derivative wrt r = z 1
  · intro hdf1
    have hid1 : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    revert ν μ; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    -- (0, 0)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      let c00 : ℝ := ((x 2) ^ 4 + 6 * (x 2) ^ 2 - 3) / ((x 2) ^ 2 + 1) ^ 2
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 1) 1 0 0) =
          fun t : ℝ => (x 1 + t) ^ 3 * c00 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply, c00]; ring
      rw [hsh]
      convert (hid1.pow 3).mul_const c00 using 1
      simp only [add_zero, c00]; ring
    -- (0, 1)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      let c01 : ℝ := -((x 2) ^ 4 + 4 * (x 2) ^ 2 - 1) / ((x 2) ^ 2 + 1) ^ 2
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 1) 1 0 1) =
          fun t : ℝ => (x 1 + t) * c01 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply, c01]; ring
      rw [hsh]
      convert hid1.mul_const c01 using 1; simp only [c01]; ring
    -- (0, 2)
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    -- (0, 3)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      let c03 : ℝ := 2 * ((x 2) ^ 2 - 1) / ((x 2) ^ 2 + 1) ^ 2
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 1) 1 0 3) =
          fun t : ℝ => (x 1 + t) ^ 2 * c03 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply, c03]; ring
      rw [hsh]
      convert (hid1.pow 2).mul_const c03 using 1
      simp only [add_zero, c03]; ring
    -- (1, 0)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      let c01 : ℝ := -((x 2) ^ 4 + 4 * (x 2) ^ 2 - 1) / ((x 2) ^ 2 + 1) ^ 2
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 1) 1 1 0) =
          fun t : ℝ => (x 1 + t) * c01 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply, c01]; ring
      rw [hsh]
      convert hid1.mul_const c01 using 1; simp only [c01]; ring
    -- (1, 1), (1, 2), (1, 3), (2, 0..3), (3, 0), (3, 1..3)
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by
        simp [nhekChristoffel4, basisVec4_apply]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by
        simp [nhekChristoffel4, basisVec4_apply]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by
        simp [nhekChristoffel4, basisVec4_apply]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      let c03 : ℝ := 2 * ((x 2) ^ 2 - 1) / ((x 2) ^ 2 + 1) ^ 2
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 1) 1 3 0) =
          fun t : ℝ => (x 1 + t) ^ 2 * c03 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply, c03]; ring
      rw [hsh]
      convert (hid1.pow 2).mul_const c03 using 1
      simp only [add_zero, c03]; ring
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by
        simp [nhekChristoffel4, basisVec4_apply]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
  -- σ = 2: derivative wrt y = z 2
  · intro hdf2
    have hid : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (x 2)
    have hp2 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2) (2 * x 2) 0 := by
      convert hid.pow 2 using 1; simp
    have hden1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 + 1) (2 * x 2) 0 := by
      convert hp2.add (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
    have hden3 : HasDerivAt (fun t : ℝ => ((x 2 + t) ^ 2 + 1) ^ 3)
        (3 * ((x 2) ^ 2 + 1) ^ 2 * (2 * x 2)) 0 := by
      convert hden1.pow 3 using 1; simp only [add_zero]; try ring
    have hden_m : HasDerivAt (fun t : ℝ => ((x 2 + t) ^ 2 - 1) * ((x 2 + t) ^ 2 + 1))
        (4 * (x 2) ^ 3) 0 := by
      have hm1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
        convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
      convert hm1.fun_mul hden1 using 1; simp only [add_zero]; ring
    revert ν μ; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
    -- (2, 0, 0)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 0 0) =
          fun t : ℝ => (-(x 1) ^ 2 * (x 2 + t) * ((x 2 + t) ^ 2 - 1) *
            ((x 2 + t) ^ 4 + 2 * (x 2 + t) ^ 2 + 9)) / ((x 2 + t) ^ 2 + 1) ^ 3 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => -(x 1) ^ 2 * (x 2 + t) * ((x 2 + t) ^ 2 - 1) *
          ((x 2 + t) ^ 4 + 2 * (x 2 + t) ^ 2 + 9))
          (-(x 1) ^ 2 * (7 * (x 2) ^ 6 + 5 * (x 2) ^ 4 + 21 * (x 2) ^ 2 - 9)) 0 := by
        have hq1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
          convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
        have hq2 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 4 + 2 * (x 2 + t) ^ 2 + 9)
            (4 * (x 2) ^ 3 + 4 * x 2) 0 := by
          have hp4 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 4) (4 * (x 2) ^ 3) 0 := by
            convert hid.pow 4 using 1; simp
          convert ((hp4.add (hp2.const_mul 2)).add (hasDerivAt_const 0 (9 : ℝ))) using 1; ring
        convert (((hid.const_mul (-(x 1) ^ 2)).fun_mul hq1).fun_mul hq2) using 1
        simp only [add_zero]; ring
      convert hnum.div hden3 (by simp [h1p']) using 1
      simp only [add_zero]; field_simp [h1p']; try ring
    -- (2, 0, 1)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 0 1) =
          fun t : ℝ => ((x 2 + t) * ((x 2 + t) ^ 2 - 1)) / ((x 2 + t) ^ 2 + 1) := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => (x 2 + t) * ((x 2 + t) ^ 2 - 1))
          (3 * (x 2) ^ 2 - 1) 0 := by
        have hq1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
          convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
        convert hid.fun_mul hq1 using 1; simp only [add_zero]; ring
      convert hnum.div hden1 (by simpa using h1p') using 1
      simp only [add_zero]; field_simp [h1p']; try ring
    -- (2, 0, 2)
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    -- (2, 0, 3)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 0 3) =
          fun t : ℝ => (-8 * x 1 * ((x 2 + t) * ((x 2 + t) ^ 2 - 1))) /
            ((x 2 + t) ^ 2 + 1) ^ 3 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]; ring
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => -8 * x 1 * ((x 2 + t) * ((x 2 + t) ^ 2 - 1)))
          (-8 * x 1 * (3 * (x 2) ^ 2 - 1)) 0 := by
        have hq1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
          convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
        convert (hid.fun_mul hq1).const_mul (-8 * x 1) using 1; simp only [add_zero]; ring
      convert hnum.div hden3 (by simp [h1p']) using 1
      simp only [add_zero]; field_simp [h1p']; try ring
    -- (2, 1, 0)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 1 0) =
          fun t : ℝ => ((x 2 + t) * ((x 2 + t) ^ 2 - 1)) / ((x 2 + t) ^ 2 + 1) := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => (x 2 + t) * ((x 2 + t) ^ 2 - 1))
          (3 * (x 2) ^ 2 - 1) 0 := by
        have hq1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
          convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
        convert hid.fun_mul hq1 using 1; simp only [add_zero]; ring
      convert hnum.div hden1 (by simpa using h1p') using 1
      simp only [add_zero]; field_simp [h1p']; try ring
    -- (2, 1, 1..3), (2, 2, 0..1)
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    -- (2, 2, 2)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 2 2) =
          fun t : ℝ => (-2 * (x 2 + t)) / (((x 2 + t) ^ 2 - 1) * ((x 2 + t) ^ 2 + 1)) := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]
      rw [hsh]
      convert (hid.const_mul (-2)).div hden_m (by simp [h1y', h1p']) using 1
      simp only [add_zero]; field_simp [h1y', h1p']; try ring
    -- (2, 2, 3)
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    -- (2, 3, 0)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 3 0) =
          fun t : ℝ => (-8 * x 1 * ((x 2 + t) * ((x 2 + t) ^ 2 - 1))) /
            ((x 2 + t) ^ 2 + 1) ^ 3 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]; ring
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => -8 * x 1 * ((x 2 + t) * ((x 2 + t) ^ 2 - 1)))
          (-8 * x 1 * (3 * (x 2) ^ 2 - 1)) 0 := by
        have hq1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
          convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
        convert (hid.fun_mul hq1).const_mul (-8 * x 1) using 1; simp only [add_zero]; ring
      convert hnum.div hden3 (by simp [h1p']) using 1
      simp only [add_zero]; field_simp [h1p']; try ring
    -- (2, 3, 1..2)
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    · intro hdf'; exact pderiv4_eq_zero_of_indep hdf' fun t => by simp [nhekChristoffel4]
    -- (2, 3, 3)
    · intro hdf'; refine pderiv4_eq_of_hasDerivAt hdf' ?_
      have hsh : (fun t : ℝ => nhekChristoffel4 (x + t • basisVec4 2) 2 3 3) =
          fun t : ℝ => (-8 * ((x 2 + t) * ((x 2 + t) ^ 2 - 1))) /
            ((x 2 + t) ^ 2 + 1) ^ 3 := by
        ext t; simp [nhekChristoffel4, basisVec4_apply]; ring
      rw [hsh]
      have hnum : HasDerivAt (fun t : ℝ => -8 * ((x 2 + t) * ((x 2 + t) ^ 2 - 1)))
          (-8 * (3 * (x 2) ^ 2 - 1)) 0 := by
        have hq1 : HasDerivAt (fun t : ℝ => (x 2 + t) ^ 2 - 1) (2 * x 2) 0 := by
          convert hp2.sub (hasDerivAt_const 0 (1 : ℝ)) using 1; ring
        convert (hid.fun_mul hq1).const_mul (-8) using 1; simp only [add_zero]; ring
      convert hnum.div hden3 (by simp [h1p']) using 1
      simp only [add_zero]; field_simp [h1p']; try ring
  -- σ = 3: independent of z 3
  · intro hdf3
    rw [pderiv4_eq_zero_of_indep hdf3]
    · clear hdf3; revert ν μ; refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl
    · intro t
      have h1 : (x + t • basisVec4 3) 1 = x 1 := by simp [basisVec4_apply]
      have h2 : (x + t • basisVec4 3) 2 = x 2 := by simp [basisVec4_apply]
      dsimp only [nhekChristoffel4]
      rw [h1, h2]


lemma nhekChristoffel4_vec (x : Vec4) (σ μ ν : Fin 4) :
    nhekChristoffel4 x σ μ ν =
      let r := x 1
      let y := x 2
      (![![![r * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2, 0, y / (y ^ 2 + 1), 2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![0, 0, 0, 0],
           ![y / (y ^ 2 + 1), 0, 0, 0],
           ![2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 0, 0]],
         ![![r ^ 3 * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2, -r * (y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 2 * r ^ 2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![-r * (y ^ 4 + 4 * y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, y / (y ^ 2 + 1), -2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![0, y / (y ^ 2 + 1), 0, 0],
           ![2 * r ^ 2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, -2 * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 0]],
         ![![-r ^ 2 * y * (y ^ 2 - 1) * (y ^ 4 + 2 * y ^ 2 + 9) / (y ^ 2 + 1) ^ 3, y * (y ^ 2 - 1) / (y ^ 2 + 1), 0, -8 * r * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3],
           ![y * (y ^ 2 - 1) / (y ^ 2 + 1), 0, 0, 0],
           ![0, 0, -2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1)), 0],
           ![-8 * r * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3, 0, 0, -8 * y * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 3]],
         ![![-r ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2, 1 / 2, -r * y * (y ^ 2 - 3) / ((y ^ 2 - 1) * (y ^ 2 + 1)), -2 * r * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2],
           ![1 / 2, 0, 0, 0],
           ![-r * y * (y ^ 2 - 3) / ((y ^ 2 - 1) * (y ^ 2 + 1)), 0, 0, 2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1))],
           ![-2 * r * (y ^ 2 - 1) / (y ^ 2 + 1) ^ 2, 0, 2 * y / ((y ^ 2 - 1) * (y ^ 2 + 1)), 0]]] :
        Fin 4 → Fin 4 → Fin 4 → ℝ) σ μ ν := by
  revert σ μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> rfl

set_option maxHeartbeats 400000 in
/-- Exact 4D Einstein pure-vacuum calibration: `ricci4 (nhekMetric4 a₀) x μ ν = 0` for all
`x ∈ nhekDomain4` and `μ, ν ∈ Fin 4`. -/
theorem ricci4_nhekMetric4_eq_zero {a₀ : ℝ} (ha₀ : 0 < a₀) {x : Vec4} (hx : x ∈ nhekDomain4)
    (μ ν : Fin 4) :
    ricci4 (nhekMetric4 a₀) x μ ν = 0 := by
  have h1p' : (x 2) ^ 2 + 1 ≠ 0 := by linarith [one_add_sq_pos (x 2)]
  have h1y' : (x 2) ^ 2 - 1 ≠ 0 := by linarith [one_sub_sq_pos_of_mem_nhekDomain4 hx]
  have hev : ∀ α β γ : Fin 4,
      (fun z => christoffel4 (nhekMetric4 a₀) z α β γ) =ᶠ[nhds x]
        (fun z => nhekChristoffel4 z α β γ) := fun α β γ => by
    filter_upwards [isOpen_nhekDomain4.mem_nhds hx] with z hz
    exact christoffel4_nhekMetric4 ha₀ hz α β γ
  unfold ricci4 riemann4
  have hterm : ∀ σ : Fin 4,
      pderiv4 σ (fun z => christoffel4 (nhekMetric4 a₀) z σ ν μ) x -
      pderiv4 ν (fun z => christoffel4 (nhekMetric4 a₀) z σ σ μ) x +
      (∑ lam : Fin 4,
        (christoffel4 (nhekMetric4 a₀) x σ σ lam * christoffel4 (nhekMetric4 a₀) x lam ν μ -
         christoffel4 (nhekMetric4 a₀) x σ ν lam * christoffel4 (nhekMetric4 a₀) x lam σ μ)) =
      pderiv4 σ (fun z => nhekChristoffel4 z σ ν μ) x -
      pderiv4 ν (fun z => nhekChristoffel4 z σ σ μ) x +
      (∑ lam : Fin 4,
        (nhekChristoffel4 x σ σ lam * nhekChristoffel4 x lam ν μ -
         nhekChristoffel4 x σ ν lam * nhekChristoffel4 x lam σ μ)) := by
    intro σ
    rw [pderiv4_eq_of_eventuallyEq (hev σ ν μ) σ,
        pderiv4_eq_of_eventuallyEq (hev σ σ μ) ν]
    congr 1
    exact Finset.sum_congr rfl fun lam _ => by
      rw [christoffel4_nhekMetric4 ha₀ hx, christoffel4_nhekMetric4 ha₀ hx,
          christoffel4_nhekMetric4 ha₀ hx, christoffel4_nhekMetric4 ha₀ hx]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have htr : (∑ σ : Fin 4, pderiv4 ν (fun z => nhekChristoffel4 z σ σ μ) x) =
      pderiv4 ν (fun z => ∑ σ : Fin 4, nhekChristoffel4 z σ σ μ) x :=
    (pderiv4_sum Finset.univ (fun σ _ => differentiableAt_nhekChristoffel4 hx σ σ μ) ν).symm
  rw [htr, pderiv4_sum_nhekChristoffel4_trace hx ν μ]
  clear hterm htr hev
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
  · simp only [Fin.sum_univ_four, pderiv4_diag_nhekChristoffel4 hx]
    simp only [nhekChristoffel4_vec,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ↓reduceIte, Fin.reduceEq, and_self,
      and_false, false_and, mul_zero, zero_mul, add_zero, zero_add, sub_zero]
    try
      generalize hP : (x 2) ^ 2 + 1 = P at h1p' ⊢
      generalize hM : (x 2) ^ 2 - 1 = M at h1y' ⊢
      field_simp [h1p', h1y']
      subst hP hM
      try ring

/-- For every `a₀ > 0`, `nhekMetric4 a₀` is a smooth 4D Lorentzian pure-vacuum (`Ric(g) = 0`)
spacetime on `nhekDomain4`. -/
theorem satisfiesEinsteinVacuum4_nhekMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀) :
    SatisfiesEinsteinVacuum4 (nhekMetric4 a₀) nhekDomain4 :=
  { isOpen_domain := isOpen_nhekDomain4
    smooth := contDiffOn_nhekMetric4 a₀
    lorentzian := isLorentzianMetric4_nhekMetric4 ha₀
    ricci_zero := fun _ hx μ ν => ricci4_nhekMetric4_eq_zero ha₀ hx μ ν }

/-- Two-sided degenerate Killing horizon hypersurface `{x = (v, r, y, φ) | r = 0 ∧ |y| < 1}` of
`nhekMetric4 a₀` and `distortedExtremalKerrMetric4 a₀ N q`. -/
def nhekHorizon4 : Set Vec4 :=
  {x : Vec4 | x 1 = 0 ∧ |x 2| < 1}

end TruthMines.BlackHoleUniqueness
