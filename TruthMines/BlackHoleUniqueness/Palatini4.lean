module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import TruthMines.BlackHoleUniqueness.Calculus4

/-!
# Exact 4D Palatini linearized Ricci tensor formula

This module defines the directional derivative `linearizedRicci4 g₀ H` of the exact 4D Ricci
curvature tensor `ricci4` at any `C²` nondegenerate background metric `g₀` along any `C²`
perturbation `H`, and proves the exact first-variation / Palatini identity
`hasDerivAt_ricci4_pert` and `linearizedRicci4_eq_palatiniRicci4`:
`(d/dε)|_{ε=0} ricci4 (fun z => g₀ z + ε • H z) x μ ν = palatiniRicci4 g₀ H x μ ν`,
together with linearity of `linearizedChristoffel4` and `palatiniRicci4` in the perturbation `H`.
-/

@[expose] public section

noncomputable section

open Filter Finset Matrix Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-- Directional derivative `(d/dε)|_{ε=0} ricci4 (fun z => g₀ z + ε • H z) x μ ν` of the exact 4D
Ricci tensor `ricci4` at `g₀` along a perturbation `H`. -/
def linearizedRicci4 (g₀ H : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  deriv (fun ε : ℝ => ricci4 (fun z => g₀ z + ε • H z) x μ ν) 0

/-- Koszul first-derivative combination `∂_μ T_{νρ} + ∂_ν T_{μρ} - ∂_ρ T_{μν}` at `x`. -/
def koszulBracket4 (T : Sym2Field4) (x : Vec4) (μ ν ρ : Fin 4) : ℝ :=
  pderiv4 μ (fun z => T z ν ρ) x +
  pderiv4 ν (fun z => T z μ ρ) x -
  pderiv4 ρ (fun z => T z μ ν) x

/-- Linearized Christoffel tensor `δΓ^σ_{μν}(x)` at `g₀` along a perturbation `H`:
`δΓ^σ_{μν} = (1/2) g₀^{σρ} (∂_μ H_{νρ} + ∂_ν H_{μρ} - ∂_ρ H_{μν})
           - (1/2) (g₀⁻¹ H g₀⁻¹)^{σρ} (∂_μ g₀_{νρ} + ∂_ν g₀_{μρ} - ∂_ρ g₀_{μν})`. -/
def linearizedChristoffel4 (g₀ H : Sym2Field4) (x : Vec4) (σ μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g₀ x)⁻¹ σ ρ * koszulBracket4 H x μ ν ρ -
  (1 / 2 : ℝ) * ∑ ρ : Fin 4,
    (∑ r : Fin 4, ∑ s : Fin 4, (g₀ x)⁻¹ σ r * H x r s * (g₀ x)⁻¹ s ρ) *
      koszulBracket4 g₀ x μ ν ρ

/-- Exact Palatini first-variation formula `δRic_{μν}(x)` of `ricci4` at `g₀` along `H`. -/
def palatiniRicci4 (g₀ H : Sym2Field4) (x : Vec4) (μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4,
    (pderiv4 σ (fun z => linearizedChristoffel4 g₀ H z σ ν μ) x -
     pderiv4 ν (fun z => linearizedChristoffel4 g₀ H z σ σ μ) x +
     ∑ lam : Fin 4,
       (linearizedChristoffel4 g₀ H x σ σ lam * christoffel4 g₀ x lam ν μ +
        christoffel4 g₀ x σ σ lam * linearizedChristoffel4 g₀ H x lam ν μ -
        linearizedChristoffel4 g₀ H x σ ν lam * christoffel4 g₀ x lam σ μ -
        christoffel4 g₀ x σ ν lam * linearizedChristoffel4 g₀ H x lam σ μ))

/-! ### 1D derivative of `4 × 4` matrix inverse along a line `M₀ + ε • M₁` -/

lemma eventually_det_pert_ne_zero4 (M₀ M₁ : Matrix (Fin 4) (Fin 4) ℝ)
    (hdet : M₀.det ≠ 0) :
    ∀ᶠ ε : ℝ in nhds 0, (M₀ + ε • M₁).det ≠ 0 := by
  let M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z => M₀ + (z 0) • M₁
  have hM_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => M z a b) 0 := fun a b =>
    (differentiableAt_const (M₀ a b)).add ((differentiableAt_coord4 0 0).mul_const (M₁ a b))
  have hcont_M : ContinuousAt (fun z => (M z).det) 0 :=
    (differentiableAt_matrix_det4 hM_diff).continuousAt
  have hφ : ContinuousAt (fun ε : ℝ => (0 : Vec4) + ε • basisVec4 0) 0 :=
    (hasDerivAt_shift_basisVec4 0 0 0).continuousAt
  have hcomp : ContinuousAt (fun ε : ℝ => (M ((0 : Vec4) + ε • basisVec4 0)).det) 0 := by
    have hcont' : ContinuousAt (fun z : Vec4 => (M z).det) ((0 : Vec4) + (0 : ℝ) • basisVec4 0) := by
      simpa using hcont_M
    exact ContinuousAt.comp (g := fun z : Vec4 => (M z).det)
      (f := fun ε : ℝ => (0 : Vec4) + ε • basisVec4 0) hcont' hφ
  have heq : (fun ε : ℝ => (M ((0 : Vec4) + ε • basisVec4 0)).det) =
      fun ε : ℝ => (M₀ + ε • M₁).det := by
    ext ε
    simp [M, basisVec4_apply]
  rw [heq] at hcomp
  exact hcomp.eventually_ne (by simpa using hdet)

lemma hasDerivAt_matrix_inv_line4 (M₀ M₁ : Matrix (Fin 4) (Fin 4) ℝ)
    (hdet : M₀.det ≠ 0) (i j : Fin 4) :
    HasDerivAt (fun ε : ℝ => (M₀ + ε • M₁)⁻¹ i j)
      (-(∑ p : Fin 4, ∑ q : Fin 4, M₀⁻¹ i p * M₁ p q * M₀⁻¹ q j)) 0 := by
  let M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ := fun z => M₀ + (z 0) • M₁
  have hM0 : M 0 = M₀ := by
    ext a b; simp [M]
  have hu : IsUnit (M 0).det := isUnit_iff_ne_zero.mpr (by simpa [hM0] using hdet)
  have hM_diff : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => M z a b) 0 := fun a b =>
    (differentiableAt_const (M₀ a b)).add ((differentiableAt_coord4 0 0).mul_const (M₁ a b))
  have hinv_diff : DifferentiableAt ℝ (fun z => (M z)⁻¹ i j) 0 :=
    differentiableAt_matrix_inv_entry4 hM_diff hu i j
  have hshift := hasDerivAt_shift_basisVec4 0 0 0
  have h0 : (0 : Vec4) + (0 : ℝ) • basisVec4 0 = 0 := by simp
  have hcomp : HasDerivAt (fun ε : ℝ => (M ((0 : Vec4) + ε • basisVec4 0))⁻¹ i j)
      (pderiv4 0 (fun z => (M z)⁻¹ i j) 0) 0 := by
    have hf : HasFDerivAt (fun z => (M z)⁻¹ i j)
        (fderiv ℝ (fun z => (M z)⁻¹ i j) 0) ((0 : Vec4) + (0 : ℝ) • basisVec4 0) := by
      simpa [h0] using hinv_diff.hasFDerivAt
    simpa [pderiv4, Function.comp_def] using hf.comp_hasDerivAt 0 hshift
  have heq_fn : (fun ε : ℝ => (M ((0 : Vec4) + ε • basisVec4 0))⁻¹ i j) =
      fun ε : ℝ => (M₀ + ε • M₁)⁻¹ i j := by
    ext ε
    simp [M, basisVec4_apply]
  rw [heq_fn] at hcomp
  have hp : pderiv4 0 (fun z => (M z)⁻¹ i j) 0 =
      -(∑ p : Fin 4, ∑ q : Fin 4, M₀⁻¹ i p * M₁ p q * M₀⁻¹ q j) := by
    rw [pderiv4_matrix_inv_entry4 hu hM_diff 0 i j, hM0]
    congr 1
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    have hdpq : pderiv4 0 (fun z => M z p q) 0 = M₁ p q := by
      change pderiv4 0 (fun z : Vec4 => M₀ p q + z 0 * M₁ p q) 0 = M₁ p q
      rw [pderiv4_add (differentiableAt_const _)
          ((differentiableAt_coord4 0 0).fun_mul (differentiableAt_const _)) 0,
          pderiv4_const, pderiv4_mul (differentiableAt_coord4 0 0) (differentiableAt_const _) 0,
          pderiv4_coord 0 0 0, pderiv4_const]
      simp
    rw [hdpq]
  rwa [hp] at hcomp

/-! ### Expansion of `pderiv4` of `christoffel4` and `linearizedChristoffel4` -/

lemma koszulBracket4_add_smul {g₀ H : Sym2Field4} {z : Vec4}
    (hg₀ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => g₀ w a b) z)
    (hH : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H w a b) z)
    (ε : ℝ) (μ ν ρ : Fin 4) :
    koszulBracket4 (fun w => g₀ w + ε • H w) z μ ν ρ =
      koszulBracket4 g₀ z μ ν ρ + ε * koszulBracket4 H z μ ν ρ := by
  unfold koszulBracket4
  have hd : ∀ u a b : Fin 4,
      pderiv4 u (fun w => (g₀ w + ε • H w) a b) z =
        pderiv4 u (fun w => g₀ w a b) z + ε * pderiv4 u (fun w => H w a b) z := by
    intro u a b
    change pderiv4 u (fun w => g₀ w a b + ε * H w a b) z = _
    rw [pderiv4_add (hg₀ a b) ((hH a b).const_mul ε) u,
        pderiv4_const_mul (hH a b) ε u]
  rw [hd μ ν ρ, hd ν μ ρ, hd ρ μ ν]
  ring

lemma differentiableAt_koszulBracket4 {T : Sym2Field4} {x : Vec4}
    (hT : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => T z a b) x)
    (μ ν ρ : Fin 4) :
    DifferentiableAt ℝ (fun z => koszulBracket4 T z μ ν ρ) x := by
  unfold koszulBracket4
  have hp : ∀ u a b : Fin 4, DifferentiableAt ℝ (pderiv4 u (fun z => T z a b)) x :=
    fun u a b =>
      (contDiffAt_pderiv4 (k := 2) (n := 1) u (hT a b) (by norm_num)).differentiableAt one_ne_zero
  exact ((hp μ ν ρ).add (hp ν μ ρ)).sub (hp ρ μ ν)

lemma pderiv4_koszulBracket4_add_smul {g₀ H : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H z a b) Ω)
    (ε : ℝ) (α μ ν ρ : Fin 4) :
    pderiv4 α (fun z => koszulBracket4 (fun w => g₀ w + ε • H w) z μ ν ρ) x =
      pderiv4 α (fun z => koszulBracket4 g₀ z μ ν ρ) x +
        ε * pderiv4 α (fun z => koszulBracket4 H z μ ν ρ) x := by
  have hev : (fun z => koszulBracket4 (fun w => g₀ w + ε • H w) z μ ν ρ) =ᶠ[nhds x]
      (fun z => koszulBracket4 g₀ z μ ν ρ + ε * koszulBracket4 H z μ ν ρ) := by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    have hgz : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => g₀ w a b) z := fun a b =>
      ((hg₀ a b).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have hHz : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H w a b) z := fun a b =>
      ((hH a b).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    exact koszulBracket4_add_smul hgz hHz ε μ ν ρ
  have hg₀x : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).contDiffAt (hΩ.mem_nhds hx)
  have hHx : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H z a b) x :=
    fun a b => (hH a b).contDiffAt (hΩ.mem_nhds hx)
  have hd0 := differentiableAt_koszulBracket4 hg₀x μ ν ρ
  have hdH := differentiableAt_koszulBracket4 hHx μ ν ρ
  rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_add hd0 (hdH.const_mul ε) α,
      pderiv4_const_mul hdH ε α]

lemma pderiv4_christoffel4_expand {g : Sym2Field4} {x : Vec4}
    (hg : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g z a b) x)
    (hdet : (g x).det ≠ 0) (α σ β γ : Fin 4) :
    pderiv4 α (fun z => christoffel4 g z σ β γ) x =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        ((-(∑ p : Fin 4, ∑ q : Fin 4,
              (g x)⁻¹ σ p * pderiv4 α (fun z => g z p q) x * (g x)⁻¹ q ρ)) *
            koszulBracket4 g x β γ ρ +
         (g x)⁻¹ σ ρ * pderiv4 α (fun z => koszulBracket4 g z β γ ρ) x) := by
  have hu : IsUnit (g x).det := isUnit_iff_ne_zero.mpr hdet
  have hgd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g z a b) x :=
    fun a b => (hg a b).differentiableAt (by norm_num)
  have heq : (fun z => christoffel4 g z σ β γ) =
      fun z => (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g z)⁻¹ σ ρ * koszulBracket4 g z β γ ρ := rfl
  rw [heq]
  have hsum_diff : ∀ ρ ∈ (univ : Finset (Fin 4)),
      DifferentiableAt ℝ (fun z => (g z)⁻¹ σ ρ * koszulBracket4 g z β γ ρ) x :=
    fun ρ _ => (differentiableAt_matrix_inv_entry4 hgd hu σ ρ).mul
      (differentiableAt_koszulBracket4 hg β γ ρ)
  rw [pderiv4_const_mul (DifferentiableAt.fun_sum hsum_diff) (1 / 2 : ℝ) α,
      pderiv4_sum univ hsum_diff α]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [pderiv4_mul (differentiableAt_matrix_inv_entry4 hgd hu σ ρ)
      (differentiableAt_koszulBracket4 hg β γ ρ) α,
      pderiv4_matrix_inv_entry4 hu hgd α σ ρ]

lemma hasDerivAt_christoffel4_pert {g₀ H : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x)
    (hH : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H z a b) x)
    (hdet : (g₀ x).det ≠ 0) (σ μ ν : Fin 4) :
    HasDerivAt (fun ε : ℝ => christoffel4 (fun z => g₀ z + ε • H z) x σ μ ν)
      (linearizedChristoffel4 g₀ H x σ μ ν) 0 := by
  have hfn : (fun ε : ℝ => christoffel4 (fun z => g₀ z + ε • H z) x σ μ ν) =
      fun ε : ℝ => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        (g₀ x + ε • H x)⁻¹ σ ρ * (koszulBracket4 g₀ x μ ν ρ + ε * koszulBracket4 H x μ ν ρ) := by
    ext ε
    change (1 / 2 : ℝ) * ∑ ρ : Fin 4,
      (g₀ x + ε • H x)⁻¹ σ ρ * koszulBracket4 (fun z => g₀ z + ε • H z) x μ ν ρ = _
    congr 1
    exact Finset.sum_congr rfl fun ρ _ => by rw [koszulBracket4_add_smul hg₀ hH ε μ ν ρ]
  rw [hfn]
  have hsum : HasDerivAt
      (fun ε : ℝ => ∑ ρ : Fin 4,
        (g₀ x + ε • H x)⁻¹ σ ρ * (koszulBracket4 g₀ x μ ν ρ + ε * koszulBracket4 H x μ ν ρ))
      (∑ ρ : Fin 4,
        ((-(∑ r : Fin 4, ∑ s : Fin 4, (g₀ x)⁻¹ σ r * H x r s * (g₀ x)⁻¹ s ρ)) *
            (koszulBracket4 g₀ x μ ν ρ + 0 * koszulBracket4 H x μ ν ρ) +
         (g₀ x + (0 : ℝ) • H x)⁻¹ σ ρ * (0 + 1 * koszulBracket4 H x μ ν ρ))) 0 := by
    refine HasDerivAt.fun_sum fun ρ _ => ?_
    have h1 := hasDerivAt_matrix_inv_line4 (g₀ x) (H x) hdet σ ρ
    have h2 : HasDerivAt (fun ε : ℝ => koszulBracket4 g₀ x μ ν ρ + ε * koszulBracket4 H x μ ν ρ)
        (0 + 1 * koszulBracket4 H x μ ν ρ) 0 :=
      (hasDerivAt_const 0 _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
    exact h1.fun_mul h2
  convert hsum.const_mul (1 / 2 : ℝ) using 1
  unfold linearizedChristoffel4
  simp only [zero_smul, add_zero, zero_mul, one_mul, neg_mul, zero_add]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

lemma pderiv4_linearizedChristoffel4_expand {g₀ H : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x)
    (hH : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H z a b) x)
    (hdet : (g₀ x).det ≠ 0) (α σ β γ : Fin 4) :
    pderiv4 α (fun z => linearizedChristoffel4 g₀ H z σ β γ) x =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        ((-(∑ p : Fin 4, ∑ q : Fin 4,
              (g₀ x)⁻¹ σ p * pderiv4 α (fun z => g₀ z p q) x * (g₀ x)⁻¹ q ρ)) *
            koszulBracket4 H x β γ ρ +
         (g₀ x)⁻¹ σ ρ * pderiv4 α (fun z => koszulBracket4 H z β γ ρ) x) -
      (1 / 2 : ℝ) * ∑ ρ : Fin 4,
        ((∑ r : Fin 4, ∑ s : Fin 4,
            ((-(∑ p : Fin 4, ∑ q : Fin 4,
                  (g₀ x)⁻¹ σ p * pderiv4 α (fun z => g₀ z p q) x * (g₀ x)⁻¹ q r)) *
                H x r s * (g₀ x)⁻¹ s ρ +
             (g₀ x)⁻¹ σ r * pderiv4 α (fun z => H z r s) x * (g₀ x)⁻¹ s ρ +
             (g₀ x)⁻¹ σ r * H x r s *
                (-(∑ p : Fin 4, ∑ q : Fin 4,
                    (g₀ x)⁻¹ s p * pderiv4 α (fun z => g₀ z p q) x * (g₀ x)⁻¹ q ρ)))) *
            koszulBracket4 g₀ x β γ ρ +
         (∑ r : Fin 4, ∑ s : Fin 4, (g₀ x)⁻¹ σ r * H x r s * (g₀ x)⁻¹ s ρ) *
            pderiv4 α (fun z => koszulBracket4 g₀ z β γ ρ) x) := by
  have hu : IsUnit (g₀ x).det := isUnit_iff_ne_zero.mpr hdet
  have hg₀d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).differentiableAt (by norm_num)
  have hHd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H z a b) x :=
    fun a b => (hH a b).differentiableAt (by norm_num)
  have hinv : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => (g₀ z)⁻¹ i j) x :=
    fun i j => differentiableAt_matrix_inv_entry4 hg₀d hu i j
  have hK0 : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun z => koszulBracket4 g₀ z β γ ρ) x :=
    fun ρ => differentiableAt_koszulBracket4 hg₀ β γ ρ
  have hKH : ∀ ρ : Fin 4, DifferentiableAt ℝ (fun z => koszulBracket4 H z β γ ρ) x :=
    fun ρ => differentiableAt_koszulBracket4 hH β γ ρ
  have hprod : ∀ r s ρ : Fin 4,
      DifferentiableAt ℝ (fun z => (g₀ z)⁻¹ σ r * H z r s * (g₀ z)⁻¹ s ρ) x :=
    fun r s ρ => ((hinv σ r).mul (hHd r s)).mul (hinv s ρ)
  have hsum2 : ∀ ρ : Fin 4,
      DifferentiableAt ℝ
        (fun z => ∑ r : Fin 4, ∑ s : Fin 4, (g₀ z)⁻¹ σ r * H z r s * (g₀ z)⁻¹ s ρ) x :=
    fun ρ => DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ => hprod r s ρ
  have hterm1 : ∀ ρ ∈ (univ : Finset (Fin 4)),
      DifferentiableAt ℝ (fun z => (g₀ z)⁻¹ σ ρ * koszulBracket4 H z β γ ρ) x :=
    fun ρ _ => (hinv σ ρ).mul (hKH ρ)
  have hterm2 : ∀ ρ ∈ (univ : Finset (Fin 4)),
      DifferentiableAt ℝ
        (fun z => (∑ r : Fin 4, ∑ s : Fin 4, (g₀ z)⁻¹ σ r * H z r s * (g₀ z)⁻¹ s ρ) *
          koszulBracket4 g₀ z β γ ρ) x :=
    fun ρ _ => (hsum2 ρ).mul (hK0 ρ)
  unfold linearizedChristoffel4
  rw [pderiv4_sub ((DifferentiableAt.fun_sum hterm1).const_mul _)
        ((DifferentiableAt.fun_sum hterm2).const_mul _) α,
      pderiv4_const_mul (DifferentiableAt.fun_sum hterm1) _ α,
      pderiv4_const_mul (DifferentiableAt.fun_sum hterm2) _ α,
      pderiv4_sum univ hterm1 α, pderiv4_sum univ hterm2 α]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hinv σ ρ) (hKH ρ) α, pderiv4_matrix_inv_entry4 hu hg₀d α σ ρ]
  · congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_mul (hsum2 ρ) (hK0 ρ) α]
    congr 1; congr 1
    rw [pderiv4_sum univ (fun r _ => DifferentiableAt.fun_sum fun s _ => hprod r s ρ) α]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pderiv4_sum univ (fun s _ => hprod r s ρ) α]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pderiv4_mul ((hinv σ r).fun_mul (hHd r s)) (hinv s ρ) α,
        pderiv4_mul (hinv σ r) (hHd r s) α,
        pderiv4_matrix_inv_entry4 hu hg₀d α σ r,
        pderiv4_matrix_inv_entry4 hu hg₀d α s ρ]
    ring

lemma hasDerivAt_pderiv4_christoffel4_pert {g₀ H : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H z a b) Ω)
    (hdet : (g₀ x).det ≠ 0) (α σ β γ : Fin 4) :
    HasDerivAt
      (fun ε : ℝ => pderiv4 α (fun z => christoffel4 (fun w => g₀ w + ε • H w) z σ β γ) x)
      (pderiv4 α (fun z => linearizedChristoffel4 g₀ H z σ β γ) x) 0 := by
  have hg₀x : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).contDiffAt (hΩ.mem_nhds hx)
  have hHx : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H z a b) x :=
    fun a b => (hH a b).contDiffAt (hΩ.mem_nhds hx)
  have hg₀d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x :=
    fun a b => (hg₀x a b).differentiableAt (by norm_num)
  have hHd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H z a b) x :=
    fun a b => (hHx a b).differentiableAt (by norm_num)
  let dg₀ : Fin 4 → Fin 4 → ℝ := fun p q => pderiv4 α (fun z => g₀ z p q) x
  let dH : Fin 4 → Fin 4 → ℝ := fun p q => pderiv4 α (fun z => H z p q) x
  let K₀ : Fin 4 → ℝ := fun ρ => koszulBracket4 g₀ x β γ ρ
  let KH : Fin 4 → ℝ := fun ρ => koszulBracket4 H x β γ ρ
  let dK₀ : Fin 4 → ℝ := fun ρ => pderiv4 α (fun z => koszulBracket4 g₀ z β γ ρ) x
  let dKH : Fin 4 → ℝ := fun ρ => pderiv4 α (fun z => koszulBracket4 H z β γ ρ) x
  let F : ℝ → ℝ := fun ε =>
    (1 / 2 : ℝ) * ∑ ρ : Fin 4,
      ((-(∑ p : Fin 4, ∑ q : Fin 4,
            (g₀ x + ε • H x)⁻¹ σ p * (dg₀ p q + ε * dH p q) * (g₀ x + ε • H x)⁻¹ q ρ)) *
          (K₀ ρ + ε * KH ρ) +
       (g₀ x + ε • H x)⁻¹ σ ρ * (dK₀ ρ + ε * dKH ρ))
  have hev : (fun ε : ℝ =>
      pderiv4 α (fun z => christoffel4 (fun w => g₀ w + ε • H w) z σ β γ) x) =ᶠ[nhds 0] F := by
    filter_upwards [eventually_det_pert_ne_zero4 (g₀ x) (H x) hdet] with ε hε
    have hcε : ContDiffAt ℝ 2 (fun _ : Vec4 => ε) x := contDiffAt_const
    have hgε : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => (g₀ z + ε • H z) a b) x := fun a b =>
      (hg₀x a b).add (hcε.mul (hHx a b))
    rw [pderiv4_christoffel4_expand hgε hε α σ β γ]
    have hdpq : ∀ p q : Fin 4, pderiv4 α (fun z => (g₀ z + ε • H z) p q) x =
        dg₀ p q + ε * dH p q := by
      intro p q
      change pderiv4 α (fun z => g₀ z p q + ε * H z p q) x = _
      rw [pderiv4_add (hg₀d p q) ((hHd p q).const_mul ε) α, pderiv4_const_mul (hHd p q) ε α]
    dsimp only [F, dg₀, dH, K₀, KH, dK₀, dKH]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [koszulBracket4_add_smul hg₀d hHd ε β γ ρ,
        pderiv4_koszulBracket4_add_smul hΩ hx hg₀ hH ε α β γ ρ]
    simp_rw [hdpq]
    rfl
  let A₀ : Matrix (Fin 4) (Fin 4) ℝ := (g₀ x)⁻¹
  let D : Fin 4 → Fin 4 → ℝ := fun i j =>
    -(∑ r : Fin 4, ∑ s : Fin 4, A₀ i r * H x r s * A₀ s j)
  have hA : ∀ i j : Fin 4, HasDerivAt (fun ε : ℝ => (g₀ x + ε • H x)⁻¹ i j) (D i j) 0 :=
    fun i j => hasDerivAt_matrix_inv_line4 (g₀ x) (H x) hdet i j
  have hA0 : (g₀ x + (0 : ℝ) • H x)⁻¹ = A₀ := by simp [A₀]
  have hF_deriv : HasDerivAt F
      ((1 / 2 : ℝ) * ∑ ρ : Fin 4,
        ((-(∑ p : Fin 4, ∑ q : Fin 4,
              ((D σ p * dg₀ p q + A₀ σ p * dH p q) * A₀ q ρ +
               A₀ σ p * dg₀ p q * D q ρ))) * K₀ ρ +
         (-(∑ p : Fin 4, ∑ q : Fin 4, A₀ σ p * dg₀ p q * A₀ q ρ)) * KH ρ +
         (D σ ρ * dK₀ ρ + A₀ σ ρ * dKH ρ))) 0 := by
    dsimp only [F]
    have hinner : HasDerivAt
        (fun ε : ℝ => ∑ ρ : Fin 4,
          ((-(∑ p : Fin 4, ∑ q : Fin 4,
                (g₀ x + ε • H x)⁻¹ σ p * (dg₀ p q + ε * dH p q) * (g₀ x + ε • H x)⁻¹ q ρ)) *
              (K₀ ρ + ε * KH ρ) +
           (g₀ x + ε • H x)⁻¹ σ ρ * (dK₀ ρ + ε * dKH ρ)))
        (∑ ρ : Fin 4,
          ((-(∑ p : Fin 4, ∑ q : Fin 4,
                ((D σ p * dg₀ p q + A₀ σ p * dH p q) * A₀ q ρ +
                 A₀ σ p * dg₀ p q * D q ρ))) * K₀ ρ +
           (-(∑ p : Fin 4, ∑ q : Fin 4, A₀ σ p * dg₀ p q * A₀ q ρ)) * KH ρ +
           (D σ ρ * dK₀ ρ + A₀ σ ρ * dKH ρ))) 0 := by
      refine HasDerivAt.fun_sum fun ρ _ => ?_
      have hpq : HasDerivAt
          (fun ε : ℝ => ∑ p : Fin 4, ∑ q : Fin 4,
            (g₀ x + ε • H x)⁻¹ σ p * (dg₀ p q + ε * dH p q) * (g₀ x + ε • H x)⁻¹ q ρ)
          (∑ p : Fin 4, ∑ q : Fin 4,
            ((D σ p * dg₀ p q + A₀ σ p * dH p q) * A₀ q ρ +
             A₀ σ p * dg₀ p q * D q ρ)) 0 := by
        refine HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun q _ => ?_
        have hlin : HasDerivAt (fun ε : ℝ => dg₀ p q + ε * dH p q) (dH p q) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dH p q)).const_add (dg₀ p q)
        have h12 := (hA σ p).fun_mul hlin
        have h123 := h12.fun_mul (hA q ρ)
        simpa [hA0] using h123
      have hK_lin : HasDerivAt (fun ε : ℝ => K₀ ρ + ε * KH ρ) (KH ρ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (KH ρ)).const_add (K₀ ρ)
      have hdK_lin : HasDerivAt (fun ε : ℝ => dK₀ ρ + ε * dKH ρ) (dKH ρ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (dKH ρ)).const_add (dK₀ ρ)
      have hpart1 := (hpq.fun_neg).fun_mul hK_lin
      have hpart2 := (hA σ ρ).fun_mul hdK_lin
      simpa only [hA0, zero_mul, add_zero] using hpart1.fun_add hpart2
    exact hinner.const_mul (1 / 2 : ℝ)
  have hval : ((1 / 2 : ℝ) * ∑ ρ : Fin 4,
        ((-(∑ p : Fin 4, ∑ q : Fin 4,
              ((D σ p * dg₀ p q + A₀ σ p * dH p q) * A₀ q ρ +
               A₀ σ p * dg₀ p q * D q ρ))) * K₀ ρ +
         (-(∑ p : Fin 4, ∑ q : Fin 4, A₀ σ p * dg₀ p q * A₀ q ρ)) * KH ρ +
         (D σ ρ * dK₀ ρ + A₀ σ ρ * dKH ρ))) =
      pderiv4 α (fun z => linearizedChristoffel4 g₀ H z σ β γ) x := by
    rw [pderiv4_linearizedChristoffel4_expand hg₀x hHx hdet α σ β γ]
    dsimp only [A₀, D, dg₀, dH, K₀, KH, dK₀, dKH]
    simp only [Fin.sum_univ_four]
    ring
  rw [hval] at hF_deriv
  exact hF_deriv.congr_of_eventuallyEq hev

/-- Exact 4D Palatini first-variation theorem: at any point `x ∈ Ω` where `(g₀ x).det ≠ 0`,
`ε ↦ ricci4 (fun z => g₀ z + ε • H z) x μ ν` is differentiable at `ε = 0` with derivative
`palatiniRicci4 g₀ H x μ ν`. -/
theorem hasDerivAt_ricci4_pert {g₀ H : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H z a b) Ω)
    (hdet : (g₀ x).det ≠ 0) (μ ν : Fin 4) :
    HasDerivAt (fun ε : ℝ => ricci4 (fun z => g₀ z + ε • H z) x μ ν)
      (palatiniRicci4 g₀ H x μ ν) 0 := by
  have hg₀d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x := fun a b =>
    ((hg₀ a b).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hHd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H z a b) x := fun a b =>
    ((hH a b).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  have hc0 : ∀ α β γ : Fin 4,
      christoffel4 (fun z => g₀ z + (0 : ℝ) • H z) x α β γ = christoffel4 g₀ x α β γ := by
    intro α β γ; simp
  unfold ricci4 riemann4 palatiniRicci4
  refine HasDerivAt.fun_sum fun σ _ => ?_
  have hd1 := hasDerivAt_pderiv4_christoffel4_pert hΩ hx hg₀ hH hdet σ σ ν μ
  have hd2 := hasDerivAt_pderiv4_christoffel4_pert hΩ hx hg₀ hH hdet ν σ σ μ
  refine (hd1.sub hd2).add (HasDerivAt.fun_sum fun lam _ => ?_)
  have hq1 := (hasDerivAt_christoffel4_pert hg₀d hHd hdet σ σ lam).fun_mul
    (hasDerivAt_christoffel4_pert hg₀d hHd hdet lam ν μ)
  have hq2 := (hasDerivAt_christoffel4_pert hg₀d hHd hdet σ ν lam).fun_mul
    (hasDerivAt_christoffel4_pert hg₀d hHd hdet lam σ μ)
  convert hq1.sub hq2 using 1
  simp only [hc0]
  ring

/-- Exact 4D Palatini linearized Ricci identity: `linearizedRicci4 g₀ H x μ ν =
palatiniRicci4 g₀ H x μ ν` for every `C²` nondegenerate metric `g₀` and `C²` perturbation `H`. -/
theorem linearizedRicci4_eq_palatiniRicci4 {g₀ H : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H z a b) Ω)
    (hdet : (g₀ x).det ≠ 0) (μ ν : Fin 4) :
    linearizedRicci4 g₀ H x μ ν = palatiniRicci4 g₀ H x μ ν :=
  (hasDerivAt_ricci4_pert hΩ hx hg₀ hH hdet μ ν).deriv

/-! ### Linearity of `linearizedChristoffel4` and `palatiniRicci4` in `H` -/

lemma koszulBracket4_sub {H₁ H₂ : Sym2Field4} {z : Vec4}
    (hH₁ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H₁ w a b) z)
    (hH₂ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H₂ w a b) z)
    (μ ν ρ : Fin 4) :
    koszulBracket4 (fun w => H₁ w - H₂ w) z μ ν ρ =
      koszulBracket4 H₁ z μ ν ρ - koszulBracket4 H₂ z μ ν ρ := by
  unfold koszulBracket4
  have hd : ∀ u a b : Fin 4,
      pderiv4 u (fun w => (H₁ w - H₂ w) a b) z =
        pderiv4 u (fun w => H₁ w a b) z - pderiv4 u (fun w => H₂ w a b) z :=
    fun u a b => pderiv4_sub (hH₁ a b) (hH₂ a b) u
  rw [hd μ ν ρ, hd ν μ ρ, hd ρ μ ν]
  ring

lemma linearizedChristoffel4_sub {g₀ H₁ H₂ : Sym2Field4} {z : Vec4}
    (hH₁ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H₁ w a b) z)
    (hH₂ : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H₂ w a b) z)
    (σ μ ν : Fin 4) :
    linearizedChristoffel4 g₀ (fun w => H₁ w - H₂ w) z σ μ ν =
      linearizedChristoffel4 g₀ H₁ z σ μ ν - linearizedChristoffel4 g₀ H₂ z σ μ ν := by
  unfold linearizedChristoffel4
  simp only [koszulBracket4_sub hH₁ hH₂, Matrix.sub_apply]
  simp only [Fin.sum_univ_four]
  ring

lemma differentiableAt_linearizedChristoffel4 {g₀ H : Sym2Field4} {x : Vec4}
    (hg₀ : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x)
    (hH : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H z a b) x)
    (hdet : (g₀ x).det ≠ 0) (σ μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => linearizedChristoffel4 g₀ H z σ μ ν) x := by
  have hu : IsUnit (g₀ x).det := isUnit_iff_ne_zero.mpr hdet
  have hg₀d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).differentiableAt (by norm_num)
  have hHd : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H z a b) x :=
    fun a b => (hH a b).differentiableAt (by norm_num)
  have hinv : ∀ i j : Fin 4, DifferentiableAt ℝ (fun z => (g₀ z)⁻¹ i j) x :=
    fun i j => differentiableAt_matrix_inv_entry4 hg₀d hu i j
  unfold linearizedChristoffel4
  refine ((DifferentiableAt.fun_sum fun ρ _ =>
    (hinv σ ρ).mul (differentiableAt_koszulBracket4 hH μ ν ρ)).const_mul _).sub ?_
  refine (DifferentiableAt.fun_sum fun ρ _ => ?_).const_mul _
  refine (DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
    ((hinv σ r).mul (hHd r s)).mul (hinv s ρ)).mul (differentiableAt_koszulBracket4 hg₀ μ ν ρ)

lemma palatiniRicci4_sub {g₀ H₁ H₂ : Sym2Field4} {Ω : Set Vec4} {x : Vec4}
    (hΩ : IsOpen Ω) (hx : x ∈ Ω)
    (hg₀ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => g₀ z a b) Ω)
    (hH₁ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H₁ z a b) Ω)
    (hH₂ : ∀ a b : Fin 4, ContDiffOn ℝ 2 (fun z => H₂ z a b) Ω)
    (hdet : (g₀ x).det ≠ 0) (μ ν : Fin 4) :
    palatiniRicci4 g₀ (fun w => H₁ w - H₂ w) x μ ν =
      palatiniRicci4 g₀ H₁ x μ ν - palatiniRicci4 g₀ H₂ x μ ν := by
  have hg₀x : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => g₀ z a b) x :=
    fun a b => (hg₀ a b).contDiffAt (hΩ.mem_nhds hx)
  have hH₁x : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H₁ z a b) x :=
    fun a b => (hH₁ a b).contDiffAt (hΩ.mem_nhds hx)
  have hH₂x : ∀ a b : Fin 4, ContDiffAt ℝ 2 (fun z => H₂ z a b) x :=
    fun a b => (hH₂ a b).contDiffAt (hΩ.mem_nhds hx)
  have hH₁d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H₁ z a b) x :=
    fun a b => (hH₁x a b).differentiableAt (by norm_num)
  have hH₂d : ∀ a b : Fin 4, DifferentiableAt ℝ (fun z => H₂ z a b) x :=
    fun a b => (hH₂x a b).differentiableAt (by norm_num)
  have hev : ∀ α β γ : Fin 4,
      (fun z => linearizedChristoffel4 g₀ (fun w => H₁ w - H₂ w) z α β γ) =ᶠ[nhds x]
        (fun z => linearizedChristoffel4 g₀ H₁ z α β γ - linearizedChristoffel4 g₀ H₂ z α β γ) := by
    intro α β γ
    filter_upwards [hΩ.mem_nhds hx] with z hz
    have h1z : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H₁ w a b) z := fun a b =>
      ((hH₁ a b).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    have h2z : ∀ a b : Fin 4, DifferentiableAt ℝ (fun w => H₂ w a b) z := fun a b =>
      ((hH₂ a b).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by norm_num)
    exact linearizedChristoffel4_sub h1z h2z α β γ
  unfold palatiniRicci4
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pderiv4_eq_of_eventuallyEq (hev σ ν μ) σ,
      pderiv4_eq_of_eventuallyEq (hev σ σ μ) ν,
      pderiv4_sub (differentiableAt_linearizedChristoffel4 hg₀x hH₁x hdet σ ν μ)
        (differentiableAt_linearizedChristoffel4 hg₀x hH₂x hdet σ ν μ) σ,
      pderiv4_sub (differentiableAt_linearizedChristoffel4 hg₀x hH₁x hdet σ σ μ)
        (differentiableAt_linearizedChristoffel4 hg₀x hH₂x hdet σ σ μ) ν]
  simp only [linearizedChristoffel4_sub hH₁d hH₂d, Fin.sum_univ_four]
  ring

end TruthMines.BlackHoleUniqueness
