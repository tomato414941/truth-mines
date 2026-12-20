module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Compact
public import TruthMines.BlackHoleUniqueness.Calculus4
public import TruthMines.BlackHoleUniqueness.LegendrePoly

/-!
# Spectral classification of the non-axisymmetric 4D NHEK spin-2 transverse horizon operator

This module classifies all smooth `2π`-periodic solutions `(w₁, w₂)` on `[-1, 1] × ℝ` of the
coupled non-axisymmetric 4D NHEK transverse horizon PDE system `nhekTransverseSpin2Op n w₁ w₂ = 0`
without assuming axisymmetry or pole boundary values in advance:

1. **Axisymmetry derivation (`nhekTransverseSpin2Op_axisymmetric`)**: via a pointwise divergence
   identity and monotonicity of the horizon boundary energy flux
   `J(y) = ∫₀^{2π} (1 - y²) (∂_y w₁ ∂_φ w₁ + ∂_y w₂ ∂_φ w₂) dφ` with automatic pole vanishing
   `J(-1) = J(1) = 0`, every solution satisfies `∂_φ w₁ = ∂_φ w₂ = 0` on `[-1, 1] × ℝ`.
2. **Order `n = 1` rigidity (`nhekTransverseSpin2Op_n1_eq_zero`)**: at `n = 1`, monotonicity of
   `M(y) = (1 - y²) u(y) u'(y)` forces `(w₁, w₂) = (0, 0)` identically on `[-1, 1] × ℝ`.
3. **All-order `n ≥ 2` 2D kernel classification (`nhekTransverseSpin2Op_higher_iff`)**: for every
   `n ≥ 2`, `nhekTransverseSpin2Op n w₁ w₂ = 0` on `(-1, 1) × ℝ` if and only if there exist unique
   `(c₁, c₂) ∈ ℝ²` such that `wᵢ(y, φ) = cᵢ (1 - y²) P_n''(y)` (`spin2LegendreMode n y`) on
   `[-1, 1] × ℝ`.
-/

@[expose] public section

noncomputable section

open Filter intervalIntegral MeasureTheory Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. 2D `(y, φ)` calculus bridge to `Vec4` and `2π`-periodicity -/

/-- Partial derivative `∂_y f(y, φ)` with respect to `y`. -/
def pderivY (f : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  deriv (fun s => f s φ) y

/-- Partial derivative `∂_φ f(y, φ)` with respect to `φ`. -/
def pderivPhi (f : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  deriv (fun s => f y s) φ

/-- Smoothness on `ℝ²` (`C^∞` in `(y, φ)` jointly). -/
def IsSmooth2D (f : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f)

/-- `2π`-periodicity in the azimuthal coordinate `φ`. -/
def IsPeriodic2Pi (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ y φ : ℝ, f y (φ + 2 * Real.pi) = f y φ

/-- Lift a 2D function `f(y, φ)` to `Vec4` via `(v, r, y, φ) ↦ f y φ`. -/
def lift2DVec4 (f : ℝ → ℝ → ℝ) (z : Vec4) : ℝ :=
  f (z 2) (z 3)

lemma contDiff_lift2DVec4 {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) :
    ContDiff ℝ (⊤ : ℕ∞) (lift2DVec4 f) := by
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 2, z 3)) :=
    (contDiff_coord4 2).prodMk (contDiff_coord4 3)
  exact hf.comp hpair

lemma contDiff_embed2DVec4 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 • basisVec4 2 + p.2 • basisVec4 3) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 • basisVec4 2) :=
    contDiff_fst.smul contDiff_const
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.2 • basisVec4 3) :=
    contDiff_snd.smul contDiff_const
  exact h1.add h2

lemma hasDerivAt_pderivY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (y φ : ℝ) :
    HasDerivAt (fun s => f s φ) (pderivY f y φ) y := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (s, φ)) :=
    contDiff_id.prodMk contDiff_const
  have hd : DifferentiableAt ℝ (fun s => f s φ) y :=
    ((hf.comp h1).differentiable (by simp)) y
  exact hd.hasDerivAt

lemma hasDerivAt_pderivPhi {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (y φ : ℝ) :
    HasDerivAt (fun s => f y s) (pderivPhi f y φ) φ := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (y, s)) :=
    contDiff_const.prodMk contDiff_id
  have hd : DifferentiableAt ℝ (fun s => f y s) φ :=
    ((hf.comp h1).differentiable (by simp)) φ
  exact hd.hasDerivAt

lemma pderiv4_lift2DVec4 {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (x : Vec4) (μ : Fin 4) :
    pderiv4 μ (lift2DVec4 f) x =
      if μ = 2 then pderivY f (x 2) (x 3)
      else if μ = 3 then pderivPhi f (x 2) (x 3)
      else 0 := by
  have hdf : DifferentiableAt ℝ (lift2DVec4 f) x :=
    ((contDiff_lift2DVec4 hf).differentiable (by simp)) x
  fin_cases μ
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hdf fun t => by simp [lift2DVec4, basisVec4_apply]
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact pderiv4_eq_zero_of_indep hdf fun t => by simp [lift2DVec4, basisVec4_apply]
  · simp only [Fin.reduceFinMk, Fin.isValue, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hdf ?_
    have hsh : (fun t : ℝ => lift2DVec4 f (x + t • basisVec4 2)) =
        fun t : ℝ => f (x 2 + t) (x 3) := by
      ext t; simp [lift2DVec4, basisVec4_apply]
    rw [hsh]
    have hd := hasDerivAt_pderivY hf (x 2) (x 3)
    have h0 : x 2 + id (0 : ℝ) = x 2 := by simp
    rw [← h0] at hd
    simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 2))
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    refine pderiv4_eq_of_hasDerivAt hdf ?_
    have hsh : (fun t : ℝ => lift2DVec4 f (x + t • basisVec4 3)) =
        fun t : ℝ => f (x 2) (x 3 + t) := by
      ext t; simp [lift2DVec4, basisVec4_apply]
    rw [hsh]
    have hd := hasDerivAt_pderivPhi hf (x 2) (x 3)
    have h0 : x 3 + id (0 : ℝ) = x 3 := by simp
    rw [← h0] at hd
    simpa [Function.comp_def] using hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 3))

lemma isSmooth2D_pderivY {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) :
    IsSmooth2D (pderivY f) := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 2 (lift2DVec4 f)) univ :=
    contDiffOn_pderiv4_top 2 isOpen_univ (contDiff_lift2DVec4 hf).contDiffOn
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (pderiv4 2 (lift2DVec4 f)) :=
    contDiffOn_univ.mp hp
  have heq : Function.uncurry (pderivY f) =
      (pderiv4 2 (lift2DVec4 f)) ∘ (fun p : ℝ × ℝ => p.1 • basisVec4 2 + p.2 • basisVec4 3) := by
    ext ⟨y, φ⟩
    simp [Function.comp_apply, pderiv4_lift2DVec4 hf, basisVec4_apply]
  unfold IsSmooth2D
  rw [heq]
  exact hcd.comp contDiff_embed2DVec4

lemma isSmooth2D_pderivPhi {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) :
    IsSmooth2D (pderivPhi f) := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 3 (lift2DVec4 f)) univ :=
    contDiffOn_pderiv4_top 3 isOpen_univ (contDiff_lift2DVec4 hf).contDiffOn
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (pderiv4 3 (lift2DVec4 f)) :=
    contDiffOn_univ.mp hp
  have heq : Function.uncurry (pderivPhi f) =
      (pderiv4 3 (lift2DVec4 f)) ∘ (fun p : ℝ × ℝ => p.1 • basisVec4 2 + p.2 • basisVec4 3) := by
    ext ⟨y, φ⟩
    simp [Function.comp_apply, pderiv4_lift2DVec4 hf, basisVec4_apply]
  unfold IsSmooth2D
  rw [heq]
  exact hcd.comp contDiff_embed2DVec4

lemma pderivY_pderivPhi_comm {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (y φ : ℝ) :
    pderivY (pderivPhi f) y φ = pderivPhi (pderivY f) y φ := by
  let x : Vec4 := y • basisVec4 2 + φ • basisVec4 3
  have hx2 : x 2 = y := by simp [x, basisVec4_apply]
  have hx3 : x 3 = φ := by simp [x, basisVec4_apply]
  have hcd2 : ContDiffAt ℝ 2 (lift2DVec4 f) x :=
    ((contDiff_lift2DVec4 hf).contDiffAt).of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  have hcomm := pderiv4_comm 2 3 hcd2
  have heq3 : pderiv4 3 (lift2DVec4 f) = lift2DVec4 (pderivPhi f) := by
    ext z; simp [pderiv4_lift2DVec4 hf, lift2DVec4]
  have heq2 : pderiv4 2 (lift2DVec4 f) = lift2DVec4 (pderivY f) := by
    ext z; simp [pderiv4_lift2DVec4 hf, lift2DVec4]
  rw [heq3, pderiv4_lift2DVec4 (isSmooth2D_pderivPhi hf) x 2,
      heq2, pderiv4_lift2DVec4 (isSmooth2D_pderivY hf) x 3] at hcomm
  simpa [hx2, hx3] using hcomm

lemma isPeriodic2Pi_pderivY {f : ℝ → ℝ → ℝ} (hper : IsPeriodic2Pi f) :
    IsPeriodic2Pi (pderivY f) := by
  intro y φ
  unfold pderivY
  have heq : (fun s => f s (φ + 2 * Real.pi)) = fun s => f s φ := by
    ext s; exact hper s φ
  rw [heq]

lemma isPeriodic2Pi_pderivPhi {f : ℝ → ℝ → ℝ} (hf : IsSmooth2D f) (hper : IsPeriodic2Pi f) :
    IsPeriodic2Pi (pderivPhi f) := by
  intro y φ
  have hd : HasDerivAt (fun s => f y (s + 2 * Real.pi)) (pderivPhi f y (φ + 2 * Real.pi)) φ := by
    have h1 := hasDerivAt_pderivPhi hf y (φ + 2 * Real.pi)
    have h0 : id φ + 2 * Real.pi = φ + 2 * Real.pi := by simp
    rw [← h0] at h1
    simpa [Function.comp_def] using h1.comp φ ((hasDerivAt_id φ).add_const (2 * Real.pi))
  have heq : (fun s => f y (s + 2 * Real.pi)) = fun s => f y s := by
    ext s; exact hper y s
  rw [heq] at hd
  exact hd.unique (hasDerivAt_pderivPhi hf y φ)

/-! ### 2. Parametric Leibniz rule on `[a, b]` for jointly continuous derivatives -/

lemma hasDerivAt_intervalIntegral_of_continuous {F F' : ℝ → ℝ → ℝ} (a b : ℝ)
    (hF : Continuous (Function.uncurry F))
    (hF' : Continuous (Function.uncurry F'))
    (hderiv : ∀ y φ : ℝ, HasDerivAt (fun s => F s φ) (F' y φ) y) (y₀ : ℝ) :
    HasDerivAt (fun y => ∫ φ in a..b, F y φ) (∫ φ in a..b, F' y₀ φ) y₀ := by
  let s : Set ℝ := Icc (y₀ - 1) (y₀ + 1)
  have hs_nhds : s ∈ nhds y₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hK_compact : IsCompact (s ×ˢ uIcc a b) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK_compact.exists_bound_of_continuousOn hF'.continuousOn
  have hFy_cont : ∀ y : ℝ, Continuous (F y) := fun y =>
    hF.comp (continuous_const.prodMk continuous_id)
  have hF'y_cont : Continuous (F' y₀) :=
    hF'.comp (continuous_const.prodMk continuous_id)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (bound := fun _ => C) hs_nhds ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y => (hFy_cont y).aestronglyMeasurable
  · exact (hFy_cont y₀).intervalIntegrable a b
  · exact hF'y_cont.aestronglyMeasurable
  · refine Eventually.of_forall fun φ hφ y hy => ?_
    exact hC (y, φ) ⟨hy, uIoc_subset_uIcc hφ⟩
  · exact continuous_const.intervalIntegrable a b
  · exact Eventually.of_forall fun φ _ y _ => hderiv y φ

lemma eq_zero_on_Icc_of_nonneg_of_intervalIntegral_eq_zero {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hg_cont : ContinuousOn g (Icc a b))
    (hg_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x)
    (hint : ∫ x in a..b, g x = 0) :
    ∀ x ∈ Icc a b, g x = 0 := by
  intro x hx
  by_contra hne
  have hpos_x : 0 < g x := lt_of_le_of_ne (hg_nonneg x hx) (Ne.symm hne)
  have hpos_int : 0 < ∫ t in a..b, g t :=
    intervalIntegral.integral_pos hab hg_cont
      (fun t ht => hg_nonneg t (Ioc_subset_Icc_self ht)) ⟨x, hx, hpos_x⟩
  linarith

/-! ### 3. Coupled non-axisymmetric spin-2 transverse horizon operator and axisymmetry derivation -/

/-- First component `L₁(w₁, w₂)(y, φ)` of the coupled non-axisymmetric 4D NHEK transverse horizon
operator at boost order `n`. -/
def nhekTransverseSpin2Op1 (n : ℕ) (w₁ w₂ : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  -((1 - y ^ 2) * pderivY (pderivY w₁) y φ - 2 * y * pderivY w₁ y φ) -
  ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2))) * pderivPhi (pderivPhi w₁) y φ -
  (2 * y * (3 - y ^ 2) / (1 - y ^ 2)) * pderivPhi w₂ y φ +
  (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * w₁ y φ +
  (2 * (n : ℝ) + 1) * pderivPhi w₁ y φ

/-- Second component `L₂(w₁, w₂)(y, φ)` of the coupled non-axisymmetric 4D NHEK transverse horizon
operator at boost order `n`. -/
def nhekTransverseSpin2Op2 (n : ℕ) (w₁ w₂ : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  -((1 - y ^ 2) * pderivY (pderivY w₂) y φ - 2 * y * pderivY w₂ y φ) -
  ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2))) * pderivPhi (pderivPhi w₂) y φ +
  (2 * y * (3 - y ^ 2) / (1 - y ^ 2)) * pderivPhi w₁ y φ +
  (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * w₂ y φ +
  (2 * (n : ℝ) + 1) * pderivPhi w₂ y φ

/-- Coupled non-axisymmetric 4D NHEK transverse horizon operator `(L₁, L₂)`. -/
def nhekTransverseSpin2Op (n : ℕ) (w₁ w₂ : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ × ℝ :=
  (nhekTransverseSpin2Op1 n w₁ w₂ y φ, nhekTransverseSpin2Op2 n w₁ w₂ y φ)

/-- Auxiliary periodic azimuthal flux density `G(y, φ)` in the transverse divergence identity. -/
def nhekAzimuthalFluxG (n : ℕ) (w₁ w₂ : ℝ → ℝ → ℝ) (y φ : ℝ) : ℝ :=
  ((1 - y ^ 2) / 2) * ((pderivY w₁ y φ) ^ 2 + (pderivY w₂ y φ) ^ 2) -
  ((1 / 2 : ℝ) * ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2)))) *
    ((pderivPhi w₁ y φ) ^ 2 + (pderivPhi w₂ y φ) ^ 2) +
  ((1 / 2 : ℝ) * (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1))) * ((w₁ y φ) ^ 2 + (w₂ y φ) ^ 2)

lemma hasDerivAt_one_sub_sq (y : ℝ) : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * y) y := by
  have h := (hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id y).pow 2)
  convert h using 1
  · ext s; simp
  · simp

lemma differentiable_deriv_of_contDiff_top {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u) :
    Differentiable ℝ (deriv u) :=
  ((hu.of_le (by simp : ((1 : ℕ∞) + 1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).deriv').differentiable (by simp)

lemma hasDerivAt_nhekAzimuthalFluxG {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂) (n : ℕ) (y φ : ℝ) :
    HasDerivAt (fun s => nhekAzimuthalFluxG n w₁ w₂ y s)
      ((1 - y ^ 2) * (pderivY w₁ y φ * pderivY (pderivPhi w₁) y φ +
          pderivY w₂ y φ * pderivY (pderivPhi w₂) y φ) -
       ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2))) *
          (pderivPhi w₁ y φ * pderivPhi (pderivPhi w₁) y φ +
           pderivPhi w₂ y φ * pderivPhi (pderivPhi w₂) y φ) +
       (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) *
          (w₁ y φ * pderivPhi w₁ y φ + w₂ y φ * pderivPhi w₂ y φ)) φ := by
  have h1y := hasDerivAt_pderivPhi (isSmooth2D_pderivY hw₁) y φ
  have h2y := hasDerivAt_pderivPhi (isSmooth2D_pderivY hw₂) y φ
  have h1p := hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hw₁) y φ
  have h2p := hasDerivAt_pderivPhi (isSmooth2D_pderivPhi hw₂) y φ
  have h1 := hasDerivAt_pderivPhi hw₁ y φ
  have h2 := hasDerivAt_pderivPhi hw₂ y φ
  rw [← pderivY_pderivPhi_comm hw₁ y φ] at h1y
  rw [← pderivY_pderivPhi_comm hw₂ y φ] at h2y
  unfold nhekAzimuthalFluxG
  have ha := (((h1y.fun_pow 2).fun_add (h2y.fun_pow 2)).const_mul ((1 - y ^ 2) / 2))
  have hb := (((h1p.fun_pow 2).fun_add (h2p.fun_pow 2)).const_mul
    ((1 / 2 : ℝ) * ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2)))))
  have hc := (((h1.fun_pow 2).fun_add (h2.fun_pow 2)).const_mul
    ((1 / 2 : ℝ) * (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1))))
  convert (ha.fun_sub hb).fun_add hc using 1
  simp; ring

/-- Pointwise divergence identity for the non-axisymmetric transverse horizon operator:
`∂_y [(1 - y²)(∂_y w₁ ∂_φ w₁ + ∂_y w₂ ∂_φ w₂)]
  = (2n + 1)((∂_φ w₁)² + (∂_φ w₂)²) + ∂_φ G(y, φ) - (L₁ ∂_φ w₁ + L₂ ∂_φ w₂)`. -/
lemma hasDerivAt_transverseEnergyIntegrand {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂) (y φ : ℝ) :
    HasDerivAt
      (fun s => (1 - s ^ 2) *
        (pderivY w₁ s φ * pderivPhi w₁ s φ + pderivY w₂ s φ * pderivPhi w₂ s φ))
      (((1 - y ^ 2) * pderivY (pderivY w₁) y φ - 2 * y * pderivY w₁ y φ) * pderivPhi w₁ y φ +
       ((1 - y ^ 2) * pderivY (pderivY w₂) y φ - 2 * y * pderivY w₂ y φ) * pderivPhi w₂ y φ +
       (1 - y ^ 2) * (pderivY w₁ y φ * pderivY (pderivPhi w₁) y φ +
          pderivY w₂ y φ * pderivY (pderivPhi w₂) y φ)) y := by
  have h1m := hasDerivAt_one_sub_sq y
  have h1yy := hasDerivAt_pderivY (isSmooth2D_pderivY hw₁) y φ
  have h2yy := hasDerivAt_pderivY (isSmooth2D_pderivY hw₂) y φ
  have h1yp := hasDerivAt_pderivY (isSmooth2D_pderivPhi hw₁) y φ
  have h2yp := hasDerivAt_pderivY (isSmooth2D_pderivPhi hw₂) y φ
  have hsum := (h1yy.fun_mul h1yp).fun_add (h2yy.fun_mul h2yp)
  convert h1m.fun_mul hsum using 1
  ring

/-- **Axisymmetry derivation theorem**: Every smooth `2π`-periodic solution `(w₁, w₂)` of
`nhekTransverseSpin2Op n w₁ w₂ = (0, 0)` on `(-1, 1) × ℝ` is automatically axisymmetric
(`∂_φ w₁ = ∂_φ w₂ = 0` and `wᵢ(y, φ) = wᵢ(y, 0)` on `[-1, 1] × ℝ`). -/
theorem nhekTransverseSpin2Op_axisymmetric {n : ℕ} {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂)
    (hper₁ : IsPeriodic2Pi w₁) (hper₂ : IsPeriodic2Pi w₂)
    (hsol : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, nhekTransverseSpin2Op n w₁ w₂ y φ = (0, 0)) :
    (∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, pderivPhi w₁ y φ = 0 ∧ pderivPhi w₂ y φ = 0) ∧
    (∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, w₁ y φ = w₁ y 0 ∧ w₂ y φ = w₂ y 0) := by
  let F : ℝ → ℝ → ℝ := fun y φ =>
    (1 - y ^ 2) * (pderivY w₁ y φ * pderivPhi w₁ y φ + pderivY w₂ y φ * pderivPhi w₂ y φ)
  let F' : ℝ → ℝ → ℝ := fun y φ =>
    ((1 - y ^ 2) * pderivY (pderivY w₁) y φ - 2 * y * pderivY w₁ y φ) * pderivPhi w₁ y φ +
    ((1 - y ^ 2) * pderivY (pderivY w₂) y φ - 2 * y * pderivY w₂ y φ) * pderivPhi w₂ y φ +
    (1 - y ^ 2) * (pderivY w₁ y φ * pderivY (pderivPhi w₁) y φ +
       pderivY w₂ y φ * pderivY (pderivPhi w₂) y φ)
  have hwy₁ := isSmooth2D_pderivY hw₁
  have hwy₂ := isSmooth2D_pderivY hw₂
  have hwp₁ := isSmooth2D_pderivPhi hw₁
  have hwp₂ := isSmooth2D_pderivPhi hw₂
  have hwyy₁ := isSmooth2D_pderivY hwy₁
  have hwyy₂ := isSmooth2D_pderivY hwy₂
  have hwyp₁ := isSmooth2D_pderivY hwp₁
  have hwyp₂ := isSmooth2D_pderivY hwp₂
  have hwpp₁ := isSmooth2D_pderivPhi hwp₁
  have hwpp₂ := isSmooth2D_pderivPhi hwp₂
  have hF_cont : Continuous (Function.uncurry F) := by
    have hc1 := hwy₁.continuous
    have hc2 := hwy₂.continuous
    have hc3 := hwp₁.continuous
    have hc4 := hwp₂.continuous
    change Continuous (fun p : ℝ × ℝ =>
      (1 - p.1 ^ 2) * (Function.uncurry (pderivY w₁) p * Function.uncurry (pderivPhi w₁) p +
        Function.uncurry (pderivY w₂) p * Function.uncurry (pderivPhi w₂) p))
    exact (continuous_const.sub (continuous_fst.pow 2)).mul ((hc1.mul hc3).add (hc2.mul hc4))
  have hF'_cont : Continuous (Function.uncurry F') := by
    have hc_y1 := hwy₁.continuous
    have hc_y2 := hwy₂.continuous
    have hc_p1 := hwp₁.continuous
    have hc_p2 := hwp₂.continuous
    have hc_yy1 := hwyy₁.continuous
    have hc_yy2 := hwyy₂.continuous
    have hc_yp1 := hwyp₁.continuous
    have hc_yp2 := hwyp₂.continuous
    change Continuous (fun p : ℝ × ℝ =>
      ((1 - p.1 ^ 2) * Function.uncurry (pderivY (pderivY w₁)) p -
          2 * p.1 * Function.uncurry (pderivY w₁) p) * Function.uncurry (pderivPhi w₁) p +
      ((1 - p.1 ^ 2) * Function.uncurry (pderivY (pderivY w₂)) p -
          2 * p.1 * Function.uncurry (pderivY w₂) p) * Function.uncurry (pderivPhi w₂) p +
      (1 - p.1 ^ 2) * (Function.uncurry (pderivY w₁) p *
          Function.uncurry (pderivY (pderivPhi w₁)) p +
        Function.uncurry (pderivY w₂) p * Function.uncurry (pderivY (pderivPhi w₂)) p))
    have h1my : Continuous (fun p : ℝ × ℝ => 1 - p.1 ^ 2) :=
      continuous_const.sub (continuous_fst.pow 2)
    have h2y : Continuous (fun p : ℝ × ℝ => 2 * p.1) := continuous_const.mul continuous_fst
    exact ((((h1my.mul hc_yy1).sub (h2y.mul hc_y1)).mul hc_p1).add
      (((h1my.mul hc_yy2).sub (h2y.mul hc_y2)).mul hc_p2)).add
      (h1my.mul ((hc_y1.mul hc_yp1).add (hc_y2.mul hc_yp2)))
  let J : ℝ → ℝ := fun y => ∫ φ in (0 : ℝ)..(2 * Real.pi), F y φ
  have hJ_deriv : ∀ y : ℝ, HasDerivAt J (∫ φ in (0 : ℝ)..(2 * Real.pi), F' y φ) y :=
    hasDerivAt_intervalIntegral_of_continuous 0 (2 * Real.pi) hF_cont hF'_cont
      (hasDerivAt_transverseEnergyIntegrand hw₁ hw₂)
  have hJ_cont : Continuous J :=
    (show Differentiable ℝ J from fun y => (hJ_deriv y).differentiableAt).continuous
  have hJ_neg_one : J (-1) = 0 := by
    simp [J, F]
  have hJ_one : J 1 = 0 := by
    simp [J, F]
  have hJ'_eq : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv J y = (2 * (n : ℝ) + 1) *
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ((pderivPhi w₁ y φ) ^ 2 + (pderivPhi w₂ y φ) ^ 2) := by
    intro y hy
    rw [(hJ_deriv y).deriv]
    let dG : ℝ → ℝ := fun φ =>
      (1 - y ^ 2) * (pderivY w₁ y φ * pderivY (pderivPhi w₁) y φ +
          pderivY w₂ y φ * pderivY (pderivPhi w₂) y φ) -
       ((1 + y ^ 2) ^ 2 / (4 * (1 - y ^ 2))) *
          (pderivPhi w₁ y φ * pderivPhi (pderivPhi w₁) y φ +
           pderivPhi w₂ y φ * pderivPhi (pderivPhi w₂) y φ) +
       (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) *
          (w₁ y φ * pderivPhi w₁ y φ + w₂ y φ * pderivPhi w₂ y φ)
    have hF'_split : ∀ φ : ℝ,
        F' y φ = (2 * (n : ℝ) + 1) * ((pderivPhi w₁ y φ) ^ 2 + (pderivPhi w₂ y φ) ^ 2) + dG φ := by
      intro φ
      have hs := hsol y hy φ
      have hL1 : nhekTransverseSpin2Op1 n w₁ w₂ y φ = 0 := congr_arg Prod.fst hs
      have hL2 : nhekTransverseSpin2Op2 n w₁ w₂ y φ = 0 := congr_arg Prod.snd hs
      unfold nhekTransverseSpin2Op1 at hL1
      unfold nhekTransverseSpin2Op2 at hL2
      dsimp only [F', dG]
      linear_combination -(pderivPhi w₁ y φ) * hL1 - (pderivPhi w₂ y φ) * hL2
    have hsq_cont : Continuous (fun φ => (pderivPhi w₁ y φ) ^ 2 + (pderivPhi w₂ y φ) ^ 2) :=
      ((hwp₁.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).add
        ((hwp₂.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
    have hdG_cont : Continuous dG := by
      have hc : Continuous (F' y) :=
        hF'_cont.comp (continuous_const.prodMk continuous_id)
      have hsub : dG = fun φ =>
          F' y φ - (2 * (n : ℝ) + 1) * ((pderivPhi w₁ y φ) ^ 2 + (pderivPhi w₂ y φ) ^ 2) := by
        ext φ; linarith [hF'_split φ]
      rw [hsub]
      exact hc.sub (continuous_const.mul hsq_cont)
    have hdG_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), dG φ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun φ => nhekAzimuthalFluxG n w₁ w₂ y φ)
        (fun φ _ => hasDerivAt_nhekAzimuthalFluxG hw₁ hw₂ n y φ)
        (hdG_cont.intervalIntegrable 0 (2 * Real.pi))]
      have hp_y1 := isPeriodic2Pi_pderivY hper₁ y 0
      have hp_y2 := isPeriodic2Pi_pderivY hper₂ y 0
      have hp_p1 := isPeriodic2Pi_pderivPhi hw₁ hper₁ y 0
      have hp_p2 := isPeriodic2Pi_pderivPhi hw₂ hper₂ y 0
      have hp_1 := hper₁ y 0
      have hp_2 := hper₂ y 0
      simp only [zero_add] at hp_y1 hp_y2 hp_p1 hp_p2 hp_1 hp_2
      unfold nhekAzimuthalFluxG
      rw [hp_y1, hp_y2, hp_p1, hp_p2, hp_1, hp_2, sub_self]
    have hrew : (fun φ => F' y φ) = fun φ =>
        (2 * (n : ℝ) + 1) * ((pderivPhi w₁ y φ) ^ 2 + (pderivPhi w₂ y φ) ^ 2) + dG φ :=
      funext hF'_split
    rw [hrew, intervalIntegral.integral_add
      ((hsq_cont.const_mul (2 * (n : ℝ) + 1)).intervalIntegrable 0 (2 * Real.pi))
      (hdG_cont.intervalIntegrable 0 (2 * Real.pi)),
      hdG_int, add_zero, intervalIntegral.integral_const_mul]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hJ_mono : MonotoneOn J (Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hJ_cont.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun y _ => (hJ_deriv y).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      rw [hJ'_eq y hy]
      refine mul_nonneg (by positivity)
        (intervalIntegral.integral_nonneg (le_of_lt h2pi_pos) fun φ _ => ?_)
      positivity
  have hJ_zero : ∀ y ∈ Icc (-1 : ℝ) 1, J y = 0 := by
    intro y hy
    have hle1 : J (-1) ≤ J y := hJ_mono ⟨le_rfl, by norm_num⟩ hy hy.1
    have hle2 : J y ≤ J 1 := hJ_mono hy ⟨by norm_num, le_rfl⟩ hy.2
    linarith [hJ_neg_one, hJ_one]
  have hphi_zero_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      pderivPhi w₁ y φ = 0 ∧ pderivPhi w₂ y φ = 0 := by
    intro y hy φ
    have hJ_ev : J =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hJ_zero s (Ioo_subset_Icc_self hs)
    have hdJ0 : deriv J y = 0 := by
      rw [hJ_ev.deriv_eq, deriv_const]
    rw [hJ'_eq y hy] at hdJ0
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    have hint0 : ∫ s in (0 : ℝ)..(2 * Real.pi), ((pderivPhi w₁ y s) ^ 2 + (pderivPhi w₂ y s) ^ 2) =
        0 := by
      rcases mul_eq_zero.mp hdJ0 with h1 | h2
      · linarith
      · exact h2
    have hsq_cont : Continuous (fun s => (pderivPhi w₁ y s) ^ 2 + (pderivPhi w₂ y s) ^ 2) :=
      ((hwp₁.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).add
        ((hwp₂.continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
    have hsq_zero : ∀ s ∈ Icc (0 : ℝ) (2 * Real.pi),
        (pderivPhi w₁ y s) ^ 2 + (pderivPhi w₂ y s) ^ 2 = 0 :=
      eq_zero_on_Icc_of_nonneg_of_intervalIntegral_eq_zero h2pi_pos hsq_cont.continuousOn
        (fun s _ => by positivity) hint0
    -- Extend from `[0, 2π]` to all `φ ∈ ℝ` by `2π`-periodicity of `pderivPhi wᵢ`
    let k : ℤ := ⌊φ / (2 * Real.pi)⌋
    let φ₀ : ℝ := φ - (k : ℝ) * (2 * Real.pi)
    have hφ₀_mem : φ₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      constructor
      · have hle := Int.floor_le (φ / (2 * Real.pi))
        have := (le_div_iff₀ h2pi_pos).mp hle
        dsimp only [φ₀, k]; linarith
      · have hlt := Int.lt_floor_add_one (φ / (2 * Real.pi))
        have := (div_lt_iff₀ h2pi_pos).mp hlt
        dsimp only [φ₀, k]; linarith
    have hper_nat : ∀ (g : ℝ → ℝ → ℝ), IsPeriodic2Pi g → ∀ (s : ℝ) (m : ℕ),
        g y (s + (m : ℝ) * (2 * Real.pi)) = g y s := by
      intro g hg s m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hstep : s + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) =
            (s + (m : ℝ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
        rw [hstep, hg, ihm]
    have hper_int : ∀ (g : ℝ → ℝ → ℝ), IsPeriodic2Pi g → ∀ m : ℤ,
        g y (φ₀ + (m : ℝ) * (2 * Real.pi)) = g y φ₀ := by
      intro g hg m
      cases m with
      | ofNat m =>
        simpa using hper_nat g hg φ₀ m
      | negSucc m =>
        have hrev := hper_nat g hg (φ₀ + (Int.negSucc m : ℝ) * (2 * Real.pi)) (m + 1)
        have hcancel : (φ₀ + (Int.negSucc m : ℝ) * (2 * Real.pi)) +
            ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = φ₀ := by
          simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
          ring
        rw [hcancel] at hrev
        exact hrev.symm
    have hφ_eq : φ = φ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp only [φ₀]; ring
    have h1_shift : pderivPhi w₁ y φ = pderivPhi w₁ y φ₀ := by
      rw [hφ_eq]; exact hper_int (pderivPhi w₁) (isPeriodic2Pi_pderivPhi hw₁ hper₁) k
    have h2_shift : pderivPhi w₂ y φ = pderivPhi w₂ y φ₀ := by
      rw [hφ_eq]; exact hper_int (pderivPhi w₂) (isPeriodic2Pi_pderivPhi hw₂ hper₂) k
    have h0 := hsq_zero φ₀ hφ₀_mem
    have h1_0 : pderivPhi w₁ y φ₀ = 0 := by
      nlinarith [sq_nonneg (pderivPhi w₁ y φ₀), sq_nonneg (pderivPhi w₂ y φ₀)]
    have h2_0 : pderivPhi w₂ y φ₀ = 0 := by
      nlinarith [sq_nonneg (pderivPhi w₁ y φ₀), sq_nonneg (pderivPhi w₂ y φ₀)]
    exact ⟨h1_shift.trans h1_0, h2_shift.trans h2_0⟩
  have hext_Icc : ∀ (g : ℝ → ℝ), Continuous g → (∀ y ∈ Ioo (-1 : ℝ) 1, g y = 0) →
      ∀ y ∈ Icc (-1 : ℝ) 1, g y = 0 := by
    intro g hg hIoo y hy
    by_contra hne
    have hopen : IsOpen {s : ℝ | g s ≠ 0} := isOpen_ne_fun hg continuous_const
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen y hne
    let z : ℝ := if y ≤ 0 then min 0 (y + δ / 2) else max 0 (y - δ / 2)
    have hz_Ioo : z ∈ Ioo (-1 : ℝ) 1 := by
      dsimp only [z]
      split_ifs with hle
      · constructor
        · have : -1 < y + δ / 2 := by linarith [hy.1]
          exact lt_min (by norm_num) this
        · exact lt_of_le_of_lt (min_le_left _ _) zero_lt_one
      · constructor
        · exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (le_max_left _ _)
        · have : y - δ / 2 < 1 := by linarith [hy.2]
          exact max_lt zero_lt_one this
    have hz_ball : z ∈ Metric.ball y δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      dsimp only [z]
      split_ifs with hle
      · rcases min_cases 0 (y + δ / 2) with ⟨hmin, h1⟩ | ⟨hmin, h2⟩
        · rw [hmin, abs_lt]; constructor <;> linarith
        · rw [hmin, abs_lt]; constructor <;> linarith
      · have hgt : 0 < y := not_le.mp hle
        rcases max_cases 0 (y - δ / 2) with ⟨hmax, h1⟩ | ⟨hmax, h2⟩
        · rw [hmax, abs_lt]; constructor <;> linarith
        · rw [hmax, abs_lt]; constructor <;> linarith
    exact hball hz_ball (hIoo z hz_Ioo)
  have hphi_zero : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      pderivPhi w₁ y φ = 0 ∧ pderivPhi w₂ y φ = 0 := by
    intro y hy φ
    refine ⟨hext_Icc (fun s => pderivPhi w₁ s φ)
        (hwp₁.continuous.comp (continuous_id.prodMk continuous_const))
        (fun s hs => (hphi_zero_Ioo s hs φ).1) y hy,
      hext_Icc (fun s => pderivPhi w₂ s φ)
        (hwp₂.continuous.comp (continuous_id.prodMk continuous_const))
        (fun s hs => (hphi_zero_Ioo s hs φ).2) y hy⟩
  refine ⟨hphi_zero, ?_⟩
  have hconst_phi : ∀ (w : ℝ → ℝ → ℝ), IsSmooth2D w →
      (∀ φ : ℝ, pderivPhi w = pderivPhi w) →
      ∀ y ∈ Icc (-1 : ℝ) 1, (∀ φ : ℝ, pderivPhi w y φ = 0) → ∀ φ : ℝ, w y φ = w y 0 := by
    intro w hw _ y hy h0 φ
    let a : ℝ := min φ 0
    let b : ℝ := max φ 0
    have hw_cont : ContinuousOn (fun s => w y s) (Icc a b) :=
      (hw.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hw_diff : DifferentiableOn ℝ (fun s => w y s) (interior (Icc a b)) :=
      fun s _ => (hasDerivAt_pderivPhi hw y s).differentiableAt.differentiableWithinAt
    have hderiv0 : ∀ s ∈ interior (Icc a b), deriv (fun t => w y t) s = 0 := by
      intro s _; exact h0 s
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc a b) hw_cont hw_diff fun s hs => by
      rw [hderiv0 s hs]
    have hanti := antitoneOn_of_deriv_nonpos (convex_Icc a b) hw_cont hw_diff fun s hs => by
      rw [hderiv0 s hs]
    have hab : a ≤ b := le_trans (min_le_left φ 0) (le_max_left φ 0)
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have heq_ab : w y a = w y b := le_antisymm (hmono ha_mem hb_mem hab) (hanti ha_mem hb_mem hab)
    rcases le_total φ 0 with hle | hge
    · have ha : a = φ := min_eq_left hle
      have hb : b = 0 := max_eq_right hle
      simpa [ha, hb] using heq_ab
    · have ha : a = 0 := min_eq_right hge
      have hb : b = φ := max_eq_left hge
      simpa [ha, hb] using heq_ab.symm
  intro y hy φ
  exact ⟨hconst_phi w₁ hw₁ (fun _ => rfl) y hy (fun s => (hphi_zero y hy s).1) φ,
    hconst_phi w₂ hw₂ (fun _ => rfl) y hy (fun s => (hphi_zero y hy s).2) φ⟩

/-! ### 4. 1D radial spin-2 ODE and full 2D non-axisymmetric kernel classification -/

lemma eq_zero_on_Icc_of_eq_zero_on_Ioo_cont {g : ℝ → ℝ}
    (hg : Continuous g) (hIoo : ∀ y ∈ Ioo (-1 : ℝ) 1, g y = 0) :
    ∀ y ∈ Icc (-1 : ℝ) 1, g y = 0 := by
  intro y hy
  by_contra hne
  have hopen : IsOpen {s : ℝ | g s ≠ 0} := isOpen_ne_fun hg continuous_const
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen y hne
  let z : ℝ := if y ≤ 0 then min 0 (y + δ / 2) else max 0 (y - δ / 2)
  have hz_Ioo : z ∈ Ioo (-1 : ℝ) 1 := by
    dsimp only [z]
    split_ifs with hle
    · constructor
      · exact lt_min (by norm_num) (by linarith [hy.1])
      · exact lt_of_le_of_lt (min_le_left _ _) zero_lt_one
    · constructor
      · exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (le_max_left _ _)
      · exact max_lt zero_lt_one (by linarith [hy.2])
  have hz_ball : z ∈ Metric.ball y δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    dsimp only [z]
    split_ifs with hle
    · rcases min_cases 0 (y + δ / 2) with ⟨hmin, h1⟩ | ⟨hmin, h2⟩ <;>
        (rw [hmin, abs_lt]; constructor <;> linarith)
    · have hgt : 0 < y := not_le.mp hle
      rcases max_cases 0 (y - δ / 2) with ⟨hmax, h1⟩ | ⟨hmax, h2⟩ <;>
        (rw [hmax, abs_lt]; constructor <;> linarith)
  exact hball hz_ball (hIoo z hz_Ioo)

/-- 1D radial spin-2 Sturm–Liouville ODE on `(-1, 1)` at boost order `n`. -/
def SatisfiesSpin2RadialODE (n : ℕ) (u : ℝ → ℝ) : Prop :=
  ∀ y ∈ Ioo (-1 : ℝ) 1,
    -((1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y) +
      (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * u y = 0

lemma satisfiesSpin2RadialODE_spin2LegendreMode (n : ℕ) :
    SatisfiesSpin2RadialODE n (spin2LegendreMode n) := by
  intro y hy
  have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
  have hode := spin2LegendreMode_ode n h1y
  have hw_cd : ContDiff ℝ (⊤ : ℕ∞) (spin2LegendreMode n) := contDiff_spin2LegendreMode n
  have hd2 : Differentiable ℝ (deriv (spin2LegendreMode n)) :=
    differentiable_deriv_of_contDiff_top hw_cd
  have hprod : HasDerivAt (fun t => (1 - t ^ 2) * deriv (spin2LegendreMode n) t)
      ((-2 * y) * deriv (spin2LegendreMode n) y +
        (1 - y ^ 2) * deriv (deriv (spin2LegendreMode n)) y) y :=
    (hasDerivAt_one_sub_sq y).mul (hd2 y).hasDerivAt
  rw [hprod.deriv] at hode
  linarith

/-- Order `n = 1` 1D radial rigidity: every smooth solution of `SatisfiesSpin2RadialODE 1 u`
vanishes identically on `[-1, 1]`. -/
lemma spin2RadialODE_n1_eq_zero {u : ℝ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hode : SatisfiesSpin2RadialODE 1 u) :
    ∀ y ∈ Icc (-1 : ℝ) 1, u y = 0 := by
  have hd1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hd2 : Differentiable ℝ (deriv u) := differentiable_deriv_of_contDiff_top hu
  let M : ℝ → ℝ := fun y => (1 - y ^ 2) * u y * deriv u y
  have hM_deriv : ∀ y : ℝ, HasDerivAt M
      (((1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y) * u y +
        (1 - y ^ 2) * (deriv u y) ^ 2) y := by
    intro y
    convert (((hasDerivAt_one_sub_sq y).fun_mul (hd1 y).hasDerivAt).fun_mul
      (hd2 y).hasDerivAt) using 1
    ring
  have hM_cont : Continuous M :=
    (show Differentiable ℝ M from fun y => (hM_deriv y).differentiableAt).continuous
  have hM'_eq : ∀ y ∈ Ioo (-1 : ℝ) 1,
      deriv M y = (2 * (1 + y ^ 2) / (1 - y ^ 2)) * (u y) ^ 2 + (1 - y ^ 2) * (deriv u y) ^ 2 := by
    intro y hy
    have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
    rw [(hM_deriv y).deriv]
    have ho := hode y hy
    push_cast at ho
    have hrew : (1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y =
        (4 / (1 - y ^ 2) - 2) * u y := by linarith
    rw [hrew]
    field_simp [h1y]
    ring
  have hM_mono : MonotoneOn M (Icc (-1 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hM_cont.continuousOn ?_ ?_
    · rw [interior_Icc]
      exact fun y _ => (hM_deriv y).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
      rw [hM'_eq y hy]
      positivity
  have hM_zero : ∀ y ∈ Icc (-1 : ℝ) 1, M y = 0 := by
    intro y hy
    have h1 : M (-1) = 0 := by simp [M]
    have h2 : M 1 = 0 := by simp [M]
    have hle1 : M (-1) ≤ M y := hM_mono ⟨le_rfl, by norm_num⟩ hy hy.1
    have hle2 : M y ≤ M 1 := hM_mono hy ⟨by norm_num, le_rfl⟩ hy.2
    linarith
  have hu_Ioo : ∀ y ∈ Ioo (-1 : ℝ) 1, u y = 0 := by
    intro y hy
    have h1y_pos : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have hM_ev : M =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
      exact hM_zero s (Ioo_subset_Icc_self hs)
    have hdM0 : deriv M y = 0 := by rw [hM_ev.deriv_eq, deriv_const]
    rw [hM'_eq y hy] at hdM0
    have hcoef_pos : 0 < 2 * (1 + y ^ 2) / (1 - y ^ 2) := by positivity
    have hterm2_nn : 0 ≤ (1 - y ^ 2) * (deriv u y) ^ 2 := by positivity
    have hterm1_le : (2 * (1 + y ^ 2) / (1 - y ^ 2)) * (u y) ^ 2 ≤ 0 := by linarith
    have husq : (u y) ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hterm1_le hcoef_pos
    nlinarith [sq_nonneg (u y)]
  exact eq_zero_on_Icc_of_eq_zero_on_Ioo_cont hu.continuous hu_Ioo

/-- Higher-order (`n ≥ 2`) 1D radial classification: every smooth solution of
`SatisfiesSpin2RadialODE n u` is a unique scalar multiple of `spin2LegendreMode n` on `[-1, 1]`. -/
lemma spin2RadialODE_higher_eq_mode {n : ℕ} (hn : 2 ≤ n) {u : ℝ → ℝ}
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hode : SatisfiesSpin2RadialODE n u) :
    ∃! c : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, u y = c * spin2LegendreMode n y := by
  let wn : ℝ → ℝ := spin2LegendreMode n
  have hwn_cd : ContDiff ℝ (⊤ : ℕ∞) wn := contDiff_spin2LegendreMode n
  have hwn_ode : SatisfiesSpin2RadialODE n wn := satisfiesSpin2RadialODE_spin2LegendreMode n
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hu2 : Differentiable ℝ (deriv u) := differentiable_deriv_of_contDiff_top hu
  have hw1 : Differentiable ℝ wn := hwn_cd.differentiable (by simp)
  have hw2 : Differentiable ℝ (deriv wn) := differentiable_deriv_of_contDiff_top hwn_cd
  -- Step 1: Wronskian `W(y) = (1 - y²)(w_n(y) u'(y) - w_n'(y) u(y))` vanishes on `[-1, 1]`.
  let W : ℝ → ℝ := fun y => (1 - y ^ 2) * (wn y * deriv u y - deriv wn y * u y)
  have hW_deriv : ∀ y : ℝ, HasDerivAt W
      (wn y * ((1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y) -
       u y * ((1 - y ^ 2) * deriv (deriv wn) y - 2 * y * deriv wn y)) y := by
    intro y
    have hinner := ((hw1 y).hasDerivAt.fun_mul (hu2 y).hasDerivAt).fun_sub
      ((hw2 y).hasDerivAt.fun_mul (hu1 y).hasDerivAt)
    convert (hasDerivAt_one_sub_sq y).fun_mul hinner using 1
    ring
  have hW'_zero : ∀ y ∈ Ioo (-1 : ℝ) 1, deriv W y = 0 := by
    intro y hy
    rw [(hW_deriv y).deriv]
    have h1 := hode y hy
    have h2 := hwn_ode y hy
    have hr1 : (1 - y ^ 2) * deriv (deriv u) y - 2 * y * deriv u y =
        (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * u y := by linarith
    have hr2 : (1 - y ^ 2) * deriv (deriv wn) y - 2 * y * deriv wn y =
        (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * wn y := by linarith
    rw [hr1, hr2]; ring
  have hW_cont : ContinuousOn W (Icc (-1 : ℝ) 1) :=
    (show Differentiable ℝ W from fun y => (hW_deriv y).differentiableAt).continuous.continuousOn
  have hW_diff : DifferentiableOn ℝ W (interior (Icc (-1 : ℝ) 1)) :=
    fun y _ => (hW_deriv y).differentiableAt.differentiableWithinAt
  have hW_mono : MonotoneOn W (Icc (-1 : ℝ) 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-1) 1) hW_cont hW_diff fun y hy => by
      rw [interior_Icc] at hy; rw [hW'_zero y hy]
  have hW_anti : AntitoneOn W (Icc (-1 : ℝ) 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (-1) 1) hW_cont hW_diff fun y hy => by
      rw [interior_Icc] at hy; rw [hW'_zero y hy]
  have hW_zero : ∀ y ∈ Icc (-1 : ℝ) 1, W y = 0 := by
    intro y hy
    have hW_m1 : W (-1) = 0 := by simp [W]
    have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have hle1 : W (-1) ≤ W y := hW_mono hm1 hy hy.1
    have hle2 : W y ≤ W (-1) := hW_anti hm1 hy hy.1
    linarith
  -- Step 2: Pick interior point `y₀ ∈ (-1, 1)` where `w_n(y₀) > 0` and kill both initial data.
  obtain ⟨y₀, hy₀, hwn_pos⟩ := spin2LegendreMode_exists_pos_on_Ioo hn
  have hwn_ne : wn y₀ ≠ 0 := ne_of_gt hwn_pos
  let c : ℝ := u y₀ / wn y₀
  refine ⟨c, ?_, ?_⟩
  · let v : ℝ → ℝ := fun y => u y - c * wn y
    have hv_cd : ContDiff ℝ (⊤ : ℕ∞) v := hu.sub (contDiff_const.mul hwn_cd)
    have hv1 : Differentiable ℝ v := hv_cd.differentiable (by simp)
    have hv2 : Differentiable ℝ (deriv v) := differentiable_deriv_of_contDiff_top hv_cd
    have hv_y0 : v y₀ = 0 := by
      dsimp only [v, c]; field_simp [hwn_ne]; ring
    have hdv_eq : ∀ y : ℝ, deriv v y = deriv u y - c * deriv wn y := fun y =>
      (((hu1 y).hasDerivAt).fun_sub (((hw1 y).hasDerivAt).const_mul c)).deriv
    have hddv_eq : ∀ y : ℝ, deriv (deriv v) y = deriv (deriv u) y - c * deriv (deriv wn) y := by
      intro y
      have heq : deriv v = fun s => deriv u s - c * deriv wn s := funext hdv_eq
      rw [heq]
      exact (((hu2 y).hasDerivAt).fun_sub (((hw2 y).hasDerivAt).const_mul c)).deriv
    have hdv_y0 : deriv v y₀ = 0 := by
      rw [hdv_eq y₀]
      have hWy0 : W y₀ = 0 := hW_zero y₀ (Ioo_subset_Icc_self hy₀)
      have h1y0 : 1 - y₀ ^ 2 ≠ 0 := by nlinarith [hy₀.1, hy₀.2]
      dsimp only [W, c] at hWy0 ⊢
      have hinner0 : wn y₀ * deriv u y₀ - deriv wn y₀ * u y₀ = 0 :=
        (mul_eq_zero.mp hWy0).resolve_left h1y0
      field_simp [hwn_ne]
      linarith
    have hv_ode : ∀ y ∈ Ioo (-1 : ℝ) 1,
        deriv (deriv v) y =
          (2 * y / (1 - y ^ 2)) * deriv v y +
            ((4 - (n : ℝ) * ((n : ℝ) + 1) * (1 - y ^ 2)) / (1 - y ^ 2) ^ 2) * v y := by
      intro y hy
      have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy.1, hy.2]
      have h1 := hode y hy
      have h2 := hwn_ode y hy
      rw [hddv_eq y, hdv_eq y]
      dsimp only [v]
      have hlin : -((1 - y ^ 2) * (deriv (deriv u) y - c * deriv (deriv wn) y) -
            2 * y * (deriv u y - c * deriv wn y)) +
          (4 / (1 - y ^ 2) - (n : ℝ) * ((n : ℝ) + 1)) * (u y - c * wn y) = 0 := by
        linear_combination h1 - c * h2
      field_simp [h1y] at hlin ⊢
      linarith
    -- Step 3: Exponential Gronwall energy monotonicity on compact `[min y₀ y₁, max y₀ y₁] ⊂ (-1, 1)`.
    have hv_Ioo : ∀ y₁ ∈ Ioo (-1 : ℝ) 1, v y₁ = 0 := by
      intro y₁ hy₁
      let a : ℝ := min y₀ y₁
      let b : ℝ := max y₀ y₁
      have ha_gt : -1 < a := lt_min hy₀.1 hy₁.1
      have hb_lt : b < 1 := max_lt hy₀.2 hy₁.2
      have hsub_Ioo : Icc a b ⊆ Ioo (-1 : ℝ) 1 := fun y hy =>
        ⟨lt_of_lt_of_le ha_gt hy.1, lt_of_le_of_lt hy.2 hb_lt⟩
      let p : ℝ → ℝ := fun y => 2 * y / (1 - y ^ 2)
      let q : ℝ → ℝ := fun y => (4 - (n : ℝ) * ((n : ℝ) + 1) * (1 - y ^ 2)) / (1 - y ^ 2) ^ 2
      have hp_cont : ContinuousOn p (Icc a b) := by
        refine (continuousOn_const.mul continuousOn_id).div
          (continuousOn_const.sub (continuousOn_id.pow 2)) fun y hy => ?_
        have hy' := hsub_Ioo hy
        nlinarith [hy'.1, hy'.2]
      have hq_cont : ContinuousOn q (Icc a b) := by
        refine (continuousOn_const.sub (continuousOn_const.mul
          (continuousOn_const.sub (continuousOn_id.pow 2)))).div
          ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2) fun y hy => ?_
        have hy' := hsub_Ioo hy
        have h1y : 1 - y ^ 2 ≠ 0 := by nlinarith [hy'.1, hy'.2]
        exact pow_ne_zero 2 h1y
      obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
      obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn hq_cont
      let K : ℝ := max (max Cp Cq) 0
      have hK_nn : 0 ≤ K := le_max_right _ _
      have hp_le : ∀ y ∈ Icc a b, |p y| ≤ K := fun y hy =>
        le_trans (by simpa [Real.norm_eq_abs] using hCp y hy)
          (le_trans (le_max_left Cp Cq) (le_max_left _ 0))
      have hq_le : ∀ y ∈ Icc a b, |q y| ≤ K := fun y hy =>
        le_trans (by simpa [Real.norm_eq_abs] using hCq y hy)
          (le_trans (le_max_right Cp Cq) (le_max_left _ 0))
      let E : ℝ → ℝ := fun y => (v y) ^ 2 + (deriv v y) ^ 2
      have hE_y0 : E y₀ = 0 := by simp [E, hv_y0, hdv_y0]
      have hE_nn : ∀ y : ℝ, 0 ≤ E y := fun y => by dsimp only [E]; positivity
      have hE_deriv : ∀ y : ℝ,
          HasDerivAt E (2 * v y * deriv v y + 2 * deriv v y * deriv (deriv v) y) y := by
        intro y
        convert (((hv1 y).hasDerivAt.fun_pow 2).fun_add ((hv2 y).hasDerivAt.fun_pow 2)) using 1
        simp
      let L : ℝ := 1 + 3 * K
      have hE'_bound : ∀ y ∈ Icc a b, |deriv E y| ≤ L * E y := by
        intro y hy
        rw [(hE_deriv y).deriv, hv_ode y (hsub_Ioo hy)]
        change |2 * v y * deriv v y + 2 * deriv v y * (p y * deriv v y + q y * v y)| ≤
          (1 + 3 * K) * ((v y) ^ 2 + (deriv v y) ^ 2)
        have htri : |2 * v y * deriv v y + 2 * deriv v y * (p y * deriv v y + q y * v y)| ≤
            |2 * v y * deriv v y| + |p y| * (2 * (deriv v y) ^ 2) +
              |q y| * |2 * v y * deriv v y| := by
          have h1 : 2 * v y * deriv v y + 2 * deriv v y * (p y * deriv v y + q y * v y) =
              (2 * v y * deriv v y + p y * (2 * (deriv v y) ^ 2)) +
                q y * (2 * v y * deriv v y) := by ring
          rw [h1]
          have ha1 := abs_add_le (2 * v y * deriv v y + p y * (2 * (deriv v y) ^ 2))
            (q y * (2 * v y * deriv v y))
          have ha2 := abs_add_le (2 * v y * deriv v y) (p y * (2 * (deriv v y) ^ 2))
          rw [abs_mul (q y) (2 * v y * deriv v y)] at ha1
          rw [abs_mul (p y) (2 * (deriv v y) ^ 2),
              abs_of_nonneg (by positivity : 0 ≤ 2 * (deriv v y) ^ 2)] at ha2
          linarith
        have hamgm : |2 * v y * deriv v y| ≤ (v y) ^ 2 + (deriv v y) ^ 2 := by
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (v y + deriv v y), sq_nonneg (v y - deriv v y)]
        have hp_b := hp_le y hy
        have hq_b := hq_le y hy
        nlinarith [sq_nonneg (v y), sq_nonneg (deriv v y), abs_nonneg (2 * v y * deriv v y)]
      rcases le_total y₀ y₁ with hle | hge
      · -- Case `y₀ ≤ y₁`: `e^{-L(y - y₀)} E(y)` is antitone on `[y₀, y₁] = [a, b]`.
        have ha_eq : a = y₀ := min_eq_left hle
        have hb_eq : b = y₁ := max_eq_right hle
        let Φ : ℝ → ℝ := fun y => Real.exp (-L * (y - y₀)) * E y
        have hΦ_deriv : ∀ y : ℝ,
            HasDerivAt Φ (Real.exp (-L * (y - y₀)) * (deriv E y - L * E y)) y := by
          intro y
          have hexp : HasDerivAt (fun s => Real.exp (-L * (s - y₀)))
              (Real.exp (-L * (y - y₀)) * (-L)) y := by
            have hlin : HasDerivAt (fun s => -L * (s - y₀)) (-L) y := by
              simpa using (((hasDerivAt_id y).sub_const y₀).const_mul (-L))
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (-L * (y - y₀))).comp y hlin
          convert hexp.fun_mul (hE_deriv y) using 1
          rw [(hE_deriv y).deriv]; ring
        have hΦ_anti : AntitoneOn Φ (Icc a b) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
            (fun y _ => (hΦ_deriv y).continuousAt.continuousWithinAt)
            (fun y _ => (hΦ_deriv y).differentiableAt.differentiableWithinAt) ?_
          intro y hy
          have hy_Icc : y ∈ Icc a b := interior_subset hy
          rw [(hΦ_deriv y).deriv]
          have hb1 : deriv E y ≤ L * E y := (abs_le.mp (hE'_bound y hy_Icc)).2
          exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
        have hle_Φ : Φ y₁ ≤ Φ y₀ := by
          have hy0_mem : y₀ ∈ Icc a b := by rw [ha_eq, hb_eq]; exact ⟨le_rfl, hle⟩
          have hy1_mem : y₁ ∈ Icc a b := by rw [ha_eq, hb_eq]; exact ⟨hle, le_rfl⟩
          exact hΦ_anti hy0_mem hy1_mem hle
        have hΦ0 : Φ y₀ = 0 := by simp [Φ, hE_y0]
        have hΦ1_nn : 0 ≤ Φ y₁ := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn y₁)
        have hΦ1_zero : Φ y₁ = 0 := by linarith
        have hEy1 : E y₁ = 0 := (mul_eq_zero.mp hΦ1_zero).resolve_left (ne_of_gt (Real.exp_pos _))
        dsimp only [E] at hEy1
        nlinarith [sq_nonneg (v y₁), sq_nonneg (deriv v y₁)]
      · -- Case `y₁ ≤ y₀`: `e^{L(y - y₀)} E(y)` is monotone on `[y₁, y₀] = [a, b]`.
        have ha_eq : a = y₁ := min_eq_right hge
        have hb_eq : b = y₀ := max_eq_left hge
        let Ψ : ℝ → ℝ := fun y => Real.exp (L * (y - y₀)) * E y
        have hΨ_deriv : ∀ y : ℝ,
            HasDerivAt Ψ (Real.exp (L * (y - y₀)) * (deriv E y + L * E y)) y := by
          intro y
          have hexp : HasDerivAt (fun s => Real.exp (L * (s - y₀)))
              (Real.exp (L * (y - y₀)) * L) y := by
            have hlin : HasDerivAt (fun s => L * (s - y₀)) L y := by
              simpa using (((hasDerivAt_id y).sub_const y₀).const_mul L)
            simpa [Function.comp_def] using (Real.hasDerivAt_exp (L * (y - y₀))).comp y hlin
          convert hexp.fun_mul (hE_deriv y) using 1
          rw [(hE_deriv y).deriv]; ring
        have hΨ_mono : MonotoneOn Ψ (Icc a b) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
            (fun y _ => (hΨ_deriv y).continuousAt.continuousWithinAt)
            (fun y _ => (hΨ_deriv y).differentiableAt.differentiableWithinAt) ?_
          intro y hy
          have hy_Icc : y ∈ Icc a b := interior_subset hy
          rw [(hΨ_deriv y).deriv]
          have hb1 : -(L * E y) ≤ deriv E y := (abs_le.mp (hE'_bound y hy_Icc)).1
          exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
        have hle_Ψ : Ψ y₁ ≤ Ψ y₀ := by
          have hy1_mem : y₁ ∈ Icc a b := by rw [ha_eq, hb_eq]; exact ⟨le_rfl, hge⟩
          have hy0_mem : y₀ ∈ Icc a b := by rw [ha_eq, hb_eq]; exact ⟨hge, le_rfl⟩
          exact hΨ_mono hy1_mem hy0_mem hge
        have hΨ0 : Ψ y₀ = 0 := by simp [Ψ, hE_y0]
        have hΨ1_nn : 0 ≤ Ψ y₁ := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nn y₁)
        have hΨ1_zero : Ψ y₁ = 0 := by linarith
        have hEy1 : E y₁ = 0 := (mul_eq_zero.mp hΨ1_zero).resolve_left (ne_of_gt (Real.exp_pos _))
        dsimp only [E] at hEy1
        nlinarith [sq_nonneg (v y₁), sq_nonneg (deriv v y₁)]
    have hv_all := eq_zero_on_Icc_of_eq_zero_on_Ioo_cont hv_cd.continuous hv_Ioo
    intro y hy
    have h0 := hv_all y hy
    dsimp only [v] at h0
    linarith
  · intro c' hc'
    have h0 := hc' y₀ (Ioo_subset_Icc_self hy₀)
    change u y₀ = c' * wn y₀ at h0
    dsimp only [c]
    rw [h0]
    field_simp [hwn_ne]

lemma axisymmetric_spin2Op_iff_radialODE (n : ℕ) {w₁ w₂ : ℝ → ℝ → ℝ}
    (hphi : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, pderivPhi w₁ y φ = 0 ∧ pderivPhi w₂ y φ = 0) :
    (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, nhekTransverseSpin2Op n w₁ w₂ y φ = (0, 0)) →
      SatisfiesSpin2RadialODE n (fun y => w₁ y 0) ∧
      SatisfiesSpin2RadialODE n (fun y => w₂ y 0) := by
  intro hsol
  have hpphi2 : ∀ (w : ℝ → ℝ → ℝ),
      (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, pderivPhi w y φ = 0) →
      ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, pderivPhi (pderivPhi w) y φ = 0 := by
    intro w hw0 y hy φ
    unfold pderivPhi
    have heq : (fun s => deriv (fun t => w y t) s) = fun _ => (0 : ℝ) :=
      funext fun s => hw0 y hy s
    rw [heq, deriv_const]
  have hy_eq : ∀ (w : ℝ → ℝ → ℝ),
      ∀ y : ℝ, pderivY w y 0 = deriv (fun s => w s 0) y ∧
        pderivY (pderivY w) y 0 = deriv (deriv (fun s => w s 0)) y := by
    intro w y
    refine ⟨rfl, ?_⟩
    unfold pderivY
    rfl
  constructor
  · intro y hy
    have hL1 : nhekTransverseSpin2Op1 n w₁ w₂ y 0 = 0 := congr_arg Prod.fst (hsol y hy 0)
    unfold nhekTransverseSpin2Op1 at hL1
    have hp1 := (hphi y (Ioo_subset_Icc_self hy) 0).1
    have hp2 := (hphi y (Ioo_subset_Icc_self hy) 0).2
    have hpp1 := hpphi2 w₁ (fun s hs t => (hphi s (Ioo_subset_Icc_self hs) t).1) y hy 0
    rw [hp1, hp2, hpp1, (hy_eq w₁ y).1, (hy_eq w₁ y).2] at hL1
    linarith
  · intro y hy
    have hL2 : nhekTransverseSpin2Op2 n w₁ w₂ y 0 = 0 := congr_arg Prod.snd (hsol y hy 0)
    unfold nhekTransverseSpin2Op2 at hL2
    have hp1 := (hphi y (Ioo_subset_Icc_self hy) 0).1
    have hp2 := (hphi y (Ioo_subset_Icc_self hy) 0).2
    have hpp2 := hpphi2 w₂ (fun s hs t => (hphi s (Ioo_subset_Icc_self hs) t).2) y hy 0
    rw [hp1, hp2, hpp2, (hy_eq w₂ y).1, (hy_eq w₂ y).2] at hL2
    linarith

/-- **Non-axisymmetric `n = 1` transverse horizon rigidity**: Every smooth `2π`-periodic solution
`(w₁, w₂)` of `nhekTransverseSpin2Op 1 w₁ w₂ = (0, 0)` on `(-1, 1) × ℝ` vanishes identically on
`[-1, 1] × ℝ`. -/
theorem nhekTransverseSpin2Op_n1_eq_zero {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂)
    (hper₁ : IsPeriodic2Pi w₁) (hper₂ : IsPeriodic2Pi w₂)
    (hsol : ∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, nhekTransverseSpin2Op 1 w₁ w₂ y φ = (0, 0)) :
    ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ, w₁ y φ = 0 ∧ w₂ y φ = 0 := by
  obtain ⟨hphi, hconst⟩ := nhekTransverseSpin2Op_axisymmetric hw₁ hw₂ hper₁ hper₂ hsol
  obtain ⟨hode₁, hode₂⟩ := axisymmetric_spin2Op_iff_radialODE 1 hphi hsol
  have hu₁ : ContDiff ℝ (⊤ : ℕ∞) (fun y => w₁ y 0) :=
    hw₁.comp (contDiff_id.prodMk contDiff_const)
  have hu₂ : ContDiff ℝ (⊤ : ℕ∞) (fun y => w₂ y 0) :=
    hw₂.comp (contDiff_id.prodMk contDiff_const)
  have hz₁ := spin2RadialODE_n1_eq_zero hu₁ hode₁
  have hz₂ := spin2RadialODE_n1_eq_zero hu₂ hode₂
  intro y hy φ
  rw [(hconst y hy φ).1, (hconst y hy φ).2, hz₁ y hy, hz₂ y hy]
  exact ⟨rfl, rfl⟩

/-- **Non-axisymmetric `n ≥ 2` transverse horizon kernel classification (`iff`)**:
For every `n ≥ 2`, a pair of smooth `2π`-periodic functions `(w₁, w₂)` satisfies
`nhekTransverseSpin2Op n w₁ w₂ = (0, 0)` on `(-1, 1) × ℝ` if and only if there exist `(c₁, c₂) ∈ ℝ²`
such that `wᵢ(y, φ) = cᵢ * spin2LegendreMode n y` on `[-1, 1] × ℝ`. -/
theorem nhekTransverseSpin2Op_higher_iff {n : ℕ} (hn : 2 ≤ n) {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : IsSmooth2D w₁) (hw₂ : IsSmooth2D w₂)
    (hper₁ : IsPeriodic2Pi w₁) (hper₂ : IsPeriodic2Pi w₂) :
    (∀ y ∈ Ioo (-1 : ℝ) 1, ∀ φ : ℝ, nhekTransverseSpin2Op n w₁ w₂ y φ = (0, 0)) ↔
      ∃ c₁ c₂ : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
        w₁ y φ = c₁ * spin2LegendreMode n y ∧ w₂ y φ = c₂ * spin2LegendreMode n y := by
  constructor
  · intro hsol
    obtain ⟨hphi, hconst⟩ := nhekTransverseSpin2Op_axisymmetric hw₁ hw₂ hper₁ hper₂ hsol
    obtain ⟨hode₁, hode₂⟩ := axisymmetric_spin2Op_iff_radialODE n hphi hsol
    have hu₁ : ContDiff ℝ (⊤ : ℕ∞) (fun y => w₁ y 0) :=
      hw₁.comp (contDiff_id.prodMk contDiff_const)
    have hu₂ : ContDiff ℝ (⊤ : ℕ∞) (fun y => w₂ y 0) :=
      hw₂.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨c₁, hc₁, _⟩ := spin2RadialODE_higher_eq_mode hn hu₁ hode₁
    obtain ⟨c₂, hc₂, _⟩ := spin2RadialODE_higher_eq_mode hn hu₂ hode₂
    refine ⟨c₁, c₂, fun y hy φ => ?_⟩
    rw [(hconst y hy φ).1, (hconst y hy φ).2, hc₁ y hy, hc₂ y hy]
    exact ⟨rfl, rfl⟩
  · rintro ⟨c₁, c₂, hmode⟩ y hy φ
    have hwn_ode := satisfiesSpin2RadialODE_spin2LegendreMode n y hy
    have hwn_cd : ContDiff ℝ (⊤ : ℕ∞) (spin2LegendreMode n) := contDiff_spin2LegendreMode n
    have hd1 : Differentiable ℝ (spin2LegendreMode n) := hwn_cd.differentiable (by simp)
    have hd2 : Differentiable ℝ (deriv (spin2LegendreMode n)) :=
      differentiable_deriv_of_contDiff_top hwn_cd
    have hpphi_zero : ∀ (w : ℝ → ℝ → ℝ) (c : ℝ),
        (∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, w s t = c * spin2LegendreMode n s) →
        pderivPhi w y φ = 0 ∧ pderivPhi (pderivPhi w) y φ = 0 := by
      intro w c hw_eq
      have h1 : ∀ t : ℝ, pderivPhi w y t = 0 := by
        intro t
        unfold pderivPhi
        have heq : (fun s => w y s) = fun _ => c * spin2LegendreMode n y :=
          funext fun s => hw_eq y (Ioo_subset_Icc_self hy) s
        rw [heq, deriv_const]
      refine ⟨h1 φ, ?_⟩
      change deriv (fun s => pderivPhi w y s) φ = 0
      rw [funext h1, deriv_const]
    have hpy_eq : ∀ (w : ℝ → ℝ → ℝ) (c : ℝ),
        (∀ s ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, w s t = c * spin2LegendreMode n s) →
        pderivY w y φ = c * deriv (spin2LegendreMode n) y ∧
          pderivY (pderivY w) y φ = c * deriv (deriv (spin2LegendreMode n)) y := by
      intro w c hw_eq
      have h1_Ioo : ∀ s ∈ Ioo (-1 : ℝ) 1, pderivY w s φ = c * deriv (spin2LegendreMode n) s := by
        intro s hs
        unfold pderivY
        have hev : (fun r => w r φ) =ᶠ[nhds s] (fun r => c * spin2LegendreMode n r) := by
          filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
          exact hw_eq r (Ioo_subset_Icc_self hr) φ
        rw [hev.deriv_eq]
        exact (((hd1 s).hasDerivAt).const_mul c).deriv
      refine ⟨h1_Ioo y hy, ?_⟩
      unfold pderivY
      have hev2 : (fun s => pderivY w s φ) =ᶠ[nhds y]
          (fun s => c * deriv (spin2LegendreMode n) s) := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with s hs
        exact h1_Ioo s hs
      change deriv (fun s => pderivY w s φ) y = _
      rw [hev2.deriv_eq]
      exact (((hd2 y).hasDerivAt).const_mul c).deriv
    have hp1 := hpphi_zero w₁ c₁ fun s hs t => (hmode s hs t).1
    have hp2 := hpphi_zero w₂ c₂ fun s hs t => (hmode s hs t).2
    have hy1 := hpy_eq w₁ c₁ fun s hs t => (hmode s hs t).1
    have hy2 := hpy_eq w₂ c₂ fun s hs t => (hmode s hs t).2
    have hw1_val := (hmode y (Ioo_subset_Icc_self hy) φ).1
    have hw2_val := (hmode y (Ioo_subset_Icc_self hy) φ).2
    unfold nhekTransverseSpin2Op nhekTransverseSpin2Op1 nhekTransverseSpin2Op2
    ext <;> dsimp
    · rw [hp1.1, hp1.2, hp2.1, hy1.1, hy1.2, hw1_val]
      linear_combination c₁ * hwn_ode
    · rw [hp2.1, hp2.2, hp1.1, hy2.1, hy2.2, hw2_val]
      linear_combination c₂ * hwn_ode

/-- Uniqueness of the 2D real spin-2 coefficients `(c₁, c₂)` for `n ≥ 2`. -/
lemma spin2LegendreMode_coeff_unique {n : ℕ} (hn : 2 ≤ n) {c₁ c₂ c₁' c₂' : ℝ}
    (h : ∀ y ∈ Ioo (-1 : ℝ) 1,
      c₁ * spin2LegendreMode n y = c₁' * spin2LegendreMode n y ∧
      c₂ * spin2LegendreMode n y = c₂' * spin2LegendreMode n y) :
    c₁ = c₁' ∧ c₂ = c₂' := by
  obtain ⟨y₀, hy₀, hpos⟩ := spin2LegendreMode_exists_pos_on_Ioo hn
  have hne : spin2LegendreMode n y₀ ≠ 0 := ne_of_gt hpos
  exact ⟨mul_right_cancel₀ hne (h y₀ hy₀).1, mul_right_cancel₀ hne (h y₀ hy₀).2⟩

end TruthMines.BlackHoleUniqueness
