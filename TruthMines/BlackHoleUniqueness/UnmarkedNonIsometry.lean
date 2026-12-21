module

public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import TruthMines.BlackHoleUniqueness.BoyerLindquistCurvature

/-!
# Universal Horizon Weyl Jets, `C^k` Jet Indistinguishability, and Unmarked Non-Isometry

Completes Part II of `TruthMines.BlackHoleUniqueness` by establishing:

1. **Universal Horizon 1-Jets of Algebraic Weyl Trace Scalars (`dek_curvatureTrace_horizon_eq_kerr`,
   `dek_curvatureTrace_horizon_universal`)**:
   Pulls back the closed-form Boyer–Lindquist evaluations of `ℐ₂, ℐ₃, (1/2) ℐ₂² - ℐ₄` to
   `extremalKerrMetric4 a₀`, extends to `r = 0` by `C^∞` regularity across the horizon, and uses the
   `O(s²)` multipole remainder of the near-horizon boost-dilation family `dekScaledMetric4` to prove
   that for all `(N, q)`, all `m ∈ ℕ`, and all `x = (v, 0, y, φ) ∈ nhekHorizon4`, every
   `curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)` and all four of its first partial
   derivatives agree at `r = 0` with `extremalKerrMetric4 a₀`, with nonvanishing `(r, y)`-Jacobian
   determinant `7776 y (3 - y²) / (a₀¹¹ (1 + y²)¹⁰) ≠ 0` on `(-1, 1) \ {0}`.
2. **Sharp Equatorial-Reflection Dichotomy & Unmarked `C²` Local Non-Isometry Across `S²`
   (`contDiffOn_top_of_isLocalIsometry4`, `equatorialReflect4_pullback_dek`,
   `distortedExtremalKerr_not_unmarked_isometric`,
   `distortedExtremalKerrPolarMetric4_not_unmarked_isometric`)**:
   Proves the Calabi–Hartman `C² ⟹ C^∞` smoothness bootstrap for unmarked local isometries between
   smooth pseudo-Riemannian metrics, proves that equatorial reflection `(v, r, y, φ) ↦ (v, r, -y, φ)`
   (`det = -1`) is an exact global isometry between `q` and `(-1)^n q_n`, and proves without any
   Killing-field preservation, horizon preservation, coordinate fixing, or real-analyticity
   hypothesis that any unmarked `C²` (hence any `C³`, `C^k`, or `C^∞`) local isometry around any
   horizon point of `S²` (including both North and South poles) automatically locks `{r = 0}` and
   `(∂_v, ∂_φ)` up to equatorial reflection via the Koszul braid identity, ruling out unmarked `C²`
   local isometries whenever `q_n ≠ q'_n` (for orientation-preserving maps) and whenever
   `(q_n) ≠ (q'_n)` and `(q_n) ≠ ((-1)^n q'_n)` (for arbitrary unoriented maps).
3. **Arbitrary-`C^k` `iteratedFDeriv` Horizon-Jet Indistinguishability Across `S²`
   (`distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr`,
   `extremal_kerr_ck_jet_indistinguishable_unmarked_nonisometry`)**:
   Proves across both North and South stereographic `S²` polar charts (including both poles) that
   whenever `q_2 = ⋯ = q_{k+2} = 0`, every metric entry of `distortedExtremalKerrPolarMetric4`
   shares identical `iteratedFDeriv ℝ j` (`0 ≤ j ≤ k`) with extremal Kerr at every point of `S²`,
   while any nonzero higher multipole `q_n ≠ 0` (`n ≥ k + 3`) prevents any unmarked local `C²`
   (hence any `C^k` or `C^∞`) isometry to extremal Kerr around any point of `S²`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Universal horizon 1-jets of `curvatureTrace4` across all multipole sequences `(N, q)` -/

/-- Smoothness (`C^∞`) of `curvatureTrace4 m g` on any open domain where `g` is `C^∞` with
everywhere-nonvanishing determinant. -/
lemma contDiffOn_curvatureTrace4 (m : ℕ) {g : Sym2Field4} {Ω : Set Vec4}
    (hΩ : IsOpen Ω)
    (hg : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x μ ν) Ω)
    (hdet : ∀ x ∈ Ω, (g x).det ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (curvatureTrace4 m g) Ω := by
  have hinv : ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (g x)⁻¹ a b) Ω := by
    intro a b x hx
    exact (contDiffAt_matrix_inv_entry4
      (fun p q => (hg p q).contDiffAt (hΩ.mem_nhds hx))
      (hdet x hx) a b).contDiffWithinAt
  have hM : ∀ p q : Fin 4 × Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => mixedRiemannMat4 g x p q) Ω := fun p q => by
    unfold mixedRiemannMat4
    exact contDiffOn_const.mul (ContDiffOn.sum fun σ _ =>
      (hinv p.2 σ).mul (contDiffOn_riemann4 hΩ hg hdet p.1 σ q.1 q.2))
  have hpow : ∀ k : ℕ, ∀ p q : Fin 4 × Fin 4,
      ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (mixedRiemannMat4 g x ^ k) p q) Ω := by
    intro k
    induction k with
    | zero =>
        intro p q
        have hc : (fun x : Vec4 => ((1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q)) =
            fun _ => (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q := rfl
        simpa [pow_zero] using (contDiffOn_const : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun _ : Vec4 => (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q) Ω)
    | succ k ih =>
        intro p q
        have heq : (fun x => (mixedRiemannMat4 g x ^ (k + 1)) p q) =
            fun x => ∑ r : Fin 4 × Fin 4,
              (mixedRiemannMat4 g x ^ k) p r * mixedRiemannMat4 g x r q := by
          ext x; simp [pow_succ, Matrix.mul_apply]
        rw [heq]
        exact ContDiffOn.sum fun r _ => (ih p r).mul (hM r q)
  unfold curvatureTrace4
  have htr : (fun x => (mixedRiemannMat4 g x ^ m).trace) =
      fun x => ∑ p : Fin 4 × Fin 4, (mixedRiemannMat4 g x ^ m) p p := rfl
  rw [htr]
  exact ContDiffOn.sum fun p _ => hpow m p p

private lemma contDiffOn_standardIngoingEFExtremalKerrMetric4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun z => standardIngoingEFExtremalKerrMetric4 a₀ z μ ν)
      (blExtremalKerrDomain4 a₀) := by
  have hSig_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2 ≠ 0 := by
    intro z hz
    have hR : 0 < z 1 := lt_trans ha₀ hz.1
    exact ne_of_gt (by nlinarith [sq_pos_of_pos hR, sq_nonneg (a₀ * z 2)])
  have hOm_ne : ∀ z ∈ blExtremalKerrDomain4 a₀, 1 - (z 2) ^ 2 ≠ 0 :=
    fun _ hz => ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 hz.2)
  have cR := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1 (blExtremalKerrDomain4 a₀)
  have cy := contDiffOn_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2 (blExtremalKerrDomain4 a₀)
  have cSig : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1) ^ 2 + a₀ ^ 2 * (z 2) ^ 2)
      (blExtremalKerrDomain4 a₀) := (cR.pow 2).add (contDiffOn_const.mul (cy.pow 2))
  have cDel : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1 - a₀) ^ 2)
      (blExtremalKerrDomain4 a₀) := (cR.sub contDiffOn_const).pow 2
  have cOm : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : Vec4 => 1 - (z 2) ^ 2)
      (blExtremalKerrDomain4 a₀) := contDiffOn_const.sub (cy.pow 2)
  fin_cases μ <;> fin_cases ν <;>
    simp only [standardIngoingEFExtremalKerrMetric4, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · exact (contDiffOn_const.sub ((contDiffOn_const.mul cR).div cSig hSig_ne)).neg
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul cR).mul cOm).div cSig hSig_ne
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact contDiffOn_const.mul cOm
  · exact contDiffOn_const
  · exact contDiffOn_const
  · exact cSig.div cOm hOm_ne
  · exact contDiffOn_const
  · exact ((contDiffOn_const.mul cR).mul cOm).div cSig hSig_ne
  · exact contDiffOn_const.mul cOm
  · exact contDiffOn_const
  · exact (cOm.mul ((((cR.pow 2).add contDiffOn_const).pow 2).sub
      ((cDel.mul contDiffOn_const).mul cOm))).div cSig hSig_ne

/-- Closed-form exterior (`0 < x 1`, `|x 2| < 1`) evaluation of `curvatureTrace4` (`m = 2, 3` and
`(1/2) ℐ₂² - ℐ₄`) on `extremalKerrMetric4 a₀`, obtained by pulling back
`curvatureTrace4_boyerLindquistExtremalKerr` across `blToIngoingEF4` and
`efExtremalKerrCoordMap4`. -/
private lemma curvatureTrace4_extremalKerr_pos {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : Vec4} (hx_pos : 0 < x 1) (hx_y : |x 2| < 1) :
    let α := kerrWeylAlpha a₀ (a₀ + x 1) (x 2)
    let β := kerrWeylBeta a₀ (a₀ + x 1) (x 2)
    curvatureTrace4 2 (extremalKerrMetric4 a₀) x = 12 * (α ^ 2 - β ^ 2) ∧
    curvatureTrace4 3 (extremalKerrMetric4 a₀) x =
      12 * (α ^ 3 - 3 * α * β ^ 2) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 (extremalKerrMetric4 a₀) x) ^ 2 -
      curvatureTrace4 4 (extremalKerrMetric4 a₀) x =
      36 * a₀ ^ 4 / ((a₀ + x 1) ^ 2 + a₀ ^ 2 * (x 2) ^ 2) ^ 6 := by
  dsimp only
  let U_pos : Set Vec4 := {u : Vec4 | 0 < u 1 ∧ |u 2| < 1}
  have hU_open : IsOpen U_pos :=
    (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
      (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
  have hx_U : x ∈ U_pos := ⟨hx_pos, hx_y⟩
  have hU_sub_dek : U_pos ⊆ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) := by
    intro u ⟨hu1, hu2⟩
    refine ⟨hu2, ?_⟩
    rw [← dekBs_eq_distortedExtremalKerrB,
      (dekZero_helpers a₀ (u 1) (u 2)).2.2.2.2.2.2.2.2.2.1]
    have hap : 0 < a₀ + u 1 := by linarith
    nlinarith [sq_pos_of_pos hap, sq_nonneg (a₀ * u 2)]
  have hmaps_ef : MapsTo (efExtremalKerrCoordMap4 a₀) U_pos (blExtremalKerrDomain4 a₀) := by
    intro u ⟨hu1, hu2⟩
    refine ⟨?_, ?_⟩
    · simp only [efExtremalKerrCoordMap4, mkVec4_one]; linarith
    · simpa [efExtremalKerrCoordMap4, mkVec4_two] using hu2
  let w : Vec4 := efExtremalKerrCoordMap4 a₀ x
  have hw : w ∈ blExtremalKerrDomain4 a₀ := hmaps_ef hx_U
  have hsub_w : w 1 - a₀ ≠ 0 := ne_of_gt (sub_pos.mpr hw.1)
  let z : Vec4 := mkVec4
    (w 0 - (w 1 + 2 * a₀ * Real.log (w 1 - a₀) - 2 * a₀ ^ 2 / (w 1 - a₀)))
    (w 1) (w 2)
    (w 3 + a₀ / (w 1 - a₀))
  have hz : z ∈ blExtremalKerrDomain4 a₀ := by
    refine ⟨?_, ?_⟩
    · simpa [z, mkVec4_one] using hw.1
    · simpa [z, mkVec4_two] using hw.2
  have hbl_z : blToIngoingEF4 a₀ z = w := by
    ext i; fin_cases i <;>
      (simp [blToIngoingEF4, z, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]; try ring)
  have hz1 : z 1 = a₀ + x 1 := by simp [z, w, efExtremalKerrCoordMap4]
  have hz2 : z 2 = x 2 := by simp [z, w, efExtremalKerrCoordMap4]
  have hvac_kerr := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hJ_ef : IsUnit (jacobianMat4 (efExtremalKerrCoordMap4 a₀) x).det := by
    rw [det_jacobianMat4_efExtremalKerrCoordMap4]
    exact isUnit_iff_ne_zero.mpr (ne_of_gt (by positivity))
  have hG_w : IsUnit (standardIngoingEFExtremalKerrMetric4 a₀ w).det := by
    have hk_det : (extremalKerrMetric4 a₀ x).det ≠ 0 :=
      ne_of_lt (hvac_kerr.lorentzian x (hU_sub_dek hx_U)).det_neg
    rw [← extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hx_U)] at hk_det
    unfold pullbackSym2_4 at hk_det
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hk_det
    exact isUnit_iff_ne_zero.mpr fun h0 => hk_det (by rw [h0]; ring)
  have hJ_bl : IsUnit (jacobianMat4 (blToIngoingEF4 a₀) z).det := by
    rw [det_jacobianMat4_blToIngoingEF4 hz]; exact isUnit_one
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have htr_eq : ∀ m : ℕ,
      curvatureTrace4 m (extremalKerrMetric4 a₀) x =
        curvatureTrace4 m (boyerLindquistExtremalKerrMetric4 a₀) z := by
    intro m
    have hcongr_ef :
        curvatureTrace4 m (extremalKerrMetric4 a₀) x =
          curvatureTrace4 m (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) x := by
      have hev : extremalKerrMetric4 a₀ =ᶠ[𝓝 x]
          pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀) := by
        filter_upwards [hU_open.mem_nhds hx_U] with u hu
        exact (extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hu)).symm
      -- Equal on open `U_pos`: all Christoffel, Riemann, and curvatureTrace4 values agree at `x`
      have hchr : ∀ σ μ ν, (fun u => christoffel4 (extremalKerrMetric4 a₀) u σ μ ν) =ᶠ[𝓝 x]
          (fun u => christoffel4 (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) u σ μ ν) := by
        intro σ μ ν
        filter_upwards [hU_open.mem_nhds hx_U] with u hu
        unfold christoffel4
        have hg_at : extremalKerrMetric4 a₀ u =
            pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
              (standardIngoingEFExtremalKerrMetric4 a₀) u :=
          (extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hu)).symm
        rw [hg_at]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hpd : ∀ a b c : Fin 4,
            pderiv4 a (fun q => extremalKerrMetric4 a₀ q b c) u =
              pderiv4 a (fun q => pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
                (standardIngoingEFExtremalKerrMetric4 a₀) q b c) u := fun a b c => by
          refine pderiv4_eq_of_eventuallyEq ?_ a
          filter_upwards [hU_open.mem_nhds hu] with q hq
          exact congr_fun (congr_fun
            (extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hq)).symm b) c
        rw [hpd μ ν ρ, hpd ν μ ρ, hpd ρ μ ν]
      have hM_eq : mixedRiemannMat4 (extremalKerrMetric4 a₀) x =
          mixedRiemannMat4 (pullbackSym2_4 (efExtremalKerrCoordMap4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) x := by
        ext ⟨α', β'⟩ ⟨μ', ν'⟩
        unfold mixedRiemannMat4
        rw [(extremalKerrMetric4_eq_pullback_standardIngoingEF (hU_sub_dek hx_U)).symm]
        congr 1; refine Finset.sum_congr rfl fun σ' _ => ?_
        congr 1
        unfold riemann4
        rw [pderiv4_eq_of_eventuallyEq (hchr α' ν' σ') μ',
          pderiv4_eq_of_eventuallyEq (hchr α' μ' σ') ν']
        congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
        have h1 : christoffel4 (extremalKerrMetric4 a₀) x α' μ' lam = _ := (hchr α' μ' lam).self_of_nhds
        have h2 : christoffel4 (extremalKerrMetric4 a₀) x lam ν' σ' = _ := (hchr lam ν' σ').self_of_nhds
        have h3 : christoffel4 (extremalKerrMetric4 a₀) x α' ν' lam = _ := (hchr α' ν' lam).self_of_nhds
        have h4 : christoffel4 (extremalKerrMetric4 a₀) x lam μ' σ' = _ := (hchr lam μ' σ').self_of_nhds
        dsimp only; rw [h1, h2, h3, h4]
      unfold curvatureTrace4
      rw [hM_eq]
    have hcongr_bl :
        curvatureTrace4 m (boyerLindquistExtremalKerrMetric4 a₀) z =
          curvatureTrace4 m (pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) z := by
      have hchr : ∀ σ μ ν, (fun u => christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) u σ μ ν) =ᶠ[𝓝 z]
          (fun u => christoffel4 (pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) u σ μ ν) := by
        intro σ μ ν
        filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hz] with u hu
        unfold christoffel4
        rw [(boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hu).symm]
        congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
        have hpd : ∀ a b c : Fin 4,
            pderiv4 a (fun q => boyerLindquistExtremalKerrMetric4 a₀ q b c) u =
              pderiv4 a (fun q => pullbackSym2_4 (blToIngoingEF4 a₀)
                (standardIngoingEFExtremalKerrMetric4 a₀) q b c) u := fun a b c => by
          refine pderiv4_eq_of_eventuallyEq ?_ a
          filter_upwards [(isOpen_blExtremalKerrDomain4 a₀).mem_nhds hu] with q hq
          exact congr_fun (congr_fun
            (boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hq).symm b) c
        rw [hpd μ ν ρ, hpd ν μ ρ, hpd ρ μ ν]
      have hM_eq : mixedRiemannMat4 (boyerLindquistExtremalKerrMetric4 a₀) z =
          mixedRiemannMat4 (pullbackSym2_4 (blToIngoingEF4 a₀)
            (standardIngoingEFExtremalKerrMetric4 a₀)) z := by
        ext ⟨α', β'⟩ ⟨μ', ν'⟩
        unfold mixedRiemannMat4
        rw [(boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF ha₀ hz).symm]
        congr 1; refine Finset.sum_congr rfl fun σ' _ => ?_
        congr 1
        unfold riemann4
        rw [pderiv4_eq_of_eventuallyEq (hchr α' ν' σ') μ',
          pderiv4_eq_of_eventuallyEq (hchr α' μ' σ') ν']
        congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
        have h1 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z α' μ' lam = _ := (hchr α' μ' lam).self_of_nhds
        have h2 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z lam ν' σ' = _ := (hchr lam ν' σ').self_of_nhds
        have h3 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z α' ν' lam = _ := (hchr α' ν' lam).self_of_nhds
        have h4 : christoffel4 (boyerLindquistExtremalKerrMetric4 a₀) z lam μ' σ' = _ := (hchr lam μ' σ').self_of_nhds
        dsimp only; rw [h1, h2, h3, h4]
      unfold curvatureTrace4
      rw [hM_eq]
    rw [hcongr_ef, hcongr_bl,
      curvatureTrace4_pullback_on m hU_open (isOpen_blExtremalKerrDomain4 a₀) hmaps_ef
        ((contDiff_efExtremalKerrCoordMap4 a₀).contDiffOn.of_le h3top)
        (fun p q => (contDiffOn_standardIngoingEFExtremalKerrMetric4 ha₀ p q).of_le h2top)
        (fun u _ => isSymm_standardIngoingEFExtremalKerrMetric4 a₀ u)
        hx_U hJ_ef hG_w,
      curvatureTrace4_pullback_on m (isOpen_blExtremalKerrDomain4 a₀)
        (isOpen_blExtremalKerrDomain4 a₀)
        (fun u hu => ⟨by simpa [blToIngoingEF4] using hu.1, by simpa [blToIngoingEF4] using hu.2⟩)
        ((contDiffOn_blToIngoingEF4 a₀).of_le h3top)
        (fun p q => (contDiffOn_standardIngoingEFExtremalKerrMetric4 ha₀ p q).of_le h2top)
        (fun u _ => isSymm_standardIngoingEFExtremalKerrMetric4 a₀ u)
        hz hJ_bl (by rwa [hbl_z]),
      hbl_z]
  obtain ⟨h2, h3, h4⟩ := curvatureTrace4_boyerLindquistExtremalKerr ha₀ hz
  dsimp only at h2 h3 h4
  rw [hz1, hz2] at h2 h3 h4
  exact ⟨by rw [htr_eq 2, h2], by rw [htr_eq 3, h3], by rw [htr_eq 2, htr_eq 4, h4]⟩

/-- Two 1D differentiable functions at `0` that agree on `Ioi 0` have identical value and
derivative at `0`. -/
private lemma eq_and_deriv_eq_of_eqOn_Ioi {f g : ℝ → ℝ} {df dg : ℝ}
    (hf : HasDerivAt f df 0) (hg : HasDerivAt g dg 0)
    (heq : ∀ t : ℝ, 0 < t → f t = g t) :
    f 0 = g 0 ∧ df = dg := by
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hft : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hgt : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (g 0)) := by
    refine (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq t ht).symm
  have h0 : f 0 = g 0 := tendsto_nhds_unique hft hgt
  have hfw : HasDerivWithinAt f df (Ioi 0) 0 := hf.hasDerivWithinAt
  have hgw : HasDerivWithinAt f dg (Ioi 0) 0 :=
    hg.hasDerivWithinAt.congr (fun t ht => heq t ht) h0
  have hlin := congr_arg (fun L : ℝ →L[ℝ] ℝ => L 1)
    ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hfw hgw)
  exact ⟨h0, by simpa using hlin⟩

/-! #### 1.1 `O(s²)` parameter-spacetime congruence `SqParamEqOn` for `dekScaledMetric4` -/

/-- Two parameter-spacetime functions `F₁, F₂ : ℝ → Vec4 → ℝ` agree up to a smooth `O(s²)`
remainder on `Ioo (-δ) δ ×ˢ Ω`. -/
private def SqParamEqOn (δ : ℝ) (Ω : Set Vec4) (F₁ F₂ : ℝ → Vec4 → ℝ) : Prop :=
  (ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F₁ p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)) ∧
  (ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F₂ p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)) ∧
  ∃ H : ℝ × Vec4 → ℝ,
    ContDiffOn ℝ (⊤ : ℕ∞) H (Ioo (-δ) δ ×ˢ Ω) ∧
    ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, F₁ p.1 p.2 - F₂ p.1 p.2 = p.1 ^ 2 * H p

private lemma sqParamEqOn_refl {δ : ℝ} {Ω : Set Vec4} {F : ℝ → Vec4 → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F p.1 p.2) (Ioo (-δ) δ ×ˢ Ω)) :
    SqParamEqOn δ Ω F F :=
  ⟨hF, hF, fun _ => 0, contDiffOn_const, fun _ _ => by simp⟩

private lemma sqParamEqOn_add {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂) :
    SqParamEqOn δ Ω (fun s z => A₁ s z + B₁ s z) (fun s z => A₂ s z + B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.add hB1, hA2.add hB2, fun p => HA p + HB p, hHA.add hHB, fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp; linarith

private lemma sqParamEqOn_sub {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂) :
    SqParamEqOn δ Ω (fun s z => A₁ s z - B₁ s z) (fun s z => A₂ s z - B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.sub hB1, hA2.sub hB2, fun p => HA p - HB p, hHA.sub hHB, fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp; linarith

private lemma sqParamEqOn_mul {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂) :
    SqParamEqOn δ Ω (fun s z => A₁ s z * B₁ s z) (fun s z => A₂ s z * B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.mul hB1, hA2.mul hB2,
    fun p => HA p * B₁ p.1 p.2 + A₂ p.1 p.2 * HB p,
    (hHA.mul hB1).add (hA2.mul hHB), fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp
  calc
    A₁ p.1 p.2 * B₁ p.1 p.2 - A₂ p.1 p.2 * B₂ p.1 p.2
      = (A₁ p.1 p.2 - A₂ p.1 p.2) * B₁ p.1 p.2 +
        A₂ p.1 p.2 * (B₁ p.1 p.2 - B₂ p.1 p.2) := by ring
    _ = p.1 ^ 2 * (HA p * B₁ p.1 p.2 + A₂ p.1 p.2 * HB p) := by rw [h1, h2]; ring

private lemma sqParamEqOn_sum {ι : Type*} (s : Finset ι) {δ : ℝ} {Ω : Set Vec4}
    {A₁ A₂ : ι → ℝ → Vec4 → ℝ}
    (h : ∀ i ∈ s, SqParamEqOn δ Ω (A₁ i) (A₂ i)) :
    SqParamEqOn δ Ω (fun t z => ∑ i ∈ s, A₁ i t z) (fun t z => ∑ i ∈ s, A₂ i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using sqParamEqOn_refl (δ := δ) (Ω := Ω) (F := fun _ _ => (0 : ℝ)) contDiffOn_const
  | @insert a s' ha ih =>
      have h' := sqParamEqOn_add (h a (Finset.mem_insert_self a s'))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      simpa [Finset.sum_insert ha] using h'

private lemma sqParamEqOn_div {δ : ℝ} {Ω : Set Vec4} {A₁ A₂ B₁ B₂ : ℝ → Vec4 → ℝ}
    (hA : SqParamEqOn δ Ω A₁ A₂) (hB : SqParamEqOn δ Ω B₁ B₂)
    (hB₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, B₁ p.1 p.2 ≠ 0)
    (hB₂_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, B₂ p.1 p.2 ≠ 0) :
    SqParamEqOn δ Ω (fun s z => A₁ s z / B₁ s z) (fun s z => A₂ s z / B₂ s z) := by
  rcases hA with ⟨hA1, hA2, HA, hHA, hAeq⟩
  rcases hB with ⟨hB1, hB2, HB, hHB, hBeq⟩
  refine ⟨hA1.div hB1 hB₁_ne, hA2.div hB2 hB₂_ne,
    fun p => (HA p * B₂ p.1 p.2 - A₂ p.1 p.2 * HB p) / (B₁ p.1 p.2 * B₂ p.1 p.2),
    ((hHA.mul hB2).sub (hA2.mul hHB)).div (hB1.mul hB2)
      (fun p hp => mul_ne_zero (hB₁_ne p hp) (hB₂_ne p hp)),
    fun p hp => ?_⟩
  have h1 := hAeq p hp; have h2 := hBeq p hp
  have hb1 := hB₁_ne p hp; have hb2 := hB₂_ne p hp
  rw [div_sub_div _ _ hb1 hb2]
  have hnum : A₁ p.1 p.2 * B₂ p.1 p.2 - B₁ p.1 p.2 * A₂ p.1 p.2 =
      p.1 ^ 2 * (HA p * B₂ p.1 p.2 - A₂ p.1 p.2 * HB p) := by
    linear_combination B₂ p.1 p.2 * h1 - A₂ p.1 p.2 * h2
  rw [hnum, mul_div_assoc]

private lemma sqParamEqOn_pderiv4 {δ : ℝ} {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {F₁ F₂ : ℝ → Vec4 → ℝ} (hF : SqParamEqOn δ Ω F₁ F₂) (α : Fin 4) :
    SqParamEqOn δ Ω (fun s z => pderiv4 α (F₁ s) z) (fun s z => pderiv4 α (F₂ s) z) := by
  rcases hF with ⟨hF1, hF2, H, hH, hFeq⟩
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have hU_open : IsOpen U := isOpen_Ioo.prod hΩ
  have hpd_param : ∀ G : ℝ × Vec4 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) G U →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => pderiv4 α (fun z => G (p.1, z)) p.2) U := by
    intro G hG
    have hdf : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ G) U :=
      hG.fderiv_of_isOpen hU_open (by simp)
    have hclm : ContDiff ℝ (⊤ : ℕ∞)
        (fun L : (ℝ × Vec4) →L[ℝ] ℝ => L ((0 : ℝ), basisVec4 α)) :=
      (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), basisVec4 α)).contDiff
    refine (hclm.comp_contDiffOn hdf).congr fun ⟨s, z⟩ hsz => ?_
    dsimp only [Function.comp_apply, ContinuousLinearMap.apply_apply, pderiv4]
    have hd : DifferentiableAt ℝ G (s, z) :=
      (hG.contDiffAt (hU_open.mem_nhds hsz)).differentiableAt (by simp)
    have hslice := (hasFDerivAt_const (𝕜 := ℝ) s z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z)
    have hcomp := HasFDerivAt.comp z hd.hasFDerivAt hslice
    change fderiv ℝ (G ∘ fun w : Vec4 => (s, w)) z (basisVec4 α) = _
    rw [hcomp.fderiv]; rfl
  refine ⟨hpd_param _ hF1, hpd_param _ hF2,
    fun p => pderiv4 α (fun z => H (p.1, z)) p.2, hpd_param H hH, fun ⟨s, z⟩ hsz => ?_⟩
  dsimp only
  have hs : s ∈ Ioo (-δ) δ := hsz.1
  have hz : z ∈ Ω := hsz.2
  have hd1 : DifferentiableAt ℝ (F₁ s) z :=
    ((hF1.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hs, hw⟩).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (F₂ s) z :=
    ((hF2.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hs, hw⟩).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hdH : DifferentiableAt ℝ (fun w => H (s, w)) z :=
    ((hH.comp (contDiffOn_const.prodMk contDiffOn_id) fun w hw => ⟨hs, hw⟩).contDiffAt
      (hΩ.mem_nhds hz)).differentiableAt (by simp)
  rw [← pderiv4_sub hd1 hd2 α]
  have hev : (fun w => F₁ s w - F₂ s w) =ᶠ[𝓝 z] (fun w => s ^ 2 * H (s, w)) := by
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact hFeq (s, w) ⟨hs, hw⟩
  rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_const_mul hdH (s ^ 2) α]

private lemma sqParamEqOn_curvatureTrace4 (m : ℕ) {δ : ℝ} {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {G₁ G₂ : ℝ → Sym2Field4}
    (hG : ∀ μ ν : Fin 4, SqParamEqOn δ Ω (fun s z => G₁ s z μ ν) (fun s z => G₂ s z μ ν))
    (hdet₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, (G₁ p.1 p.2).det ≠ 0)
    (hdet₂ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, (G₂ p.1 p.2).det ≠ 0) :
    SqParamEqOn δ Ω (fun s z => curvatureTrace4 m (G₁ s) z)
      (fun s z => curvatureTrace4 m (G₂ s) z) := by
  have hdet_mat : ∀ {M₁ M₂ : ℝ → Vec4 → Matrix (Fin 4) (Fin 4) ℝ},
      (∀ a b : Fin 4, SqParamEqOn δ Ω (fun s z => M₁ s z a b) (fun s z => M₂ s z a b)) →
      SqParamEqOn δ Ω (fun s z => (M₁ s z).det) (fun s z => (M₂ s z).det) := by
    intro M₁ M₂ hM
    have heq : ∀ M : ℝ → Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
        (fun s z => (M s z).det) =
          fun s z => ∑ σ : Equiv.Perm (Fin 4),
            ((Equiv.Perm.sign σ : ℤ) : ℝ) *
              (M s z (σ 0) 0 * M s z (σ 1) 1 * M s z (σ 2) 2 * M s z (σ 3) 3) := by
      intro M; ext s z
      simp [Matrix.det_apply, Fin.prod_univ_four, Units.smul_def, zsmul_eq_mul, mul_assoc]
    rw [heq M₁, heq M₂]
    refine sqParamEqOn_sum Finset.univ fun σ _ => ?_
    exact sqParamEqOn_mul (sqParamEqOn_refl contDiffOn_const)
      (sqParamEqOn_mul
        (sqParamEqOn_mul (sqParamEqOn_mul (hM (σ 0) 0) (hM (σ 1) 1)) (hM (σ 2) 2))
        (hM (σ 3) 3))
  have hinv : ∀ a b : Fin 4,
      SqParamEqOn δ Ω (fun s z => (G₁ s z)⁻¹ a b) (fun s z => (G₂ s z)⁻¹ a b) := by
    intro a b
    have heq : ∀ G : ℝ → Sym2Field4,
        (fun s z => (G s z)⁻¹ a b) =
          fun s z => ((G s z).updateRow b (Pi.single a 1)).det / (G s z).det := by
      intro G; ext s z
      simp [Matrix.inv_def, Matrix.adjugate_apply, div_eq_inv_mul]
    rw [heq G₁, heq G₂]
    refine sqParamEqOn_div (hdet_mat fun i j => ?_) (hdet_mat hG) hdet₁ hdet₂
    by_cases hi : i = b
    · subst hi; simp only [Matrix.updateRow_self]; exact sqParamEqOn_refl contDiffOn_const
    · simp only [Matrix.updateRow_ne hi]; exact hG i j
  have hchr : ∀ σ μ ν : Fin 4,
      SqParamEqOn δ Ω (fun s z => christoffel4 (G₁ s) z σ μ ν)
        (fun s z => christoffel4 (G₂ s) z σ μ ν) := by
    intro σ μ ν
    unfold christoffel4
    refine sqParamEqOn_mul (sqParamEqOn_refl contDiffOn_const)
      (sqParamEqOn_sum Finset.univ fun ρ _ => ?_)
    exact sqParamEqOn_mul (hinv σ ρ)
      (sqParamEqOn_sub
        (sqParamEqOn_add (sqParamEqOn_pderiv4 hΩ (hG ν ρ) μ)
          (sqParamEqOn_pderiv4 hΩ (hG μ ρ) ν))
        (sqParamEqOn_pderiv4 hΩ (hG μ ν) ρ))
  have hriem : ∀ σ ρ μ ν : Fin 4,
      SqParamEqOn δ Ω (fun s z => riemann4 (G₁ s) z σ ρ μ ν)
        (fun s z => riemann4 (G₂ s) z σ ρ μ ν) := by
    intro σ ρ μ ν
    unfold riemann4
    refine sqParamEqOn_add
      (sqParamEqOn_sub (sqParamEqOn_pderiv4 hΩ (hchr σ ν ρ) μ)
        (sqParamEqOn_pderiv4 hΩ (hchr σ μ ρ) ν))
      (sqParamEqOn_sum Finset.univ fun lam _ =>
        sqParamEqOn_sub (sqParamEqOn_mul (hchr σ μ lam) (hchr lam ν ρ))
          (sqParamEqOn_mul (hchr σ ν lam) (hchr lam μ ρ)))
  have hM : ∀ p q : Fin 4 × Fin 4,
      SqParamEqOn δ Ω (fun s z => mixedRiemannMat4 (G₁ s) z p q)
        (fun s z => mixedRiemannMat4 (G₂ s) z p q) := by
    intro p q
    unfold mixedRiemannMat4
    exact sqParamEqOn_mul (sqParamEqOn_refl contDiffOn_const)
      (sqParamEqOn_sum Finset.univ fun σ _ =>
        sqParamEqOn_mul (hinv p.2 σ) (hriem p.1 σ q.1 q.2))
  have hpow : ∀ k : ℕ, ∀ p q : Fin 4 × Fin 4,
      SqParamEqOn δ Ω (fun s z => (mixedRiemannMat4 (G₁ s) z ^ k) p q)
        (fun s z => (mixedRiemannMat4 (G₂ s) z ^ k) p q) := by
    intro k
    induction k with
    | zero =>
        intro p q
        simpa [pow_zero] using sqParamEqOn_refl (δ := δ) (Ω := Ω)
          (F := fun _ _ => (1 : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ) p q) contDiffOn_const
    | succ k ih =>
        intro p q
        have heq : ∀ G : ℝ → Sym2Field4,
            (fun s z => (mixedRiemannMat4 (G s) z ^ (k + 1)) p q) =
              fun s z => ∑ r : Fin 4 × Fin 4,
                (mixedRiemannMat4 (G s) z ^ k) p r * mixedRiemannMat4 (G s) z r q := by
          intro G; ext s z; simp [pow_succ, Matrix.mul_apply]
        rw [heq G₁, heq G₂]
        exact sqParamEqOn_sum Finset.univ fun r _ => sqParamEqOn_mul (ih p r) (hM r q)
  unfold curvatureTrace4
  have htr : ∀ G : ℝ → Sym2Field4,
      (fun s z => (mixedRiemannMat4 (G s) z ^ m).trace) =
        fun s z => ∑ p : Fin 4 × Fin 4, (mixedRiemannMat4 (G s) z ^ m) p p := fun _ => rfl
  rw [htr G₁, htr G₂]
  exact sqParamEqOn_sum Finset.univ fun p _ => hpow m p p

private lemma sqParamEqOn_dekDen {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4}
    (hBs₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < dekBs a₀ N q (p.1 * (p.2 1)) (p.2 2))
    (hBs₀ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2) :
    SqParamEqOn δ Ω (fun s z => dekEUs N q (s * z 1) (z 2))
      (fun s z => dekEUs 2 (fun _ => 0) (s * z 1) (z 2)) ∧
    SqParamEqOn δ Ω (fun s z => dekEVs N q (s * z 1) (z 2))
      (fun s z => dekEVs 2 (fun _ => 0) (s * z 1) (z 2)) ∧
    SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)) ∧
    (∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0) ∧
    (∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have sqEUs : SqParamEqOn δ Ω (fun s z => dekEUs N q (s * z 1) (z 2))
      (fun s z => dekEUs 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨c2d (contDiff_dekEUs N q), c2d (contDiff_dekEUs 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2),
      (cr.pow 2).mul (c2d (contDiff_dekUp N q)), fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).1]; unfold dekEUs; ring
  have sqEVs : SqParamEqOn δ Ω (fun s z => dekEVs N q (s * z 1) (z 2))
      (fun s z => dekEVs 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨c2d (contDiff_dekEVs N q), c2d (contDiff_dekEVs 2 (fun _ => 0)),
      fun p => p.1 ^ 2 * (p.2 1) ^ 4 * dekVp N q (p.1 * (p.2 1)) (p.2 2),
      ((cs.pow 2).mul (cr.pow 4)).mul (c2d (contDiff_dekVp N q)), fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.1]; unfold dekEVs; ring
  have sqBs : SqParamEqOn δ Ω (fun s z => dekBs a₀ N q (s * z 1) (z 2))
      (fun s z => dekBs a₀ 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨c2d (contDiff_dekBs a₀ N q), c2d (contDiff_dekBs a₀ 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * dekDB a₀ N q (p.1 * (p.2 1)) (p.2 2),
      (cr.pow 2).mul (c2d (contDiff_dekDB a₀ N q)), fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.1]; unfold dekBs; ring
  refine ⟨sqEUs, sqEVs, sqParamEqOn_mul sqEUs sqBs,
    fun p hp => ne_of_gt (mul_pos (dekEUs_pos N q _ _) (hBs₁ p hp)),
    fun p hp => ?_⟩
  rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.2]
  exact ne_of_gt (hBs₀ p hp)

private lemma sqParamEqOn_dekScaled_row0 {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4}
    (sqDen : SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)))
    (hDen₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0)
    (hDen₀_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 0 0)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 0 0) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 0 1)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 0 1) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 0 3)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 0 3) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have cDDt := c2d (contDiff_dekDDt a₀ N q)
  have cComb := c2d (contDiff_dekCombCt a₀ N q)
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.head_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have cbase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => -a₀ ^ 2 * (p.2 1) ^ 2 * (a₀ ^ 2 * ((p.2 2) ^ 4 + 6 * (p.2 2) ^ 2 - 3) +
          (4 * a₀ * (p.1 * (p.2 1)) + (p.1 * (p.2 1)) ^ 2) * ((p.2 2) ^ 2 - 1))) U :=
      ((contDiffOn_const.mul (cr.pow 2)).mul
        ((contDiffOn_const.mul (((cy.pow 4).add (contDiffOn_const.mul (cy.pow 2))).sub
          contDiffOn_const)).add (((contDiffOn_const.mul crs).add (crs.pow 2)).mul
          ((cy.pow 2).sub contDiffOn_const))))
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => a₀ ^ 2 * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * (p.2 1) ^ 4) U :=
      (contDiffOn_const.mul cDDt).mul (cr.pow 4)
    refine ⟨(cbase.add ((cs.pow 2).mul crem)).congr (fun p _ => by dsimp only; ring),
      cbase.congr (fun p _ => by
        dsimp only
        rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.1]; ring),
      fun p => a₀ ^ 2 * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * (p.2 1) ^ 4, crem, fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.1]; ring
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    refine ⟨c2d (contDiff_dekF01 a₀ N q), c2d (contDiff_dekF01 a₀ 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * (-a₀ ^ 2 * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) +
        2 * a₀ * (2 * a₀ + p.1 * (p.2 1)) * dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)),
      (cr.pow 2).mul ((contDiffOn_const.mul cDDt).add
        ((contDiffOn_const.mul (contDiffOn_const.add crs)).mul cComb)),
      fun p _ => ?_⟩
    dsimp only [dekF01]
    obtain ⟨_, _, _, _, _, _, hDDt, _, hComb, _, _⟩ := dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hComb]; ring
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have cbase : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => -a₀ * (p.2 1) * ((p.2 2) ^ 2 - 1) *
          (4 * a₀ ^ 3 + a₀ ^ 2 * (p.1 * (p.2 1)) * ((p.2 2) ^ 2 + 7) +
            4 * a₀ * (p.1 * (p.2 1)) ^ 2 + (p.1 * (p.2 1)) ^ 3)) U :=
      (((contDiffOn_const.mul cr).mul ((cy.pow 2).sub contDiffOn_const)).mul
        (((contDiffOn_const.add ((contDiffOn_const.mul crs).mul
          ((cy.pow 2).add contDiffOn_const))).add (contDiffOn_const.mul (crs.pow 2))).add
          (crs.pow 3)))
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 => a₀ * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * p.1 * (p.2 1) ^ 4 +
          4 * a₀ ^ 2 * (p.2 1) ^ 3 * dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)) U :=
      (((contDiffOn_const.mul cDDt).mul cs).mul (cr.pow 4)).add
        ((contDiffOn_const.mul (cr.pow 3)).mul cComb)
    refine ⟨(cbase.add ((cs.pow 2).mul crem)).congr (fun p _ => by dsimp only; ring),
      cbase.congr (fun p _ => by
        dsimp only
        obtain ⟨_, _, _, _, _, _, hDDt, _, hComb, _, _⟩ := dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
        rw [hDDt, hComb]; ring),
      _, crem, fun p _ => ?_⟩
    dsimp only
    obtain ⟨_, _, _, _, _, _, hDDt, _, hComb, _, _⟩ := dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hComb]; ring

private lemma sqParamEqOn_dekScaled_11_13 {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4}
    (sqDen : SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)))
    (hDen₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0)
    (hDen₀_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 1 1)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 1 1) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 1 3)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 1 3) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have cUp := c2d (contDiff_dekUp N q)
  have cDA3 := c2d (contDiff_dekDA3 a₀ N q)
  have cDDt := c2d (contDiff_dekDDt a₀ N q)
  have cComb := c2d (contDiff_dekCombCt a₀ N q)
  have cEUs := c2d (contDiff_dekEUs N q)
  have cF11 := c2d (contDiff_dekF11 a₀ N q)
  refine ⟨?_, ?_⟩
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    refine ⟨(cs.pow 2).mul cF11, (cs.pow 2).mul (c2d (contDiff_dekF11 a₀ 2 (fun _ => 0))),
      fun p => dekF11 a₀ N q (p.1 * (p.2 1)) (p.2 2), cF11, fun p _ => ?_⟩
    dsimp only
    obtain ⟨_, _, hUp, hVp, hDB, _, hDDt, hDA3, hComb, _, _⟩ :=
      dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    have hF11_0 : dekF11 a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) = 0 := by
      unfold dekF11; rw [hDDt, hDA3, hDB, hVp, hComb, hUp]; ring
    rw [hF11_0]; ring
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 =>
          -a₀ * dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * p.1 * (p.2 1) ^ 2 -
          2 * a₀ * p.1 * (p.2 1) ^ 2 * (2 * a₀ + p.1 * (p.2 1)) *
            (dekEUs N q (p.1 * (p.2 1)) (p.2 2)) ^ 2 * dekDA3 a₀ N q (p.1 * (p.2 1)) (p.2 2) -
          2 * a₀ * dekUp N q (p.1 * (p.2 1)) (p.2 2) *
            (2 + (p.1 * (p.2 1)) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2)) * (p.2 1) *
            (2 * a₀ + p.1 * (p.2 1)) * (-a₀ ^ 2 * (1 - (p.2 2) ^ 2) + (p.1 * (p.2 1)) ^ 2) +
          2 * (p.2 1) * (-2 * a₀ ^ 2 + 2 * a₀ * (p.1 * (p.2 1)) + (p.1 * (p.2 1)) ^ 2) *
            dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)) U := by
      have t1 := ((((contDiffOn_const (c := -a₀)).mul cDDt).mul cs).mul (cr.pow 2))
      have t2 := ((((((contDiffOn_const (c := 2 * a₀)).mul cs).mul (cr.pow 2)).mul
        ((contDiffOn_const (c := 2 * a₀)).add crs)).mul (cEUs.pow 2)).mul cDA3)
      have t3 := (((((((contDiffOn_const (c := 2 * a₀)).mul cUp).mul
        ((contDiffOn_const (c := (2 : ℝ))).add ((crs.pow 2).mul cUp))).mul cr).mul
        ((contDiffOn_const (c := 2 * a₀)).add crs)).mul
        (((contDiffOn_const (c := -a₀ ^ 2)).mul
          ((contDiffOn_const (c := (1 : ℝ))).sub (cy.pow 2))).add (crs.pow 2))))
      have t4 := ((((contDiffOn_const (c := (2 : ℝ))).mul cr).mul
        (((contDiffOn_const (c := -2 * a₀ ^ 2)).add
          ((contDiffOn_const (c := 2 * a₀)).mul crs)).add (crs.pow 2))).mul cComb)
      exact ((t1.sub t2).sub t3).add t4
    refine ⟨cs.mul (c2d (contDiff_dekF13 a₀ N q)),
      cs.mul (c2d (contDiff_dekF13 a₀ 2 (fun _ => 0))), _, crem, fun p _ => ?_⟩
    dsimp only [dekF13]
    obtain ⟨hEUs, _, hUp, _, _, _, hDDt, hDA3, hComb, _, _⟩ :=
      dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hEUs, hDA3, hUp, hComb]; ring

private lemma sqParamEqOn_dekScaled_22_33 {a₀ : ℝ} (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4} (hΩ_sub : Ω ⊆ nhekDomain4)
    (sqEUs : SqParamEqOn δ Ω (fun s z => dekEUs N q (s * z 1) (z 2))
      (fun s z => dekEUs 2 (fun _ => 0) (s * z 1) (z 2)))
    (sqEVs : SqParamEqOn δ Ω (fun s z => dekEVs N q (s * z 1) (z 2))
      (fun s z => dekEVs 2 (fun _ => 0) (s * z 1) (z 2)))
    (sqDen : SqParamEqOn δ Ω (fun s z => dekDen a₀ N q (s * z 1) (z 2))
      (fun s z => dekDen a₀ 2 (fun _ => 0) (s * z 1) (z 2)))
    (hDen₁_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ N q (p.1 * (p.2 1)) (p.2 2) ≠ 0)
    (hDen₀_ne : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, dekDen a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) ≠ 0) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 2 2)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 2 2) ∧
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z 3 3)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z 3 3) := by
  let U : Set (ℝ × Vec4) := Ioo (-δ) δ ×ˢ Ω
  have cs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1) U := contDiffOn_fst
  have cr : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 1) U :=
    (contDiff_coord4 1).comp_contDiffOn contDiffOn_snd
  have cy : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.2 2) U :=
    (contDiff_coord4 2).comp_contDiffOn contDiffOn_snd
  have crs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => p.1 * (p.2 1)) U := cs.mul cr
  have c2d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => F q.1 q.2) →
      ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × Vec4 => F (p.1 * (p.2 1)) (p.2 2)) U :=
    fun hF => hF.comp_contDiffOn (crs.prodMk cy)
  have cUp := c2d (contDiff_dekUp N q)
  have cDA3 := c2d (contDiff_dekDA3 a₀ N q)
  have cDB := c2d (contDiff_dekDB a₀ N q)
  have cDDt := c2d (contDiff_dekDDt a₀ N q)
  have cComb := c2d (contDiff_dekCombCt a₀ N q)
  have cEUs := c2d (contDiff_dekEUs N q)
  have cBs := c2d (contDiff_dekBs a₀ N q)
  have sqBs : SqParamEqOn δ Ω (fun s z => dekBs a₀ N q (s * z 1) (z 2))
      (fun s z => dekBs a₀ 2 (fun _ => 0) (s * z 1) (z 2)) := by
    refine ⟨cBs, c2d (contDiff_dekBs a₀ 2 (fun _ => 0)),
      fun p => (p.2 1) ^ 2 * dekDB a₀ N q (p.1 * (p.2 1)) (p.2 2), (cr.pow 2).mul cDB, fun p _ => ?_⟩
    dsimp only; rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.1]; unfold dekBs; ring
  have hEUs₁_ne : ∀ p ∈ U, dekEUs N q (p.1 * (p.2 1)) (p.2 2) * (1 - (p.2 2) ^ 2) ≠ 0 :=
    fun p hp => mul_ne_zero (ne_of_gt (dekEUs_pos N q _ _))
      (ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 (hΩ_sub hp.2)))
  have hEUs₀_ne : ∀ p ∈ U,
      dekEUs 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) * (1 - (p.2 2) ^ 2) ≠ 0 :=
    fun p hp => by
      rw [(dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).1, one_mul]
      exact ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 (hΩ_sub hp.2))
  refine ⟨?_, ?_⟩
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact sqParamEqOn_div (sqParamEqOn_mul sqBs sqEVs)
      (sqParamEqOn_mul sqEUs (sqParamEqOn_refl (contDiffOn_const.sub (cy.pow 2))))
      hEUs₁_ne hEUs₀_ne
  · dsimp only [dekScaledMetric4, Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    refine sqParamEqOn_div ?_ sqDen hDen₁_ne hDen₀_ne
    have crem : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun p : ℝ × Vec4 =>
          dekDDt a₀ N q (p.1 * (p.2 1)) (p.2 2) * p.1 ^ 2 * (p.2 1) ^ 4 -
          4 * a₀ ^ 2 * p.1 * (p.2 1) ^ 3 * (dekEUs N q (p.1 * (p.2 1)) (p.2 2)) ^ 2 *
            dekDA3 a₀ N q (p.1 * (p.2 1)) (p.2 2) -
          4 * a₀ ^ 2 * (p.2 1) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2) *
            (2 + (p.1 * (p.2 1)) ^ 2 * dekUp N q (p.1 * (p.2 1)) (p.2 2)) *
            (-a₀ ^ 2 * (1 - (p.2 2) ^ 2) + (p.1 * (p.2 1)) ^ 2) +
          8 * a₀ * p.1 * (p.2 1) ^ 3 * dekCombCt a₀ N q (p.1 * (p.2 1)) (p.2 2)) U := by
      have t1 := (cDDt.mul (cs.pow 2)).mul (cr.pow 4)
      have t2 := (((((contDiffOn_const (c := 4 * a₀ ^ 2)).mul cs).mul (cr.pow 3)).mul
        (cEUs.pow 2)).mul cDA3)
      have t3 := ((((((contDiffOn_const (c := 4 * a₀ ^ 2)).mul (cr.pow 2)).mul cUp).mul
        ((contDiffOn_const (c := (2 : ℝ))).add ((crs.pow 2).mul cUp))).mul
        (((contDiffOn_const (c := -a₀ ^ 2)).mul
          ((contDiffOn_const (c := (1 : ℝ))).sub (cy.pow 2))).add (crs.pow 2))))
      have t4 := ((((contDiffOn_const (c := 8 * a₀)).mul cs).mul (cr.pow 3)).mul cComb)
      exact ((t1.sub t2).sub t3).add t4
    refine ⟨c2d (contDiff_dekF33 a₀ N q), c2d (contDiff_dekF33 a₀ 2 (fun _ => 0)),
      _, crem, fun p _ => ?_⟩
    dsimp only [dekF33]
    obtain ⟨hEUs, _, hUp, _, _, _, hDDt, hDA3, hComb, _, _⟩ :=
      dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)
    rw [hDDt, hEUs, hDA3, hUp, hComb]; ring

private lemma sqParamEqOn_dekScaledMetric4 {a₀ : ℝ} (_ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {δ : ℝ} {Ω : Set Vec4} (hΩ_sub : Ω ⊆ nhekDomain4)
    (hBs₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < dekBs a₀ N q (p.1 * (p.2 1)) (p.2 2))
    (hBs₀ : ∀ p ∈ Ioo (-δ) δ ×ˢ Ω, 0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2)
    (μ ν : Fin 4) :
    SqParamEqOn δ Ω (fun s z => dekScaledMetric4 a₀ N q s z μ ν)
      (fun s z => dekScaledMetric4 a₀ 2 (fun _ => 0) s z μ ν) := by
  obtain ⟨sqEUs, sqEVs, sqDen, hDen₁_ne, hDen₀_ne⟩ := sqParamEqOn_dekDen N q hBs₁ hBs₀
  obtain ⟨sq00, sq01, sq03⟩ := sqParamEqOn_dekScaled_row0 N q sqDen hDen₁_ne hDen₀_ne
  obtain ⟨sq11, sq13⟩ := sqParamEqOn_dekScaled_11_13 N q sqDen hDen₁_ne hDen₀_ne
  obtain ⟨sq22, sq33⟩ :=
    sqParamEqOn_dekScaled_22_33 N q hΩ_sub sqEUs sqEVs sqDen hDen₁_ne hDen₀_ne
  have h10 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 1 0) =
      (fun s z => dekScaledMetric4 a₀ N' q' s z 0 1) := fun _ _ => rfl
  have h30 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 3 0) =
      (fun s z => dekScaledMetric4 a₀ N' q' s z 0 3) := fun _ _ => rfl
  have h31 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 3 1) =
      (fun s z => dekScaledMetric4 a₀ N' q' s z 1 3) := fun _ _ => rfl
  have hz02 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 0 2) = fun _ _ => 0 := fun _ _ => rfl
  have hz12 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 1 2) = fun _ _ => 0 := fun _ _ => rfl
  have hz20 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 2 0) = fun _ _ => 0 := fun _ _ => rfl
  have hz21 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 2 1) = fun _ _ => 0 := fun _ _ => rfl
  have hz23 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 2 3) = fun _ _ => 0 := fun _ _ => rfl
  have hz32 : ∀ N' q', (fun s z => dekScaledMetric4 a₀ N' q' s z 3 2) = fun _ _ => 0 := fun _ _ => rfl
  have hrefl0 : SqParamEqOn δ Ω (fun _ _ => (0 : ℝ)) (fun _ _ => (0 : ℝ)) :=
    sqParamEqOn_refl contDiffOn_const
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · exact sq00
  · exact sq01
  · rw [hz02, hz02]; exact hrefl0
  · exact sq03
  · rw [h10, h10]; exact sq01
  · exact sq11
  · rw [hz12, hz12]; exact hrefl0
  · exact sq13
  · rw [hz20, hz20]; exact hrefl0
  · rw [hz21, hz21]; exact hrefl0
  · exact sq22
  · rw [hz23, hz23]; exact hrefl0
  · rw [h30, h30]; exact sq03
  · rw [h31, h31]; exact sq13
  · rw [hz32, hz32]; exact hrefl0
  · exact sq33

/-- Translation invariance of `curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)` in the
Killing coordinates `(v, φ) = (x 0, x 3)`. -/
private lemma curvatureTrace4_dek_indep_v_phi (m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x y : Vec4} (hx : x ∈ distortedExtremalKerrDomain4 a₀ N q)
    (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) x =
      curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) y := by
  let Φ : Vec4 → Vec4 := fun u => mkVec4 (u 0 + (y 0 - x 0)) (u 1) (u 2) (u 3 + (y 3 - x 3))
  have hΦ_x : Φ x = y := by
    ext i; fin_cases i <;> simp [Φ, h1, h2]
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    have heq : Φ = fun u : Vec4 =>
        (u 0 + (y 0 - x 0)) • basisVec4 0 + (u 1) • basisVec4 1 +
          (u 2) • basisVec4 2 + (u 3 + (y 3 - x 3)) • basisVec4 3 := by
      ext u i; fin_cases i <;> simp [Φ, mkVec4, basisVec4_apply]
    rw [heq]
    exact ((((((contDiff_coord4 0).add contDiff_const).smul contDiff_const).add
      ((contDiff_coord4 1).smul contDiff_const)).add
      ((contDiff_coord4 2).smul contDiff_const)).add
      (((contDiff_coord4 3).add contDiff_const).smul contDiff_const))
  have hJ : ∀ u : Vec4, jacobianMat4 Φ u = 1 := by
    intro u
    have hd0 : DifferentiableAt ℝ (fun z : Vec4 => z 0 + (y 0 - x 0)) u :=
      (differentiableAt_coord4 0 u).add_const _
    have hd3 : DifferentiableAt ℝ (fun z : Vec4 => z 3 + (y 3 - x 3)) u :=
      (differentiableAt_coord4 3 u).add_const _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [jacobianMat4, Φ, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
        Matrix.one_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Fin.reduceEq, ↓reduceIte]
    · rw [pderiv4_add (differentiableAt_coord4 0 u) (differentiableAt_const _) 0,
        pderiv4_coord 0 0 u, pderiv4_const]; simp
    · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd0 fun t => by simp [basisVec4_apply]
    · exact pderiv4_coord 0 1 u
    · exact pderiv4_coord 1 1 u
    · exact pderiv4_coord 2 1 u
    · exact pderiv4_coord 3 1 u
    · exact pderiv4_coord 0 2 u
    · exact pderiv4_coord 1 2 u
    · exact pderiv4_coord 2 2 u
    · exact pderiv4_coord 3 2 u
    · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
    · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
    · rw [pderiv4_add (differentiableAt_coord4 3 u) (differentiableAt_const _) 3,
        pderiv4_coord 3 3 u, pderiv4_const]; simp
  have hpb : pullbackSym2_4 Φ (distortedExtremalKerrMetric4 a₀ N q) =
      distortedExtremalKerrMetric4 a₀ N q := by
    ext u i j
    unfold pullbackSym2_4
    rw [hJ u, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    dsimp [Φ, distortedExtremalKerrMetric4]
  have hvac := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hmaps : MapsTo Φ (distortedExtremalKerrDomain4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := fun u hu => ⟨hu.1, hu.2⟩
  have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
  have hy : y ∈ distortedExtremalKerrDomain4 a₀ N q := by rw [← hΦ_x]; exact hmaps hx
  have htr := curvatureTrace4_pullback_on m hvac.isOpen_domain hvac.isOpen_domain hmaps
    (hΦ_cd.contDiffOn.of_le h3top)
    (fun a b => (hvac.smooth a b).of_le h2top)
    (fun u hu => (hvac.lorentzian u hu).isSymm)
    hx (by rw [hJ x, Matrix.det_one]; exact isUnit_one)
    (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac.lorentzian _ (hmaps hx)).det_neg))
  rwa [hpb, hΦ_x] at htr

/-- **Universal Horizon 1-Jet Theorem (`dek_curvatureTrace_horizon_eq_kerr`)**:
For every `m ∈ ℕ`, `a₀ > 0`, multipole cutoff `N : ℕ`, multipole sequence `q : ℕ → ℝ`, and horizon
point `x ∈ nhekHorizon4` (`x 1 = 0`, `|x 2| < 1`), `curvatureTrace4 m` and all four of its first
partial derivatives on `distortedExtremalKerrMetric4 a₀ N q` at `x` coincide identically with
those on `extremalKerrMetric4 a₀`. -/
theorem dek_curvatureTrace_horizon_eq_kerr (m : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) {x : Vec4} (hx : x ∈ nhekHorizon4) :
    curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) x =
      curvatureTrace4 m (extremalKerrMetric4 a₀) x ∧
    ∀ μ : Fin 4,
      pderiv4 μ (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) x =
        pderiv4 μ (curvatureTrace4 m (extremalKerrMetric4 a₀)) x := by
  have hval_and_dr : ∀ y : ℝ, |y| < 1 →
      curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 0 y 0) =
        curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 0 y 0) ∧
      pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) (mkVec4 0 0 y 0) =
        pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) (mkVec4 0 0 y 0) := by
    intro y hy
    obtain ⟨r₁, hr₁_pos, hcol₁⟩ := exists_twoSidedCollar_distortedExtremalKerrDomain4 ha₀ N q
    obtain ⟨r₀, hr₀_pos, hcol₀⟩ :=
      exists_twoSidedCollar_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0)
    let r_star : ℝ := min r₁ r₀
    have hr_pos : 0 < r_star := lt_min hr₁_pos hr₀_pos
    let δ : ℝ := r_star / 2
    have hδ_pos : 0 < δ := half_pos hr_pos
    let W : Set Vec4 := {w : Vec4 | |w 1| < 2 ∧ |w 2| < 1}
    have hW_open : IsOpen W :=
      (isOpen_lt (continuous_abs.comp (coordCLM4 1).continuous) continuous_const).inter
        (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
    let w₀ : Vec4 := mkVec4 0 1 y 0
    have hw₀ : w₀ ∈ W := by
      refine ⟨?_, ?_⟩
      · simp [w₀]
      · simpa [w₀] using hy
    have hW_sub : W ⊆ nhekDomain4 := fun w hw => hw.2
    have hsr_lt : ∀ p ∈ Ioo (-δ) δ ×ˢ W, |p.1 * (p.2 1)| < r_star := by
      intro p ⟨hs, hw⟩
      have hs_abs : |p.1| < r_star / 2 := abs_lt.mpr hs
      rw [abs_mul]
      have h1 : |p.1| * |p.2 1| ≤ |p.1| * 2 :=
        mul_le_mul_of_nonneg_left (le_of_lt hw.1) (abs_nonneg _)
      have h2 : |p.1| * 2 < (r_star / 2) * 2 :=
        mul_lt_mul_of_pos_right hs_abs two_pos
      linarith
    have hBs₁ : ∀ p ∈ Ioo (-δ) δ ×ˢ W, 0 < dekBs a₀ N q (p.1 * (p.2 1)) (p.2 2) := by
      intro p hp
      have hlt1 : |p.1 * (p.2 1)| < r₁ := lt_of_lt_of_le (hsr_lt p hp) (min_le_left _ _)
      have hmem := @hcol₁ (mkVec4 0 (p.1 * (p.2 1)) (p.2 2) 0) ⟨by rw [mkVec4_one]; exact hlt1, by rw [mkVec4_two]; exact hp.2.2⟩
      rw [dekBs_eq_distortedExtremalKerrB]
      simpa using hmem.2
    have hBs₀ : ∀ p ∈ Ioo (-δ) δ ×ˢ W, 0 < (a₀ + p.1 * (p.2 1)) ^ 2 + a₀ ^ 2 * (p.2 2) ^ 2 := by
      intro p hp
      have hlt0 : |p.1 * (p.2 1)| < r₀ := lt_of_lt_of_le (hsr_lt p hp) (min_le_right _ _)
      have hmem := @hcol₀ (mkVec4 0 (p.1 * (p.2 1)) (p.2 2) 0) ⟨by rw [mkVec4_one]; exact hlt0, by rw [mkVec4_two]; exact hp.2.2⟩
      have hBs := (dekZero_helpers a₀ (p.1 * (p.2 1)) (p.2 2)).2.2.2.2.2.2.2.2.2.1
      rw [dekBs_eq_distortedExtremalKerrB] at hBs
      have hp0 : 0 < distortedExtremalKerrB a₀ 2 (fun _ => 0) (p.1 * (p.2 1)) (p.2 2) := by
        simpa using hmem.2
      linarith
    have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
    have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
    have hvac_nhek := satisfiesEinsteinVacuum4_nhekMetric4 ha₀
    have hdet_scaled : ∀ (N' : ℕ) (q' : ℕ → ℝ),
        (∀ u : Vec4, |u 1| < r_star → |u 2| < 1 → u ∈ distortedExtremalKerrDomain4 a₀ N' q') →
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N' q')
          (distortedExtremalKerrDomain4 a₀ N' q') →
        ∀ p ∈ Ioo (-δ) δ ×ˢ W, (dekScaledMetric4 a₀ N' q' p.1 p.2).det ≠ 0 := by
      intro N' q' hcol' hvac' p hp
      by_cases hs0 : p.1 = 0
      · rw [hs0, dekScaledMetric4_zero (ne_of_gt ha₀)]
        exact ne_of_lt (hvac_nhek.lorentzian p.2 hp.2.2).det_neg
      · rw [dekScaledMetric4_eq_pullback a₀ N' q' hs0]
        unfold pullbackSym2_4
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          det_jacobianMat4_nhekBoostDilation4 hs0, one_mul, mul_one]
        have hmem' : nhekBoostDilation4 p.1 p.2 ∈ distortedExtremalKerrDomain4 a₀ N' q' :=
          hcol' _ (by simpa [nhekBoostDilation4] using hsr_lt p hp)
            (by simpa [nhekBoostDilation4] using hp.2.2)
        exact ne_of_lt (hvac'.lorentzian _ hmem').det_neg
    have hdet₁ := hdet_scaled N q
      (fun u hu1 hu2 => hcol₁ ⟨lt_of_lt_of_le hu1 (min_le_left _ _), hu2⟩) hvac₁
    have hdet₀ := hdet_scaled 2 (fun _ => 0)
      (fun u hu1 hu2 => hcol₀ ⟨lt_of_lt_of_le hu1 (min_le_right _ _), hu2⟩) hvac₀
    have hsq_tr := sqParamEqOn_curvatureTrace4 m hW_open
      (fun a b => sqParamEqOn_dekScaledMetric4 ha₀ N q hW_sub hBs₁ hBs₀ a b) hdet₁ hdet₀
    rcases hsq_tr with ⟨hcd₁_sc, hcd₀_sc, H, hH_cd, hH_eq⟩
    -- Connect `curvatureTrace4 m (dekScaledMetric4 ... s) w₀` for `0 < s < δ` with
    -- `curvatureTrace4 m (distortedExtremalKerrMetric4 ...) (mkVec4 0 s y 0)`
    have hpull_s : ∀ (N' : ℕ) (q' : ℕ → ℝ),
        (∀ u : Vec4, |u 1| < r_star → |u 2| < 1 → u ∈ distortedExtremalKerrDomain4 a₀ N' q') →
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N' q')
          (distortedExtremalKerrDomain4 a₀ N' q') →
        ∀ s : ℝ, 0 < s → s < δ →
          curvatureTrace4 m (dekScaledMetric4 a₀ N' q' s) w₀ =
            curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N' q') (mkVec4 0 s y 0) := by
      intro N' q' hcol' hvac' s hs_pos hs_lt
      have hs_ne : s ≠ 0 := ne_of_gt hs_pos
      have hs_mem : s ∈ Ioo (-δ) δ := ⟨by linarith, hs_lt⟩
      have hmaps_s : MapsTo (nhekBoostDilation4 s) W
          (distortedExtremalKerrDomain4 a₀ N' q') := fun w hw =>
        hcol' _ (by simpa [nhekBoostDilation4] using hsr_lt (s, w) ⟨hs_mem, hw⟩)
          (by simpa [nhekBoostDilation4] using hw.2)
      have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
      have hpb_fn : dekScaledMetric4 a₀ N' q' s =
          pullbackSym2_4 (nhekBoostDilation4 s) (distortedExtremalKerrMetric4 a₀ N' q') :=
        funext (dekScaledMetric4_eq_pullback a₀ N' q' hs_ne)
      rw [hpb_fn, curvatureTrace4_pullback_on m hW_open hvac'.isOpen_domain hmaps_s
        ((contDiff_nhekBoostDilation4 s).contDiffOn.of_le h3top)
        (fun a b => (hvac'.smooth a b).of_le h2top)
        (fun u hu => (hvac'.lorentzian u hu).isSymm)
        hw₀
        (by rw [det_jacobianMat4_nhekBoostDilation4 hs_ne]; exact isUnit_one)
        (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac'.lorentzian _ (hmaps_s hw₀)).det_neg))]
      have hDw : nhekBoostDilation4 s w₀ = mkVec4 0 s y 0 := by
        ext i; fin_cases i <;> simp [nhekBoostDilation4, w₀]
      rw [hDw]
    let z₀ : Vec4 := mkVec4 0 0 y 0
    have hz₀_1 : z₀ ∈ distortedExtremalKerrDomain4 a₀ N q :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q ⟨by simp [z₀], by simpa [z₀] using hy⟩
    have hz₀_0 : z₀ ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0)
        ⟨by simp [z₀], by simpa [z₀] using hy⟩
    have htr₁_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q))
        (distortedExtremalKerrDomain4 a₀ N q) :=
      contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
        (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)
    have htr₀_cd : ContDiffOn ℝ (⊤ : ℕ∞)
        (curvatureTrace4 m (extremalKerrMetric4 a₀))
        (distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)) :=
      contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
        (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)
    have hray : ∀ t : ℝ, z₀ + t • basisVec4 1 = mkVec4 0 t y 0 := by
      intro t; ext i; fin_cases i <;> simp [z₀, mkVec4, basisVec4_apply]
    have hd_tr₁ : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0))
        (pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀) 0 := by
      have hd := (htr₁_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hz₀_1)).differentiableAt (by simp)
      simpa [hray] using hasDerivAt_line_pderiv4 hd 1
    have hd_tr₀ : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
        (pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀) 0 := by
      have hd := (htr₀_cd.contDiffAt (hvac₀.isOpen_domain.mem_nhds hz₀_0)).differentiableAt (by simp)
      simpa [hray] using hasDerivAt_line_pderiv4 hd 1
    have h0w_mem : ((0 : ℝ), w₀) ∈ Ioo (-δ) δ ×ˢ W := ⟨⟨by linarith, hδ_pos⟩, hw₀⟩
    have hU_open : IsOpen (Ioo (-δ) δ ×ˢ W) := isOpen_Ioo.prod hW_open
    have hslice_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => (s, w₀)) :=
      contDiff_id.prodMk contDiff_const
    have hd_H : DifferentiableAt ℝ (fun s : ℝ => H (s, w₀)) 0 := by
      change DifferentiableAt ℝ (H ∘ fun s : ℝ => (s, w₀)) 0
      exact ((hH_cd.contDiffAt (hU_open.mem_nhds h0w_mem)).comp 0
        hslice_cd.contDiffAt).differentiableAt (by simp)
    have hd_diff_zero : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (dekScaledMetric4 a₀ N q s) w₀ -
          curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) s) w₀) 0 0 := by
      have hd_prod : HasDerivAt (fun s : ℝ => s ^ 2 * H (s, w₀)) 0 0 := by
        have hpow2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          simpa using hasDerivAt_pow 2 (0 : ℝ)
        simpa using hpow2.fun_mul hd_H.hasDerivAt
      refine hd_prod.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, hδ_pos⟩ : (0 : ℝ) ∈ Ioo (-δ) δ)]
        with s hs
      exact hH_eq (s, w₀) ⟨hs, hw₀⟩
    -- Compare `(tr₁ - tr₀)` with `(sc₁ - sc₀)` on `(0, δ)`:
    have hd_sub_tr : HasDerivAt
        (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
          curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
        (pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ -
          pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀) 0 :=
      hd_tr₁.sub hd_tr₀
    have hne_pos : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hev_pos :
        (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
          curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun s : ℝ => curvatureTrace4 m (dekScaledMetric4 a₀ N q s) w₀ -
          curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) s) w₀) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hδ_pos)] with s hs_pos hs_lt
      rw [hpull_s N q (fun u hu1 hu2 => hcol₁ ⟨lt_of_lt_of_le hu1 (min_le_left _ _), hu2⟩)
        hvac₁ s hs_pos hs_lt,
        hpull_s 2 (fun _ => 0) (fun u hu1 hu2 => hcol₀ ⟨lt_of_lt_of_le hu1 (min_le_right _ _), hu2⟩)
        hvac₀ s hs_pos hs_lt, extremalKerrMetric4]
    have hval0 : curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) z₀ -
        curvatureTrace4 m (extremalKerrMetric4 a₀) z₀ = 0 := by
      have ht1 : Tendsto
          (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
            curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
          (𝓝[>] (0 : ℝ))
          (𝓝 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) z₀ -
            curvatureTrace4 m (extremalKerrMetric4 a₀) z₀)) :=
        hd_sub_tr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto
          (fun s : ℝ => curvatureTrace4 m (dekScaledMetric4 a₀ N q s) w₀ -
            curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) s) w₀)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0val : curvatureTrace4 m (dekScaledMetric4 a₀ N q 0) w₀ -
            curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) 0) w₀ = 0 := by
          have := hH_eq (0, w₀) h0w_mem; simpa using this
        simpa [h0val] using hd_diff_zero.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique ht1 (ht2.congr' hev_pos.symm)
    have hderiv0 :
        pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ -
          pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀ = 0 := by
      have h0sc : curvatureTrace4 m (dekScaledMetric4 a₀ N q 0) w₀ -
          curvatureTrace4 m (dekScaledMetric4 a₀ 2 (fun _ => 0) 0) w₀ = 0 := by
        have := hH_eq (0, w₀) h0w_mem; simpa using this
      have hw1 : HasDerivWithinAt
          (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
            curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0))
          (pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ -
            pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀) (Ioi 0) 0 :=
        hd_sub_tr.hasDerivWithinAt
      have hw2 : HasDerivWithinAt
          (fun s : ℝ => curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 0 s y 0) -
            curvatureTrace4 m (extremalKerrMetric4 a₀) (mkVec4 0 s y 0)) 0 (Ioi 0) 0 :=
        hd_diff_zero.hasDerivWithinAt.congr_of_eventuallyEq hev_pos (by rw [hval0, h0sc])
      have hlin := congr_arg (fun L : ℝ →L[ℝ] ℝ => L 1) ((uniqueDiffWithinAt_Ioi (0 : ℝ)).eq hw1 hw2)
      simpa using hlin
    exact ⟨sub_eq_zero.mp hval0, sub_eq_zero.mp hderiv0⟩
  -- Extend from `(0, 0, y, 0)` to arbitrary `x = (v, 0, y, φ) ∈ nhekHorizon4` by `(v, φ)` invariance
  have hx_dek : x ∈ distortedExtremalKerrDomain4 a₀ N q :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx
  have hx_kerr : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hd₁ : DifferentiableAt ℝ
      (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) x :=
    ((contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
      (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)).contDiffAt
      (hvac₁.isOpen_domain.mem_nhds hx_dek)).differentiableAt (by simp)
  have hd₀ : DifferentiableAt ℝ (curvatureTrace4 m (extremalKerrMetric4 a₀)) x :=
    ((contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx_kerr)).differentiableAt (by simp)
  have hval_pt : ∀ u : Vec4, u ∈ nhekHorizon4 →
      curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q) u =
        curvatureTrace4 m (extremalKerrMetric4 a₀) u := by
    intro u hu
    have hu₁ := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hu
    have hu₀ := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hu
    rw [curvatureTrace4_dek_indep_v_phi m ha₀ N q (y := mkVec4 0 0 (u 2) 0) hu₁
        (by simp [hu.1]) (by simp),
      extremalKerrMetric4,
      curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0) (y := mkVec4 0 0 (u 2) 0) hu₀
        (by simp [hu.1]) (by simp),
      ← extremalKerrMetric4]
    exact (hval_and_dr (u 2) hu.2).1
  refine ⟨hval_pt x hx, fun μ => ?_⟩
  fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [pderiv4_eq_zero_of_indep hd₁ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hx_dek.1, by simpa [basisVec4_apply] using hx_dek.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])),
      pderiv4_eq_zero_of_indep hd₀ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0)
          ⟨by simpa [basisVec4_apply] using hx_kerr.1, by simpa [basisVec4_apply] using hx_kerr.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]))]
  · let z₀ : Vec4 := mkVec4 0 0 (x 2) 0
    have hz₀_1 : z₀ ∈ distortedExtremalKerrDomain4 a₀ N q :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q ⟨by simp [z₀], by simpa [z₀] using hx.2⟩
    have hz₀_0 : z₀ ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
      nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0)
        ⟨by simp [z₀], by simpa [z₀] using hx.2⟩
    have hd₁_z : DifferentiableAt ℝ
        (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ :=
      ((contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
        (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)).contDiffAt
        (hvac₁.isOpen_domain.mem_nhds hz₀_1)).differentiableAt (by simp)
    have hd₀_z : DifferentiableAt ℝ (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀ :=
      ((contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
        (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
        (hvac₀.isOpen_domain.mem_nhds hz₀_0)).differentiableAt (by simp)
    have hsh1 : pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) x =
        pderiv4 1 (curvatureTrace4 m (distortedExtremalKerrMetric4 a₀ N q)) z₀ := by
      refine pderiv4_eq_of_hasDerivAt hd₁ ((hasDerivAt_line_pderiv4 hd₁_z 1).congr_of_eventuallyEq ?_)
      have hopen : IsOpen ((fun t : ℝ => x + t • basisVec4 1) ⁻¹'
          distortedExtremalKerrDomain4 a₀ N q) :=
        hvac₁.isOpen_domain.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hx_dek)] with t ht
      exact curvatureTrace4_dek_indep_v_phi m ha₀ N q ht
        (by simp [z₀, hx.1, basisVec4_apply]) (by simp [z₀, basisVec4_apply])
    have hsh0 : pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) x =
        pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) z₀ := by
      refine pderiv4_eq_of_hasDerivAt hd₀ ((hasDerivAt_line_pderiv4 hd₀_z 1).congr_of_eventuallyEq ?_)
      have hopen : IsOpen ((fun t : ℝ => x + t • basisVec4 1) ⁻¹'
          distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)) :=
        hvac₀.isOpen_domain.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using hx_kerr)] with t ht
      exact curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0) ht
        (by simp [z₀, hx.1, basisVec4_apply]) (by simp [z₀, basisVec4_apply])
    rw [hsh1, hsh0, (hval_and_dr (x 2) hx.2).2]
  · refine pderiv4_eq_of_hasDerivAt hd₁ ((hasDerivAt_line_pderiv4 hd₀ 2).congr_of_eventuallyEq ?_)
    have hopen : IsOpen {t : ℝ | |(x + t • basisVec4 2) 2| < 1} :=
      isOpen_lt (continuous_abs.comp ((coordCLM4 2).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using hx.2)] with t ht
    exact hval_pt (x + t • basisVec4 2) ⟨by simp [hx.1, basisVec4_apply], ht⟩
  · rw [pderiv4_eq_zero_of_indep hd₁ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hx_dek.1, by simpa [basisVec4_apply] using hx_dek.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])),
      pderiv4_eq_zero_of_indep hd₀ (fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ 2 (fun _ => 0)
          ⟨by simpa [basisVec4_apply] using hx_kerr.1, by simpa [basisVec4_apply] using hx_kerr.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]))]

/-- Closed-form horizon values and radial derivatives of `curvatureTrace4` on
`extremalKerrMetric4 a₀`. -/
private lemma extremalKerr_curvatureTrace_horizon_rjet {a₀ : ℝ} (ha₀ : 0 < a₀)
    {x : Vec4} (hx : x ∈ nhekHorizon4) :
    let y := x 2
    let GK := extremalKerrMetric4 a₀
    curvatureTrace4 2 GK x =
      12 * (1 - y ^ 2) * (y ^ 4 - 14 * y ^ 2 + 1) / (a₀ ^ 4 * (1 + y ^ 2) ^ 6) ∧
    pderiv4 1 (curvatureTrace4 2 GK) x =
      72 * (7 * y ^ 6 - 35 * y ^ 4 + 21 * y ^ 2 - 1) / (a₀ ^ 5 * (1 + y ^ 2) ^ 7) ∧
    curvatureTrace4 3 GK x =
      12 * (3 * y ^ 2 - 1) * (3 * y ^ 6 - 27 * y ^ 4 + 33 * y ^ 2 - 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 9) ∧
    pderiv4 1 (curvatureTrace4 3 GK) x =
      108 * (y ^ 2 - 1) * (y ^ 8 - 44 * y ^ 6 + 166 * y ^ 4 - 44 * y ^ 2 + 1) /
        (a₀ ^ 7 * (1 + y ^ 2) ^ 10) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 GK x) ^ 2 - curvatureTrace4 4 GK x =
      36 / (a₀ ^ 8 * (1 + y ^ 2) ^ 6) := by
  dsimp only
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have hS0 : (a₀ + (0 : ℝ)) ^ 2 + a₀ ^ 2 * y ^ 2 ≠ 0 := by
    have : (a₀ + (0 : ℝ)) ^ 2 + a₀ ^ 2 * y ^ 2 = a₀ ^ 2 * (1 + y ^ 2) := by ring
    rw [this]; exact mul_ne_zero (pow_ne_zero 2 ha) h1p
  have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hx₀ : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx
  have hline_hd : ∀ m : ℕ,
      HasDerivAt (fun t : ℝ => curvatureTrace4 m (extremalKerrMetric4 a₀) (x + t • basisVec4 1))
        (pderiv4 1 (curvatureTrace4 m (extremalKerrMetric4 a₀)) x) 0 := fun m => by
    have hd := ((contDiffOn_curvatureTrace4 m hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx₀)).differentiableAt (by simp)
    exact hasDerivAt_line_pderiv4 hd 1
  have hR : HasDerivAt (fun t : ℝ => a₀ + t) 1 0 := (hasDerivAt_id 0).const_add a₀
  have hd_S : HasDerivAt (fun t : ℝ => (a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) (2 * a₀) 0 := by
    simpa using (hR.pow 2).add_const (a₀ ^ 2 * y ^ 2)
  have hd_S3 : HasDerivAt (fun t : ℝ => ((a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 3)
      (6 * a₀ ^ 5 * (1 + y ^ 2) ^ 2) 0 :=
    (hd_S.pow 3).congr_deriv (by ring)
  have hd_S6 : HasDerivAt (fun t : ℝ => ((a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6)
      (12 * a₀ ^ 11 * (1 + y ^ 2) ^ 5) 0 :=
    (hd_S.pow 6).congr_deriv (by ring)
  have hS0_fac : a₀ ^ 2 + a₀ ^ 2 * y ^ 2 = a₀ ^ 2 * (1 + y ^ 2) := by ring
  have hd_alpha : HasDerivAt (fun t : ℝ => kerrWeylAlpha a₀ (a₀ + t) y)
      (3 * (-y ^ 4 + 6 * y ^ 2 - 1) / (a₀ ^ 3 * (1 + y ^ 2) ^ 4)) 0 := by
    unfold kerrWeylAlpha
    have hnum : HasDerivAt (fun t : ℝ => a₀ * (a₀ + t) * ((a₀ + t) ^ 2 - 3 * a₀ ^ 2 * y ^ 2))
        (3 * a₀ ^ 3 * (1 - y ^ 2)) 0 :=
      (((hR.const_mul a₀).mul ((hR.pow 2).sub_const (3 * a₀ ^ 2 * y ^ 2)))).congr_deriv
        (by dsimp only [Pi.pow_apply]; ring)
    refine (hnum.div hd_S3 (pow_ne_zero 3 hS0)).congr_deriv ?_
    simp only [add_zero, hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hd_beta : HasDerivAt (fun t : ℝ => kerrWeylBeta a₀ (a₀ + t) y)
      (12 * y * (1 - y ^ 2) / (a₀ ^ 3 * (1 + y ^ 2) ^ 4)) 0 := by
    unfold kerrWeylBeta
    have hnum : HasDerivAt (fun t : ℝ => a₀ ^ 2 * y * (a₀ ^ 2 * y ^ 2 - 3 * (a₀ + t) ^ 2))
        (-6 * a₀ ^ 3 * y) 0 :=
      ((((hR.pow 2).const_mul 3).const_sub (a₀ ^ 2 * y ^ 2)).const_mul
        (a₀ ^ 2 * y)).congr_deriv (by simp only [add_zero]; ring)
    refine (hnum.div hd_S3 (pow_ne_zero 3 hS0)).congr_deriv ?_
    simp only [add_zero, hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have halpha0 : kerrWeylAlpha a₀ a₀ y =
      (1 - 3 * y ^ 2) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3) := by
    unfold kerrWeylAlpha; rw [hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hbeta0 : kerrWeylBeta a₀ a₀ y =
      y * (y ^ 2 - 3) / (a₀ ^ 2 * (1 + y ^ 2) ^ 3) := by
    unfold kerrWeylBeta; rw [hS0_fac]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hd_R2 : HasDerivAt
      (fun t : ℝ => 12 * (kerrWeylAlpha a₀ (a₀ + t) y ^ 2 - kerrWeylBeta a₀ (a₀ + t) y ^ 2))
      (72 * (7 * y ^ 6 - 35 * y ^ 4 + 21 * y ^ 2 - 1) / (a₀ ^ 5 * (1 + y ^ 2) ^ 7)) 0 := by
    refine (((hd_alpha.pow 2).sub (hd_beta.pow 2)).const_mul 12).congr_deriv ?_
    simp only [Nat.reduceSub, pow_one, add_zero, halpha0, hbeta0]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hd_R3 : HasDerivAt
      (fun t : ℝ => 12 * (kerrWeylAlpha a₀ (a₀ + t) y ^ 3 -
        3 * kerrWeylAlpha a₀ (a₀ + t) y * kerrWeylBeta a₀ (a₀ + t) y ^ 2))
      (108 * (y ^ 2 - 1) * (y ^ 8 - 44 * y ^ 6 + 166 * y ^ 4 - 44 * y ^ 2 + 1) /
        (a₀ ^ 7 * (1 + y ^ 2) ^ 10)) 0 := by
    refine (((hd_alpha.pow 3).sub
      ((hd_alpha.const_mul 3).mul (hd_beta.pow 2))).const_mul 12).congr_deriv ?_
    simp only [Nat.reduceSub, Pi.pow_apply, add_zero, halpha0, hbeta0]
    generalize hP : 1 + y ^ 2 = P at h1p ⊢
    apply sub_eq_zero.mp; field_simp [ha, h1p]; rw [← hP]; ring
  have hjet2 := eq_and_deriv_eq_of_eqOn_Ioi (hline_hd 2) hd_R2 fun t ht => by
    have hpos : 0 < (x + t • basisVec4 1) 1 := by simpa [hx.1, basisVec4_apply] using ht
    have hy_mem : |(x + t • basisVec4 1) 2| < 1 := by simpa [basisVec4_apply] using hx.2
    have h := (curvatureTrace4_extremalKerr_pos ha₀ hpos hy_mem).1
    simpa [hx.1, basisVec4_apply, y] using h
  have hjet3 := eq_and_deriv_eq_of_eqOn_Ioi (hline_hd 3) hd_R3 fun t ht => by
    have hpos : 0 < (x + t • basisVec4 1) 1 := by simpa [hx.1, basisVec4_apply] using ht
    have hy_mem : |(x + t • basisVec4 1) 2| < 1 := by simpa [basisVec4_apply] using hx.2
    have h := (curvatureTrace4_extremalKerr_pos ha₀ hpos hy_mem).2.1
    simpa [hx.1, basisVec4_apply, y] using h
  have hI2_0 : curvatureTrace4 2 (extremalKerrMetric4 a₀) x =
      12 * (1 - y ^ 2) * (y ^ 4 - 14 * y ^ 2 + 1) / (a₀ ^ 4 * (1 + y ^ 2) ^ 6) := by
    have h0 := hjet2.1
    simp only [zero_smul, add_zero, halpha0, hbeta0] at h0
    rw [h0]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hI3_0 : curvatureTrace4 3 (extremalKerrMetric4 a₀) x =
      12 * (3 * y ^ 2 - 1) * (3 * y ^ 6 - 27 * y ^ 4 + 33 * y ^ 2 - 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 9) := by
    have h0 := hjet3.1
    simp only [zero_smul, add_zero, halpha0, hbeta0] at h0
    rw [h0]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hK4_0 : (1 / 2 : ℝ) * (curvatureTrace4 2 (extremalKerrMetric4 a₀) x) ^ 2 -
      curvatureTrace4 4 (extremalKerrMetric4 a₀) x =
      36 / (a₀ ^ 8 * (1 + y ^ 2) ^ 6) := by
    have hd_lhs : HasDerivAt
        (fun t : ℝ => (1 / 2 : ℝ) *
          (curvatureTrace4 2 (extremalKerrMetric4 a₀) (x + t • basisVec4 1)) ^ 2 -
          curvatureTrace4 4 (extremalKerrMetric4 a₀) (x + t • basisVec4 1))
        ((1 / 2 : ℝ) * (2 * curvatureTrace4 2 (extremalKerrMetric4 a₀) (x + (0 : ℝ) • basisVec4 1) ^ (2 - 1) *
          pderiv4 1 (curvatureTrace4 2 (extremalKerrMetric4 a₀)) x) -
          pderiv4 1 (curvatureTrace4 4 (extremalKerrMetric4 a₀)) x) 0 :=
      (((hline_hd 2).pow 2).const_mul (1 / 2 : ℝ)).sub (hline_hd 4)
    have hd_rhs : HasDerivAt
        (fun t : ℝ => 36 * a₀ ^ 4 / ((a₀ + t) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6)
        ((0 * ((a₀ + 0) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6 -
          36 * a₀ ^ 4 * (12 * a₀ ^ 11 * (1 + y ^ 2) ^ 5)) /
          (((a₀ + 0) ^ 2 + a₀ ^ 2 * y ^ 2) ^ 6) ^ 2) 0 :=
      (hasDerivAt_const 0 (36 * a₀ ^ 4)).div hd_S6 (pow_ne_zero 6 hS0)
    have h0 := (eq_and_deriv_eq_of_eqOn_Ioi hd_lhs hd_rhs fun t ht => by
      have hpos : 0 < (x + t • basisVec4 1) 1 := by simpa [hx.1, basisVec4_apply] using ht
      have hy_mem : |(x + t • basisVec4 1) 2| < 1 := by simpa [basisVec4_apply] using hx.2
      have h := (curvatureTrace4_extremalKerr_pos ha₀ hpos hy_mem).2.2
      simpa [hx.1, basisVec4_apply, y] using h).1
    simp only [zero_smul, add_zero] at h0
    rw [h0]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  exact ⟨hI2_0, hjet2.2, hI3_0, hjet3.2, hK4_0⟩

/-- Explicit closed-form horizon values and nonvanishing `(r, y)`-Jacobian determinant of
`(curvatureTrace4 2, curvatureTrace4 3)` together with
`(1/2) (curvatureTrace4 2)² - curvatureTrace4 4 = 36 / (a₀⁸ (1 + y²)⁶)` across ALL multipole
sequences `(N, q)` on `nhekHorizon4`. -/
theorem dek_curvatureTrace_horizon_universal {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) {x : Vec4} (hx : x ∈ nhekHorizon4) :
    let y := x 2
    let G := distortedExtremalKerrMetric4 a₀ N q
    curvatureTrace4 2 G x =
      12 * (1 - y ^ 2) * (y ^ 4 - 14 * y ^ 2 + 1) / (a₀ ^ 4 * (1 + y ^ 2) ^ 6) ∧
    curvatureTrace4 3 G x =
      12 * (3 * y ^ 2 - 1) * (3 * y ^ 6 - 27 * y ^ 4 + 33 * y ^ 2 - 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 9) ∧
    (1 / 2 : ℝ) * (curvatureTrace4 2 G x) ^ 2 - curvatureTrace4 4 G x =
      36 / (a₀ ^ 8 * (1 + y ^ 2) ^ 6) ∧
    pderiv4 1 (curvatureTrace4 2 G) x * pderiv4 2 (curvatureTrace4 3 G) x -
      pderiv4 2 (curvatureTrace4 2 G) x * pderiv4 1 (curvatureTrace4 3 G) x =
      7776 * y * (3 - y ^ 2) / (a₀ ^ 11 * (1 + y ^ 2) ^ 10) := by
  dsimp only
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  obtain ⟨hv2, hd2⟩ := dek_curvatureTrace_horizon_eq_kerr 2 ha₀ N q hx
  obtain ⟨hv3, hd3⟩ := dek_curvatureTrace_horizon_eq_kerr 3 ha₀ N q hx
  obtain ⟨hv4, _⟩ := dek_curvatureTrace_horizon_eq_kerr 4 ha₀ N q hx
  obtain ⟨hI2_0, hdr2, hI3_0, hdr3, hK4_0⟩ := extremalKerr_curvatureTrace_horizon_rjet ha₀ hx
  have hvac₀ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ 2 (fun _ => 0)
  have hx₀ : x ∈ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0) :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx
  have hopen : IsOpen {t : ℝ | |(x + t • basisVec4 2) 2| < 1} :=
    isOpen_lt (continuous_abs.comp ((coordCLM4 2).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const)))) continuous_const
  have hd_y2 : pderiv4 2 (curvatureTrace4 2 (extremalKerrMetric4 a₀)) x =
      72 * y * (y ^ 6 - 21 * y ^ 4 + 35 * y ^ 2 - 7) / (a₀ ^ 4 * (1 + y ^ 2) ^ 7) := by
    have hd_at := ((contDiffOn_curvatureTrace4 2 hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx₀)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hd_at ?_
    have hy_t : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
    have hnum : HasDerivAt
        (fun t : ℝ => 12 * (1 - (y + t) ^ 2) * ((y + t) ^ 4 - 14 * (y + t) ^ 2 + 1))
        (24 * y * (-3 * y ^ 4 + 30 * y ^ 2 - 15)) 0 :=
      ((((hy_t.pow 2).const_sub 1).const_mul 12).mul
        (((hy_t.pow 4).sub ((hy_t.pow 2).const_mul 14)).add_const 1)).congr_deriv
        (by simp only [Pi.pow_apply, Pi.sub_apply, add_zero]; ring)
    have hden : HasDerivAt (fun t : ℝ => a₀ ^ 4 * (1 + (y + t) ^ 2) ^ 6)
        (12 * a₀ ^ 4 * y * (1 + y ^ 2) ^ 5) 0 :=
      ((((hy_t.pow 2).const_add 1).pow 6).const_mul (a₀ ^ 4)).congr_deriv
        (by simp only [Pi.pow_apply, add_zero]; ring)
    have hrat : HasDerivAt
        (fun t : ℝ => 12 * (1 - (y + t) ^ 2) * ((y + t) ^ 4 - 14 * (y + t) ^ 2 + 1) /
          (a₀ ^ 4 * (1 + (y + t) ^ 2) ^ 6))
        (72 * y * (y ^ 6 - 21 * y ^ 4 + 35 * y ^ 2 - 7) / (a₀ ^ 4 * (1 + y ^ 2) ^ 7)) 0 := by
      refine (hnum.div hden (by simp [ha, h1p])).congr_deriv ?_
      simp only [add_zero]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hrat.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simpa using hx.2)] with t ht
    have hmem_h : x + t • basisVec4 2 ∈ nhekHorizon4 := ⟨by simp [hx.1, basisVec4_apply], ht⟩
    have h := (extremalKerr_curvatureTrace_horizon_rjet ha₀ hmem_h).1
    simpa [y, basisVec4_apply] using h
  have hd_y3 : pderiv4 2 (curvatureTrace4 3 (extremalKerrMetric4 a₀)) x =
      -216 * y * (y ^ 4 - 10 * y ^ 2 + 5) * (5 * y ^ 4 - 10 * y ^ 2 + 1) /
        (a₀ ^ 6 * (1 + y ^ 2) ^ 10) := by
    have hd_at := ((contDiffOn_curvatureTrace4 3 hvac₀.isOpen_domain hvac₀.smooth
      (fun u hu => ne_of_lt (hvac₀.lorentzian u hu).det_neg)).contDiffAt
      (hvac₀.isOpen_domain.mem_nhds hx₀)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hd_at ?_
    have hy_t : HasDerivAt (fun t : ℝ => y + t) 1 0 := (hasDerivAt_id 0).const_add y
    have hnum : HasDerivAt
        (fun t : ℝ => 12 * (3 * (y + t) ^ 2 - 1) *
          (3 * (y + t) ^ 6 - 27 * (y + t) ^ 4 + 33 * (y + t) ^ 2 - 1))
        (72 * y * (12 * y ^ 6 - 84 * y ^ 4 + 84 * y ^ 2 - 12)) 0 :=
      (((((hy_t.pow 2).const_mul 3).sub_const 1).const_mul 12).mul
        ((((hy_t.pow 6).const_mul 3).sub ((hy_t.pow 4).const_mul 27)).add
          ((hy_t.pow 2).const_mul 33) |>.sub_const 1)).congr_deriv
        (by simp only [Pi.pow_apply, Pi.sub_apply, Pi.add_apply, add_zero]; ring)
    have hden : HasDerivAt (fun t : ℝ => a₀ ^ 6 * (1 + (y + t) ^ 2) ^ 9)
        (18 * a₀ ^ 6 * y * (1 + y ^ 2) ^ 8) 0 :=
      ((((hy_t.pow 2).const_add 1).pow 9).const_mul (a₀ ^ 6)).congr_deriv
        (by simp only [Pi.pow_apply, add_zero]; ring)
    have hrat : HasDerivAt
        (fun t : ℝ => 12 * (3 * (y + t) ^ 2 - 1) *
          (3 * (y + t) ^ 6 - 27 * (y + t) ^ 4 + 33 * (y + t) ^ 2 - 1) /
          (a₀ ^ 6 * (1 + (y + t) ^ 2) ^ 9))
        (-216 * y * (y ^ 4 - 10 * y ^ 2 + 5) * (5 * y ^ 4 - 10 * y ^ 2 + 1) /
          (a₀ ^ 6 * (1 + y ^ 2) ^ 10)) 0 := by
      refine (hnum.div hden (by simp [ha, h1p])).congr_deriv ?_
      simp only [add_zero]; apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hrat.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds (by simpa using hx.2)] with t ht
    have hmem_h : x + t • basisVec4 2 ∈ nhekHorizon4 := ⟨by simp [hx.1, basisVec4_apply], ht⟩
    have h := (extremalKerr_curvatureTrace_horizon_rjet ha₀ hmem_h).2.2.1
    simpa [y, basisVec4_apply] using h
  refine ⟨by rw [hv2, hI2_0], by rw [hv3, hI3_0], by rw [hv2, hv4, hK4_0], ?_⟩
  rw [hd2 1, hd3 2, hd2 2, hd3 1, hdr2, hdr3, hd_y2, hd_y3]
  dsimp only [y] at h1p ⊢
  apply sub_eq_zero.mp
  field_simp [ha, h1p]
  ring

/-! ### 2. Calabi–Hartman `C² ⟹ C^∞` Bootstrap, Equatorial Reflection, and Unmarked Non-Isometry -/

private lemma contDiffOn_succ_of_pderiv4 {n : ℕ} {f : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hdf : DifferentiableOn ℝ f U)
    (hpd : ∀ a : Fin 4, ContDiffOn ℝ (n : WithTop ℕ∞) (pderiv4 a f) U) :
    ContDiffOn ℝ (((n + 1 : ℕ) : WithTop ℕ∞)) f U := by
  have hcast : (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hdf, fun h => by simp at h, ?_⟩
  have hfd_eq : ∀ x : Vec4, fderiv ℝ f x = ∑ a : Fin 4, (pderiv4 a f x) • coordCLM4 a := by
    intro x; ext v
    rw [fderiv_apply_eq_sum_pderiv4, _root_.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [coordCLM4_apply, smul_eq_mul, mul_comm]
  exact (ContDiffOn.sum fun a _ => (hpd a).smul contDiffOn_const).congr fun x _ => hfd_eq x

private lemma christoffel4_congr_open {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ x ∈ U, g₁ x = g₂ x) {x : Vec4} (hx : x ∈ U) (c a b : Fin 4) :
    christoffel4 g₁ x c a b = christoffel4 g₂ x c a b := by
  unfold christoffel4
  rw [heq x hx]
  congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
  have hpd : ∀ u p q : Fin 4,
      pderiv4 u (fun z => g₁ z p q) x = pderiv4 u (fun z => g₂ z p q) x := fun u p q => by
    refine pderiv4_eq_of_eventuallyEq ?_ u
    filter_upwards [hU.mem_nhds hx] with z hz
    exact congr_fun (congr_fun (heq z hz) p) q
  rw [hpd a b ρ, hpd b a ρ, hpd ρ a b]

/-- **Calabi–Hartman / Myers–Steenrod `C² ⟹ C^∞` smoothness bootstrap** for unmarked local
isometries between smooth nondegenerate symmetric metrics on open subsets of `ℝ⁴`. -/
theorem contDiffOn_top_of_isLocalIsometry4 {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {g₁ g₂ : Sym2Field4} {U₁ U₂ : Set Vec4} {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k g₁ g₂ U₁ U₂ ψ)
    (hg₁ : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g₁ x μ ν) U₁)
    (hg₂ : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => g₂ y μ ν) U₂)
    (hg₂_symm : ∀ y ∈ U₂, (g₂ y).IsSymm)
    (hdet₁ : ∀ x ∈ U₁, (g₁ x).det ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ := by
  have hψ2 : ContDiffOn ℝ (2 : WithTop ℕ∞) ψ U₁ :=
    hψ.contDiff.of_le (WithTop.coe_le_coe.mpr hk)
  have hdet₂_ψ : ∀ x ∈ U₁, (g₂ (ψ x)).det ≠ 0 := by
    intro x hx
    have hd := hdet₁ x hx
    rw [← hψ.pullback_metric x hx] at hd
    unfold pullbackSym2_4 at hd
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    intro h0; exact hd (by rw [h0]; ring)
  have hpde : ∀ x ∈ U₁, ∀ r a b : Fin 4,
      pderiv4 a (pderiv4 b (fun z => ψ z r)) x =
        (∑ c : Fin 4, jacobianMat4 ψ x r c * christoffel4 g₁ x c a b) -
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) := by
    intro x hx r a b
    have hJ : IsUnit (jacobianMat4 ψ x).det :=
      isUnit_iff_ne_zero.mpr (hψ.jacobian_det_ne_zero x hx)
    have hG : IsUnit (g₂ (ψ x)).det := isUnit_iff_ne_zero.mpr (hdet₂_ψ x hx)
    have hg₂_1 : ∀ p q : Fin 4, ContDiffOn ℝ 1 (fun z => g₂ z p q) U₂ := fun p q =>
      (hg₂ p q).of_le (by simp)
    have hlaw : ∀ c : Fin 4,
        christoffel4 g₁ x c a b =
          ∑ m : Fin 4, (jacobianMat4 ψ x)⁻¹ c m *
            ((∑ p : Fin 4, ∑ q : Fin 4,
                christoffel4 g₂ (ψ x) m p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
             pderiv4 a (pderiv4 b (fun z => ψ z m)) x) := fun c => by
      rw [← christoffel4_congr_open hψ.isOpen_src hψ.pullback_metric hx c a b]
      exact christoffel4_pullback_on hψ.isOpen_src hψ.isOpen_dst hψ.mapsTo hψ2 hg₂_1 hg₂_symm
        hx hJ hG c a b
    have hmul : ∑ c : Fin 4, jacobianMat4 ψ x r c * christoffel4 g₁ x c a b =
        (∑ p : Fin 4, ∑ q : Fin 4,
          christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
        pderiv4 a (pderiv4 b (fun z => ψ z r)) x := by
      simp_rw [hlaw, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have hinv := Matrix.mul_nonsing_inv (jacobianMat4 ψ x) hJ
      have hcollapse : ∀ m : Fin 4,
          (∑ c : Fin 4, jacobianMat4 ψ x r c * (jacobianMat4 ψ x)⁻¹ c m) =
            if r = m then (1 : ℝ) else 0 := fun m => by
        have hm := congr_fun (congr_fun hinv r) m
        simpa [Matrix.mul_apply, Matrix.one_apply] using hm
      calc
        ∑ y : Fin 4, ∑ x_1 : Fin 4,
            jacobianMat4 ψ x r x_1 * (jacobianMat4 ψ x)⁻¹ x_1 y *
              ((∑ p : Fin 4, ∑ q : Fin 4,
                  christoffel4 g₂ (ψ x) y p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
                pderiv4 a (pderiv4 b (fun z => ψ z y)) x)
          = ∑ y : Fin 4,
              (∑ x_1 : Fin 4, jacobianMat4 ψ x r x_1 * (jacobianMat4 ψ x)⁻¹ x_1 y) *
              ((∑ p : Fin 4, ∑ q : Fin 4,
                  christoffel4 g₂ (ψ x) y p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
                pderiv4 a (pderiv4 b (fun z => ψ z y)) x) := by
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.sum_mul]
        _ = (∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) +
            pderiv4 a (pderiv4 b (fun z => ψ z r)) x := by
              simp_rw [hcollapse]; simp
    linarith
  have hchr₁ : ∀ c a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => christoffel4 g₁ x c a b) U₁ :=
    fun c a b => contDiffOn_christoffel4 hψ.isOpen_src hg₁ hdet₁ c a b
  -- Note `g₂` might only be known nondegenerate along `ψ '' U₁`; shrink `U₂` to
  -- `U₂' := {y ∈ U₂ | (g₂ y).det ≠ 0}` which is open and contains `ψ '' U₁`.
  let U₂' : Set Vec4 := {y ∈ U₂ | (g₂ y).det ≠ 0}
  have hU₂'_open : IsOpen U₂' := by
    rw [isOpen_iff_mem_nhds]
    intro y ⟨hyU, hydet⟩
    have hcd_det : ContinuousAt (fun z => (g₂ z).det) y := by
      have hg_at : ∀ a b : Fin 4, ContDiffAt ℝ (1 : ℕ∞ω) (fun z => g₂ z a b) y :=
        fun a b => ((hg₂ a b).of_le (by simp)).contDiffAt (hψ.isOpen_dst.mem_nhds hyU)
      exact (contDiffAt_matrix_det4 hg_at).continuousAt
    exact Filter.inter_mem (hψ.isOpen_dst.mem_nhds hyU) (hcd_det.eventually_ne hydet)
  have hmaps' : MapsTo ψ U₁ U₂' := fun x hx => ⟨hψ.mapsTo hx, hdet₂_ψ x hx⟩
  have hchr₂ : ∀ r p q : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun y => christoffel4 g₂ y r p q) U₂' :=
    fun r p q => contDiffOn_christoffel4 hU₂'_open
      (fun a b => (hg₂ a b).mono fun _ hz => hz.1) (fun _ hz => hz.2) r p q
  have hboot : ∀ m : ℕ, ContDiffOn ℝ (((m + 2 : ℕ) : WithTop ℕ∞)) ψ U₁ := by
    intro m
    induction m with
    | zero => simpa using hψ2
    | succ m ih =>
      have hcoord : ∀ r : Fin 4,
          ContDiffOn ℝ (((m + 2 : ℕ) : WithTop ℕ∞)) (fun z => ψ z r) U₁ :=
        fun r => (contDiff_coord4 r).comp_contDiffOn ih
      have hJ_cd : ∀ p a : Fin 4,
          ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞)) (fun z => jacobianMat4 ψ z p a) U₁ := by
        intro p a x hx
        have hfx : ContDiffAt ℝ (((m + 2 : ℕ) : ℕ∞ω)) (fun z => ψ z p) x :=
          (hcoord p).contDiffAt (hψ.isOpen_src.mem_nhds hx)
        exact (contDiffAt_pderiv4 a hfx (by norm_cast)).contDiffWithinAt
      have hJ_diff : ∀ r b : Fin 4, DifferentiableOn ℝ (pderiv4 b (fun z => ψ z r)) U₁ :=
        fun r b => (hJ_cd r b).differentiableOn (by simp)
      have hψ_diff : ∀ r : Fin 4, DifferentiableOn ℝ (fun z => ψ z r) U₁ :=
        fun r => (hcoord r).differentiableOn (by simp)
      have hdd_cd : ∀ r a b : Fin 4,
          ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
            (pderiv4 a (pderiv4 b (fun z => ψ z r))) U₁ := by
        intro r a b
        have hrhs1 : ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
            (fun x => ∑ c : Fin 4, jacobianMat4 ψ x r c * christoffel4 g₁ x c a b) U₁ :=
          ContDiffOn.sum fun c _ =>
            (hJ_cd r c).mul ((hchr₁ c a b).of_le (WithTop.coe_le_coe.mpr le_top))
        have hrhs2 : ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
            (fun x => ∑ p : Fin 4, ∑ q : Fin 4,
              christoffel4 g₂ (ψ x) r p q * jacobianMat4 ψ x p a * jacobianMat4 ψ x q b) U₁ :=
          ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ => by
            have hle_m : (((m + 1 : ℕ) : WithTop ℕ∞)) ≤ (((m + 2 : ℕ) : WithTop ℕ∞)) :=
              WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_succ _))
            have hcomp : ContDiffOn ℝ (((m + 1 : ℕ) : WithTop ℕ∞))
                (fun x => christoffel4 g₂ (ψ x) r p q) U₁ :=
              ((hchr₂ r p q).of_le (WithTop.coe_le_coe.mpr le_top)).comp
                (ih.of_le hle_m) hmaps'
            exact (hcomp.mul (hJ_cd p a)).mul (hJ_cd q b)
        exact (hrhs1.sub hrhs2).congr fun x hx => hpde x hx r a b
      have hJ_succ : ∀ r b : Fin 4,
          ContDiffOn ℝ (((m + 2 : ℕ) : WithTop ℕ∞)) (pderiv4 b (fun z => ψ z r)) U₁ :=
        fun r b => contDiffOn_succ_of_pderiv4 hψ.isOpen_src (hJ_diff r b) (fun a => hdd_cd r a b)
      have hcoord_succ : ∀ r : Fin 4,
          ContDiffOn ℝ (((m + 3 : ℕ) : WithTop ℕ∞)) (fun z => ψ z r) U₁ :=
        fun r => contDiffOn_succ_of_pderiv4 hψ.isOpen_src (hψ_diff r) (fun b => hJ_succ r b)
      exact (ContDiffOn.sum fun r _ =>
        (hcoord_succ r).smul contDiffOn_const).congr fun x _ => vec4_eq_sum_basisVec4 (ψ x)
  rw [contDiffOn_infty]
  intro n
  rcases lt_or_ge n 2 with hn | hn
  · exact (hboot 0).of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (by omega)))
  · have hsub : (n - 2) + 2 = n := by omega
    simpa [hsub] using hboot (n - 2)

/-! #### 2.2 Equatorial-reflection isometry `y ↦ -y` and parity transformation of multipoles -/

/-- Parity of Legendre polynomials: `P_n(-y) = (-1)^n P_n(y)`. -/
lemma legendreP_neg (n : ℕ) (y : ℝ) :
    legendreP n (-y) = (-1 : ℝ) ^ n * legendreP n y := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [legendreP]
    | 1 => simp [legendreP]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      unfold legendreP at h1 h0 ⊢
      simp only [legendrePoly, eval_sub, eval_mul, eval_C, eval_X]
      rw [h1, h0, pow_succ, pow_succ]
      ring

/-- Parity-reflected multipole sequence `q_neg n = (-1)^n q_n`. -/
def parityFlipMultipoles (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * q n

@[simp] lemma parityFlipMultipoles_involutive (q : ℕ → ℝ) :
    parityFlipMultipoles (parityFlipMultipoles q) = q := by
  ext n; unfold parityFlipMultipoles
  rw [← mul_assoc, ← mul_pow]; norm_num

/-- Equatorial reflection `(v, r, y, φ) ↦ (v, r, -y, φ)` on `ℝ⁴`. -/
def equatorialReflect4 (x : Vec4) : Vec4 :=
  mkVec4 (x 0) (x 1) (-x 2) (x 3)

@[simp] lemma equatorialReflect4_involutive (x : Vec4) :
    equatorialReflect4 (equatorialReflect4 x) = x := by
  ext i; fin_cases i <;> simp [equatorialReflect4]

lemma contDiff_equatorialReflect4 : ContDiff ℝ (⊤ : ℕ∞) equatorialReflect4 := by
  have heq : equatorialReflect4 = fun x : Vec4 =>
      x 0 • basisVec4 0 + x 1 • basisVec4 1 + (-x 2) • basisVec4 2 + x 3 • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [equatorialReflect4, basisVec4_apply]
  rw [heq]
  exact ((((contDiff_coord4 0).smul contDiff_const).add
    ((contDiff_coord4 1).smul contDiff_const)).add
    ((contDiff_coord4 2).neg.smul contDiff_const)).add
    ((contDiff_coord4 3).smul contDiff_const)

lemma jacobianMat4_equatorialReflect4 (x : Vec4) :
    jacobianMat4 equatorialReflect4 x =
      !![(1 : ℝ), 0,  0, 0;
         0,       1,  0, 0;
         0,       0, -1, 0;
         0,       0,  0, 1] := by
  have hd2 : DifferentiableAt ℝ (fun z : Vec4 => -z 2) x := (differentiableAt_coord4 2 x).neg
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, equatorialReflect4,
      mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 x
  · exact pderiv4_coord 1 0 x
  · exact pderiv4_coord 2 0 x
  · exact pderiv4_coord 3 0 x
  · exact pderiv4_coord 0 1 x
  · exact pderiv4_coord 1 1 x
  · exact pderiv4_coord 2 1 x
  · exact pderiv4_coord 3 1 x
  · rw [pderiv4_neg 0, pderiv4_coord 0 2 x]; simp
  · rw [pderiv4_neg 1, pderiv4_coord 1 2 x]; simp
  · rw [pderiv4_neg 2, pderiv4_coord 2 2 x]; simp
  · rw [pderiv4_neg 3, pderiv4_coord 3 2 x]; simp
  · exact pderiv4_coord 0 3 x
  · exact pderiv4_coord 1 3 x
  · exact pderiv4_coord 2 3 x
  · exact pderiv4_coord 3 3 x

lemma det_jacobianMat4_equatorialReflect4 (x : Vec4) :
    (jacobianMat4 equatorialReflect4 x).det = -1 := by
  rw [jacobianMat4_equatorialReflect4, det_block2_2_mat4]; ring

private lemma weylReduced_parityFlip (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    weylReducedU N (parityFlipMultipoles q) r (-y) = weylReducedU N q r y ∧
    weylReducedPhi N (parityFlipMultipoles q) r (-y) = -weylReducedPhi N q r y ∧
    weylReducedSigma N (parityFlipMultipoles q) r (-y) = weylReducedSigma N q r y ∧
    weylReducedV N (parityFlipMultipoles q) r (-y) = weylReducedV N q r y := by
  have hpow_even : ∀ n : ℕ, (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := fun n => by
    rw [← mul_pow]; norm_num
  have hpow_odd : ∀ {n : ℕ}, 2 ≤ n → (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1) = -1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    linear_combination -1 * hpow_even m
  have hpow_sub2 : ∀ {n : ℕ}, 2 ≤ n → (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 2) = 1 := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    linear_combination hpow_even m
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold weylReducedU parityFlipMultipoles
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [legendreP_neg]
    linear_combination (q n * r ^ (n - 2) * legendreP n y) * hpow_even n
  · unfold weylReducedPhi parityFlipMultipoles
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [legendreP_neg]
    linear_combination (q n * r ^ (n - 2) * legendreP (n - 1) y) *
      hpow_odd (Finset.mem_Icc.mp hn).1
  · unfold weylReducedSigma parityFlipMultipoles
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn2 := (Finset.mem_Icc.mp hn).1
    rw [legendreP_neg, legendreP_neg]
    linear_combination
      -(q n * r ^ (n - 2) * y * legendreP (n - 1) y) * hpow_odd hn2 -
      (q n * r ^ (n - 2) * legendreP (n - 2) y) * hpow_sub2 hn2
  · unfold weylReducedV parityFlipMultipoles
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => ?_
    have hn2 := (Finset.mem_Icc.mp hn).1
    have hk2 := (Finset.mem_Icc.mp hk).1
    rw [legendreP_neg n, legendreP_neg k, legendreP_neg (n - 1), legendreP_neg (k - 1)]
    set c := ((n : ℝ) * (k : ℝ) / ((n : ℝ) + (k : ℝ))) * q n * q k * r ^ (n + k - 4)
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k) = 1 := by
      calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ k)
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by ring
        _ = 1 * 1 := by rw [hpow_even n, hpow_even k]
        _ = 1 := mul_one 1
    have h2 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (k - 1)) = 1 := by
      calc (-1 : ℝ) ^ n * (-1 : ℝ) ^ k * ((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (k - 1))
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - 1)) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k - 1)) := by ring
        _ = (-1) * (-1) := by rw [hpow_odd hn2, hpow_odd hk2]
        _ = 1 := by norm_num
    linear_combination
      (c * legendreP n y * legendreP k y) * h1 -
      (c * legendreP (n - 1) y * legendreP (k - 1) y) * h2

private lemma dekBlocks_parityFlip (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    dekEUs N (parityFlipMultipoles q) r (-y) = dekEUs N q r y ∧
    dekEVs N (parityFlipMultipoles q) r (-y) = dekEVs N q r y ∧
    dekBs a₀ N (parityFlipMultipoles q) r (-y) = dekBs a₀ N q r y ∧
    dekDen a₀ N (parityFlipMultipoles q) r (-y) = dekDen a₀ N q r y ∧
    dekF00 a₀ N (parityFlipMultipoles q) r (-y) = dekF00 a₀ N q r y ∧
    dekF01 a₀ N (parityFlipMultipoles q) r (-y) = dekF01 a₀ N q r y ∧
    dekF03 a₀ N (parityFlipMultipoles q) r (-y) = dekF03 a₀ N q r y ∧
    dekF11 a₀ N (parityFlipMultipoles q) r (-y) = dekF11 a₀ N q r y ∧
    dekF13 a₀ N (parityFlipMultipoles q) r (-y) = dekF13 a₀ N q r y ∧
    dekF33 a₀ N (parityFlipMultipoles q) r (-y) = dekF33 a₀ N q r y := by
  obtain ⟨hU, hPhi, hSig, hV⟩ := weylReduced_parityFlip N q r y
  have hSh : dekSh N (parityFlipMultipoles q) r (-y) = -dekSh N q r y := by
    unfold dekSh; rw [hPhi]; simp only [mul_neg, neg_neg]; ring
  have hCh : dekCh N (parityFlipMultipoles q) r (-y) = dekCh N q r y := by
    unfold dekCh; rw [hPhi]; simp only [mul_neg, neg_neg]; ring
  have hUp : dekUp N (parityFlipMultipoles q) r (-y) = dekUp N q r y := by
    unfold dekUp; rw [hU]
  have hVp : dekVp N (parityFlipMultipoles q) r (-y) = dekVp N q r y := by
    unfold dekVp; rw [hV]
  have hDA3 : dekDA3 a₀ N (parityFlipMultipoles q) r (-y) = dekDA3 a₀ N q r y := by
    unfold dekDA3; rw [hSh, hSig]; ring
  have hDB : dekDB a₀ N (parityFlipMultipoles q) r (-y) = dekDB a₀ N q r y := by
    unfold dekDB; rw [hSh, hCh, hSig]; ring
  have hDCt : dekDCt a₀ N (parityFlipMultipoles q) r (-y) = dekDCt a₀ N q r y := by
    unfold dekDCt; rw [hSh, hCh, hSig]; ring
  have hDDt : dekDDt a₀ N (parityFlipMultipoles q) r (-y) = dekDDt a₀ N q r y := by
    unfold dekDDt; rw [hSh, hCh, hSig]; ring
  have hEUs : dekEUs N (parityFlipMultipoles q) r (-y) = dekEUs N q r y := by
    unfold dekEUs; rw [hUp]
  have hEVs : dekEVs N (parityFlipMultipoles q) r (-y) = dekEVs N q r y := by
    unfold dekEVs; rw [hVp]
  have hBs : dekBs a₀ N (parityFlipMultipoles q) r (-y) = dekBs a₀ N q r y := by
    unfold dekBs; rw [hDB]; ring
  have hDen : dekDen a₀ N (parityFlipMultipoles q) r (-y) = dekDen a₀ N q r y := by
    unfold dekDen; rw [hEUs, hBs]
  have hComb : dekCombCt a₀ N (parityFlipMultipoles q) r (-y) = dekCombCt a₀ N q r y := by
    unfold dekCombCt; rw [hEUs, hDCt, hUp]; ring
  refine ⟨hEUs, hEVs, hBs, hDen, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold dekF00; rw [hDDt]; ring
  · unfold dekF01; rw [hDDt, hComb]; ring
  · unfold dekF03; rw [hDDt, hComb]; ring
  · unfold dekF11; rw [hDDt, hDA3, hEUs, hDB, hEVs, hVp, hComb, hUp]; ring
  · unfold dekF13; rw [hDDt, hEUs, hDA3, hUp, hComb]; ring
  · unfold dekF33; rw [hDDt, hEUs, hDA3, hUp, hComb]; ring

/-- Equatorial reflection `y ↦ -y` pulls back `distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q)`
identically to `distortedExtremalKerrMetric4 a₀ N q` at every `x ∈ ℝ⁴`. -/
theorem equatorialReflect4_pullback_dek (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (x : Vec4) :
    pullbackSym2_4 equatorialReflect4
      (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q)) x =
      distortedExtremalKerrMetric4 a₀ N q x := by
  obtain ⟨hEUs, hEVs, hBs, hDen, h00, h01, h03, h11, h13, h33⟩ :=
    dekBlocks_parityFlip a₀ N q (x 1) (x 2)
  unfold pullbackSym2_4
  rw [jacobianMat4_equatorialReflect4]
  have hx1 : (equatorialReflect4 x) 1 = x 1 := by simp [equatorialReflect4]
  have hx2 : (equatorialReflect4 x) 2 = -(x 2) := by simp [equatorialReflect4]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [distortedExtremalKerrMetric4, hx1, hx2, hEUs, hEVs, hBs, hDen, h00, h01, h03,
      h11, h13, h33, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue] <;>
    ring

lemma mapsTo_equatorialReflect4_dekDomain (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    MapsTo equatorialReflect4 (distortedExtremalKerrDomain4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N (parityFlipMultipoles q)) := by
  intro x ⟨hy, hB⟩
  refine ⟨by simpa [equatorialReflect4] using hy, ?_⟩
  have hBs := (dekBlocks_parityFlip a₀ N q (x 1) (x 2)).2.2.1
  rw [dekBs_eq_distortedExtremalKerrB, dekBs_eq_distortedExtremalKerrB] at hBs
  simpa [equatorialReflect4, hBs] using hB

/-- Global orientation-reversing `C^∞` unmarked isometry between `(a₀, N, q)` and
`(a₀, N, parityFlipMultipoles q)` (`det(Dψ) = -1`), demonstrating sharpness of the parity
dichotomy `(∃ n ∈ Icc 2 N, q n ≠ q' n) ∧ (∃ n ∈ Icc 2 N, q n ≠ (-1)^n q'_n)`. -/
theorem isLocalIsometry4_equatorialReflect4_dek {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    IsLocalIsometry4 (⊤ : ℕ∞)
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q))
      (distortedExtremalKerrDomain4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N (parityFlipMultipoles q))
      equatorialReflect4 where
  isOpen_src := (satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q).isOpen_domain
  isOpen_dst :=
    (satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N (parityFlipMultipoles q)).isOpen_domain
  contDiff := contDiff_equatorialReflect4.contDiffOn
  mapsTo := mapsTo_equatorialReflect4_dekDomain a₀ N q
  jacobian_det_ne_zero := fun x _ => by rw [det_jacobianMat4_equatorialReflect4]; norm_num
  pullback_metric := fun x _ => equatorialReflect4_pullback_dek a₀ N q x

/-! #### 2.3 Koszul Killing-frame locking and unmarked `C²` non-isometry on horizon domains -/

private lemma curvatureTrace4_congr_open (m : ℕ) {g₁ g₂ : Sym2Field4} {U : Set Vec4}
    (hU : IsOpen U) (heq : ∀ x ∈ U, g₁ x = g₂ x) {x : Vec4} (hx : x ∈ U) :
    curvatureTrace4 m g₁ x = curvatureTrace4 m g₂ x := by
  have hM : mixedRiemannMat4 g₁ x = mixedRiemannMat4 g₂ x := by
    ext ⟨α, β⟩ ⟨μ, ν⟩
    unfold mixedRiemannMat4
    rw [heq x hx]
    congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    unfold riemann4
    have hchr : ∀ c a b : Fin 4,
        (fun z => christoffel4 g₁ z c a b) =ᶠ[𝓝 x] (fun z => christoffel4 g₂ z c a b) := by
      intro c a b
      filter_upwards [hU.mem_nhds hx] with z hz
      exact christoffel4_congr_open hU heq hz c a b
    rw [pderiv4_eq_of_eventuallyEq (hchr α ν σ) μ,
      pderiv4_eq_of_eventuallyEq (hchr α μ σ) ν]
    congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
    rw [christoffel4_congr_open hU heq hx α μ lam,
      christoffel4_congr_open hU heq hx lam ν σ,
      christoffel4_congr_open hU heq hx α ν lam,
      christoffel4_congr_open hU heq hx lam μ σ]
  unfold curvatureTrace4
  rw [hM]

private lemma solve_lin2_hom {a₁ b₁ a₂ b₂ u v : ℝ}
    (h1 : a₁ * u + b₁ * v = 0) (h2 : a₂ * u + b₂ * v = 0)
    (hdet : a₁ * b₂ - b₁ * a₂ ≠ 0) :
    u = 0 ∧ v = 0 := by
  refine ⟨mul_left_cancel₀ hdet ?_, mul_left_cancel₀ hdet ?_⟩
  · linear_combination b₂ * h1 - b₁ * h2
  · linear_combination -a₂ * h1 + a₁ * h2

private lemma det_mat4_of_killing_block (J : Matrix (Fin 4) (Fin 4) ℝ)
    (h10 : J 1 0 = 0) (h20 : J 2 0 = 0) (h13 : J 1 3 = 0) (h23 : J 2 3 = 0) :
    J.det = (J 0 0 * J 3 3 - J 0 3 * J 3 0) * (J 1 1 * J 2 2 - J 1 2 * J 2 1) := by
  rw [Matrix.det_succ_column_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, h10, h20, h13, h23]
  ring

private lemma eq_const_on_ball_of_pderiv4_zero {F : Vec4 → ℝ} {x₁ : Vec4} {δ : ℝ}
    (hδ : 0 < δ) (hdiff : DifferentiableOn ℝ F (Metric.ball x₁ δ))
    (hpd : ∀ μ : Fin 4, ∀ w ∈ Metric.ball x₁ δ, pderiv4 μ F w = 0) :
    ∀ w ∈ Metric.ball x₁ δ, F w = F x₁ := by
  intro w hw
  refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball x₁ δ) hdiff ?_ hw
    (Metric.mem_ball_self hδ)
  intro z hz
  rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]
  ext v
  rw [fderiv_apply_eq_sum_pderiv4]
  simp [hpd _ z hz]

private lemma dek_horizon_killing_rjet {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ)
    {x : Vec4} (hx : x ∈ nhekHorizon4) :
    let y := x 2
    let G := distortedExtremalKerrMetric4 a₀ N q
    G x 0 0 = 0 ∧
    G x 0 1 = a₀ ^ 2 * (1 + y ^ 2) ∧
    G x 0 2 = 0 ∧
    G x 0 3 = 0 ∧
    G x 3 3 = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) ∧
    pderiv4 1 (fun z => G z 0 0) x = 0 ∧
    pderiv4 1 (fun z => G z 0 3) x = 4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) ∧
    pderiv4 1 (fun z => G z 3 3) x = 8 * a₀ * (1 - y ^ 2) * y ^ 2 / (1 + y ^ 2) ^ 2 := by
  dsimp only
  set y := x 2
  have ha : a₀ ≠ 0 := ne_of_gt ha₀
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have hvac := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hx_dom := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx
  have hEUs0 : dekEUs N q 0 y = 1 := by unfold dekEUs; ring
  have hBs0 : dekBs a₀ N q 0 y = a₀ ^ 2 * (1 + y ^ 2) := by unfold dekBs; ring
  have hDen0 : dekDen a₀ N q 0 y = a₀ ^ 2 * (1 + y ^ 2) := by
    unfold dekDen; rw [hEUs0, hBs0]; ring
  have hDen0_ne : dekDen a₀ N q 0 y ≠ 0 := by rw [hDen0]; exact mul_ne_zero (pow_ne_zero 2 ha) h1p
  have hG00 : distortedExtremalKerrMetric4 a₀ N q x 0 0 = 0 := by
    change dekF00 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = 0
    rw [hx.1]; unfold dekF00; simp
  have hG01 : distortedExtremalKerrMetric4 a₀ N q x 0 1 = a₀ ^ 2 * (1 + y ^ 2) := by
    change dekF01 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = _
    rw [hx.1, hDen0]; unfold dekF01
    apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hG03 : distortedExtremalKerrMetric4 a₀ N q x 0 3 = 0 := by
    change dekF03 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = 0
    rw [hx.1]; unfold dekF03; simp
  have hG33 : distortedExtremalKerrMetric4 a₀ N q x 3 3 =
      4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    change dekF33 a₀ N q (x 1) y / dekDen a₀ N q (x 1) y = _
    rw [hx.1, hDen0]; unfold dekF33
    apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
  have hsq_deriv0 : ∀ {R : ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) R →
      HasDerivAt (fun t : ℝ => t ^ 2 * R t) 0 0 := fun hR => by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa using hp.fun_mul (hR.differentiable (by simp)).differentiableAt.hasDerivAt
  have hd_Den : HasDerivAt (fun t : ℝ => dekDen a₀ N q t y) (2 * a₀) 0 := by
    let rem : ℝ → ℝ := fun t =>
      1 + dekDB a₀ N q t y + dekUp N q t y * dekBs a₀ N q t y
    have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) rem := by
      have c2 : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
          ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => F t y) :=
        fun hF => hF.comp (contDiff_id.prodMk contDiff_const)
      exact (contDiff_const.add (c2 (contDiff_dekDB a₀ N q))).add
        ((c2 (contDiff_dekUp N q)).mul (c2 (contDiff_dekBs a₀ N q)))
    have heq : (fun t : ℝ => dekDen a₀ N q t y) =
        fun t : ℝ => (a₀ ^ 2 * (1 + y ^ 2) + 2 * a₀ * t) + t ^ 2 * rem t := by
      ext t; dsimp only [rem]; unfold dekDen dekEUs dekBs; ring
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => a₀ ^ 2 * (1 + y ^ 2) + 2 * a₀ * t) (2 * a₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * a₀)).const_add (a₀ ^ 2 * (1 + y ^ 2))
    simpa using hlin.fun_add (hsq_deriv0 hrem_cd)
  have c1d : ∀ {F : ℝ → ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) →
      ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => F t y) :=
    fun hF => hF.comp (contDiff_id.prodMk contDiff_const)
  have hcoord1_sh : ∀ t : ℝ, (x + t • basisVec4 1) 1 = t := fun t => by
    simp [hx.1, basisVec4_apply]
  have hcoord2_sh : ∀ t : ℝ, (x + t • basisVec4 1) 2 = y := fun t => by
    simp [y, basisVec4_apply]
  have hd_G00 : pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z 0 0) x = 0 := by
    have hdiff := ((hvac.smooth 0 0).contDiffAt
      (hvac.isOpen_domain.mem_nhds hx_dom)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hdiff ?_
    let num00 : ℝ → ℝ := fun t =>
      -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * t + t ^ 2) * (y ^ 2 - 1)) +
        a₀ ^ 2 * dekDDt a₀ N q t y * t ^ 2
    have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) num00 := by
      refine ((contDiff_const.mul (contDiff_const.add
        (((contDiff_const.mul contDiff_id).add (contDiff_id.pow 2)).mul contDiff_const))).add
        ((contDiff_const.mul (c1d (contDiff_dekDDt a₀ N q))).mul (contDiff_id.pow 2)))
    have hnum_hd : HasDerivAt (fun t : ℝ => t ^ 2 * num00 t) 0 0 := hsq_deriv0 hnum_cd
    have hquot : HasDerivAt (fun t : ℝ => (t ^ 2 * num00 t) / dekDen a₀ N q t y) 0 0 := by
      refine (hnum_hd.div hd_Den hDen0_ne).congr_deriv ?_
      simp
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [distortedExtremalKerrMetric4, hcoord1_sh, hcoord2_sh, Matrix.of_apply,
      Matrix.cons_val_zero]
    dsimp only [num00]; unfold dekF00; ring
  have hd_G03 : pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z 0 3) x =
      4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2) := by
    have hdiff := ((hvac.smooth 0 3).contDiffAt
      (hvac.isOpen_domain.mem_nhds hx_dom)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hdiff ?_
    let rem03 : ℝ → ℝ := fun t =>
      -a₀ * (y ^ 2 - 1) * (a₀ ^ 2 * (y ^ 2 + 7) + 4 * a₀ * t + t ^ 2) +
        a₀ * dekDDt a₀ N q t y * t ^ 2 + 4 * a₀ ^ 2 * t * dekCombCt a₀ N q t y
    have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) rem03 :=
      (((contDiff_const.mul ((contDiff_const.add (contDiff_const.mul contDiff_id)).add
        (contDiff_id.pow 2))).add
        ((contDiff_const.mul (c1d (contDiff_dekDDt a₀ N q))).mul (contDiff_id.pow 2))).add
        ((contDiff_const.mul contDiff_id).mul (c1d (contDiff_dekCombCt a₀ N q))))
    have hnum_hd : HasDerivAt (fun t : ℝ => 4 * a₀ ^ 4 * (1 - y ^ 2) * t + t ^ 2 * rem03 t)
        (4 * a₀ ^ 4 * (1 - y ^ 2)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (4 * a₀ ^ 4 * (1 - y ^ 2))).fun_add
        (hsq_deriv0 hrem_cd)
    have hquot : HasDerivAt
        (fun t : ℝ => (4 * a₀ ^ 4 * (1 - y ^ 2) * t + t ^ 2 * rem03 t) / dekDen a₀ N q t y)
        (4 * a₀ ^ 2 * (1 - y ^ 2) / (1 + y ^ 2)) 0 := by
      refine (hnum_hd.div hd_Den hDen0_ne).congr_deriv ?_
      rw [hDen0]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0)]
      apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [distortedExtremalKerrMetric4, hcoord1_sh, hcoord2_sh, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rem03]; unfold dekF03; ring
  have hd_G33 : pderiv4 1 (fun z => distortedExtremalKerrMetric4 a₀ N q z 3 3) x =
      8 * a₀ * (1 - y ^ 2) * y ^ 2 / (1 + y ^ 2) ^ 2 := by
    have hdiff := ((hvac.smooth 3 3).contDiffAt
      (hvac.isOpen_domain.mem_nhds hx_dom)).differentiableAt (by simp)
    refine pderiv4_eq_of_hasDerivAt hdiff ?_
    let rem33 : ℝ → ℝ := fun t =>
      -(y ^ 2 - 1) * (a₀ ^ 2 * (y ^ 2 + 7) + 4 * a₀ * t + t ^ 2) +
        dekDDt a₀ N q t y * t ^ 2 -
        4 * a₀ ^ 2 * t * (dekEUs N q t y) ^ 2 * dekDA3 a₀ N q t y -
        4 * a₀ ^ 2 * dekUp N q t y * (2 + t ^ 2 * dekUp N q t y) *
          (-a₀ ^ 2 * (1 - y ^ 2) + t ^ 2) +
        8 * a₀ * t * dekCombCt a₀ N q t y
    have hrem_cd : ContDiff ℝ (⊤ : ℕ∞) rem33 := by
      have cUp := c1d (contDiff_dekUp N q)
      have cEUs := c1d (contDiff_dekEUs N q)
      have cDA3 := c1d (contDiff_dekDA3 a₀ N q)
      have cDDt := c1d (contDiff_dekDDt a₀ N q)
      have cComb := c1d (contDiff_dekCombCt a₀ N q)
      have cid : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => t) := contDiff_id
      have p1 := (contDiff_const (c := -(y ^ 2 - 1))).mul
        (((contDiff_const (c := a₀ ^ 2 * (y ^ 2 + 7))).add
          ((contDiff_const (c := 4 * a₀)).mul cid)).add (cid.pow 2))
      have p2 := cDDt.mul (cid.pow 2)
      have p3 := ((((contDiff_const (c := 4 * a₀ ^ 2)).mul cid).mul
        (cEUs.pow 2)).mul cDA3)
      have p4 := (((contDiff_const (c := 4 * a₀ ^ 2)).mul cUp).mul
        ((contDiff_const (c := (2 : ℝ))).add ((cid.pow 2).mul cUp))).mul
        ((contDiff_const (c := -a₀ ^ 2 * (1 - y ^ 2))).add (cid.pow 2))
      have p5 := ((contDiff_const (c := 8 * a₀)).mul cid).mul cComb
      exact (((p1.add p2).sub p3).sub p4).add p5
    have hnum_hd : HasDerivAt
        (fun t : ℝ => (4 * a₀ ^ 4 * (1 - y ^ 2) + 8 * a₀ ^ 3 * (1 - y ^ 2) * t) +
          t ^ 2 * rem33 t)
        (8 * a₀ ^ 3 * (1 - y ^ 2)) 0 := by
      have hlin : HasDerivAt
          (fun t : ℝ => 4 * a₀ ^ 4 * (1 - y ^ 2) + 8 * a₀ ^ 3 * (1 - y ^ 2) * t)
          (8 * a₀ ^ 3 * (1 - y ^ 2)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (8 * a₀ ^ 3 * (1 - y ^ 2))).const_add
          (4 * a₀ ^ 4 * (1 - y ^ 2))
      simpa using hlin.fun_add (hsq_deriv0 hrem_cd)
    have hquot : HasDerivAt
        (fun t : ℝ => ((4 * a₀ ^ 4 * (1 - y ^ 2) + 8 * a₀ ^ 3 * (1 - y ^ 2) * t) +
          t ^ 2 * rem33 t) / dekDen a₀ N q t y)
        (8 * a₀ * (1 - y ^ 2) * y ^ 2 / (1 + y ^ 2) ^ 2) 0 := by
      refine (hnum_hd.div hd_Den hDen0_ne).congr_deriv ?_
      rw [hDen0]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
      apply sub_eq_zero.mp; field_simp [ha, h1p]; ring
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards with t
    simp only [distortedExtremalKerrMetric4, hcoord1_sh, hcoord2_sh, Matrix.of_apply,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    dsimp only [rem33]; unfold dekF33; ring
  exact ⟨hG00, hG01, rfl, hG03, hG33, hd_G00, hd_G03, hd_G33⟩

private lemma dek_entry_indep_v_phi (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (μ ν : Fin 4)
    {x : Vec4} (hdiff : DifferentiableAt ℝ (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x) :
    pderiv4 0 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x = 0 ∧
    pderiv4 3 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x = 0 := by
  refine ⟨pderiv4_eq_zero_of_indep hdiff fun t => ?_,
    pderiv4_eq_zero_of_indep hdiff fun t => ?_⟩ <;>
  · simp [distortedExtremalKerrMetric4, basisVec4_apply]

private lemma dek_unmarked_killing_block_zero {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} {q q' : ℕ → ℝ}
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ) :
    let G := distortedExtremalKerrMetric4 a₀ N q
    let G' := distortedExtremalKerrMetric4 a₀ N q'
    ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ ∧
    ∃ (x₁ : Vec4) (δ₀ : ℝ),
      0 < δ₀ ∧ x₁ ∈ nhekHorizon4 ∧ x₁ ∈ U₁ ∧ x₁ 2 ≠ 0 ∧
      Metric.ball x₁ δ₀ ⊆ U₁ ∧
      (pderiv4 1 (curvatureTrace4 2 G) x₁ * pderiv4 2 (curvatureTrace4 3 G) x₁ -
       pderiv4 2 (curvatureTrace4 2 G) x₁ * pderiv4 1 (curvatureTrace4 3 G) x₁ ≠ 0) ∧
      (∀ m : ℕ, ∀ w ∈ Metric.ball x₁ δ₀, ∀ μ : Fin 4,
        pderiv4 μ (curvatureTrace4 m G) w =
          pderiv4 1 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 1 μ +
          pderiv4 2 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 2 μ) ∧
      (∀ w ∈ Metric.ball x₁ δ₀,
        jacobianMat4 ψ w 1 0 = 0 ∧ jacobianMat4 ψ w 2 0 = 0 ∧
        jacobianMat4 ψ w 1 3 = 0 ∧ jacobianMat4 ψ w 2 3 = 0) ∧
      (∀ w ∈ Metric.ball x₁ δ₀,
        jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
          jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0 ≠ 0) ∧
      (∀ w ∈ Metric.ball x₁ δ₀, ∀ b c : Fin 4, (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
        G w b c =
          jacobianMat4 ψ w 0 b * G' (ψ w) 0 0 * jacobianMat4 ψ w 0 c +
          jacobianMat4 ψ w 0 b * G' (ψ w) 0 3 * jacobianMat4 ψ w 3 c +
          jacobianMat4 ψ w 3 b * G' (ψ w) 3 0 * jacobianMat4 ψ w 0 c +
          jacobianMat4 ψ w 3 b * G' (ψ w) 3 3 * jacobianMat4 ψ w 3 c) ∧
      (∀ w ∈ Metric.ball x₁ δ₀, (ψ w) 1 = 0 ↔ w 1 = 0) ∧
      (∀ w ∈ Metric.ball x₁ δ₀, w 1 = 0 → ((ψ w) 2) ^ 2 = (w 2) ^ 2) := by
  dsimp only
  let G := distortedExtremalKerrMetric4 a₀ N q
  let G' := distortedExtremalKerrMetric4 a₀ N q'
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hvac₂ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q'
  have hψ_top : ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ :=
    contDiffOn_top_of_isLocalIsometry4 hk hψ
      (fun μ ν => (hvac₁.smooth μ ν).mono hU₁)
      (fun μ ν => (hvac₂.smooth μ ν).mono hU₂)
      (fun y hy => (hvac₂.lorentzian y (hU₂ hy)).isSymm)
      (fun x hx => ne_of_lt (hvac₁.lorentzian x (hU₁ hx)).det_neg)
  refine ⟨hψ_top, ?_⟩
  -- Step 1: Pick an off-equatorial horizon point `x₁ ∈ U₁ ∩ nhekHorizon4` (`x₁ 2 ≠ 0`).
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hψ.isOpen_src x₀ hx₀_mem
  let y₁ : ℝ := if x₀ 2 = 0 then min (1 / 2 : ℝ) (ε₀ / 2) else x₀ 2
  have hy₁_ne : y₁ ≠ 0 := by
    dsimp only [y₁]; split_ifs with h0
    · exact ne_of_gt (lt_min (by norm_num) (half_pos hε₀_pos))
    · exact h0
  have hy₁_abs : |y₁| < 1 := by
    dsimp only [y₁]; split_ifs with h0
    · rw [abs_of_pos (lt_min (by norm_num) (half_pos hε₀_pos))]
      exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    · exact hx₀.2
  let x₁ : Vec4 := mkVec4 (x₀ 0) 0 y₁ (x₀ 3)
  have hx₁_hor : x₁ ∈ nhekHorizon4 := ⟨by simp [x₁], by simpa [x₁] using hy₁_abs⟩
  have hx₁_mem : x₁ ∈ U₁ := by
    apply hball₀
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff_eq : x₁ - x₀ = (y₁ - x₀ 2) • basisVec4 2 := by
      ext i; fin_cases i <;> simp [x₁, mkVec4, hx₀.1, basisVec4_apply]
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs]
    have hnb : ‖basisVec4 2‖ = 1 := by simp [basisVec4, PiLp.norm_single]
    rw [hnb, mul_one]
    dsimp only [y₁]; split_ifs with h0
    · rw [h0, sub_zero, abs_of_pos (lt_min (by norm_num) (half_pos hε₀_pos))]
      exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε₀_pos)
    · simp [hε₀_pos]
  -- Step 2: Curvature trace invariance `I'_m(ψ w) = I_m(w)` on `U₁`.
  have htr_cd₁ : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (curvatureTrace4 m G)
      (distortedExtremalKerrDomain4 a₀ N q) := fun m =>
    contDiffOn_curvatureTrace4 m hvac₁.isOpen_domain hvac₁.smooth
      (fun u hu => ne_of_lt (hvac₁.lorentzian u hu).det_neg)
  have htr_cd₂ : ∀ m : ℕ, ContDiffOn ℝ (⊤ : ℕ∞) (curvatureTrace4 m G')
      (distortedExtremalKerrDomain4 a₀ N q') := fun m =>
    contDiffOn_curvatureTrace4 m hvac₂.isOpen_domain hvac₂.smooth
      (fun u hu => ne_of_lt (hvac₂.lorentzian u hu).det_neg)
  have htr_inv : ∀ m : ℕ, ∀ w ∈ U₁,
      curvatureTrace4 m G' (ψ w) = curvatureTrace4 m G w := by
    intro m w hw
    have hJ : IsUnit (jacobianMat4 ψ w).det :=
      isUnit_iff_ne_zero.mpr (hψ.jacobian_det_ne_zero w hw)
    have hG' : IsUnit (G' (ψ w)).det :=
      isUnit_iff_ne_zero.mpr (ne_of_lt (hvac₂.lorentzian (ψ w) (hU₂ (hψ.mapsTo hw))).det_neg)
    rw [← curvatureTrace4_congr_open m hψ.isOpen_src hψ.pullback_metric hw]
    exact (curvatureTrace4_pullback_on m hψ.isOpen_src hψ.isOpen_dst hψ.mapsTo
      (hψ_top.of_le (by simp))
      (fun p r => ((hvac₂.smooth p r).mono hU₂).of_le (by simp))
      (fun y hy => (hvac₂.lorentzian y (hU₂ hy)).isSymm) hw hJ hG').symm
  -- Step 3: Nonvanishing `(r, y)`-Jacobian determinant of `(I₂, I₃)` on an open ball `W` around `x₁`.
  let detI : Vec4 → ℝ := fun w =>
    pderiv4 1 (curvatureTrace4 2 G) w * pderiv4 2 (curvatureTrace4 3 G) w -
      pderiv4 2 (curvatureTrace4 2 G) w * pderiv4 1 (curvatureTrace4 3 G) w
  let detI' : Vec4 → ℝ := fun z =>
    pderiv4 1 (curvatureTrace4 2 G') z * pderiv4 2 (curvatureTrace4 3 G') z -
      pderiv4 2 (curvatureTrace4 2 G') z * pderiv4 1 (curvatureTrace4 3 G') z
  have hdetI_x₁ : detI x₁ ≠ 0 := by
    have hjac := (dek_curvatureTrace_horizon_universal ha₀ N q hx₁_hor).2.2.2
    change detI x₁ = _ at hjac
    rw [hjac]
    have h3 : 3 - (x₁ 2) ^ 2 ≠ 0 := by
      have hlt := abs_lt.mp hy₁_abs
      have hx2 : x₁ 2 = y₁ := by simp [x₁]
      rw [hx2]; nlinarith [hlt.1, hlt.2]
    have hnum : 7776 * (x₁ 2) * (3 - (x₁ 2) ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (by simpa [x₁] using hy₁_ne)) h3
    exact div_ne_zero hnum (mul_ne_zero (pow_ne_zero 11 ha_ne) (pow_ne_zero 10 (by positivity)))
  have hdetI_cont : ContinuousAt detI x₁ := by
    have hcd : ContDiffOn ℝ (⊤ : ℕ∞) detI (distortedExtremalKerrDomain4 a₀ N q) :=
      ((contDiffOn_pderiv4_top 1 hvac₁.isOpen_domain (htr_cd₁ 2)).mul
        (contDiffOn_pderiv4_top 2 hvac₁.isOpen_domain (htr_cd₁ 3))).sub
        ((contDiffOn_pderiv4_top 2 hvac₁.isOpen_domain (htr_cd₁ 2)).mul
        (contDiffOn_pderiv4_top 1 hvac₁.isOpen_domain (htr_cd₁ 3)))
    exact (hcd.contDiffAt (hvac₁.isOpen_domain.mem_nhds (hU₁ hx₁_mem))).continuousAt
  obtain ⟨δ_raw, hδ_raw_pos, hball_raw⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (hψ.isOpen_src.mem_nhds hx₁_mem) (hdetI_cont.eventually_ne hdetI_x₁))
  let δ₀ : ℝ := min δ_raw (|y₁| / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hδ_raw_pos (half_pos (abs_pos.mpr hy₁_ne))
  let W : Set Vec4 := Metric.ball x₁ δ₀
  have hW_sub : W ⊆ U₁ := fun w hw =>
    (hball_raw (Metric.ball_subset_ball (min_le_left _ _) hw)).1
  have hW_detI : ∀ w ∈ W, detI w ≠ 0 := fun w hw =>
    (hball_raw (Metric.ball_subset_ball (min_le_left _ _) hw)).2
  have hW_y_ne : ∀ w ∈ W, w 2 ≠ 0 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hle : |(w - x₁) 2| ≤ ‖w - x₁‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (w - x₁) 2
    have hlt : |w 2 - y₁| < |y₁| / 2 := by
      have hx12 : (w - x₁) 2 = w 2 - y₁ := by simp [x₁]
      rw [← hx12]; exact lt_of_le_of_lt hle (lt_of_lt_of_le hw (min_le_right _ _))
    intro hw2; rw [hw2, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hy₁_ne]
  -- Chain rule for `(I₂, I₃)` on `W`
  have htr_indep₁ : ∀ m : ℕ, ∀ w ∈ U₁,
      pderiv4 0 (curvatureTrace4 m G) w = 0 ∧ pderiv4 3 (curvatureTrace4 m G) w = 0 := by
    intro m w hw
    have hd := ((htr_cd₁ m).contDiffAt (hvac₁.isOpen_domain.mem_nhds (hU₁ hw))).differentiableAt (by simp)
    have hdom := hU₁ hw
    exact ⟨pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]),
      pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])⟩
  have htr_indep₂ : ∀ m : ℕ, ∀ z ∈ U₂,
      pderiv4 0 (curvatureTrace4 m G') z = 0 ∧ pderiv4 3 (curvatureTrace4 m G') z = 0 := by
    intro m z hz
    have hd := ((htr_cd₂ m).contDiffAt (hvac₂.isOpen_domain.mem_nhds (hU₂ hz))).differentiableAt (by simp)
    have hdom := hU₂ hz
    exact ⟨pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q'
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply]),
      pderiv4_eq_zero_of_indep hd fun t =>
        curvatureTrace4_dek_indep_v_phi m ha₀ N q'
          ⟨by simpa [basisVec4_apply] using hdom.1, by simpa [basisVec4_apply] using hdom.2⟩
          (by simp [basisVec4_apply]) (by simp [basisVec4_apply])⟩
  have hψ_diff : ∀ w ∈ U₁, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds hw)).differentiableAt (by simp)
  have hchain_I : ∀ m : ℕ, ∀ w ∈ W, ∀ μ : Fin 4,
      pderiv4 μ (curvatureTrace4 m G) w =
        pderiv4 1 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 1 μ +
        pderiv4 2 (curvatureTrace4 m G') (ψ w) * jacobianMat4 ψ w 2 μ := by
    intro m w hw μ
    have hwU := hW_sub hw
    have hev : (fun z => curvatureTrace4 m G' (ψ z)) =ᶠ[𝓝 w] curvatureTrace4 m G := by
      filter_upwards [hψ.isOpen_src.mem_nhds hwU] with z hz
      exact htr_inv m z hz
    rw [← pderiv4_eq_of_eventuallyEq hev μ]
    have hd' := ((htr_cd₂ m).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)
    rw [pderiv4_comp_vec4 hd' (hψ_diff w hwU) μ]
    simp only [Fin.sum_univ_four, (htr_indep₂ m (ψ w) (hψ.mapsTo hwU)).1,
      (htr_indep₂ m (ψ w) (hψ.mapsTo hwU)).2, zero_mul, zero_add, add_zero]
  have hdetI'_ne : ∀ w ∈ W, detI' (ψ w) ≠ 0 := by
    intro w hw
    have hmul : detI' (ψ w) *
        (jacobianMat4 ψ w 1 1 * jacobianMat4 ψ w 2 2 -
         jacobianMat4 ψ w 1 2 * jacobianMat4 ψ w 2 1) = detI w := by
      dsimp only [detI, detI']
      rw [hchain_I 2 w hw 1, hchain_I 3 w hw 2, hchain_I 2 w hw 2, hchain_I 3 w hw 1]
      ring
    intro h0; rw [h0, zero_mul] at hmul; exact hW_detI w hw hmul.symm
  have hJ_kill_zero : ∀ w ∈ W,
      jacobianMat4 ψ w 1 0 = 0 ∧ jacobianMat4 ψ w 2 0 = 0 ∧
      jacobianMat4 ψ w 1 3 = 0 ∧ jacobianMat4 ψ w 2 3 = 0 := by
    intro w hw
    have hwU := hW_sub hw
    have h0 := solve_lin2_hom
      (by rw [← hchain_I 2 w hw 0, (htr_indep₁ 2 w hwU).1])
      (by rw [← hchain_I 3 w hw 0, (htr_indep₁ 3 w hwU).1])
      (hdetI'_ne w hw)
    have h3 := solve_lin2_hom
      (by rw [← hchain_I 2 w hw 3, (htr_indep₁ 2 w hwU).2])
      (by rw [← hchain_I 3 w hw 3, (htr_indep₁ 3 w hwU).2])
      (hdetI'_ne w hw)
    exact ⟨h0.1, h0.2, h3.1, h3.2⟩
  have hdetA_ne : ∀ w ∈ W,
      jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0 ≠ 0 := by
    intro w hw
    rcases hJ_kill_zero w hw with ⟨h10, h20, h13, h23⟩
    have hdet := hψ.jacobian_det_ne_zero w (hW_sub hw)
    rw [det_mat4_of_killing_block _ h10 h20 h13 h23] at hdet
    exact left_ne_zero_of_mul hdet
  -- Step 4: `(0, 3)` Killing block congruence and horizon preservation `(ψ w) 1 = 0 ↔ w 1 = 0`.
  have hG'_symm : ∀ z ∈ U₂, ∀ a b : Fin 4, G' z a b = G' z b a := fun z hz a b =>
    congr_fun (congr_fun (hvac₂.lorentzian z (hU₂ hz)).isSymm b) a
  have hkill_pb : ∀ w ∈ W, ∀ b c : Fin 4, (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
      G w b c =
        jacobianMat4 ψ w 0 b * G' (ψ w) 0 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 0 b * G' (ψ w) 0 3 * jacobianMat4 ψ w 3 c +
        jacobianMat4 ψ w 3 b * G' (ψ w) 3 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 3 b * G' (ψ w) 3 3 * jacobianMat4 ψ w 3 c := by
    intro w hw b c hb hc
    have hpb_bc : G w b c = pullbackSym2_4 ψ G' w b c :=
      congr_fun (congr_fun (hψ.pullback_metric w (hW_sub hw)).symm b) c
    rw [hpb_bc, pullbackSym2_4_apply]
    rcases hJ_kill_zero w hw with ⟨h10, h20, h13, h23⟩
    have hJb : jacobianMat4 ψ w 1 b = 0 ∧ jacobianMat4 ψ w 2 b = 0 := by
      rcases hb with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    have hJc : jacobianMat4 ψ w 1 c = 0 ∧ jacobianMat4 ψ w 2 c = 0 := by
      rcases hc with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    simp only [Fin.sum_univ_four, hJb.1, hJb.2, hJc.1, hJc.2, zero_mul, mul_zero, add_zero]
    ring
  have hhor_iff : ∀ w ∈ W, (ψ w) 1 = 0 ↔ w 1 = 0 := by
    intro w hw
    have hwU := hW_sub hw
    have h00 := hkill_pb w hw 0 0 (Or.inl rfl) (Or.inl rfl)
    have h03 := hkill_pb w hw 0 3 (Or.inl rfl) (Or.inr rfl)
    have h33 := hkill_pb w hw 3 3 (Or.inr rfl) (Or.inr rfl)
    have hsym30 := hG'_symm (ψ w) (hψ.mapsTo hwU) 3 0
    have hdet_rel :
        G w 0 0 * G w 3 3 - (G w 0 3) ^ 2 =
          (jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
           jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0) ^ 2 *
          (G' (ψ w) 0 0 * G' (ψ w) 3 3 - (G' (ψ w) 0 3) ^ 2) := by
      rw [h00, h03, h33, hsym30]; ring
    have hkg₁ := dek_killing_gram_det a₀ N q w (ne_of_gt (hU₁ hwU).2)
    have hkg₂ := dek_killing_gram_det a₀ N q' (ψ w) (ne_of_gt (hU₂ (hψ.mapsTo hwU)).2)
    dsimp only at hkg₁ hkg₂
    change G w 0 0 * G w 3 3 - (G w 0 3) ^ 2 = _ at hkg₁
    change G' (ψ w) 0 0 * G' (ψ w) 3 3 - (G' (ψ w) 0 3) ^ 2 = _ at hkg₂
    rw [hkg₁, hkg₂] at hdet_rel
    have h1my : 0 < 1 - (w 2) ^ 2 := one_sub_sq_pos_of_mem_nhekDomain4 (hU₁ hwU).1
    have h1my' : 0 < 1 - ((ψ w) 2) ^ 2 :=
      one_sub_sq_pos_of_mem_nhekDomain4 (hU₂ (hψ.mapsTo hwU)).1
    have hA2_pos : 0 < (jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0) ^ 2 :=
      sq_pos_of_ne_zero (hdetA_ne w hw)
    have ha4_pos : 0 < 4 * a₀ ^ 4 := by positivity
    constructor <;> intro hr0
    · rw [hr0] at hdet_rel
      have hsq0 : (w 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg (w 1), mul_pos ha4_pos h1my]
      exact sq_eq_zero_iff.mp hsq0
    · rw [hr0] at hdet_rel
      have hsq0 : ((ψ w) 1) ^ 2 = 0 := by
        nlinarith [sq_nonneg ((ψ w) 1), mul_pos (mul_pos hA2_pos ha4_pos) h1my']
      exact sq_eq_zero_iff.mp hsq0
  have hhor_ysq : ∀ w ∈ W, w 1 = 0 → ((ψ w) 2) ^ 2 = (w 2) ^ 2 := by
    intro w hw hw1
    have hw_hor : w ∈ nhekHorizon4 := ⟨hw1, (hU₁ (hW_sub hw)).1⟩
    have hψw_hor : ψ w ∈ nhekHorizon4 :=
      ⟨(hhor_iff w hw).mpr hw1, (hU₂ (hψ.mapsTo (hW_sub hw))).1⟩
    have hK₁ := (dek_curvatureTrace_horizon_universal ha₀ N q hw_hor).2.2.1
    have hK₂ := (dek_curvatureTrace_horizon_universal ha₀ N q' hψw_hor).2.2.1
    dsimp only at hK₁ hK₂
    change (1 / 2 : ℝ) * (curvatureTrace4 2 G w) ^ 2 - curvatureTrace4 4 G w = _ at hK₁
    change (1 / 2 : ℝ) * (curvatureTrace4 2 G' (ψ w)) ^ 2 - curvatureTrace4 4 G' (ψ w) = _ at hK₂
    rw [htr_inv 2 w (hW_sub hw), htr_inv 4 w (hW_sub hw), hK₁] at hK₂
    have h1p_w : 0 < 1 + (w 2) ^ 2 := by positivity
    have h1p_ψ : 0 < 1 + ((ψ w) 2) ^ 2 := by positivity
    have hpow_eq : (1 + ((ψ w) 2) ^ 2) ^ 6 = (1 + (w 2) ^ 2) ^ 6 := by
      have ha8 : a₀ ^ 8 ≠ 0 := pow_ne_zero 8 ha_ne
      have hd1 : a₀ ^ 8 * (1 + (w 2) ^ 2) ^ 6 ≠ 0 := mul_ne_zero ha8 (ne_of_gt (pow_pos h1p_w 6))
      have hd2 : a₀ ^ 8 * (1 + ((ψ w) 2) ^ 2) ^ 6 ≠ 0 :=
        mul_ne_zero ha8 (ne_of_gt (pow_pos h1p_ψ 6))
      have hsub0 : 36 / (a₀ ^ 8 * (1 + (w 2) ^ 2) ^ 6) -
          36 / (a₀ ^ 8 * (1 + ((ψ w) 2) ^ 2) ^ 6) = 0 := sub_eq_zero.mpr hK₂
      field_simp [hd1, hd2] at hsub0
      linarith
    have hbase_eq : 1 + ((ψ w) 2) ^ 2 = 1 + (w 2) ^ 2 := by
      refine le_antisymm (not_lt.mp fun hlt => ?_) (not_lt.mp fun hlt => ?_)
      · exact ne_of_gt (pow_lt_pow_left₀ hlt (le_of_lt h1p_w) (by decide : 6 ≠ 0)) hpow_eq
      · exact ne_of_lt (pow_lt_pow_left₀ hlt (le_of_lt h1p_ψ) (by decide : 6 ≠ 0)) hpow_eq
    linarith
  exact ⟨x₁, δ₀, hδ₀_pos, hx₁_hor, hx₁_mem, by simpa [x₁] using hy₁_ne, hW_sub,
    hdetI_x₁, hchain_I, hJ_kill_zero, hdetA_ne, hkill_pb, hhor_iff, hhor_ysq⟩

private lemma dek_unmarked_killing_block_const {k : ℕ∞}
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} {q q' : ℕ → ℝ}
    {U₁ U₂ : Set Vec4}
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ)
    (hψ_top : ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁)
    {x₁ : Vec4} {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀)
    (hW_sub : Metric.ball x₁ δ₀ ⊆ U₁)
    (hJ_kill_zero : ∀ w ∈ Metric.ball x₁ δ₀,
      jacobianMat4 ψ w 1 0 = 0 ∧ jacobianMat4 ψ w 2 0 = 0 ∧
      jacobianMat4 ψ w 1 3 = 0 ∧ jacobianMat4 ψ w 2 3 = 0)
    (hdetA_ne : ∀ w ∈ Metric.ball x₁ δ₀,
      jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 0 3 * jacobianMat4 ψ w 3 0 ≠ 0)
    (hkill_pb : ∀ w ∈ Metric.ball x₁ δ₀, ∀ b c : Fin 4, (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
      distortedExtremalKerrMetric4 a₀ N q w b c =
        jacobianMat4 ψ w 0 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 0 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 0 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 0 3 * jacobianMat4 ψ w 3 c +
        jacobianMat4 ψ w 3 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 3 0 * jacobianMat4 ψ w 0 c +
        jacobianMat4 ψ w 3 b * distortedExtremalKerrMetric4 a₀ N q' (ψ w) 3 3 * jacobianMat4 ψ w 3 c)
    (hhor_iff : ∀ w ∈ Metric.ball x₁ δ₀, (ψ w) 1 = 0 ↔ w 1 = 0) :
    ∀ p a : Fin 4, (p = 0 ∨ p = 3) → (a = 0 ∨ a = 3) →
      ∀ w ∈ Metric.ball x₁ δ₀, jacobianMat4 ψ w p a = jacobianMat4 ψ x₁ p a := by
  let G := distortedExtremalKerrMetric4 a₀ N q
  let G' := distortedExtremalKerrMetric4 a₀ N q'
  let W : Set Vec4 := Metric.ball x₁ δ₀
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hvac₂ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q'
  have hψ_diff : ∀ w ∈ U₁, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds hw)).differentiableAt (by simp)
  have hG'_symm : ∀ z ∈ U₂, ∀ a b : Fin 4, G' z a b = G' z b a := fun z hz a b =>
    congr_fun (congr_fun (hvac₂.lorentzian z (hU₂ hz)).isSymm b) a
  -- Step 5: Koszul braid identity -> `jacobianMat4 ψ · p a` (`p, a ∈ {0, 3}`) is constant on `W`.
  have hJ_cd : ∀ α μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 ψ z α μ) U₁ :=
    fun α μ => contDiffOn_pderiv4_top μ hψ.isOpen_src ((contDiff_coord4 α).comp_contDiffOn hψ_top)
  have hJ_diffW : ∀ α μ : Fin 4, ∀ w ∈ W, DifferentiableAt ℝ (fun z => jacobianMat4 ψ z α μ) w :=
    fun α μ w hw => ((hJ_cd α μ).contDiffAt
      (hψ.isOpen_src.mem_nhds (hW_sub hw))).differentiableAt (by simp)
  have hψ_cd2 : ∀ α : Fin 4, ∀ w ∈ W, ContDiffAt ℝ 2 (fun z => ψ z α) w := fun α w hw =>
    (((contDiff_coord4 α).comp_contDiffOn hψ_top).contDiffAt
      (hψ.isOpen_src.mem_nhds (hW_sub hw))).of_le (by simp)
  have hG'_comp_kill_zero : ∀ p r a : Fin 4, (a = 0 ∨ a = 3) → ∀ w ∈ W,
      pderiv4 a (fun z => G' (ψ z) p r) w = 0 := by
    intro p r a ha w hw
    have hwU := hW_sub hw
    have hdG' := ((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)
    rw [pderiv4_comp_vec4 hdG' (hψ_diff w hwU) a]
    rcases dek_entry_indep_v_phi a₀ N q' p r hdG' with ⟨hd0, hd3⟩
    rcases hJ_kill_zero w hw with ⟨h10, h20, h13, h23⟩
    have hJa : jacobianMat4 ψ w 1 a = 0 ∧ jacobianMat4 ψ w 2 a = 0 := by
      rcases ha with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
    simp [Fin.sum_univ_four, hd0, hd3, hJa.1, hJa.2]
  have hG'_comp_diffW : ∀ p r : Fin 4, ∀ w ∈ W, DifferentiableAt ℝ (fun z => G' (ψ z) p r) w := by
    intro p r w hw
    have hwU := hW_sub hw
    exact (((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)).comp
      w (hψ_diff w hwU)
  -- Helper cancelling `K'(ψ w)` and `A(w)` when `w 1 ≠ 0`
  have hcancel_KA : ∀ {u₀ u₃ : ℝ} {w : Vec4}, w ∈ W → w 1 ≠ 0 →
      (u₀ * G' (ψ w) 0 0 + u₃ * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 0 +
        (u₀ * G' (ψ w) 0 3 + u₃ * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 0 = 0 →
      (u₀ * G' (ψ w) 0 0 + u₃ * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 3 +
        (u₀ * G' (ψ w) 0 3 + u₃ * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 3 = 0 →
      u₀ = 0 ∧ u₃ = 0 := by
    intro u₀ u₃ w hw hw1 heq0 heq3
    have hwU := hW_sub hw
    have hdetA : jacobianMat4 ψ w 0 0 * jacobianMat4 ψ w 3 3 -
        jacobianMat4 ψ w 3 0 * jacobianMat4 ψ w 0 3 ≠ 0 := by
      have h := hdetA_ne w hw; intro h0; apply h; linarith
    have hv := solve_lin2_hom
      (a₁ := jacobianMat4 ψ w 0 0) (b₁ := jacobianMat4 ψ w 3 0)
      (a₂ := jacobianMat4 ψ w 0 3) (b₂ := jacobianMat4 ψ w 3 3)
      (u := u₀ * G' (ψ w) 0 0 + u₃ * G' (ψ w) 3 0)
      (v := u₀ * G' (ψ w) 0 3 + u₃ * G' (ψ w) 3 3)
      (by linear_combination heq0) (by linear_combination heq3) hdetA
    have hψw1 : (ψ w) 1 ≠ 0 := fun h0 => hw1 ((hhor_iff w hw).mp h0)
    have hkg₂ := dek_killing_gram_det a₀ N q' (ψ w) (ne_of_gt (hU₂ (hψ.mapsTo hwU)).2)
    dsimp only at hkg₂
    change G' (ψ w) 0 0 * G' (ψ w) 3 3 - (G' (ψ w) 0 3) ^ 2 = _ at hkg₂
    have h1my' : 1 - ((ψ w) 2) ^ 2 ≠ 0 :=
      ne_of_gt (one_sub_sq_pos_of_mem_nhekDomain4 (hU₂ (hψ.mapsTo hwU)).1)
    have hdetK : G' (ψ w) 0 0 * G' (ψ w) 3 3 - G' (ψ w) 3 0 * G' (ψ w) 0 3 ≠ 0 := by
      rw [hG'_symm (ψ w) (hψ.mapsTo hwU) 3 0, ← sq, hkg₂]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 ha_ne))
        (pow_ne_zero 2 hψw1)) h1my'
    exact solve_lin2_hom
      (a₁ := G' (ψ w) 0 0) (b₁ := G' (ψ w) 3 0)
      (a₂ := G' (ψ w) 0 3) (b₂ := G' (ψ w) 3 3)
      (u := u₀) (v := u₃)
      (by linear_combination hv.1) (by linear_combination hv.2) hdetK
  -- First: `∂_a J_{p b} = 0` for `a, p, b ∈ {0, 3}` on `W`
  have hdA_kill : ∀ a p b : Fin 4, (a = 0 ∨ a = 3) → (p = 0 ∨ p = 3) → (b = 0 ∨ b = 3) →
      ∀ w ∈ W, pderiv4 a (fun z => jacobianMat4 ψ z p b) w = 0 := by
    let H : Vec4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun w a b c =>
      (pderiv4 a (fun z => jacobianMat4 ψ z 0 b) w * G' (ψ w) 0 0 +
       pderiv4 a (fun z => jacobianMat4 ψ z 3 b) w * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 c +
      (pderiv4 a (fun z => jacobianMat4 ψ z 0 b) w * G' (ψ w) 0 3 +
       pderiv4 a (fun z => jacobianMat4 ψ z 3 b) w * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 c
    have hH_symm : ∀ w ∈ W, ∀ a b c : Fin 4, H w a b c = H w b a c := by
      intro w hw a b c
      dsimp only [H, jacobianMat4]
      rw [pderiv4_comm a b (hψ_cd2 0 w hw), pderiv4_comm a b (hψ_cd2 3 w hw)]
    have hH_skew : ∀ w ∈ W, ∀ a b c : Fin 4,
        (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) →
        H w a b c + H w a c b = 0 := by
      intro w hw a b c ha hb hc
      have hwU := hW_sub hw
      have hev : (fun z => G z b c) =ᶠ[𝓝 w] fun z =>
          jacobianMat4 ψ z 0 b * G' (ψ z) 0 0 * jacobianMat4 ψ z 0 c +
          jacobianMat4 ψ z 0 b * G' (ψ z) 0 3 * jacobianMat4 ψ z 3 c +
          jacobianMat4 ψ z 3 b * G' (ψ z) 3 0 * jacobianMat4 ψ z 0 c +
          jacobianMat4 ψ z 3 b * G' (ψ z) 3 3 * jacobianMat4 ψ z 3 c := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        exact hkill_pb z hz b c hb hc
      have hdG_zero : pderiv4 a (fun z => G z b c) w = 0 := by
        have hdG := ((hvac₁.smooth b c).contDiffAt
          (hvac₁.isOpen_domain.mem_nhds (hU₁ hwU))).differentiableAt (by simp)
        rcases dek_entry_indep_v_phi a₀ N q b c hdG with ⟨h0, h3⟩
        rcases ha with rfl | rfl <;> assumption
      have hlhs := (pderiv4_eq_of_eventuallyEq hev a).symm.trans hdG_zero
      have hterm : ∀ p r : Fin 4,
          pderiv4 a (fun z => jacobianMat4 ψ z p b * G' (ψ z) p r * jacobianMat4 ψ z r c) w =
            pderiv4 a (fun z => jacobianMat4 ψ z p b) w * G' (ψ w) p r * jacobianMat4 ψ w r c +
            jacobianMat4 ψ w p b * G' (ψ w) p r * pderiv4 a (fun z => jacobianMat4 ψ z r c) w := by
        intro p r
        rw [pderiv4_mul ((hJ_diffW p b w hw).fun_mul (hG'_comp_diffW p r w hw)) (hJ_diffW r c w hw),
          pderiv4_mul (hJ_diffW p b w hw) (hG'_comp_diffW p r w hw),
          hG'_comp_kill_zero p r a ha w hw]
        ring
      have h00_d := hterm 0 0; have h03_d := hterm 0 3
      have h30_d := hterm 3 0; have h33_d := hterm 3 3
      have d1 := ((hJ_diffW 0 b w hw).fun_mul (hG'_comp_diffW 0 0 w hw)).fun_mul (hJ_diffW 0 c w hw)
      have d2 := ((hJ_diffW 0 b w hw).fun_mul (hG'_comp_diffW 0 3 w hw)).fun_mul (hJ_diffW 3 c w hw)
      have d3 := ((hJ_diffW 3 b w hw).fun_mul (hG'_comp_diffW 3 0 w hw)).fun_mul (hJ_diffW 0 c w hw)
      have d4 := ((hJ_diffW 3 b w hw).fun_mul (hG'_comp_diffW 3 3 w hw)).fun_mul (hJ_diffW 3 c w hw)
      rw [pderiv4_add ((d1.fun_add d2).fun_add d3) d4, pderiv4_add (d1.fun_add d2) d3,
        pderiv4_add d1 d2, h00_d, h03_d, h30_d, h33_d] at hlhs
      have hsym30 := hG'_symm (ψ w) (hψ.mapsTo hwU) 3 0
      dsimp only [H]
      rw [hsym30] at hlhs ⊢
      linarith
    have hH_zero : ∀ w ∈ W, ∀ a b c : Fin 4,
        (a = 0 ∨ a = 3) → (b = 0 ∨ b = 3) → (c = 0 ∨ c = 3) → H w a b c = 0 := by
      intro w hw a b c ha hb hc
      have e1 := hH_skew w hw a b c ha hb hc
      have e2 := hH_skew w hw b a c hb ha hc
      have e3 := hH_skew w hw c a b hc ha hb
      have s1 := hH_symm w hw a b c
      have s2 := hH_symm w hw a c b
      have s3 := hH_symm w hw b c a
      linarith
    intro a p b ha hp hb
    have hcont : ContinuousOn (pderiv4 a (fun z => jacobianMat4 ψ z p b)) W :=
      ((contDiffOn_pderiv4_top a hψ.isOpen_src (hJ_cd p b)).mono hW_sub).continuousOn
    refine eq_zero_on_of_eq_zero_off_coord_zero4 1 Metric.isOpen_ball hcont ?_
    intro w hw hw1
    have hres := hcancel_KA hw hw1
      (hH_zero w hw a b 0 ha hb (Or.inl rfl))
      (hH_zero w hw a b 3 ha hb (Or.inr rfl))
    rcases hp with rfl | rfl
    · exact hres.1
    · exact hres.2
  -- Second: `∂_i J_{p a} = 0` for `i ∈ {1, 2}` and `p, a ∈ {0, 3}` on `W`
  have hdA_trans : ∀ i p a : Fin 4, (i = 1 ∨ i = 2) → (p = 0 ∨ p = 3) → (a = 0 ∨ a = 3) →
      ∀ w ∈ W, pderiv4 i (fun z => jacobianMat4 ψ z p a) w = 0 := by
    intro i p a hi hp ha
    have hcont : ContinuousOn (pderiv4 i (fun z => jacobianMat4 ψ z p a)) W :=
      ((contDiffOn_pderiv4_top i hψ.isOpen_src (hJ_cd p a)).mono hW_sub).continuousOn
    refine eq_zero_on_of_eq_zero_off_coord_zero4 1 Metric.isOpen_ball hcont ?_
    intro w hw hw1
    have hwU := hW_sub hw
    have hrel : ∀ c : Fin 4, (c = 0 ∨ c = 3) →
        (pderiv4 i (fun z => jacobianMat4 ψ z 0 a) w * G' (ψ w) 0 0 +
         pderiv4 i (fun z => jacobianMat4 ψ z 3 a) w * G' (ψ w) 3 0) * jacobianMat4 ψ w 0 c +
        (pderiv4 i (fun z => jacobianMat4 ψ z 0 a) w * G' (ψ w) 0 3 +
         pderiv4 i (fun z => jacobianMat4 ψ z 3 a) w * G' (ψ w) 3 3) * jacobianMat4 ψ w 3 c = 0 := by
      intro c hc
      have hev : (fun z => G z i c) =ᶠ[𝓝 w] fun z =>
          ∑ α : Fin 4, (jacobianMat4 ψ z α i * G' (ψ z) α 0 * jacobianMat4 ψ z 0 c +
                        jacobianMat4 ψ z α i * G' (ψ z) α 3 * jacobianMat4 ψ z 3 c) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        have hpb_ic : G z i c = pullbackSym2_4 ψ G' z i c :=
          congr_fun (congr_fun (hψ.pullback_metric z (hW_sub hz)).symm i) c
        rw [hpb_ic, pullbackSym2_4_apply]
        rcases hJ_kill_zero z hz with ⟨h10, h20, h13, h23⟩
        have hJc : jacobianMat4 ψ z 1 c = 0 ∧ jacobianMat4 ψ z 2 c = 0 := by
          rcases hc with rfl | rfl <;> exact ⟨by assumption, by assumption⟩
        refine Finset.sum_congr rfl fun α _ => ?_
        simp [Fin.sum_univ_four, hJc.1, hJc.2]
      have hdG_zero : pderiv4 a (fun z => G z i c) w = 0 := by
        have hdG := ((hvac₁.smooth i c).contDiffAt
          (hvac₁.isOpen_domain.mem_nhds (hU₁ hwU))).differentiableAt (by simp)
        rcases dek_entry_indep_v_phi a₀ N q i c hdG with ⟨h0, h3⟩
        rcases ha with rfl | rfl <;> assumption
      have hlhs := (pderiv4_eq_of_eventuallyEq hev a).symm.trans hdG_zero
      rw [pderiv4_sum Finset.univ (fun α _ =>
        (((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 0 w hw)).fun_mul (hJ_diffW 0 c w hw)).fun_add
        (((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 3 w hw)).fun_mul (hJ_diffW 3 c w hw)))]
        at hlhs
      have hterm : ∀ α : Fin 4,
          pderiv4 a (fun z => jacobianMat4 ψ z α i * G' (ψ z) α 0 * jacobianMat4 ψ z 0 c +
            jacobianMat4 ψ z α i * G' (ψ z) α 3 * jacobianMat4 ψ z 3 c) w =
            pderiv4 i (fun z => jacobianMat4 ψ z α a) w * G' (ψ w) α 0 * jacobianMat4 ψ w 0 c +
            pderiv4 i (fun z => jacobianMat4 ψ z α a) w * G' (ψ w) α 3 * jacobianMat4 ψ w 3 c := by
        intro α
        have d0 := ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 0 w hw)).fun_mul (hJ_diffW 0 c w hw)
        have d3 := ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 3 w hw)).fun_mul (hJ_diffW 3 c w hw)
        rw [pderiv4_add d0 d3,
          pderiv4_mul ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 0 w hw)) (hJ_diffW 0 c w hw),
          pderiv4_mul (hJ_diffW α i w hw) (hG'_comp_diffW α 0 w hw),
          pderiv4_mul ((hJ_diffW α i w hw).fun_mul (hG'_comp_diffW α 3 w hw)) (hJ_diffW 3 c w hw),
          pderiv4_mul (hJ_diffW α i w hw) (hG'_comp_diffW α 3 w hw),
          hG'_comp_kill_zero α 0 a ha w hw, hG'_comp_kill_zero α 3 a ha w hw,
          hdA_kill a 0 c ha (Or.inl rfl) hc w hw, hdA_kill a 3 c ha (Or.inr rfl) hc w hw]
        have hcomm : pderiv4 a (fun z => jacobianMat4 ψ z α i) w =
            pderiv4 i (fun z => jacobianMat4 ψ z α a) w :=
          pderiv4_comm a i (hψ_cd2 α w hw)
        rw [hcomm]; ring
      simp_rw [hterm] at hlhs
      have hvan1 : pderiv4 i (fun z => jacobianMat4 ψ z 1 a) w = 0 := by
        refine pderiv4_eq_of_eventuallyEq (f₂ := fun _ => 0) ?_ i |>.trans (pderiv4_const i 0 w)
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        rcases hJ_kill_zero z hz with ⟨h10, _, h13, _⟩
        rcases ha with rfl | rfl <;> assumption
      have hvan2 : pderiv4 i (fun z => jacobianMat4 ψ z 2 a) w = 0 := by
        refine pderiv4_eq_of_eventuallyEq (f₂ := fun _ => 0) ?_ i |>.trans (pderiv4_const i 0 w)
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with z hz
        rcases hJ_kill_zero z hz with ⟨_, h20, _, h23⟩
        rcases ha with rfl | rfl <;> assumption
      simp only [Fin.sum_univ_four, hvan1, hvan2, zero_mul, add_zero] at hlhs
      linarith
    have hres := hcancel_KA hw hw1 (hrel 0 (Or.inl rfl)) (hrel 3 (Or.inr rfl))
    rcases hp with rfl | rfl
    · exact hres.1
    · exact hres.2
  have hA_const : ∀ p a : Fin 4, (p = 0 ∨ p = 3) → (a = 0 ∨ a = 3) →
      ∀ w ∈ W, jacobianMat4 ψ w p a = jacobianMat4 ψ x₁ p a := by
    intro p a hp ha
    refine eq_const_on_ball_of_pderiv4_zero hδ₀_pos
      (((hJ_cd p a).mono hW_sub).differentiableOn (by simp)) ?_
    intro μ w hw
    fin_cases μ
    · exact hdA_kill 0 p a (Or.inl rfl) hp ha w hw
    · exact hdA_trans 1 p a (Or.inl rfl) hp ha w hw
    · exact hdA_trans 2 p a (Or.inr rfl) hp ha w hw
    · exact hdA_kill 3 p a (Or.inr rfl) hp ha w hw
  exact hA_const

/-- Unmarked local `C²` Killing-frame locking and orientation dichotomy around an off-equatorial
horizon point: every unmarked `C²` (`(2 : ℕ∞) ≤ k`) local isometry `ψ` between
`distortedExtremalKerrMetric4 a₀ N q` and `distortedExtremalKerrMetric4 a₀ N q'` near any horizon
point `x₀ ∈ nhekHorizon4` is automatically `C^∞` and, on an open ball `W' ⊆ U₁` around an
off-equatorial horizon point `x₁ ∈ U₁ ∩ nhekHorizon4`, pushes forward `∂_v ↦ ∂_v` and `∂_φ ↦ ∂_φ`
identically while satisfying either `det(Dψ) > 0` on `W'` or `det(Dψ) < 0` on `W'`. -/
private lemma dek_unmarked_isometry_frame_lock {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} {q q' : ℕ → ℝ}
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    {ψ : Vec4 → Vec4}
    (hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ) :
    ContDiffOn ℝ (⊤ : ℕ∞) ψ U₁ ∧
    ∃ (x₁ : Vec4) (W' : Set Vec4),
      x₁ ∈ nhekHorizon4 ∧ x₁ ∈ W' ∧ IsOpen W' ∧ W' ⊆ U₁ ∧
      (∀ w ∈ W', fderiv ℝ ψ w (basisVec4 0) = basisVec4 0) ∧
      (∀ w ∈ W', fderiv ℝ ψ w (basisVec4 3) = basisVec4 3) ∧
      ((∀ w ∈ W', 0 < (jacobianMat4 ψ w).det) ∨
       (∀ w ∈ W', (jacobianMat4 ψ w).det < 0)) := by
  let G := distortedExtremalKerrMetric4 a₀ N q
  let G' := distortedExtremalKerrMetric4 a₀ N q'
  have hvac₂ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q'
  obtain ⟨hψ_top, x₁, δ₀, hδ₀_pos, hx₁_hor, hx₁_mem, hy₁_ne, hW_sub,
    hdetI_x₁, hchain_I, hJ_kill_zero, hdetA_ne, hkill_pb, hhor_iff, hhor_ysq⟩ :=
    dek_unmarked_killing_block_zero hk ha₀ hx₀ hx₀_mem hU₁ hU₂ hψ
  let W : Set Vec4 := Metric.ball x₁ δ₀
  set y₁ : ℝ := x₁ 2
  have hy₁_abs : |y₁| < 1 := hx₁_hor.2
  have hA_const := dek_unmarked_killing_block_const ha₀ hU₁ hU₂ hψ hψ_top hδ₀_pos hW_sub
    hJ_kill_zero hdetA_ne hkill_pb hhor_iff
  have hψ_diff : ∀ w ∈ U₁, DifferentiableAt ℝ ψ w := fun w hw =>
    (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds hw)).differentiableAt (by simp)
  have hG'_symm : ∀ z ∈ U₂, ∀ a b : Fin 4, G' z a b = G' z b a := fun z hz a b =>
    congr_fun (congr_fun (hvac₂.lorentzian z (hU₂ hz)).isSymm b) a
  have hJ_cd : ∀ α μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun z => jacobianMat4 ψ z α μ) U₁ :=
    fun α μ => contDiffOn_pderiv4_top μ hψ.isOpen_src ((contDiff_coord4 α).comp_contDiffOn hψ_top)
  have hG'_comp_diffW : ∀ p r : Fin 4, ∀ w ∈ W, DifferentiableAt ℝ (fun z => G' (ψ z) p r) w := by
    intro p r w hw
    have hwU := hW_sub hw
    exact (((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hwU)))).differentiableAt (by simp)).comp
      w (hψ_diff w hwU)
  refine ⟨hψ_top, ?_⟩
  -- Step 6: Evaluate `jacobianMat4 ψ x₁` (`A(x₁) = I₂`, `J_{(1,2),(1,2)}(x₁) = diag(1, ε)`).
  have hx₁_W : x₁ ∈ W := Metric.mem_ball_self hδ₀_pos
  have hψx₁_1 : (ψ x₁) 1 = 0 := (hhor_iff x₁ hx₁_W).mpr hx₁_hor.1
  have hψx₁_hor : ψ x₁ ∈ nhekHorizon4 := ⟨hψx₁_1, (hU₂ (hψ.mapsTo hx₁_mem)).1⟩
  have hψx₁_ysq : ((ψ x₁) 2) ^ 2 = y₁ ^ 2 := by
    have h := hhor_ysq x₁ hx₁_W hx₁_hor.1
    have hx12 : x₁ 2 = y₁ := rfl
    rwa [hx12] at h
  let ε : ℝ := (ψ x₁) 2 / y₁
  have hε_mul : ε * y₁ = (ψ x₁) 2 := div_mul_cancel₀ _ hy₁_ne
  have hε_sq : ε ^ 2 = 1 := by
    dsimp only [ε]; rw [div_pow, hψx₁_ysq, div_self (pow_ne_zero 2 hy₁_ne)]
  have hε_ne : ε ≠ 0 := fun h0 => by rw [h0] at hε_sq; norm_num at hε_sq
  have hJ12_x₁ : jacobianMat4 ψ x₁ 1 2 = 0 := by
    have hd1 : DifferentiableAt ℝ (fun z => (ψ z) 1) x₁ :=
      (coordCLM4 1).differentiableAt.comp x₁ (hψ_diff x₁ hx₁_mem)
    refine pderiv4_eq_of_hasDerivAt hd1 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    have hopen_t : IsOpen ((fun t : ℝ => x₁ + t • basisVec4 2) ⁻¹' W) :=
      Metric.isOpen_ball.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have h0_mem : (0 : ℝ) ∈ (fun t : ℝ => x₁ + t • basisVec4 2) ⁻¹' W := by
      show x₁ + (0 : ℝ) • basisVec4 2 ∈ W; simp [hx₁_W]
    filter_upwards [hopen_t.mem_nhds h0_mem] with t ht
    exact (hhor_iff _ ht).mpr (by simp [hx₁_hor.1, basisVec4_apply])
  have hJ22_x₁ : jacobianMat4 ψ x₁ 2 2 = ε := by
    have hd2 : DifferentiableAt ℝ (fun z => (ψ z) 2) x₁ :=
      (coordCLM4 2).differentiableAt.comp x₁ (hψ_diff x₁ hx₁_mem)
    refine pderiv4_eq_of_hasDerivAt hd2 ?_
    have hlin_hd : HasDerivAt (fun t : ℝ => ε * (y₁ + t)) ε 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add y₁).const_mul ε
    refine hlin_hd.congr_of_eventuallyEq ?_
    let γ₂ : ℝ → Vec4 := fun t => x₁ + t • basisVec4 2
    have hγ₂_0 : γ₂ 0 = x₁ := by simp [γ₂]
    have hγ₂_cont : Continuous γ₂ := continuous_const.add (continuous_id.smul continuous_const)
    have hopen_W : IsOpen (γ₂ ⁻¹' W) := Metric.isOpen_ball.preimage hγ₂_cont
    have hf_cont : ContinuousAt (fun t : ℝ => (ψ (γ₂ t)) 2) 0 := by
      have hcψ : ContinuousAt (fun z => (ψ z) 2) (γ₂ 0) := by
        rw [hγ₂_0]; exact hd2.continuousAt
      exact hcψ.comp hγ₂_cont.continuousAt
    have hpos_prod : 0 < ((ψ (γ₂ 0)) 2) * (ε * (y₁ + 0)) := by
      rw [hγ₂_0, add_zero, ← hε_mul]
      exact mul_self_pos.mpr (mul_ne_zero hε_ne hy₁_ne)
    have hev_pos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
        0 < ((ψ (γ₂ t)) 2) * (ε * (y₁ + t)) :=
      (hf_cont.mul ((continuous_const.add continuous_id).const_mul ε).continuousAt).eventually
        (isOpen_Ioi.mem_nhds hpos_prod)
    have h0_mem : (0 : ℝ) ∈ γ₂ ⁻¹' W := by show γ₂ 0 ∈ W; rw [hγ₂_0]; exact hx₁_W
    filter_upwards [hopen_W.mem_nhds h0_mem, hev_pos] with t htW hprod
    have hsq : ((ψ (γ₂ t)) 2) ^ 2 = (ε * (y₁ + t)) ^ 2 := by
      have h := hhor_ysq (γ₂ t) htW (by simp [γ₂, hx₁_hor.1, basisVec4_apply])
      have hy_t : (γ₂ t) 2 = y₁ + t := by simp [γ₂, basisVec4_apply, y₁]
      rw [h, hy_t, mul_pow, hε_sq, one_mul]
    have hsum_ne : (ψ (γ₂ t)) 2 + ε * (y₁ + t) ≠ 0 := by
      intro h0
      have hpos_sq : 0 < ((ψ (γ₂ t)) 2 + ε * (y₁ + t)) ^ 2 := by
        nlinarith [sq_nonneg ((ψ (γ₂ t)) 2 - ε * (y₁ + t)), hprod]
      rw [h0] at hpos_sq; norm_num at hpos_sq
    have hfac : ((ψ (γ₂ t)) 2 - ε * (y₁ + t)) * ((ψ (γ₂ t)) 2 + ε * (y₁ + t)) = 0 := by
      linear_combination hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hsum_ne)
  have hJ11_21_x₁ : jacobianMat4 ψ x₁ 1 1 = 1 ∧ jacobianMat4 ψ x₁ 2 1 = 0 := by
    obtain ⟨_, hdr2_1⟩ := dek_curvatureTrace_horizon_eq_kerr 2 ha₀ N q hx₁_hor
    obtain ⟨_, hdr3_1⟩ := dek_curvatureTrace_horizon_eq_kerr 3 ha₀ N q hx₁_hor
    obtain ⟨_, hdr2_2⟩ := dek_curvatureTrace_horizon_eq_kerr 2 ha₀ N q' hψx₁_hor
    obtain ⟨_, hdr3_2⟩ := dek_curvatureTrace_horizon_eq_kerr 3 ha₀ N q' hψx₁_hor
    obtain ⟨_, hk_r2, _, hk_r3, _⟩ := extremalKerr_curvatureTrace_horizon_rjet ha₀ hx₁_hor
    obtain ⟨_, hk'_r2, _, hk'_r3, _⟩ := extremalKerr_curvatureTrace_horizon_rjet ha₀ hψx₁_hor
    dsimp only at hk_r2 hk_r3 hk'_r2 hk'_r3
    have hx12 : x₁ 2 = y₁ := rfl
    have hy4 : ((ψ x₁) 2) ^ 4 = y₁ ^ 4 := by
      linear_combination (((ψ x₁) 2) ^ 2 + y₁ ^ 2) * hψx₁_ysq
    have hy6 : ((ψ x₁) 2) ^ 6 = y₁ ^ 6 := by
      linear_combination (((ψ x₁) 2) ^ 4 + ((ψ x₁) 2) ^ 2 * y₁ ^ 2 + y₁ ^ 4) * hψx₁_ysq
    have hy8 : ((ψ x₁) 2) ^ 8 = y₁ ^ 8 := by
      linear_combination (((ψ x₁) 2) ^ 4 + y₁ ^ 4) * hy4
    have hr2_eq : pderiv4 1 (curvatureTrace4 2 G') (ψ x₁) =
        pderiv4 1 (curvatureTrace4 2 G) x₁ := by
      dsimp only [G, G']
      rw [hdr2_2 1, hdr2_1 1, hk'_r2, hk_r2, hψx₁_ysq, hy4, hy6, hx12]
    have hr3_eq : pderiv4 1 (curvatureTrace4 3 G') (ψ x₁) =
        pderiv4 1 (curvatureTrace4 3 G) x₁ := by
      dsimp only [G, G']
      rw [hdr3_2 1, hdr3_1 1, hk'_r3, hk_r3, hψx₁_ysq, hy4, hy6, hy8, hx12]
    have hy2_eq : pderiv4 2 (curvatureTrace4 2 G') (ψ x₁) =
        ε * pderiv4 2 (curvatureTrace4 2 G) x₁ := by
      have hc := hchain_I 2 x₁ hx₁_W 2
      rw [hJ12_x₁, hJ22_x₁, mul_zero, zero_add] at hc
      rw [hc]; linear_combination -(pderiv4 2 (curvatureTrace4 2 G') (ψ x₁)) * hε_sq
    have hy3_eq : pderiv4 2 (curvatureTrace4 3 G') (ψ x₁) =
        ε * pderiv4 2 (curvatureTrace4 3 G) x₁ := by
      have hc := hchain_I 3 x₁ hx₁_W 2
      rw [hJ12_x₁, hJ22_x₁, mul_zero, zero_add] at hc
      rw [hc]; linear_combination -(pderiv4 2 (curvatureTrace4 3 G') (ψ x₁)) * hε_sq
    have hc1_2 := hchain_I 2 x₁ hx₁_W 1
    have hc1_3 := hchain_I 3 x₁ hx₁_W 1
    rw [hr2_eq, hy2_eq] at hc1_2
    rw [hr3_eq, hy3_eq] at hc1_3
    have hsol := solve_lin2_hom (u := jacobianMat4 ψ x₁ 1 1 - 1) (v := ε * jacobianMat4 ψ x₁ 2 1)
      (by linarith) (by linarith) hdetI_x₁
    exact ⟨by linarith [hsol.1], (mul_eq_zero.mp hsol.2).resolve_left hε_ne⟩
  obtain ⟨hG₁_00, hG₁_01, _, hG₁_03, hG₁_33, _, hdr₁_03, hdr₁_33⟩ :=
    dek_horizon_killing_rjet ha₀ N q hx₁_hor
  obtain ⟨hG₂_00, hG₂_01, hG₂_02, hG₂_03, hG₂_33, hdr₂_00, hdr₂_03, hdr₂_33⟩ :=
    dek_horizon_killing_rjet ha₀ N q' hψx₁_hor
  dsimp only at hG₁_00 hG₁_01 hG₁_03 hG₁_33 hdr₁_03 hdr₁_33
  dsimp only at hG₂_00 hG₂_01 hG₂_02 hG₂_03 hG₂_33 hdr₂_00 hdr₂_03 hdr₂_33
  have hx12 : x₁ 2 = y₁ := rfl
  have h1my₁_pos : 0 < 1 - y₁ ^ 2 := by
    have hlt := abs_lt.mp hy₁_abs; nlinarith [hlt.1, hlt.2]
  have hc03_pos : 0 < 4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2) :=
    div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos ha₀)) h1my₁_pos) (by positivity)
  have hJ30_x₁ : jacobianMat4 ψ x₁ 3 0 = 0 := by
    have h00 := hkill_pb x₁ hx₁_W 0 0 (Or.inl rfl) (Or.inl rfl)
    have h30_0 : distortedExtremalKerrMetric4 a₀ N q' (ψ x₁) 3 0 = 0 := by
      have hs := hG'_symm (ψ x₁) (hψ.mapsTo hx₁_mem) 3 0
      dsimp only [G'] at hs
      rw [hs]; exact hG₂_03
    rw [h30_0, hG₁_00, hG₂_00, hG₂_03, hG₂_33, hψx₁_ysq] at h00
    have hmul0 : (jacobianMat4 ψ x₁ 3 0) ^ 2 *
        (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2)) = 0 := by
      linarith only [h00]
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hmul0).resolve_right (ne_of_gt hc03_pos))
  have hJ00_x₁ : jacobianMat4 ψ x₁ 0 0 = 1 := by
    have h01 := (hψ.pullback_metric x₁ hx₁_mem)
    have h01_entry := congr_fun (congr_fun h01 0) 1
    rw [pullbackSym2_4_apply] at h01_entry
    rcases hJ_kill_zero x₁ hx₁_W with ⟨h10, h20, _, _⟩
    simp only [Fin.sum_univ_four, h10, h20, hJ30_x₁, zero_mul, add_zero] at h01_entry
    rw [hG₂_00, hG₂_01, hG₂_02, hG₂_03, hG₁_01, hψx₁_ysq, hx12, hJ11_21_x₁.1] at h01_entry
    have hpos : a₀ ^ 2 * (1 + y₁ ^ 2) ≠ 0 :=
      ne_of_gt (mul_pos (sq_pos_of_pos ha₀) (by positivity))
    exact mul_right_cancel₀ hpos (by linarith only [h01_entry])
  -- Differentiate constant-`A` Killing congruence at `x₁` along `e₁` to fix `J 3 3 = 1, J 0 3 = 0`:
  have hG'_r_at_x₁ : ∀ p r : Fin 4,
      pderiv4 1 (fun z => G' (ψ z) p r) x₁ = pderiv4 1 (fun w => G' w p r) (ψ x₁) := by
    intro p r
    have hdG' := ((hvac₂.smooth p r).contDiffAt
      (hvac₂.isOpen_domain.mem_nhds (hU₂ (hψ.mapsTo hx₁_mem)))).differentiableAt (by simp)
    rw [pderiv4_comp_vec4 hdG' (hψ_diff x₁ hx₁_mem) 1]
    rcases dek_entry_indep_v_phi a₀ N q' p r hdG' with ⟨hd0, hd3⟩
    simp [Fin.sum_univ_four, hd0, hd3, hJ11_21_x₁.1, hJ11_21_x₁.2]; rfl
  have hJ33_03_x₁ : jacobianMat4 ψ x₁ 3 3 = 1 ∧ jacobianMat4 ψ x₁ 0 3 = 0 := by
    set a₀₃ := jacobianMat4 ψ x₁ 0 3
    set a₃₃ := jacobianMat4 ψ x₁ 3 3
    have hev03 : (fun z => G z 0 3) =ᶠ[𝓝 x₁]
        fun z => G' (ψ z) 0 0 * a₀₃ + G' (ψ z) 0 3 * a₃₃ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₁_W] with z hz
      dsimp only [G, G']
      rw [hkill_pb z hz 0 3 (Or.inl rfl) (Or.inr rfl),
        hA_const 0 0 (Or.inl rfl) (Or.inl rfl) z hz,
        hA_const 3 0 (Or.inr rfl) (Or.inl rfl) z hz,
        hA_const 0 3 (Or.inl rfl) (Or.inr rfl) z hz,
        hA_const 3 3 (Or.inr rfl) (Or.inr rfl) z hz,
        hJ00_x₁, hJ30_x₁]
      ring
    have hev33 : (fun z => G z 3 3) =ᶠ[𝓝 x₁]
        fun z => a₀₃ ^ 2 * G' (ψ z) 0 0 + 2 * a₀₃ * a₃₃ * G' (ψ z) 0 3 +
          a₃₃ ^ 2 * G' (ψ z) 3 3 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hx₁_W] with z hz
      have hs := hG'_symm (ψ z) (hψ.mapsTo (hW_sub hz)) 3 0
      dsimp only [G'] at hs
      dsimp only [G, G']
      rw [hkill_pb z hz 3 3 (Or.inr rfl) (Or.inr rfl),
        hA_const 0 3 (Or.inl rfl) (Or.inr rfl) z hz,
        hA_const 3 3 (Or.inr rfl) (Or.inr rfl) z hz, hs]
      ring
    have hd03_eq := pderiv4_eq_of_eventuallyEq hev03 1
    rw [pderiv4_add ((hG'_comp_diffW 0 0 x₁ hx₁_W).mul_const a₀₃)
        ((hG'_comp_diffW 0 3 x₁ hx₁_W).mul_const a₃₃)] at hd03_eq
    have hmul_c : ∀ {f : Vec4 → ℝ} (c : ℝ), DifferentiableAt ℝ f x₁ →
        pderiv4 1 (fun z => f z * c) x₁ = pderiv4 1 f x₁ * c := by
      intro f c hf
      have heq : (fun z => f z * c) = fun z => c * f z := by ext z; ring
      rw [heq, pderiv4_const_mul hf c 1]; ring
    rw [hmul_c a₀₃ (hG'_comp_diffW 0 0 x₁ hx₁_W),
      hmul_c a₃₃ (hG'_comp_diffW 0 3 x₁ hx₁_W),
      hG'_r_at_x₁ 0 0, hG'_r_at_x₁ 0 3] at hd03_eq
    dsimp only [G, G'] at hd03_eq
    rw [hdr₁_03, hdr₂_00, hdr₂_03, hψx₁_ysq, hx12] at hd03_eq
    have ha33_eq : a₃₃ = 1 :=
      mul_left_cancel₀ (ne_of_gt hc03_pos) (by linarith only [hd03_eq])
    have hd33_eq := pderiv4_eq_of_eventuallyEq hev33 1
    rw [pderiv4_add
        (((hG'_comp_diffW 0 0 x₁ hx₁_W).const_mul (a₀₃ ^ 2)).fun_add
         ((hG'_comp_diffW 0 3 x₁ hx₁_W).const_mul (2 * a₀₃ * a₃₃)))
        ((hG'_comp_diffW 3 3 x₁ hx₁_W).const_mul (a₃₃ ^ 2)),
      pderiv4_add
        ((hG'_comp_diffW 0 0 x₁ hx₁_W).const_mul (a₀₃ ^ 2))
        ((hG'_comp_diffW 0 3 x₁ hx₁_W).const_mul (2 * a₀₃ * a₃₃)),
      pderiv4_const_mul (hG'_comp_diffW 0 0 x₁ hx₁_W) (a₀₃ ^ 2) 1,
      pderiv4_const_mul (hG'_comp_diffW 0 3 x₁ hx₁_W) (2 * a₀₃ * a₃₃) 1,
      pderiv4_const_mul (hG'_comp_diffW 3 3 x₁ hx₁_W) (a₃₃ ^ 2) 1,
      hG'_r_at_x₁ 0 0, hG'_r_at_x₁ 0 3, hG'_r_at_x₁ 3 3] at hd33_eq
    dsimp only [G, G'] at hd33_eq
    rw [hdr₁_33, hdr₂_00, hdr₂_03, hdr₂_33, hψx₁_ysq, hx12, ha33_eq] at hd33_eq
    have ha03_mul : a₀₃ * (2 * (4 * a₀ ^ 2 * (1 - y₁ ^ 2) / (1 + y₁ ^ 2))) = 0 := by
      linarith only [hd33_eq]
    have ha03_eq : a₀₃ = 0 :=
      (mul_eq_zero.mp ha03_mul).resolve_right (ne_of_gt (by positivity))
    exact ⟨ha33_eq, ha03_eq⟩
  -- Step 7: Shrink `W` to `W'` where `(jacobianMat4 ψ w).det` has the constant sign of `ε = ±1`.
  have hdet_x₁ : (jacobianMat4 ψ x₁).det = ε := by
    rcases hJ_kill_zero x₁ hx₁_W with ⟨h10, h20, h13, h23⟩
    rw [det_mat4_of_killing_block _ h10 h20 h13 h23, hJ00_x₁, hJ33_03_x₁.1, hJ33_03_x₁.2,
      hJ30_x₁, hJ11_21_x₁.1, hJ22_x₁, hJ12_x₁, hJ11_21_x₁.2]
    ring
  have hdet_cont : ContinuousAt (fun w => (jacobianMat4 ψ w).det) x₁ := by
    have hJ_at : ∀ a b : Fin 4, ContDiffAt ℝ (1 : ℕ∞ω) (fun w => jacobianMat4 ψ w a b) x₁ :=
      fun a b => ((hJ_cd a b).of_le (by simp)).contDiffAt (hψ.isOpen_src.mem_nhds hx₁_mem)
    exact (contDiffAt_matrix_det4 hJ_at).continuousAt
  have hpush0 : ∀ w ∈ W, fderiv ℝ ψ w (basisVec4 0) = basisVec4 0 := by
    intro w hw; ext α
    rw [← jacobianMat4_eq_fderiv_apply (hψ_diff w (hW_sub hw)) α 0]
    rcases hJ_kill_zero w hw with ⟨h10, h20, _, _⟩
    fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hA_const 0 0 (Or.inl rfl) (Or.inl rfl) w hw, hJ00_x₁]; simp [basisVec4_apply]
    · rw [h10]; simp [basisVec4_apply]
    · rw [h20]; simp [basisVec4_apply]
    · rw [hA_const 3 0 (Or.inr rfl) (Or.inl rfl) w hw, hJ30_x₁]; simp [basisVec4_apply]
  have hpush3 : ∀ w ∈ W, fderiv ℝ ψ w (basisVec4 3) = basisVec4 3 := by
    intro w hw; ext α
    rw [← jacobianMat4_eq_fderiv_apply (hψ_diff w (hW_sub hw)) α 3]
    rcases hJ_kill_zero w hw with ⟨_, _, h13, h23⟩
    fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hA_const 0 3 (Or.inl rfl) (Or.inr rfl) w hw, hJ33_03_x₁.2]; simp [basisVec4_apply]
    · rw [h13]; simp [basisVec4_apply]
    · rw [h23]; simp [basisVec4_apply]
    · rw [hA_const 3 3 (Or.inr rfl) (Or.inr rfl) w hw, hJ33_03_x₁.1]; simp [basisVec4_apply]
  have hε_cases : ε = 1 ∨ ε = -1 := by
    have hfac : (ε - 1) * (ε + 1) = 0 := by linear_combination hε_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hε_cases with hε1 | hεm1
  · have hpos_x₁ : 0 < (jacobianMat4 ψ x₁).det := by rw [hdet_x₁, hε1]; norm_num
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx₁_W)
        (hdet_cont.eventually (isOpen_Ioi.mem_nhds hpos_x₁)))
    refine ⟨x₁, Metric.ball x₁ δ₁, hx₁_hor, Metric.mem_ball_self hδ₁_pos, Metric.isOpen_ball,
      fun w hw => hW_sub (hball₁ hw).1,
      fun w hw => hpush0 w (hball₁ hw).1,
      fun w hw => hpush3 w (hball₁ hw).1,
      Or.inl fun w hw => (hball₁ hw).2⟩
  · have hneg_x₁ : (jacobianMat4 ψ x₁).det < 0 := by rw [hdet_x₁, hεm1]; norm_num
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx₁_W)
        (hdet_cont.eventually (isOpen_Iio.mem_nhds hneg_x₁)))
    refine ⟨x₁, Metric.ball x₁ δ₁, hx₁_hor, Metric.mem_ball_self hδ₁_pos, Metric.isOpen_ball,
      fun w hw => hW_sub (hball₁ hw).1,
      fun w hw => hpush0 w (hball₁ hw).1,
      fun w hw => hpush3 w (hball₁ hw).1,
      Or.inr fun w hw => (hball₁ hw).2⟩

private lemma pullbackSym2_4_to_bilinForm4 {Φ : Vec4 → Vec4} {g₁ g₂ : Sym2Field4} {x : Vec4}
    (hΦ : DifferentiableAt ℝ Φ x) (hpb : pullbackSym2_4 Φ g₂ x = g₁ x) (u v : Vec4) :
    bilinForm4 (g₂ (Φ x)) (fderiv ℝ Φ x u) (fderiv ℝ Φ x v) = bilinForm4 (g₁ x) u v := by
  have hvec : ∀ w : Vec4, ∀ α : Fin 4,
      (fderiv ℝ Φ x w) α = ∑ μ : Fin 4, w μ * jacobianMat4 Φ x α μ := by
    intro w α
    have hcoord : HasFDerivAt (fun z => (Φ z) α) ((coordCLM4 α).comp (fderiv ℝ Φ x)) x :=
      (coordCLM4 α).hasFDerivAt.comp x hΦ.hasFDerivAt
    change ((coordCLM4 α).comp (fderiv ℝ Φ x)) w = _
    rw [← hcoord.fderiv, fderiv_apply_eq_sum_pderiv4]
    rfl
  rw [← hpb]
  unfold bilinForm4
  simp only [hvec u, hvec v, pullbackSym2_4_apply, Fin.sum_univ_four]
  ring

private lemma jacobianMat4_comp {Φ₂ Φ₁ : Vec4 → Vec4} {x : Vec4}
    (h₂ : DifferentiableAt ℝ Φ₂ (Φ₁ x)) (h₁ : DifferentiableAt ℝ Φ₁ x) :
    jacobianMat4 (Φ₂ ∘ Φ₁) x = jacobianMat4 Φ₂ (Φ₁ x) * jacobianMat4 Φ₁ x := by
  ext m a
  have h2m : DifferentiableAt ℝ (fun w => Φ₂ w m) (Φ₁ x) :=
    (coordCLM4 m).differentiableAt.comp (Φ₁ x) h₂
  simp only [jacobianMat4, Matrix.mul_apply]
  exact pderiv4_comp_vec4 h2m h₁ a

private lemma pullbackSym2_4_comp {Φ₂ Φ₁ : Vec4 → Vec4} {T : Sym2Field4} {x : Vec4}
    (h₂ : DifferentiableAt ℝ Φ₂ (Φ₁ x)) (h₁ : DifferentiableAt ℝ Φ₁ x) :
    pullbackSym2_4 (Φ₂ ∘ Φ₁) T x = pullbackSym2_4 Φ₁ (pullbackSym2_4 Φ₂ T) x := by
  unfold pullbackSym2_4
  simp only [Function.comp_apply, jacobianMat4_comp h₂ h₁, Matrix.transpose_mul, Matrix.mul_assoc]

/-- **Unmarked orientation-preserving local `C²` non-isometry**:
No unmarked orientation-preserving local `C^k` (`(2 : ℕ∞) ≤ k`, including `C²`, `C³`, and `C^∞`)
diffeomorphism-isometry exists around any horizon point `x₀ ∈ nhekHorizon4` between distinct
multipole sequences `q ≠ q'` on `Icc 2 N` (separating even odd-multipole reflection twins). -/
theorem distortedExtremalKerr_not_oriented_unmarked_isometric {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalOrientedIsometry4 k
        (distortedExtremalKerrMetric4 a₀ N q)
        (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ := by
  intro hψ_or
  have hψ : IsLocalIsometry4 k
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ :=
    { isOpen_src := hψ_or.isOpen_src
      isOpen_dst := hψ_or.isOpen_dst
      contDiff := hψ_or.contDiff
      mapsTo := hψ_or.mapsTo
      jacobian_det_ne_zero := fun x hx => ne_of_gt (hψ_or.jacobian_det_pos x hx)
      pullback_metric := hψ_or.pullback_metric }
  obtain ⟨hψ_top, x₁, W', hx₁_hor, hx₁_W', hW'_open, hW'_sub, hpush0, hpush3, _⟩ :=
    dek_unmarked_isometry_frame_lock hk ha₀ hx₀ hx₀_mem hU₁ hU₂ hψ
  refine distortedExtremalKerr_not_marked_isometric ha₀ hN hne hx₁_hor hx₁_W'
    (hW'_sub.trans hU₁) hU₂ ψ ?_
  exact
    { isOpen_src := hW'_open
      isOpen_dst := hψ_or.isOpen_dst
      contDiff := (hψ_top.mono hW'_sub).of_le (by simp)
      mapsTo := fun w hw => hψ_or.mapsTo (hW'_sub hw)
      jacobian_det_pos := fun w hw => hψ_or.jacobian_det_pos w (hW'_sub hw)
      pullback_metric := fun w hw u v =>
        pullbackSym2_4_to_bilinForm4
          ((hψ_top.contDiffAt (hψ_or.isOpen_src.mem_nhds (hW'_sub hw))).differentiableAt (by simp))
          (hψ_or.pullback_metric w (hW'_sub hw)) u v
      pushforward_killing := fun w hw => hpush0 w hw
      pushforward_axial := fun w hw => hpush3 w hw }

/-- **Unmarked general (unoriented) local `C²` non-isometry**:
Without any Killing-field preservation, horizon preservation, coordinate fixing, orientation, or
analyticity assumption, no unmarked local `C^k` (`(2 : ℕ∞) ≤ k`, including `C²`, `C³`, and `C^∞`)
diffeomorphism-isometry exists around any horizon point `x₀ ∈ nhekHorizon4` between
`distortedExtremalKerrMetric4 a₀ N q` and `distortedExtremalKerrMetric4 a₀ N q'` whenever
`(∃ n ∈ Icc 2 N, q n ≠ q' n)` and `(∃ n ∈ Icc 2 N, q n ≠ (-1)^n * q' n)`. -/
theorem distortedExtremalKerr_not_unmarked_isometric {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    (hne_flip : ∃ n ∈ Finset.Icc 2 N, q n ≠ (-1 : ℝ) ^ n * q' n)
    {x₀ : Vec4} (hx₀ : x₀ ∈ nhekHorizon4)
    {U₁ U₂ : Set Vec4} (hx₀_mem : x₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalIsometry4 k
        (distortedExtremalKerrMetric4 a₀ N q)
        (distortedExtremalKerrMetric4 a₀ N q') U₁ U₂ ψ := by
  intro hψ
  obtain ⟨hψ_top, x₁, W', hx₁_hor, hx₁_W', hW'_open, hW'_sub, hpush0, hpush3, hdet_sign⟩ :=
    dek_unmarked_isometry_frame_lock hk ha₀ hx₀ hx₀_mem hU₁ hU₂ hψ
  rcases hdet_sign with hpos | hneg
  · refine distortedExtremalKerr_not_marked_isometric ha₀ hN hne hx₁_hor hx₁_W'
      (hW'_sub.trans hU₁) hU₂ ψ ?_
    exact
      { isOpen_src := hW'_open
        isOpen_dst := hψ.isOpen_dst
        contDiff := (hψ_top.mono hW'_sub).of_le (by simp)
        mapsTo := fun w hw => hψ.mapsTo (hW'_sub hw)
        jacobian_det_pos := hpos
        pullback_metric := fun w hw u v =>
          pullbackSym2_4_to_bilinForm4
            ((hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds (hW'_sub hw))).differentiableAt (by simp))
            (hψ.pullback_metric w (hW'_sub hw)) u v
        pushforward_killing := hpush0
        pushforward_axial := hpush3 }
  · -- Orientation-reversing branch (`det(Dψ) < 0`): compose with `equatorialReflect4`!
    let U₂_flip : Set Vec4 := equatorialReflect4 ⁻¹' U₂
    have hU₂_flip_open : IsOpen U₂_flip :=
      hψ.isOpen_dst.preimage contDiff_equatorialReflect4.continuous
    have hU₂_flip_sub :
        U₂_flip ⊆ distortedExtremalKerrDomain4 a₀ N (parityFlipMultipoles q') := by
      intro z hz
      have h := mapsTo_equatorialReflect4_dekDomain a₀ N q' (hU₂ hz)
      simpa [equatorialReflect4_involutive] using h
    let ψ_flip : Vec4 → Vec4 := equatorialReflect4 ∘ ψ
    have hψ_flip_cd : ContDiffOn ℝ (⊤ : ℕ∞) ψ_flip W' :=
      contDiff_equatorialReflect4.comp_contDiffOn (hψ_top.mono hW'_sub)
    have hdiff_ψ : ∀ w ∈ W', DifferentiableAt ℝ ψ w := fun w hw =>
      (hψ_top.contDiffAt (hψ.isOpen_src.mem_nhds (hW'_sub hw))).differentiableAt (by simp)
    have hdiff_eq : ∀ y : Vec4, DifferentiableAt ℝ equatorialReflect4 y := fun y =>
      (contDiff_equatorialReflect4.differentiable (by simp)).differentiableAt
    have hpb_flip : ∀ w ∈ W',
        pullbackSym2_4 ψ_flip
          (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q')) w =
          distortedExtremalKerrMetric4 a₀ N q w := by
      intro w hw
      rw [pullbackSym2_4_comp (hdiff_eq (ψ w)) (hdiff_ψ w hw)]
      have heq_fn : pullbackSym2_4 equatorialReflect4
          (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q')) =
          distortedExtremalKerrMetric4 a₀ N q' := by
        ext z i j; exact congr_fun (congr_fun (equatorialReflect4_pullback_dek a₀ N q' z) i) j
      rw [heq_fn, hψ.pullback_metric w (hW'_sub hw)]
    refine distortedExtremalKerr_not_marked_isometric ha₀ hN hne_flip hx₁_hor hx₁_W'
      (hW'_sub.trans hU₁) hU₂_flip_sub ψ_flip ?_
    refine
      { isOpen_src := hW'_open
        isOpen_dst := hU₂_flip_open
        contDiff := hψ_flip_cd.of_le (by simp)
        mapsTo := fun w hw => by
          change equatorialReflect4 (equatorialReflect4 (ψ w)) ∈ U₂
          rw [equatorialReflect4_involutive]
          exact hψ.mapsTo (hW'_sub hw)
        jacobian_det_pos := fun w hw => by
          change 0 < (jacobianMat4 ψ_flip w).det
          rw [jacobianMat4_comp (hdiff_eq (ψ w)) (hdiff_ψ w hw), Matrix.det_mul,
            det_jacobianMat4_equatorialReflect4]
          linarith [hneg w hw]
        pullback_metric := fun w hw u v =>
          pullbackSym2_4_to_bilinForm4 ((hdiff_eq (ψ w)).comp w (hdiff_ψ w hw))
            (hpb_flip w hw) u v
        pushforward_killing := fun w hw => by
          dsimp [horizonGeneratorVec4, ψ_flip]
          rw [fderiv_comp w (hdiff_eq (ψ w)) (hdiff_ψ w hw),
            ContinuousLinearMap.comp_apply, hpush0 w hw]
          ext α
          rw [← jacobianMat4_eq_fderiv_apply (hdiff_eq (ψ w)) α 0,
            jacobianMat4_equatorialReflect4]
          fin_cases α <;> simp [basisVec4_apply]
        pushforward_axial := fun w hw => by
          dsimp [axialVec4, ψ_flip]
          rw [fderiv_comp w (hdiff_eq (ψ w)) (hdiff_ψ w hw),
            ContinuousLinearMap.comp_apply, hpush3 w hw]
          ext α
          rw [← jacobianMat4_eq_fderiv_apply (hdiff_eq (ψ w)) α 3,
            jacobianMat4_equatorialReflect4]
          fin_cases α <;> simp [basisVec4_apply] }

/-! #### 2.4 Two-chart `S²` polar-chart unmarked `C²` non-isometry (including North and South poles) -/

/-- Maximal open two-sided stereographic polar domain
`Ω_polar(b) = {z = (v, r, X, Y) ∈ ℝ⁴ | dekBs a₀ N q r (y_b(X, Y)) > 0}` on which
`distortedExtremalKerrPolarMetric4 b a₀ N q` is smooth and contains the entire polar horizon
`{z ∈ ℝ⁴ | z 1 = 0}` (including the pole `(v, 0, 0, 0)`). -/
def distortedExtremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    Set Vec4 :=
  {z : Vec4 | 0 < dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))}

lemma isOpen_distortedExtremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsOpen (distortedExtremalKerrPolarDomain4 isNorth a₀ N q) := by
  have hcd_sy : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => stereoY isNorth (z 2) (z 3)) :=
    (contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))
  have hcd_B : ContDiff ℝ (⊤ : ℕ∞)
      (fun z : Vec4 => dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))) :=
    (contDiff_dekBs a₀ N q).comp ((contDiff_coord4 1).prodMk hcd_sy)
  exact isOpen_lt continuous_const hcd_B.continuous

lemma polarHorizon_subset_distortedExtremalKerrPolarDomain4 (isNorth : Bool)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) {z : Vec4} (hz : z 1 = 0) :
    z ∈ distortedExtremalKerrPolarDomain4 isNorth a₀ N q := by
  show 0 < dekBs a₀ N q (z 1) (stereoY isNorth (z 2) (z 3))
  rw [hz]; unfold dekBs
  have ha2 : 0 < a₀ ^ 2 := sq_pos_of_pos ha₀
  nlinarith [sq_nonneg (stereoY isNorth (z 2) (z 3))]

private lemma det_jacobianMat4_cylToStereo4 (isNorth : Bool) {x : Vec4} (hx : |x 2| < 1) :
    (jacobianMat4 (cylToStereo4 isNorth) x).det =
      -poleSign isNorth / (1 + poleSign isNorth * x 2) ^ 2 := by
  set ε := poleSign isNorth
  have hlt := abs_lt.mp hx
  have h1my_pos : 0 < 1 - ε * x 2 := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have h1py_pos : 0 < 1 + ε * x 2 := by
    dsimp [ε, poleSign]; cases isNorth <;> simp <;> linarith
  have hq_pos : 0 < (1 - ε * x 2) / (1 + ε * x 2) := div_pos h1my_pos h1py_pos
  have hρ_ne : Real.sqrt ((1 - ε * x 2) / (1 + ε * x 2)) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr hq_pos)
  have h1py_ne : 1 + ε * x 2 ≠ 0 := ne_of_gt h1py_pos
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  rw [jacobianMat4_cylToStereo4 isNorth hx, det_block2_2_mat4]
  dsimp only [ε] at h1py_ne hρ_ne ⊢
  apply sub_eq_zero.mp
  field_simp [h1py_ne, hρ_ne]
  linear_combination -poleSign isNorth * hcs

private lemma cylToStereo4_right_inv_of_ne_zeroX (isNorth : Bool) {z : Vec4} (hz2 : z 2 ≠ 0) :
    let x := stereoToCylX4 isNorth z + (if 0 < z 2 then (0 : ℝ) else Real.pi) • basisVec4 3
    |x 2| < 1 ∧ cylToStereo4 isNorth x = z := by
  dsimp only
  set X := z 2
  set Y := z 3
  set ε := poleSign isNorth
  let x := stereoToCylX4 isNorth z + (if 0 < X then (0 : ℝ) else Real.pi) • basisVec4 3
  have hXY_pos : 0 < X ^ 2 + Y ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hz2) (by linarith [sq_nonneg Y])
  have hx0 : x 0 = z 0 := by dsimp [x]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hx1 : x 1 = z 1 := by dsimp [x]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hx2 : x 2 = stereoY isNorth X Y := by
    dsimp [x, X, Y]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hx2_abs : |x 2| < 1 := by
    rw [hx2]; exact abs_stereoY_lt_one_of_ne (ne_of_gt hXY_pos) isNorth
  refine ⟨hx2_abs, ?_⟩
  have hp_ne : 1 + (X ^ 2 + Y ^ 2) ≠ 0 := one_add_sq_add_sq_ne_zero X Y
  have hε2 : ε ^ 2 = 1 := poleSign_sq isNorth
  have h1py : 1 + ε * stereoY isNorth X Y = 2 / (1 + (X ^ 2 + Y ^ 2)) := by
    unfold stereoY; change 1 + ε * (ε * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))) = _
    apply sub_eq_zero.mp; field_simp [hp_ne]
    linear_combination (1 - (X ^ 2 + Y ^ 2)) * hε2
  have h1my : 1 - ε * stereoY isNorth X Y = 2 * (X ^ 2 + Y ^ 2) / (1 + (X ^ 2 + Y ^ 2)) := by
    unfold stereoY; change 1 - ε * (ε * (1 - (X ^ 2 + Y ^ 2)) / (1 + (X ^ 2 + Y ^ 2))) = _
    apply sub_eq_zero.mp; field_simp [hp_ne]
    linear_combination -(1 - (X ^ 2 + Y ^ 2)) * hε2
  have hquot : (1 - poleSign isNorth * x 2) / (1 + poleSign isNorth * x 2) = X ^ 2 + Y ^ 2 := by
    change (1 - ε * x 2) / (1 + ε * x 2) = X ^ 2 + Y ^ 2
    rw [hx2, h1my, h1py]; field_simp [hp_ne]
  set ρ := Real.sqrt (X ^ 2 + Y ^ 2)
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hXY_pos
  have hρ_ne : ρ ≠ 0 := ne_of_gt hρ_pos
  have h1div_sq : 1 + (Y / X) ^ 2 = (X ^ 2 + Y ^ 2) / X ^ 2 := by
    field_simp [hz2]
  have hsqrt_div : Real.sqrt (1 + (Y / X) ^ 2) = ρ / |X| := by
    rw [h1div_sq, Real.sqrt_div (le_of_lt hXY_pos), Real.sqrt_sq_eq_abs]
  have hx3 : x 3 = Real.arctan (Y / X) + (if 0 < X then (0 : ℝ) else Real.pi) := by
    dsimp [x, X, Y]; split_ifs <;> simp [stereoToCylX4, basisVec4_apply]
  have hX_abs_ne : |X| ≠ 0 := abs_ne_zero.mpr hz2
  have hcos_atan : Real.cos (Real.arctan (Y / X)) = |X| / ρ := by
    rw [Real.cos_arctan, hsqrt_div]; field_simp [hρ_ne, hX_abs_ne]
  have hsin_atan : Real.sin (Real.arctan (Y / X)) = Y * |X| / (X * ρ) := by
    rw [Real.sin_arctan, hsqrt_div]; field_simp [hz2, hρ_ne, hX_abs_ne]
  have hrcos : ρ * Real.cos (x 3) = X ∧ ρ * Real.sin (x 3) = Y := by
    rw [hx3]
    split_ifs with hpos
    · rw [add_zero, hcos_atan, hsin_atan, abs_of_pos hpos]
      exact ⟨by field_simp [hρ_ne], by field_simp [hz2, hρ_ne]⟩
    · have hneg : X < 0 := lt_of_le_of_ne (not_lt.mp hpos) hz2
      rw [Real.cos_add_pi, Real.sin_add_pi, hcos_atan, hsin_atan, abs_of_neg hneg]
      exact ⟨by field_simp [hρ_ne], by field_simp [hz2, hρ_ne]⟩
  change cylToStereo4 isNorth x = z
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      cylToStereo4, hquot, hx0, hx1, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact hrcos.1
  · exact hrcos.2

private lemma exists_off_pole_horizon_image {U₁ : Set Vec4} (hU₁_open : IsOpen U₁)
    {z₀ : Vec4} (hz₀_mem : z₀ ∈ U₁) (hz₀_hor : z₀ 1 = 0)
    {ψ : Vec4 → Vec4} (hψ_diff : ∀ z ∈ U₁, DifferentiableAt ℝ ψ z)
    (hψ_det : ∀ z ∈ U₁, (jacobianMat4 ψ z).det ≠ 0) :
    ∃ z₁ ∈ U₁, z₁ 1 = 0 ∧ z₁ 2 ≠ 0 ∧ (((ψ z₁) 2) ^ 2 + ((ψ z₁) 3) ^ 2 ≠ 0) := by
  obtain ⟨ε₀, hε₀_pos, hball₀⟩ := Metric.isOpen_iff.mp hU₁_open z₀ hz₀_mem
  let zs : Vec4 := if z₀ 2 = 0 then z₀ + (ε₀ / 2) • basisVec4 2 else z₀
  have hzs_hor : zs 1 = 0 := by
    dsimp only [zs]; split_ifs <;> simp [hz₀_hor, basisVec4_apply]
  have hzs_2_ne : zs 2 ≠ 0 := by
    dsimp only [zs]; split_ifs with h0
    · simp [h0, basisVec4_apply]; linarith
    · exact h0
  have hzs_mem : zs ∈ U₁ := by
    dsimp only [zs]; split_ifs with h0
    · apply hball₀
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hnb : ‖basisVec4 2‖ = 1 := by simp [basisVec4, PiLp.norm_single]
      rw [hnb, mul_one, abs_of_pos (half_pos hε₀_pos)]
      exact half_lt_self hε₀_pos
    · exact hz₀_mem
  obtain ⟨δ_raw, hδ_raw_pos, hball_s⟩ := Metric.isOpen_iff.mp hU₁_open zs hzs_mem
  let δs : ℝ := min δ_raw (|zs 2| / 2)
  have hδs_pos : 0 < δs := lt_min hδ_raw_pos (half_pos (abs_pos.mpr hzs_2_ne))
  have hBs_sub : Metric.ball zs δs ⊆ U₁ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball_s
  have hBs_z2 : ∀ z ∈ Metric.ball zs δs, z 2 ≠ 0 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hle : |(z - zs) 2| ≤ ‖z - zs‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z - zs) 2
    have hlt : |z 2 - zs 2| < |zs 2| / 2 :=
      lt_of_le_of_lt hle (lt_of_lt_of_le hz (min_le_right _ _))
    intro hz2; rw [hz2, zero_sub, abs_neg] at hlt; linarith [abs_pos.mpr hzs_2_ne]
  by_contra hnone
  push Not at hnone
  have hzero_on : ∀ a : Fin 4, (a = 0 ∨ a = 2 ∨ a = 3) →
      jacobianMat4 ψ zs 2 a = 0 ∧ jacobianMat4 ψ zs 3 a = 0 := by
    intro a ha
    have hmem_t : ∀ t : ℝ, |t| < δs → zs + t • basisVec4 a ∈ Metric.ball zs δs := by
      intro t ht
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have hnb : ‖basisVec4 a‖ = 1 := by simp [basisVec4, PiLp.norm_single]
      rwa [hnb, mul_one]
    have hhor_t : ∀ t : ℝ, (zs + t • basisVec4 a) 1 = 0 := by
      intro t
      rcases ha with rfl | rfl | rfl <;> simp [hzs_hor, basisVec4_apply]
    have hval_t : ∀ i : Fin 4, (i = 2 ∨ i = 3) →
        ∀ t : ℝ, |t| < δs → (ψ (zs + t • basisVec4 a)) i = 0 := by
      intro i hi t ht
      have hball_t := hmem_t t ht
      have hsq0 := hnone (zs + t • basisVec4 a) (hBs_sub hball_t) (hhor_t t)
        (hBs_z2 _ hball_t)
      rcases hi with rfl | rfl
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((ψ (zs + t • basisVec4 a)) 3)])
      · exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ((ψ (zs + t • basisVec4 a)) 2)])
    refine ⟨?_, ?_⟩
    · refine pderiv4_eq_of_hasDerivAt ((coordCLM4 2).differentiableAt.comp zs (hψ_diff zs hzs_mem))
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδs_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hval_t 2 (Or.inl rfl) t ht
    · refine pderiv4_eq_of_hasDerivAt ((coordCLM4 3).differentiableAt.comp zs (hψ_diff zs hzs_mem))
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδs_pos] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact hval_t 3 (Or.inr rfl) t ht
  have h0 := hzero_on 0 (Or.inl rfl)
  have h2 := hzero_on 2 (Or.inr (Or.inl rfl))
  have h3 := hzero_on 3 (Or.inr (Or.inr rfl))
  have hdet0 : (jacobianMat4 ψ zs).det = 0 := by
    rw [Matrix.det_succ_column_zero]
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove,
      h0.1, h0.2, h2.1, h2.2, h3.1, h3.2]
  exact hψ_det zs hzs_mem hdet0

/-- **Two-chart `S²` polar-chart unmarked general (unoriented) local `C²` non-isometry**:
Across both North (`true`) and South (`false`) stereographic polar charts `b₁, b₂ : Bool` and around
**every** horizon point `z₀ ∈ U₁` with `z₀ 1 = 0` (including the North pole `(v₀, 0, 0, 0)` and
South pole `(v₀, 0, 0, 0)`), no unmarked local `C^k` (`(2 : ℕ∞) ≤ k`, including `C²`, `C³`, and
`C^∞`) diffeomorphism-isometry exists between `distortedExtremalKerrPolarMetric4 b₁ a₀ N q` and
`distortedExtremalKerrPolarMetric4 b₂ a₀ N q'` whenever `(∃ n ∈ Icc 2 N, q n ≠ q' n)` and
`(∃ n ∈ Icc 2 N, q n ≠ (-1)^n * q' n)`. -/
theorem distortedExtremalKerrPolarMetric4_not_unmarked_isometric
    (b₁ b₂ : Bool) {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    (hne_flip : ∃ n ∈ Finset.Icc 2 N, q n ≠ (-1 : ℝ) ^ n * q' n)
    {z₀ : Vec4} (hz₀_hor : z₀ 1 = 0)
    {U₁ U₂ : Set Vec4} (hz₀_mem : z₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrPolarDomain4 b₁ a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrPolarDomain4 b₂ a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalIsometry4 k
        (distortedExtremalKerrPolarMetric4 b₁ a₀ N q)
        (distortedExtremalKerrPolarMetric4 b₂ a₀ N q') U₁ U₂ ψ := by
  intro hψ
  have hψ_diff : ∀ z ∈ U₁, DifferentiableAt ℝ ψ z := fun z hz =>
    ((hψ.contDiff.of_le (le_trans (by decide : (1 : WithTop ℕ∞) ≤ 2)
      (WithTop.coe_le_coe.mpr hk))).contDiffAt
      (hψ.isOpen_src.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨z₁, hz₁_mem, hz₁_hor, hz₁_2_ne, hψz₁_ne⟩ :=
    exists_off_pole_horizon_image hψ.isOpen_src hz₀_mem hz₀_hor hψ_diff hψ.jacobian_det_ne_zero
  let x₁ : Vec4 :=
    stereoToCylX4 b₁ z₁ + (if 0 < z₁ 2 then (0 : ℝ) else Real.pi) • basisVec4 3
  obtain ⟨hx₁_abs, hcyl_x₁⟩ := cylToStereo4_right_inv_of_ne_zeroX b₁ hz₁_2_ne
  have hx₁_hor : x₁ ∈ nhekHorizon4 :=
    ⟨by dsimp [x₁]; split_ifs <;> simp [stereoToCylX4, hz₁_hor, basisVec4_apply], hx₁_abs⟩
  have hx₁_dom : x₁ ∈ distortedExtremalKerrDomain4 a₀ N q :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx₁_hor
  -- Choose target stereographic-to-cylindrical chart (`X ≠ 0` or `Y ≠ 0`) around `ψ z₁`:
  have hψz₁_cases : (ψ z₁) 2 ≠ 0 ∨ (ψ z₁) 3 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hψz₁_ne; rw [hboth.1, hboth.2]; norm_num
  have hpull_polar_to_cyl :
      ∃ (Φ_dst : Vec4 → Vec4) (W_dst : Set Vec4),
        IsOpen W_dst ∧ ψ z₁ ∈ W_dst ∧ W_dst ⊆ U₂ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_dst W_dst ∧
        MapsTo Φ_dst W_dst (distortedExtremalKerrDomain4 a₀ N q') ∧
        (∀ w ∈ W_dst, (jacobianMat4 Φ_dst w).det ≠ 0) ∧
        (∀ w ∈ W_dst,
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') w =
            distortedExtremalKerrPolarMetric4 b₂ a₀ N q' w) := by
    rcases hψz₁_cases with hw2 | hw3
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 2 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 2).continuous)
      refine ⟨stereoToCylX4 b₂, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw2⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylX4 b₂).mono Set.inter_subset_right,
        fun w ⟨hwU, hw2'⟩ => ?_, fun w ⟨_, hw2'⟩ => ?_, fun w ⟨hwU, hw2'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw2') (by linarith [sq_nonneg (w 3)]))
        refine ⟨by simpa [stereoToCylX4] using abs_stereoY_lt_one_of_ne hXY b₂, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylX4] using hB
      · rw [det_jacobianMat4_stereoToCylX4 b₂ hw2']
        exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero b₂))
          (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero (w 2) (w 3)))
      · have hpb := pullback_stereoToCylX4_eq b₂ (distortedExtremalKerrPolarData4 a₀ N q') hw2'
        rw [show distortedExtremalKerrPolarMetric4 b₂ a₀ N q' w =
          stereoSym2OfPolarData4 b₂ (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylX4 b₂ w) 1) ((stereoToCylX4 b₂ w) 2) := by
          simpa [stereoToCylX4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 3 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 3).continuous)
      refine ⟨stereoToCylY4 b₂, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw3⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylY4 b₂).mono Set.inter_subset_right,
        fun w ⟨hwU, hw3'⟩ => ?_, fun w ⟨_, hw3'⟩ => ?_, fun w ⟨hwU, hw3'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw3') (by linarith [sq_nonneg (w 2)]))
        refine ⟨by simpa [stereoToCylY4] using abs_stereoY_lt_one_of_ne hXY b₂, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylY4] using hB
      · rw [det_jacobianMat4_stereoToCylY4 b₂ hw3']
        exact div_ne_zero (mul_ne_zero (by norm_num) (poleSign_ne_zero b₂))
          (pow_ne_zero 2 (one_add_sq_add_sq_ne_zero (w 2) (w 3)))
      · have hpb := pullback_stereoToCylY4_eq b₂ (distortedExtremalKerrPolarData4 a₀ N q') hw3'
        rw [show distortedExtremalKerrPolarMetric4 b₂ a₀ N q' w =
          stereoSym2OfPolarData4 b₂ (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b₂ (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylY4 b₂ w) 1) ((stereoToCylY4 b₂ w) 2) := by
          simpa [stereoToCylY4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
  obtain ⟨Φ_dst, W_dst, hW_dst_open, hψz₁_W, _, hΦ_cd, hΦ_maps, hΦ_det, hΦ_pb⟩ :=
    hpull_polar_to_cyl
  let U₁' : Set Vec4 := U₁ ∩ ψ ⁻¹' W_dst
  have hU₁'_open : IsOpen U₁' :=
    hψ.contDiff.continuousOn.isOpen_inter_preimage hψ.isOpen_src hW_dst_open
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hcyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) (cylToStereo4 b₁) (distortedExtremalKerrDomain4 a₀ N q) :=
    (contDiffOn_cylToStereo4 b₁).mono fun _ hu => hu.1
  let W_src : Set Vec4 := distortedExtremalKerrDomain4 a₀ N q ∩ (cylToStereo4 b₁) ⁻¹' U₁'
  have hW_src_open : IsOpen W_src :=
    hcyl_cd.continuousOn.isOpen_inter_preimage hvac₁.isOpen_domain hU₁'_open
  have hx₁_W_src : x₁ ∈ W_src :=
    ⟨hx₁_dom, by show cylToStereo4 b₁ x₁ ∈ U₁ ∩ ψ ⁻¹' W_dst; rw [hcyl_x₁]; exact ⟨hz₁_mem, hψz₁_W⟩⟩
  let Ψ : Vec4 → Vec4 := Φ_dst ∘ ψ ∘ cylToStereo4 b₁
  refine distortedExtremalKerr_not_unmarked_isometric hk ha₀ hN hne hne_flip hx₁_hor hx₁_W_src
    Set.inter_subset_left (Subset.refl _) Ψ ?_
  have hmaps_cyl : MapsTo (cylToStereo4 b₁) W_src U₁ := fun u hu => hu.2.1
  have hmaps_ψ : MapsTo (ψ ∘ cylToStereo4 b₁) W_src W_dst := fun u hu => hu.2.2
  have hΨ_cd : ContDiffOn ℝ k Ψ W_src :=
    ((hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (hψ.contDiff.mono Set.inter_subset_left) (fun _ hz => hz.2)).comp
      ((hcyl_cd.mono Set.inter_subset_left).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun _ hu => hu.2)
  refine
    { isOpen_src := hW_src_open
      isOpen_dst := (satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q').isOpen_domain
      contDiff := hΨ_cd
      mapsTo := fun u hu => hΦ_maps (hmaps_ψ hu)
      jacobian_det_ne_zero := fun u hu => ?_
      pullback_metric := fun u hu => ?_ }
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b₁) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b₁ u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b₁ u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change (jacobianMat4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b₁)) u).det ≠ 0
    rw [jacobianMat4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b₁) hd_Φ (hd_ψ.comp u hd_cyl),
      jacobianMat4_comp hd_ψ hd_cyl, Matrix.det_mul, Matrix.det_mul]
    refine mul_ne_zero (hΦ_det _ (hmaps_ψ hu))
      (mul_ne_zero (hψ.jacobian_det_ne_zero _ (hmaps_cyl hu)) ?_)
    rw [det_jacobianMat4_cylToStereo4 b₁ hu.1.1]
    have hlt := abs_lt.mp hu.1.1
    have h1py_pos : 0 < 1 + poleSign b₁ * u 2 := by
      dsimp [poleSign]; cases b₁ <;> simp <;> linarith
    exact div_ne_zero (neg_ne_zero.mpr (poleSign_ne_zero b₁))
      (pow_ne_zero 2 (ne_of_gt h1py_pos))
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b₁) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b₁ u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b₁ u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change pullbackSym2_4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b₁)) _ u = _
    rw [pullbackSym2_4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b₁) hd_Φ (hd_ψ.comp u hd_cyl),
      pullbackSym2_4_comp hd_ψ hd_cyl]
    have hinner : pullbackSym2_4 ψ
        (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q')) (cylToStereo4 b₁ u) =
        distortedExtremalKerrPolarMetric4 b₁ a₀ N q (cylToStereo4 b₁ u) := by
      rw [show pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
          (cylToStereo4 b₁ u) =
        (jacobianMat4 ψ (cylToStereo4 b₁ u)).transpose *
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') (ψ (cylToStereo4 b₁ u)) *
          jacobianMat4 ψ (cylToStereo4 b₁ u) from rfl,
        hΦ_pb (ψ (cylToStereo4 b₁ u)) (hmaps_ψ hu)]
      exact hψ.pullback_metric _ (hmaps_cyl hu)
    change (jacobianMat4 (cylToStereo4 b₁) u).transpose *
      (pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
        (cylToStereo4 b₁ u)) *
      jacobianMat4 (cylToStereo4 b₁) u = _
    rw [hinner]
    change pullbackSym2_4 (cylToStereo4 b₁)
      (distortedExtremalKerrPolarMetric4 b₁ a₀ N q) u = _
    rw [distortedExtremalKerrPolarMetric4,
      pullback_cylToStereo4_eq b₁ (distortedExtremalKerrPolarData4 a₀ N q) hu.1.1]
    have hB : dekBs a₀ N q (u 1) (u 2) ≠ 0 := by
      rw [dekBs_eq_distortedExtremalKerrB]; exact ne_of_gt hu.1.2
    exact cylSym2_distortedExtremalKerrPolarData4_eq hB

/-- **Same-chart `S²` polar-chart unmarked orientation-preserving local `C²` non-isometry**:
On either stereographic chart `b : Bool` (including around the North or South pole `(v₀, 0, 0, 0)`),
no unmarked orientation-preserving local `C^k` (`(2 : ℕ∞) ≤ k`, `det(Dψ) > 0`)
diffeomorphism-isometry exists between distinct multipole sequences `q ≠ q'` on `Icc 2 N`
(separating even odd-multipole reflection twins `q' = parityFlipMultipoles q`). -/
theorem distortedExtremalKerrPolarMetric4_not_oriented_unmarked_isometric
    (b : Bool) {k : ℕ∞} (hk : (2 : ℕ∞) ≤ k)
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) {q q' : ℕ → ℝ}
    (hne : ∃ n ∈ Finset.Icc 2 N, q n ≠ q' n)
    {z₀ : Vec4} (hz₀_hor : z₀ 1 = 0)
    {U₁ U₂ : Set Vec4} (hz₀_mem : z₀ ∈ U₁)
    (hU₁ : U₁ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q)
    (hU₂ : U₂ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q')
    (ψ : Vec4 → Vec4) :
    ¬ IsLocalOrientedIsometry4 k
        (distortedExtremalKerrPolarMetric4 b a₀ N q)
        (distortedExtremalKerrPolarMetric4 b a₀ N q') U₁ U₂ ψ := by
  intro hψ
  have hψ_diff : ∀ z ∈ U₁, DifferentiableAt ℝ ψ z := fun z hz =>
    ((hψ.contDiff.of_le (le_trans (by decide : (1 : WithTop ℕ∞) ≤ 2)
      (WithTop.coe_le_coe.mpr hk))).contDiffAt
      (hψ.isOpen_src.mem_nhds hz)).differentiableAt one_ne_zero
  obtain ⟨z₁, hz₁_mem, hz₁_hor, hz₁_2_ne, hψz₁_ne⟩ :=
    exists_off_pole_horizon_image hψ.isOpen_src hz₀_mem hz₀_hor hψ_diff
      (fun z hz => ne_of_gt (hψ.jacobian_det_pos z hz))
  let x₁ : Vec4 :=
    stereoToCylX4 b z₁ + (if 0 < z₁ 2 then (0 : ℝ) else Real.pi) • basisVec4 3
  obtain ⟨hx₁_abs, hcyl_x₁⟩ := cylToStereo4_right_inv_of_ne_zeroX b hz₁_2_ne
  have hx₁_hor : x₁ ∈ nhekHorizon4 :=
    ⟨by dsimp [x₁]; split_ifs <;> simp [stereoToCylX4, hz₁_hor, basisVec4_apply], hx₁_abs⟩
  have hx₁_dom : x₁ ∈ distortedExtremalKerrDomain4 a₀ N q :=
    nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx₁_hor
  have hψz₁_cases : (ψ z₁) 2 ≠ 0 ∨ (ψ z₁) 3 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hψz₁_ne; rw [hboth.1, hboth.2]; norm_num
  have hpull_polar_to_cyl :
      ∃ (Φ_dst : Vec4 → Vec4) (W_dst : Set Vec4),
        IsOpen W_dst ∧ ψ z₁ ∈ W_dst ∧ W_dst ⊆ U₂ ∧
        ContDiffOn ℝ (⊤ : ℕ∞) Φ_dst W_dst ∧
        MapsTo Φ_dst W_dst (distortedExtremalKerrDomain4 a₀ N q') ∧
        (∀ w ∈ W_dst, 0 < (-poleSign b) * (jacobianMat4 Φ_dst w).det) ∧
        (∀ w ∈ W_dst,
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') w =
            distortedExtremalKerrPolarMetric4 b a₀ N q' w) := by
    rcases hψz₁_cases with hw2 | hw3
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 2 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 2).continuous)
      refine ⟨stereoToCylX4 b, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw2⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylX4 b).mono Set.inter_subset_right,
        fun w ⟨hwU, hw2'⟩ => ?_, fun w ⟨_, hw2'⟩ => ?_, fun w ⟨hwU, hw2'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw2') (by linarith [sq_nonneg (w 3)]))
        refine ⟨by simpa [stereoToCylX4] using abs_stereoY_lt_one_of_ne hXY b, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylX4] using hB
      · rw [det_jacobianMat4_stereoToCylX4 b hw2']
        have hnum : (-poleSign b) * (-4 * poleSign b) = 4 := by
          have hsq := poleSign_sq b; linear_combination 4 * hsq
        rw [mul_div_assoc', hnum]
        exact div_pos (by norm_num) (pow_pos (one_add_sq_add_sq_pos (w 2) (w 3)) 2)
      · have hpb := pullback_stereoToCylX4_eq b (distortedExtremalKerrPolarData4 a₀ N q') hw2'
        rw [show distortedExtremalKerrPolarMetric4 b a₀ N q' w =
          stereoSym2OfPolarData4 b (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylX4 b w) 1) ((stereoToCylX4 b w) 2) := by
          simpa [stereoToCylX4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
    · let W_dst : Set Vec4 := U₂ ∩ {w : Vec4 | w 3 ≠ 0}
      have hW_open : IsOpen W_dst :=
        hψ.isOpen_dst.inter (isOpen_ne.preimage (coordCLM4 3).continuous)
      refine ⟨stereoToCylY4 b, W_dst, hW_open, ⟨hψ.mapsTo hz₁_mem, hw3⟩,
        Set.inter_subset_left,
        (contDiffOn_stereoToCylY4 b).mono Set.inter_subset_right,
        fun w ⟨hwU, hw3'⟩ => ?_, fun w ⟨_, hw3'⟩ => ?_, fun w ⟨hwU, hw3'⟩ => ?_⟩
      · have hXY : (w 2) ^ 2 + (w 3) ^ 2 ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hw3') (by linarith [sq_nonneg (w 2)]))
        refine ⟨by simpa [stereoToCylY4] using abs_stereoY_lt_one_of_ne hXY b, ?_⟩
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        rw [dekBs_eq_distortedExtremalKerrB] at hB
        simpa [stereoToCylY4] using hB
      · rw [det_jacobianMat4_stereoToCylY4 b hw3']
        have hnum : (-poleSign b) * (-4 * poleSign b) = 4 := by
          have hsq := poleSign_sq b; linear_combination 4 * hsq
        rw [mul_div_assoc', hnum]
        exact div_pos (by norm_num) (pow_pos (one_add_sq_add_sq_pos (w 2) (w 3)) 2)
      · have hpb := pullback_stereoToCylY4_eq b (distortedExtremalKerrPolarData4 a₀ N q') hw3'
        rw [show distortedExtremalKerrPolarMetric4 b a₀ N q' w =
          stereoSym2OfPolarData4 b (distortedExtremalKerrPolarData4 a₀ N q') w from rfl, ← hpb]
        have hB : 0 < dekBs a₀ N q' (w 1) (stereoY b (w 2) (w 3)) := hU₂ hwU
        have hmem_B : 0 < dekBs a₀ N q' ((stereoToCylY4 b w) 1) ((stereoToCylY4 b w) 2) := by
          simpa [stereoToCylY4] using hB
        unfold pullbackSym2_4
        rw [cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt hmem_B)]
  obtain ⟨Φ_dst, W_dst, hW_dst_open, hψz₁_W, _, hΦ_cd, hΦ_maps, hΦ_det_sign, hΦ_pb⟩ :=
    hpull_polar_to_cyl
  let U₁' : Set Vec4 := U₁ ∩ ψ ⁻¹' W_dst
  have hU₁'_open : IsOpen U₁' :=
    hψ.contDiff.continuousOn.isOpen_inter_preimage hψ.isOpen_src hW_dst_open
  have hvac₁ := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  have hcyl_cd : ContDiffOn ℝ (⊤ : ℕ∞) (cylToStereo4 b) (distortedExtremalKerrDomain4 a₀ N q) :=
    (contDiffOn_cylToStereo4 b).mono fun _ hu => hu.1
  let W_src : Set Vec4 := distortedExtremalKerrDomain4 a₀ N q ∩ (cylToStereo4 b) ⁻¹' U₁'
  have hW_src_open : IsOpen W_src :=
    hcyl_cd.continuousOn.isOpen_inter_preimage hvac₁.isOpen_domain hU₁'_open
  have hx₁_W_src : x₁ ∈ W_src :=
    ⟨hx₁_dom, by show cylToStereo4 b x₁ ∈ U₁ ∩ ψ ⁻¹' W_dst; rw [hcyl_x₁]; exact ⟨hz₁_mem, hψz₁_W⟩⟩
  let Ψ : Vec4 → Vec4 := Φ_dst ∘ ψ ∘ cylToStereo4 b
  refine distortedExtremalKerr_not_oriented_unmarked_isometric hk ha₀ hN hne hx₁_hor hx₁_W_src
    Set.inter_subset_left (Subset.refl _) Ψ ?_
  have hmaps_cyl : MapsTo (cylToStereo4 b) W_src U₁ := fun u hu => hu.2.1
  have hmaps_ψ : MapsTo (ψ ∘ cylToStereo4 b) W_src W_dst := fun u hu => hu.2.2
  have hΨ_cd : ContDiffOn ℝ k Ψ W_src :=
    ((hΦ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).comp
      (hψ.contDiff.mono Set.inter_subset_left) (fun _ hz => hz.2)).comp
      ((hcyl_cd.mono Set.inter_subset_left).of_le (WithTop.coe_le_coe.mpr le_top))
      (fun _ hu => hu.2)
  refine
    { isOpen_src := hW_src_open
      isOpen_dst := (satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q').isOpen_domain
      contDiff := hΨ_cd
      mapsTo := fun u hu => hΦ_maps (hmaps_ψ hu)
      jacobian_det_pos := fun u hu => ?_
      pullback_metric := fun u hu => ?_ }
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change 0 < (jacobianMat4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b)) u).det
    rw [jacobianMat4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b) hd_Φ (hd_ψ.comp u hd_cyl),
      jacobianMat4_comp hd_ψ hd_cyl, Matrix.det_mul, Matrix.det_mul,
      det_jacobianMat4_cylToStereo4 b hu.1.1]
    have hlt := abs_lt.mp hu.1.1
    have h1py_pos : 0 < 1 + poleSign b * u 2 := by
      dsimp [poleSign]; cases b <;> simp <;> linarith
    have hp1 : 0 < (-poleSign b) * (jacobianMat4 Φ_dst (ψ (cylToStereo4 b u))).det :=
      hΦ_det_sign _ (hmaps_ψ hu)
    have hp2 : 0 < (jacobianMat4 ψ (cylToStereo4 b u)).det :=
      hψ.jacobian_det_pos _ (hmaps_cyl hu)
    have hp3 : 0 < (1 : ℝ) / (1 + poleSign b * u 2) ^ 2 :=
      div_pos (by norm_num) (pow_pos h1py_pos 2)
    have hrew : (jacobianMat4 Φ_dst ((ψ ∘ cylToStereo4 b) u)).det *
        ((jacobianMat4 ψ (cylToStereo4 b u)).det *
          (-poleSign b / (1 + poleSign b * u 2) ^ 2)) =
        ((-poleSign b) * (jacobianMat4 Φ_dst (ψ (cylToStereo4 b u))).det) *
        (jacobianMat4 ψ (cylToStereo4 b u)).det *
        ((1 : ℝ) / (1 + poleSign b * u 2) ^ 2) := by
      dsimp only [Function.comp_apply]; ring
    rw [hrew]
    exact mul_pos (mul_pos hp1 hp2) hp3
  · have hd_cyl : DifferentiableAt ℝ (cylToStereo4 b) u :=
      (hcyl_cd.contDiffAt (hvac₁.isOpen_domain.mem_nhds hu.1)).differentiableAt (by simp)
    have hd_ψ : DifferentiableAt ℝ ψ (cylToStereo4 b u) := hψ_diff _ (hmaps_cyl hu)
    have hd_Φ : DifferentiableAt ℝ Φ_dst (ψ (cylToStereo4 b u)) :=
      (hΦ_cd.contDiffAt (hW_dst_open.mem_nhds (hmaps_ψ hu))).differentiableAt (by simp)
    change pullbackSym2_4 (Φ_dst ∘ (ψ ∘ cylToStereo4 b)) _ u = _
    rw [pullbackSym2_4_comp (Φ₂ := Φ_dst) (Φ₁ := ψ ∘ cylToStereo4 b) hd_Φ (hd_ψ.comp u hd_cyl),
      pullbackSym2_4_comp hd_ψ hd_cyl]
    have hinner : pullbackSym2_4 ψ
        (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q')) (cylToStereo4 b u) =
        distortedExtremalKerrPolarMetric4 b a₀ N q (cylToStereo4 b u) := by
      rw [show pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
          (cylToStereo4 b u) =
        (jacobianMat4 ψ (cylToStereo4 b u)).transpose *
          pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q') (ψ (cylToStereo4 b u)) *
          jacobianMat4 ψ (cylToStereo4 b u) from rfl,
        hΦ_pb (ψ (cylToStereo4 b u)) (hmaps_ψ hu)]
      exact hψ.pullback_metric _ (hmaps_cyl hu)
    change (jacobianMat4 (cylToStereo4 b) u).transpose *
      (pullbackSym2_4 ψ (pullbackSym2_4 Φ_dst (distortedExtremalKerrMetric4 a₀ N q'))
        (cylToStereo4 b u)) *
      jacobianMat4 (cylToStereo4 b) u = _
    rw [hinner]
    change pullbackSym2_4 (cylToStereo4 b)
      (distortedExtremalKerrPolarMetric4 b a₀ N q) u = _
    rw [distortedExtremalKerrPolarMetric4,
      pullback_cylToStereo4_eq b (distortedExtremalKerrPolarData4 a₀ N q) hu.1.1]
    have hB : dekBs a₀ N q (u 1) (u 2) ≠ 0 := by
      rw [dekBs_eq_distortedExtremalKerrB]; exact ne_of_gt hu.1.2
    exact cylSym2_distortedExtremalKerrPolarData4_eq hB

/-! ### 3. Arbitrary-`C^k` `iteratedFDeriv` Horizon-Jet Indistinguishability Across `S²` -/

/-- Exact undistorted extremal Kerr metric (`q = 0`) on the North (`isNorth = true`) and South
(`isNorth = false`) stereographic `S²` polar charts `(v, r, X, Y)`. -/
def extremalKerrPolarMetric4 (isNorth : Bool) (a₀ : ℝ) : Sym2Field4 :=
  distortedExtremalKerrPolarMetric4 isNorth a₀ 2 (fun _ => 0)

/-- Maximal open two-sided stereographic polar domain for undistorted extremal Kerr (`q = 0`). -/
def extremalKerrPolarDomain4 (isNorth : Bool) (a₀ : ℝ) : Set Vec4 :=
  distortedExtremalKerrPolarDomain4 isNorth a₀ 2 (fun _ => 0)

private def scaleCoordCLM4 (μ : Fin 4) : ℝ →L[ℝ] (Vec4 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (coordCLM4 μ)

private lemma pderiv4_coord1_pow (m : ℕ) (w : Vec4) (μ : Fin 4) :
    pderiv4 μ (fun u : Vec4 => (u 1) ^ (m + 1)) w =
      if μ = 1 then ((m + 1 : ℝ) * (w 1) ^ m) else 0 := by
  refine pderiv4_eq_of_hasDerivAt ((differentiableAt_coord4 1 w).pow (m + 1)) ?_
  have hsh : (fun t : ℝ => ((w + t • basisVec4 μ) 1) ^ (m + 1)) =
      fun t : ℝ => (w 1 + t * (if μ = 1 then 1 else 0)) ^ (m + 1) := by
    ext t; fin_cases μ <;> simp [basisVec4_apply]
  rw [hsh]
  split_ifs with hμ
  · have hlin : HasDerivAt (fun t : ℝ => w 1 + t * 1) 1 0 :=
      (((hasDerivAt_id (0 : ℝ)).mul_const (1 : ℝ)).const_add (w 1)).congr_deriv (by ring)
    exact (hlin.pow (m + 1)).congr_deriv (by simp)
  · simp only [mul_zero, add_zero]
    exact hasDerivAt_const (0 : ℝ) ((w 1) ^ (m + 1))

private lemma iteratedFDeriv_pow_coord1_mul_eq_zero (k : ℕ) :
    ∀ {Ω : Set Vec4}, IsOpen Ω → ∀ {Rem : Vec4 → ℝ},
      ContDiffOn ℝ (⊤ : ℕ∞) Rem Ω → ∀ {F : Vec4 → ℝ},
      (∀ w ∈ Ω, F w = (w 1) ^ (k + 1) * Rem w) →
      ∀ {z : Vec4}, z ∈ Ω → z 1 = 0 → ∀ {j : ℕ}, j ≤ k →
      iteratedFDeriv ℝ j F z = 0 := by
  induction k with
  | zero =>
      intro Ω _ Rem _ F hF z hz_mem hz1 j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0; ext m; simp [hF z hz_mem, hz1]
  | succ k ih =>
      intro Ω hΩ Rem hRem F hF z hz_mem hz1 j hj
      cases j with
      | zero => ext m; simp [hF z hz_mem, hz1]
      | succ l =>
          have hl : l ≤ k := Nat.le_of_succ_le_succ hj
          let G : Fin 4 → Vec4 → ℝ := fun μ w =>
            (if μ = 1 then ((k + 2 : ℝ) * Rem w) else 0) + w 1 * pderiv4 μ Rem w
          have hG_cd : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (G μ) Ω := by
            intro μ
            have hp : ContDiffOn ℝ (⊤ : ℕ∞) (pderiv4 μ Rem) Ω :=
              contDiffOn_pderiv4_top μ hΩ hRem
            have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
                if μ = 1 then ((k + 2 : ℝ) * Rem w) else 0) Ω := by
              by_cases hμ : μ = 1
              · simp only [hμ, ↓reduceIte]; exact contDiffOn_const.mul hRem
              · simp only [hμ, ↓reduceIte]; exact contDiffOn_const
            exact h1.add ((contDiff_coord4 1).contDiffOn.mul hp)
          let H : Fin 4 → Vec4 → (Vec4 →L[ℝ] ℝ) :=
            fun μ => ⇑(scaleCoordCLM4 μ) ∘ fun w : Vec4 => (w 1) ^ (k + 1) * G μ w
          have hfderiv_eq : ∀ w ∈ Ω, fderiv ℝ F w = (H 0 + H 1 + H 2 + H 3) w := by
            intro w hw
            have hev_w : F =ᶠ[𝓝 w] fun u : Vec4 => (u 1) ^ (k + 2) * Rem u := by
              filter_upwards [hΩ.mem_nhds hw] with u hu using hF u hu
            rw [hev_w.fderiv_eq]
            have hd_pow : DifferentiableAt ℝ (fun u : Vec4 => (u 1) ^ (k + 2)) w :=
              (differentiableAt_coord4 1 w).pow (k + 2)
            have hd_rem : DifferentiableAt ℝ Rem w :=
              (hRem.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
            ext v
            rw [fderiv_apply_eq_sum_pderiv4, Fin.sum_univ_four]
            simp only [Pi.add_apply, _root_.add_apply, H, Function.comp_apply,
              scaleCoordCLM4, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
              _root_.smul_apply, coordCLM4_apply, smul_eq_mul]
            have hp : ∀ μ : Fin 4,
                pderiv4 μ (fun u : Vec4 => (u 1) ^ (k + 2) * Rem u) w =
                  (w 1) ^ (k + 1) * G μ w := by
              intro μ
              rw [pderiv4_mul hd_pow hd_rem μ, pderiv4_coord1_pow (k + 1) w μ]
              dsimp only [G]
              push_cast
              split_ifs <;> ring
            rw [hp 0, hp 1, hp 2, hp 3]
            ring
          have hterm_cd : ∀ μ : Fin 4,
              ContDiffAt ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1) ^ (k + 1) * G μ w) z := fun μ =>
            (((contDiff_coord4 1).pow (k + 1)).contDiffAt).mul
              ((hG_cd μ).contDiffAt (hΩ.mem_nhds hz_mem))
          have hH_cd : ∀ μ : Fin 4, ContDiffAt ℝ (l : ℕ∞) (H μ) z := fun μ =>
            (((scaleCoordCLM4 μ).contDiff.contDiffAt.comp z (hterm_cd μ)).of_le (by simp))
          have hH_zero : ∀ μ : Fin 4, iteratedFDeriv ℝ l (H μ) z = 0 := by
            intro μ
            dsimp only [H]
            rw [(scaleCoordCLM4 μ).iteratedFDeriv_comp_left (hterm_cd μ) (by simp),
              ih hΩ (hG_cd μ) (fun _ _ => rfl) hz_mem hz1 hl]
            ext; simp
          ext m
          rw [iteratedFDeriv_succ_apply_right]
          have hev_fd : (fun y => fderiv ℝ F y) =ᶠ[𝓝 z] H 0 + H 1 + H 2 + H 3 := by
            filter_upwards [hΩ.mem_nhds hz_mem] with w hw using hfderiv_eq w hw
          have h01 : ContDiffAt ℝ (l : ℕ∞) (H 0 + H 1) z := (hH_cd 0).add (hH_cd 1)
          have h012 : ContDiffAt ℝ (l : ℕ∞) (H 0 + H 1 + H 2) z := h01.add (hH_cd 2)
          rw [(hev_fd.iteratedFDeriv ℝ l).self_of_nhds,
            iteratedFDeriv_add_apply (f := H 0 + H 1 + H 2) (g := H 3) h012 (hH_cd 3),
            iteratedFDeriv_add_apply (f := H 0 + H 1) (g := H 2) h01 (hH_cd 2),
            iteratedFDeriv_add_apply (f := H 0) (g := H 1) (hH_cd 0) (hH_cd 1),
            hH_zero 0, hH_zero 1, hH_zero 2, hH_zero 3]
          simp

private def HasRPowFactor2D (m : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ g : ℝ → ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) ∧
    ∀ r y : ℝ, f r y = r ^ m * g r y

private lemma HasRPowFactor2D.add {m : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : HasRPowFactor2D m f₁) (h₂ : HasRPowFactor2D m f₂) :
    HasRPowFactor2D m (fun r y => f₁ r y + f₂ r y) := by
  rcases h₁ with ⟨g₁, hg₁, hf₁⟩; rcases h₂ with ⟨g₂, hg₂, hf₂⟩
  exact ⟨fun r y => g₁ r y + g₂ r y, hg₁.add hg₂, fun r y => by dsimp only; rw [hf₁, hf₂]; ring⟩

private lemma HasRPowFactor2D.sub {m : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : HasRPowFactor2D m f₁) (h₂ : HasRPowFactor2D m f₂) :
    HasRPowFactor2D m (fun r y => f₁ r y - f₂ r y) := by
  rcases h₁ with ⟨g₁, hg₁, hf₁⟩; rcases h₂ with ⟨g₂, hg₂, hf₂⟩
  exact ⟨fun r y => g₁ r y - g₂ r y, hg₁.sub hg₂, fun r y => by dsimp only; rw [hf₁, hf₂]; ring⟩

private lemma HasRPowFactor2D.neg {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) : HasRPowFactor2D m (fun r y => -f r y) := by
  rcases hf with ⟨g, hg, hf⟩
  exact ⟨fun r y => -g r y, hg.neg, fun r y => by dsimp only; rw [hf]; ring⟩

private lemma HasRPowFactor2D.mul_left {m : ℕ} {h f : ℝ → ℝ → ℝ}
    (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h p.1 p.2)) (hf : HasRPowFactor2D m f) :
    HasRPowFactor2D m (fun r y => h r y * f r y) := by
  rcases hf with ⟨g, hg, hf⟩
  exact ⟨fun r y => h r y * g r y, hh.mul hg, fun r y => by dsimp only; rw [hf]; ring⟩

private lemma HasRPowFactor2D.mul_right {m : ℕ} {f h : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) (hh : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => h p.1 p.2)) :
    HasRPowFactor2D m (fun r y => f r y * h r y) := by
  rcases hf with ⟨g, hg, hf⟩
  exact ⟨fun r y => g r y * h r y, hg.mul hh, fun r y => by dsimp only; rw [hf]; ring⟩

private lemma HasRPowFactor2D.of_hadamardQuotY {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) (y₀ : ℝ) :
    HasRPowFactor2D m (hadamardQuotY f y₀) := by
  rcases hf with ⟨g, hg_cd, hfg⟩
  refine ⟨hadamardQuotY g y₀, contDiff_hadamardQuotY hg_cd y₀, fun r y => ?_⟩
  unfold hadamardQuotY
  have hfun : f r = fun s => r ^ m * g r s := funext fun s => hfg r s
  rw [hfun]
  simp_rw [deriv_const_mul_field (r ^ m)]
  exact intervalIntegral.integral_const_mul (r ^ m) _

private lemma HasRPowFactor2D.of_hadamardQuotY2 {m : ℕ} {f : ℝ → ℝ → ℝ}
    (hf : HasRPowFactor2D m f) :
    HasRPowFactor2D m (hadamardQuotY2 f) :=
  ((hf.of_hadamardQuotY 1).of_hadamardQuotY (-1)).neg

private lemma hadamardQuotY_sub {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₁))
    (hf₂ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₂)) (y₀ r y : ℝ) :
    hadamardQuotY (fun s u => f₁ s u - f₂ s u) y₀ r y =
      hadamardQuotY f₁ y₀ r y - hadamardQuotY f₂ y₀ r y := by
  have hd1 : ∀ s : ℝ, DifferentiableAt ℝ (f₁ r) s := fun s =>
    ((hf₁.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt (by simp)
  have hd2 : ∀ s : ℝ, DifferentiableAt ℝ (f₂ r) s := fun s =>
    ((hf₂.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).differentiableAt (by simp)
  have hcont : ∀ (h : ℝ → ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry h) →
      Continuous (fun t : ℝ => deriv (h r) (y₀ + t * (y - y₀))) := by
    intro h hh
    have hhr : ContDiff ℝ (⊤ : ℕ∞) (h r) := hh.comp (contDiff_const.prodMk contDiff_id)
    have hd_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (h r)) :=
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp (hhr.fderiv_right (by simp))
    exact hd_cd.continuous.comp (by fun_prop)
  unfold hadamardQuotY
  have hcongr : ∀ t : ℝ, deriv (fun u => f₁ r u - f₂ r u) (y₀ + t * (y - y₀)) =
      deriv (f₁ r) (y₀ + t * (y - y₀)) - deriv (f₂ r) (y₀ + t * (y - y₀)) :=
    fun t => deriv_sub (hd1 _) (hd2 _)
  simp_rw [hcongr]
  exact intervalIntegral.integral_sub
    ((hcont f₁ hf₁).intervalIntegrable 0 1) ((hcont f₂ hf₂).intervalIntegrable 0 1)

private lemma hadamardQuotY2_sub {f₁ f₂ : ℝ → ℝ → ℝ}
    (hf₁ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₁))
    (hf₂ : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry f₂)) (r y : ℝ) :
    hadamardQuotY2 (fun s u => f₁ s u - f₂ s u) r y =
      hadamardQuotY2 f₁ r y - hadamardQuotY2 f₂ r y := by
  unfold hadamardQuotY2
  have h1 : hadamardQuotY (fun s u => f₁ s u - f₂ s u) 1 =
      fun s u => hadamardQuotY f₁ 1 s u - hadamardQuotY f₂ 1 s u :=
    funext fun s => funext fun u => hadamardQuotY_sub hf₁ hf₂ 1 s u
  rw [h1, hadamardQuotY_sub (contDiff_hadamardQuotY hf₁ 1) (contDiff_hadamardQuotY hf₂ 1)]
  ring

private lemma hasRPowFactor2D_dek_diffs (k : ℕ) (a₀ : ℝ) (N : ℕ) {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.Icc 2 (k + 2), q m = 0) :
    HasRPowFactor2D (k + 1) (fun r y => dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekDen a₀ N q r y - dekDen a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF00 a₀ N q r y - dekF00 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF01 a₀ N q r y - dekF01 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF11 a₀ N q r y - dekF11 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      dekBs a₀ N q r y * dekEVs N q r y -
        dekBs a₀ 2 (fun _ => 0) r y * dekEVs 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
        (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF03 a₀ N q) r y - hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF13 a₀ N q) r y - hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF33 a₀ N q) r y - hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y) ∧
    HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
  have hsum1 : ∀ (P : ℕ → ℝ → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (P n)) →
      HasRPowFactor2D (k + 1) (fun r y => ∑ n ∈ Finset.Icc 2 N, q n * r ^ (n - 2) * P n y) := by
    intro P hP
    refine ⟨fun r y => ∑ n ∈ Finset.Icc 2 N,
      (if k + 3 ≤ n then q n * r ^ (n - (k + 3)) * P n y else 0), ?_, ?_⟩
    · refine ContDiff.sum fun n _ => ?_
      by_cases hkn : k + 3 ≤ n
      · simp only [hkn, ↓reduceIte]
        exact (contDiff_const.mul (contDiff_fst.pow _)).mul ((hP n).comp contDiff_snd)
      · simp only [hkn, ↓reduceIte]; exact contDiff_const
    · intro r y
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      by_cases hkn : k + 3 ≤ n
      · simp only [hkn, ↓reduceIte]
        have hpow : r ^ (n - 2) = r ^ (k + 1) * r ^ (n - (k + 3)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · simp only [hkn, ↓reduceIte, mul_zero]
        have hle : n ≤ k + 2 := by omega
        rw [hq n (Finset.mem_Icc.mpr ⟨hn2, hle⟩), zero_mul, zero_mul]
  have hU : HasRPowFactor2D (k + 1) (weylReducedU N q) :=
    hsum1 (fun n y => legendreP n y) (fun n => contDiff_legendreP n)
  have hPhi : HasRPowFactor2D (k + 1) (weylReducedPhi N q) :=
    hsum1 (fun n y => legendreP (n - 1) y) (fun n => contDiff_legendreP (n - 1))
  have hSig : HasRPowFactor2D (k + 1) (weylReducedSigma N q) :=
    hsum1 (fun n y => y * legendreP (n - 1) y - legendreP (n - 2) y)
      (fun n => (contDiff_id.mul (contDiff_legendreP (n - 1))).sub (contDiff_legendreP (n - 2)))
  have hV : HasRPowFactor2D (k + 1) (weylReducedV N q) := by
    refine ⟨fun r y => ∑ n ∈ Finset.Icc 2 N, ∑ l ∈ Finset.Icc 2 N,
      (if k + 3 ≤ n ∧ k + 3 ≤ l then
        ((n : ℝ) * (l : ℝ) / ((n : ℝ) + (l : ℝ))) * q n * q l * r ^ (n + l - (k + 5)) *
          (legendreP n y * legendreP l y - legendreP (n - 1) y * legendreP (l - 1) y)
       else 0), ?_, ?_⟩
    · refine ContDiff.sum fun n _ => ContDiff.sum fun l _ => ?_
      by_cases hkl : k + 3 ≤ n ∧ k + 3 ≤ l
      · simp only [hkl, and_self, ↓reduceIte]
        have hleg : ContDiff ℝ (⊤ : ℕ∞)
            (fun p : ℝ × ℝ =>
              legendreP n p.2 * legendreP l p.2 -
                legendreP (n - 1) p.2 * legendreP (l - 1) p.2) :=
          (((contDiff_legendreP (k := (⊤ : ℕ∞)) n).comp contDiff_snd).mul
            ((contDiff_legendreP (k := (⊤ : ℕ∞)) l).comp contDiff_snd)).sub
            (((contDiff_legendreP (k := (⊤ : ℕ∞)) (n - 1)).comp contDiff_snd).mul
              ((contDiff_legendreP (k := (⊤ : ℕ∞)) (l - 1)).comp contDiff_snd))
        exact (contDiff_const.mul (contDiff_fst.pow _)).mul hleg
      · simp only [hkl, ↓reduceIte]; exact contDiff_const
    · intro r y
      unfold weylReducedV
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hl2 : 2 ≤ l := (Finset.mem_Icc.mp hl).1
      by_cases hkl : k + 3 ≤ n ∧ k + 3 ≤ l
      · simp only [hkl, and_self, ↓reduceIte]
        have hpow : r ^ (n + l - 4) = r ^ (k + 1) * r ^ (n + l - (k + 5)) := by
          rw [← pow_add]; congr 1; omega
        rw [hpow]; ring
      · simp only [hkl, ↓reduceIte, mul_zero]
        by_cases hkn : k + 3 ≤ n
        · have hll : l ≤ k + 2 := by omega
          rw [hq l (Finset.mem_Icc.mpr ⟨hl2, hll⟩)]; ring
        · have hnn : n ≤ k + 2 := by omega
          rw [hq n (Finset.mem_Icc.mpr ⟨hn2, hnn⟩)]; ring
  have hSh : HasRPowFactor2D (k + 1) (dekSh N q) := by
    have heq : dekSh N q = fun r y => weylReducedPhi N q r y *
        (expSlope (r ^ 2 * weylReducedPhi N q r y) +
          expSlope (-(r ^ 2 * weylReducedPhi N q r y))) := by
      ext r y; unfold dekSh; ring
    rw [heq]
    refine hPhi.mul_right ?_
    have hp := contDiff_weylReducedPhi N q
    have ha1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => p.1 ^ 2 * weylReducedPhi N q p.1 p.2) :=
      (contDiff_fst.pow 2).mul hp
    exact (contDiff_expSlope.comp ha1).add (contDiff_expSlope.comp ha1.neg)
  have hUp : HasRPowFactor2D (k + 1) (dekUp N q) := by
    have heq : dekUp N q = fun r y => weylReducedU N q r y *
        (2 * expSlope (2 * (r ^ 2 * weylReducedU N q r y))) := by
      ext r y; unfold dekUp; ring
    rw [heq]
    refine hU.mul_right ?_
    have hu := contDiff_weylReducedU N q
    exact contDiff_const.mul
      (contDiff_expSlope.comp (contDiff_const.mul ((contDiff_fst.pow 2).mul hu)))
  have hVp : HasRPowFactor2D (k + 1) (dekVp N q) := by
    have heq : dekVp N q = fun r y => weylReducedV N q r y *
        (2 * expSlope (2 * (r ^ 4 * weylReducedV N q r y))) := by
      ext r y; unfold dekVp; ring
    rw [heq]
    refine hV.mul_right ?_
    have hv := contDiff_weylReducedV N q
    exact contDiff_const.mul
      (contDiff_expSlope.comp (contDiff_const.mul ((contDiff_fst.pow 4).mul hv)))
  have hDA3 : HasRPowFactor2D (k + 1) (dekDA3 a₀ N q) := by
    have heq : dekDA3 a₀ N q = fun r y =>
        dekSh N q r y * ((1 / 4 : ℝ) * a₀ ^ 2 * (y ^ 2 - 1) * r * dekSh N q r y *
          (4 + r ^ 4 * (dekSh N q r y) ^ 2)) +
        weylReducedSigma N q r y * (4 * a₀ * (1 + a₀ * r * weylReducedSigma N q r y)) := by
      ext r y; unfold dekDA3; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hsig_cd := contDiff_weylReducedSigma N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hDB : HasRPowFactor2D (k + 1) (dekDB a₀ N q) := by
    have heq : dekDB a₀ N q = fun r y =>
        dekSh N q r y * ((1 / 4 : ℝ) * a₀ ^ 2 *
          (y * r ^ 2 * dekSh N q r y + dekCh N q r y) *
          (4 * y + y * r ^ 4 * (dekSh N q r y) ^ 2 + r ^ 2 * dekSh N q r y * dekCh N q r y)) +
        weylReducedSigma N q r y * (4 * a₀ * (a₀ + r + a₀ * r ^ 2 * weylReducedSigma N q r y)) := by
      ext r y; unfold dekDB; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hch_cd := contDiff_dekCh N q
    have hsig_cd := contDiff_weylReducedSigma N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hDCt : HasRPowFactor2D (k + 1) (dekDCt a₀ N q) := by
    have heq : dekDCt a₀ N q = fun r y =>
        dekSh N q r y * ((1 / 2 : ℝ) * a₀ * (a₀ * (1 - y ^ 2) * r ^ 2 * dekSh N q r y +
          r * (r ^ 2 * dekSh N q r y + y * dekCh N q r y))) +
        weylReducedSigma N q r y * (a₀ ^ 2 *
          ((2 + r ^ 4 * (dekSh N q r y) ^ 2) + y * (r ^ 2 * dekSh N q r y * dekCh N q r y))) := by
      ext r y; unfold dekDCt; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hch_cd := contDiff_dekCh N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hDDt : HasRPowFactor2D (k + 1) (dekDDt a₀ N q) := by
    have heq : dekDDt a₀ N q = fun r y =>
        dekSh N q r y * (-(1 / 4 : ℝ) * a₀ ^ 2 * ((1 / 2 : ℝ) * ((1 + y) ^ 4 + (1 - y) ^ 4) *
          r ^ 2 * dekSh N q r y * (4 + r ^ 4 * (dekSh N q r y) ^ 2) +
          4 * y * (1 + y ^ 2) * (2 + r ^ 4 * (dekSh N q r y) ^ 2) * dekCh N q r y)) +
        weylReducedSigma N q r y * ((1 - y ^ 2) * 4 * a₀ *
          (2 * a₀ + r + a₀ * r ^ 2 * weylReducedSigma N q r y)) := by
      ext r y; unfold dekDDt; ring
    rw [heq]
    have hsh_cd := contDiff_dekSh N q
    have hch_cd := contDiff_dekCh N q
    have hsig_cd := contDiff_weylReducedSigma N q
    exact (hSh.mul_right (by fun_prop)).add (hSig.mul_right (by fun_prop))
  have hCombCt : HasRPowFactor2D (k + 1) (dekCombCt a₀ N q) := by
    unfold dekCombCt
    exact (hDCt.mul_left (contDiff_dekEUs N q)).add (hUp.mul_right (by fun_prop))
  have h0_pot : ∀ r y, weylReducedU 2 (fun _ => 0) r y = 0 ∧
      weylReducedV 2 (fun _ => 0) r y = 0 ∧
      weylReducedPhi 2 (fun _ => 0) r y = 0 ∧
      weylReducedSigma 2 (fun _ => 0) r y = 0 := fun r y => by
    simp [weylReducedU, weylReducedV, weylReducedPhi, weylReducedSigma]
  have h0_aux : ∀ r y,
      dekSh 2 (fun _ => 0) r y = 0 ∧
      dekUp 2 (fun _ => 0) r y = 0 ∧
      dekVp 2 (fun _ => 0) r y = 0 ∧
      dekDA3 a₀ 2 (fun _ => 0) r y = 0 ∧
      dekDB a₀ 2 (fun _ => 0) r y = 0 ∧
      dekDCt a₀ 2 (fun _ => 0) r y = 0 ∧
      dekDDt a₀ 2 (fun _ => 0) r y = 0 ∧
      dekCombCt a₀ 2 (fun _ => 0) r y = 0 ∧
      dekEUs 2 (fun _ => 0) r y = 1 ∧
      dekEVs 2 (fun _ => 0) r y = 1 := by
    intro r y
    rcases h0_pot r y with ⟨hu, hv, hp, hs⟩
    have hsh : dekSh 2 (fun _ => 0) r y = 0 := by unfold dekSh; rw [hp]; ring
    have hup : dekUp 2 (fun _ => 0) r y = 0 := by unfold dekUp; rw [hu]; ring
    have hvp : dekVp 2 (fun _ => 0) r y = 0 := by unfold dekVp; rw [hv]; ring
    have hda : dekDA3 a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDA3; rw [hsh, hs]; ring
    have hdb : dekDB a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDB; rw [hsh, hs]; ring
    have hdc : dekDCt a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDCt; rw [hsh, hs]; ring
    have hdd : dekDDt a₀ 2 (fun _ => 0) r y = 0 := by unfold dekDDt; rw [hsh, hs]; ring
    have heu : dekEUs 2 (fun _ => 0) r y = 1 := by unfold dekEUs; rw [hup]; ring
    have hev : dekEVs 2 (fun _ => 0) r y = 1 := by unfold dekEVs; rw [hvp]; ring
    have hcc : dekCombCt a₀ 2 (fun _ => 0) r y = 0 := by unfold dekCombCt; rw [hdc, hup]; ring
    exact ⟨hsh, hup, hvp, hda, hdb, hdc, hdd, hcc, heu, hev⟩
  have hBs_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) =
        fun r y => r ^ 2 * dekDB a₀ N q r y := by
      ext r y; unfold dekBs; rw [(h0_aux r y).2.2.2.2.1]; ring
    rw [heq]; exact hDB.mul_left (by fun_prop)
  have hEUs_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) =
        fun r y => r ^ 2 * dekUp N q r y := by
      ext r y; rw [(h0_aux r y).2.2.2.2.2.2.2.2.1]; unfold dekEUs; ring
    rw [heq]; exact hUp.mul_left (by fun_prop)
  have hEVs_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) =
        fun r y => r ^ 4 * dekVp N q r y := by
      ext r y; rw [(h0_aux r y).2.2.2.2.2.2.2.2.2]; unfold dekEVs; ring
    rw [heq]; exact hVp.mul_left (by fun_prop)
  have hDen_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekDen a₀ N q r y - dekDen a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekDen a₀ N q r y - dekDen a₀ 2 (fun _ => 0) r y) =
        fun r y => (dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) * dekBs a₀ N q r y +
          dekEUs 2 (fun _ => 0) r y * (dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) := by
      ext r y; unfold dekDen; ring
    rw [heq]
    exact (hEUs_diff.mul_right (contDiff_dekBs a₀ N q)).add
      (hBs_diff.mul_left (contDiff_dekEUs 2 (fun _ => 0)))
  have hF00_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF00 a₀ N q r y - dekF00 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF00 a₀ N q r y - dekF00 a₀ 2 (fun _ => 0) r y) =
        fun r y => (a₀ ^ 2 * r ^ 4) * dekDDt a₀ N q r y := by
      ext r y; unfold dekF00; rw [(h0_aux r y).2.2.2.2.2.2.1]; ring
    rw [heq]; exact hDDt.mul_left (by fun_prop)
  have hF01_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF01 a₀ N q r y - dekF01 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF01 a₀ N q r y - dekF01 a₀ 2 (fun _ => 0) r y) =
        fun r y => (-a₀ ^ 2 * r ^ 2) * dekDDt a₀ N q r y +
          (2 * a₀ * r ^ 2 * (2 * a₀ + r)) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF01
      rcases h0_aux r y with ⟨_, _, _, _, _, _, hdd, hcc, _, _⟩; rw [hdd, hcc]; ring
    rw [heq]; exact (hDDt.mul_left (by fun_prop)).add (hCombCt.mul_left (by fun_prop))
  have hF03_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) =
        fun r y => (a₀ * r ^ 4) * dekDDt a₀ N q r y +
          (4 * a₀ ^ 2 * r ^ 3) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF03
      rcases h0_aux r y with ⟨_, _, _, _, _, _, hdd, hcc, _, _⟩; rw [hdd, hcc]; ring
    rw [heq]; exact (hDDt.mul_left (by fun_prop)).add (hCombCt.mul_left (by fun_prop))
  have hF11_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF11 a₀ N q r y - dekF11 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF11 a₀ N q r y - dekF11 a₀ 2 (fun _ => 0) r y) =
        fun r y =>
          a₀ ^ 2 * dekDDt a₀ N q r y -
          dekDA3 a₀ N q r y * (r * (2 * a₀ + r) ^ 2 * (dekEUs N q r y) ^ 2) +
          dekDB a₀ N q r y * ((2 * (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) +
            r ^ 2 * dekDB a₀ N q r y) * dekEVs N q r y) +
          ((a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) ^ 2 * r ^ 2) * dekVp N q r y -
          (4 * a₀ * (2 * a₀ + r)) * dekCombCt a₀ N q r y -
          dekUp N q r y * ((2 + r ^ 2 * dekUp N q r y) *
            (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2) * (2 * a₀ + r) ^ 2) := by
      ext r y; unfold dekF11
      rcases h0_aux r y with ⟨_, hup, hvp, hda, hdb, _, hdd, hcc, _, _⟩
      rw [hup, hvp, hda, hdb, hdd, hcc]; ring
    rw [heq]
    have heus := contDiff_dekEUs N q
    have hevs := contDiff_dekEVs N q
    have hdb_cd := contDiff_dekDB a₀ N q
    have hup_cd := contDiff_dekUp N q
    exact (((((hDDt.mul_left (by fun_prop)).sub
      (hDA3.mul_right (by fun_prop))).add
      (hDB.mul_right (by fun_prop))).add
      (hVp.mul_left (by fun_prop))).sub
      (hCombCt.mul_left (by fun_prop))).sub
      (hUp.mul_right (by fun_prop))
  have hF13_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) =
        fun r y =>
          (-a₀ * r ^ 2) * dekDDt a₀ N q r y -
          (2 * a₀ * r ^ 2 * (2 * a₀ + r) * (dekEUs N q r y) ^ 2) * dekDA3 a₀ N q r y -
          dekUp N q r y * (2 * a₀ * (2 + r ^ 2 * dekUp N q r y) * r * (2 * a₀ + r) *
            (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2)) +
          (2 * r * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2)) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF13
      rcases h0_aux r y with ⟨_, hup, _, hda, _, _, hdd, hcc, _, _⟩
      rw [hup, hda, hdd, hcc]; ring
    rw [heq]
    have heus := contDiff_dekEUs N q
    have hup_cd := contDiff_dekUp N q
    exact (((hDDt.mul_left (by fun_prop)).sub
      (hDA3.mul_left (by fun_prop))).sub
      (hUp.mul_right (by fun_prop))).add
      (hCombCt.mul_left (by fun_prop))
  have hF33_diff : HasRPowFactor2D (k + 1)
      (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) := by
    have heq : (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) =
        fun r y =>
          r ^ 4 * dekDDt a₀ N q r y -
          (4 * a₀ ^ 2 * r ^ 3 * (dekEUs N q r y) ^ 2) * dekDA3 a₀ N q r y -
          dekUp N q r y * (4 * a₀ ^ 2 * r ^ 2 * (2 + r ^ 2 * dekUp N q r y) *
            (-a₀ ^ 2 * (1 - y ^ 2) + r ^ 2)) +
          (8 * a₀ * r ^ 3) * dekCombCt a₀ N q r y := by
      ext r y; unfold dekF33
      rcases h0_aux r y with ⟨_, hup, _, hda, _, _, hdd, hcc, _, _⟩
      rw [hup, hda, hdd, hcc]; ring
    rw [heq]
    have heus := contDiff_dekEUs N q
    have hup_cd := contDiff_dekUp N q
    exact (((hDDt.mul_left (by fun_prop)).sub
      (hDA3.mul_left (by fun_prop))).sub
      (hUp.mul_right (by fun_prop))).add
      (hCombCt.mul_left (by fun_prop))
  have hBEV_diff : HasRPowFactor2D (k + 1) (fun r y =>
      dekBs a₀ N q r y * dekEVs N q r y -
        dekBs a₀ 2 (fun _ => 0) r y * dekEVs 2 (fun _ => 0) r y) := by
    have heq : (fun r y =>
        dekBs a₀ N q r y * dekEVs N q r y -
          dekBs a₀ 2 (fun _ => 0) r y * dekEVs 2 (fun _ => 0) r y) =
        fun r y =>
          (dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) * dekEVs N q r y +
          dekBs a₀ 2 (fun _ => 0) r y * (dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) := by
      ext r y; ring
    rw [heq]
    exact (hBs_diff.mul_right (contDiff_dekEVs N q)).add
      (hEVs_diff.mul_left (contDiff_dekBs a₀ 2 (fun _ => 0)))
  have hB2EV_diff : HasRPowFactor2D (k + 1) (fun r y =>
      (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
        (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) := by
    have heq : (fun r y =>
        (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
          (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) =
        fun r y =>
          (dekBs a₀ N q r y - dekBs a₀ 2 (fun _ => 0) r y) *
            ((dekBs a₀ N q r y + dekBs a₀ 2 (fun _ => 0) r y) * dekEVs N q r y) +
          (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 *
            (dekEVs N q r y - dekEVs 2 (fun _ => 0) r y) := by
      ext r y; ring
    rw [heq]
    have hbs1 := contDiff_dekBs a₀ N q
    have hbs0 := contDiff_dekBs a₀ 2 (fun _ => 0)
    have hevs1 := contDiff_dekEVs N q
    exact (hBs_diff.mul_right (by fun_prop)).add (hEVs_diff.mul_left (by fun_prop))
  have hQ03_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF03 a₀ N q) r y - hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekF03 a₀ N q) r y - hadamardQuotY2 (dekF03 a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y => dekF03 a₀ N q r y - dekF03 a₀ 2 (fun _ => 0) r y) := by
      ext r y
      exact (hadamardQuotY2_sub (contDiff_dekF03_2d a₀ N q)
        (contDiff_dekF03_2d a₀ 2 (fun _ => 0)) r y).symm
    rw [heq]; exact hF03_diff.of_hadamardQuotY2
  have hQ13_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF13 a₀ N q) r y - hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekF13 a₀ N q) r y - hadamardQuotY2 (dekF13 a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y => dekF13 a₀ N q r y - dekF13 a₀ 2 (fun _ => 0) r y) := by
      ext r y
      exact (hadamardQuotY2_sub (contDiff_dekF13_2d a₀ N q)
        (contDiff_dekF13_2d a₀ 2 (fun _ => 0)) r y).symm
    rw [heq]; exact hF13_diff.of_hadamardQuotY2
  have hQ33_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekF33 a₀ N q) r y - hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekF33 a₀ N q) r y - hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y => dekF33 a₀ N q r y - dekF33 a₀ 2 (fun _ => 0) r y) := by
      ext r y
      exact (hadamardQuotY2_sub (contDiff_dekF33_2d a₀ N q)
        (contDiff_dekF33_2d a₀ 2 (fun _ => 0)) r y).symm
    rw [heq]; exact hF33_diff.of_hadamardQuotY2
  have hCone_diff : HasRPowFactor2D (k + 1) (fun r y =>
      hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) =
        hadamardQuotY2 (fun r y =>
          ((dekBs a₀ N q r y) ^ 2 * dekEVs N q r y -
            (dekBs a₀ 2 (fun _ => 0) r y) ^ 2 * dekEVs 2 (fun _ => 0) r y) -
          (hadamardQuotY2 (dekF33 a₀ N q) r y -
            hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) r y)) := by
      ext r y
      rw [← hadamardQuotY2_sub (contDiff_dekConeDelta_2d a₀ N q)
        (contDiff_dekConeDelta_2d a₀ 2 (fun _ => 0)) r y]
      have hsub_eq : (fun s u => dekConeDelta a₀ N q s u - dekConeDelta a₀ 2 (fun _ => 0) s u) =
          fun s u =>
            ((dekBs a₀ N q s u) ^ 2 * dekEVs N q s u -
              (dekBs a₀ 2 (fun _ => 0) s u) ^ 2 * dekEVs 2 (fun _ => 0) s u) -
            (hadamardQuotY2 (dekF33 a₀ N q) s u -
              hadamardQuotY2 (dekF33 a₀ 2 (fun _ => 0)) s u) := by
        ext s u; unfold dekConeDelta; ring
      rw [hsub_eq]
    rw [heq]
    exact (hB2EV_diff.sub hQ33_diff).of_hadamardQuotY2
  exact ⟨hEUs_diff, hDen_diff, hF00_diff, hF01_diff, hF11_diff, hF03_diff, hF13_diff,
    hF33_diff, hBEV_diff, hB2EV_diff, hQ03_diff, hQ13_diff, hQ33_diff, hCone_diff⟩

private def HasCoord1PowFactorOn (m : ℕ) (Ω : Set Vec4) (F : Vec4 → ℝ) : Prop :=
  ∃ Rem : Vec4 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) Rem Ω ∧ ∀ w ∈ Ω, F w = (w 1) ^ m * Rem w

private lemma HasCoord1PowFactorOn.zero (m : ℕ) (Ω : Set Vec4) :
    HasCoord1PowFactorOn m Ω (fun _ => 0) :=
  ⟨fun _ => 0, contDiffOn_const, fun _ _ => by ring⟩

private lemma HasCoord1PowFactorOn.add {m : ℕ} {Ω : Set Vec4} {F₁ F₂ : Vec4 → ℝ}
    (h₁ : HasCoord1PowFactorOn m Ω F₁) (h₂ : HasCoord1PowFactorOn m Ω F₂) :
    HasCoord1PowFactorOn m Ω (fun w => F₁ w + F₂ w) := by
  rcases h₁ with ⟨R₁, hR₁, hF₁⟩; rcases h₂ with ⟨R₂, hR₂, hF₂⟩
  exact ⟨fun w => R₁ w + R₂ w, hR₁.add hR₂, fun w hw => by
    dsimp only; rw [hF₁ w hw, hF₂ w hw]; ring⟩

private lemma HasCoord1PowFactorOn.sub {m : ℕ} {Ω : Set Vec4} {F₁ F₂ : Vec4 → ℝ}
    (h₁ : HasCoord1PowFactorOn m Ω F₁) (h₂ : HasCoord1PowFactorOn m Ω F₂) :
    HasCoord1PowFactorOn m Ω (fun w => F₁ w - F₂ w) := by
  rcases h₁ with ⟨R₁, hR₁, hF₁⟩; rcases h₂ with ⟨R₂, hR₂, hF₂⟩
  exact ⟨fun w => R₁ w - R₂ w, hR₁.sub hR₂, fun w hw => by
    dsimp only; rw [hF₁ w hw, hF₂ w hw]; ring⟩

private lemma HasCoord1PowFactorOn.mul_left {m : ℕ} {Ω : Set Vec4} {h F : Vec4 → ℝ}
    (hh : ContDiffOn ℝ (⊤ : ℕ∞) h Ω) (hF : HasCoord1PowFactorOn m Ω F) :
    HasCoord1PowFactorOn m Ω (fun w => h w * F w) := by
  rcases hF with ⟨R, hR, hF⟩
  exact ⟨fun w => h w * R w, hh.mul hR, fun w hw => by
    dsimp only; rw [hF w hw]; ring⟩

private lemma HasCoord1PowFactorOn.of_quot2D {m : ℕ} {Ω : Set Vec4}
    (yFn : Vec4 → ℝ) (hy_cd : ContDiff ℝ (⊤ : ℕ∞) yFn)
    {A A₀ D D₀ : ℝ → ℝ → ℝ}
    (hA : HasRPowFactor2D m (fun r y => A r y - A₀ r y))
    (hD : HasRPowFactor2D m (fun r y => D r y - D₀ r y))
    (hA₀_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => A₀ p.1 p.2))
    (hD_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => D p.1 p.2))
    (hD₀_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => D₀ p.1 p.2))
    (hD_ne : ∀ w ∈ Ω, D (w 1) (yFn w) ≠ 0 ∧ D₀ (w 1) (yFn w) ≠ 0) :
    HasCoord1PowFactorOn m Ω (fun w =>
      A (w 1) (yFn w) / D (w 1) (yFn w) - A₀ (w 1) (yFn w) / D₀ (w 1) (yFn w)) := by
  rcases hA with ⟨gA, hgA_cd, hgA⟩
  rcases hD with ⟨gD, hgD_cd, hgD⟩
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, yFn w)) :=
    (contDiff_coord4 1).prodMk hy_cd
  refine ⟨fun w =>
    (gA (w 1) (yFn w) * D₀ (w 1) (yFn w) - A₀ (w 1) (yFn w) * gD (w 1) (yFn w)) /
      (D (w 1) (yFn w) * D₀ (w 1) (yFn w)), ?_, ?_⟩
  · have hnum : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
        gA (w 1) (yFn w) * D₀ (w 1) (yFn w) - A₀ (w 1) (yFn w) * gD (w 1) (yFn w)) :=
      ((hgA_cd.comp hpair).mul (hD₀_cd.comp hpair)).sub
        ((hA₀_cd.comp hpair).mul (hgD_cd.comp hpair))
    have hden : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 =>
        D (w 1) (yFn w) * D₀ (w 1) (yFn w)) :=
      (hD_cd.comp hpair).mul (hD₀_cd.comp hpair)
    exact hnum.contDiffOn.div hden.contDiffOn fun w hw =>
      mul_ne_zero (hD_ne w hw).1 (hD_ne w hw).2
  · intro w hw
    rcases hD_ne w hw with ⟨hd1, hd0⟩
    have hsubA : A (w 1) (yFn w) = A₀ (w 1) (yFn w) + (w 1) ^ m * gA (w 1) (yFn w) := by
      linarith [hgA (w 1) (yFn w)]
    have hsubD : D (w 1) (yFn w) = D₀ (w 1) (yFn w) + (w 1) ^ m * gD (w 1) (yFn w) := by
      linarith [hgD (w 1) (yFn w)]
    apply sub_eq_zero.mp
    field_simp [hd1, hd0]
    rw [hsubA, hsubD]
    ring

private lemma iteratedFDeriv_eq_of_hasCoord1PowFactorOn (k : ℕ) {Ω : Set Vec4} (hΩ : IsOpen Ω)
    {F₁ F₂ : Vec4 → ℝ} (hF₁ : ContDiffOn ℝ (⊤ : ℕ∞) F₁ Ω) (hF₂ : ContDiffOn ℝ (⊤ : ℕ∞) F₂ Ω)
    (hdiff : HasCoord1PowFactorOn (k + 1) Ω (fun w => F₁ w - F₂ w))
    {z : Vec4} (hz_mem : z ∈ Ω) (hz1 : z 1 = 0) {j : ℕ} (hj : j ≤ k) :
    iteratedFDeriv ℝ j F₁ z = iteratedFDeriv ℝ j F₂ z := by
  rcases hdiff with ⟨Rem, hRem_cd, hRem_eq⟩
  have hz0 : iteratedFDeriv ℝ j (F₁ - F₂) z = 0 :=
    iteratedFDeriv_pow_coord1_mul_eq_zero k hΩ hRem_cd hRem_eq hz_mem hz1 hj
  have h1 : ContDiffAt ℝ (j : ℕ∞) F₁ z :=
    ((hF₁.contDiffAt (hΩ.mem_nhds hz_mem)).of_le (by simp))
  have h2 : ContDiffAt ℝ (j : ℕ∞) F₂ z :=
    ((hF₂.contDiffAt (hΩ.mem_nhds hz_mem)).of_le (by simp))
  rw [iteratedFDeriv_sub_apply h1 h2] at hz0
  exact sub_eq_zero.mp hz0

/-- **Arbitrary-`C^k` `iteratedFDeriv` Horizon-Jet Indistinguishability Across All of `S²`**:
Whenever the first multipoles `q_2 = q_3 = ⋯ = q_{k+2} = 0` vanish, on **both** the North
(`isNorth = true`) and South (`isNorth = false`) stereographic `S²` polar charts and at **every**
horizon point `z : Vec4` with `z 1 = 0` (including the North pole `(v, 0, 0, 0)` and South pole
`(v, 0, 0, 0)`), every `j`-th 4D Fréchet derivative (`0 ≤ j ≤ k`) of every metric component
`(μ, ν) ∈ Fin 4 × Fin 4` of `distortedExtremalKerrPolarMetric4 isNorth a₀ N q` agrees identically
with undistorted extremal Kerr `extremalKerrPolarMetric4 isNorth a₀`. -/
theorem distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr
    (k : ℕ) (isNorth : Bool) {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.Icc 2 (k + 2), q m = 0)
    {z : Vec4} (hz : z 1 = 0) {j : ℕ} (hj : j ≤ k) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => distortedExtremalKerrPolarMetric4 isNorth a₀ N q w μ ν) z =
      iteratedFDeriv ℝ j (fun w => extremalKerrPolarMetric4 isNorth a₀ w μ ν) z := by
  let Ω : Set Vec4 :=
    distortedExtremalKerrPolarDomain4 isNorth a₀ N q ∩ extremalKerrPolarDomain4 isNorth a₀
  have hΩ_open : IsOpen Ω :=
    (isOpen_distortedExtremalKerrPolarDomain4 isNorth a₀ N q).inter
      (isOpen_distortedExtremalKerrPolarDomain4 isNorth a₀ 2 (fun _ => 0))
  have hz_Ω : z ∈ Ω :=
    ⟨polarHorizon_subset_distortedExtremalKerrPolarDomain4 isNorth ha₀ N q hz,
     polarHorizon_subset_distortedExtremalKerrPolarDomain4 isNorth ha₀ 2 (fun _ => 0) hz⟩
  let yFn : Vec4 → ℝ := fun w => stereoY isNorth (w 2) (w 3)
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) yFn :=
    (contDiff_stereoY isNorth).comp ((contDiff_coord4 2).prodMk (contDiff_coord4 3))
  have hpair_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : Vec4 => (w 1, yFn w)) :=
    (contDiff_coord4 1).prodMk hy_cd
  have hDen_ne : ∀ w ∈ Ω,
      dekDen a₀ N q (w 1) (yFn w) ≠ 0 ∧ dekDen a₀ 2 (fun _ => 0) (w 1) (yFn w) ≠ 0 := by
    intro w ⟨hw1, hw0⟩
    exact ⟨ne_of_gt (mul_pos (dekEUs_pos N q _ _) hw1),
           ne_of_gt (mul_pos (dekEUs_pos 2 (fun _ => 0) _ _) hw0)⟩
  rcases hasRPowFactor2D_dek_diffs k a₀ N hq with
    ⟨_, hDen_d, hF00_d, hF01_d, hF11_d, _, _, _, _, _, hQ03_d, hQ13_d, hQ33_d, hCone_d⟩
  let Dq := distortedExtremalKerrPolarData4 a₀ N q
  let D0 := distortedExtremalKerrPolarData4 a₀ 2 (fun _ => 0)
  have hDen_q : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekDen a₀ N q p.1 p.2) :=
    contDiff_dekDen a₀ N q
  have hDen_0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekDen a₀ 2 (fun _ => 0) p.1 p.2) :=
    contDiff_dekDen a₀ 2 (fun _ => 0)
  have h_F00 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.F00 (w 1) (yFn w) - D0.F00 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF00_d hDen_d
      (contDiff_dekF00 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h_F01 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.F01 (w 1) (yFn w) - D0.F01 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF01_d hDen_d
      (contDiff_dekF01 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h_F11 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.F11 (w 1) (yFn w) - D0.F11 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF11_d hDen_d
      (contDiff_dekF11 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h_H03 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.H03 (w 1) (yFn w) - D0.H03 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQ03_d hDen_d
      (contDiff_hadamardQuotY2 (contDiff_dekF03_2d a₀ 2 (fun _ => 0))) hDen_q hDen_0 hDen_ne
  have h_H13 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.H13 (w 1) (yFn w) - D0.H13 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQ13_d hDen_d
      (contDiff_hadamardQuotY2 (contDiff_dekF13_2d a₀ 2 (fun _ => 0))) hDen_q hDen_0 hDen_ne
  have h_H33 : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => Dq.H33 (w 1) (yFn w) - D0.H33 (w 1) (yFn w)) :=
    HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQ33_d hDen_d
      (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ 2 (fun _ => 0))) hDen_q hDen_0 hDen_ne
  have hQp_d : HasRPowFactor2D (k + 1) (fun r y =>
      (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        (1 + y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          (1 + y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) =
        fun r y => (1 + y) * (hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by ext r y; ring
    rw [heq]; exact hCone_d.mul_left (by fun_prop)
  have hQn_d : HasRPowFactor2D (k + 1) (fun r y =>
      (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
        (1 - y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by
    have heq : (fun r y =>
        (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          (1 - y) * hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) =
        fun r y => (1 - y) * (hadamardQuotY2 (dekConeDelta a₀ N q) r y -
          hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) r y) := by ext r y; ring
    rw [heq]; exact hCone_d.mul_left (by fun_prop)
  have h_Q : HasCoord1PowFactorOn (k + 1) Ω
      (fun w => (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
        (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
    have hcone0_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => hadamardQuotY2 (dekConeDelta a₀ 2 (fun _ => 0)) p.1 p.2) :=
      contDiff_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ 2 (fun _ => 0))
    cases isNorth
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQn_d hDen_d
        ((contDiff_const.sub contDiff_snd).mul hcone0_cd) hDen_q hDen_0 hDen_ne
    · simp only [↓reduceIte]
      exact HasCoord1PowFactorOn.of_quot2D yFn hy_cd hQp_d hDen_d
        ((contDiff_const.add contDiff_snd).mul hcone0_cd) hDen_q hDen_0 hDen_ne
  -- Smoothness of every polar metric component on Ω:
  have hcd_metric : ∀ (N' : ℕ) (q' : ℕ → ℝ),
      (∀ w ∈ Ω, dekDen a₀ N' q' (w 1) (yFn w) ≠ 0) →
      ∀ a b : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => distortedExtremalKerrPolarMetric4 isNorth a₀ N' q' w a b) Ω := by
    intro N' q' hden' a b
    have hdiv : ∀ (A : ℝ → ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => A p.1 p.2) →
        ContDiffOn ℝ (⊤ : ℕ∞)
          (fun w : Vec4 => A (w 1) (stereoY isNorth (w 2) (w 3)) /
            dekDen a₀ N' q' (w 1) (stereoY isNorth (w 2) (w 3))) Ω :=
      fun A hA => (hA.comp hpair_cd).contDiffOn.div
        ((contDiff_dekDen a₀ N' q').comp hpair_cd).contDiffOn hden'
    have hcF00 := hdiv _ (contDiff_dekF00 a₀ N' q')
    have hcF01 := hdiv _ (contDiff_dekF01 a₀ N' q')
    have hcF11 := hdiv _ (contDiff_dekF11 a₀ N' q')
    have hcH03 := hdiv _ (contDiff_hadamardQuotY2 (contDiff_dekF03_2d a₀ N' q'))
    have hcH13 := hdiv _ (contDiff_hadamardQuotY2 (contDiff_dekF13_2d a₀ N' q'))
    have hcH33 := hdiv _ (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ N' q'))
    have hcone'_cd : ContDiff ℝ (⊤ : ℕ∞)
        (fun p : ℝ × ℝ => hadamardQuotY2 (dekConeDelta a₀ N' q') p.1 p.2) :=
      contDiff_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N' q')
    have hcQ : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun w => if isNorth then
          (distortedExtremalKerrPolarData4 a₀ N' q').Qpos (w 1) (stereoY isNorth (w 2) (w 3))
        else
          (distortedExtremalKerrPolarData4 a₀ N' q').Qneg (w 1) (stereoY isNorth (w 2) (w 3))) Ω := by
      cases isNorth
      · simp only [Bool.false_eq_true, ↓reduceIte, distortedExtremalKerrPolarData4]
        exact hdiv (fun r y => (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N' q') r y)
          (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ × ℝ => (1 : ℝ)).sub
            contDiff_snd).mul hcone'_cd)
      · simp only [↓reduceIte, distortedExtremalKerrPolarData4]
        exact hdiv (fun r y => (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N' q') r y)
          (((contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℝ × ℝ => (1 : ℝ)).add
            contDiff_snd).mul hcone'_cd)
    have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2) Ω := (contDiff_coord4 2).contDiffOn
    have hY : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 3) Ω := (contDiff_coord4 3).contDiffOn
    have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 + ((w 2) ^ 2 + (w 3) ^ 2)) Ω :=
      contDiffOn_const.add ((hX.pow 2).add (hY.pow 2))
    have hp_ne : ∀ w ∈ Ω, 1 + ((w 2) ^ 2 + (w 3) ^ 2) ≠ 0 :=
      fun w _ => one_add_sq_add_sq_ne_zero (w 2) (w 3)
    have hp2_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 ≠ 0 :=
      fun w hw => pow_ne_zero 2 (hp_ne w hw)
    have hp3_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3 ≠ 0 :=
      fun w hw => pow_ne_zero 3 (hp_ne w hw)
    have hp4_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4 ≠ 0 :=
      fun w hw => pow_ne_zero 4 (hp_ne w hw)
    have hc0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun _ : Vec4 => (0 : ℝ)) Ω := contDiffOn_const
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        distortedExtremalKerrPolarMetric4, stereoSym2OfPolarData4,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · exact hcF00
    · exact hcF01
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hX).mul hc0).sub ((contDiffOn_const.mul hY).mul hcH03))
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hY).mul hc0).add ((contDiffOn_const.mul hX).mul hcH03))
    · exact hcF01
    · exact hcF11
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hY).mul hcH13
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hX).mul hcH13
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hX).mul hc0).sub ((contDiffOn_const.mul hY).mul hcH03))
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hY).mul hcH13
    · refine ContDiffOn.add ?_ ?_
      · refine ContDiffOn.mul (ContDiffOn.div contDiffOn_const (hp.pow 2) hp2_ne) ?_
        refine ContDiffOn.add hcH33 ?_
        exact ContDiffOn.mul (ContDiffOn.div (contDiffOn_const.mul (hX.pow 2)) hp hp_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 4) hp4_ne) hc0
    · refine ContDiffOn.sub ?_ ?_
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 3) hp3_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (contDiffOn_const.mul ((hX.pow 2).sub (hY.pow 2))) (hp.pow 4) hp4_ne) hc0
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (((contDiffOn_const.mul hY).mul hc0).add ((contDiffOn_const.mul hX).mul hcH03))
    · refine ContDiffOn.div ?_ (hp.pow 2) hp2_ne
      exact (contDiffOn_const.mul hX).mul hcH13
    · refine ContDiffOn.sub ?_ ?_
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 3) hp3_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (contDiffOn_const.mul ((hX.pow 2).sub (hY.pow 2))) (hp.pow 4) hp4_ne) hc0
    · refine ContDiffOn.sub ?_ ?_
      · refine ContDiffOn.mul (ContDiffOn.div contDiffOn_const (hp.pow 2) hp2_ne) ?_
        refine ContDiffOn.add hcH33 ?_
        exact ContDiffOn.mul (ContDiffOn.div (contDiffOn_const.mul (hY.pow 2)) hp hp_ne) hcQ
      · exact ContDiffOn.mul
          (ContDiffOn.div (((contDiffOn_const.mul hX).mul hY)) (hp.pow 4) hp4_ne) hc0
  refine iteratedFDeriv_eq_of_hasCoord1PowFactorOn k hΩ_open
    (hcd_metric N q (fun w hw => (hDen_ne w hw).1) μ ν)
    (hcd_metric 2 (fun _ => 0) (fun w hw => (hDen_ne w hw).2) μ ν) ?_ hz_Ω hz hj
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 2) Ω := (contDiff_coord4 2).contDiffOn
  have hY : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => w 3) Ω := (contDiff_coord4 3).contDiffOn
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Vec4 => 1 + ((w 2) ^ 2 + (w 3) ^ 2)) Ω :=
    contDiffOn_const.add ((hX.pow 2).add (hY.pow 2))
  have hp_ne : ∀ w ∈ Ω, 1 + ((w 2) ^ 2 + (w 3) ^ 2) ≠ 0 :=
    fun w _ => one_add_sq_add_sq_ne_zero (w 2) (w 3)
  have hp2_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 ≠ 0 :=
    fun w hw => pow_ne_zero 2 (hp_ne w hw)
  have hp3_ne : ∀ w ∈ Ω, (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3 ≠ 0 :=
    fun w hw => pow_ne_zero 3 (hp_ne w hw)
  have h_g02 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 2 -
        extremalKerrPolarMetric4 isNorth a₀ w 0 2) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 2 -
          extremalKerrPolarMetric4 isNorth a₀ w 0 2) =
        fun w => (-4 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H03 (w 1) (yFn w) - D0.H03 (w 1) (yFn w)) := by
      ext w
      change stereoSym2OfPolarData4 isNorth Dq w 0 2 -
        stereoSym2OfPolarData4 isNorth D0 w 0 2 = _
      have h0q : Dq.F02 (w 1) (yFn w) = 0 := rfl
      have h00 : D0.F02 (w 1) (yFn w) = 0 := rfl
      simp only [stereoSym2OfPolarData4, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      change (-4 * poleSign isNorth * w 2 * Dq.F02 (w 1) (yFn w) -
          4 * w 3 * Dq.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        (-4 * poleSign isNorth * w 2 * D0.F02 (w 1) (yFn w) -
          4 * w 3 * D0.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 = _
      rw [h0q, h00]; ring
    rw [heq]
    exact h_H03.mul_left (((contDiffOn_const.mul hY).div (hp.pow 2) hp2_ne))
  have h_g03 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 0 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 0 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 0 3) =
        fun w => (4 * w 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H03 (w 1) (yFn w) - D0.H03 (w 1) (yFn w)) := by
      ext w
      change (-4 * poleSign isNorth * w 3 * Dq.F02 (w 1) (yFn w) +
          4 * w 2 * Dq.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        (-4 * poleSign isNorth * w 3 * D0.F02 (w 1) (yFn w) +
          4 * w 2 * D0.H03 (w 1) (yFn w)) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 = _
      change (-4 * poleSign isNorth * w 3 * 0 + 4 * w 2 * Dq.H03 (w 1) (yFn w)) / _ -
        (-4 * poleSign isNorth * w 3 * 0 + 4 * w 2 * D0.H03 (w 1) (yFn w)) / _ = _
      ring
    rw [heq]
    exact h_H03.mul_left (((contDiffOn_const.mul hX).div (hp.pow 2) hp2_ne))
  have h_g12 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 2 -
        extremalKerrPolarMetric4 isNorth a₀ w 1 2) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 2 -
          extremalKerrPolarMetric4 isNorth a₀ w 1 2) =
        fun w => (-4 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H13 (w 1) (yFn w) - D0.H13 (w 1) (yFn w)) := by
      ext w
      change -4 * w 3 * Dq.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        (-4 * w 3 * D0.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) = _
      ring
    rw [heq]
    exact h_H13.mul_left (((contDiffOn_const.mul hY).div (hp.pow 2) hp2_ne))
  have h_g13 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 1 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 1 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 1 3) =
        fun w => (4 * w 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H13 (w 1) (yFn w) - D0.H13 (w 1) (yFn w)) := by
      ext w
      change 4 * w 2 * Dq.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 -
        4 * w 2 * D0.H13 (w 1) (yFn w) / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2 = _
      ring
    rw [heq]
    exact h_H13.mul_left (((contDiffOn_const.mul hX).div (hp.pow 2) hp2_ne))
  have h_g22 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 2 -
        extremalKerrPolarMetric4 isNorth a₀ w 2 2) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 2 -
          extremalKerrPolarMetric4 isNorth a₀ w 2 2) =
        fun w =>
          (4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
            (Dq.H33 (w 1) (yFn w) - D0.H33 (w 1) (yFn w)) +
          (8 * (w 2) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
            ((if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
              (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
      ext w
      change ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H33 (w 1) (yFn w) + (2 * (w 2) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w))) +
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) -
        ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (D0.H33 (w 1) (yFn w) + (2 * (w 2) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) +
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) = _
      have hp0 := one_add_sq_add_sq_ne_zero (w 2) (w 3)
      field_simp [hp0]; ring
    rw [heq]
    exact (h_H33.mul_left (contDiffOn_const.div (hp.pow 2) hp2_ne)).add
      (h_Q.mul_left ((contDiffOn_const.mul (hX.pow 2)).div (hp.pow 3) hp3_ne))
  have h_g23 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 2 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 2 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 2 3) =
        fun w => (8 * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
          ((if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
            (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
      ext w
      change ((8 * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
          (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
          (16 * poleSign isNorth * ((w 2) ^ 2 - (w 3) ^ 2) /
            (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) -
        ((8 * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
          (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w)) -
          (16 * poleSign isNorth * ((w 2) ^ 2 - (w 3) ^ 2) /
            (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) = _
      ring
    rw [heq]
    exact h_Q.mul_left (((contDiffOn_const.mul hX).mul hY).div (hp.pow 3) hp3_ne)
  have h_g33 : HasCoord1PowFactorOn (k + 1) Ω (fun w =>
      distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 3 3 -
        extremalKerrPolarMetric4 isNorth a₀ w 3 3) := by
    have heq : (fun w =>
        distortedExtremalKerrPolarMetric4 isNorth a₀ N q w 3 3 -
          extremalKerrPolarMetric4 isNorth a₀ w 3 3) =
        fun w =>
          (4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
            (Dq.H33 (w 1) (yFn w) - D0.H33 (w 1) (yFn w)) +
          (8 * (w 3) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 3) *
            ((if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w)) -
              (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) := by
      ext w
      change ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (Dq.H33 (w 1) (yFn w) + (2 * (w 3) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then Dq.Qpos (w 1) (yFn w) else Dq.Qneg (w 1) (yFn w))) -
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) -
        ((4 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 2) *
          (D0.H33 (w 1) (yFn w) + (2 * (w 3) ^ 2 / (1 + ((w 2) ^ 2 + (w 3) ^ 2))) *
            (if isNorth then D0.Qpos (w 1) (yFn w) else D0.Qneg (w 1) (yFn w))) -
          (32 * poleSign isNorth * w 2 * w 3 / (1 + ((w 2) ^ 2 + (w 3) ^ 2)) ^ 4) * 0) = _
      have hp0 := one_add_sq_add_sq_ne_zero (w 2) (w 3)
      field_simp [hp0]; ring
    rw [heq]
    exact (h_H33.mul_left (contDiffOn_const.div (hp.pow 2) hp2_ne)).add
      (h_Q.mul_left ((contDiffOn_const.mul (hY.pow 2)).div (hp.pow 3) hp3_ne))
  fin_cases μ <;> fin_cases ν
  · exact h_F00
  · exact h_F01
  · exact h_g02
  · exact h_g03
  · exact h_F01
  · exact h_F11
  · exact h_g12
  · exact h_g13
  · exact h_g02
  · exact h_g12
  · exact h_g22
  · exact h_g23
  · exact h_g03
  · exact h_g13
  · exact h_g23
  · exact h_g33

/-- Cylindrical `(v, r, y, φ)` counterpart of `distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr`
at every horizon point `x ∈ nhekHorizon4` (`x 1 = 0 ∧ |x 2| < 1`). -/
theorem distortedExtremalKerrMetric4_iteratedFDeriv_eq_kerr
    (k : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) {q : ℕ → ℝ}
    (hq : ∀ m ∈ Finset.Icc 2 (k + 2), q m = 0)
    {x : Vec4} (hx : x ∈ nhekHorizon4) {j : ℕ} (hj : j ≤ k) (μ ν : Fin 4) :
    iteratedFDeriv ℝ j (fun w => distortedExtremalKerrMetric4 a₀ N q w μ ν) x =
      iteratedFDeriv ℝ j (fun w => extremalKerrMetric4 a₀ w μ ν) x := by
  let Ω : Set Vec4 :=
    distortedExtremalKerrDomain4 a₀ N q ∩ distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0)
  have hΩ_open : IsOpen Ω :=
    (isOpen_distortedExtremalKerrDomain4 a₀ N q).inter
      (isOpen_distortedExtremalKerrDomain4 a₀ 2 (fun _ => 0))
  have hx_Ω : x ∈ Ω :=
    ⟨nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx,
     nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ 2 (fun _ => 0) hx⟩
  have hcd_q := (contDiffOn_distortedExtremalKerrMetric4 a₀ N q μ ν).mono
    (Set.inter_subset_left : Ω ⊆ _)
  have hcd_0 := (contDiffOn_distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) μ ν).mono
    (Set.inter_subset_right : Ω ⊆ _)
  refine iteratedFDeriv_eq_of_hasCoord1PowFactorOn k hΩ_open hcd_q hcd_0 ?_ hx_Ω hx.1 hj
  let yFn : Vec4 → ℝ := fun w => w 2
  have hy_cd : ContDiff ℝ (⊤ : ℕ∞) yFn := contDiff_coord4 2
  have hDen_ne : ∀ w ∈ Ω,
      dekDen a₀ N q (w 1) (yFn w) ≠ 0 ∧ dekDen a₀ 2 (fun _ => 0) (w 1) (yFn w) ≠ 0 := by
    intro w ⟨hw1, hw0⟩
    have hb1 : 0 < dekBs a₀ N q (w 1) (w 2) := by
      rw [dekBs_eq_distortedExtremalKerrB]; exact hw1.2
    have hb0 : 0 < dekBs a₀ 2 (fun _ => 0) (w 1) (w 2) := by
      rw [dekBs_eq_distortedExtremalKerrB]; exact hw0.2
    exact ⟨ne_of_gt (mul_pos (dekEUs_pos N q _ _) hb1),
           ne_of_gt (mul_pos (dekEUs_pos 2 (fun _ => 0) _ _) hb0)⟩
  rcases hasRPowFactor2D_dek_diffs k a₀ N hq with
    ⟨hEUs_d, hDen_d, hF00_d, hF01_d, hF11_d, hF03_d, hF13_d, hF33_d, hBEV_d, _, _, _, _, _⟩
  have hDen_q : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekDen a₀ N q p.1 p.2) :=
    contDiff_dekDen a₀ N q
  have hDen_0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekDen a₀ 2 (fun _ => 0) p.1 p.2) :=
    contDiff_dekDen a₀ 2 (fun _ => 0)
  have h22_den_d : HasRPowFactor2D (k + 1) (fun r y =>
      dekEUs N q r y * (1 - y ^ 2) - dekEUs 2 (fun _ => 0) r y * (1 - y ^ 2)) := by
    have heq : (fun r y =>
        dekEUs N q r y * (1 - y ^ 2) - dekEUs 2 (fun _ => 0) r y * (1 - y ^ 2)) =
        fun r y => (dekEUs N q r y - dekEUs 2 (fun _ => 0) r y) * (1 - y ^ 2) := by
      ext r y; ring
    rw [heq]; exact hEUs_d.mul_right (by fun_prop)
  have h22_ne : ∀ w ∈ Ω,
      dekEUs N q (w 1) (yFn w) * (1 - (yFn w) ^ 2) ≠ 0 ∧
      dekEUs 2 (fun _ => 0) (w 1) (yFn w) * (1 - (yFn w) ^ 2) ≠ 0 := by
    intro w ⟨hw1, _⟩
    have hlt := abs_lt.mp hw1.1
    have h1my2 : 1 - (w 2) ^ 2 ≠ 0 := ne_of_gt (by nlinarith)
    exact ⟨mul_ne_zero (ne_of_gt (dekEUs_pos N q _ _)) h1my2,
           mul_ne_zero (ne_of_gt (dekEUs_pos 2 (fun _ => 0) _ _)) h1my2⟩
  have hzero : HasCoord1PowFactorOn (k + 1) Ω (fun _ => (0 : ℝ) - 0) := by
    simpa [sub_self] using HasCoord1PowFactorOn.zero (k + 1) Ω
  have h00 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF00_d hDen_d
    (contDiff_dekF00 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h01 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF01_d hDen_d
    (contDiff_dekF01 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h11 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF11_d hDen_d
    (contDiff_dekF11 a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h03 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF03_d hDen_d
    (contDiff_dekF03_2d a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h13 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF13_d hDen_d
    (contDiff_dekF13_2d a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have h33 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hF33_d hDen_d
    (contDiff_dekF33_2d a₀ 2 (fun _ => 0)) hDen_q hDen_0 hDen_ne
  have hbs0 := contDiff_dekBs a₀ 2 (fun _ => 0)
  have hevs0 := contDiff_dekEVs 2 (fun _ => 0)
  have heusq := contDiff_dekEUs N q
  have heus0 := contDiff_dekEUs 2 (fun _ => 0)
  have h22 := HasCoord1PowFactorOn.of_quot2D yFn hy_cd hBEV_d h22_den_d
    (by fun_prop) (by fun_prop) (by fun_prop) h22_ne
  fin_cases μ <;> fin_cases ν <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      distortedExtremalKerrMetric4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  · exact h00
  · exact h01
  · exact hzero
  · exact h03
  · exact h01
  · exact h11
  · exact hzero
  · exact h13
  · exact hzero
  · exact hzero
  · exact h22
  · exact hzero
  · exact h03
  · exact h13
  · exact hzero
  · exact h33

/-- **Main Synthesis Theorem — Arbitrary-`C^k` Horizon-Jet Indistinguishability and Unmarked Local
Non-Isometry to Extremal Kerr Across All of `S²`**:
For every differentiation order `k : ℕ`, Kerr rotation scale `a₀ > 0`, cutoff `N ≥ k + 3`, and
multipole sequence `q : ℕ → ℝ` whose lower multipoles `q_2 = ⋯ = q_{k+2} = 0` vanish while at
least one higher multipole `q_n ≠ 0` (`k + 3 ≤ n ≤ N`) is nonzero:
1. **Smooth two-sided `S²` pure-vacuum collar & degenerate (`κ = 0`) Killing horizon**: There exists
   `r_star > 0` such that on both North (`b = true`) and South (`b = false`) stereographic polar
   charts `{z ∈ ℝ⁴ | |z 1| < r_star}` covering all of `S²` (including both poles `(v, 0, 0, 0)`),
   `distortedExtremalKerrPolarMetric4 b a₀ N q` is a smooth `C^∞` 4D Lorentzian pure-vacuum
   (`SatisfiesEinsteinVacuum4`) spacetime with smooth degenerate (`κ = 0`) Killing horizon
   `{z 1 = 0}` (`IsDegenerateKillingHorizon4`), glued smoothly across `{X² + Y² ≠ 0}` via
   `pullbackSym2_4 stereoTransition4`.
2. **Exact `C^k` 4D spacetime jet coincidence with extremal Kerr everywhere on `S²`**: At every
   horizon point `z : Vec4` with `z 1 = 0` on both charts `b : Bool` (including North and South
   poles), for every order `j ≤ k` and every matrix component `μ, ν : Fin 4`,
   `iteratedFDeriv ℝ j (distortedExtremalKerrPolarMetric4 b a₀ N q · μ ν) z =
    iteratedFDeriv ℝ j (extremalKerrPolarMetric4 b a₀ · μ ν) z`.
3. **Unmarked local `C^m` (`2 ≤ m ≤ ∞`) non-isometry to extremal Kerr around every point of `S²`**:
   Around every horizon point `z₀` (`z₀ 1 = 0`) on either chart `b₁ : Bool` (including North and
   South poles), no unmarked local `C^m` (`(2 : ℕ∞) ≤ m`, orientation-preserving or
   orientation-reversing, with zero Killing-field, horizon, coordinate-fixing, or real-analyticity
   assumptions) diffeomorphism-isometry exists to `extremalKerrPolarMetric4 b₂ a₀` on either chart
   `b₂ : Bool`. -/
theorem extremal_kerr_ck_jet_indistinguishable_unmarked_nonisometry
    (k : ℕ) {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : k + 3 ≤ N) {q : ℕ → ℝ}
    (hq_low : ∀ m ∈ Finset.Icc 2 (k + 2), q m = 0)
    (hq_high : ∃ n ∈ Finset.Icc (k + 3) N, q n ≠ 0) :
    (∃ r_star : ℝ, 0 < r_star ∧
      (∀ b : Bool,
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrPolarMetric4 b a₀ N q)
          {z : Vec4 | |z 1| < r_star} ∧
        IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 b a₀ N q)
          horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0}) ∧
      (∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
        pullbackSym2_4 stereoTransition4 (distortedExtremalKerrPolarMetric4 false a₀ N q) z =
          distortedExtremalKerrPolarMetric4 true a₀ N q z)) ∧
    (∀ (b : Bool) (z : Vec4), z 1 = 0 → ∀ j ≤ k, ∀ μ ν : Fin 4,
      iteratedFDeriv ℝ j (fun w => distortedExtremalKerrPolarMetric4 b a₀ N q w μ ν) z =
        iteratedFDeriv ℝ j (fun w => extremalKerrPolarMetric4 b a₀ w μ ν) z) ∧
    (∀ (b₁ b₂ : Bool) (m : ℕ∞), (2 : ℕ∞) ≤ m →
      ∀ (z₀ : Vec4), z₀ 1 = 0 →
      ∀ (U₁ U₂ : Set Vec4), z₀ ∈ U₁ →
        U₁ ⊆ distortedExtremalKerrPolarDomain4 b₁ a₀ N q →
        U₂ ⊆ extremalKerrPolarDomain4 b₂ a₀ →
      ∀ (ψ : Vec4 → Vec4),
        ¬ IsLocalIsometry4 m
            (distortedExtremalKerrPolarMetric4 b₁ a₀ N q)
            (extremalKerrPolarMetric4 b₂ a₀) U₁ U₂ ψ) := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨r_star, hr_pos, hpol, _, _, htrans⟩ :=
      exists_polarCollar_distortedExtremalKerr ha₀ N q
    exact ⟨r_star, hr_pos, hpol, htrans⟩
  · intro b z hz j hj μ ν
    exact distortedExtremalKerrPolarMetric4_iteratedFDeriv_eq_kerr k b ha₀ N hq_low hz hj μ ν
  · intro b₁ b₂ m hm z₀ hz₀ U₁ U₂ hz₀_mem hU₁ hU₂ ψ
    rcases hq_high with ⟨n₀, hn₀_mem, hqn₀⟩
    rcases Finset.mem_Icc.mp hn₀_mem with ⟨hn₀_lo, hn₀_hi⟩
    have hn₀_Icc : n₀ ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨by omega, hn₀_hi⟩
    have hN2 : 2 ≤ N := by omega
    have h0_eq : extremalKerrPolarMetric4 b₂ a₀ =
        distortedExtremalKerrPolarMetric4 b₂ a₀ N (fun _ => 0) := by
      ext z μ ν
      have h0_pot : ∀ (M : ℕ) (r y : ℝ),
          weylReducedU M (fun _ => 0) r y = 0 ∧
          weylReducedV M (fun _ => 0) r y = 0 ∧
          weylReducedPhi M (fun _ => 0) r y = 0 ∧
          weylReducedSigma M (fun _ => 0) r y = 0 := fun M r y => by
        simp [weylReducedU, weylReducedV, weylReducedPhi, weylReducedSigma]
      have h0_sh : ∀ M, dekSh M (fun _ => 0) = fun _ _ => 0 := fun M => by
        ext r y; unfold dekSh; rw [(h0_pot M r y).2.2.1]; ring
      have h0_ch : ∀ M, dekCh M (fun _ => 0) = fun _ _ => 2 := fun M => by
        ext r y; unfold dekCh; rw [(h0_pot M r y).2.2.1]; simp; norm_num
      have h0_up : ∀ M, dekUp M (fun _ => 0) = fun _ _ => 0 := fun M => by
        ext r y; unfold dekUp; rw [(h0_pot M r y).1]; ring
      have h0_vp : ∀ M, dekVp M (fun _ => 0) = fun _ _ => 0 := fun M => by
        ext r y; unfold dekVp; rw [(h0_pot M r y).2.1]; ring
      have h0_sig : ∀ M, weylReducedSigma M (fun _ => 0) = fun _ _ => 0 := fun M => by
        ext r y; exact (h0_pot M r y).2.2.2
      have h0_da3 : ∀ M, dekDA3 a₀ M (fun _ => 0) = dekDA3 a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekDA3; rw [h0_sh M, h0_sh 2, h0_sig M, h0_sig 2]
      have h0_db : ∀ M, dekDB a₀ M (fun _ => 0) = dekDB a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekDB; rw [h0_sh M, h0_sh 2, h0_ch M, h0_ch 2, h0_sig M, h0_sig 2]
      have h0_dct : ∀ M, dekDCt a₀ M (fun _ => 0) = dekDCt a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekDCt; rw [h0_sh M, h0_sh 2, h0_ch M, h0_ch 2, h0_sig M, h0_sig 2]
      have h0_ddt : ∀ M, dekDDt a₀ M (fun _ => 0) = dekDDt a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekDDt; rw [h0_sh M, h0_sh 2, h0_ch M, h0_ch 2, h0_sig M, h0_sig 2]
      have h0_eus : ∀ M, dekEUs M (fun _ => 0) = dekEUs 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekEUs; rw [h0_up M, h0_up 2]
      have h0_evs : ∀ M, dekEVs M (fun _ => 0) = dekEVs 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekEVs; rw [h0_vp M, h0_vp 2]
      have h0_bs : ∀ M, dekBs a₀ M (fun _ => 0) = dekBs a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekBs; rw [h0_db M]
      have h0_den : ∀ M, dekDen a₀ M (fun _ => 0) = dekDen a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekDen; rw [h0_eus M, h0_bs M]
      have h0_cct : ∀ M, dekCombCt a₀ M (fun _ => 0) = dekCombCt a₀ 2 (fun _ => 0) := fun M => by
        ext r y; unfold dekCombCt; rw [h0_eus M, h0_dct M, h0_up M, h0_up 2]
      have h0_f00 : dekF00 a₀ N (fun _ => 0) = dekF00 a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekF00; rw [h0_ddt N]
      have h0_f01 : dekF01 a₀ N (fun _ => 0) = dekF01 a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekF01; rw [h0_ddt N, h0_cct N]
      have h0_f03 : dekF03 a₀ N (fun _ => 0) = dekF03 a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekF03; rw [h0_ddt N, h0_cct N]
      have h0_f11 : dekF11 a₀ N (fun _ => 0) = dekF11 a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekF11
        rw [h0_ddt N, h0_da3 N, h0_eus N, h0_db N, h0_evs N, h0_vp N, h0_vp 2,
          h0_cct N, h0_up N, h0_up 2]
      have h0_f13 : dekF13 a₀ N (fun _ => 0) = dekF13 a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekF13; rw [h0_ddt N, h0_eus N, h0_da3 N, h0_up N, h0_up 2, h0_cct N]
      have h0_f33 : dekF33 a₀ N (fun _ => 0) = dekF33 a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekF33; rw [h0_ddt N, h0_eus N, h0_da3 N, h0_up N, h0_up 2, h0_cct N]
      have h0_cone : dekConeDelta a₀ N (fun _ => 0) = dekConeDelta a₀ 2 (fun _ => 0) := by
        ext r y; unfold dekConeDelta; rw [h0_bs N, h0_evs N, h0_f33]
      have hdata : distortedExtremalKerrPolarData4 a₀ N (fun _ => 0) =
          distortedExtremalKerrPolarData4 a₀ 2 (fun _ => 0) := by
        unfold distortedExtremalKerrPolarData4
        simp only [h0_f00, h0_f01, h0_f11, h0_f03, h0_f13, h0_f33, h0_bs N, h0_evs N,
          h0_den N, h0_cone]
      unfold extremalKerrPolarMetric4 distortedExtremalKerrPolarMetric4
      rw [hdata]
    have hdom_eq : extremalKerrPolarDomain4 b₂ a₀ =
        distortedExtremalKerrPolarDomain4 b₂ a₀ N (fun _ => 0) := by
      unfold extremalKerrPolarDomain4 distortedExtremalKerrPolarDomain4
      have h0_bs : dekBs a₀ N (fun _ => 0) = dekBs a₀ 2 (fun _ => 0) := by
        ext r y
        have hp : weylReducedPhi N (fun _ => 0) r y = 0 ∧
            weylReducedPhi 2 (fun _ => 0) r y = 0 ∧
            weylReducedSigma N (fun _ => 0) r y = 0 ∧
            weylReducedSigma 2 (fun _ => 0) r y = 0 := by
          simp [weylReducedPhi, weylReducedSigma]
        unfold dekBs dekDB dekSh dekCh
        rw [hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]
      rw [h0_bs]
    rw [h0_eq]
    rw [hdom_eq] at hU₂
    exact distortedExtremalKerrPolarMetric4_not_unmarked_isometric b₁ b₂ hm ha₀ hN2
      ⟨n₀, hn₀_Icc, hqn₀⟩ ⟨n₀, hn₀_Icc, by simpa using hqn₀⟩
      hz₀ hz₀_mem hU₁ hU₂ ψ

end TruthMines.BlackHoleUniqueness
