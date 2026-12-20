module

public import TruthMines.LukMoschidisProblem22.FunctionSpaces
public import TruthMines.LukMoschidisProblem22.NesterWittenIdentity
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Borderline-`L²` Sen–Witten Dirac coercivity, Friedrichs regularity, and parallel spinor basis

Pure Lean 4 (`0 sorry`, `0 native_decide`) analytical core establishing existence, uniqueness, and
`C³` smoothness of a global `8`-element `∇̂`-parallel spacetime spinor basis
`ψ^{(A)} = e_A + φ^{(A)}` (`A ∈ Fin 8`, `φ^{(A)} ∈ L⁶(ℝ³; ℝ⁸)`, `∂φ^{(A)} ∈ L²(ℝ³)`) for every
`C³ × C²` 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` satisfying
`g₀ - I₃ ∈ C⁰₀(ℝ³) ∩ L²(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`:

1. **Radial cutoffs, Friedrichs mollifiers, and `L²_loc` / `L⁶_loc` convolution estimates**
   (`radCutoff3`, `mollifier3`, `mollifyScalar3`, polynomial `L³–L⁶–L²` Young bounds, and annular
   `R⁻¹ ‖φ‖_{L²(A_R)} → 0` decay for `φ ∈ L⁶(ℝ³)`).
2. **Friedrichs mollifier commutator lemma (`L²_loc → H¹_loc`) and cone-averaged Grönwall
   uniqueness**: every `L²_loc` weak solution `w` of `𝒟̂ w = 0` satisfies
   `‖𝒟̂(ρ_ε ⋆ w)‖_{L²(B_{2R})} → 0` as `ε → 0⁺` (giving interior `H¹_loc` Caccioppoli control prior
   to annular cutoff), and if `w ∈ L²(ℝ³; ℝ⁸)` or `w ∈ L⁶(ℝ³; ℝ⁸)` then `∇̂(ρ_ε ⋆ w) → 0` in
   `L²_loc` and cone-averaged 1D Grönwall integration along rays `x + s • z` (`1/2 ≤ ‖z‖ ≤ 1`,
   `s ∈ [0, T]`, `T → ∞`) forces `w = 0` a.e. on `ℝ³`.
3. **Coercivity on the completed homogeneous gradient Hilbert space `𝒢` and Lax–Milgram existence**:
   Rellich precompactness on balls (via mollified finite `ε`-nets), exterior `L³ · L⁶ ↪ L²`
   smallness (`M_j ∈ L² ∩ L³`), and `ker_weak(𝒟̂) ∩ L⁶ = {0}` yield
   `∫ volForm3 · ‖𝒟̂(φ_g, g)‖² ≥ c_* ‖g‖²` on `𝒢`, solving `𝒟̂(e_A + φ^{(A)}) ∈ ker_weak(𝒟̂) ∩ L² = {0}`.
4. **Borderline-`L²` cutoff Nester–Witten vanishing and `C³` parallel-spinor bootstrap**:
   applying `nester_witten_vacuum_cutoff_integral` to `e_A + ρ_ε ⋆ φ^{(A)}` (`(e_b e₀)_{AA} = 0`,
   `(∂_i ∂_j χ_R) N^{ij} = 0`, and `g₀ - I₃ ∈ L²(ℝ³)` killing the linear ADM boundary flux as
   `O(R^{-1/2}) ‖g₀ - I₃‖_{L²} → 0`) proves `∇̂(e_A + φ^{(A)}) = 0` a.e., and radial/mollifier
   bootstrapping promotes `e_A + φ^{(A)}` to a classical `C³` parallel spinor basis.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff Convolution ENNReal Real Topology

namespace TruthMines.LukMoschidisProblem22

open TruthMines.VacuumTrappedSurfaces

/-! ### 1. Algebraic `L³–L⁶–L²` Young inequalities and `L⁶` annular decay on `ℝ³` -/

private lemma cliffBoostZ_diag_zero : ∀ (b : Fin 3) (A : Fin 8), cliffBoostZ b A A = 0 := by
  decide

lemma cliffBoost_diag_zero (b : Fin 3) (A : Fin 8) : cliffBoost b A A = 0 := by
  rw [cliffBoost_eq_map]
  simpa [RingHom.mapMatrix_apply, Matrix.map_apply] using
    congrArg (Int.cast : ℤ → ℝ) (cliffBoostZ_diag_zero b A)

lemma dotProduct_basis_cliffBoost_self (b : Fin 3) (A : Fin 8) :
    dotProduct (Pi.single A (1 : ℝ) : Spinor8)
      ((cliffBoost b).mulVec (Pi.single A (1 : ℝ))) = 0 := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply, cliffBoost_diag_zero]

lemma sq_le_eta_add_pow6_div_sq (a : ℝ) {η : ℝ} (hη : 0 < η) :
    a ^ 2 ≤ η + a ^ 6 / η ^ 2 := by
  have hnn : 0 ≤ a ^ 6 / η ^ 2 := div_nonneg (by positivity) (sq_nonneg η)
  by_cases hle : a ^ 2 ≤ η
  · linarith
  · have hgt : η < a ^ 2 := lt_of_not_ge hle
    have hsq_gt : η ^ 2 < (a ^ 2) ^ 2 := pow_lt_pow_left₀ hgt (le_of_lt hη) two_ne_zero
    have hmul : a ^ 2 * η ^ 2 ≤ a ^ 6 := by
      have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
      calc a ^ 2 * η ^ 2 ≤ a ^ 2 * (a ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (le_of_lt hsq_gt) ha2
        _ = a ^ 6 := by ring
    have hdiv : a ^ 2 ≤ a ^ 6 / η ^ 2 := (le_div_iff₀ (sq_pos_of_pos hη)).mpr hmul
    linarith

lemma three_mul_sq_mul_sq_le {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    3 * u ^ 2 * v ^ 2 ≤ 2 * u ^ 3 + v ^ 6 := by
  have hid : (2 * u ^ 3 + v ^ 6) - 3 * u ^ 2 * v ^ 2 = (u - v ^ 2) ^ 2 * (2 * u + v ^ 2) := by
    ring
  have hnn : 0 ≤ (u - v ^ 2) ^ 2 * (2 * u + v ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

lemma memLp_two_mul_of_memLp_three_six {M φ : Vec3 → ℝ}
    (hM : MemLp M 3 (volume : Measure Vec3))
    (hφ : MemLp φ 6 (volume : Measure Vec3)) :
    MemLp (fun x => M x * φ x) 2 (volume : Measure Vec3) := by
  have hM3 : Integrable (fun x : Vec3 => |M x| ^ 3) volume := by
    have h := hM.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using h
  have hφ6 : Integrable (fun x : Vec3 => (φ x) ^ 6) volume := by
    have h := hφ.integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    have habs2 : |φ x| ^ 2 = (φ x) ^ 2 := sq_abs (φ x)
    calc |φ x| ^ 6 = (|φ x| ^ 2) ^ 3 := by ring
      _ = ((φ x) ^ 2) ^ 3 := by rw [habs2]
      _ = (φ x) ^ 6 := by ring
  have hmeas : AEStronglyMeasurable (fun x : Vec3 => M x * φ x) volume :=
    hM.aestronglyMeasurable.mul hφ.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  have hdom : Integrable (fun x : Vec3 => (2 / 3 : ℝ) * |M x| ^ 3 + (1 / 3 : ℝ) * (φ x) ^ 6)
      volume :=
    (hM3.const_mul (2 / 3)).add (hφ6.const_mul (1 / 3))
  refine hdom.mono' (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
  have h3 := three_mul_sq_mul_sq_le (abs_nonneg (M x)) (φ x)
  rw [sq_abs] at h3
  linarith
/-- Exterior `L³ · L⁶ ↪ L²` smallness on `C¹_c(ℝ³)`: for every `M ∈ L³(ℝ³)` and `ε > 0`, there
exists `R₀ ≥ 1` such that `∫_{‖x‖ ≥ R₀} (M(x) u(x))² dx ≤ ε · ∑_a ∫_{ℝ³} (∂_a u(x))² dx` for all
compactly supported `C¹` functions `u : ℝ³ → ℝ`. -/
lemma exterior_l3_l6_to_l2_bound {M : Vec3 → ℝ}
    (hM : MemLp M 3 (volume : Measure Vec3))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R0 : ℝ, 1 ≤ R0 ∧
      ∀ {u : Vec3 → ℝ}, ContDiff ℝ 1 u → HasCompactSupport u →
        (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (M x * u x) ^ 2) ≤
          ε * ∑ a : Fin 3, ∫ x : Vec3, (pderiv3 a u x) ^ 2 := by
  have hM3 : Integrable (fun x : Vec3 => |M x| ^ 3) volume := by
    have h := hM.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using h
  -- Tail convergence `∫_{‖x‖ ≥ n} |M x|³ → 0` along `n : ℕ`
  have htail :
      Tendsto (fun n : ℕ => ∫ x : Vec3, (Metric.ball (0 : Vec3) (n : ℝ))ᶜ.indicator
        (fun y => |M y| ^ 3) x) atTop (nhds 0) := by
    have hlim :
        Tendsto (fun n : ℕ => ∫ x : Vec3, (Metric.ball (0 : Vec3) (n : ℝ))ᶜ.indicator
          (fun y => |M y| ^ 3) x) atTop (nhds (∫ _x : Vec3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |M x| ^ 3)
        (fun n => hM3.aestronglyMeasurable.indicator measurableSet_ball.compl)
        hM3 (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · by_cases hx : x ∈ (Metric.ball (0 : Vec3) (n : ℝ))ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
      · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hlt : ‖x‖ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have hx_ball : x ∈ Metric.ball (0 : Vec3) (n : ℝ) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        exact (Set.indicator_of_notMem (by simpa using hx_ball) _).symm
    simpa only [integral_zero] using hlim
  let lam : ℝ := Real.sqrt (8192 / (3 * ε)) + 1
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hlam_sq : 4096 / (3 * lam ^ 2) ≤ ε / 2 := by
    have hge : Real.sqrt (8192 / (3 * ε)) ≤ lam := by dsimp [lam]; linarith
    have hsq_ge : 8192 / (3 * ε) ≤ lam ^ 2 := by
      calc 8192 / (3 * ε) = (Real.sqrt (8192 / (3 * ε))) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ lam ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
    have hmul : 8192 ≤ lam ^ 2 * (3 * ε) :=
      (div_le_iff₀ (show 0 < 3 * ε by positivity)).mp hsq_ge
    rw [div_le_iff₀ (show 0 < 3 * lam ^ 2 by positivity)]
    linarith
  have htarget_pos : 0 < (3 * ε) / (4 * lam) := div_pos (by positivity) (by positivity)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htail) ((3 * ε) / (4 * lam)) htarget_pos
  let R0 : ℝ := (N1 : ℝ) + 1
  refine ⟨R0, by dsimp [R0]; linarith [Nat.cast_nonneg (α := ℝ) N1], fun {u} hu hcpt => ?_⟩
  have hE3_lt :
      (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, |M x| ^ 3) ≤ (3 * ε) / (4 * lam) := by
    have hd := hN1 (N1 + 1) (Nat.le_succ N1)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun x =>
        Set.indicator_nonneg (fun _ _ => by positivity) x),
      integral_indicator measurableSet_ball.compl, Nat.cast_add, Nat.cast_one] at hd
    exact le_of_lt hd
  let S : ℝ := ∑ a : Fin 3, ∫ x : Vec3, (pderiv3 a u x) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _
  obtain ⟨hu_L6, hu6_le⟩ := memLp_six_and_norm_le_of_compactSupport_grad_L2_3 hu hcpt
  by_cases hS0 : S = 0
  · have hu6_0 : (∫ x : Vec3, (u x) ^ 6) ≤ 0 := by
      calc (∫ x : Vec3, (u x) ^ 6) ≤ 4096 * S ^ 3 := hu6_le
        _ = 0 := by rw [hS0]; ring
    have hu6_int : Integrable (fun x : Vec3 => (u x) ^ 6) volume :=
      (hu.continuous.pow 6).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hcpt.isCompact fun x hx => by
          change (u x) ^ 6 = 0
          rw [image_eq_zero_of_notMem_tsupport hx]; ring)
    have hu6_eq0 : (∫ x : Vec3, (u x) ^ 6) = 0 :=
      le_antisymm hu6_0 (integral_nonneg fun _ => by positivity)
    have hae0 : (fun x : Vec3 => (u x) ^ 6) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
        hu6_int).mp hu6_eq0
    have hMu0 : (fun x : Vec3 => (M x * u x) ^ 2) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) R0)ᶜ]
        0 := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hae0] with x hx
      dsimp only [Pi.zero_apply] at hx ⊢
      have hu0 : u x = 0 := eq_zero_of_pow_eq_zero hx
      rw [hu0]; ring
    rw [integral_eq_zero_of_ae hMu0]
    change (0 : ℝ) ≤ ε * S
    rw [hS0, mul_zero]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    have hMu_int : IntegrableOn (fun x : Vec3 => (M x * u x) ^ 2)
        (Metric.ball (0 : Vec3) R0)ᶜ volume :=
      ((memLp_two_mul_of_memLp_three_six hM hu_L6).integrable_sq).integrableOn
    have hu6_int : Integrable (fun x : Vec3 => (u x) ^ 6) volume :=
      (hu.continuous.pow 6).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hcpt.isCompact fun x hx => by
          change (u x) ^ 6 = 0
          rw [image_eq_zero_of_notMem_tsupport hx]; ring)
    have hpw : ∀ x : Vec3,
        (M x * u x) ^ 2 ≤
          ((2 * lam * S) / 3) * |M x| ^ 3 + (1 / (3 * lam ^ 2 * S ^ 2)) * (u x) ^ 6 := by
      intro x
      have h3 := three_mul_sq_mul_sq_le
        (mul_nonneg (le_of_lt hlam_pos) (abs_nonneg (M x))) (u x / Real.sqrt S)
      have hsqS : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt (le_of_lt hS_pos)
      have hpow6 : (u x / Real.sqrt S) ^ 6 = (u x) ^ 6 / S ^ 3 := by
        calc (u x / Real.sqrt S) ^ 6 = (u x) ^ 6 / ((Real.sqrt S) ^ 2) ^ 3 := by ring
          _ = (u x) ^ 6 / S ^ 3 := by rw [hsqS]
      have hpow2 : (lam * |M x|) ^ 2 * (u x / Real.sqrt S) ^ 2 =
          (lam ^ 2 / S) * (M x * u x) ^ 2 := by
        calc (lam * |M x|) ^ 2 * (u x / Real.sqrt S) ^ 2
            = lam ^ 2 * |M x| ^ 2 * ((u x) ^ 2 / (Real.sqrt S) ^ 2) := by ring
          _ = (lam ^ 2 / S) * (M x * u x) ^ 2 := by rw [sq_abs, hsqS]; ring
      have hpow3 : (lam * |M x|) ^ 3 = lam ^ 3 * |M x| ^ 3 := by ring
      rw [mul_assoc, hpow2, hpow3, hpow6] at h3
      have hpos_fac : 0 < S / (3 * lam ^ 2) := div_pos hS_pos (by positivity)
      have hmul := mul_le_mul_of_nonneg_left h3 (le_of_lt hpos_fac)
      have hL : (S / (3 * lam ^ 2)) * (3 * ((lam ^ 2 / S) * (M x * u x) ^ 2)) =
          (M x * u x) ^ 2 := by
        field_simp [ne_of_gt hS_pos, ne_of_gt hlam_pos]
      have hR : (S / (3 * lam ^ 2)) * (2 * (lam ^ 3 * |M x| ^ 3) + (u x) ^ 6 / S ^ 3) =
          ((2 * lam * S) / 3) * |M x| ^ 3 + (1 / (3 * lam ^ 2 * S ^ 2)) * (u x) ^ 6 := by
        field_simp [ne_of_gt hS_pos, ne_of_gt hlam_pos]
      rwa [hL, hR] at hmul
    have hrhs_int : IntegrableOn
        (fun x : Vec3 =>
          ((2 * lam * S) / 3) * |M x| ^ 3 + (1 / (3 * lam ^ 2 * S ^ 2)) * (u x) ^ 6)
        (Metric.ball (0 : Vec3) R0)ᶜ volume :=
      ((hM3.const_mul _).add (hu6_int.const_mul _)).integrableOn
    have hint_le :
        (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (M x * u x) ^ 2) ≤
          ((2 * lam * S) / 3) * (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, |M x| ^ 3) +
          (1 / (3 * lam ^ 2 * S ^ 2)) * (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (u x) ^ 6) := by
      calc (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (M x * u x) ^ 2)
          ≤ ∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
              (((2 * lam * S) / 3) * |M x| ^ 3 + (1 / (3 * lam ^ 2 * S ^ 2)) * (u x) ^ 6) :=
            setIntegral_mono hMu_int hrhs_int hpw
        _ = _ := by
            rw [integral_add (hM3.const_mul _).integrableOn (hu6_int.const_mul _).integrableOn,
              integral_const_mul, integral_const_mul]
    have hu6_sub :
        (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (u x) ^ 6) ≤ 4096 * S ^ 3 :=
      le_trans (setIntegral_le_integral hu6_int (Eventually.of_forall fun _ => by positivity))
        hu6_le
    have h1 : ((2 * lam * S) / 3) * (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, |M x| ^ 3) ≤
        (ε / 2) * S := by
      calc ((2 * lam * S) / 3) * (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, |M x| ^ 3)
          ≤ ((2 * lam * S) / 3) * ((3 * ε) / (4 * lam)) :=
            mul_le_mul_of_nonneg_left hE3_lt (by positivity)
        _ = (ε / 2) * S := by field_simp [ne_of_gt hlam_pos]; ring
    have h2 : (1 / (3 * lam ^ 2 * S ^ 2)) * (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (u x) ^ 6) ≤
        (ε / 2) * S := by
      calc (1 / (3 * lam ^ 2 * S ^ 2)) * (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (u x) ^ 6)
          ≤ (1 / (3 * lam ^ 2 * S ^ 2)) * (4096 * S ^ 3) :=
            mul_le_mul_of_nonneg_left hu6_sub (by positivity)
        _ = (4096 / (3 * lam ^ 2)) * S := by field_simp [ne_of_gt hS_pos]
        _ ≤ (ε / 2) * S := mul_le_mul_of_nonneg_right hlam_sq hS_nn
    change (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ, (M x * u x) ^ 2) ≤ ε * S
    linarith

/-- Annular `R⁻¹ ‖φ‖_{L²(B(0, 2R) \ B(0, R))} → 0` decay for any `φ ∈ L⁶(ℝ³)`. -/
lemma tendsto_annulus_inv_R_l2_of_memLp_six {φ : Vec3 → ℝ}
    (hφ : MemLp φ 6 (volume : Measure Vec3)) :
    Tendsto
      (fun R : ℝ =>
        (1 / R) ^ 2 * ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (φ x) ^ 2)
      atTop (nhds 0) := by
  have hφ6 : Integrable (fun x : Vec3 => (φ x) ^ 6) volume := by
    have h := hφ.integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
    refine h.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
    have habs2 : |φ x| ^ 2 = (φ x) ^ 2 := sq_abs (φ x)
    calc |φ x| ^ 6 = (|φ x| ^ 2) ^ 3 := by ring
      _ = ((φ x) ^ 2) ^ 3 := by rw [habs2]
      _ = (φ x) ^ 6 := by ring
  have htail :
      Tendsto (fun n : ℕ => ∫ x : Vec3, (Metric.ball (0 : Vec3) (n : ℝ))ᶜ.indicator
        (fun y => (φ y) ^ 6) x) atTop (nhds 0) := by
    have hlim :
        Tendsto (fun n : ℕ => ∫ x : Vec3, (Metric.ball (0 : Vec3) (n : ℝ))ᶜ.indicator
          (fun y => (φ y) ^ 6) x) atTop (nhds (∫ _x : Vec3, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => (φ x) ^ 6)
        (fun n => hφ6.aestronglyMeasurable.indicator measurableSet_ball.compl)
        hφ6 (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · by_cases hx : x ∈ (Metric.ball (0 : Vec3) (n : ℝ))ᶜ
        · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (by positivity)]
        · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
      · obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hlt : ‖x‖ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
        have hx_ball : x ∈ Metric.ball (0 : Vec3) (n : ℝ) := by
          simpa [Metric.mem_ball, dist_zero_right] using hlt
        exact (Set.indicator_of_notMem (by simpa using hx_ball) _).symm
    simpa only [integral_zero] using hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  let ε0 : ℝ := ε / (16 * V1 + 2)
  have hε0_pos : 0 < ε0 := div_pos hε (by positivity)
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htail) ((ε / 2) * ε0 ^ 2)
    (mul_pos (by positivity) (sq_pos_of_pos hε0_pos))
  refine ⟨(N1 : ℝ) + 1, fun R hR => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : (0 : ℝ) < (N1 : ℝ) + 1) hR
  let AR : Set Vec3 := Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R
  have hAR_meas : MeasurableSet AR := measurableSet_ball.diff measurableSet_ball
  have hAR_vol : (volume AR).toReal ≤ 8 * R ^ 3 * V1 := by
    have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
    have hsub : volume AR ≤ volume (Metric.ball (0 : Vec3) (2 * R)) :=
      measure_mono Set.sdiff_subset
    have hle := ENNReal.toReal_mono measure_ball_lt_top.ne hsub
    rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (by positivity), hfin3,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hle
    calc (volume AR).toReal ≤ (2 * R) ^ 3 * V1 := hle
      _ = 8 * R ^ 3 * V1 := by ring
  have hφ2_AR : IntegrableOn (fun x : Vec3 => (φ x) ^ 2) AR volume := by
    have hdom_AR : IntegrableOn (fun x : Vec3 => (1 : ℝ) + (φ x) ^ 6) AR volume :=
      (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
        measure_ball_lt_top).ne)).add hφ6.integrableOn
    refine hdom_AR.mono' ((hφ.aestronglyMeasurable.pow 2).restrict)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa using sq_le_eta_add_pow6_div_sq (φ x) zero_lt_one
  have hnn : 0 ≤ (1 / R) ^ 2 * ∫ x in AR, (φ x) ^ 2 :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  let η : ℝ := ε0 / R
  have hη_pos : 0 < η := div_pos hε0_pos hR_pos
  have hconst_AR : IntegrableOn (fun _x : Vec3 => η) AR volume :=
    integrableOn_const (hs := (lt_of_le_of_lt (measure_mono Set.sdiff_subset)
      measure_ball_lt_top).ne)
  have hint_le :
      (∫ x in AR, (φ x) ^ 2) ≤ η * (volume AR).toReal + (1 / η ^ 2) * ∫ x in AR, (φ x) ^ 6 := by
    calc (∫ x in AR, (φ x) ^ 2)
        ≤ ∫ x in AR, (η + (1 / η ^ 2) * (φ x) ^ 6) := by
          refine setIntegral_mono hφ2_AR (hconst_AR.add (hφ6.const_mul _).integrableOn) fun x => ?_
          simpa [one_div, div_eq_inv_mul] using sq_le_eta_add_pow6_div_sq (φ x) hη_pos
      _ = η * (volume AR).toReal + (1 / η ^ 2) * ∫ x in AR, (φ x) ^ 6 := by
          rw [integral_add hconst_AR (hφ6.const_mul _).integrableOn, setIntegral_const,
            smul_eq_mul, mul_comm _ η, integral_const_mul]
          rfl
  have hAR_sub_compl : AR ⊆ (Metric.ball (0 : Vec3) (N1 : ℝ))ᶜ := by
    intro x hx
    have hnot : x ∉ Metric.ball (0 : Vec3) R := hx.2
    simp only [Metric.mem_ball, dist_zero_right, not_lt] at hnot
    simp only [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    linarith
  have h6_tail : (∫ x in AR, (φ x) ^ 6) < (ε / 2) * ε0 ^ 2 := by
    have hd := hN1 N1 le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (integral_nonneg fun x => Set.indicator_nonneg (fun _ _ => by positivity) x),
      integral_indicator measurableSet_ball.compl] at hd
    exact lt_of_le_of_lt
      (setIntegral_mono_set hφ6.integrableOn (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall hAR_sub_compl))
      hd
  have h1 : (1 / R) ^ 2 * (η * (volume AR).toReal) ≤ ε / 2 := by
    calc (1 / R) ^ 2 * (η * (volume AR).toReal)
        ≤ (1 / R) ^ 2 * ((ε0 / R) * (8 * R ^ 3 * V1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAR_vol (le_of_lt hη_pos))
            (sq_nonneg _)
      _ = 8 * V1 * ε0 := by field_simp [ne_of_gt hR_pos]
      _ ≤ ε / 2 := by
          dsimp [ε0]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]
          linarith [mul_nonneg hV1_nn (le_of_lt hε)]
  have h2 : (1 / R) ^ 2 * ((1 / η ^ 2) * ∫ x in AR, (φ x) ^ 6) < ε / 2 := by
    have hcoeff : (1 / R) ^ 2 * (1 / η ^ 2) = 1 / ε0 ^ 2 := by
      dsimp [η]; field_simp [ne_of_gt hR_pos, ne_of_gt hε0_pos]
    rw [← mul_assoc, hcoeff]
    calc (1 / ε0 ^ 2) * (∫ x in AR, (φ x) ^ 6)
        < (1 / ε0 ^ 2) * ((ε / 2) * ε0 ^ 2) :=
          mul_lt_mul_of_pos_left h6_tail (by positivity)
      _ = ε / 2 := by field_simp [ne_of_gt hε0_pos]
  have htot := mul_le_mul_of_nonneg_left hint_le (sq_nonneg (1 / R))
  rw [mul_add] at htot
  linarith
/-! ### 2. Smooth radial cutoffs `radCutoff3` and Friedrichs mollifiers `mollifier3` on `ℝ³` -/

lemma pderiv3_comp_smul (i : Fin 3) {f : Vec3 → ℝ} (hf : ContDiff ℝ 1 f) (c : ℝ) (x : Vec3) :
    pderiv3 i (fun y => f (c • y)) x = c * pderiv3 i f (c • x) := by
  let L : Vec3 →L[ℝ] Vec3 := c • ContinuousLinearMap.id ℝ Vec3
  have hfn : (fun y : Vec3 => f (c • y)) = fun y : Vec3 => f (L y) := rfl
  have hd : HasFDerivAt (fun y : Vec3 => f (L y)) ((fderiv ℝ f (L x)).comp L) x :=
    ((hf.differentiable one_ne_zero (L x)).hasFDerivAt).comp x L.hasFDerivAt
  rw [pderiv3, hfn, hd.fderiv, ContinuousLinearMap.comp_apply]
  simp [L, pderiv3, map_smul, smul_eq_mul]

lemma pderiv3_pderiv3_comp_smul (i j : Fin 3) {f : Vec3 → ℝ} (hf : ContDiff ℝ 2 f)
    (c : ℝ) (x : Vec3) :
    pderiv3 i (pderiv3 j (fun y => f (c • y))) x = c ^ 2 * pderiv3 i (pderiv3 j f) (c • x) := by
  have h1 : pderiv3 j (fun y => f (c • y)) = fun y => c * pderiv3 j f (c • y) := by
    ext y; exact pderiv3_comp_smul j (hf.of_le (by norm_num)) c y
  have hdj : ContDiff ℝ 1 (pderiv3 j f) := by
    unfold pderiv3
    exact ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
  have hdiff : DifferentiableAt ℝ (fun y => pderiv3 j f (c • y)) x := by
    let L : Vec3 →L[ℝ] Vec3 := c • ContinuousLinearMap.id ℝ Vec3
    exact (hdj.differentiable one_ne_zero (c • x)).comp x L.differentiableAt
  rw [h1]
  have hcmul : pderiv3 i (fun y => c * pderiv3 j f (c • y)) x =
      c * pderiv3 i (fun y => pderiv3 j f (c • y)) x := by
    rw [pderiv3, pderiv3, (hdiff.hasFDerivAt.const_mul c).fderiv]
    simp [smul_eq_mul]
  rw [hcmul, pderiv3_comp_smul i hdj c x]
  ring

/-- Smooth radial cutoff `χ_R(x) = standardLPCutoff3 (R⁻¹ • x)`: equal to `1` on `B(0, R)`,
supported in `closedBall 0 (2 R)`, with `|∂_i χ_R| ≤ C₁ / R` and `|∂_i ∂_j χ_R| ≤ C₂ / R²`. -/
def radCutoff3 (R : ℝ) (x : Vec3) : ℝ :=
  standardLPCutoff3 (R⁻¹ • x)

lemma radCutoff3_properties :
    ∃ (C1 C2 : ℝ), 0 < C1 ∧ 0 < C2 ∧
      ∀ {R : ℝ}, 0 < R →
        ContDiff ℝ (⊤ : ℕ∞) (radCutoff3 R) ∧
        HasCompactSupport (radCutoff3 R) ∧
        (∀ x : Vec3, radCutoff3 R x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x : Vec3, ‖x‖ ≤ R → radCutoff3 R x = 1) ∧
        (∀ x : Vec3, 2 * R ≤ ‖x‖ → radCutoff3 R x = 0) ∧
        (∀ (i : Fin 3) (x : Vec3), (‖x‖ < R ∨ 2 * R < ‖x‖) → pderiv3 i (radCutoff3 R) x = 0) ∧
        (∀ (i : Fin 3) (x : Vec3), |pderiv3 i (radCutoff3 R) x| ≤ C1 / R) ∧
        (∀ (i j : Fin 3) (x : Vec3),
          (‖x‖ < R ∨ 2 * R < ‖x‖) → pderiv3 i (pderiv3 j (radCutoff3 R)) x = 0) ∧
        (∀ (i j : Fin 3) (x : Vec3),
          |pderiv3 i (pderiv3 j (radCutoff3 R)) x| ≤ C2 / R ^ 2) := by
  have hη := isLittlewoodPaleyCutoff3_standard
  have hcd1 : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (pderiv3 i standardLPCutoff3) := fun i => by
    unfold pderiv3
    exact (hη.contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hcd2 : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (pderiv3 i (pderiv3 j standardLPCutoff3)) :=
    fun i j => by
      unfold pderiv3
      exact ((hcd1 j).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hd1_zero : ∀ (i : Fin 3) (ξ : Vec3), (‖ξ‖ < 1 ∨ 2 < ‖ξ‖) →
      pderiv3 i standardLPCutoff3 ξ = 0 := by
    intro i ξ hξ
    rcases hξ with hlt1 | hgt2
    · have hev : standardLPCutoff3 =ᶠ[nhds ξ] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds
          (show ξ ∈ Metric.ball (0 : Vec3) 1 by simpa [dist_zero_right] using hlt1)] with y hy
        exact hη.eq_one_of_le_one y (le_of_lt (by simpa [dist_zero_right] using hy))
      unfold pderiv3
      rw [hev.fderiv_eq]; simp
    · have hopen : IsOpen {y : Vec3 | 2 < ‖y‖} := isOpen_lt continuous_const continuous_norm
      have hev : standardLPCutoff3 =ᶠ[nhds ξ] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hgt2] with y hy
        exact hη.eq_zero_of_two_le y (le_of_lt hy)
      unfold pderiv3
      rw [hev.fderiv_eq]; simp
  have hd2_zero : ∀ (i j : Fin 3) (ξ : Vec3), (‖ξ‖ < 1 ∨ 2 < ‖ξ‖) →
      pderiv3 i (pderiv3 j standardLPCutoff3) ξ = 0 := by
    intro i j ξ hξ
    have hopen : IsOpen {y : Vec3 | ‖y‖ < 1 ∨ 2 < ‖y‖} :=
      (isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)
    have hev : pderiv3 j standardLPCutoff3 =ᶠ[nhds ξ] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hξ] with y hy using hd1_zero j y hy
    rw [pderiv3, hev.fderiv_eq]; simp
  let K3 : Set Vec3 := Metric.closedBall (0 : Vec3) 3
  have hK3 : IsCompact K3 := isCompact_closedBall (0 : Vec3) 3
  have hsum1_cont : Continuous (fun ξ : Vec3 => ∑ i : Fin 3, |pderiv3 i standardLPCutoff3 ξ|) :=
    continuous_finsetSum _ fun i _ => (hcd1 i).continuous.abs
  obtain ⟨M1, hM1⟩ := hK3.exists_bound_of_continuousOn hsum1_cont.continuousOn
  have hsum2_cont : Continuous
      (fun ξ : Vec3 => ∑ i : Fin 3, ∑ j : Fin 3, |pderiv3 i (pderiv3 j standardLPCutoff3) ξ|) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hcd2 i j).continuous.abs
  obtain ⟨M2, hM2⟩ := hK3.exists_bound_of_continuousOn hsum2_cont.continuousOn
  let C1 : ℝ := max M1 0 + 1
  let C2 : ℝ := max M2 0 + 1
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hC2_pos : 0 < C2 := by dsimp [C2]; positivity
  have hbd1 : ∀ (i : Fin 3) (ξ : Vec3), |pderiv3 i standardLPCutoff3 ξ| ≤ C1 := by
    intro i ξ
    by_cases hξ : ξ ∈ K3
    · have h1 : |pderiv3 i standardLPCutoff3 ξ| ≤ ∑ k : Fin 3, |pderiv3 k standardLPCutoff3 ξ| :=
        Finset.single_le_sum (f := fun k : Fin 3 => |pderiv3 k standardLPCutoff3 ξ|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := hM1 ξ hξ
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
      have : M1 ≤ C1 := by dsimp [C1]; linarith [le_max_left M1 0]
      linarith
    · have hgt3 : 3 < ‖ξ‖ := by simpa [K3, Metric.mem_closedBall, dist_zero_right] using hξ
      rw [hd1_zero i ξ (Or.inr (by linarith)), abs_zero]
      exact le_of_lt hC1_pos
  have hbd2 : ∀ (i j : Fin 3) (ξ : Vec3), |pderiv3 i (pderiv3 j standardLPCutoff3) ξ| ≤ C2 := by
    intro i j ξ
    by_cases hξ : ξ ∈ K3
    · have h1 : |pderiv3 i (pderiv3 j standardLPCutoff3) ξ| ≤
          ∑ k : Fin 3, ∑ l : Fin 3, |pderiv3 k (pderiv3 l standardLPCutoff3) ξ| := by
        refine le_trans
          (Finset.single_le_sum (f := fun l : Fin 3 => |pderiv3 i (pderiv3 l standardLPCutoff3) ξ|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
          (Finset.single_le_sum
            (f := fun k : Fin 3 => ∑ l : Fin 3, |pderiv3 k (pderiv3 l standardLPCutoff3) ξ|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
      have h2 := hM2 ξ hξ
      rw [Real.norm_of_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
      have : M2 ≤ C2 := by dsimp [C2]; linarith [le_max_left M2 0]
      linarith
    · have hgt3 : 3 < ‖ξ‖ := by simpa [K3, Metric.mem_closedBall, dist_zero_right] using hξ
      rw [hd2_zero i j ξ (Or.inr (by linarith)), abs_zero]
      exact le_of_lt hC2_pos
  refine ⟨C1, C2, hC1_pos, hC2_pos, fun {R} hR => ?_⟩
  have hR_inv_pos : 0 < R⁻¹ := inv_pos.mpr hR
  have hcd_R : ContDiff ℝ (⊤ : ℕ∞) (radCutoff3 R) :=
    hη.contDiff.comp (contDiff_id.const_smul R⁻¹)
  have hzero_ge : ∀ x : Vec3, 2 * R ≤ ‖x‖ → radCutoff3 R x = 0 := fun x hx => by
    unfold radCutoff3
    apply hη.eq_zero_of_two_le
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_inv_pos)]
    exact (le_inv_mul_iff₀ hR).mpr (by linarith)
  have hcpt_R : HasCompactSupport (radCutoff3 R) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hzero_ge x (le_of_lt hx)
  refine ⟨hcd_R, hcpt_R, fun x => hη.mem_Icc _, ?_, hzero_ge, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold radCutoff3
    apply hη.eq_one_of_le_one
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_inv_pos)]
    exact (inv_mul_le_one₀ hR).mpr hx
  · intro i x hx
    unfold radCutoff3
    rw [pderiv3_comp_smul i (hη.contDiff.of_le (by simp)) R⁻¹ x]
    have hξ : ‖R⁻¹ • x‖ < 1 ∨ 2 < ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_inv_pos)]
      rcases hx with h1 | h2
      · exact Or.inl ((inv_mul_lt_iff₀ hR).mpr (by linarith))
      · exact Or.inr ((lt_inv_mul_iff₀ hR).mpr (by linarith))
    rw [hd1_zero i _ hξ, mul_zero]
  · intro i x
    unfold radCutoff3
    rw [pderiv3_comp_smul i (hη.contDiff.of_le (by simp)) R⁻¹ x, abs_mul,
      abs_of_pos hR_inv_pos, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbd1 i _) (le_of_lt hR)
  · intro i j x hx
    unfold radCutoff3
    rw [pderiv3_pderiv3_comp_smul i j (hη.contDiff.of_le (by simp)) R⁻¹ x]
    have hξ : ‖R⁻¹ • x‖ < 1 ∨ 2 < ‖R⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (le_of_lt hR_inv_pos)]
      rcases hx with h1 | h2
      · exact Or.inl ((inv_mul_lt_iff₀ hR).mpr (by linarith))
      · exact Or.inr ((lt_inv_mul_iff₀ hR).mpr (by linarith))
    rw [hd2_zero i j _ hξ, mul_zero]
  · intro i j x
    unfold radCutoff3
    rw [pderiv3_pderiv3_comp_smul i j (hη.contDiff.of_le (by simp)) R⁻¹ x, abs_mul,
      abs_of_pos (sq_pos_of_pos hR_inv_pos), inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbd2 i j _) (sq_nonneg R)

/-- Unnormalized `C^∞_c(B(0, 1))` radial bump `z ↦ standardLPCutoff3 (3 • z)`. -/
def bump0_3 (z : Vec3) : ℝ :=
  standardLPCutoff3 ((3 : ℝ) • z)

lemma bump0_3_contDiff : ContDiff ℝ (⊤ : ℕ∞) bump0_3 :=
  isLittlewoodPaleyCutoff3_standard.contDiff.comp (contDiff_id.const_smul 3)

lemma bump0_3_hasCompactSupport : HasCompactSupport bump0_3 := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 / 3)) fun z hz => ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
  unfold bump0_3
  apply isLittlewoodPaleyCutoff3_standard.eq_zero_of_two_le
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
  linarith

lemma bump0_3_integral_pos : 0 < ∫ z : Vec3, bump0_3 z := by
  have hη := isLittlewoodPaleyCutoff3_standard
  have hint : Integrable bump0_3 volume :=
    bump0_3_contDiff.continuous.integrable_of_hasCompactSupport bump0_3_hasCompactSupport
  let B : Set Vec3 := Metric.ball (0 : Vec3) (1 / 3)
  have hB_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) (by norm_num)).ne'
      measure_ball_lt_top.ne
  have hone : ∀ z ∈ B, (1 : ℝ) ≤ bump0_3 z := fun z hz => by
    have hlt : ‖z‖ < 1 / 3 := by simpa [B, Metric.mem_ball, dist_zero_right] using hz
    unfold bump0_3
    rw [hη.eq_one_of_le_one]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hle1 : (volume B).toReal ≤ ∫ z in B, bump0_3 z := by
    have hc : (∫ _z in B, (1 : ℝ)) = (volume B).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one]; rfl
    rw [← hc]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hint.integrableOn measurableSet_ball hone
  have hle2 : (∫ z in B, bump0_3 z) ≤ ∫ z : Vec3, bump0_3 z :=
    setIntegral_le_integral hint (Eventually.of_forall fun z => (hη.mem_Icc ((3 : ℝ) • z)).1)
  linarith

/-- Normalized radial `C^∞_c(B(0, 1))` Friedrichs kernel `ρ₀` (`∫ ρ₀ = 1`, `supp ρ₀ ⊆ B(0, 1)`). -/
def mollifier0 (z : Vec3) : ℝ :=
  bump0_3 z / (∫ w : Vec3, bump0_3 w)

/-- Scaled radial `C^∞_c(B(0, ε))` Friedrichs mollifier `ρ_ε(z) = ε⁻³ ρ₀(ε⁻¹ • z)`. -/
def mollifier3 (ε : ℝ) (z : Vec3) : ℝ :=
  (ε⁻¹) ^ 3 * mollifier0 (ε⁻¹ • z)

lemma mollifier3_properties :
    ∃ (C0 C1 C_comm : ℝ), 0 < C0 ∧ 0 < C1 ∧ 0 < C_comm ∧
      ∀ {ε : ℝ}, 0 < ε →
        ContDiff ℝ (⊤ : ℕ∞) (mollifier3 ε) ∧
        HasCompactSupport (mollifier3 ε) ∧
        (∀ z : Vec3, 0 ≤ mollifier3 ε z) ∧
        (∀ z : Vec3, mollifier3 ε (-z) = mollifier3 ε z) ∧
        (∀ z : Vec3, (2 / 3 : ℝ) * ε ≤ ‖z‖ → mollifier3 ε z = 0) ∧
        (∀ x : Vec3, x ∉ Metric.ball (0 : Vec3) ε → x ∉ tsupport (mollifier3 ε)) ∧
        Integrable (mollifier3 ε) volume ∧
        (∫ z : Vec3, mollifier3 ε z) = 1 ∧
        (∀ z : Vec3, mollifier3 ε z ≤ C0 / ε ^ 3) ∧
        (∀ (i : Fin 3) (z : Vec3), (2 / 3 : ℝ) * ε < ‖z‖ → pderiv3 i (mollifier3 ε) z = 0) ∧
        (∀ (i : Fin 3) (z : Vec3), |pderiv3 i (mollifier3 ε) z| ≤ C1 / ε ^ 4) ∧
        (∀ i : Fin 3,
          Integrable (fun z : Vec3 => ‖z‖ * |pderiv3 i (mollifier3 ε) z|) volume ∧
          (∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) ≤ C_comm) := by
  have hη := isLittlewoodPaleyCutoff3_standard
  let I0 : ℝ := ∫ w : Vec3, bump0_3 w
  have hI0_pos : 0 < I0 := bump0_3_integral_pos
  have hρ0_cd : ContDiff ℝ (⊤ : ℕ∞) mollifier0 := bump0_3_contDiff.div_const I0
  have hρ0_zero : ∀ z : Vec3, (2 / 3 : ℝ) ≤ ‖z‖ → mollifier0 z = 0 := fun z hz => by
    unfold mollifier0 bump0_3
    rw [hη.eq_zero_of_two_le, zero_div]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    linarith
  have hρ0_cpt : HasCompactSupport mollifier0 :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 / 3)) fun z hz => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
      exact hρ0_zero z (le_of_lt hz)
  have hρ0_nn : ∀ z : Vec3, 0 ≤ mollifier0 z := fun z =>
    div_nonneg (hη.mem_Icc ((3 : ℝ) • z)).1 (le_of_lt hI0_pos)
  have hρ0_int : Integrable mollifier0 volume :=
    hρ0_cd.continuous.integrable_of_hasCompactSupport hρ0_cpt
  have hρ0_int_one : (∫ z : Vec3, mollifier0 z) = 1 := by
    unfold mollifier0
    rw [integral_div]
    exact div_self (ne_of_gt hI0_pos)
  have hdρ0_cd : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (pderiv3 i mollifier0) := fun i => by
    unfold pderiv3
    exact (hρ0_cd.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hdρ0_zero : ∀ (i : Fin 3) (z : Vec3), (2 / 3 : ℝ) < ‖z‖ → pderiv3 i mollifier0 z = 0 := by
    intro i z hz
    have hopen : IsOpen {w : Vec3 | (2 / 3 : ℝ) < ‖w‖} := isOpen_lt continuous_const continuous_norm
    have hev : mollifier0 =ᶠ[nhds z] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw using hρ0_zero w (le_of_lt hw)
    unfold pderiv3
    rw [hev.fderiv_eq]; simp
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Vec3) 1).exists_bound_of_continuousOn
    (continuous_finsetSum _ fun i _ => (hdρ0_cd i).continuous.abs).continuousOn
  let C0 : ℝ := 1 / I0 + 1
  let C1 : ℝ := max M1 0 + 1
  let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  let C_comm : ℝ := C1 * V1 + 1
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  have hC1_pos : 0 < C1 := by dsimp [C1]; positivity
  have hCcomm_pos : 0 < C_comm := by
    dsimp [C_comm]; have : 0 ≤ V1 := ENNReal.toReal_nonneg; positivity
  have hbd_dρ0 : ∀ (i : Fin 3) (z : Vec3), |pderiv3 i mollifier0 z| ≤ C1 := by
    intro i z
    by_cases hz : z ∈ Metric.closedBall (0 : Vec3) 1
    · have h1 : |pderiv3 i mollifier0 z| ≤ ∑ k : Fin 3, |pderiv3 k mollifier0 z| :=
        Finset.single_le_sum (f := fun k : Fin 3 => |pderiv3 k mollifier0 z|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h2 := hM1 z hz
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
      have : M1 ≤ C1 := by dsimp [C1]; linarith [le_max_left M1 0]
      linarith
    · have hgt1 : 1 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      rw [hdρ0_zero i z (by linarith), abs_zero]; exact le_of_lt hC1_pos
  refine ⟨C0, C1, C_comm, hC0_pos, hC1_pos, hCcomm_pos, fun {ε} hε => ?_⟩
  have hε_inv_pos : 0 < ε⁻¹ := inv_pos.mpr hε
  have hcd_ε : ContDiff ℝ (⊤ : ℕ∞) (mollifier3 ε) :=
    contDiff_const.mul (hρ0_cd.comp (contDiff_id.const_smul ε⁻¹))
  have hzero_ε : ∀ z : Vec3, (2 / 3 : ℝ) * ε ≤ ‖z‖ → mollifier3 ε z = 0 := fun z hz => by
    unfold mollifier3
    rw [hρ0_zero (ε⁻¹ • z), mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε_inv_pos)]
    exact (le_inv_mul_iff₀ hε).mpr (by linarith)
  have htsupp_sub : tsupport (mollifier3 ε) ⊆ Metric.closedBall (0 : Vec3) ((2 / 3 : ℝ) * ε) := by
    rw [tsupport]
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hz
    by_contra hnot
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
    exact hz (hzero_ε z (le_of_lt hnot))
  have hcpt_ε : HasCompactSupport (mollifier3 ε) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) ((2 / 3 : ℝ) * ε))
      (subset_closure.trans htsupp_sub)
  have hint_ε : Integrable (mollifier3 ε) volume :=
    hcd_ε.continuous.integrable_of_hasCompactSupport hcpt_ε
  have hint1_ε : (∫ z : Vec3, mollifier3 ε z) = 1 := by
    unfold mollifier3
    rw [integral_const_mul, Measure.integral_comp_smul (volume : Measure Vec3) mollifier0 ε⁻¹]
    have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
    rw [hfin3, hρ0_int_one, smul_eq_mul, mul_one, inv_pow, inv_inv,
      abs_of_pos (pow_pos hε 3), inv_mul_cancel₀ (ne_of_gt (pow_pos hε 3))]
  have hpd_eq : ∀ (i : Fin 3) (z : Vec3),
      pderiv3 i (mollifier3 ε) z = (ε⁻¹) ^ 4 * pderiv3 i mollifier0 (ε⁻¹ • z) := by
    intro i z
    unfold mollifier3
    have hdiff : DifferentiableAt ℝ (fun y => mollifier0 (ε⁻¹ • y)) z :=
      (hρ0_cd.comp (contDiff_id.const_smul ε⁻¹)).differentiable (by simp) z
    have hcmul : pderiv3 i (fun y => (ε⁻¹) ^ 3 * mollifier0 (ε⁻¹ • y)) z =
        (ε⁻¹) ^ 3 * pderiv3 i (fun y => mollifier0 (ε⁻¹ • y)) z := by
      rw [pderiv3, pderiv3, (hdiff.hasFDerivAt.const_mul ((ε⁻¹) ^ 3)).fderiv]
      simp [smul_eq_mul]
    rw [hcmul, pderiv3_comp_smul i (hρ0_cd.of_le (by simp)) ε⁻¹ z]
    ring
  have hd_zero_ε : ∀ (i : Fin 3) (z : Vec3), (2 / 3 : ℝ) * ε < ‖z‖ →
      pderiv3 i (mollifier3 ε) z = 0 := by
    intro i z hz
    rw [hpd_eq i z, hdρ0_zero i (ε⁻¹ • z), mul_zero]
    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hε_inv_pos)]
    exact (lt_inv_mul_iff₀ hε).mpr (by linarith)
  have hd_bd_ε : ∀ (i : Fin 3) (z : Vec3), |pderiv3 i (mollifier3 ε) z| ≤ C1 / ε ^ 4 := by
    intro i z
    rw [hpd_eq i z, abs_mul, abs_of_pos (pow_pos hε_inv_pos 4), inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hbd_dρ0 i _) (by positivity)
  refine ⟨hcd_ε, hcpt_ε, fun z => mul_nonneg (by positivity) (hρ0_nn _), ?_, hzero_ε, ?_,
    hint_ε, hint1_ε, ?_, hd_zero_ε, hd_bd_ε, ?_⟩
  · intro z
    unfold mollifier3 mollifier0 bump0_3
    simp only [smul_neg, hη.radial _ _ (norm_neg _)]
  · intro x hx hmem
    have hle := htsupp_sub hmem
    simp only [Metric.mem_closedBall, dist_zero_right] at hle
    have hlt : ‖x‖ < ε := by linarith
    exact hx (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
  · intro z
    unfold mollifier3 mollifier0
    have hb_le : bump0_3 (ε⁻¹ • z) ≤ 1 := (hη.mem_Icc _).2
    have h0_le : mollifier0 (ε⁻¹ • z) ≤ C0 := by
      unfold mollifier0
      have : bump0_3 (ε⁻¹ • z) / I0 ≤ 1 / I0 := div_le_div_of_nonneg_right hb_le (le_of_lt hI0_pos)
      dsimp [C0]; linarith
    rw [inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right h0_le (by positivity)
  · intro i
    have hcont : Continuous (fun z : Vec3 => ‖z‖ * |pderiv3 i (mollifier3 ε) z|) :=
      continuous_norm.mul ((hcd_ε.fderiv_right (m := 1) (by simp)).clm_apply
        contDiff_const).continuous.abs
    have hcpt_g : HasCompactSupport (fun z : Vec3 => ‖z‖ * |pderiv3 i (mollifier3 ε) z|) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) ε) fun z hz => by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hz
        rw [hd_zero_ε i z (by linarith), abs_zero, mul_zero]
    have hint_g : Integrable (fun z : Vec3 => ‖z‖ * |pderiv3 i (mollifier3 ε) z|) volume :=
      hcont.integrable_of_hasCompactSupport hcpt_g
    refine ⟨hint_g, ?_⟩
    let dom : Vec3 → ℝ := (Metric.ball (0 : Vec3) ε).indicator (fun _ => C1 / ε ^ 3)
    have hdom_int : Integrable dom volume :=
      (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
    have hpw : ∀ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z| ≤ dom z := fun z => by
      dsimp [dom]
      by_cases hz : z ∈ Metric.ball (0 : Vec3) ε
      · rw [Set.indicator_of_mem hz]
        have hlt : ‖z‖ ≤ ε := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
        calc ‖z‖ * |pderiv3 i (mollifier3 ε) z|
            ≤ ε * (C1 / ε ^ 4) :=
              mul_le_mul hlt (hd_bd_ε i z) (abs_nonneg _) (le_of_lt hε)
          _ = C1 / ε ^ 3 := by field_simp [ne_of_gt hε]
      · rw [Set.indicator_of_notMem hz]
        have hge : ε ≤ ‖z‖ := by
          simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz; exact hz
        rw [hd_zero_ε i z (by linarith), abs_zero, mul_zero]
    have hvol_ε : (volume (Metric.ball (0 : Vec3) ε)).toReal = ε ^ 3 * V1 := by
      have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
      rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (le_of_lt hε), hfin3,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    calc (∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|)
        ≤ ∫ z : Vec3, dom z := integral_mono hint_g hdom_int hpw
      _ = (C1 / ε ^ 3) * (volume (Metric.ball (0 : Vec3) ε)).toReal := by
          dsimp [dom]
          rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul,
            mul_comm _ (C1 / ε ^ 3)]
          rfl
      _ = C1 * V1 := by rw [hvol_ε]; field_simp [ne_of_gt hε]
      _ ≤ C_comm := by dsimp [C_comm]; linarith

/-! ### 2.2. Scalar mollification `mollifyScalar3`, Schur's `L²` test, and `L²_loc` / `L⁶_loc` convergence -/

/-- Friedrichs scalar mollification `(ρ_ε ⋆ f)(x) = ∫ t, ρ_ε(t) f(x - t) dt`. -/
def mollifyScalar3 (ε : ℝ) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  convolution (mollifier3 ε) f (ContinuousLinearMap.lsmul ℝ ℝ) volume x

lemma mollifyScalar3_contDiff {ε : ℝ} (hε : 0 < ε) {f : Vec3 → ℝ}
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ (⊤ : ℕ∞) (mollifyScalar3 ε f) := by
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨hcd, hcpt, _⟩ := hmol hε
  exact hcpt.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hcd hf

lemma pderiv3_mollifyScalar3 (i : Fin 3) {ε : ℝ} (hε : 0 < ε) {f : Vec3 → ℝ}
    (hf : LocallyIntegrable f volume) (x₀ : Vec3) :
    pderiv3 i (mollifyScalar3 ε f) x₀ =
      convolution (pderiv3 i (mollifier3 ε)) f (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ := by
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨hcd, hcpt, _⟩ := hmol hε
  have hcd1 : ContDiff ℝ 1 (mollifier3 ε) := hcd.of_le (by simp)
  have hd := hcpt.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hcd1 hf x₀
  unfold mollifyScalar3
  rw [pderiv3, hd.fderiv]
  let eval_i : (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec3 i)
  change eval_i (∫ t : Vec3,
      (ContinuousLinearMap.precompL Vec3 (ContinuousLinearMap.lsmul ℝ ℝ))
        (fderiv ℝ (mollifier3 ε) t) (f (x₀ - t))) =
    ∫ t : Vec3, (ContinuousLinearMap.lsmul ℝ ℝ) (pderiv3 i (mollifier3 ε) t) (f (x₀ - t))
  have hint_fderiv :
      Integrable (fun t : Vec3 =>
        (ContinuousLinearMap.precompL Vec3 (ContinuousLinearMap.lsmul ℝ ℝ))
          (fderiv ℝ (mollifier3 ε) t) (f (x₀ - t))) volume := by
    have hK_cpt : IsCompact (Metric.closedBall (0 : Vec3) ε) := isCompact_closedBall 0 ε
    obtain ⟨M_fd, hM_fd⟩ := hK_cpt.exists_bound_of_continuousOn
      (hcd1.continuous_fderiv one_ne_zero).norm.continuousOn
    have hmp : MeasurePreserving (fun t : Vec3 => x₀ - t) volume volume := by
      have hfn : (fun t : Vec3 => x₀ - t) = (fun z : Vec3 => x₀ + z) ∘ (fun t : Vec3 => -t) := by
        ext t; simp [sub_eq_add_neg]
      rw [hfn]
      exact (measurePreserving_add_left volume x₀).comp (Measure.measurePreserving_neg volume)
    have hf_shift : IntegrableOn (fun t : Vec3 => f (x₀ - t)) (Metric.closedBall (0 : Vec3) ε) volume := by
      have hcomp : IntegrableOn f (Metric.closedBall x₀ ε) volume :=
        hf.integrableOn_isCompact (isCompact_closedBall x₀ ε)
      have hpre : Metric.closedBall (0 : Vec3) ε ⊆ (fun t : Vec3 => x₀ - t) ⁻¹' Metric.closedBall x₀ ε := by
        intro t ht
        simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at ht ⊢
        simpa [sub_zero, sub_sub_cancel_left, norm_neg] using ht
      exact ((hmp.integrableOn_comp_preimage (Homeomorph.subLeft x₀).measurableEmbedding).mpr
        hcomp).mono_set hpre
    have hzero_ε := (hmol hε).2.2.2.2.1
    have hfd_zero : ∀ t : Vec3, ε < ‖t‖ → fderiv ℝ (mollifier3 ε) t = 0 := fun t ht => by
      have hopen : IsOpen {w : Vec3 | (2 / 3 : ℝ) * ε < ‖w‖} :=
        isOpen_lt continuous_const continuous_norm
      have ht_mem : t ∈ {w : Vec3 | (2 / 3 : ℝ) * ε < ‖w‖} := by
        show (2 / 3 : ℝ) * ε < ‖t‖
        linarith
      have hev : mollifier3 ε =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds ht_mem] with w hw using hzero_ε w (le_of_lt hw)
      rw [hev.fderiv_eq]; simp
    have hsmul_eq : ∀ t : Vec3,
        (ContinuousLinearMap.precompL Vec3 (ContinuousLinearMap.lsmul ℝ ℝ))
          (fderiv ℝ (mollifier3 ε) t) (f (x₀ - t)) =
        f (x₀ - t) • fderiv ℝ (mollifier3 ε) t := fun t => by
      ext v; simp [mul_comm]
    have hmeas_prod : AEStronglyMeasurable
        (fun t : Vec3 =>
          (ContinuousLinearMap.precompL Vec3 (ContinuousLinearMap.lsmul ℝ ℝ))
            (fderiv ℝ (mollifier3 ε) t) (f (x₀ - t))) volume := by
      simp_rw [hsmul_eq]
      exact (hf.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).smul
        (hcd1.continuous_fderiv one_ne_zero).aestronglyMeasurable
    let C_b : ℝ := max M_fd 0 + 1
    refine ((hf_shift.integrable_indicator Metric.isClosed_closedBall.measurableSet).norm.const_mul
      C_b).mono' hmeas_prod (Eventually.of_forall fun t => ?_)
    rw [hsmul_eq t, norm_smul]
    by_cases ht : t ∈ Metric.closedBall (0 : Vec3) ε
    · rw [Set.indicator_of_mem ht]
      have hfd_le : ‖fderiv ℝ (mollifier3 ε) t‖ ≤ C_b := by
        have h1 := hM_fd t ht
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        dsimp [C_b]
        linarith [le_max_left M_fd 0]
      calc ‖f (x₀ - t)‖ * ‖fderiv ℝ (mollifier3 ε) t‖
          ≤ ‖f (x₀ - t)‖ * C_b := mul_le_mul_of_nonneg_left hfd_le (norm_nonneg _)
        _ = C_b * ‖f (x₀ - t)‖ := mul_comm _ _
    · rw [Set.indicator_of_notMem ht]
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at ht
      rw [hfd_zero t ht]; simp
  rw [← eval_i.integral_comp_comm hint_fderiv]
  rfl

lemma convolution_scalar_eq_integral_sub (K f : Vec3 → ℝ) (x : Vec3) :
    convolution K f (ContinuousLinearMap.lsmul ℝ ℝ) volume x =
      ∫ y : Vec3, K (x - y) * f y := by
  simp only [convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have h := integral_sub_left_eq_self (μ := (volume : Measure Vec3))
    (fun t : Vec3 => K t * f (x - t)) x
  simpa only [sub_sub_cancel] using h.symm

lemma mollifyScalar3_eq_integral_sub (ε : ℝ) (f : Vec3 → ℝ) (x : Vec3) :
    mollifyScalar3 ε f x = ∫ y : Vec3, mollifier3 ε (x - y) * f y :=
  convolution_scalar_eq_integral_sub (mollifier3 ε) f x

lemma pderiv3_mollifyScalar3_eq_integral_sub (i : Fin 3) {ε : ℝ} (hε : 0 < ε) {f : Vec3 → ℝ}
    (hf : LocallyIntegrable f volume) (x : Vec3) :
    pderiv3 i (mollifyScalar3 ε f) x =
      ∫ y : Vec3, pderiv3 i (mollifier3 ε) (x - y) * f y := by
  rw [pderiv3_mollifyScalar3 i hε hf x, convolution_scalar_eq_integral_sub]

lemma pderiv3_sub_const_left (i : Fin 3) {φ : Vec3 → ℝ} (hφ : ContDiff ℝ 1 φ) (x y : Vec3) :
    pderiv3 i (fun w => φ (x - w)) y = -pderiv3 i φ (x - y) := by
  have htr : HasFDerivAt (fun w : Vec3 => x - w) (-ContinuousLinearMap.id ℝ Vec3) y := by
    have h0 : HasFDerivAt (fun w : Vec3 => x - w)
        ((0 : Vec3 →L[ℝ] Vec3) - ContinuousLinearMap.id ℝ Vec3) y :=
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    rwa [zero_sub] at h0
  have hd : HasFDerivAt (fun w : Vec3 => φ (x - w))
      ((fderiv ℝ φ (x - y)).comp (-ContinuousLinearMap.id ℝ Vec3)) y :=
    ((hφ.differentiable one_ne_zero (x - y)).hasFDerivAt).comp y htr
  rw [pderiv3, hd.fderiv]
  simp [pderiv3]

/-- Distributional partial derivatives commute with `mollifyScalar3`: if `∂_i f = g` weakly against
`C²_c(ℝ³)` test functions, then `pderiv3 i (mollifyScalar3 ε f) x = mollifyScalar3 ε g x`
pointwise everywhere on `ℝ³`. -/
lemma pderiv3_mollifyScalar3_of_weakDeriv (i : Fin 3) {ε : ℝ} (hε : 0 < ε)
    {f g : Vec3 → ℝ}
    (hf : LocallyIntegrable f volume)
    (_hg : LocallyIntegrable g volume)
    (hweak : ∀ φ : Vec3 → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
      (∫ y : Vec3, f y * pderiv3 i φ y) = -∫ y : Vec3, g y * φ y)
    (x : Vec3) :
    pderiv3 i (mollifyScalar3 ε f) x = mollifyScalar3 ε g x := by
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨hcd, _, _, _, hzero_ε, _⟩ := hmol hε
  let φ : Vec3 → ℝ := fun y => mollifier3 ε (x - y)
  have hφ_cd : ContDiff ℝ 2 φ :=
    (hcd.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hφ_cpt : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => ?_
    simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
    exact hzero_ε (x - y) (by linarith)
  have hdφ : ∀ y : Vec3, pderiv3 i φ y = -pderiv3 i (mollifier3 ε) (x - y) := fun y =>
    pderiv3_sub_const_left i (hcd.of_le (by simp)) x y
  rw [pderiv3_mollifyScalar3_eq_integral_sub i hε hf x, mollifyScalar3_eq_integral_sub]
  have h1 : (∫ y : Vec3, pderiv3 i (mollifier3 ε) (x - y) * f y) =
      -∫ y : Vec3, f y * pderiv3 i φ y := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hdφ y]; ring
  rw [h1, hweak φ hφ_cd hφ_cpt, neg_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => by dsimp [φ]; ring)

private lemma sq_integral_le_of_integrable_sq {F G : Vec3 → ℝ}
    (hF2 : Integrable (fun x => (F x) ^ 2) volume)
    (hG2 : Integrable (fun x => (G x) ^ 2) volume)
    (hFG : Integrable (fun x => F x * G x) volume) :
    (∫ x, F x * G x) ^ 2 ≤ (∫ x, (F x) ^ 2) * (∫ x, (G x) ^ 2) := by
  let a : ℝ := ∫ x, (F x) ^ 2
  let b : ℝ := ∫ x, F x * G x
  let c : ℝ := ∫ x, (G x) ^ 2
  have ha_nn : 0 ≤ a := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a - 2 * t * b + c := fun t => by
    have h1 : Integrable (fun x => (t ^ 2) * (F x) ^ 2) volume := hF2.const_mul _
    have h2 : Integrable (fun x => (-2 * t) * (F x * G x)) volume := hFG.const_mul _
    have h12 : Integrable (fun x => (t ^ 2) * (F x) ^ 2 + (-2 * t) * (F x * G x)) volume :=
      h1.add h2
    have heq : (fun x => (t * F x - G x) ^ 2) =
        fun x => ((t ^ 2) * (F x) ^ 2 + (-2 * t) * (F x * G x)) + (G x) ^ 2 := by
      ext x; ring
    have hnn : 0 ≤ ∫ x, (t * F x - G x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    rw [heq, integral_add h12 hG2, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    dsimp [a, b, c]; linarith
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · change b ^ 2 ≤ a * c; rw [ha0, hb0]; norm_num
    · exfalso
      have hq := hquad ((c + 1) / (2 * b))
      rw [ha0, mul_zero, zero_sub] at hq
      have hcancel : -2 * ((c + 1) / (2 * b)) * b + c = -1 := by field_simp [hb0]; ring
      linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    have hmul := mul_nonneg (le_of_lt ha_pos) (hquad (b / a))
    have hsimp : a * ((b / a) ^ 2 * a - 2 * (b / a) * b + c) = a * c - b ^ 2 := by
      field_simp [ha0]; ring
    linarith

/-- Local `L²` Schur's test on `B(0, R) × B(0, R + ε)`: for any continuous bounded kernel
`K : ℝ³ × ℝ³ → ℝ` vanishing for `‖x - y‖ ≥ ε` (`0 < ε`, `0 < R`) with row/column `L¹` bounds `≤ A`,
`∫_{x ∈ B(0, R)} (∫ y, K(x, y) f(y) dy)² dx ≤ A² ∫_{y ∈ B(0, R + ε)} f(y)² dy`. -/
lemma schur_l2_ball_le {R ε A B_K : ℝ} (_hR : 0 < R) (_hε : 0 < ε) (hA : 0 ≤ A) (_hBK : 0 ≤ B_K)
    {K : Vec3 × Vec3 → ℝ}
    (hK_cont : Continuous K)
    (hK_supp : ∀ x y : Vec3, ε ≤ ‖x - y‖ → K (x, y) = 0)
    (hK_bd : ∀ x y : Vec3, |K (x, y)| ≤ B_K)
    (hK_row : ∀ x ∈ Metric.ball (0 : Vec3) R,
      (∫ y : Vec3, |K (x, y)|) ≤ A)
    (hK_col : ∀ y ∈ Metric.ball (0 : Vec3) (R + ε),
      (∫ x in Metric.ball (0 : Vec3) R, |K (x, y)|) ≤ A)
    {f : Vec3 → ℝ}
    (hf_loc : LocallyIntegrable f volume)
    (hf2 : IntegrableOn (fun y : Vec3 => (f y) ^ 2) (Metric.ball (0 : Vec3) (R + ε)) volume) :
    IntegrableOn (fun x : Vec3 => (∫ y : Vec3, K (x, y) * f y) ^ 2)
      (Metric.ball (0 : Vec3) R) volume ∧
    (∫ x in Metric.ball (0 : Vec3) R, (∫ y : Vec3, K (x, y) * f y) ^ 2) ≤
      A ^ 2 * ∫ y in Metric.ball (0 : Vec3) (R + ε), (f y) ^ 2 := by
  let BR : Set Vec3 := Metric.ball (0 : Vec3) R
  let BR1 : Set Vec3 := Metric.ball (0 : Vec3) (R + ε)
  let f1 : Vec3 → ℝ := BR1.indicator f
  have hf1_int : Integrable f1 volume := by
    have hc : IntegrableOn f (Metric.closedBall (0 : Vec3) (R + ε)) volume :=
      hf_loc.integrableOn_isCompact (isCompact_closedBall (0 : Vec3) (R + ε))
    exact (hc.mono_set Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
  have hf1_sq_int : Integrable (fun y : Vec3 => (f1 y) ^ 2) volume := by
    refine (hf2.integrable_indicator measurableSet_ball).congr (Eventually.of_forall fun y => ?_)
    dsimp only [f1]
    by_cases hy : y ∈ BR1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; ring
  have heq_f1 : ∀ x ∈ BR, (∫ y : Vec3, K (x, y) * f y) = ∫ y : Vec3, K (x, y) * f1 y := by
    intro x hx
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [f1]
    by_cases hy : y ∈ BR1
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have hxR : ‖x‖ < R := by simpa [BR, Metric.mem_ball, dist_zero_right] using hx
      have hyR : R + ε ≤ ‖y‖ := by
        simpa [BR1, Metric.mem_ball, dist_zero_right, not_lt] using hy
      have hxy : ε ≤ ‖x - y‖ := by
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        linarith
      rw [hK_supp x y hxy, zero_mul]
  -- Continuity and boundedness of `g1 x := ∫ y, K(x, y) * f1 y`
  let g1 : Vec3 → ℝ := fun x => ∫ y : Vec3, K (x, y) * f1 y
  have hK_x : ∀ x : Vec3, Continuous (fun y : Vec3 => K (x, y)) := fun x =>
    hK_cont.comp (continuous_const.prodMk continuous_id)
  have hg1_cont : Continuous g1 := by
    refine MeasureTheory.continuous_of_dominated
      (fun x => (hK_x x).aestronglyMeasurable.mul hf1_int.aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => ?_)
      (hf1_int.norm.const_mul B_K)
      (Eventually.of_forall fun y =>
        (hK_cont.comp (continuous_id.prodMk continuous_const)).mul continuous_const)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hK_bd x y) (abs_nonneg _)
  have hg1_bd : ∀ x : Vec3, |g1 x| ≤ B_K * ∫ y : Vec3, |f1 y| := fun x => by
    have hKx_int : Integrable (fun y : Vec3 => ‖K (x, y) * f1 y‖) volume := by
      refine (hf1_int.abs.const_mul B_K).mono'
        ((hK_x x).aestronglyMeasurable.mul hf1_int.aestronglyMeasurable).norm
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK_bd x y) (abs_nonneg _)
    calc |g1 x| ≤ ∫ y : Vec3, ‖K (x, y) * f1 y‖ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (x, y) * f1 y)
      _ ≤ ∫ y : Vec3, B_K * |f1 y| := by
          refine integral_mono hKx_int (hf1_int.abs.const_mul B_K) fun y => ?_
          dsimp only
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hK_bd x y) (abs_nonneg _)
      _ = B_K * ∫ y : Vec3, |f1 y| := integral_const_mul _ _
  have hg1_sq_BR : IntegrableOn (fun x : Vec3 => (g1 x) ^ 2) BR volume := by
    refine (integrableOn_const (C := (B_K * ∫ y : Vec3, |f1 y|) ^ 2)
      (hs := measure_ball_lt_top.ne)).mono'
      (hg1_cont.pow 2).aestronglyMeasurable.restrict
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (g1 x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg1_bd x) 2
  have hint_BR : IntegrableOn (fun x : Vec3 => (∫ y : Vec3, K (x, y) * f y) ^ 2) BR volume := by
    refine hg1_sq_BR.congr_fun (fun x hx => ?_) measurableSet_ball
    dsimp [g1]; rw [heq_f1 x hx]
  refine ⟨hint_BR, ?_⟩
  have heq_int :
      (∫ x in BR, (∫ y : Vec3, K (x, y) * f y) ^ 2) = ∫ x in BR, (g1 x) ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun x hx => by dsimp [g1]; rw [heq_f1 x hx]
  rw [heq_int]
  -- Pointwise Cauchy–Schwarz `(g1 x)² ≤ A * ∫ y, |K(x, y)| * (f1 y)²` for `x ∈ BR`
  have hK_row_int : ∀ x : Vec3, Integrable (fun y : Vec3 => |K (x, y)|) volume := fun x =>
    (hK_x x).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => by
        simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        simp [hK_supp x y (le_of_lt hy)])
  have hKf2_int : ∀ x : Vec3, Integrable (fun y : Vec3 => |K (x, y)| * (f1 y) ^ 2) volume :=
    fun x =>
      (hf1_sq_int.const_mul B_K).mono'
        ((hK_x x).abs.aestronglyMeasurable.mul hf1_sq_int.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hK_bd x y) (sq_nonneg _))
  have hcs_x : ∀ x ∈ BR,
      (g1 x) ^ 2 ≤ A * ∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2 := by
    intro x hx
    let F : Vec3 → ℝ := fun y => Real.sqrt |K (x, y)|
    let G : Vec3 → ℝ := fun y => Real.sqrt |K (x, y)| * |f1 y|
    have hF2 : (fun y => (F y) ^ 2) = fun y => |K (x, y)| := by
      ext y; exact Real.sq_sqrt (abs_nonneg _)
    have hG2 : (fun y => (G y) ^ 2) = fun y => |K (x, y)| * (f1 y) ^ 2 := by
      ext y; dsimp [G]; rw [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs]
    have hFG : (fun y => F y * G y) = fun y => |K (x, y)| * |f1 y| := by
      ext y; dsimp [F, G]
      rw [← mul_assoc, ← sq, Real.sq_sqrt (abs_nonneg _)]
    have hKf1_int : Integrable (fun y : Vec3 => |K (x, y)| * |f1 y|) volume :=
      (hf1_int.abs.const_mul B_K).mono'
        ((hK_x x).abs.aestronglyMeasurable.mul hf1_int.abs.aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
          exact mul_le_mul_of_nonneg_right (hK_bd x y) (abs_nonneg _))
    have habs_le : |g1 x| ≤ ∫ y : Vec3, |K (x, y)| * |f1 y| := by
      calc |g1 x| ≤ ∫ y : Vec3, ‖K (x, y) * f1 y‖ := by
            simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (x, y) * f1 y)
        _ = ∫ y : Vec3, |K (x, y)| * |f1 y| := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hsq1 : (g1 x) ^ 2 ≤ (∫ y : Vec3, |K (x, y)| * |f1 y|) ^ 2 := by
      rw [← sq_abs (g1 x)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    have hsq2 := sq_integral_le_of_integrable_sq
      (by rw [hF2]; exact hK_row_int x)
      (by rw [hG2]; exact hKf2_int x)
      (by rw [hFG]; exact hKf1_int)
    rw [hF2, hG2, hFG] at hsq2
    calc (g1 x) ^ 2 ≤ (∫ y : Vec3, |K (x, y)|) * (∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2) :=
          le_trans hsq1 hsq2
      _ ≤ A * (∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2) :=
          mul_le_mul_of_nonneg_right (hK_row x hx)
            (integral_nonneg fun y => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  -- Swap `∫_{x ∈ BR}` and `∫_y` via Fubini on `Vec3 × Vec3`
  let Φ : Vec3 × Vec3 → ℝ := fun p => BR.indicator (fun _ => (1 : ℝ)) p.1 *
    (|K (p.1, p.2)| * (f1 p.2) ^ 2)
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    have hdom_prod : Integrable
        (fun p : Vec3 × Vec3 => (BR.indicator (fun _ => B_K) p.1) * ((f1 p.2) ^ 2))
        (volume.prod volume) :=
      ((integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
        measurableSet_ball).mul_prod hf1_sq_int
    have hmeas_Φ : AEStronglyMeasurable Φ (volume.prod volume) := by
      have hm1 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => BR.indicator (fun _ => (1 : ℝ)) p.1)
          (volume.prod volume) :=
        ((measurable_const.indicator measurableSet_ball).comp measurable_fst).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => |K p|) (volume.prod volume) :=
        hK_cont.abs.aestronglyMeasurable
      have hm3 : AEStronglyMeasurable (fun p : Vec3 × Vec3 => (f1 p.2) ^ 2)
          (volume.prod volume) :=
        hf1_sq_int.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact hm1.mul (hm2.mul hm3)
    refine hdom_prod.mono' hmeas_Φ (Eventually.of_forall fun p => ?_)
    dsimp only [Φ]
    by_cases hp1 : p.1 ∈ BR
    · rw [Set.indicator_of_mem hp1, Set.indicator_of_mem hp1, one_mul,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hK_bd p.1 p.2) (sq_nonneg _)
    · rw [Set.indicator_of_notMem hp1, Set.indicator_of_notMem hp1]; simp
  have houter_int : IntegrableOn (fun x : Vec3 => ∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2) BR volume := by
    rw [← integrable_indicator_iff measurableSet_ball]
    refine hΦ_int.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
    dsimp only [Φ]
    by_cases hx : x ∈ BR
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
  have hswap_val :
      (∫ x in BR, ∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2) ≤
        A * ∫ y in BR1, (f y) ^ 2 := by
    have hlhs :
        (∫ x in BR, ∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2) =
          ∫ x : Vec3, ∫ y : Vec3, Φ (x, y) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [Φ]
      by_cases hx : x ∈ BR
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
    rw [hlhs, MeasureTheory.integral_integral_swap hΦ_int]
    have hrhs_eq :
        (∫ y : Vec3, ∫ x : Vec3, Φ (x, y)) =
          ∫ y in BR1, (∫ x in BR, |K (x, y)|) * (f y) ^ 2 := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only [Φ, f1]
      by_cases hy : y ∈ BR1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        have hx_eq : (∫ x : Vec3, BR.indicator (fun _ => (1 : ℝ)) x * (|K (x, y)| * (f y) ^ 2)) =
            (∫ x : Vec3, BR.indicator (fun w => |K (w, y)|) x) * (f y) ^ 2 := by
          rw [← integral_mul_const]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          by_cases hx : x ∈ BR
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, zero_mul]
        rw [hx_eq, integral_indicator measurableSet_ball]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
    rw [hrhs_eq]
    have hcol_int : IntegrableOn (fun y : Vec3 => (∫ x in BR, |K (x, y)|) * (f y) ^ 2) BR1 volume := by
      rw [← integrable_indicator_iff measurableSet_ball]
      refine hΦ_int.integral_prod_right.congr (Eventually.of_forall fun y => ?_)
      dsimp only [Φ, f1]
      by_cases hy : y ∈ BR1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        rw [← integral_indicator measurableSet_ball, ← integral_mul_const]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : x ∈ BR
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul, zero_mul]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
    calc (∫ y in BR1, (∫ x in BR, |K (x, y)|) * (f y) ^ 2)
        ≤ ∫ y in BR1, A * (f y) ^ 2 :=
          setIntegral_mono_on hcol_int (hf2.const_mul A) measurableSet_ball fun y hy =>
            mul_le_mul_of_nonneg_right (hK_col y hy) (sq_nonneg _)
      _ = A * ∫ y in BR1, (f y) ^ 2 := integral_const_mul _ _
  calc (∫ x in BR, (g1 x) ^ 2)
      ≤ ∫ x in BR, A * (∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2) :=
        setIntegral_mono_on hg1_sq_BR (houter_int.const_mul A) measurableSet_ball hcs_x
    _ = A * ∫ x in BR, ∫ y : Vec3, |K (x, y)| * (f1 y) ^ 2 := integral_const_mul _ _
    _ ≤ A * (A * ∫ y in BR1, (f y) ^ 2) := mul_le_mul_of_nonneg_left hswap_val hA
    _ = A ^ 2 * ∫ y in BR1, (f y) ^ 2 := by ring

lemma locallyIntegrable_of_integrableOn_sq_balls {f : Vec3 → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf2 : ∀ R : ℝ, 0 < R → IntegrableOn (fun x : Vec3 => (f x) ^ 2) (Metric.ball (0 : Vec3) R) volume) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hR_sub⟩ := hK.isBounded.subset_ball (0 : Vec3)
  let R1 : ℝ := max R 1
  have hR1_pos : 0 < R1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsub : K ⊆ Metric.ball (0 : Vec3) R1 := fun x hx => by
    have hlt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hx
    have : R ≤ R1 := le_max_left R 1
    simpa [Metric.mem_ball, dist_zero_right] using lt_of_lt_of_le hlt this
  have hdom : IntegrableOn (fun x : Vec3 => (1 : ℝ) + (f x) ^ 2) (Metric.ball (0 : Vec3) R1) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).add (hf2 R1 hR1_pos)
  have hball : IntegrableOn f (Metric.ball (0 : Vec3) R1) volume := by
    refine hdom.mono' hf_meas.restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (|f x| - 1), sq_abs (f x), abs_nonneg (f x)]
  exact hball.mono_set hsub

lemma mollifyScalar3_l2_ball_le {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    {f : Vec3 → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf2 : IntegrableOn (fun y : Vec3 => (f y) ^ 2) (Metric.ball (0 : Vec3) (R + ε)) volume) :
    IntegrableOn (fun x : Vec3 => (mollifyScalar3 ε f x) ^ 2) (Metric.ball (0 : Vec3) R) volume ∧
      (∫ x in Metric.ball (0 : Vec3) R, (mollifyScalar3 ε f x) ^ 2) ≤
        ∫ y in Metric.ball (0 : Vec3) (R + ε), (f y) ^ 2 := by
  obtain ⟨C0, _, _, hC0_pos, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨hcd, _, hnn, heven, hzero, _, _, hint1, hbd, _⟩ := hmol hε
  let K : Vec3 × Vec3 → ℝ := fun p => mollifier3 ε (p.1 - p.2)
  have hK_cont : Continuous K := hcd.continuous.comp (continuous_fst.sub continuous_snd)
  have hK_supp : ∀ x y : Vec3, ε ≤ ‖x - y‖ → K (x, y) = 0 := fun x y hxy =>
    hzero (x - y) (by linarith)
  have hK_bd : ∀ x y : Vec3, |K (x, y)| ≤ C0 / ε ^ 3 := fun x y => by
    dsimp [K]; rw [abs_of_nonneg (hnn _)]; exact hbd _
  have hK_row : ∀ x ∈ Metric.ball (0 : Vec3) R, (∫ y : Vec3, |K (x, y)|) ≤ 1 := by
    intro x _
    have heq : (∫ y : Vec3, |K (x, y)|) = ∫ z : Vec3, mollifier3 ε z := by
      have hsub := integral_sub_left_eq_self (μ := (volume : Measure Vec3)) (mollifier3 ε) x
      rw [← hsub]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp [K]; exact abs_of_nonneg (hnn _)
    rw [heq, hint1]
  have hK_col : ∀ y ∈ Metric.ball (0 : Vec3) (R + ε),
      (∫ x in Metric.ball (0 : Vec3) R, |K (x, y)|) ≤ 1 := by
    intro y _
    have hint_x : Integrable (fun x : Vec3 => |K (x, y)|) volume := by
      refine hK_cont.comp (continuous_id.prodMk continuous_const) |>.abs.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall y ε) fun x hx => ?_)
      simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
      change |K (x, y)| = 0
      rw [hK_supp x y (le_of_lt hx), abs_zero]
    calc (∫ x in Metric.ball (0 : Vec3) R, |K (x, y)|)
        ≤ ∫ x : Vec3, |K (x, y)| :=
          setIntegral_le_integral hint_x (Eventually.of_forall fun _ => abs_nonneg _)
      _ = ∫ z : Vec3, mollifier3 ε z := by
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure Vec3)) (mollifier3 ε) y
          rw [← hsub]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp [K]; exact abs_of_nonneg (hnn _)
      _ = 1 := hint1
  have hschur := schur_l2_ball_le hR hε zero_le_one (by positivity : 0 ≤ C0 / ε ^ 3)
    hK_cont hK_supp hK_bd hK_row hK_col hf_loc hf2
  dsimp only [K] at hschur
  simp_rw [← mollifyScalar3_eq_integral_sub] at hschur
  exact ⟨hschur.1, by simpa only [one_pow, one_mul] using hschur.2⟩

/-- Uniform convergence on compact balls `closedBall 0 R` of `mollifyScalar3 ε f → f` as `ε → 0⁺`
for any continuous `f : ℝ³ → ℝ`. -/
lemma tendstoUniformlyOn_mollifyScalar3_closedBall {R : ℝ} (_hR : 0 ≤ R)
    {f : Vec3 → ℝ} (hf : Continuous f) :
    TendstoUniformlyOn (fun ε x => mollifyScalar3 ε f x) f
      (nhdsWithin 0 (Ioi 0)) (Metric.closedBall (0 : Vec3) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) (R + 1)
  have hK_uc : UniformContinuousOn f K :=
    (isCompact_closedBall (0 : Vec3) (R + 1)).uniformContinuousOn_of_continuous hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hK_uc
  obtain ⟨η, hη_pos, hη_uc⟩ := hK_uc (δ / 2) (by positivity)
  let ε0 : ℝ := min (min η 1) (1 / 2)
  have hε0_pos : 0 < ε0 := lt_min (lt_min hη_pos zero_lt_one) (by norm_num)
  filter_upwards [inter_mem_nhdsWithin _ (Metric.ball_mem_nhds 0 hε0_pos)] with ε hε x hx
  have hε_pos : 0 < ε := hε.1
  have hε_lt : ε < ε0 := by
    have hb : |ε| < ε0 := by simpa [Metric.mem_ball, Real.dist_eq] using hε.2
    rwa [abs_of_pos hε_pos] at hb
  have hε_lt1 : ε < 1 :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_left (min η 1) (1 / 2)) (min_le_right η 1))
  have hε_lt_η : ε < η :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_left (min η 1) (1 / 2)) (min_le_left η 1))
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨hcd, hcpt, hnn, _, hzero, _, hint_ρ, hint1, _⟩ := hmol hε_pos
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable
  have hconv_eq : mollifyScalar3 ε f x - f x =
      ∫ t : Vec3, mollifier3 ε t * (f (x - t) - f x) := by
    unfold mollifyScalar3 convolution
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hconst : f x = ∫ t : Vec3, mollifier3 ε t * f x := by
      rw [integral_mul_const, hint1, one_mul]
    have hint_prod : Integrable (fun t : Vec3 => mollifier3 ε t * f (x - t)) volume :=
      (hcd.continuous.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hcpt.isCompact fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport ht])
    conv_lhs => rw [hconst]
    rw [← integral_sub hint_prod (hint_ρ.mul_const (f x))]
    refine integral_congr_ae (Eventually.of_forall fun t => by ring)
  rw [Real.dist_eq, abs_sub_comm, hconv_eq]
  have hint_diff : Integrable (fun t : Vec3 => mollifier3 ε t * |f (x - t) - f x|) volume :=
    (hcd.continuous.mul ((hf.comp (continuous_const.sub continuous_id)).sub
      continuous_const).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hcpt.isCompact fun t ht => by
        simp [image_eq_zero_of_notMem_tsupport ht])
  have hpw_le : ∀ t : Vec3,
      mollifier3 ε t * |f (x - t) - f x| ≤ mollifier3 ε t * (δ / 2) := by
    intro t
    by_cases ht : (2 / 3 : ℝ) * ε ≤ ‖t‖
    · rw [hzero t ht, zero_mul, zero_mul]
    · have ht_lt : ‖t‖ < ε := by linarith
      have hx_K : x ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right] at hx ⊢
        linarith
      have hxt_K : x - t ∈ K := by
        simp only [K, Metric.mem_closedBall, dist_zero_right] at hx ⊢
        calc ‖x - t‖ ≤ ‖x‖ + ‖t‖ := norm_sub_le x t
          _ ≤ R + 1 := by linarith
      have hdist_xt : dist (x - t) x < η := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact lt_trans ht_lt hε_lt_η
      have hf_lt : |f (x - t) - f x| ≤ δ / 2 :=
        le_of_lt (by simpa [Real.dist_eq] using hη_uc (x - t) hxt_K x hx_K hdist_xt)
      exact mul_le_mul_of_nonneg_left hf_lt (hnn t)
  calc |∫ t : Vec3, mollifier3 ε t * (f (x - t) - f x)|
      ≤ ∫ t : Vec3, ‖mollifier3 ε t * (f (x - t) - f x)‖ := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t : Vec3 => mollifier3 ε t * (f (x - t) - f x))
    _ = ∫ t : Vec3, mollifier3 ε t * |f (x - t) - f x| := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only; rw [norm_mul, Real.norm_of_nonneg (hnn t), Real.norm_eq_abs]
    _ ≤ ∫ t : Vec3, mollifier3 ε t * (δ / 2) :=
        integral_mono hint_diff (hint_ρ.mul_const (δ / 2)) hpw_le
    _ = δ / 2 := by rw [integral_mul_const, hint1, one_mul]
    _ < δ := by linarith

/-- Local `L²(B(0, R))` convergence `mollifyScalar3 ε f → f` as `ε → 0⁺`. -/
lemma tendsto_mollifyScalar3_l2_ball {R : ℝ} (hR : 0 < R)
    {f : Vec3 → ℝ} (hf_loc : LocallyIntegrable f volume)
    (hf2 : IntegrableOn (fun x : Vec3 => (f x) ^ 2) (Metric.ball (0 : Vec3) (R + 1)) volume) :
    Tendsto (fun ε : ℝ => ∫ x in Metric.ball (0 : Vec3) R, (mollifyScalar3 ε f x - f x) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  let BR : Set Vec3 := Metric.ball (0 : Vec3) R
  let BR1 : Set Vec3 := Metric.ball (0 : Vec3) (R + 1)
  let f1 : Vec3 → ℝ := BR1.indicator f
  have hf1_L2 : MemLp f1 2 volume := by
    have hmeas : AEStronglyMeasurable f1 volume :=
      hf_loc.aestronglyMeasurable.indicator measurableSet_ball
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (hf2.integrable_indicator measurableSet_ball).congr (Eventually.of_forall fun y => ?_)
    dsimp only [f1]
    by_cases hy : y ∈ BR1
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Real.norm_eq_abs, sq_abs]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy]; simp
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hVR_pos : 0 < (volume BR).toReal + 1 := by positivity
  let η : ℝ := Real.sqrt (δ / 12)
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hd := Lp.boundedContinuousFunction_dense ℝ (volume : Measure Vec3) (p := 2) (by norm_num)
  obtain ⟨u, hu_ball, hu_mem⟩ := Metric.dense_iff.mp hd (hf1_L2.toLp f1) η hη_pos
  change u ∈ Lp.boundedContinuousFunction ℝ 2 volume at hu_mem
  unfold Lp.boundedContinuousFunction at hu_mem
  rw [AddSubgroup.mem_addSubgroupOf] at hu_mem
  rcases hu_mem with ⟨h, hh⟩
  have h_ae : (u : Vec3 → ℝ) =ᵐ[volume] h := by
    have hae := ContinuousMap.coeFn_toAEEqFun (volume : Measure Vec3) h.toContinuousMap
    rw [← hh]; exact hae
  have hh_L2 : MemLp (h : Vec3 → ℝ) 2 volume := (Lp.memLp u).ae_eq h_ae
  have hdist_L2 : (∫ y : Vec3, (f1 y - h y) ^ 2) < δ / 12 := by
    have heq : hh_L2.toLp (h : Vec3 → ℝ) = u := by
      rw [Lp.ext_iff]; exact hh_L2.coeFn_toLp.trans h_ae.symm
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← heq] at hu_ball
    have hsq_lt : ‖hf1_L2.toLp f1 - hh_L2.toLp (h : Vec3 → ℝ)‖ ^ 2 < η ^ 2 :=
      pow_lt_pow_left₀ hu_ball (norm_nonneg _) two_ne_zero
    have hη_sq : η ^ 2 = δ / 12 := Real.sq_sqrt (by positivity)
    have hnorm_sq :
        ‖hf1_L2.toLp f1 - hh_L2.toLp (h : Vec3 → ℝ)‖ ^ 2 = ∫ y : Vec3, (f1 y - h y) ^ 2 := by
      let v : Lp ℝ 2 (volume : Measure Vec3) := hf1_L2.toLp f1 - hh_L2.toLp (h : Vec3 → ℝ)
      have hv_inner : ‖v‖ ^ 2 = @inner ℝ _ _ v v := by
        rw [← real_inner_self_eq_norm_sq]
      rw [hv_inner, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hf1_L2.toLp f1) (hh_L2.toLp _),
        hf1_L2.coeFn_toLp, hh_L2.coeFn_toLp] with y h1 h2 h3
      dsimp only [v]
      rw [h1, Pi.sub_apply, h2, h3]
      simp [sq]
    linarith
  -- Uniform convergence of `mollifyScalar3 ε h → h` on `closedBall 0 R`
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_mollifyScalar3_closedBall (le_of_lt hR) h.continuous)
    (Real.sqrt (δ / (9 * ((volume BR).toReal + 1))))
    (Real.sqrt_pos.mpr (div_pos hδ (by positivity)))
  filter_upwards [hunif, inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))]
    with ε hε_unif hε_half
  have hε_pos : 0 < ε := hε_half.1
  have hε_lt_half : ε < 1 / 2 := by
    have hb : |ε| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hε_half.2
    rwa [abs_of_pos hε_pos] at hb
  -- On `BR`, `mollifyScalar3 ε f x = mollifyScalar3 ε f1 x` since `ε < 1`
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨_, _, _, _, hzero_ε, _⟩ := hmol hε_pos
  have heq_moll_BR : ∀ x ∈ BR, mollifyScalar3 ε f x = mollifyScalar3 ε f1 x := by
    intro x hx
    rw [mollifyScalar3_eq_integral_sub, mollifyScalar3_eq_integral_sub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [f1]
    by_cases hy : y ∈ BR1
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have hxR : ‖x‖ < R := by simpa [BR, Metric.mem_ball, dist_zero_right] using hx
      have hyR : R + 1 ≤ ‖y‖ := by simpa [BR1, Metric.mem_ball, dist_zero_right, not_lt] using hy
      have hxy : (2 / 3 : ℝ) * ε ≤ ‖x - y‖ := by
        have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
          calc ‖y‖ = ‖x - (x - y)‖ := by abel_nf
            _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        linarith
      rw [hzero_ε (x - y) hxy, zero_mul]
  have heq_f_BR : ∀ x ∈ BR, f x = f1 x := fun x hx => by
    have hx1 : x ∈ BR1 := Metric.ball_subset_ball (by linarith) hx
    exact (Set.indicator_of_mem hx1 _).symm
  -- Split `(moll f1 - f1)² ≤ 3 (moll(f1 - h))² + 3 (moll h - h)² + 3 (h - f1)²`
  have hlin_moll : ∀ x : Vec3,
      mollifyScalar3 ε f1 x - mollifyScalar3 ε (h : Vec3 → ℝ) x =
        mollifyScalar3 ε (fun y => f1 y - h y) x := by
    intro x
    rw [mollifyScalar3_eq_integral_sub, mollifyScalar3_eq_integral_sub,
      mollifyScalar3_eq_integral_sub]
    obtain ⟨hcd_ε, hcpt_ε, _⟩ := hmol hε_pos
    have hi1 : Integrable (fun y : Vec3 => mollifier3 ε (x - y) * f1 y) volume := by
      have hc : IntegrableOn f1 (Metric.closedBall x ε) volume :=
        (hf1_L2.locallyIntegrable one_le_two).integrableOn_isCompact (isCompact_closedBall x ε)
      obtain ⟨C0, _, _, _, _, _, hm0⟩ := mollifier3_properties
      have hbd0 := (hm0 hε_pos).2.2.2.2.2.2.2.2.1
      have hnn0 := (hm0 hε_pos).2.2.1
      have hz0 := (hm0 hε_pos).2.2.2.2.1
      refine ((hc.integrable_indicator Metric.isClosed_closedBall.measurableSet).norm.const_mul
        (C0 / ε ^ 3)).mono'
        ((hcd_ε.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hf1_L2.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hnn0 _)]
      by_cases hy : y ∈ Metric.closedBall x ε
      · rw [Set.indicator_of_mem hy]
        exact mul_le_mul_of_nonneg_right (hbd0 _) (norm_nonneg _)
      · simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        rw [hz0 (x - y) (by linarith), zero_mul, Set.indicator_of_notMem (by
          simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; linarith), norm_zero, mul_zero]
    have hi2 : Integrable (fun y : Vec3 => mollifier3 ε (x - y) * h y) volume :=
      ((hcd_ε.continuous.comp (continuous_const.sub continuous_id)).mul
        h.continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => by
          simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
          simp [hzero_ε (x - y) (by linarith)])
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hsub_loc : LocallyIntegrable (fun y : Vec3 => f1 y - h y) volume :=
    (hf1_L2.sub hh_L2).locallyIntegrable one_le_two
  have hsub_sq : Integrable (fun y : Vec3 => (f1 y - h y) ^ 2) volume :=
    (hf1_L2.sub hh_L2).integrable_sq
  have hmoll_sub := mollifyScalar3_l2_ball_le hR hε_pos hsub_loc hsub_sq.integrableOn
  have hmoll_h_cont : Continuous (fun x => (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2) :=
    (((mollifyScalar3_contDiff hε_pos (hh_L2.locallyIntegrable one_le_two)).continuous.sub
      h.continuous).pow 2)
  have hmoll_h_le_BR : ∀ x ∈ BR,
      (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2 ≤ δ / (9 * ((volume BR).toReal + 1)) := by
    intro x hx
    have hd_lt := hε_unif x (Metric.ball_subset_closedBall hx)
    rw [Real.dist_eq, abs_sub_comm] at hd_lt
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hd_lt) 2
    rwa [sq_abs, Real.sq_sqrt (le_of_lt (div_pos hδ (by positivity)))] at hsq
  have hmoll_h_int : IntegrableOn (fun x => (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2) BR volume := by
    refine (integrableOn_const (C := δ / (9 * ((volume BR).toReal + 1)))
      (hs := measure_ball_lt_top.ne)).mono'
      hmoll_h_cont.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hmoll_h_le_BR x hx
  have hmoll_h_bound :
      (∫ x in BR, (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2) < δ / 9 := by
    have hle := setIntegral_mono_on hmoll_h_int
      (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball hmoll_h_le_BR
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    have hvol_nn : 0 ≤ (volume BR).toReal := ENNReal.toReal_nonneg
    have hstrict : (volume BR).toReal * (δ / (9 * ((volume BR).toReal + 1))) < δ / 9 := by
      have h1 : (volume BR).toReal < (volume BR).toReal + 1 := by linarith
      have heq_r : (volume BR).toReal * (δ / (9 * ((volume BR).toReal + 1))) =
          (δ / 9) * ((volume BR).toReal / ((volume BR).toReal + 1)) := by
        field_simp [ne_of_gt hVR_pos]
      rw [heq_r]
      calc (δ / 9) * ((volume BR).toReal / ((volume BR).toReal + 1))
          < (δ / 9) * 1 :=
            mul_lt_mul_of_pos_left ((div_lt_one hVR_pos).mpr h1) (by positivity)
        _ = δ / 9 := mul_one _
    exact lt_of_le_of_lt hle hstrict
  have hpw_3 : ∀ x ∈ BR,
      (mollifyScalar3 ε f x - f x) ^ 2 ≤
        3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2 +
        3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2 +
        3 * (f1 x - h x) ^ 2 := by
    intro x hx
    rw [heq_moll_BR x hx, heq_f_BR x hx, ← hlin_moll x]
    let a := mollifyScalar3 ε f1 x - mollifyScalar3 ε (h : Vec3 → ℝ) x
    let b := mollifyScalar3 ε (h : Vec3 → ℝ) x - h x
    let c := h x - f1 x
    have hid : mollifyScalar3 ε f1 x - f1 x = a + b + c := by dsimp [a, b, c]; ring
    have hc2 : (f1 x - h x) ^ 2 = c ^ 2 := by dsimp [c]; ring
    rw [hid, hc2]
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (b - c)]
  have hint_lhs : IntegrableOn (fun x => (mollifyScalar3 ε f x - f x) ^ 2) BR volume := by
    have hrhs_i : IntegrableOn
        (fun x => 3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2 +
          3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2 + 3 * (f1 x - h x) ^ 2) BR volume :=
      ((hmoll_sub.1.const_mul 3).add (hmoll_h_int.const_mul 3)).add
        (hsub_sq.integrableOn.const_mul 3)
    have hmeas_l : AEStronglyMeasurable (fun x => (mollifyScalar3 ε f x - f x) ^ 2)
        (volume.restrict BR) :=
      (((mollifyScalar3_contDiff hε_pos hf_loc).continuous.aestronglyMeasurable.sub
        hf_loc.aestronglyMeasurable).pow 2).restrict
    refine hrhs_i.mono' hmeas_l ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpw_3 x hx
  have hint_tot :
      (∫ x in BR, (mollifyScalar3 ε f x - f x) ^ 2) ≤
        3 * (∫ x in BR, (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2) +
        3 * (∫ x in BR, (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2) +
        3 * (∫ x in BR, (f1 x - h x) ^ 2) := by
    have hi1 : IntegrableOn (fun x => 3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2) BR volume :=
      hmoll_sub.1.const_mul 3
    have hi2 : IntegrableOn (fun x => 3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2) BR volume :=
      hmoll_h_int.const_mul 3
    have hi3 : IntegrableOn (fun x => 3 * (f1 x - h x) ^ 2) BR volume :=
      (hsub_sq.const_mul 3).integrableOn
    have hi123 : IntegrableOn
        (fun x => 3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2 +
          3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2 + 3 * (f1 x - h x) ^ 2) BR volume :=
      (hi1.add hi2).add hi3
    calc (∫ x in BR, (mollifyScalar3 ε f x - f x) ^ 2)
        ≤ ∫ x in BR, (3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2 +
            3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2 + 3 * (f1 x - h x) ^ 2) :=
          setIntegral_mono_on hint_lhs hi123 measurableSet_ball hpw_3
      _ = ∫ x in BR,
            ((fun x => 3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2 : Vec3 → ℝ) +
             (fun x => 3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2 : Vec3 → ℝ)) x +
            3 * (f1 x - h x) ^ 2 := rfl
      _ = (∫ x in BR,
            3 * (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2 +
            3 * (mollifyScalar3 ε (h : Vec3 → ℝ) x - h x) ^ 2) +
          (∫ x in BR, 3 * (f1 x - h x) ^ 2) :=
            integral_add (hi1.add hi2) hi3
      _ = _ := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_const_mul]
  have hb1 : (∫ x in BR, (mollifyScalar3 ε (fun y => f1 y - h y) x) ^ 2) < δ / 12 :=
    lt_of_le_of_lt hmoll_sub.2
      (lt_of_le_of_lt (setIntegral_le_integral hsub_sq (Eventually.of_forall fun _ => sq_nonneg _))
        hdist_L2)
  have hb3 : (∫ x in BR, (f1 x - h x) ^ 2) < δ / 12 :=
    lt_of_le_of_lt (setIntegral_le_integral hsub_sq (Eventually.of_forall fun _ => sq_nonneg _))
      hdist_L2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

/-! ### 3. Friedrichs mollifier commutator (`L²_loc → H¹_loc`) and cone-averaged Grönwall uniqueness -/

/-- Componentwise Friedrichs mollification `(ρ_ε ⋆ w)(x)_r` of a spinor field `w : ℝ³ → ℝ⁸`. -/
def mollifySpinor3 (ε : ℝ) (w : SpinorField3) (x : Vec3) : Spinor8 :=
  fun r => mollifyScalar3 ε (fun y => w y r) x

lemma mollifySpinor3_contDiff {ε : ℝ} (hε : 0 < ε) {w : SpinorField3}
    (hw : ∀ r : Fin 8, LocallyIntegrable (fun x => w x r) volume) (r : Fin 8) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x => mollifySpinor3 ε w x r) :=
  mollifyScalar3_contDiff hε (hw r)

/-- Distributional `L²_loc` solution of `𝒟̂ w = 0` tested against all `C²_c(ℝ³; ℝ⁸)` spinor fields
with respect to the Riemannian volume density `volForm3 g₀` (since `𝒟̂` is formally self-adjoint
on `L²(ℝ³, volForm3 dx; ℝ⁸)` by `senWittenDirac3_integral_selfAdjoint`). -/
def IsWeakSenWittenDiracZero3 (g0 k0 : Sym2Field3) (w : SpinorField3) : Prop :=
  (∀ r : Fin 8, LocallyIntegrable (fun x => w x r) volume) ∧
  (∀ (R : ℝ) (r : Fin 8), 0 < R →
    IntegrableOn (fun x => (w x r) ^ 2) (Metric.ball (0 : Vec3) R) volume) ∧
  ∀ u : SpinorField3,
    (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) →
    (∀ r : Fin 8, HasCompactSupport (fun x => u x r)) →
    (∫ x : Vec3, volForm3 g0 x * dotProduct (w x) (senWittenDirac3 g0 k0 u x)) = 0

/-- Adjoint test spinor `u_{x, ε, r₀}(y) = (volForm3 g₀ y)⁻¹ ρ_ε(x - y) e_{r₀}` for the Friedrichs
Dirac commutator operator. -/
private def diracCommTestSpinor3 (g0 : Sym2Field3) (ε : ℝ) (x : Vec3) (r0 : Fin 8) :
    SpinorField3 :=
  fun y r => if r = r0 then (volForm3 g0 y)⁻¹ * mollifier3 ε (x - y) else 0

private lemma diracCommTestSpinor3_smooth_cpt
    {g0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    {ε : ℝ} (hε : 0 < ε) (x : Vec3) (r0 : Fin 8) :
    (∀ r : Fin 8, ContDiff ℝ 3 (fun y => diracCommTestSpinor3 g0 ε x r0 y r)) ∧
    (∀ r : Fin 8, HasCompactSupport (fun y => diracCommTestSpinor3 g0 ε x r0 y r)) := by
  obtain ⟨_, _, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  have hvol_ne : ∀ y : Vec3, volForm3 g0 y ≠ 0 := fun y =>
    ne_of_gt (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.1
  have hφ_cd : ContDiff ℝ 3 (fun y : Vec3 => (volForm3 g0 y)⁻¹ * mollifier3 ε (x - y)) :=
    (hc_vol.inv hvol_ne).mul (((hmol hε).1.of_le (by simp)).comp (contDiff_const.sub contDiff_id))
  have hφ_cpt : HasCompactSupport (fun y : Vec3 => (volForm3 g0 y)⁻¹ * mollifier3 ε (x - y)) := by
    refine HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => ?_
    simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
    rw [(hmol hε).2.2.2.2.1 (x - y) (by linarith), mul_zero]
  refine ⟨fun r => ?_, fun r => ?_⟩
  · by_cases hr : r = r0
    · simpa [diracCommTestSpinor3, hr] using hφ_cd
    · simpa [diracCommTestSpinor3, hr] using (contDiff_const : ContDiff ℝ 3 fun _ : Vec3 => (0 : ℝ))
  · by_cases hr : r = r0
    · simpa [diracCommTestSpinor3, hr] using hφ_cpt
    · simp only [diracCommTestSpinor3, hr, ↓reduceIte]
      exact (HasCompactSupport.zero : HasCompactSupport (0 : Vec3 → ℝ))

/-- Explicit zero-order coefficient `Ψ_adj` in `volForm3(y) · (𝒟̂ u_{x, ε, r₀})(y)_s`. -/
private def diracCommAdjZero3 (g0 k0 : Sym2Field3) (r0 s : Fin 8) (y : Vec3) : ℝ :=
  ∑ i : Fin 3,
    (volForm3 g0 y * pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y * cliffGamma3 g0 y i s r0 +
     ∑ q : Fin 8, cliffGamma3 g0 y i s q * senWittenConnMat3 g0 k0 y i q r0)

/-- Exact kernel `K_{ε, r₀, s}(x, y)` of the Friedrichs commutator operator
`(T_ε h)(x)_{r₀} = (𝒟̂(ρ_ε ⋆ h))(x)_{r₀} - ∫ volForm3(y) ⟨h(y), (𝒟̂ u_{x, ε, r₀})(y)⟩ dy`. -/
private def diracCommKernel3 (g0 k0 : Sym2Field3) (ε : ℝ) (r0 s : Fin 8) (p : Vec3 × Vec3) : ℝ :=
  (∑ i : Fin 3,
    (cliffGamma3 g0 p.1 i r0 s - cliffGamma3 g0 p.2 i r0 s) *
      pderiv3 i (mollifier3 ε) (p.1 - p.2)) +
  mollifier3 ε (p.1 - p.2) *
    ((∑ i : Fin 3, ∑ q : Fin 8,
        cliffGamma3 g0 p.1 i r0 q * senWittenConnMat3 g0 k0 p.1 i q s) -
      diracCommAdjZero3 g0 k0 r0 s p.2)

private lemma diracComm_operator_eq_kernel_sum
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_cont : ∀ i j : Fin 3, Continuous (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    {ε : ℝ} (hε : 0 < ε)
    {h : SpinorField3}
    (hh_loc : ∀ r : Fin 8, LocallyIntegrable (fun x => h x r) volume)
    (x : Vec3) (r0 : Fin 8) :
    senWittenDirac3 g0 k0 (mollifySpinor3 ε h) x r0 -
      (∫ y : Vec3, volForm3 g0 y *
        dotProduct (h y) (senWittenDirac3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y)) =
    ∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * h y s := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  have hvol_pos : ∀ y : Vec3, 0 < volForm3 g0 y := fun y =>
    (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.1
  have hvol_ne : ∀ y : Vec3, volForm3 g0 y ≠ 0 := fun y => ne_of_gt (hvol_pos y)
  have hvinv_cd : ContDiff ℝ 3 (fun y : Vec3 => (volForm3 g0 y)⁻¹) := hc_vol.inv hvol_ne
  have hmol_cd1 : ContDiff ℝ 1 (mollifier3 ε) := (hmol hε).1.of_le (by simp)
  -- Pointwise identity for `volForm3 g0 y * senWittenDirac3 g0 k0 (diracCommTestSpinor3 ...) y s`
  have hpt_adj : ∀ (y : Vec3) (s : Fin 8),
      volForm3 g0 y * senWittenDirac3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y s =
        (∑ i : Fin 3, cliffGamma3 g0 y i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
        mollifier3 ε (x - y) * diracCommAdjZero3 g0 k0 r0 s y := by
    intro y s
    have hpd_u : ∀ (i : Fin 3) (q : Fin 8),
        pderiv3 i (fun w => diracCommTestSpinor3 g0 ε x r0 w q) y =
          if q = r0 then
            pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y * mollifier3 ε (x - y) -
              (volForm3 g0 y)⁻¹ * pderiv3 i (mollifier3 ε) (x - y)
          else 0 := by
      intro i q
      by_cases hq : q = r0
      · simp only [diracCommTestSpinor3, hq, ↓reduceIte]
        have hd1 : DifferentiableAt ℝ (fun w => (volForm3 g0 w)⁻¹) y :=
          hvinv_cd.differentiable (by norm_num) y
        have hd2 : DifferentiableAt ℝ (fun w => mollifier3 ε (x - w)) y :=
          (hmol_cd1.comp (contDiff_const.sub contDiff_id)).differentiable one_ne_zero y
        rw [pderiv3_mul i hd1 hd2, pderiv3_sub_const_left i hmol_cd1 x y]
        ring
      · simp only [diracCommTestSpinor3, hq, ↓reduceIte, pderiv3_const]
    have hgam_tr : ∀ i : Fin 3, cliffGamma3 g0 y i s r0 = -cliffGamma3 g0 y i r0 s := fun i => by
      have ht := congrFun (congrFun (cliffGamma3_transpose g0 y i) r0) s
      simpa [Matrix.transpose_apply] using ht
    have hdirac_i : ∀ i : Fin 3,
        ((cliffGamma3 g0 y i).mulVec
          (senWittenCov3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y i)) s =
        cliffGamma3 g0 y i s r0 *
          (pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y * mollifier3 ε (x - y) -
            (volForm3 g0 y)⁻¹ * pderiv3 i (mollifier3 ε) (x - y)) +
        ∑ q : Fin 8, cliffGamma3 g0 y i s q *
          (senWittenConnMat3 g0 k0 y i q r0 * ((volForm3 g0 y)⁻¹ * mollifier3 ε (x - y))) := by
      intro i
      unfold senWittenCov3 pderivSpinor3
      simp only [Matrix.mulVec, dotProduct, Pi.add_apply, hpd_u]
      simp only [diracCommTestSpinor3, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit : ∀ i : Fin 3,
        volForm3 g0 y *
          ((cliffGamma3 g0 y i).mulVec
            (senWittenCov3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y i) s) =
        cliffGamma3 g0 y i r0 s * pderiv3 i (mollifier3 ε) (x - y) +
          mollifier3 ε (x - y) *
            (volForm3 g0 y * pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y * cliffGamma3 g0 y i s r0 +
             ∑ q : Fin 8, cliffGamma3 g0 y i s q * senWittenConnMat3 g0 k0 y i q r0) := by
      intro i
      rw [hdirac_i i]
      have hv1 : volForm3 g0 y * (volForm3 g0 y)⁻¹ = 1 := mul_inv_cancel₀ (hvol_ne y)
      calc volForm3 g0 y *
              (cliffGamma3 g0 y i s r0 *
                (pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y * mollifier3 ε (x - y) -
                  (volForm3 g0 y)⁻¹ * pderiv3 i (mollifier3 ε) (x - y)) +
               ∑ q : Fin 8, cliffGamma3 g0 y i s q *
                (senWittenConnMat3 g0 k0 y i q r0 * ((volForm3 g0 y)⁻¹ * mollifier3 ε (x - y))))
          = volForm3 g0 y * pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y *
              cliffGamma3 g0 y i s r0 * mollifier3 ε (x - y) -
            (volForm3 g0 y * (volForm3 g0 y)⁻¹) *
              cliffGamma3 g0 y i s r0 * pderiv3 i (mollifier3 ε) (x - y) +
            (volForm3 g0 y * (volForm3 g0 y)⁻¹) * mollifier3 ε (x - y) *
              ∑ q : Fin 8, cliffGamma3 g0 y i s q * senWittenConnMat3 g0 k0 y i q r0 := by
            have hsum_pull :
                (∑ q : Fin 8, cliffGamma3 g0 y i s q *
                  (senWittenConnMat3 g0 k0 y i q r0 * ((volForm3 g0 y)⁻¹ * mollifier3 ε (x - y)))) =
                ((volForm3 g0 y)⁻¹ * mollifier3 ε (x - y)) *
                  ∑ q : Fin 8, cliffGamma3 g0 y i s q * senWittenConnMat3 g0 k0 y i q r0 := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun q _ => by ring
            rw [hsum_pull]; ring
        _ = _ := by
            rw [hv1, hgam_tr i]
            ring
    unfold senWittenDirac3 diracCommAdjZero3
    rw [Finset.sum_apply, Finset.mul_sum]
    calc (∑ i : Fin 3,
            volForm3 g0 y *
              ((cliffGamma3 g0 y i).mulVec
                (senWittenCov3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y i) s))
        = ∑ i : Fin 3,
            (cliffGamma3 g0 y i r0 s * pderiv3 i (mollifier3 ε) (x - y) +
              mollifier3 ε (x - y) *
                (volForm3 g0 y * pderiv3 i (fun w => (volForm3 g0 w)⁻¹) y * cliffGamma3 g0 y i s r0 +
                 ∑ q : Fin 8, cliffGamma3 g0 y i s q * senWittenConnMat3 g0 k0 y i q r0)) :=
          Finset.sum_congr rfl fun i _ => hsplit i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  -- Continuity and compact-support integrability of each piece against `h y s`
  have hgam_cont : ∀ (i : Fin 3) (a b : Fin 8), Continuous (fun y => cliffGamma3 g0 y i a b) := by
    intro i a b
    unfold cliffGamma3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun c _ => (hc_E c i).continuous.mul continuous_const
  have hM_cont : ∀ (i : Fin 3) (a b : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y i a b) := by
    intro i a b
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_cont i l).mul (hc_E c l).continuous).mul
        continuous_const)
  have hadj_cont : ∀ s : Fin 8, Continuous (diracCommAdjZero3 g0 k0 r0 s) := by
    intro s
    unfold diracCommAdjZero3
    exact continuous_finsetSum _ fun i _ =>
      ((hc_vol.continuous.mul (contDiff_pderiv3 i hvinv_cd).continuous).mul
        (hgam_cont i s r0)).add
        (continuous_finsetSum _ fun q _ => (hgam_cont i s q).mul (hM_cont i q r0))
  have hint_cpt_mul : ∀ {φ : Vec3 → ℝ} (s : Fin 8),
      Continuous φ → (∀ y : Vec3, ε ≤ ‖x - y‖ → φ y = 0) →
      Integrable (fun y : Vec3 => φ y * h y s) volume := by
    intro φ s hφ_cont hφ_supp
    have hc_ball : IntegrableOn (fun y => h y s) (Metric.closedBall x ε) volume :=
      (hh_loc s).integrableOn_isCompact (isCompact_closedBall x ε)
    obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall x ε).exists_bound_of_continuousOn hφ_cont.continuousOn
    let Bφ : ℝ := max Mφ 0 + 1
    refine ((hc_ball.integrable_indicator Metric.isClosed_closedBall.measurableSet).norm.const_mul
      Bφ).mono' (hφ_cont.aestronglyMeasurable.mul (hh_loc s).aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    by_cases hy : y ∈ Metric.closedBall x ε
    · rw [Set.indicator_of_mem hy]
      have hb := hMφ y hy
      rw [Real.norm_eq_abs] at hb ⊢
      exact mul_le_mul_of_nonneg_right (by dsimp [Bφ]; linarith [le_max_left Mφ 0]) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hy]
      simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
      rw [hφ_supp y (le_of_lt hy)]
      simp
  have hzero_mol : ∀ y : Vec3, ε ≤ ‖x - y‖ → mollifier3 ε (x - y) = 0 := fun y hy =>
    (hmol hε).2.2.2.2.1 (x - y) (by linarith)
  have hzero_dmol : ∀ (i : Fin 3) (y : Vec3), ε ≤ ‖x - y‖ → pderiv3 i (mollifier3 ε) (x - y) = 0 :=
    fun i y hy => (hmol hε).2.2.2.2.2.2.2.2.2.1 i (x - y) (by linarith)
  -- Expand the first term `senWittenDirac3 g0 k0 (mollifySpinor3 ε h) x r0`
  have hterm1 :
      senWittenDirac3 g0 k0 (mollifySpinor3 ε h) x r0 =
        ∑ s : Fin 8, ∫ y : Vec3,
          ((∑ i : Fin 3, cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
           mollifier3 ε (x - y) *
             (∑ i : Fin 3, ∑ q : Fin 8,
               cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s := by
    unfold senWittenDirac3 senWittenCov3 pderivSpinor3 mollifySpinor3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
    simp_rw [fun i s => pderiv3_mollifyScalar3_eq_integral_sub i hε (hh_loc s) x,
      fun s => mollifyScalar3_eq_integral_sub ε (fun y => h y s) x]
    have hpull_each : ∀ s : Fin 8,
        (∫ y : Vec3,
          ((∑ i : Fin 3, cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
           mollifier3 ε (x - y) *
             (∑ i : Fin 3, ∑ q : Fin 8,
               cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s) =
        (∑ i : Fin 3, cliffGamma3 g0 x i r0 s *
          ∫ y : Vec3, pderiv3 i (mollifier3 ε) (x - y) * h y s) +
        (∑ i : Fin 3, ∑ q : Fin 8,
          cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s) *
          ∫ y : Vec3, mollifier3 ε (x - y) * h y s := by
      intro s
      have hi_d : ∀ i : Fin 3,
          Integrable (fun y : Vec3 =>
            (cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) * h y s) volume :=
        fun i => hint_cpt_mul s
          (continuous_const.mul ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
            (continuous_const.sub continuous_id)))
          (fun y hy => by rw [hzero_dmol i y hy, mul_zero])
      have hi_0 : Integrable (fun y : Vec3 =>
          (mollifier3 ε (x - y) *
            (∑ i : Fin 3, ∑ q : Fin 8,
              cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s) volume :=
        hint_cpt_mul s
          (((hmol hε).1.continuous.comp (continuous_const.sub continuous_id)).mul continuous_const)
          (fun y hy => by rw [hzero_mol y hy, zero_mul])
      have heq_fn :
          (fun y : Vec3 =>
            ((∑ i : Fin 3, cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
             mollifier3 ε (x - y) *
               (∑ i : Fin 3, ∑ q : Fin 8,
                 cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s) =
          fun y : Vec3 =>
            (∑ i : Fin 3,
              (cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) * h y s) +
            ((mollifier3 ε (x - y) *
              (∑ i : Fin 3, ∑ q : Fin 8,
                cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s) := by
        ext y; simp [add_mul, Finset.sum_mul]
      rw [heq_fn, integral_add (integrable_finsetSum Finset.univ fun i _ => hi_d i) hi_0,
        integral_finsetSum Finset.univ (fun i _ => hi_d i)]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hm : (fun y : Vec3 =>
            (cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) * h y s) =
            fun y : Vec3 => cliffGamma3 g0 x i r0 s * (pderiv3 i (mollifier3 ε) (x - y) * h y s) := by
          ext y; ring
        rw [hm, integral_const_mul]
      · have hm : (fun y : Vec3 =>
            (mollifier3 ε (x - y) *
              (∑ i : Fin 3, ∑ q : Fin 8,
                cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s) =
            fun y : Vec3 =>
              (∑ i : Fin 3, ∑ q : Fin 8,
                cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s) *
              (mollifier3 ε (x - y) * h y s) := by
          ext y; ring
        rw [hm, integral_const_mul]
    simp_rw [hpull_each]
    simp only [Fin.sum_univ_three, Fin.sum_univ_eight]
    ring
  -- Expand the second term `∫ y, volForm3 g0 y * dotProduct (h y) (𝒟̂ u y)`
  have hterm2 :
      (∫ y : Vec3, volForm3 g0 y *
        dotProduct (h y) (senWittenDirac3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y)) =
      ∑ s : Fin 8, ∫ y : Vec3,
        ((∑ i : Fin 3, cliffGamma3 g0 y i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
         mollifier3 ε (x - y) * diracCommAdjZero3 g0 k0 r0 s y) * h y s := by
    have hpt_sum : ∀ y : Vec3,
        volForm3 g0 y *
          dotProduct (h y) (senWittenDirac3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y) =
        ∑ s : Fin 8,
          ((∑ i : Fin 3, cliffGamma3 g0 y i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
           mollifier3 ε (x - y) * diracCommAdjZero3 g0 k0 r0 s y) * h y s := by
      intro y
      simp only [dotProduct]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← hpt_adj y s]
      ring
    simp_rw [hpt_sum]
    rw [integral_finsetSum Finset.univ]
    intro s _
    refine hint_cpt_mul s ?_ ?_
    · refine (continuous_finsetSum _ fun i _ => (hgam_cont i r0 s).mul
        ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
          (continuous_const.sub continuous_id))).add ?_
      exact ((hmol hε).1.continuous.comp (continuous_const.sub continuous_id)).mul (hadj_cont s)
    · intro y hy
      simp [hzero_dmol _ y hy, hzero_mol y hy]
  rw [hterm1, hterm2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hiA : Integrable (fun y : Vec3 =>
      ((∑ i : Fin 3, cliffGamma3 g0 x i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
       mollifier3 ε (x - y) *
         (∑ i : Fin 3, ∑ q : Fin 8,
           cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s)) * h y s) volume := by
    refine hint_cpt_mul s ?_ ?_
    · refine (continuous_finsetSum _ fun i _ => continuous_const.mul
        ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
          (continuous_const.sub continuous_id))).add ?_
      exact ((hmol hε).1.continuous.comp (continuous_const.sub continuous_id)).mul continuous_const
    · intro y hy; simp [hzero_dmol _ y hy, hzero_mol y hy]
  have hiB : Integrable (fun y : Vec3 =>
      ((∑ i : Fin 3, cliffGamma3 g0 y i r0 s * pderiv3 i (mollifier3 ε) (x - y)) +
       mollifier3 ε (x - y) * diracCommAdjZero3 g0 k0 r0 s y) * h y s) volume := by
    refine hint_cpt_mul s ?_ ?_
    · refine (continuous_finsetSum _ fun i _ => (hgam_cont i r0 s).mul
        ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
          (continuous_const.sub continuous_id))).add ?_
      exact ((hmol hε).1.continuous.comp (continuous_const.sub continuous_id)).mul (hadj_cont s)
    · intro y hy; simp [hzero_dmol _ y hy, hzero_mol y hy]
  rw [← integral_sub hiA hiB]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  unfold diracCommKernel3
  simp only [Fin.sum_univ_three]
  ring

private lemma sq_sum_fin8_le (a : Fin 8 → ℝ) :
    (∑ s : Fin 8, a s) ^ 2 ≤ 8 * ∑ s : Fin 8, (a s) ^ 2 := by
  have h : (0 : ℝ) ≤ ∑ r : Fin 8, ∑ s : Fin 8, (a r - a s) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hid :
      8 * (∑ s : Fin 8, (a s) ^ 2) - (∑ s : Fin 8, a s) ^ 2 =
        (1 / 2 : ℝ) * ∑ r : Fin 8, ∑ s : Fin 8, (a r - a s) ^ 2 := by
    simp only [Fin.sum_univ_eight]
    ring
  linarith

private lemma diracComm_l2_ball_bound
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_cont : ∀ i j : Fin 3, Continuous (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    {R : ℝ} (hR : 0 < R) (r0 : Fin 8) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ {ε : ℝ}, 0 < ε → ε < 1 →
      ∀ {h : SpinorField3},
        (∀ s : Fin 8, LocallyIntegrable (fun x => h x s) volume) →
        (∀ s : Fin 8, IntegrableOn (fun x => (h x s) ^ 2)
          (Metric.ball (0 : Vec3) (2 * R + 1)) volume) →
        IntegrableOn
          (fun x => (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * h y s) ^ 2)
          (Metric.ball (0 : Vec3) (2 * R)) volume ∧
        (∫ x in Metric.ball (0 : Vec3) (2 * R),
          (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * h y s) ^ 2) ≤
          C_R * ∑ s : Fin 8,
            ∫ y in Metric.ball (0 : Vec3) (2 * R + 1), (h y s) ^ 2 := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  obtain ⟨C0_mol, C1_mol, C_comm, hC0_pos, hC1_pos, hCcomm_pos, hmol⟩ := mollifier3_properties
  have hvol_ne : ∀ y : Vec3, volForm3 g0 y ≠ 0 := fun y =>
    ne_of_gt (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.1
  have hvinv_cd : ContDiff ℝ 3 (fun y : Vec3 => (volForm3 g0 y)⁻¹) := hc_vol.inv hvol_ne
  let Rcut : ℝ := 2 * R + 2
  have hRcut_pos : 0 < Rcut := by dsimp [Rcut]; positivity
  obtain ⟨_, _, _, _, hcut0⟩ := radCutoff3_properties
  have hcut := hcut0 hRcut_pos
  let Bbig : Set Vec3 := Metric.closedBall (0 : Vec3) (2 * Rcut)
  have hBbig_cpt : IsCompact Bbig := isCompact_closedBall (0 : Vec3) (2 * Rcut)
  have hBbig_conv : Convex ℝ Bbig := convex_closedBall (0 : Vec3) (2 * Rcut)
  have hgam_cd : ∀ (i : Fin 3) (a b : Fin 8), ContDiff ℝ 3 (fun y => cliffGamma3 g0 y i a b) := by
    intro i a b
    unfold cliffGamma3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun c _ => (hc_E c i).mul contDiff_const
  have hM_cont : ∀ (i : Fin 3) (a b : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y i a b) := by
    intro i a b
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_cont i l).mul (hc_E c l).continuous).mul
        continuous_const)
  have hadj_cont : ∀ s : Fin 8, Continuous (diracCommAdjZero3 g0 k0 r0 s) := by
    intro s
    unfold diracCommAdjZero3
    exact continuous_finsetSum _ fun i _ =>
      ((hc_vol.continuous.mul (contDiff_pderiv3 i hvinv_cd).continuous).mul
        (hgam_cd i s r0).continuous).add
        (continuous_finsetSum _ fun q _ => (hgam_cd i s q).continuous.mul (hM_cont i q r0))
  -- Uniform Lipschitz constant `L_R` for `cliffGamma3 g0 · i r0 s` on `Bbig`
  have hfderiv_sum_cont : Continuous (fun z : Vec3 =>
      ∑ i : Fin 3, ∑ s : Fin 8, ‖fderiv ℝ (fun y => cliffGamma3 g0 y i r0 s) z‖) :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun s _ =>
      (((hgam_cd i r0 s).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)).continuous_fderiv
        one_ne_zero).norm
  obtain ⟨L0, hL0⟩ := hBbig_cpt.exists_bound_of_continuousOn hfderiv_sum_cont.continuousOn
  let L_R : ℝ := max L0 0 + 1
  have hLR_pos : 0 < L_R := by dsimp [L_R]; positivity
  have hgam_lip : ∀ (i : Fin 3) (s : Fin 8) (x y : Vec3),
      x ∈ Bbig → y ∈ Bbig →
      |cliffGamma3 g0 x i r0 s - cliffGamma3 g0 y i r0 s| ≤ L_R * ‖x - y‖ := by
    intro i s x y hx hy
    have hdiff_on : ∀ z ∈ Bbig, DifferentiableAt ℝ (fun w => cliffGamma3 g0 w i r0 s) z :=
      fun z _ => (hgam_cd i r0 s).differentiable (by norm_num) z
    have hbd_on : ∀ z ∈ Bbig, ‖fderiv ℝ (fun w => cliffGamma3 g0 w i r0 s) z‖ ≤ L_R := by
      intro z hz
      have hsum_le : ‖fderiv ℝ (fun w => cliffGamma3 g0 w i r0 s) z‖ ≤
          ∑ i' : Fin 3, ∑ s' : Fin 8, ‖fderiv ℝ (fun w => cliffGamma3 g0 w i' r0 s') z‖ := by
        calc ‖fderiv ℝ (fun w => cliffGamma3 g0 w i r0 s) z‖
            ≤ ∑ s' : Fin 8, ‖fderiv ℝ (fun w => cliffGamma3 g0 w i r0 s') z‖ :=
              Finset.single_le_sum
                (f := fun s' : Fin 8 => ‖fderiv ℝ (fun w => cliffGamma3 g0 w i r0 s') z‖)
                (fun _ _ => norm_nonneg _) (Finset.mem_univ s)
          _ ≤ _ :=
              Finset.single_le_sum
                (f := fun i' : Fin 3 => ∑ s' : Fin 8, ‖fderiv ℝ (fun w => cliffGamma3 g0 w i' r0 s') z‖)
                (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
                (Finset.mem_univ i)
      have hz0 := hL0 z hz
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        norm_nonneg _)] at hz0
      dsimp [L_R]
      linarith [le_max_left L0 0]
    have hmvt := hBbig_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_on hbd_on hy hx
    simpa only [Real.norm_eq_abs] using hmvt
  -- Uniform zero-order coefficient bound `M_R` on `Bbig ×ˢ Bbig`
  let zeroCoeff : Fin 8 → Vec3 × Vec3 → ℝ := fun s p =>
    (∑ i : Fin 3, ∑ q : Fin 8,
      cliffGamma3 g0 p.1 i r0 q * senWittenConnMat3 g0 k0 p.1 i q s) -
    diracCommAdjZero3 g0 k0 r0 s p.2
  have hzeroCoeff_cont : ∀ s : Fin 8, Continuous (zeroCoeff s) := fun s =>
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun q _ =>
      ((hgam_cd i r0 q).continuous.comp continuous_fst).mul
        ((hM_cont i q s).comp continuous_fst)).sub
      ((hadj_cont s).comp continuous_snd)
  obtain ⟨M0, hM0⟩ := (hBbig_cpt.prod hBbig_cpt).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun s _ => (hzeroCoeff_cont s).abs).continuousOn
  let M_R : ℝ := max M0 0 + 1
  have hMR_pos : 0 < M_R := by dsimp [M_R]; positivity
  have hzeroCoeff_bd : ∀ (s : Fin 8) (x y : Vec3),
      x ∈ Bbig → y ∈ Bbig → |zeroCoeff s (x, y)| ≤ M_R := by
    intro s x y hx hy
    have hle : |zeroCoeff s (x, y)| ≤ ∑ s' : Fin 8, |zeroCoeff s' (x, y)| :=
      Finset.single_le_sum (f := fun s' : Fin 8 => |zeroCoeff s' (x, y)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
    have hb := hM0 (x, y) ⟨hx, hy⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at hb
    dsimp [M_R]
    linarith [le_max_left M0 0]
  let A_R : ℝ := 3 * L_R * C_comm + M_R
  have hAR_pos : 0 < A_R := by dsimp [A_R]; positivity
  refine ⟨8 * A_R ^ 2, by positivity, ?_⟩
  intro ε hε hε_lt1 h hh_loc hh_sq
  have hmol_cd1 : ContDiff ℝ 1 (mollifier3 ε) := (hmol hε).1.of_le (by simp)
  have h2R_pos : 0 < 2 * R := by positivity
  -- Localized kernel `Kloc s (x, y) = χ(x) χ(y) K(x, y)` agreeing on `x ∈ B_{2R}`
  let Kloc : Fin 8 → Vec3 × Vec3 → ℝ := fun s p =>
    radCutoff3 Rcut p.1 * radCutoff3 Rcut p.2 * diracCommKernel3 g0 k0 ε r0 s p
  have hKloc_eq_on : ∀ (s : Fin 8), ∀ x ∈ Metric.ball (0 : Vec3) (2 * R), ∀ y : Vec3,
      Kloc s (x, y) = diracCommKernel3 g0 k0 ε r0 s (x, y) := by
    intro s x hx y
    by_cases hxy : ε ≤ ‖x - y‖
    · have hm0 : mollifier3 ε (x - y) = 0 := (hmol hε).2.2.2.2.1 (x - y) (by linarith)
      have hdm0 : ∀ i : Fin 3, pderiv3 i (mollifier3 ε) (x - y) = 0 :=
        fun i => (hmol hε).2.2.2.2.2.2.2.2.2.1 i (x - y) (by linarith)
      simp [Kloc, diracCommKernel3, hm0, hdm0]
    · replace hxy : ‖x - y‖ < ε := lt_of_not_ge hxy
      have hx_norm : ‖x‖ < 2 * R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hy_norm : ‖y‖ ≤ Rcut := by
        have h1 : ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
        have h2 : ‖x - (x - y)‖ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le x (x - y)
        dsimp [Rcut]; linarith
      have hx1 : radCutoff3 Rcut x = 1 := hcut.2.2.2.1 x (by dsimp [Rcut]; linarith)
      have hy1 : radCutoff3 Rcut y = 1 := hcut.2.2.2.1 y hy_norm
      simp [Kloc, hx1, hy1]
  have hKloc_pw_dom : ∀ (s : Fin 8) (x y : Vec3),
      |Kloc s (x, y)| ≤
        L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
        M_R * mollifier3 ε (x - y) := by
    intro s x y
    have hnn_rhs :
        0 ≤ L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
            M_R * mollifier3 ε (x - y) :=
      add_nonneg
        (mul_nonneg (le_of_lt hLR_pos)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _)))
        (mul_nonneg (le_of_lt hMR_pos) ((hmol hε).2.2.1 _))
    by_cases hxB : x ∈ Bbig
    · by_cases hyB : y ∈ Bbig
      · have hcut_le1 : |radCutoff3 Rcut x * radCutoff3 Rcut y| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (hcut.2.2.1 x).1, abs_of_nonneg (hcut.2.2.1 y).1]
          calc radCutoff3 Rcut x * radCutoff3 Rcut y
              ≤ 1 * 1 := mul_le_mul (hcut.2.2.1 x).2 (hcut.2.2.1 y).2 (hcut.2.2.1 y).1 zero_le_one
            _ = 1 := mul_one 1
        dsimp only [Kloc]
        rw [abs_mul]
        refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hcut_le1) ?_
        unfold diracCommKernel3
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · calc |∑ i : Fin 3, (cliffGamma3 g0 x i r0 s - cliffGamma3 g0 y i r0 s) *
                  pderiv3 i (mollifier3 ε) (x - y)|
              ≤ ∑ i : Fin 3, |cliffGamma3 g0 x i r0 s - cliffGamma3 g0 y i r0 s| *
                  |pderiv3 i (mollifier3 ε) (x - y)| := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
                rw [abs_mul]
            _ ≤ ∑ i : Fin 3, (L_R * ‖x - y‖) * |pderiv3 i (mollifier3 ε) (x - y)| :=
                Finset.sum_le_sum fun i _ =>
                  mul_le_mul_of_nonneg_right (hgam_lip i s x y hxB hyB) (abs_nonneg _)
            _ = L_R * ∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)| := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ => by ring
        · rw [abs_mul, abs_of_nonneg ((hmol hε).2.2.1 _), mul_comm]
          exact mul_le_mul_of_nonneg_right (hzeroCoeff_bd s x y hxB hyB) ((hmol hε).2.2.1 _)
      · simp only [Bbig, Metric.mem_closedBall, dist_zero_right, not_le] at hyB
        have hy0 : radCutoff3 Rcut y = 0 := hcut.2.2.2.2.1 y (le_of_lt hyB)
        simp [Kloc, hy0, hnn_rhs]
    · simp only [Bbig, Metric.mem_closedBall, dist_zero_right, not_le] at hxB
      have hx0 : radCutoff3 Rcut x = 0 := hcut.2.2.2.2.1 x (le_of_lt hxB)
      simp [Kloc, hx0, hnn_rhs]
  -- Apply `schur_l2_ball_le` to each `s : Fin 8`
  let BK : ℝ := (3 * L_R * C1_mol + M_R * C0_mol) / ε ^ 3
  have hBK_nn : 0 ≤ BK := by dsimp [BK]; positivity
  have hschur_each : ∀ s : Fin 8,
      IntegrableOn (fun x => (∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2)
        (Metric.ball (0 : Vec3) (2 * R)) volume ∧
      (∫ x in Metric.ball (0 : Vec3) (2 * R), (∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2) ≤
        A_R ^ 2 * ∫ y in Metric.ball (0 : Vec3) (2 * R + 1), (h y s) ^ 2 := by
    intro s
    have hK_cont : Continuous (Kloc s) := by
      refine ((hcut.1.continuous.comp continuous_fst).mul
        (hcut.1.continuous.comp continuous_snd)).mul ?_
      unfold diracCommKernel3
      refine (continuous_finsetSum _ fun i _ =>
        (((hgam_cd i r0 s).continuous.comp continuous_fst).sub
          ((hgam_cd i r0 s).continuous.comp continuous_snd)).mul
          ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
            (continuous_fst.sub continuous_snd))).add ?_
      exact (((hmol hε).1.continuous.comp (continuous_fst.sub continuous_snd)).mul
        (hzeroCoeff_cont s))
    have hK_supp : ∀ x y : Vec3, ε ≤ ‖x - y‖ → Kloc s (x, y) = 0 := by
      intro x y hxy
      have hm0 : mollifier3 ε (x - y) = 0 := (hmol hε).2.2.2.2.1 (x - y) (by linarith)
      have hdm0 : ∀ i : Fin 3, pderiv3 i (mollifier3 ε) (x - y) = 0 :=
        fun i => (hmol hε).2.2.2.2.2.2.2.2.2.1 i (x - y) (by linarith)
      simp [Kloc, diracCommKernel3, hm0, hdm0]
    have hK_bd : ∀ x y : Vec3, |Kloc s (x, y)| ≤ BK := by
      intro x y
      by_cases hxy : ε ≤ ‖x - y‖
      · rw [hK_supp x y hxy, abs_zero]; exact hBK_nn
      · replace hxy : ‖x - y‖ < ε := lt_of_not_ge hxy
        refine le_trans (hKloc_pw_dom s x y) ?_
        have hd_le : ∀ i : Fin 3,
            ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)| ≤ C1_mol / ε ^ 3 := by
          intro i
          calc ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|
              ≤ ε * (C1_mol / ε ^ 4) :=
                mul_le_mul (le_of_lt hxy) ((hmol hε).2.2.2.2.2.2.2.2.2.2.1 i _)
                  (abs_nonneg _) (le_of_lt hε)
            _ = C1_mol / ε ^ 3 := by field_simp [ne_of_gt hε]
        have hm_le : mollifier3 ε (x - y) ≤ C0_mol / ε ^ 3 :=
          (hmol hε).2.2.2.2.2.2.2.2.1 _
        have hsum_le : (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) ≤
            3 * (C1_mol / ε ^ 3) := by
          calc (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|)
              ≤ ∑ _i : Fin 3, (C1_mol / ε ^ 3) := Finset.sum_le_sum fun i _ => hd_le i
            _ = 3 * (C1_mol / ε ^ 3) := by simp
        calc L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
                M_R * mollifier3 ε (x - y)
            ≤ L_R * (3 * (C1_mol / ε ^ 3)) + M_R * (C0_mol / ε ^ 3) :=
              add_le_add (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hLR_pos))
                (mul_le_mul_of_nonneg_left hm_le (le_of_lt hMR_pos))
          _ = BK := by dsimp [BK]; ring
    have hK_row : ∀ x ∈ Metric.ball (0 : Vec3) (2 * R),
        (∫ y : Vec3, |Kloc s (x, y)|) ≤ A_R := by
      intro x _
      have hint_K : Integrable (fun y : Vec3 => |Kloc s (x, y)|) volume :=
        (hK_cont.comp (continuous_const.prodMk continuous_id)).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => by
            simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
            change |Kloc s (x, y)| = 0
            rw [hK_supp x y (le_of_lt hy), abs_zero])
      have hint_d : ∀ i : Fin 3,
          Integrable (fun y : Vec3 => ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) volume := by
        intro i
        refine ((continuous_norm.comp (continuous_const.sub continuous_id)).mul
          ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
            (continuous_const.sub continuous_id)).abs).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => ?_)
        simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        have h0 := (hmol hε).2.2.2.2.2.2.2.2.2.1 i (x - y) (lt_trans (by linarith) hy)
        simp [h0]
      have hint_m : Integrable (fun y : Vec3 => mollifier3 ε (x - y)) volume :=
        ((hmol hε).1.continuous.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall x ε) fun y hy => by
            simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
            exact (hmol hε).2.2.2.2.1 (x - y) (by linarith))
      have hdom_int : Integrable
          (fun y : Vec3 =>
            L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
            M_R * mollifier3 ε (x - y)) volume :=
        ((integrable_finsetSum Finset.univ fun i _ => hint_d i).const_mul L_R).add (hint_m.const_mul M_R)
      have hle1 := integral_mono hint_K hdom_int (fun y => hKloc_pw_dom s x y)
      have heq_dom :
          (∫ y : Vec3,
            (L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
             M_R * mollifier3 ε (x - y))) =
          L_R * (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) +
          M_R * ∫ z : Vec3, mollifier3 ε z := by
        have h1 : Integrable
            (fun y : Vec3 => L_R * ∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|)
            volume := (integrable_finsetSum Finset.univ fun i _ => hint_d i).const_mul L_R
        have h2 : Integrable (fun y : Vec3 => M_R * mollifier3 ε (x - y)) volume :=
          hint_m.const_mul M_R
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ (fun i _ => hint_d i)]
        congr 2
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hsh := integral_sub_left_eq_self (μ := (volume : Measure Vec3))
            (fun z : Vec3 => ‖z‖ * |pderiv3 i (mollifier3 ε) z|) x
          simpa only [sub_sub_cancel] using hsh
        · have hsh := integral_sub_left_eq_self (μ := (volume : Measure Vec3)) (mollifier3 ε) x
          simpa only [sub_sub_cancel] using hsh
      rw [heq_dom, (hmol hε).2.2.2.2.2.2.2.1, mul_one] at hle1
      have hsum_comm :
          (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) ≤ 3 * C_comm := by
        calc (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|)
            ≤ ∑ _i : Fin 3, C_comm :=
              Finset.sum_le_sum fun i _ => ((hmol hε).2.2.2.2.2.2.2.2.2.2.2 i).2
          _ = 3 * C_comm := by simp
      refine le_trans hle1 ?_
      have hm : L_R * (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) ≤
          L_R * (3 * C_comm) := mul_le_mul_of_nonneg_left hsum_comm (le_of_lt hLR_pos)
      dsimp [A_R]; linarith
    have hK_col : ∀ y ∈ Metric.ball (0 : Vec3) (2 * R + ε),
        (∫ x in Metric.ball (0 : Vec3) (2 * R), |Kloc s (x, y)|) ≤ A_R := by
      intro y _
      have hint_K : Integrable (fun x : Vec3 => |Kloc s (x, y)|) volume :=
        (hK_cont.comp (continuous_id.prodMk continuous_const)).abs.integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall y ε) fun x hx => by
            simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
            change |Kloc s (x, y)| = 0
            rw [hK_supp x y (le_of_lt hx), abs_zero])
      have hint_d : ∀ i : Fin 3,
          Integrable (fun x : Vec3 => ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) volume := by
        intro i
        refine ((continuous_norm.comp (continuous_id.sub continuous_const)).mul
          ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
            (continuous_id.sub continuous_const)).abs).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall y ε) fun x hx => ?_)
        simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
        have h0 := (hmol hε).2.2.2.2.2.2.2.2.2.1 i (x - y) (lt_trans (by linarith) hx)
        simp [h0]
      have hint_m : Integrable (fun x : Vec3 => mollifier3 ε (x - y)) volume :=
        ((hmol hε).1.continuous.comp (continuous_id.sub continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall y ε) fun x hx => by
            simp only [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
            exact (hmol hε).2.2.2.2.1 (x - y) (by linarith))
      have hdom_int : Integrable
          (fun x : Vec3 =>
            L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
            M_R * mollifier3 ε (x - y)) volume :=
        ((integrable_finsetSum Finset.univ fun i _ => hint_d i).const_mul L_R).add (hint_m.const_mul M_R)
      have hle0 : (∫ x in Metric.ball (0 : Vec3) (2 * R), |Kloc s (x, y)|) ≤
          ∫ x : Vec3, |Kloc s (x, y)| :=
        setIntegral_le_integral hint_K (Eventually.of_forall fun _ => abs_nonneg _)
      have hle1 := integral_mono hint_K hdom_int (fun x => hKloc_pw_dom s x y)
      have heq_dom :
          (∫ x : Vec3,
            (L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
             M_R * mollifier3 ε (x - y))) =
          L_R * (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) +
          M_R * ∫ z : Vec3, mollifier3 ε z := by
        have h1 : Integrable
            (fun x : Vec3 => L_R * ∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|)
            volume := (integrable_finsetSum Finset.univ fun i _ => hint_d i).const_mul L_R
        have h2 : Integrable (fun x : Vec3 => M_R * mollifier3 ε (x - y)) volume :=
          hint_m.const_mul M_R
        rw [integral_add h1 h2, integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ (fun i _ => hint_d i)]
        congr 2
        · refine Finset.sum_congr rfl fun i _ =>
            integral_sub_right_eq_self (μ := (volume : Measure Vec3))
              (fun z : Vec3 => ‖z‖ * |pderiv3 i (mollifier3 ε) z|) y
        · exact integral_sub_right_eq_self (μ := (volume : Measure Vec3)) (mollifier3 ε) y
      rw [heq_dom, (hmol hε).2.2.2.2.2.2.2.1, mul_one] at hle1
      have hsum_comm :
          (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) ≤ 3 * C_comm := by
        calc (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|)
            ≤ ∑ _i : Fin 3, C_comm :=
              Finset.sum_le_sum fun i _ => ((hmol hε).2.2.2.2.2.2.2.2.2.2.2 i).2
          _ = 3 * C_comm := by simp
      have hm : L_R * (∑ i : Fin 3, ∫ z : Vec3, ‖z‖ * |pderiv3 i (mollifier3 ε) z|) ≤
          L_R * (3 * C_comm) := mul_le_mul_of_nonneg_left hsum_comm (le_of_lt hLR_pos)
      dsimp [A_R]; linarith
    have hsub_ball : Metric.ball (0 : Vec3) (2 * R + ε) ⊆ Metric.ball (0 : Vec3) (2 * R + 1) :=
      Metric.ball_subset_ball (by linarith)
    have hsch := schur_l2_ball_le h2R_pos hε (le_of_lt hAR_pos) hBK_nn
      hK_cont hK_supp hK_bd hK_row hK_col (hh_loc s) ((hh_sq s).mono_set hsub_ball)
    refine ⟨hsch.1, le_trans hsch.2 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg A_R))⟩
    exact setIntegral_mono_set (hh_sq s) (Eventually.of_forall fun _ => sq_nonneg _)
      (Eventually.of_forall hsub_ball)
  -- Transfer from `Kloc` to `diracCommKernel3` on `Metric.ball 0 (2 * R)` and sum over `s : Fin 8`
  have heq_on_B : ∀ x ∈ Metric.ball (0 : Vec3) (2 * R),
      (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * h y s) ^ 2 =
        (∑ s : Fin 8, ∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2 := by
    intro x hx
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hKloc_eq_on s x hx y]
  have hsum_dom_int : IntegrableOn
      (fun x => 8 * ∑ s : Fin 8, (∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2)
      (Metric.ball (0 : Vec3) (2 * R)) volume :=
    (integrable_finsetSum Finset.univ fun s _ => (hschur_each s).1).const_mul 8
  -- Measurability of `x ↦ ∫ y, Kloc s (x, y) * h y s` via continuity on `ℝ³`
  have hmeas_sum : AEStronglyMeasurable
      (fun x => (∑ s : Fin 8, ∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2)
      (volume.restrict (Metric.ball (0 : Vec3) (2 * R))) := by
    have hcont_each : ∀ s : Fin 8, Continuous (fun x => ∫ y : Vec3, Kloc s (x, y) * h y s) := by
      intro s
      have hK_cont : Continuous (Kloc s) := by
        refine ((hcut.1.continuous.comp continuous_fst).mul
          (hcut.1.continuous.comp continuous_snd)).mul ?_
        unfold diracCommKernel3
        refine (continuous_finsetSum _ fun i _ =>
          (((hgam_cd i r0 s).continuous.comp continuous_fst).sub
            ((hgam_cd i r0 s).continuous.comp continuous_snd)).mul
            ((contDiff_pderiv3 (n := 0) i hmol_cd1).continuous.comp
              (continuous_fst.sub continuous_snd))).add ?_
        exact (((hmol hε).1.continuous.comp (continuous_fst.sub continuous_snd)).mul
          (hzeroCoeff_cont s))
      let hs_ind : Vec3 → ℝ := Bbig.indicator (fun y => h y s)
      have hhs_int : Integrable hs_ind volume :=
        ((hh_loc s).integrableOn_isCompact hBbig_cpt).integrable_indicator
          Metric.isClosed_closedBall.measurableSet
      have heq_ind : (fun x => ∫ y : Vec3, Kloc s (x, y) * h y s) =
          fun x => ∫ y : Vec3, Kloc s (x, y) * hs_ind y := by
        ext x
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        by_cases hy : y ∈ Bbig
        · simp [hs_ind, Set.indicator_of_mem hy]
        · simp only [Bbig, Metric.mem_closedBall, dist_zero_right, not_le] at hy
          have hy0 : radCutoff3 Rcut y = 0 := hcut.2.2.2.2.1 y (le_of_lt hy)
          simp [Kloc, hy0]
      rw [heq_ind]
      refine continuous_of_dominated
        (bound := fun y => BK * |hs_ind y|)
        (fun x => ((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
          hhs_int.aestronglyMeasurable)
        (fun x => Eventually.of_forall fun y => ?_)
        (hhs_int.norm.const_mul BK)
        (Eventually.of_forall fun y => (hK_cont.comp (continuous_id.prodMk continuous_const)).mul
          continuous_const)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases hxy : ε ≤ ‖x - y‖
      · have hm0 : mollifier3 ε (x - y) = 0 := (hmol hε).2.2.2.2.1 (x - y) (by linarith)
        have hdm0 : ∀ i : Fin 3, pderiv3 i (mollifier3 ε) (x - y) = 0 :=
          fun i => (hmol hε).2.2.2.2.2.2.2.2.2.1 i (x - y) (by linarith)
        have h0 : Kloc s (x, y) = 0 := by simp [Kloc, diracCommKernel3, hm0, hdm0]
        rw [h0, abs_zero, zero_mul]
        exact mul_nonneg hBK_nn (abs_nonneg _)
      · replace hxy : ‖x - y‖ < ε := lt_of_not_ge hxy
        have hd_le : ∀ i : Fin 3,
            ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)| ≤ C1_mol / ε ^ 3 := by
          intro i
          calc ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|
              ≤ ε * (C1_mol / ε ^ 4) :=
                mul_le_mul (le_of_lt hxy) ((hmol hε).2.2.2.2.2.2.2.2.2.2.1 i _)
                  (abs_nonneg _) (le_of_lt hε)
            _ = C1_mol / ε ^ 3 := by field_simp [ne_of_gt hε]
        have hm_le : mollifier3 ε (x - y) ≤ C0_mol / ε ^ 3 :=
          (hmol hε).2.2.2.2.2.2.2.2.1 _
        have hsum_le : (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) ≤
            3 * (C1_mol / ε ^ 3) := by
          calc (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|)
              ≤ ∑ _i : Fin 3, (C1_mol / ε ^ 3) := Finset.sum_le_sum fun i _ => hd_le i
            _ = 3 * (C1_mol / ε ^ 3) := by simp
        have hbd_xy : |Kloc s (x, y)| ≤ BK := by
          refine le_trans (hKloc_pw_dom s x y) ?_
          calc L_R * (∑ i : Fin 3, ‖x - y‖ * |pderiv3 i (mollifier3 ε) (x - y)|) +
                  M_R * mollifier3 ε (x - y)
              ≤ L_R * (3 * (C1_mol / ε ^ 3)) + M_R * (C0_mol / ε ^ 3) :=
                add_le_add (mul_le_mul_of_nonneg_left hsum_le (le_of_lt hLR_pos))
                  (mul_le_mul_of_nonneg_left hm_le (le_of_lt hMR_pos))
            _ = BK := by dsimp [BK]; ring
        exact mul_le_mul_of_nonneg_right hbd_xy (abs_nonneg _)
    exact ((continuous_finsetSum _ fun s _ => hcont_each s).pow 2).aestronglyMeasurable.restrict
  have hint_Kloc_sum : IntegrableOn
      (fun x => (∑ s : Fin 8, ∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2)
      (Metric.ball (0 : Vec3) (2 * R)) volume := by
    refine hsum_dom_int.mono' hmeas_sum ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_sum_fin8_le _
  have hint_orig : IntegrableOn
      (fun x => (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * h y s) ^ 2)
      (Metric.ball (0 : Vec3) (2 * R)) volume := by
    refine hint_Kloc_sum.congr_fun (fun x hx => (heq_on_B x hx).symm) measurableSet_ball
  refine ⟨hint_orig, ?_⟩
  calc (∫ x in Metric.ball (0 : Vec3) (2 * R),
          (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * h y s) ^ 2)
      = ∫ x in Metric.ball (0 : Vec3) (2 * R),
          (∑ s : Fin 8, ∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2 :=
        setIntegral_congr_fun measurableSet_ball heq_on_B
    _ ≤ ∫ x in Metric.ball (0 : Vec3) (2 * R),
          (8 * ∑ s : Fin 8, (∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2) :=
        setIntegral_mono_on hint_Kloc_sum hsum_dom_int measurableSet_ball fun x _ =>
          sq_sum_fin8_le _
    _ = 8 * ∑ s : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) (2 * R), (∫ y : Vec3, Kloc s (x, y) * h y s) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum Finset.univ (fun s _ => (hschur_each s).1)]
    _ ≤ 8 * ∑ s : Fin 8,
          A_R ^ 2 * ∫ y in Metric.ball (0 : Vec3) (2 * R + 1), (h y s) ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => (hschur_each s).2) (by norm_num)
    _ = (8 * A_R ^ 2) * ∑ s : Fin 8,
          ∫ y in Metric.ball (0 : Vec3) (2 * R + 1), (h y s) ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- **Friedrichs Mollifier Commutator Lemma for `senWittenDirac3`**:
For every `L²_loc` weak solution `w` of `𝒟̂ w = 0` (`IsWeakSenWittenDiracZero3 g0 k0 w`), every
`R > 0`, and every spinor component `r₀ ∈ Fin 8`,
`∫_{x ∈ B(0, 2R)} ((𝒟̂(ρ_ε ⋆ w))(x)_{r₀})² dx → 0` as `ε → 0⁺`. -/
theorem friedrichs_dirac_commutator_tendsto_zero
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_cont : ∀ i j : Fin 3, Continuous (fun x => k0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hk_sym : IsSym2Tensor3 k0 Set.univ)
    {w : SpinorField3}
    (hw : IsWeakSenWittenDiracZero3 g0 k0 w)
    {R : ℝ} (hR : 0 < R) (r0 : Fin 8) :
    Tendsto
      (fun ε => ∫ x in Metric.ball (0 : Vec3) (2 * R),
        (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  obtain ⟨C_R, hCR_pos, hCR_bd⟩ := diracComm_l2_ball_bound hg_smooth hk_cont hpos hR r0
  rw [Metric.tendsto_nhds]
  intro η hη
  -- Choose a small mollification parameter `δ > 0` so `v := mollifySpinor3 δ w` is close to `w`
  -- in `L²(B(0, 2R + 1))`
  let B2R : Set Vec3 := Metric.ball (0 : Vec3) (2 * R)
  let B2R1 : Set Vec3 := Metric.ball (0 : Vec3) (2 * R + 1)
  have h2R1_pos : 0 < 2 * R + 1 := by positivity
  have hconv_δ : ∀ s : Fin 8,
      ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
        |∫ y in B2R1, (mollifyScalar3 δ (fun z => w z s) y - w y s) ^ 2| <
          η / (32 * C_R) := by
    intro s
    have ht := tendsto_mollifyScalar3_l2_ball h2R1_pos (hw.1 s) (hw.2.1 ((2 * R + 1) + 1) s (by positivity))
    rw [Metric.tendsto_nhds] at ht
    simpa only [Real.dist_eq, sub_zero] using ht (η / (32 * C_R)) (by positivity)
  have hev_δ_all : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
      0 < δ ∧ ∀ s : Fin 8,
        ∫ y in B2R1, (w y s - mollifyScalar3 δ (fun z => w z s) y) ^ 2 < η / (32 * C_R) := by
    have hall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0),
        ∀ s : Fin 8,
          |∫ y in B2R1, (mollifyScalar3 δ (fun z => w z s) y - w y s) ^ 2| < η / (32 * C_R) :=
      Filter.eventually_all.mpr hconv_δ
    filter_upwards [self_mem_nhdsWithin, hall] with δ hδ_pos hδ_s
    refine ⟨hδ_pos, fun s => ?_⟩
    have h1 := hδ_s s
    rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    have heq : (∫ y in B2R1, (w y s - mollifyScalar3 δ (fun z => w z s) y) ^ 2) =
        ∫ y in B2R1, (mollifyScalar3 δ (fun z => w z s) y - w y s) ^ 2 :=
      setIntegral_congr_fun measurableSet_ball fun y _ => by ring
    rwa [heq]
  rcases hev_δ_all.exists with ⟨δ, hδ_pos, hδ_small⟩
  let v : SpinorField3 := mollifySpinor3 δ w
  have hv_cd : ∀ s : Fin 8, ContDiff ℝ (⊤ : ℕ∞) (fun y => v y s) :=
    fun s => mollifySpinor3_contDiff hδ_pos hw.1 s
  have hv_loc : ∀ s : Fin 8, LocallyIntegrable (fun y => v y s) volume :=
    fun s => (hv_cd s).continuous.locallyIntegrable
  -- On smooth `v`, the commutator integral term equals `mollifyScalar3 ε (𝒟̂ v · r0) x`
  -- by `senWittenDirac3_integral_selfAdjoint`, and `𝒟̂(mollifySpinor3 ε v) · r0 - mollifyScalar3 ε (𝒟̂ v · r0) → 0`
  -- uniformly on `closedBall 0 (2R)`!
  have hgam_cont : ∀ (i : Fin 3) (a b : Fin 8), Continuous (fun y => cliffGamma3 g0 y i a b) := by
    intro i a b
    unfold cliffGamma3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun c _ => (hc_E c i).continuous.mul continuous_const
  have hM_cont : ∀ (i : Fin 3) (a b : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y i a b) := by
    intro i a b
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_cont i l).mul (hc_E c l).continuous).mul
        continuous_const)
  have hDv_cont : Continuous (fun y => senWittenDirac3 g0 k0 v y r0) := by
    unfold senWittenDirac3 senWittenCov3 pderivSpinor3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun s _ =>
      (hgam_cont i r0 s).mul
        ((contDiff_pderiv3 (n := 0) i ((hv_cd s).of_le (by simp))).continuous.add
          (continuous_finsetSum _ fun q _ => (hM_cont i s q).mul (hv_cd q).continuous))
  have hTv_eq : ∀ {ε : ℝ}, 0 < ε → ∀ x : Vec3,
      (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) =
        senWittenDirac3 g0 k0 (mollifySpinor3 ε v) x r0 -
          mollifyScalar3 ε (fun y => senWittenDirac3 g0 k0 v y r0) x := by
    intro ε hε x
    rw [← diracComm_operator_eq_kernel_sum hg_smooth hk_cont hpos hε hv_loc x r0]
    congr 1
    have htc := diracCommTestSpinor3_smooth_cpt hg_smooth hpos hε x r0
    have hsa := senWittenDirac3_integral_selfAdjoint hg_smooth hk_cont hpos hk_sym
      (fun s => (hv_cd s).of_le (by simp))
      (fun s => (htc.1 s).of_le (by norm_num))
      (Or.inr htc.2)
    rw [hsa, mollifyScalar3_eq_integral_sub]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hvol_ne : volForm3 g0 y ≠ 0 :=
      ne_of_gt (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.1
    simp only [dotProduct, diracCommTestSpinor3, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    calc volForm3 g0 y * (senWittenDirac3 g0 k0 v y r0 * ((volForm3 g0 y)⁻¹ * mollifier3 ε (x - y)))
        = (volForm3 g0 y * (volForm3 g0 y)⁻¹) * (mollifier3 ε (x - y) * senWittenDirac3 g0 k0 v y r0) := by
          ring
      _ = mollifier3 ε (x - y) * senWittenDirac3 g0 k0 v y r0 := by
          rw [mul_inv_cancel₀ hvol_ne, one_mul]
  -- Uniform convergence `senWittenDirac3 g0 k0 (mollifySpinor3 ε v) · r0 - mollifyScalar3 ε (𝒟̂ v · r0) → 0`
  -- on `closedBall 0 (2R)`
  let K2R : Set Vec3 := Metric.closedBall (0 : Vec3) (2 * R)
  have hpd_comm_v : ∀ {ε : ℝ}, 0 < ε → ∀ (i : Fin 3) (s : Fin 8) (x : Vec3),
      pderiv3 i (fun z => mollifySpinor3 ε v z s) x =
        mollifyScalar3 ε (pderiv3 i (fun y => v y s)) x := by
    intro ε hε i s x
    apply pderiv3_mollifyScalar3_of_weakDeriv i hε (hv_loc s)
      (contDiff_pderiv3 (n := 0) i ((hv_cd s).of_le (by simp))).continuous.locallyIntegrable
    intro φ hφ hcpt
    have h1 := integral_cutoff_pderiv3 i (hφ.of_le (by norm_num)) hcpt ((hv_cd s).of_le (by simp))
    have h2 : (∫ y : Vec3, v y s * pderiv3 i φ y) = ∫ y : Vec3, pderiv3 i φ y * v y s :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    have h3 : (∫ y : Vec3, pderiv3 i (fun z => v z s) y * φ y) =
        ∫ y : Vec3, φ y * pderiv3 i (fun z => v z s) y :=
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    linarith
  obtain ⟨B_coeff, hBcoeff_bd⟩ := (isCompact_closedBall (0 : Vec3) (2 * R)).exists_bound_of_continuousOn
    (continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun s _ =>
        (hgam_cont i r0 s).abs.add
          (continuous_finsetSum Finset.univ fun q _ =>
            (hgam_cont i r0 q).abs.mul (hM_cont i q s).abs)).continuousOn
  let M_coeff : ℝ := max B_coeff 0 + 1
  have hMcoeff_pos : 0 < M_coeff := by dsimp [M_coeff]; positivity
  let τ_unif : ℝ := Real.sqrt (η / (4 * ((volume B2R).toReal + 1))) / (4 * M_coeff)
  have hτ_pos : 0 < τ_unif := by
    dsimp [τ_unif]
    exact div_pos (Real.sqrt_pos.mpr (div_pos hη (by positivity))) (by positivity)
  have hunif_v : ∀ s : Fin 8, ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∀ x ∈ K2R, |mollifyScalar3 ε (fun y => v y s) x - v x s| < τ_unif := by
    intro s
    have hu := tendstoUniformlyOn_mollifyScalar3_closedBall (by positivity : (0 : ℝ) ≤ 2 * R)
      (hv_cd s).continuous
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu τ_unif hτ_pos] with ε hε x hx
    simpa only [Real.dist_eq, abs_sub_comm] using hε x hx
  have hunif_dv : ∀ (i : Fin 3) (s : Fin 8), ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∀ x ∈ K2R, |mollifyScalar3 ε (pderiv3 i (fun y => v y s)) x - pderiv3 i (fun y => v y s) x| <
        τ_unif := by
    intro i s
    have hu := tendstoUniformlyOn_mollifyScalar3_closedBall (by positivity : (0 : ℝ) ≤ 2 * R)
      (contDiff_pderiv3 (n := 0) i ((hv_cd s).of_le (by simp))).continuous
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu τ_unif hτ_pos] with ε hε x hx
    simpa only [Real.dist_eq, abs_sub_comm] using hε x hx
  have hunif_Dv : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∀ x ∈ K2R, |mollifyScalar3 ε (fun y => senWittenDirac3 g0 k0 v y r0) x -
        senWittenDirac3 g0 k0 v x r0| < M_coeff * τ_unif := by
    have hu := tendstoUniformlyOn_mollifyScalar3_closedBall (by positivity : (0 : ℝ) ≤ 2 * R)
      hDv_cont
    rw [Metric.tendstoUniformlyOn_iff] at hu
    filter_upwards [hu (M_coeff * τ_unif) (by positivity)] with ε hε x hx
    simpa only [Real.dist_eq, abs_sub_comm] using hε x hx
  filter_upwards [inter_mem_nhdsWithin (Ioi (0 : ℝ))
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)),
    Filter.eventually_all.mpr hunif_v,
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hunif_dv i),
    hunif_Dv] with ε hε_ball hv_ε hdv_ε hDv_ε
  have hε_pos : 0 < ε := hε_ball.1
  have hε_lt1 : ε < 1 := by
    have hb : |ε| < 1 / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hε_ball.2
    rw [abs_of_pos hε_pos] at hb
    linarith
  -- Identity on weak solution `w`: `senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0` equals the
  -- sum of kernel integrals applied to `(w - v) + v`!
  have hTw_eq : ∀ x : Vec3,
      senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0 =
        (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) +
        (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) := by
    intro x
    have htc := diracCommTestSpinor3_smooth_cpt hg_smooth hpos hε_pos x r0
    have hw_zero :
        (∫ y : Vec3, volForm3 g0 y *
          dotProduct (w y) (senWittenDirac3 g0 k0 (diracCommTestSpinor3 g0 ε x r0) y)) = 0 :=
      hw.2.2 _ (fun r => (htc.1 r).of_le (by norm_num)) htc.2
    have hop_w := diracComm_operator_eq_kernel_sum hg_smooth hk_cont hpos hε_pos hw.1 x r0
    rw [hw_zero, sub_zero] at hop_w
    rw [hop_w, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    -- Compact support of `y ↦ diracCommKernel3 g0 k0 ε r0 s (x, y)` inside `closedBall x ε`
    have hK_y_cont : Continuous (fun y : Vec3 => diracCommKernel3 g0 k0 ε r0 s (x, y)) := by
      obtain ⟨_, _, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hpos
      obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
      have hvol_ne : ∀ y : Vec3, volForm3 g0 y ≠ 0 := fun y =>
        ne_of_gt (cholesky_algebraic_identities (hpos y (Set.mem_univ y))).2.2.2.1
      have hvinv_cd : ContDiff ℝ 3 (fun y : Vec3 => (volForm3 g0 y)⁻¹) := hc_vol.inv hvol_ne
      have hK_prod : Continuous (diracCommKernel3 g0 k0 ε r0 s) := by
        unfold diracCommKernel3 diracCommAdjZero3
        refine (continuous_finsetSum _ fun i _ =>
          (((hgam_cont i r0 s).comp continuous_fst).sub
            ((hgam_cont i r0 s).comp continuous_snd)).mul
            ((contDiff_pderiv3 (n := 0) i ((hmol hε_pos).1.of_le (by simp))).continuous.comp
              (continuous_fst.sub continuous_snd))).add ?_
        refine ((hmol hε_pos).1.continuous.comp (continuous_fst.sub continuous_snd)).mul ?_
        refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun q _ =>
          ((hgam_cont i r0 q).comp continuous_fst).mul ((hM_cont i q s).comp continuous_fst)).sub ?_
        exact (continuous_finsetSum _ fun i _ =>
          (((hc_vol.continuous.mul (contDiff_pderiv3 i hvinv_cd).continuous).mul
            (hgam_cont i s r0)).add
            (continuous_finsetSum _ fun q _ => (hgam_cont i s q).mul (hM_cont i q r0)))).comp
          continuous_snd
      exact hK_prod.comp (continuous_const.prodMk continuous_id)
    have hK_y_supp : ∀ y : Vec3, ε ≤ ‖x - y‖ → diracCommKernel3 g0 k0 ε r0 s (x, y) = 0 := by
      intro y hy
      obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
      have hm0 : mollifier3 ε (x - y) = 0 := (hmol hε_pos).2.2.2.2.1 (x - y) (by linarith)
      have hdm0 : ∀ i : Fin 3, pderiv3 i (mollifier3 ε) (x - y) = 0 :=
        fun i => (hmol hε_pos).2.2.2.2.2.2.2.2.2.1 i (x - y) (by linarith)
      simp [diracCommKernel3, hm0, hdm0]
    have hint_f : ∀ {f : Vec3 → ℝ}, LocallyIntegrable f volume →
        Integrable (fun y : Vec3 => diracCommKernel3 g0 k0 ε r0 s (x, y) * f y) volume := by
      intro f hf
      have hc_ball : IntegrableOn f (Metric.closedBall x ε) volume :=
        hf.integrableOn_isCompact (isCompact_closedBall x ε)
      obtain ⟨MK, hMK⟩ := (isCompact_closedBall x ε).exists_bound_of_continuousOn hK_y_cont.continuousOn
      let BK' : ℝ := max MK 0 + 1
      refine ((hc_ball.integrable_indicator Metric.isClosed_closedBall.measurableSet).norm.const_mul
        BK').mono' (hK_y_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (Eventually.of_forall fun y => ?_)
      rw [norm_mul]
      by_cases hy : y ∈ Metric.closedBall x ε
      · rw [Set.indicator_of_mem hy]
        have hb := hMK y hy
        rw [Real.norm_eq_abs] at hb ⊢
        exact mul_le_mul_of_nonneg_right (by dsimp [BK']; linarith [le_max_left MK 0]) (norm_nonneg _)
      · rw [Set.indicator_of_notMem hy]
        simp only [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev, not_le] at hy
        rw [hK_y_supp y (le_of_lt hy)]; simp
    have hi_sub : Integrable (fun y : Vec3 => diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) volume :=
      hint_f (f := fun y => w y s - v y s) ((hw.1 s).sub (hv_loc s))
    have hi_v := hint_f (hv_loc s)
    rw [← integral_add hi_sub hi_v]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  -- Bound `(T_ε (w - v))` on `B2R` via `hCR_bd`
  have hwv_loc : ∀ s : Fin 8, LocallyIntegrable (fun y => w y s - v y s) volume :=
    fun s => (hw.1 s).sub (hv_loc s)
  have hv_sq : ∀ s : Fin 8, IntegrableOn (fun y => (v y s) ^ 2) B2R1 volume := fun s =>
    (((continuous_pow 2).comp (hv_cd s).continuous).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) (2 * R + 1))).mono_set Metric.ball_subset_closedBall
  have hwv_sq : ∀ s : Fin 8, IntegrableOn (fun y => (w y s - v y s) ^ 2) B2R1 volume := by
    intro s
    have h1 : IntegrableOn (fun y => (w y s) ^ 2) B2R1 volume := hw.2.1 (2 * R + 1) s h2R1_pos
    have h2 : IntegrableOn (fun y => (v y s) ^ 2) B2R1 volume := hv_sq s
    have hdom : IntegrableOn (fun y => 2 * (w y s) ^ 2 + 2 * (v y s) ^ 2) B2R1 volume :=
      (h1.const_mul 2).add (h2.const_mul 2)
    refine hdom.mono' ((((hw.1 s).aestronglyMeasurable.sub
      (hv_cd s).continuous.aestronglyMeasurable).pow 2).restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (w y s + v y s)]
  have hbd_wv := hCR_bd hε_pos hε_lt1 hwv_loc hwv_sq
  have hbd_wv_lt :
      (∫ x in B2R,
        (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) ^ 2) <
        η / 4 := by
    have hsum_lt : (∑ s : Fin 8, ∫ y in B2R1, (w y s - v y s) ^ 2) < 8 * (η / (32 * C_R)) := by
      calc (∑ s : Fin 8, ∫ y in B2R1, (w y s - v y s) ^ 2)
          < ∑ _s : Fin 8, (η / (32 * C_R)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ => hδ_small s
        _ = 8 * (η / (32 * C_R)) := by simp
    calc (∫ x in B2R,
            (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) ^ 2)
        ≤ C_R * ∑ s : Fin 8, ∫ y in B2R1, (w y s - v y s) ^ 2 := hbd_wv.2
      _ < C_R * (8 * (η / (32 * C_R))) := mul_lt_mul_of_pos_left hsum_lt hCR_pos
      _ = η / 4 := by field_simp [ne_of_gt hCR_pos]; ring
  -- Pointwise and `L²(B2R)` bound on `T_ε v`
  have hTv_pw : ∀ x ∈ B2R,
      (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) ^ 2 ≤
        η / (4 * ((volume B2R).toReal + 1)) := by
    intro x hx
    have hxK : x ∈ K2R := Metric.ball_subset_closedBall hx
    rw [hTv_eq hε_pos x]
    have hdiff_D :
        senWittenDirac3 g0 k0 (mollifySpinor3 ε v) x r0 - senWittenDirac3 g0 k0 v x r0 =
          ∑ i : Fin 3, ∑ s : Fin 8,
            (cliffGamma3 g0 x i r0 s *
              (mollifyScalar3 ε (pderiv3 i (fun y => v y s)) x - pderiv3 i (fun y => v y s) x) +
             (∑ q : Fin 8, cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s) *
              (mollifyScalar3 ε (fun y => v y s) x - v x s)) := by
      unfold senWittenDirac3 senWittenCov3 pderivSpinor3
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
      simp_rw [hpd_comm_v hε_pos]
      change (∑ i : Fin 3, ∑ s : Fin 8,
          cliffGamma3 g0 x i r0 s *
            (mollifyScalar3 ε (pderiv3 i fun y => v y s) x +
              ∑ q : Fin 8, senWittenConnMat3 g0 k0 x i s q *
                mollifyScalar3 ε (fun y => v y q) x)) -
        (∑ i : Fin 3, ∑ s : Fin 8,
          cliffGamma3 g0 x i r0 s *
            (pderiv3 i (fun y => v y s) x +
              ∑ q : Fin 8, senWittenConnMat3 g0 k0 x i s q * v x q)) = _
      simp only [Fin.sum_univ_three, Fin.sum_univ_eight]
      ring
    have habs_D :
        |senWittenDirac3 g0 k0 (mollifySpinor3 ε v) x r0 - senWittenDirac3 g0 k0 v x r0| ≤
          M_coeff * τ_unif := by
      rw [hdiff_D]
      have h1 :
          |∑ i : Fin 3, ∑ s : Fin 8,
            (cliffGamma3 g0 x i r0 s *
              (mollifyScalar3 ε (pderiv3 i (fun y => v y s)) x - pderiv3 i (fun y => v y s) x) +
             (∑ q : Fin 8, cliffGamma3 g0 x i r0 q * senWittenConnMat3 g0 k0 x i q s) *
              (mollifyScalar3 ε (fun y => v y s) x - v x s))| ≤
          (∑ i : Fin 3, ∑ s : Fin 8,
            (|cliffGamma3 g0 x i r0 s| +
             ∑ q : Fin 8, |cliffGamma3 g0 x i r0 q| * |senWittenConnMat3 g0 k0 x i q s|)) *
          τ_unif := by
        rw [Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        rw [Finset.sum_mul]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
        refine le_trans (abs_add_le _ _) ?_
        rw [abs_mul, abs_mul, add_mul]
        refine add_le_add
          (mul_le_mul_of_nonneg_left (le_of_lt (hdv_ε i s x hxK)) (abs_nonneg _)) ?_
        refine mul_le_mul (le_trans (Finset.abs_sum_le_sum_abs _ _)
          (Finset.sum_le_sum fun q _ => by rw [abs_mul]))
          (le_of_lt (hv_ε s x hxK)) (abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      have h2 :
          (∑ i : Fin 3, ∑ s : Fin 8,
            (|cliffGamma3 g0 x i r0 s| +
             ∑ q : Fin 8, |cliffGamma3 g0 x i r0 q| * |senWittenConnMat3 g0 k0 x i q s|)) ≤
          M_coeff := by
        have hb := hBcoeff_bd x hxK
        simp only [Pi.add_apply, Pi.mul_apply] at hb
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ =>
            mul_nonneg (abs_nonneg _) (abs_nonneg _)))] at hb
        dsimp [M_coeff]
        linarith [le_max_left B_coeff 0]
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (le_of_lt hτ_pos))
    have habs_tot :
        |senWittenDirac3 g0 k0 (mollifySpinor3 ε v) x r0 -
          mollifyScalar3 ε (fun y => senWittenDirac3 g0 k0 v y r0) x| ≤
          2 * M_coeff * τ_unif := by
      have hid :
          senWittenDirac3 g0 k0 (mollifySpinor3 ε v) x r0 -
            mollifyScalar3 ε (fun y => senWittenDirac3 g0 k0 v y r0) x =
          (senWittenDirac3 g0 k0 (mollifySpinor3 ε v) x r0 - senWittenDirac3 g0 k0 v x r0) -
          (mollifyScalar3 ε (fun y => senWittenDirac3 g0 k0 v y r0) x -
            senWittenDirac3 g0 k0 v x r0) := by ring
      rw [hid]
      refine le_trans (abs_sub _ _) ?_
      linarith [habs_D, hDv_ε x hxK]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs_tot 2
    rw [sq_abs] at hsq
    have hrhs : (2 * M_coeff * τ_unif) ^ 2 ≤ η / (4 * ((volume B2R).toReal + 1)) := by
      dsimp [τ_unif]
      have h1 : (2 * M_coeff * (Real.sqrt (η / (4 * ((volume B2R).toReal + 1))) / (4 * M_coeff))) ^ 2 =
          (1 / 4 : ℝ) * (Real.sqrt (η / (4 * ((volume B2R).toReal + 1)))) ^ 2 := by
        field_simp [ne_of_gt hMcoeff_pos]; ring
      rw [h1, Real.sq_sqrt (le_of_lt (div_pos hη (by positivity)))]
      linarith [div_pos hη (by positivity : (0 : ℝ) < 4 * ((volume B2R).toReal + 1))]
    exact le_trans hsq hrhs
  have hTv_int := (hCR_bd hε_pos hε_lt1 hv_loc hv_sq).1
  have hbd_v_lt :
      (∫ x in B2R,
        (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) ^ 2) <
        η / 4 := by
    have hle := setIntegral_mono_on hTv_int
      (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball hTv_pw
    rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle
    have hpos_den : 0 < (volume B2R).toReal + 1 := by positivity
    have hstrict : (volume B2R).toReal * (η / (4 * ((volume B2R).toReal + 1))) < η / 4 := by
      have h1 : (volume B2R).toReal < (volume B2R).toReal + 1 := by linarith
      have hrw : (volume B2R).toReal * (η / (4 * ((volume B2R).toReal + 1))) =
          (η / 4) * ((volume B2R).toReal / ((volume B2R).toReal + 1)) := by
        field_simp [ne_of_gt hpos_den]
      rw [hrw]
      calc (η / 4) * ((volume B2R).toReal / ((volume B2R).toReal + 1))
          < (η / 4) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hpos_den).mpr h1) (by positivity)
        _ = η / 4 := mul_one _
    exact lt_of_le_of_lt hle hstrict
  -- Combine `(a + b)² ≤ 2 a² + 2 b²` on `B2R`
  have hDw_cont : Continuous (fun x => (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0) ^ 2) := by
    have hw_cd : ∀ s : Fin 8, ContDiff ℝ (⊤ : ℕ∞) (fun x => mollifySpinor3 ε w x s) :=
      fun s => mollifySpinor3_contDiff hε_pos hw.1 s
    unfold senWittenDirac3 senWittenCov3 pderivSpinor3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
    exact (continuous_pow 2).comp (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun s _ =>
      (hgam_cont i r0 s).mul
        ((contDiff_pderiv3 (n := 0) i ((hw_cd s).of_le (by simp))).continuous.add
          (continuous_finsetSum _ fun q _ => (hM_cont i s q).mul (hw_cd q).continuous)))
  have hDw_int : IntegrableOn
      (fun x => (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0) ^ 2) B2R volume :=
    (hDw_cont.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set
      Metric.ball_subset_closedBall
  have hpw_2 : ∀ x ∈ B2R,
      (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0) ^ 2 ≤
        2 * (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) ^ 2 +
        2 * (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) ^ 2 := by
    intro x _
    rw [hTw_eq x]
    nlinarith [sq_nonneg
      ((∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) -
       (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s))]
  have hiA : IntegrableOn
      (fun x => 2 * (∑ s : Fin 8, ∫ y : Vec3,
        diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) ^ 2) B2R volume :=
    hbd_wv.1.const_mul 2
  have hiB : IntegrableOn
      (fun x => 2 * (∑ s : Fin 8, ∫ y : Vec3,
        diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) ^ 2) B2R volume :=
    hTv_int.const_mul 2
  have htot_le :
      (∫ x in B2R, (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0) ^ 2) ≤
        2 * (∫ x in B2R,
          (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) ^ 2) +
        2 * (∫ x in B2R,
          (∑ s : Fin 8, ∫ y : Vec3, diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) ^ 2) := by
    calc (∫ x in B2R, (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r0) ^ 2)
        ≤ ∫ x in B2R,
            (2 * (∑ s : Fin 8, ∫ y : Vec3,
              diracCommKernel3 g0 k0 ε r0 s (x, y) * (w y s - v y s)) ^ 2 +
             2 * (∑ s : Fin 8, ∫ y : Vec3,
              diracCommKernel3 g0 k0 ε r0 s (x, y) * v y s) ^ 2) :=
          setIntegral_mono_on hDw_int (hiA.add hiB) measurableSet_ball hpw_2
      _ = _ := by rw [integral_add hiA hiB, integral_const_mul, integral_const_mul]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  linarith

/-- Annular Caccioppoli / cutoff Nester–Witten `L²` covariant-gradient bound for any `C²` spinor
field `u : ℝ³ → ℝ⁸` under the 3D Einstein vacuum constraints (`SatisfiesVacuumConstraints3`) and
`g₀ - I₃ ∈ C⁰₀(ℝ³)`: for every `R > 0`,
`∑_{j, r} ∫_{B_R} (∇̂_j u(x)_r)² dx ≤ C₁ ∑_r ∫_{B_{2(R+1)}} (𝒟̂ u(x)_r)² dx + C₂ R⁻² ∑_r ∫_{B_{2R} \ B_R} (u(x)_r)² dx`. -/
lemma cutoff_nester_witten_cov_bound
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0)) :
    ∃ (C_dirac C_ann : ℝ), 0 < C_dirac ∧ 0 < C_ann ∧
      ∀ {R : ℝ} (_hR : 0 < R) {u : SpinorField3}
        (_hu : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)),
        (∑ j : Fin 3, ∑ r : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) R, (senWittenCov3 g0 k0 u x j r) ^ 2) ≤
        C_dirac * (∑ r : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)), (senWittenDirac3 g0 k0 u x r) ^ 2) +
        C_ann * ((1 / R) ^ 2 * ∑ r : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (u x r) ^ 2) := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hvac.riemannian
  obtain ⟨c_vol, B, _, hcvol_pos, hB1, _, hvol_bds, hFEB_bds, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous)
      hvac.riemannian hh_c0
  obtain ⟨C1_cut, _, hC1cut_pos, _, hcut0⟩ := radCutoff3_properties
  have hgam_bd : ∀ (x : Vec3) (i : Fin 3) (r s : Fin 8), |cliffGamma3 g0 x i r s| ≤ 3 * B := by
    intro x i r s
    have hEa_bd : ∀ a : Fin 3, |cliffEa a r s| ≤ 1 := fun a => by
      have hZ : |cliffEaZ a r s| ≤ 1 := by revert a r s; decide
      simpa [cliffEa, RingHom.mapMatrix_apply, Matrix.map_apply] using
        (by exact_mod_cast hZ : |(cliffEaZ a r s : ℝ)| ≤ 1)
    unfold cliffGamma3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc |∑ a : Fin 3, choleskyE g0 x a i * cliffEa a r s|
        ≤ ∑ a : Fin 3, |choleskyE g0 x a i| * |cliffEa a r s| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          rw [abs_mul]
      _ ≤ ∑ _a : Fin 3, B * 1 :=
          Finset.sum_le_sum fun a _ =>
            mul_le_mul (hFEB_bds x i a).2.1 (hEa_bd a) (abs_nonneg _) (by positivity)
      _ = 3 * B := by simp
  let C_frame : ℝ := 9 * B ^ 2 / c_vol
  let C_dirac : ℝ := C_frame * (2 * B) + 1
  let C_ann : ℝ := C_frame * (2 * B * (5184 * B ^ 2 * C1_cut ^ 2)) + 1
  refine ⟨C_dirac, C_ann, by dsimp [C_dirac, C_frame]; positivity,
    by dsimp [C_ann, C_frame]; positivity, ?_⟩
  intro R hR u hu
  have hcut := hcut0 hR
  let ψ : SpinorField3 := fun x r => radCutoff3 R x * u x r
  have hψ_cd : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r) := fun r =>
    ((hcut.1.of_le (by simp)).mul (hu r))
  have hψ_cpt : ∀ r : Fin 8, HasCompactSupport (fun x => ψ x r) := fun r =>
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      dsimp [ψ]; rw [hcut.2.2.2.2.1 x (le_of_lt hx), zero_mul]
  have hnw := nester_witten_vacuum_compactSupport_integral hg_smooth hk_smooth hvac hψ_cd hψ_cpt
  -- Pointwise lower bound on `Metric.ball 0 R`: `radCutoff3 R = 1` and `pderiv3 j (radCutoff3 R) = 0`
  have hcov_eq_on_BR : ∀ x ∈ Metric.ball (0 : Vec3) R, ∀ (j : Fin 3) (r : Fin 8),
      senWittenCov3 g0 k0 ψ x j r = senWittenCov3 g0 k0 u x j r := by
    intro x hx j r
    have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hd1 : DifferentiableAt ℝ (radCutoff3 R) x :=
      (hcut.1.of_le (by simp)).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fun y => u y r) x :=
      ((hu r).of_le (by norm_num)).differentiable one_ne_zero x
    unfold senWittenCov3 pderivSpinor3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    dsimp [ψ]
    rw [pderiv3_mul j hd1 hd2, hcut.2.2.2.1 x (le_of_lt hx_lt),
      hcut.2.2.2.2.2.1 j x (Or.inl hx_lt)]
    simp
  have hcov_le_frame : ∀ x : Vec3,
      (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 ψ x j r) ^ 2) ≤
        C_frame *
          (volForm3 g0 x *
            ∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) := by
    intro x
    have hFE := (cholesky_algebraic_identities (hvac.riemannian x (Set.mem_univ x))).2.2.2.2.2.2.1
    have hinv_cov : ∀ (j : Fin 3) (r : Fin 8),
        senWittenCov3 g0 k0 ψ x j r =
          ∑ a : Fin 3, choleskyF g0 x j a * senWittenFrameCov3 g0 k0 ψ x a r := by
      intro j r
      unfold senWittenFrameCov3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      calc senWittenCov3 g0 k0 ψ x j r
          = ∑ i : Fin 3, (if j = i then (1 : ℝ) else 0) * senWittenCov3 g0 k0 ψ x i r := by simp
        _ = ∑ i : Fin 3, (∑ a : Fin 3, choleskyF g0 x j a * choleskyE g0 x a i) *
              senWittenCov3 g0 k0 ψ x i r := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := congrFun (congrFun hFE j) i
            simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * senWittenCov3 g0 k0 ψ x i r) h.symm
        _ = _ := by simp only [Fin.sum_univ_three]; ring
    have hsq_jr : ∀ (j : Fin 3) (r : Fin 8),
        (senWittenCov3 g0 k0 ψ x j r) ^ 2 ≤
          3 * B ^ 2 * ∑ a : Fin 3, (senWittenFrameCov3 g0 k0 ψ x a r) ^ 2 := by
      intro j r
      rw [hinv_cov j r]
      let t : Fin 3 → ℝ := fun a => choleskyF g0 x j a * senWittenFrameCov3 g0 k0 ψ x a r
      have h3 : (∑ a : Fin 3, t a) ^ 2 ≤ 3 * ∑ a : Fin 3, (t a) ^ 2 := by
        simp only [Fin.sum_univ_three]
        nlinarith [sq_nonneg (t 0 - t 1), sq_nonneg (t 0 - t 2), sq_nonneg (t 1 - t 2)]
      refine le_trans h3 ?_
      calc 3 * ∑ a : Fin 3, (t a) ^ 2
          ≤ 3 * ∑ a : Fin 3, (B ^ 2 * (senWittenFrameCov3 g0 k0 ψ x a r) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
            dsimp [t]
            rw [mul_pow, ← sq_abs (choleskyF g0 x j a)]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (abs_nonneg _) (hFEB_bds x j a).1 2) (sq_nonneg _)
        _ = 3 * B ^ 2 * ∑ a : Fin 3, (senWittenFrameCov3 g0 k0 ψ x a r) ^ 2 := by
            rw [← Finset.mul_sum]; ring
    have hsum_jr :
        (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 ψ x j r) ^ 2) ≤
          9 * B ^ 2 *
            ∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a) := by
      calc (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 ψ x j r) ^ 2)
          ≤ ∑ _j : Fin 3, ∑ r : Fin 8,
              (3 * B ^ 2 * ∑ a : Fin 3, (senWittenFrameCov3 g0 k0 ψ x a r) ^ 2) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hsq_jr j r
        _ = 9 * B ^ 2 *
              ∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a) := by
            simp only [dotProduct, Fin.sum_univ_three, Fin.sum_univ_eight]
            ring
    have hS_nn : 0 ≤ ∑ a : Fin 3,
        dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a) :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun r _ => mul_self_nonneg _
    have hv_ge : c_vol ≤ volForm3 g0 x := (hvol_bds x).1
    refine le_trans hsum_jr ?_
    dsimp [C_frame]
    have h1 : (9 * B ^ 2 / c_vol) * (c_vol * ∑ a : Fin 3,
        dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) =
        9 * B ^ 2 * ∑ a : Fin 3,
          dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a) := by
      field_simp [ne_of_gt hcvol_pos]
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hv_ge hS_nn) (by positivity)
  -- Continuity and compact-support integrability of the frame covariant norm and Dirac norm of `ψ`
  have hM_cont : ∀ (i : Fin 3) (a b : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y i a b) := by
    intro i a b
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_smooth i l).continuous.mul (hc_E c l).continuous).mul
        continuous_const)
  have hcov_cont : ∀ (v : SpinorField3),
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => v x r)) →
      ∀ (j : Fin 3) (r : Fin 8), Continuous (fun x => senWittenCov3 g0 k0 v x j r) := by
    intro v hv j r
    unfold senWittenCov3 pderivSpinor3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (contDiff_pderiv3 j (hv r)).continuous.add
      (continuous_finsetSum _ fun q _ => (hM_cont j r q).mul (hv q).continuous)
  have hframe_int : Integrable (fun x : Vec3 =>
      volForm3 g0 x *
        ∑ a : Fin 3,
          dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) volume := by
    refine (hc_vol.continuous.mul (continuous_finsetSum _ fun a _ =>
      continuous_finsetSum _ fun r _ => ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => ?_)
    · unfold senWittenFrameCov3
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hc := continuous_finsetSum Finset.univ fun i _ =>
        (hc_E a i).continuous.mul (hcov_cont ψ hψ_cd i r)
      exact hc.mul hc
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hcov0 : ∀ i : Fin 3, senWittenCov3 g0 k0 ψ x i = 0 := fun i => by
        have hopen : IsOpen {y : Vec3 | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        have hev : ∀ r : Fin 8, (fun y => ψ y r) =ᶠ[nhds x] 0 := fun r => by
          filter_upwards [hopen.mem_nhds hx] with y hy
          dsimp [ψ]; rw [hcut.2.2.2.2.1 y (le_of_lt hy), zero_mul]
        unfold senWittenCov3 pderivSpinor3
        ext r
        have hpd0 : pderiv3 i (fun y => ψ y r) x = 0 := by simp [pderiv3, (hev r).fderiv_eq]
        have hψ0 : ψ x = 0 := by ext q; dsimp [ψ]; rw [hcut.2.2.2.2.1 x (le_of_lt hx), zero_mul]
        simp [hpd0, hψ0]
      have hf0 : ∀ a : Fin 3, senWittenFrameCov3 g0 k0 ψ x a = 0 := fun a => by
        unfold senWittenFrameCov3; simp [hcov0]
      simp [hf0]
  have hlhs_le_nw :
      (∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in Metric.ball (0 : Vec3) R, (senWittenCov3 g0 k0 u x j r) ^ 2) ≤
      C_frame * ∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) := by
    rw [hnw]
    have hcov_u_int : ∀ (j : Fin 3) (r : Fin 8),
        IntegrableOn (fun x => (senWittenCov3 g0 k0 u x j r) ^ 2)
          (Metric.ball (0 : Vec3) R) volume := fun j r =>
      (((continuous_pow 2).comp (hcov_cont u hu j r)).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
    have hcov_ψ_int : ∀ (j : Fin 3) (r : Fin 8),
        IntegrableOn (fun x => (senWittenCov3 g0 k0 ψ x j r) ^ 2)
          (Metric.ball (0 : Vec3) R) volume := fun j r =>
      (((continuous_pow 2).comp (hcov_cont ψ hψ_cd j r)).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
    have heq_BR :
        (∑ j : Fin 3, ∑ r : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) R, (senWittenCov3 g0 k0 u x j r) ^ 2) =
        ∫ x in Metric.ball (0 : Vec3) R,
          ∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 ψ x j r) ^ 2 := by
      have hswap :
          (∑ j : Fin 3, ∑ r : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) R, (senWittenCov3 g0 k0 ψ x j r) ^ 2) =
          ∫ x in Metric.ball (0 : Vec3) R,
            ∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 ψ x j r) ^ 2 := by
        rw [integral_finsetSum Finset.univ (fun j _ =>
          integrable_finsetSum Finset.univ fun r _ => hcov_ψ_int j r)]
        exact Finset.sum_congr rfl fun j _ =>
          (integral_finsetSum Finset.univ fun r _ => hcov_ψ_int j r).symm
      rw [← hswap]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ =>
        setIntegral_congr_fun measurableSet_ball fun x hx => by rw [hcov_eq_on_BR x hx j r]
    rw [heq_BR]
    calc (∫ x in Metric.ball (0 : Vec3) R,
            ∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 ψ x j r) ^ 2)
        ≤ ∫ x in Metric.ball (0 : Vec3) R,
            C_frame * (volForm3 g0 x *
              ∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) :=
          setIntegral_mono_on
            (integrable_finsetSum Finset.univ fun j _ =>
              integrable_finsetSum Finset.univ fun r _ => hcov_ψ_int j r)
            (hframe_int.integrableOn.const_mul C_frame)
            measurableSet_ball fun x _ => hcov_le_frame x
      _ ≤ ∫ x : Vec3,
            C_frame * (volForm3 g0 x *
              ∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 ψ x a) (senWittenFrameCov3 g0 k0 ψ x a)) :=
          setIntegral_le_integral (hframe_int.const_mul C_frame) (Eventually.of_forall fun x =>
            mul_nonneg (by dsimp [C_frame]; positivity)
              (mul_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)
                (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _)))
      _ = _ := integral_const_mul _ _
  -- Pointwise expansion and upper bound on `volForm3 g0 x * ‖𝒟̂ ψ(x)‖²`
  let B2R2 : Set Vec3 := Metric.ball (0 : Vec3) (2 * (R + 1))
  let AR : Set Vec3 := Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R
  have hAR_meas : MeasurableSet AR := measurableSet_ball.diff measurableSet_ball
  have hdcut_zero_outside_AR : ∀ (i : Fin 3) (x : Vec3), x ∉ AR → pderiv3 i (radCutoff3 R) x = 0 := by
    intro i x hx
    by_cases hlt : ‖x‖ < R
    · exact hcut.2.2.2.2.2.1 i x (Or.inl hlt)
    · have hge_2R : 2 * R ≤ ‖x‖ := by
        by_contra hlt_2R
        exact hx ⟨by simpa [Metric.mem_ball, dist_zero_right] using lt_of_not_ge hlt_2R,
          by simpa [Metric.mem_ball, dist_zero_right] using hlt⟩
      -- By continuity of `pderiv3 i (radCutoff3 R)` along `(1 + 1/(n+1)) • x → x`
      have hseq : ∀ n : ℕ, pderiv3 i (radCutoff3 R) ((1 + 1 / ((n : ℝ) + 1)) • x) = 0 := by
        intro n
        apply hcut.2.2.2.2.2.1 i _ (Or.inr ?_)
        have hc_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
        rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1))]
        calc 2 * R = 1 * (2 * R) := (one_mul _).symm
          _ < (1 + 1 / ((n : ℝ) + 1)) * (2 * R) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ ≤ (1 + 1 / ((n : ℝ) + 1)) * ‖x‖ :=
              mul_le_mul_of_nonneg_left hge_2R (by positivity)
      have ht_x : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x) atTop (nhds x) := by
        have ht_c : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds (1 + 0)) :=
          tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
        simpa only [add_zero, one_smul] using ht_c.smul (tendsto_const_nhds (x := x))
      have hcont_pd : Continuous (pderiv3 i (radCutoff3 R)) :=
        (contDiff_pderiv3 (n := 0) i (hcut.1.of_le (by simp))).continuous
      have ht1 := (hcont_pd.tendsto x).comp ht_x
      have ht2 : Tendsto (pderiv3 i (radCutoff3 R) ∘ fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) • x)
          atTop (nhds 0) := by
        simpa only [Function.comp_def, hseq] using (tendsto_const_nhds (x := (0 : ℝ)))
      exact tendsto_nhds_unique ht1 ht2
  have hDψ_pw_bound : ∀ x : Vec3,
      volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) ≤
        (2 * B) * B2R2.indicator
          (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) x +
        (2 * B * (5184 * B ^ 2 * C1_cut ^ 2) * (1 / R) ^ 2) * AR.indicator
          (fun y => ∑ r : Fin 8, (u y r) ^ 2) x := by
    intro x
    have hDψ_eq : ∀ r : Fin 8,
        senWittenDirac3 g0 k0 ψ x r =
          radCutoff3 R x * senWittenDirac3 g0 k0 u x r +
          ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
            (∑ s : Fin 8, cliffGamma3 g0 x i r s * u x s) := by
      intro r
      have hd1 : ∀ i : Fin 3, DifferentiableAt ℝ (radCutoff3 R) x := fun _ =>
        (hcut.1.of_le (by simp)).differentiable one_ne_zero x
      have hd2 : ∀ (i : Fin 3) (s : Fin 8), DifferentiableAt ℝ (fun y => u y s) x := fun _ s =>
        ((hu s).of_le (by norm_num)).differentiable one_ne_zero x
      unfold senWittenDirac3 senWittenCov3 pderivSpinor3
      simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply]
      dsimp [ψ]
      simp_rw [fun i s => pderiv3_mul i (hd1 i) (hd2 i s)]
      simp only [Fin.sum_univ_three, Fin.sum_univ_eight]
      ring
    have hvol_le : volForm3 g0 x ≤ B := (hvol_bds x).2
    have hvol_nn : 0 ≤ volForm3 g0 x := le_trans (le_of_lt hcvol_pos) (hvol_bds x).1
    have hcut_sq_le : (radCutoff3 R x) ^ 2 ≤ B2R2.indicator (fun _ => (1 : ℝ)) x := by
      by_cases hxB : x ∈ B2R2
      · rw [Set.indicator_of_mem hxB]
        calc (radCutoff3 R x) ^ 2
            ≤ 1 * 1 := by
              rw [sq]
              exact mul_le_mul (hcut.2.2.1 x).2 (hcut.2.2.1 x).2 (hcut.2.2.1 x).1 zero_le_one
          _ = 1 := mul_one 1
      · rw [Set.indicator_of_notMem hxB]
        simp only [B2R2, Metric.mem_ball, dist_zero_right, not_lt] at hxB
        rw [hcut.2.2.2.2.1 x (by linarith)]; norm_num
    have hgrad_sq_le : ∀ r : Fin 8,
        (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
          (∑ s : Fin 8, cliffGamma3 g0 x i r s * u x s)) ^ 2 ≤
        (648 * B ^ 2 * C1_cut ^ 2 * (1 / R) ^ 2) *
          AR.indicator (fun y => ∑ s : Fin 8, (u y s) ^ 2) x := by
      intro r
      by_cases hxAR : x ∈ AR
      · rw [Set.indicator_of_mem hxAR]
        let t : Fin 3 → ℝ := fun i =>
          pderiv3 i (radCutoff3 R) x * (∑ s : Fin 8, cliffGamma3 g0 x i r s * u x s)
        have h3 : (∑ i : Fin 3, t i) ^ 2 ≤ 3 * ∑ i : Fin 3, (t i) ^ 2 := by
          simp only [Fin.sum_univ_three]
          nlinarith [sq_nonneg (t 0 - t 1), sq_nonneg (t 0 - t 2), sq_nonneg (t 1 - t 2)]
        have hi_each : ∀ i : Fin 3,
            (t i) ^ 2 ≤ (C1_cut / R) ^ 2 * (72 * B ^ 2 * ∑ s : Fin 8, (u x s) ^ 2) := by
          intro i
          dsimp [t]
          rw [mul_pow]
          have hd_sq : (pderiv3 i (radCutoff3 R) x) ^ 2 ≤ (C1_cut / R) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcut.2.2.2.2.2.2.1 i x) 2
          have hs_sq : (∑ s : Fin 8, cliffGamma3 g0 x i r s * u x s) ^ 2 ≤
              8 * ∑ s : Fin 8, (cliffGamma3 g0 x i r s * u x s) ^ 2 :=
            sq_sum_fin8_le _
          have hs_bd : (8 * ∑ s : Fin 8, (cliffGamma3 g0 x i r s * u x s) ^ 2) ≤
              72 * B ^ 2 * ∑ s : Fin 8, (u x s) ^ 2 := by
            have hsum_le :
                (∑ s : Fin 8, (cliffGamma3 g0 x i r s * u x s) ^ 2) ≤
                ∑ s : Fin 8, (3 * B) ^ 2 * (u x s) ^ 2 := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [mul_pow, ← sq_abs (cliffGamma3 g0 x i r s)]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (hgam_bd x i r s) 2) (sq_nonneg _)
            calc 8 * ∑ s : Fin 8, (cliffGamma3 g0 x i r s * u x s) ^ 2
                ≤ 8 * ∑ s : Fin 8, (3 * B) ^ 2 * (u x s) ^ 2 :=
                  mul_le_mul_of_nonneg_left hsum_le (by norm_num)
              _ = 72 * B ^ 2 * ∑ s : Fin 8, (u x s) ^ 2 := by
                  rw [← Finset.mul_sum]; ring
          exact mul_le_mul hd_sq (le_trans hs_sq hs_bd) (sq_nonneg _) (sq_nonneg _)
        calc (∑ i : Fin 3, t i) ^ 2
            ≤ 3 * ∑ _i : Fin 3, ((C1_cut / R) ^ 2 * (72 * B ^ 2 * ∑ s : Fin 8, (u x s) ^ 2)) :=
              le_trans h3 (mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun i _ => hi_each i) (by norm_num))
          _ = (648 * B ^ 2 * C1_cut ^ 2 * (1 / R) ^ 2) * ∑ s : Fin 8, (u x s) ^ 2 := by
              simp; ring
      · rw [Set.indicator_of_notMem hxAR, mul_zero]
        have hz : ∀ i : Fin 3, pderiv3 i (radCutoff3 R) x = 0 :=
          fun i => hdcut_zero_outside_AR i x hxAR
        simp [hz]
    have hdot_le :
        dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) ≤
          2 * B2R2.indicator (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) x +
          2 * (5184 * B ^ 2 * C1_cut ^ 2 * (1 / R) ^ 2) *
            AR.indicator (fun y => ∑ s : Fin 8, (u y s) ^ 2) x := by
      have hr_each : ∀ r : Fin 8,
          (senWittenDirac3 g0 k0 ψ x r) ^ 2 ≤
            2 * (B2R2.indicator (fun _ => (1 : ℝ)) x * (senWittenDirac3 g0 k0 u x r) ^ 2) +
            2 * ((648 * B ^ 2 * C1_cut ^ 2 * (1 / R) ^ 2) *
              AR.indicator (fun y => ∑ s : Fin 8, (u y s) ^ 2) x) := by
        intro r
        have h2sq : (senWittenDirac3 g0 k0 ψ x r) ^ 2 ≤
            2 * ((radCutoff3 R x) ^ 2 * (senWittenDirac3 g0 k0 u x r) ^ 2) +
            2 * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
              (∑ s : Fin 8, cliffGamma3 g0 x i r s * u x s)) ^ 2 := by
          rw [hDψ_eq r]
          nlinarith [sq_nonneg
            (radCutoff3 R x * senWittenDirac3 g0 k0 u x r -
              ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
                (∑ s : Fin 8, cliffGamma3 g0 x i r s * u x s))]
        refine le_trans h2sq (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcut_sq_le (sq_nonneg _)) (by norm_num)
        · exact mul_le_mul_of_nonneg_left (hgrad_sq_le r) (by norm_num)
      have hdot_eq : dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) =
          ∑ r : Fin 8, (senWittenDirac3 g0 k0 ψ x r) ^ 2 := by
        simp [dotProduct, sq]
      rw [hdot_eq]
      have hsum8 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => hr_each r
      have hind_pull :
          (∑ r : Fin 8, 2 * (B2R2.indicator (fun _ => (1 : ℝ)) x *
            (senWittenDirac3 g0 k0 u x r) ^ 2)) =
          2 * B2R2.indicator (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) x := by
        by_cases hxB : x ∈ B2R2
        · simp [Set.indicator_of_mem hxB, Finset.mul_sum]
        · simp [Set.indicator_of_notMem hxB]
      rw [Finset.sum_add_distrib, hind_pull] at hsum8
      refine le_trans hsum8 ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      linarith
    have hdot_nn : 0 ≤ dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x) :=
      Finset.sum_nonneg fun r _ => mul_self_nonneg _
    have hrhs_nn :
        0 ≤ 2 * B2R2.indicator (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) x +
            2 * (5184 * B ^ 2 * C1_cut ^ 2 * (1 / R) ^ 2) *
              AR.indicator (fun y => ∑ s : Fin 8, (u y s) ^ 2) x :=
      le_trans hdot_nn hdot_le
    calc volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)
        ≤ B * (2 * B2R2.indicator (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) x +
            2 * (5184 * B ^ 2 * C1_cut ^ 2 * (1 / R) ^ 2) *
              AR.indicator (fun y => ∑ s : Fin 8, (u y s) ^ 2) x) :=
          mul_le_mul hvol_le hdot_le hdot_nn (by positivity)
      _ = _ := by ring
  -- Integrate `hDψ_pw_bound` over `ℝ³`
  have hDu_cont : ∀ r : Fin 8, Continuous (fun x => (senWittenDirac3 g0 k0 u x r) ^ 2) := by
    intro r
    unfold senWittenDirac3 cliffGamma3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    exact (continuous_pow 2).comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun s _ =>
        (continuous_finsetSum _ fun a _ => (hc_E a i).continuous.mul continuous_const).mul
          (hcov_cont u hu i s))
  have hDψ_int : Integrable (fun x : Vec3 =>
      volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)) volume := by
    refine (hc_vol.continuous.mul (continuous_finsetSum _ fun r _ => ?_)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => ?_)
    · have hc : Continuous (fun x => senWittenDirac3 g0 k0 ψ x r) := by
        unfold senWittenDirac3 cliffGamma3
        simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
          smul_eq_mul]
        exact continuous_finsetSum _ fun i _ =>
          continuous_finsetSum _ fun s _ =>
            (continuous_finsetSum _ fun a _ => (hc_E a i).continuous.mul continuous_const).mul
              (hcov_cont ψ hψ_cd i s)
      exact hc.mul hc
    · simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      have hcov0 : ∀ i : Fin 3, senWittenCov3 g0 k0 ψ x i = 0 := fun i => by
        have hopen : IsOpen {y : Vec3 | 2 * R < ‖y‖} := isOpen_lt continuous_const continuous_norm
        have hev : ∀ r : Fin 8, (fun y => ψ y r) =ᶠ[nhds x] 0 := fun r => by
          filter_upwards [hopen.mem_nhds hx] with y hy
          dsimp [ψ]; rw [hcut.2.2.2.2.1 y (le_of_lt hy), zero_mul]
        unfold senWittenCov3 pderivSpinor3
        ext r
        have hpd0 : pderiv3 i (fun y => ψ y r) x = 0 := by simp [pderiv3, (hev r).fderiv_eq]
        have hψ0 : ψ x = 0 := by ext q; dsimp [ψ]; rw [hcut.2.2.2.2.1 x (le_of_lt hx), zero_mul]
        simp [hpd0, hψ0]
      have hd0 : senWittenDirac3 g0 k0 ψ x = 0 := by
        unfold senWittenDirac3; simp [hcov0]
      simp [hd0]
  have hDu_B2R2_each : ∀ r : Fin 8,
      IntegrableOn (fun y => (senWittenDirac3 g0 k0 u y r) ^ 2) B2R2 volume := fun r =>
    ((hDu_cont r).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) (2 * (R + 1)))).mono_set Metric.ball_subset_closedBall
  have hu_AR_each : ∀ r : Fin 8, IntegrableOn (fun y => (u y r) ^ 2) AR volume := fun r =>
    ((((continuous_pow 2).comp (hu r).continuous).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall).mono_set
      Set.sdiff_subset
  have hi_ind1 : Integrable
      (fun x => (2 * B) * B2R2.indicator
        (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) x) volume := by
    have hs_on : IntegrableOn (fun y => ∑ r : Fin 8, (senWittenDirac3 g0 k0 u y r) ^ 2) B2R2 volume :=
      integrable_finsetSum Finset.univ fun r _ => hDu_B2R2_each r
    exact (hs_on.integrable_indicator measurableSet_ball).const_mul (2 * B)
  have hi_ind2 : Integrable
      (fun x => (2 * B * (5184 * B ^ 2 * C1_cut ^ 2) * (1 / R) ^ 2) *
        AR.indicator (fun y => ∑ r : Fin 8, (u y r) ^ 2) x) volume := by
    have hs_on : IntegrableOn (fun y => ∑ r : Fin 8, (u y r) ^ 2) AR volume :=
      integrable_finsetSum Finset.univ fun r _ => hu_AR_each r
    exact (hs_on.integrable_indicator hAR_meas).const_mul
      (2 * B * (5184 * B ^ 2 * C1_cut ^ 2) * (1 / R) ^ 2)
  have hint_Dψ_le :
      (∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 ψ x) (senWittenDirac3 g0 k0 ψ x)) ≤
      (2 * B) * (∑ r : Fin 8, ∫ y in B2R2, (senWittenDirac3 g0 k0 u y r) ^ 2) +
      (2 * B * (5184 * B ^ 2 * C1_cut ^ 2)) *
        ((1 / R) ^ 2 * ∑ r : Fin 8, ∫ y in AR, (u y r) ^ 2) := by
    have hle := integral_mono hDψ_int (hi_ind1.add hi_ind2) hDψ_pw_bound
    simp only [Pi.add_apply] at hle
    rw [integral_add hi_ind1 hi_ind2, integral_const_mul, integral_const_mul,
      integral_indicator measurableSet_ball, integral_indicator hAR_meas,
      integral_finsetSum Finset.univ (fun r _ => hDu_B2R2_each r),
      integral_finsetSum Finset.univ (fun r _ => hu_AR_each r)] at hle
    linarith
  have hS1_nn : 0 ≤ ∑ r : Fin 8, ∫ y in B2R2, (senWittenDirac3 g0 k0 u y r) ^ 2 :=
    Finset.sum_nonneg fun r _ => integral_nonneg fun _ => sq_nonneg _
  have hS2_nn : 0 ≤ (1 / R) ^ 2 * ∑ r : Fin 8, ∫ y in AR, (u y r) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun r _ => integral_nonneg fun _ => sq_nonneg _)
  have hCf_nn : 0 ≤ C_frame := by dsimp [C_frame]; positivity
  have hstep1 := le_trans hlhs_le_nw (mul_le_mul_of_nonneg_left hint_Dψ_le hCf_nn)
  dsimp [C_dirac, C_ann]
  linarith

/-- **Interior Caccioppoli `L²_loc → H¹_loc` Cauchy Regularity of Friedrichs Mollifications**:
For every `L²_loc` weak solution `w` of `𝒟̂ w = 0` under the 3D Einstein vacuum constraints and
`g₀ - I₃ ∈ C⁰₀(ℝ³)`, and every `R > 0`, the mollified covariant derivatives
`∇̂_j(ρ_ε ⋆ w)` are Cauchy in `L²(B(0, R); ℝ^{3 × 8})` as `ε → 0⁺` (establishing interior `H¹_loc`
regularity prior to annular cutoffs). -/
theorem friedrichs_caccioppoli_H1_loc
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    {w : SpinorField3}
    (hw : IsWeakSenWittenDiracZero3 g0 k0 w)
    {R : ℝ} (hR : 0 < R) :
    ∀ η : ℝ, 0 < η →
      ∀ᶠ p : ℝ × ℝ in nhdsWithin 0 (Ioi 0) ×ˢ nhdsWithin 0 (Ioi 0),
        (∑ j : Fin 3, ∑ r : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) R,
            (senWittenCov3 g0 k0 (mollifySpinor3 p.1 w) x j r -
             senWittenCov3 g0 k0 (mollifySpinor3 p.2 w) x j r) ^ 2) < η := by
  obtain ⟨C_dirac, C_ann, hCd_pos, hCa_pos, hcut_bd⟩ :=
    cutoff_nester_witten_cov_bound hg_smooth hk_smooth hvac hh_c0
  intro η hη
  have hR1_pos : 0 < R + 1 := by positivity
  have h2R_pos : 0 < 2 * R := by positivity
  let η_D : ℝ := η / (64 * C_dirac)
  let η_A : ℝ := η / (64 * C_ann * ((1 / R) ^ 2 + 1))
  have hηD_pos : 0 < η_D := by dsimp [η_D]; positivity
  have hηA_pos : 0 < η_A := by dsimp [η_A]; positivity
  have hev_D : ∀ r : Fin 8, ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
        (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2 < η_D := by
    intro r
    have ht := friedrichs_dirac_commutator_tendsto_zero hg_smooth
      (fun i j => (hk_smooth i j).continuous) hvac.riemannian hvac.symExtrinsic hw hR1_pos r
    rw [Metric.tendsto_nhds] at ht
    filter_upwards [ht η_D hηD_pos] with ε hε
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hε
  have hev_A : ∀ r : Fin 8, ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∫ x in Metric.ball (0 : Vec3) (2 * R),
        (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2 < η_A := by
    intro r
    have ht := tendsto_mollifyScalar3_l2_ball h2R_pos (hw.1 r)
      (hw.2.1 ((2 * R) + 1) r (by positivity))
    rw [Metric.tendsto_nhds] at ht
    filter_upwards [ht η_A hηA_pos] with ε hε
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hε
  have hev_1 : ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      0 < ε ∧
      (∀ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
        (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2 < η_D) ∧
      (∀ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * R),
        (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2 < η_A) := by
    filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hev_D,
      Filter.eventually_all.mpr hev_A] with ε h1 h2 h3 using ⟨h1, h2, h3⟩
  filter_upwards [hev_1.prod_mk hev_1] with p ⟨⟨hε1, hD1, hA1⟩, ⟨hε2, hD2, hA2⟩⟩
  let u : SpinorField3 := fun x r => mollifySpinor3 p.1 w x r - mollifySpinor3 p.2 w x r
  have hu_cd : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r) := fun r =>
    ((mollifySpinor3_contDiff hε1 hw.1 r).of_le (by simp)).sub
      ((mollifySpinor3_contDiff hε2 hw.1 r).of_le (by simp))
  have hcov_lin : ∀ (x : Vec3) (j : Fin 3) (r : Fin 8),
      senWittenCov3 g0 k0 u x j r =
        senWittenCov3 g0 k0 (mollifySpinor3 p.1 w) x j r -
        senWittenCov3 g0 k0 (mollifySpinor3 p.2 w) x j r := by
    intro x j r
    have hd1 : DifferentiableAt ℝ (fun y => mollifySpinor3 p.1 w y r) x :=
      ((mollifySpinor3_contDiff hε1 hw.1 r).of_le (by simp)).differentiable one_ne_zero x
    have hd2 : DifferentiableAt ℝ (fun y => mollifySpinor3 p.2 w y r) x :=
      ((mollifySpinor3_contDiff hε2 hw.1 r).of_le (by simp)).differentiable one_ne_zero x
    unfold senWittenCov3 pderivSpinor3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    dsimp [u]
    rw [pderiv3_sub j hd1 hd2]
    simp only [Fin.sum_univ_eight]; ring
  have hD_lin : ∀ (x : Vec3) (r : Fin 8),
      senWittenDirac3 g0 k0 u x r =
        senWittenDirac3 g0 k0 (mollifySpinor3 p.1 w) x r -
        senWittenDirac3 g0 k0 (mollifySpinor3 p.2 w) x r := by
    intro x r
    unfold senWittenDirac3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, hcov_lin]
    simp only [Fin.sum_univ_three, Fin.sum_univ_eight]; ring
  have hbd := hcut_bd hR hu_cd
  simp_rw [← hcov_lin]
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hvac.riemannian
  have hM_cont : ∀ (i : Fin 3) (a b : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y i a b) := by
    intro i a b
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_smooth i l).continuous.mul (hc_E c l).continuous).mul
        continuous_const)
  have hD_cont : ∀ (v : SpinorField3),
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => v x r)) →
      ∀ r : Fin 8, Continuous (fun x => (senWittenDirac3 g0 k0 v x r) ^ 2) := by
    intro v hv r
    unfold senWittenDirac3 senWittenCov3 pderivSpinor3 cliffGamma3
    simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact (continuous_pow 2).comp (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun s _ =>
        (continuous_finsetSum _ fun a _ => (hc_E a i).continuous.mul continuous_const).mul
          ((contDiff_pderiv3 i (hv s)).continuous.add
            (continuous_finsetSum _ fun q _ => (hM_cont i s q).mul (hv q).continuous)))
  have hDu_each : ∀ r : Fin 8,
      ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)), (senWittenDirac3 g0 k0 u x r) ^ 2 <
        4 * η_D := by
    intro r
    let Bbig := Metric.ball (0 : Vec3) (2 * (R + 1))
    have hi_u : IntegrableOn (fun x => (senWittenDirac3 g0 k0 u x r) ^ 2) Bbig volume :=
      ((hD_cont u hu_cd r).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * (R + 1)))).mono_set Metric.ball_subset_closedBall
    have hi_1 : IntegrableOn (fun x => 2 * (senWittenDirac3 g0 k0 (mollifySpinor3 p.1 w) x r) ^ 2)
        Bbig volume :=
      (((hD_cont _ (fun s => (mollifySpinor3_contDiff hε1 hw.1 s).of_le (by simp)) r).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * (R + 1)))).mono_set
        Metric.ball_subset_closedBall).const_mul 2
    have hi_2 : IntegrableOn (fun x => 2 * (senWittenDirac3 g0 k0 (mollifySpinor3 p.2 w) x r) ^ 2)
        Bbig volume :=
      (((hD_cont _ (fun s => (mollifySpinor3_contDiff hε2 hw.1 s).of_le (by simp)) r).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * (R + 1)))).mono_set
        Metric.ball_subset_closedBall).const_mul 2
    have hle := setIntegral_mono_on hi_u (hi_1.add hi_2) measurableSet_ball fun x _ => by
      simp only [Pi.add_apply]
      rw [hD_lin x r]
      nlinarith [sq_nonneg
        (senWittenDirac3 g0 k0 (mollifySpinor3 p.1 w) x r +
         senWittenDirac3 g0 k0 (mollifySpinor3 p.2 w) x r)]
    simp only [Pi.add_apply] at hle
    rw [integral_add hi_1 hi_2, integral_const_mul, integral_const_mul] at hle
    linarith [hD1 r, hD2 r]
  have hu_ann_each : ∀ r : Fin 8,
      ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (u x r) ^ 2 <
        4 * η_A := by
    intro r
    let B2R := Metric.ball (0 : Vec3) (2 * R)
    have hi_u : IntegrableOn (fun x => (u x r) ^ 2) B2R volume :=
      ((((continuous_pow 2).comp (hu_cd r).continuous).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall)
    have hi_w : IntegrableOn (fun x => (w x r) ^ 2) B2R volume := hw.2.1 (2 * R) r h2R_pos
    have hi_m1 : IntegrableOn (fun x => (mollifyScalar3 p.1 (fun y => w y r) x) ^ 2) B2R volume :=
      ((((continuous_pow 2).comp (mollifySpinor3_contDiff hε1 hw.1 r).continuous).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall)
    have hi_m2 : IntegrableOn (fun x => (mollifyScalar3 p.2 (fun y => w y r) x) ^ 2) B2R volume :=
      ((((continuous_pow 2).comp (mollifySpinor3_contDiff hε2 hw.1 r).continuous).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall)
    have hi_d1 : IntegrableOn (fun x => 2 * (mollifyScalar3 p.1 (fun y => w y r) x - w x r) ^ 2) B2R volume := by
      refine ((hi_m1.const_mul 4).add (hi_w.const_mul 4)).mono'
        ((((mollifySpinor3_contDiff hε1 hw.1 r).continuous.aestronglyMeasurable.sub
          (hw.1 r).aestronglyMeasurable).pow 2).const_mul 2).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (mollifyScalar3 p.1 (fun y => w y r) x + w x r)]
    have hi_d2 : IntegrableOn (fun x => 2 * (mollifyScalar3 p.2 (fun y => w y r) x - w x r) ^ 2) B2R volume := by
      refine ((hi_m2.const_mul 4).add (hi_w.const_mul 4)).mono'
        ((((mollifySpinor3_contDiff hε2 hw.1 r).continuous.aestronglyMeasurable.sub
          (hw.1 r).aestronglyMeasurable).pow 2).const_mul 2).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (mollifyScalar3 p.2 (fun y => w y r) x + w x r)]
    have hsub_le :
        (∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (u x r) ^ 2) ≤
        ∫ x in B2R, (u x r) ^ 2 :=
      setIntegral_mono_set hi_u (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall Set.sdiff_subset)
    have hle := setIntegral_mono_on hi_u (hi_d1.add hi_d2) measurableSet_ball fun x _ => by
      simp only [Pi.add_apply, u, mollifySpinor3]
      nlinarith [sq_nonneg
        ((mollifyScalar3 p.1 (fun y => w y r) x - w x r) +
         (mollifyScalar3 p.2 (fun y => w y r) x - w x r))]
    simp only [Pi.add_apply] at hle
    rw [integral_add hi_d1 hi_d2, integral_const_mul, integral_const_mul] at hle
    linarith [hA1 r, hA2 r]
  have hsum_D :
      (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
        (senWittenDirac3 g0 k0 u x r) ^ 2) < 32 * η_D := by
    calc (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
            (senWittenDirac3 g0 k0 u x r) ^ 2)
        < ∑ _r : Fin 8, (4 * η_D) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hDu_each r
      _ = 32 * η_D := by simp; ring
  have hsum_A :
      (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R,
        (u x r) ^ 2) < 32 * η_A := by
    calc (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R,
            (u x r) ^ 2)
        < ∑ _r : Fin 8, (4 * η_A) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hu_ann_each r
      _ = 32 * η_A := by simp; ring
  have h1 : C_dirac * (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
      (senWittenDirac3 g0 k0 u x r) ^ 2) < η / 2 := by
    calc C_dirac * (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
            (senWittenDirac3 g0 k0 u x r) ^ 2)
        < C_dirac * (32 * η_D) := mul_lt_mul_of_pos_left hsum_D hCd_pos
      _ = η / 2 := by dsimp [η_D]; field_simp [ne_of_gt hCd_pos]; ring
  have h2 : C_ann * ((1 / R) ^ 2 * ∑ r : Fin 8,
      ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (u x r) ^ 2) <
      η / 2 := by
    have hR_le : (1 / R) ^ 2 ≤ (1 / R) ^ 2 + 1 := by linarith
    have hpos_den : 0 < (1 / R) ^ 2 + 1 := by positivity
    calc C_ann * ((1 / R) ^ 2 * ∑ r : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (u x r) ^ 2)
        ≤ C_ann * (((1 / R) ^ 2 + 1) * ∑ r : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (u x r) ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hR_le
              (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _))
            (le_of_lt hCa_pos)
      _ < C_ann * (((1 / R) ^ 2 + 1) * (32 * η_A)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsum_A hpos_den) hCa_pos
      _ = η / 2 := by
          dsimp [η_A]
          field_simp [ne_of_gt hCa_pos, ne_of_gt hpos_den]
          ring
  linarith

/-- **Global `L²` / `L⁶` Vanishing of `∇̂(ρ_ε ⋆ w)` in `L²_loc` for Weak `𝒟̂`-Harmonic Spinors**:
If `w` is an `L²_loc` weak solution of `𝒟̂ w = 0` under the 3D Einstein vacuum constraints and
`g₀ - I₃ ∈ C⁰₀(ℝ³)`, and `w ∈ L²(ℝ³; ℝ⁸)` or `w ∈ L⁶(ℝ³; ℝ⁸)`, then for every `R₀ > 0`,
`∑_{j, r} ∫_{B(0, R₀)} ((∇̂_j(ρ_ε ⋆ w))(x)_r)² dx → 0` as `ε → 0⁺`. -/
theorem friedrichs_dirac_cov_tendsto_zero
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    {w : SpinorField3}
    (hw : IsWeakSenWittenDiracZero3 g0 k0 w)
    (hw_global :
      (∀ r : Fin 8, MemLp (fun x => w x r) 2 (volume : Measure Vec3)) ∨
      (∀ r : Fin 8, MemLp (fun x => w x r) 6 (volume : Measure Vec3)))
    {R0 : ℝ} (_hR0 : 0 < R0) :
    Tendsto
      (fun ε => ∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in Metric.ball (0 : Vec3) R0,
          (senWittenCov3 g0 k0 (mollifySpinor3 ε w) x j r) ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨C_dirac, C_ann, hCd_pos, hCa_pos, hcut_bd⟩ :=
    cutoff_nester_witten_cov_bound hg_smooth hk_smooth hvac hh_c0
  rw [Metric.tendsto_nhds]
  intro η hη
  -- First pick `R ≥ max R0 1` so large that `C_ann * (1/R)² * ∑_r ∫_{B_{2R}\B_R} w_r² < η / 4`
  have hann_tendsto : ∀ r : Fin 8,
      Tendsto
        (fun R : ℝ => (1 / R) ^ 2 *
          ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2)
        atTop (nhds 0) := by
    intro r
    rcases hw_global with hw2 | hw6
    · -- `w ∈ L²(ℝ³)`: `(1/R)² ∫_{A_R} w_r² ≤ (1/R)² ∫_{ℝ³} w_r² → 0`
      have hwr_sq : Integrable (fun x : Vec3 => (w x r) ^ 2) volume := (hw2 r).integrable_sq
      rw [Metric.tendsto_nhds]
      intro δ hδ
      let W : ℝ := ∫ x : Vec3, (w x r) ^ 2
      have hW_nn : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
      let R_min : ℝ := Real.sqrt ((W + 1) / δ) + 1
      filter_upwards [Filter.eventually_ge_atTop R_min] with R hR_ge
      have hR_pos : 0 < R := lt_of_lt_of_le (by dsimp [R_min]; positivity) hR_ge
      have hle_W : (∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2) ≤ W :=
        setIntegral_le_integral hwr_sq (Eventually.of_forall fun _ => sq_nonneg _)
      have hnn_int : 0 ≤ ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn_int)]
      have hR_gt : Real.sqrt ((W + 1) / δ) < R := by dsimp [R_min] at hR_ge; linarith
      have hR2_gt : (W + 1) / δ < R ^ 2 := by
        have hsq := pow_lt_pow_left₀ hR_gt (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (le_of_lt (div_pos (by positivity) hδ))] at hsq
      have hdiv_lt : (W + 1) / R ^ 2 < δ := (div_lt_iff₀ (sq_pos_of_pos hR_pos)).mpr
        ((div_lt_iff₀ hδ).mp hR2_gt |> fun h => by linarith)
      calc (1 / R) ^ 2 * ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2
          ≤ (1 / R) ^ 2 * W := mul_le_mul_of_nonneg_left hle_W (sq_nonneg _)
        _ < (W + 1) / R ^ 2 := by
            have h1 : (1 / R) ^ 2 * W = W / R ^ 2 := by ring
            rw [h1]
            exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hR_pos)
        _ < δ := hdiv_lt
    · exact tendsto_annulus_inv_R_l2_of_memLp_six (hw6 r)
  have hev_R : ∀ᶠ R : ℝ in atTop,
      max R0 1 ≤ R ∧
      ∀ r : Fin 8,
        (1 / R) ^ 2 *
          (∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2) <
          η / (64 * C_ann) := by
    have hall : ∀ᶠ R : ℝ in atTop, ∀ r : Fin 8,
        (1 / R) ^ 2 *
          (∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2) <
          η / (64 * C_ann) := by
      rw [Filter.eventually_all]
      intro r
      have ht := hann_tendsto r
      rw [Metric.tendsto_nhds] at ht
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ),
        ht (η / (64 * C_ann)) (by positivity)] with R _ hR
      have hnn : 0 ≤ (1 / R) ^ 2 *
          ∫ x in Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R, (w x r) ^ 2 :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hR
    exact (Filter.eventually_ge_atTop (max R0 1)).and hall
  rcases hev_R.exists with ⟨R, hR_ge, hR_ann⟩
  have hR_ge_R0 : R0 ≤ R := le_trans (le_max_left R0 1) hR_ge
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right R0 1) hR_ge)
  have hR1_pos : 0 < R + 1 := by positivity
  have h2R_pos : 0 < 2 * R := by positivity
  -- Now fix `R` and pass `ε → 0⁺`
  let η_D : ℝ := η / (16 * C_dirac)
  let η_moll : ℝ := η / (64 * C_ann * ((1 / R) ^ 2 + 1))
  have hηD_pos : 0 < η_D := by dsimp [η_D]; positivity
  have hηm_pos : 0 < η_moll := by dsimp [η_moll]; positivity
  have hev_D : ∀ r : Fin 8, ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
        (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2 < η_D := by
    intro r
    have ht := friedrichs_dirac_commutator_tendsto_zero hg_smooth
      (fun i j => (hk_smooth i j).continuous) hvac.riemannian hvac.symExtrinsic hw hR1_pos r
    rw [Metric.tendsto_nhds] at ht
    filter_upwards [ht η_D hηD_pos] with ε hε
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hε
  have hev_m : ∀ r : Fin 8, ∀ᶠ ε : ℝ in nhdsWithin 0 (Ioi 0),
      ∫ x in Metric.ball (0 : Vec3) (2 * R),
        (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2 < η_moll := by
    intro r
    have ht := tendsto_mollifyScalar3_l2_ball h2R_pos (hw.1 r)
      (hw.2.1 ((2 * R) + 1) r (by positivity))
    rw [Metric.tendsto_nhds] at ht
    filter_upwards [ht η_moll hηm_pos] with ε hε
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hε
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hev_D,
    Filter.eventually_all.mpr hev_m] with ε hε_pos hD_ε hm_ε
  have hwε_cd : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => mollifySpinor3 ε w x r) :=
    fun r => (mollifySpinor3_contDiff hε_pos hw.1 r).of_le (by simp)
  -- Monotonicity `ball 0 R0 ⊆ ball 0 R`
  obtain ⟨_, hc_E, _, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨hc_omega, _, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hvac.riemannian
  have hM_cont : ∀ (i : Fin 3) (a b : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y i a b) := by
    intro i a b
    unfold senWittenConnMat3 spinConnMat3 extrinsicConnMat3
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine (continuous_const.mul (continuous_finsetSum _ fun c _ =>
      continuous_finsetSum _ fun d _ => (hc_omega i c d).continuous.mul continuous_const)).add ?_
    exact continuous_const.mul (continuous_finsetSum _ fun c _ =>
      (continuous_finsetSum _ fun l _ => (hk_smooth i l).continuous.mul (hc_E c l).continuous).mul
        continuous_const)
  have hcov_int_BR : ∀ (j : Fin 3) (r : Fin 8),
      IntegrableOn (fun x => (senWittenCov3 g0 k0 (mollifySpinor3 ε w) x j r) ^ 2)
        (Metric.ball (0 : Vec3) R) volume := by
    intro j r
    have hc : Continuous (fun x => (senWittenCov3 g0 k0 (mollifySpinor3 ε w) x j r) ^ 2) := by
      unfold senWittenCov3 pderivSpinor3
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
      exact (continuous_pow 2).comp ((contDiff_pderiv3 j (hwε_cd r)).continuous.add
        (continuous_finsetSum _ fun q _ => (hM_cont j r q).mul (hwε_cd q).continuous))
    exact (hc.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
  have hmono_R0 :
      (∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in Metric.ball (0 : Vec3) R0,
          (senWittenCov3 g0 k0 (mollifySpinor3 ε w) x j r) ^ 2) ≤
      (∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in Metric.ball (0 : Vec3) R,
          (senWittenCov3 g0 k0 (mollifySpinor3 ε w) x j r) ^ 2) :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ =>
      setIntegral_mono_set (hcov_int_BR j r) (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall (Metric.ball_subset_ball hR_ge_R0))
  have hbd := hcut_bd hR_pos hwε_cd
  -- Bound `(mollifySpinor3 ε w x r)² ≤ 2 (w_ε - w)² + 2 w²` on `A_R`
  let AR : Set Vec3 := Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R
  have hAR_meas : MeasurableSet AR := measurableSet_ball.diff measurableSet_ball
  have hann_ε_each : ∀ r : Fin 8,
      (1 / R) ^ 2 * (∫ x in AR, (mollifySpinor3 ε w x r) ^ 2) <
        η / (16 * C_ann) := by
    intro r
    have hi_wε : IntegrableOn (fun x => (mollifySpinor3 ε w x r) ^ 2) AR volume :=
      ((((continuous_pow 2).comp (hwε_cd r).continuous).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall).mono_set
        Set.sdiff_subset
    have hi_w_B2R : IntegrableOn (fun x => (w x r) ^ 2) (Metric.ball (0 : Vec3) (2 * R)) volume :=
      hw.2.1 (2 * R) r h2R_pos
    have hi_w_AR : IntegrableOn (fun x => (w x r) ^ 2) AR volume :=
      hi_w_B2R.mono_set Set.sdiff_subset
    have hi_wε_B2R : IntegrableOn (fun x => (mollifySpinor3 ε w x r) ^ 2)
        (Metric.ball (0 : Vec3) (2 * R)) volume :=
      (((continuous_pow 2).comp (hwε_cd r).continuous).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) (2 * R))).mono_set Metric.ball_subset_closedBall
    have hi_diff_B2R : IntegrableOn
        (fun x => (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2)
        (Metric.ball (0 : Vec3) (2 * R)) volume := by
      refine ((hi_wε_B2R.const_mul 2).add (hi_w_B2R.const_mul 2)).mono'
        (((hwε_cd r).continuous.aestronglyMeasurable.sub
          (hw.1 r).aestronglyMeasurable).pow 2).restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with x _
      simp only [Pi.add_apply, mollifySpinor3]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (mollifyScalar3 ε (fun y => w y r) x + w x r)]
    have hi_diff_AR : IntegrableOn
        (fun x => 2 * (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2) AR volume :=
      (hi_diff_B2R.mono_set Set.sdiff_subset).const_mul 2
    have hle_AR := setIntegral_mono_on hi_wε (hi_diff_AR.add (hi_w_AR.const_mul 2)) hAR_meas
      fun x _ => by
        simp only [Pi.add_apply, mollifySpinor3]
        nlinarith [sq_nonneg ((mollifyScalar3 ε (fun y => w y r) x - w x r) - w x r)]
    simp only [Pi.add_apply] at hle_AR
    rw [integral_add hi_diff_AR (hi_w_AR.const_mul 2), integral_const_mul, integral_const_mul] at hle_AR
    have hdiff_le_B2R :
        (∫ x in AR, (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2) ≤
        ∫ x in Metric.ball (0 : Vec3) (2 * R),
          (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2 :=
      setIntegral_mono_set hi_diff_B2R (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall Set.sdiff_subset)
    have h1 : (1 / R) ^ 2 * (2 * ∫ x in AR, (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2) <
        η / (32 * C_ann) := by
      have hpos_den : 0 < (1 / R) ^ 2 + 1 := by positivity
      calc (1 / R) ^ 2 * (2 * ∫ x in AR, (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2)
          ≤ ((1 / R) ^ 2 + 1) * (2 * ∫ x in Metric.ball (0 : Vec3) (2 * R),
              (mollifyScalar3 ε (fun y => w y r) x - w x r) ^ 2) :=
            mul_le_mul (by linarith)
              (mul_le_mul_of_nonneg_left hdiff_le_B2R (by norm_num))
              (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
              (le_of_lt hpos_den)
        _ < ((1 / R) ^ 2 + 1) * (2 * η_moll) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (hm_ε r) (by norm_num)) hpos_den
        _ = η / (32 * C_ann) := by
            dsimp [η_moll]; field_simp [ne_of_gt hCa_pos, ne_of_gt hpos_den]; ring
    have h2 : (1 / R) ^ 2 * (2 * ∫ x in AR, (w x r) ^ 2) < η / (32 * C_ann) := by
      have hr : (1 / R) ^ 2 * (∫ x in AR, (w x r) ^ 2) < η / (64 * C_ann) := hR_ann r
      have heq : (1 / R) ^ 2 * (2 * ∫ x in AR, (w x r) ^ 2) =
          2 * ((1 / R) ^ 2 * ∫ x in AR, (w x r) ^ 2) := by ring
      have hd64 : 2 * (η / (64 * C_ann)) = η / (32 * C_ann) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle_AR (sq_nonneg (1 / R))
    rw [mul_add] at hmul
    have hd32 : η / (32 * C_ann) + η / (32 * C_ann) = η / (16 * C_ann) := by ring
    linarith
  have hsum_D :
      C_dirac * (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
        (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2) < η / 2 := by
    have hs : (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
        (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2) < 8 * η_D := by
      calc (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
              (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2)
          < ∑ _r : Fin 8, η_D :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hD_ε r
        _ = 8 * η_D := by simp
    calc C_dirac * (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) (2 * (R + 1)),
            (senWittenDirac3 g0 k0 (mollifySpinor3 ε w) x r) ^ 2)
        < C_dirac * (8 * η_D) := mul_lt_mul_of_pos_left hs hCd_pos
      _ = η / 2 := by dsimp [η_D]; field_simp [ne_of_gt hCd_pos]; ring
  have hsum_A :
      C_ann * ((1 / R) ^ 2 * ∑ r : Fin 8, ∫ x in AR, (mollifySpinor3 ε w x r) ^ 2) < η / 2 := by
    rw [Finset.mul_sum]
    have hs : (∑ r : Fin 8, (1 / R) ^ 2 * ∫ x in AR, (mollifySpinor3 ε w x r) ^ 2) <
        8 * (η / (16 * C_ann)) := by
      calc (∑ r : Fin 8, (1 / R) ^ 2 * ∫ x in AR, (mollifySpinor3 ε w x r) ^ 2)
          < ∑ _r : Fin 8, (η / (16 * C_ann)) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun r _ => hann_ε_each r
        _ = 8 * (η / (16 * C_ann)) := by simp
    calc C_ann * (∑ r : Fin 8, (1 / R) ^ 2 * ∫ x in AR, (mollifySpinor3 ε w x r) ^ 2)
        < C_ann * (8 * (η / (16 * C_ann))) := mul_lt_mul_of_pos_left hs hCa_pos
      _ = η / 2 := by field_simp [ne_of_gt hCa_pos]; ring
  have hnn_lhs : 0 ≤ ∑ j : Fin 3, ∑ r : Fin 8,
      ∫ x in Metric.ball (0 : Vec3) R0,
        (senWittenCov3 g0 k0 (mollifySpinor3 ε w) x j r) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_lhs]
  linarith


/-! ### 3C. Cone-averaged variable-coefficient Grönwall uniqueness (`ker_weak(𝒟̂) ∩ (L² ∪ L⁶) = 0`) -/

/-- Pointwise `ℓ¹` matrix norm of the spacetime Sen–Witten connection `M_j(y)`. -/
def connNorm3 (g0 k0 : Sym2Field3) (y : Vec3) : ℝ :=
  ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8, |senWittenConnMat3 g0 k0 y j r s|

/-- Pointwise `ℓ¹` norm of the spacetime Sen–Witten covariant derivative `(∇̂ ψ)(y)`. -/
def covNorm3 (g0 k0 : Sym2Field3) (ψ : SpinorField3) (y : Vec3) : ℝ :=
  ∑ j : Fin 3, ∑ r : Fin 8, |senWittenCov3 g0 k0 ψ y j r|

lemma vec3_eq_sum_basisVec3 (v : Vec3) : v = ∑ j : Fin 3, v j • basisVec3 j := by
  ext i
  simp [basisVec3, Pi.single_apply]

lemma fderiv_apply_eq_sum_pderiv3 {f : Vec3 → ℝ} {y : Vec3} (v : Vec3) :
    fderiv ℝ f y v = ∑ j : Fin 3, v j * pderiv3 j f y := by
  conv_lhs => rw [vec3_eq_sum_basisVec3 v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-- Variable-coefficient 1D Grönwall estimate along any ray `[x, x + T • z]` (`‖z‖ ≤ 1`, `T ≥ 0`)
for a `C¹` spinor field `ψ : ℝ³ → ℝ⁸`: integrating `(∇̂_z ψ) = ∂_z ψ + (z · M) ψ` backward from
`x + T • z` to `x` bounds `|ψ(x)_{r₀}|` by the exponential of the ray integral of `connNorm3`
times the distal value `∑_r |ψ(x + T • z)_r|` plus the ray integral of `covNorm3`. -/
lemma gronwall_variable_coeff_spinor8
    {g0 k0 : Sym2Field3}
    (hM_cont : ∀ (j : Fin 3) (r s : Fin 8), Continuous (fun y => senWittenConnMat3 g0 k0 y j r s))
    {ψ : SpinorField3}
    (hψ : ∀ r : Fin 8, ContDiff ℝ 1 (fun y => ψ y r))
    (x z : Vec3) (hz : ‖z‖ ≤ 1) {T : ℝ} (hT : 0 ≤ T) (r0 : Fin 8) :
    |ψ x r0| ≤
      Real.exp (∫ s in (0 : ℝ)..T, connNorm3 g0 k0 (x + s • z)) *
        ((∑ r : Fin 8, |ψ (x + T • z) r|) +
          ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 ψ (x + s • z)) := by
  have hz_coord : ∀ j : Fin 3, |z j| ≤ 1 := fun j =>
    le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z j) hz
  have hfM_cont : Continuous (connNorm3 g0 k0) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
      continuous_finsetSum _ fun s _ => (hM_cont j r s).abs
  have hg_cont : Continuous (covNorm3 g0 k0 ψ) := by
    refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
      Continuous.abs ?_
    unfold senWittenCov3 pderivSpinor3
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    exact (contDiff_pderiv3 (n := 0) j (hψ r)).continuous.add
      (continuous_finsetSum _ fun s _ => (hM_cont j r s).mul (hψ s).continuous)
  let γ : ℝ → Vec3 := fun τ => x + (T - τ) • z
  have hγ_deriv : ∀ τ : ℝ, HasDerivAt γ (-z) τ := fun τ => by
    have h1 : HasDerivAt (fun t : ℝ => T - t) (-1 : ℝ) τ := by
      convert (hasDerivAt_const τ T).sub (hasDerivAt_id' τ) using 1
      norm_num
    have h2 : HasDerivAt (fun t : ℝ => (T - t) • z) (-z) τ := by
      convert h1.smul_const z using 1
      simp
    exact h2.const_add x
  have hγ_cont : Continuous γ :=
    continuous_const.add ((continuous_const.sub continuous_id).smul continuous_const)
  let u : Fin 8 → ℝ → ℝ := fun r τ => ψ (γ τ) r
  let u' : Fin 8 → ℝ → ℝ := fun r τ =>
    -∑ j : Fin 3, z j * pderiv3 j (fun y => ψ y r) (γ τ)
  have hu_deriv : ∀ (r : Fin 8) (τ : ℝ), HasDerivAt (u r) (u' r τ) τ := fun r τ => by
    have hdiff : DifferentiableAt ℝ (fun y => ψ y r) (γ τ) :=
      (hψ r).differentiable one_ne_zero (γ τ)
    have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt τ (hγ_deriv τ)
    have heq : fderiv ℝ (fun y => ψ y r) (γ τ) (-z) = u' r τ := by
      rw [map_neg, fderiv_apply_eq_sum_pderiv3 z]
    rwa [heq] at hcomp
  have hu'_bd : ∀ (r : Fin 8) (τ : ℝ),
      |u' r τ| ≤
        (∑ j : Fin 3, |senWittenCov3 g0 k0 ψ (γ τ) j r|) +
        ∑ j : Fin 3, ∑ s : Fin 8, |senWittenConnMat3 g0 k0 (γ τ) j r s| * |u s τ| := by
    intro r τ
    dsimp only [u', u]
    rw [abs_neg]
    have hstep1 : |∑ j : Fin 3, z j * pderiv3 j (fun y => ψ y r) (γ τ)| ≤
        ∑ j : Fin 3, |pderiv3 j (fun y => ψ y r) (γ τ)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hz_coord j)
    refine le_trans hstep1 ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have hcov_eq : pderiv3 j (fun y => ψ y r) (γ τ) =
        senWittenCov3 g0 k0 ψ (γ τ) j r -
        ∑ s : Fin 8, senWittenConnMat3 g0 k0 (γ τ) j r s * ψ (γ τ) s := by
      unfold senWittenCov3 pderivSpinor3
      simp [Matrix.mulVec, dotProduct]
    rw [hcov_eq]
    refine le_trans (abs_sub _ _) (add_le_add (le_refl _) ?_)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul]
  let kfn : ℝ → ℝ := fun τ => connNorm3 g0 k0 (γ τ)
  let gfn : ℝ → ℝ := fun τ => covNorm3 g0 k0 ψ (γ τ)
  have hk_cont : Continuous kfn := hfM_cont.comp hγ_cont
  have hgfn_cont : Continuous gfn := hg_cont.comp hγ_cont
  have hk_nn : ∀ τ : ℝ, 0 ≤ kfn τ := fun τ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hg_nn : ∀ τ : ℝ, 0 ≤ gfn τ := fun τ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  let A : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, kfn s
  have hA_deriv : ∀ τ : ℝ, HasDerivAt A (kfn τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right
      (hk_cont.intervalIntegrable 0 τ)
      (hk_cont.stronglyMeasurableAtFilter volume (nhds τ))
      hk_cont.continuousAt
  let G : ℝ → ℝ := fun τ => ∫ s in (0 : ℝ)..τ, gfn s
  have hG_deriv : ∀ τ : ℝ, HasDerivAt G (gfn τ) τ := fun τ =>
    intervalIntegral.integral_hasDerivAt_right
      (hgfn_cont.intervalIntegrable 0 τ)
      (hgfn_cont.stronglyMeasurableAtFilter volume (nhds τ))
      hgfn_cont.continuousAt
  -- Prove the bound with regularized `δ > 0`, then eliminate `δ`
  have h_delta : ∀ {δ : ℝ}, 0 < δ →
      |ψ x r0| ≤
        Real.exp (A T) * ((δ + ∑ r : Fin 8, |ψ (x + T • z) r|) + G T) := by
    intro δ hδ
    let Ssq : ℝ → ℝ := fun τ => δ ^ 2 + ∑ r : Fin 8, (u r τ) ^ 2
    have hSsq_pos : ∀ τ : ℝ, 0 < Ssq τ := fun τ =>
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let E : ℝ → ℝ := fun τ => Real.sqrt (Ssq τ)
    have hE_pos : ∀ τ : ℝ, 0 < E τ := fun τ => Real.sqrt_pos.mpr (hSsq_pos τ)
    have hu_le_E : ∀ (r : Fin 8) (τ : ℝ), |u r τ| ≤ E τ := fun r τ => by
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have h1 : (u r τ) ^ 2 ≤ ∑ q : Fin 8, (u q τ) ^ 2 :=
        Finset.single_le_sum (f := fun q : Fin 8 => (u q τ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
      dsimp [Ssq]; linarith [sq_pos_of_pos hδ]
    let E' : ℝ → ℝ := fun τ => (∑ r : Fin 8, u r τ * u' r τ) / E τ
    have hE_deriv : ∀ τ : ℝ, HasDerivAt E (E' τ) τ := fun τ => by
      have hsum : HasDerivAt (fun t : ℝ => ∑ r : Fin 8, (u r t) ^ 2)
          (∑ r : Fin 8, 2 * u r τ * u' r τ) τ := by
        have h1 := HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => (hu_deriv r τ).pow 2
        convert h1 using 1
        refine Finset.sum_congr rfl fun r _ => ?_
        ring
      have hS_d : HasDerivAt Ssq (∑ r : Fin 8, 2 * u r τ * u' r τ) τ := by
        convert (hasDerivAt_const τ (δ ^ 2)).add hsum using 1
        ring
      have hsq := hS_d.sqrt (ne_of_gt (hSsq_pos τ))
      have heq : (∑ r : Fin 8, 2 * u r τ * u' r τ) / (2 * Real.sqrt (Ssq τ)) = E' τ := by
        dsimp [E', E]
        have h2 : (∑ r : Fin 8, 2 * u r τ * u' r τ) = 2 * ∑ r : Fin 8, u r τ * u' r τ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
        rw [h2]
        field_simp [ne_of_gt (hE_pos τ)]
      rwa [heq] at hsq
    have hE'_bd : ∀ τ : ℝ, E' τ - kfn τ * E τ ≤ gfn τ := fun τ => by
      have hnum : (∑ r : Fin 8, u r τ * u' r τ) ≤ E τ * ∑ r : Fin 8, |u' r τ| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        calc u r τ * u' r τ ≤ |u r τ * u' r τ| := le_abs_self _
          _ = |u r τ| * |u' r τ| := abs_mul _ _
          _ ≤ E τ * |u' r τ| := mul_le_mul_of_nonneg_right (hu_le_E r τ) (abs_nonneg _)
      have hdiv : E' τ ≤ ∑ r : Fin 8, |u' r τ| := by
        dsimp [E']
        rw [div_le_iff₀ (hE_pos τ), mul_comm]
        exact hnum
      have hsum_u' : (∑ r : Fin 8, |u' r τ|) ≤ gfn τ + kfn τ * E τ := by
        calc (∑ r : Fin 8, |u' r τ|)
            ≤ ∑ r : Fin 8,
                ((∑ j : Fin 3, |senWittenCov3 g0 k0 ψ (γ τ) j r|) +
                 ∑ j : Fin 3, ∑ s : Fin 8, |senWittenConnMat3 g0 k0 (γ τ) j r s| * |u s τ|) :=
              Finset.sum_le_sum fun r _ => hu'_bd r τ
          _ = (∑ r : Fin 8, ∑ j : Fin 3, |senWittenCov3 g0 k0 ψ (γ τ) j r|) +
              ∑ r : Fin 8, ∑ j : Fin 3, ∑ s : Fin 8,
                |senWittenConnMat3 g0 k0 (γ τ) j r s| * |u s τ| := Finset.sum_add_distrib
          _ ≤ gfn τ + kfn τ * E τ := by
              refine add_le_add ?_ ?_
              · dsimp [gfn, covNorm3]; rw [Finset.sum_comm]
              · dsimp [kfn, connNorm3]
                rw [Finset.sum_comm]
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun j _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_le_sum fun r _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun s _ =>
                  mul_le_mul_of_nonneg_left (hu_le_E s τ) (abs_nonneg _)
      linarith
    let Φ : ℝ → ℝ := fun τ => Real.exp (-A τ) * E τ - G τ
    let Φ' : ℝ → ℝ := fun τ => Real.exp (-A τ) * (E' τ - kfn τ * E τ) - gfn τ
    have hΦ_deriv : ∀ τ : ℝ, HasDerivAt Φ (Φ' τ) τ := fun τ => by
      have hexp : HasDerivAt (fun t => Real.exp (-A t)) (Real.exp (-A τ) * (-kfn τ)) τ :=
        (hA_deriv τ).neg.exp
      have hprod := hexp.mul (hE_deriv τ)
      have hsub := hprod.sub (hG_deriv τ)
      convert hsub using 1
      dsimp [Φ']
      ring
    have hΦ_cont : Continuous Φ :=
      continuous_iff_continuousAt.mpr fun τ => (hΦ_deriv τ).continuousAt
    have hΦ'_nonpos : ∀ τ ∈ Set.Icc (0 : ℝ) T, Φ' τ ≤ 0 := fun τ hτ => by
      have hA_nn : 0 ≤ A τ :=
        intervalIntegral.integral_nonneg hτ.1 fun s _ => hk_nn s
      have hexp_le1 : Real.exp (-A τ) ≤ 1 := by
        simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hA_nn)
      have h1 : Real.exp (-A τ) * (E' τ - kfn τ * E τ) ≤ Real.exp (-A τ) * gfn τ :=
        mul_le_mul_of_nonneg_left (hE'_bd τ) (le_of_lt (Real.exp_pos _))
      have h2 : Real.exp (-A τ) * gfn τ ≤ 1 * gfn τ :=
        mul_le_mul_of_nonneg_right hexp_le1 (hg_nn τ)
      dsimp [Φ']
      linarith
    have hanti : AntitoneOn Φ (Set.Icc (0 : ℝ) T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hΦ_cont.continuousOn
        (fun τ _ => (hΦ_deriv τ).hasDerivWithinAt)
        (fun τ hτ => hΦ'_nonpos τ (interior_subset hτ))
    have hΦ_le : Φ T ≤ Φ 0 :=
      hanti ⟨le_refl 0, hT⟩ ⟨hT, le_refl T⟩ hT
    have hΦ0 : Φ 0 = E 0 := by
      dsimp [Φ, A, G]; simp
    have hE0_le : E 0 ≤ δ + ∑ r : Fin 8, |ψ (x + T • z) r| := by
      have hnn : 0 ≤ δ + ∑ r : Fin 8, |ψ (x + T • z) r| :=
        add_nonneg (le_of_lt hδ) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      rw [← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt ?_
      have hγ0 : γ 0 = x + T • z := by dsimp [γ]; simp
      dsimp [Ssq, u]
      rw [hγ0]
      have hsum_sq : (∑ r : Fin 8, (ψ (x + T • z) r) ^ 2) ≤
          (∑ r : Fin 8, |ψ (x + T • z) r|) ^ 2 := by
        have h := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
          (f := fun r : Fin 8 => |ψ (x + T • z) r|) (fun _ _ => abs_nonneg _)
        simpa [sq_abs] using h
      have hcross : 0 ≤ 2 * δ * ∑ r : Fin 8, |ψ (x + T • z) r| :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
    have hγT : γ T = x := by dsimp [γ]; simp
    have hx_le_ET : |ψ x r0| ≤ E T := by
      have h := hu_le_E r0 T
      dsimp [u] at h
      rwa [hγT] at h
    have hET_le : E T ≤ Real.exp (A T) * (E 0 + G T) := by
      have h1 : Real.exp (-A T) * E T ≤ E 0 + G T := by
        dsimp [Φ] at hΦ_le
        linarith [hΦ0]
      have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (A T)))
      have hexp_cancel : Real.exp (A T) * (Real.exp (-A T) * E T) = E T := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rwa [hexp_cancel] at hmul
    exact le_trans hx_le_ET
      (le_trans hET_le (mul_le_mul_of_nonneg_left (add_le_add hE0_le (le_refl _))
        (le_of_lt (Real.exp_pos _))))
  -- Convert `A T` and `G T` via `s = T - τ`, then take `δ → 0⁺`
  have hAT_eq : A T = ∫ s in (0 : ℝ)..T, connNorm3 g0 k0 (x + s • z) := by
    dsimp [A, kfn, γ]
    have h := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := T) (fun s => connNorm3 g0 k0 (x + s • z)) T
    simpa using h
  have hGT_eq : G T = ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 ψ (x + s • z) := by
    dsimp [G, gfn, γ]
    have h := intervalIntegral.integral_comp_sub_left
      (a := (0 : ℝ)) (b := T) (fun s => covNorm3 g0 k0 ψ (x + s • z)) T
    simpa using h
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ : ℝ := ε / Real.exp (A T)
  have hδ : 0 < δ := div_pos hε (Real.exp_pos _)
  have hbd := h_delta hδ
  have hrhs_eq :
      Real.exp (A T) * ((δ + ∑ r : Fin 8, |ψ (x + T • z) r|) + G T) =
      Real.exp (∫ s in (0 : ℝ)..T, connNorm3 g0 k0 (x + s • z)) *
        ((∑ r : Fin 8, |ψ (x + T • z) r|) +
          ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 ψ (x + s • z)) + ε := by
    have hmul_δ : Real.exp (A T) * δ = ε := by
      dsimp [δ]; exact mul_div_cancel₀ ε (ne_of_gt (Real.exp_pos _))
    rw [← hAT_eq, ← hGT_eq]
    linarith
  rwa [hrhs_eq] at hbd

/-- Change of variables `z ↦ x + s • z` (`s > 0`) on the unit ball `B₁ = ball 0 1 ⊂ ℝ³`:
`∫_{z ∈ B₁} F(x + s • z) dz = s⁻³ ∫_{y ∈ B(0, s)} F(x + y) dy`. -/
lemma setIntegral_unitBall_smul_eq {F : Vec3 → ℝ} (x : Vec3) {s : ℝ} (hs : 0 < s) :
    (∫ z in Metric.ball (0 : Vec3) 1, F (x + s • z)) =
      (s ^ 3)⁻¹ * ∫ y in Metric.ball (0 : Vec3) s, F (x + y) := by
  let G : Vec3 → ℝ := (Metric.ball (0 : Vec3) s).indicator fun y => F (x + y)
  have hG_comp :
      (fun z : Vec3 => G (s • z)) =
      (Metric.ball (0 : Vec3) 1).indicator fun z => F (x + s • z) := by
    ext z
    dsimp only [G]
    have hmem : s • z ∈ Metric.ball (0 : Vec3) s ↔ z ∈ Metric.ball (0 : Vec3) 1 := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (le_of_lt hs)]
      exact ⟨fun h => lt_of_mul_lt_mul_left (by simpa using h) (le_of_lt hs),
        fun h => by simpa using mul_lt_mul_of_pos_left h hs⟩
    by_cases hz : z ∈ Metric.ball (0 : Vec3) 1
    · rw [Set.indicator_of_mem (hmem.mpr hz), Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem (mt hmem.mp hz), Set.indicator_of_notMem hz]
  have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
  calc (∫ z in Metric.ball (0 : Vec3) 1, F (x + s • z))
      = ∫ z : Vec3, (Metric.ball (0 : Vec3) 1).indicator (fun z' => F (x + s • z')) z :=
        (integral_indicator measurableSet_ball).symm
    _ = ∫ z : Vec3, G (s • z) := by rw [hG_comp]
    _ = (s ^ Module.finrank ℝ Vec3)⁻¹ • ∫ y : Vec3, G y :=
        Measure.integral_comp_smul_of_nonneg (volume : Measure Vec3) G s (hR := le_of_lt hs)
    _ = (s ^ 3)⁻¹ * ∫ y in Metric.ball (0 : Vec3) s, F (x + y) := by
        rw [hfin3, smul_eq_mul, integral_indicator measurableSet_ball]

/-- Uniform ray-integrated `L²` connection bound: for any nonnegative continuous `F : ℝ³ → ℝ` with
`F² ∈ L¹(ℝ³)` and any `R₀ > 0`, there exists `K₀ > 0` independent of `T ≥ 1` and `x ∈ B(0, R₀)`
such that `∫_{z ∈ B₁} (∫_0^T F(x + s • z) ds) dz ≤ K₀`. -/
lemma ray_conn_integral_bound {F : Vec3 → ℝ}
    (hF_cont : Continuous F)
    (_hF_nn : ∀ y : Vec3, 0 ≤ F y)
    (hF2_int : Integrable (fun y : Vec3 => (F y) ^ 2) volume)
    {R0 : ℝ} (_hR0 : 0 < R0) :
    ∃ K0 : ℝ, 0 < K0 ∧
      ∀ x ∈ Metric.ball (0 : Vec3) R0, ∀ {T : ℝ}, 1 ≤ T →
        (∫ z in Metric.ball (0 : Vec3) 1, ∫ s in (0 : ℝ)..T, F (x + s • z)) ≤ K0 := by
  let B1 : Set Vec3 := Metric.ball (0 : Vec3) 1
  let V1 : ℝ := (volume B1).toReal
  have hV1_nn : 0 ≤ V1 := ENNReal.toReal_nonneg
  -- Bound `F` on the compact ball `closedBall 0 (R0 + 1)` covering `s ∈ [0, 1]`
  obtain ⟨M0, hM0⟩ :=
    (isCompact_closedBall (0 : Vec3) (R0 + 1)).exists_bound_of_continuousOn hF_cont.continuousOn
  let M_R0 : ℝ := max M0 0
  have hMR0_nn : 0 ≤ M_R0 := le_max_right _ _
  let K0 : ℝ := V1 * M_R0 + V1 + (∫ y : Vec3, (F y) ^ 2) + 1
  have hK0_pos : 0 < K0 := by
    have hI_nn : 0 ≤ ∫ y : Vec3, (F y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    dsimp [K0]; positivity
  refine ⟨K0, hK0_pos, fun x hx {T} h1T => ?_⟩
  have hx_norm : ‖x‖ < R0 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have h_uncurry : ∀ x' : Vec3, Continuous (Function.uncurry fun (z : Vec3) (s : ℝ) => F (x' + s • z)) :=
    fun x' => hF_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))
  have hcont_01 : Continuous (fun z : Vec3 => ∫ s in (0 : ℝ)..1, F (x + s • z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (h_uncurry x) 0 1
  have hcont_1T : Continuous (fun z : Vec3 => ∫ s in (1 : ℝ)..T, F (x + s • z)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (h_uncurry x) 1 T
  have hint_01 : IntegrableOn (fun z : Vec3 => ∫ s in (0 : ℝ)..1, F (x + s • z)) B1 volume :=
    (hcont_01.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
  have hint_1T : IntegrableOn (fun z : Vec3 => ∫ s in (1 : ℝ)..T, F (x + s • z)) B1 volume :=
    (hcont_1T.locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
  have hsplit :
      (∫ z in B1, ∫ s in (0 : ℝ)..T, F (x + s • z)) =
      (∫ z in B1, ∫ s in (0 : ℝ)..1, F (x + s • z)) +
      (∫ z in B1, ∫ s in (1 : ℝ)..T, F (x + s • z)) := by
    have hpt : ∀ z : Vec3,
        (∫ s in (0 : ℝ)..T, F (x + s • z)) =
        (∫ s in (0 : ℝ)..1, F (x + s • z)) + (∫ s in (1 : ℝ)..T, F (x + s • z)) := fun z => by
      have hcont_s : Continuous (fun s : ℝ => F (x + s • z)) :=
        hF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont_s.intervalIntegrable 0 1) (hcont_s.intervalIntegrable 1 T)).symm
    simp_rw [hpt]
    exact integral_add hint_01 hint_1T
  -- Bound the near-field integral `s ∈ [0, 1]` by `V1 * M_R0`
  have hbd_01 : (∫ z in B1, ∫ s in (0 : ℝ)..1, F (x + s • z)) ≤ V1 * M_R0 := by
    have hconst : IntegrableOn (fun _ : Vec3 => M_R0) B1 volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    calc (∫ z in B1, ∫ s in (0 : ℝ)..1, F (x + s • z))
        ≤ ∫ _z in B1, M_R0 := by
          refine setIntegral_mono_on hint_01 hconst measurableSet_ball fun z hz => ?_
          have hz_norm : ‖z‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hz
          have hcont_s : Continuous (fun s : ℝ => F (x + s • z)) :=
            hF_cont.comp (continuous_const.add (continuous_id.smul continuous_const))
          calc (∫ s in (0 : ℝ)..1, F (x + s • z))
              ≤ ∫ _s in (0 : ℝ)..1, M_R0 := by
                refine intervalIntegral.integral_mono_on zero_le_one
                  (hcont_s.intervalIntegrable 0 1) intervalIntegrable_const fun s hs => ?_
                have hmem : x + s • z ∈ Metric.closedBall (0 : Vec3) (R0 + 1) := by
                  simp only [Metric.mem_closedBall, dist_zero_right]
                  have h1 : ‖x + s • z‖ ≤ ‖x‖ + ‖s • z‖ := norm_add_le _ _
                  have h2 : ‖s • z‖ = s * ‖z‖ := by
                    rw [norm_smul, Real.norm_of_nonneg hs.1]
                  have h3 : s * ‖z‖ ≤ 1 * 1 :=
                    mul_le_mul hs.2 (le_of_lt hz_norm) (norm_nonneg z) zero_le_one
                  linarith
                exact le_trans (le_of_abs_le (hM0 (x + s • z) hmem)) (le_max_left _ _)
            _ = M_R0 := by simp
      _ = V1 * M_R0 := by simp [V1, B1, Measure.real, smul_eq_mul]
  -- Bound the far-field integral `s ∈ [1, T]` by `V1 + ∫ F²`
  have hbd_1T :
      (∫ z in B1, ∫ s in (1 : ℝ)..T, F (x + s • z)) ≤ V1 + ∫ y : Vec3, (F y) ^ 2 := by
    simp_rw [intervalIntegral.integral_of_le h1T]
    -- Swap `z ∈ B₁` and `s ∈ Ioc 1 T` via compactness of `closedBall 0 1 ×ˢ Icc 1 T`
    let μz : Measure Vec3 := volume.restrict B1
    let μs : Measure ℝ := volume.restrict (Set.Ioc (1 : ℝ) T)
    obtain ⟨M_far, hM_far⟩ :=
      ((isCompact_closedBall (0 : Vec3) 1).prod (isCompact_Icc (a := (1 : ℝ)) (b := T))).exists_bound_of_continuousOn
        (h_uncurry x).continuousOn
    have hprod_int : Integrable (fun p : Vec3 × ℝ => F (x + p.2 • p.1)) (μz.prod μs) := by
      dsimp only [μz, μs]
      rw [Measure.prod_restrict]
      have : IsFiniteMeasure ((volume : Measure (Vec3 × ℝ)).restrict (B1 ×ˢ Set.Ioc (1 : ℝ) T)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top
      refine (integrable_const (max M_far 0)).mono'
        (h_uncurry x).aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_Ioc) fun p hp =>
        le_trans (hM_far p ⟨Metric.ball_subset_closedBall hp.1, Set.Ioc_subset_Icc_self hp.2⟩)
          (le_max_left _ _)
    rw [MeasureTheory.integral_integral_swap hprod_int]
    -- Pointwise bound in `s ∈ Ioc 1 T`
    let C_F : ℝ := (V1 + ∫ y : Vec3, (F y) ^ 2) / 2
    have hCF_nn : 0 ≤ C_F := by
      have hI_nn : 0 ≤ ∫ y : Vec3, (F y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      dsimp [C_F]; positivity
    have hs_slice_le : ∀ s ∈ Set.Ioc (1 : ℝ) T,
        (∫ z in B1, F (x + s • z)) ≤ C_F * (1 / (Real.sqrt s) ^ 3) := by
      intro s hs
      have hs_pos : 0 < s := lt_trans zero_lt_one hs.1
      rw [setIntegral_unitBall_smul_eq x hs_pos]
      let σ : ℝ := Real.sqrt s
      have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hs_pos
      have hσ2 : σ ^ 2 = s := Real.sq_sqrt (le_of_lt hs_pos)
      have hσ6 : σ ^ 6 = s ^ 3 := by
        calc σ ^ 6 = (σ ^ 2) ^ 3 := by ring
          _ = s ^ 3 := by rw [hσ2]
      let q : ℝ := Real.sqrt (σ ^ 3)
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (pow_pos hσ_pos 3)
      have hq2 : q ^ 2 = σ ^ 3 := Real.sq_sqrt (by positivity)
      have hpw_y : ∀ y : Vec3,
          F (x + y) ≤ 1 / (2 * σ ^ 3) + (σ ^ 3 / 2) * (F (x + y)) ^ 2 := fun y => by
        have hsq : 0 ≤ (1 / q - q * F (x + y)) ^ 2 := sq_nonneg _
        have hexp : (1 / q - q * F (x + y)) ^ 2 =
            1 / q ^ 2 - 2 * F (x + y) + q ^ 2 * (F (x + y)) ^ 2 := by
          field_simp [ne_of_gt hq_pos]; ring
        rw [hexp, hq2] at hsq
        have hd : 1 / (2 * σ ^ 3) = (1 / σ ^ 3) / 2 := by ring
        linarith
      have hF_Bs : IntegrableOn (fun y : Vec3 => F (x + y)) (Metric.ball (0 : Vec3) s) volume :=
        (((hF_cont.comp (continuous_const.add continuous_id)).locallyIntegrable).integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) s)).mono_set Metric.ball_subset_closedBall
      have hF2_trans : Integrable (fun y : Vec3 => (F (x + y)) ^ 2) volume :=
        hF2_int.comp_add_left x
      have hconst_Bs : IntegrableOn (fun _ : Vec3 => 1 / (2 * σ ^ 3))
          (Metric.ball (0 : Vec3) s) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hvol_Bs : (volume (Metric.ball (0 : Vec3) s)).toReal = s ^ 3 * V1 := by
        have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
        rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (le_of_lt hs_pos), hfin3,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hint_Bs :
          (∫ y in Metric.ball (0 : Vec3) s, F (x + y)) ≤
            (1 / (2 * σ ^ 3)) * (s ^ 3 * V1) + (σ ^ 3 / 2) * ∫ y : Vec3, (F y) ^ 2 := by
        calc (∫ y in Metric.ball (0 : Vec3) s, F (x + y))
            ≤ ∫ y in Metric.ball (0 : Vec3) s,
                (1 / (2 * σ ^ 3) + (σ ^ 3 / 2) * (F (x + y)) ^ 2) :=
              setIntegral_mono hF_Bs (hconst_Bs.add (hF2_trans.const_mul _).integrableOn) hpw_y
          _ = (1 / (2 * σ ^ 3)) * (s ^ 3 * V1) +
              (σ ^ 3 / 2) * ∫ y in Metric.ball (0 : Vec3) s, (F (x + y)) ^ 2 := by
              rw [integral_add hconst_Bs (hF2_trans.const_mul _).integrableOn,
                setIntegral_const, smul_eq_mul, mul_comm _ (1 / (2 * σ ^ 3)),
                Measure.real_def, hvol_Bs, integral_const_mul]
          _ ≤ (1 / (2 * σ ^ 3)) * (s ^ 3 * V1) +
              (σ ^ 3 / 2) * ∫ y : Vec3, (F y) ^ 2 := by
              refine add_le_add (le_refl _)
                (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ σ ^ 3 / 2))
              calc (∫ y in Metric.ball (0 : Vec3) s, (F (x + y)) ^ 2)
                  ≤ ∫ y : Vec3, (F (x + y)) ^ 2 :=
                    setIntegral_le_integral hF2_trans (Eventually.of_forall fun _ => sq_nonneg _)
                _ = ∫ y : Vec3, (F y) ^ 2 :=
                    integral_add_left_eq_self (fun y : Vec3 => (F y) ^ 2) x
      calc (s ^ 3)⁻¹ * ∫ y in Metric.ball (0 : Vec3) s, F (x + y)
          ≤ (s ^ 3)⁻¹ * ((1 / (2 * σ ^ 3)) * (s ^ 3 * V1) +
              (σ ^ 3 / 2) * ∫ y : Vec3, (F y) ^ 2) :=
            mul_le_mul_of_nonneg_left hint_Bs (by positivity)
        _ = C_F * (1 / σ ^ 3) := by
            rw [← hσ6]
            dsimp [C_F]
            field_simp [ne_of_gt hσ_pos]
    have hlhs_int : IntegrableOn (fun s : ℝ => ∫ z in B1, F (x + s • z))
        (Set.Ioc (1 : ℝ) T) volume :=
      hprod_int.integral_prod_right
    have hrhs_cont : ContinuousOn (fun s : ℝ => C_F * (1 / (Real.sqrt s) ^ 3))
        (Set.Icc (1 : ℝ) T) := by
      refine continuousOn_const.mul (continuousOn_const.div ?_ ?_)
      · exact (Real.continuous_sqrt.continuousOn).pow 3
      · intro s hs; exact pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hs.1)))
    have hrhs_int : IntegrableOn (fun s : ℝ => C_F * (1 / (Real.sqrt s) ^ 3))
        (Set.Ioc (1 : ℝ) T) volume :=
      (hrhs_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hftc : (∫ s in (1 : ℝ)..T, (1 / (Real.sqrt s) ^ 3)) ≤ 2 := by
      have hderiv : ∀ s ∈ Set.uIcc (1 : ℝ) T,
          HasDerivAt (fun t : ℝ => -2 * (Real.sqrt t)⁻¹) (1 / (Real.sqrt s) ^ 3) s := by
        intro s hs
        rw [Set.uIcc_of_le h1T] at hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs.1
        have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
        have hd := ((Real.hasDerivAt_sqrt (ne_of_gt hs_pos)).inv (ne_of_gt hsq_pos)).const_mul (-2)
        convert hd using 1
        field_simp [ne_of_gt hsq_pos]
      have hint_iv : IntervalIntegrable (fun s : ℝ => 1 / (Real.sqrt s) ^ 3) volume 1 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1T]
        have hc : ContinuousOn (fun s : ℝ => 1 / (Real.sqrt s) ^ 3) (Set.Icc (1 : ℝ) T) := by
          refine continuousOn_const.div ((Real.continuous_sqrt.continuousOn).pow 3) ?_
          intro s hs; exact pow_ne_zero 3 (ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hs.1)))
        exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv, Real.sqrt_one, inv_one]
      have hnn_T : 0 ≤ 2 * (Real.sqrt T)⁻¹ := by positivity
      linarith
    calc (∫ s in Set.Ioc (1 : ℝ) T, ∫ z in B1, F (x + s • z))
        ≤ ∫ s in Set.Ioc (1 : ℝ) T, C_F * (1 / (Real.sqrt s) ^ 3) :=
          setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc hs_slice_le
      _ = C_F * ∫ s in (1 : ℝ)..T, (1 / (Real.sqrt s) ^ 3) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le h1T]
      _ ≤ C_F * 2 := mul_le_mul_of_nonneg_left hftc hCF_nn
      _ = V1 + ∫ y : Vec3, (F y) ^ 2 := by dsimp [C_F]; ring
  dsimp [K0]
  linarith

lemma abs_le_inv_add_mul_sq (a : ℝ) {m : ℝ} (hm : 0 < m) :
    |a| ≤ 1 / m + m * a ^ 2 := by
  have hsq : 0 ≤ (1 - m * |a|) ^ 2 := sq_nonneg _
  have hexp : (1 - m * |a|) ^ 2 = 1 - 2 * m * |a| + m ^ 2 * a ^ 2 := by
    rw [sub_sq, mul_pow, sq_abs]; ring
  rw [hexp] at hsq
  have hdiv : 2 * m * |a| ≤ 1 + m ^ 2 * a ^ 2 := by linarith
  have hpos2 : 0 < 2 * m := by positivity
  have h1 : |a| ≤ (1 + m ^ 2 * a ^ 2) / (2 * m) := by
    rw [le_div_iff₀ hpos2]; linarith
  have h2 : (1 + m ^ 2 * a ^ 2) / (2 * m) ≤ 1 / m + m * a ^ 2 := by
    have heq : (1 / m + m * a ^ 2) - (1 + m ^ 2 * a ^ 2) / (2 * m) =
        1 / (2 * m) + (m / 2) * a ^ 2 := by
      field_simp [ne_of_gt hm]; ring
    have hnn : 0 ≤ 1 / (2 * m) + (m / 2) * a ^ 2 := by positivity
    linarith
  exact le_trans h1 h2

lemma abs_le_inv_add_pow5_mul_pow6 (a : ℝ) {m : ℝ} (hm : 0 < m) :
    |a| ≤ 1 / m + m ^ 5 * a ^ 6 := by
  have hnn6 : 0 ≤ m ^ 5 * a ^ 6 := mul_nonneg (pow_nonneg (le_of_lt hm) 5) (by positivity)
  by_cases hle : |a| ≤ 1 / m
  · linarith
  · have hgt : 1 / m < |a| := lt_of_not_ge hle
    have hma : 1 < m * |a| := by
      have := mul_lt_mul_of_pos_left hgt hm
      rwa [mul_one_div_cancel (ne_of_gt hm)] at this
    have hpow5 : 1 ≤ (m * |a|) ^ 5 :=
      one_le_pow₀ (le_of_lt hma)
    have hge : |a| ≤ |a| * (m * |a|) ^ 5 :=
      le_mul_of_one_le_right (abs_nonneg a) hpow5
    have heq : |a| * (m * |a|) ^ 5 = m ^ 5 * a ^ 6 := by
      have habs2 : |a| ^ 2 = a ^ 2 := sq_abs a
      calc |a| * (m * |a|) ^ 5 = m ^ 5 * (|a| ^ 2) ^ 3 := by ring
        _ = m ^ 5 * a ^ 6 := by rw [habs2]; ring
    rw [heq] at hge
    have hinv_nn : 0 ≤ 1 / m := by positivity
    linarith

private lemma continuous_ray3 (x : Vec3) (T : ℝ) :
    Continuous (fun z : Vec3 => x + T • z) :=
  continuous_const.add (continuous_id.const_smul T)

private lemma continuous_ray_pair3 (T : ℝ) :
    Continuous (fun p : Vec3 × Vec3 => p.1 + T • p.2) :=
  continuous_fst.add (continuous_snd.const_smul T)

/-- **Global Weak Kernel Vanishing (`ker_weak(𝒟̂) ∩ (L² ∪ L⁶) = {0}`)**:
For any `C³ × C²` 3D Einstein vacuum initial data set `(g₀, k₀)` on `ℝ³` satisfying
`g₀ - I₃ ∈ C⁰₀(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`, every distributional `L²_loc` solution `w`
of `𝒟̂ w = 0` belonging globally either to `L²(ℝ³; ℝ⁸)` or to `L⁶(ℝ³; ℝ⁸)` vanishes a.e. on `ℝ³`. -/
theorem weakSenWittenDiracZero_eq_zero_ae
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {w : SpinorField3}
    (hw : IsWeakSenWittenDiracZero3 g0 k0 w)
    (hw_global :
      (∀ r : Fin 8, MemLp (fun x => w x r) 2 (volume : Measure Vec3)) ∨
      (∀ r : Fin 8, MemLp (fun x => w x r) 6 (volume : Measure Vec3))) :
    ∀ r : Fin 8, (fun x => w x r) =ᵐ[volume] 0 := by
  obtain ⟨hcd_M, hLp_M⟩ :=
    senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hvac.riemannian hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3
  have hM_cont : ∀ (j : Fin 3) (r s : Fin 8),
      Continuous (fun y => senWittenConnMat3 g0 k0 y j r s) :=
    fun j r s => (hcd_M j r s).continuous
  have hfM_cont : Continuous (connNorm3 g0 k0) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
      continuous_finsetSum _ fun s _ => (hM_cont j r s).abs
  have hfM_nn : ∀ y : Vec3, 0 ≤ connNorm3 g0 k0 y := fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfM2_int : Integrable (fun y : Vec3 => (connNorm3 g0 k0 y) ^ 2) volume := by
    let ιM : Type := Fin 3 × Fin 8 × Fin 8
    have hsum_int : Integrable
        (fun y : Vec3 => (192 : ℝ) * ∑ idx : ιM,
          (senWittenConnMat3 g0 k0 y idx.1 idx.2.1 idx.2.2) ^ 2) volume :=
      (integrable_finsetSum Finset.univ fun idx _ =>
        (hLp_M idx.1 idx.2.1 idx.2.2).1.integrable_sq).const_mul 192
    refine hsum_int.mono' ((continuous_pow 2).comp hfM_cont).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have heq : connNorm3 g0 k0 y =
        ∑ idx : ιM, (1 : ℝ) * |senWittenConnMat3 g0 k0 y idx.1 idx.2.1 idx.2.2| := by
      simp [connNorm3, ιM, Fintype.sum_prod_type]
    rw [heq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ιM)
      (fun _ => (1 : ℝ)) (fun idx => |senWittenConnMat3 g0 k0 y idx.1 idx.2.1 idx.2.2|)
    simpa [ιM, sq_abs] using hcs
  -- Borel measurable representatives `w_mk r =ᵐ w · r`
  let w_mk : Fin 8 → Vec3 → ℝ := fun r => (hw.1 r).aestronglyMeasurable.mk (fun y => w y r)
  have hw_mk_meas : ∀ r : Fin 8, Measurable (w_mk r) := fun r =>
    ((hw.1 r).aestronglyMeasurable.stronglyMeasurable_mk).measurable
  have hw_mk_ae : ∀ r : Fin 8, (fun y => w y r) =ᵐ[volume] w_mk r := fun r =>
    (hw.1 r).aestronglyMeasurable.ae_eq_mk
  -- Uniform global energy bound `I_glob` for `w_mk` at integer scale `m ≥ 1` (`T = m²`)
  have h_distal_bound :
      ∃ I_glob : ℝ, 0 ≤ I_glob ∧
        ∀ (r : Fin 8) (x : Vec3) {m : ℕ}, 1 ≤ m →
          (((m : ℝ) ^ 2) ^ 3)⁻¹ *
            (∫ y in Metric.ball (0 : Vec3) ((m : ℝ) ^ 2), |w_mk r (x + y)|) ≤
            ((volume (Metric.ball (0 : Vec3) 1)).toReal + I_glob) / (m : ℝ) := by
    let V1 : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
    rcases hw_global with hw2 | hw6
    · have hw2_int : ∀ r : Fin 8, Integrable (fun y : Vec3 => (w_mk r y) ^ 2) volume := fun r =>
        (hw2 r).integrable_sq.congr
          ((hw_mk_ae r).mono fun y hy => by dsimp only at hy ⊢; rw [hy])
      let I_glob : ℝ := ∑ r : Fin 8, ∫ y : Vec3, (w_mk r y) ^ 2
      have hIg_nn : 0 ≤ I_glob :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
      refine ⟨I_glob, hIg_nn, fun r x {m} hm => ?_⟩
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      let T : ℝ := (m : ℝ) ^ 2
      have hT_pos : 0 < T := sq_pos_of_pos hm_pos
      have hvol_BT : (volume (Metric.ball (0 : Vec3) T)).toReal = T ^ 3 * V1 := by
        have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
        rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (le_of_lt hT_pos), hfin3,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hw_trans2 : Integrable (fun y : Vec3 => (w_mk r (x + y)) ^ 2) volume :=
        (hw2_int r).comp_add_left x
      have hconst_BT : IntegrableOn (fun _ : Vec3 => 1 / (m : ℝ))
          (Metric.ball (0 : Vec3) T) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hrhs_BT : IntegrableOn
          (fun y : Vec3 => 1 / (m : ℝ) + (m : ℝ) * (w_mk r (x + y)) ^ 2)
          (Metric.ball (0 : Vec3) T) volume :=
        hconst_BT.add (hw_trans2.const_mul (m : ℝ)).integrableOn
      have hlhs_BT : IntegrableOn (fun y : Vec3 => |w_mk r (x + y)|)
          (Metric.ball (0 : Vec3) T) volume := by
        refine hrhs_BT.mono'
          ((continuous_abs.measurable.comp ((hw_mk_meas r).comp
            (measurable_const.add measurable_id))).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_le_inv_add_mul_sq (w_mk r (x + y)) hm_pos
      have hint_BT :
          (∫ y in Metric.ball (0 : Vec3) T, |w_mk r (x + y)|) ≤
            (1 / (m : ℝ)) * (T ^ 3 * V1) + (m : ℝ) * I_glob := by
        calc (∫ y in Metric.ball (0 : Vec3) T, |w_mk r (x + y)|)
            ≤ ∫ y in Metric.ball (0 : Vec3) T,
                (1 / (m : ℝ) + (m : ℝ) * (w_mk r (x + y)) ^ 2) :=
              setIntegral_mono hlhs_BT hrhs_BT fun y =>
                abs_le_inv_add_mul_sq (w_mk r (x + y)) hm_pos
          _ = (1 / (m : ℝ)) * (T ^ 3 * V1) +
              (m : ℝ) * ∫ y in Metric.ball (0 : Vec3) T, (w_mk r (x + y)) ^ 2 := by
              rw [integral_add hconst_BT (hw_trans2.const_mul (m : ℝ)).integrableOn,
                setIntegral_const, smul_eq_mul, mul_comm _ (1 / (m : ℝ)),
                Measure.real_def, hvol_BT, integral_const_mul]
          _ ≤ (1 / (m : ℝ)) * (T ^ 3 * V1) + (m : ℝ) * I_glob := by
              refine add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (le_of_lt hm_pos))
              calc (∫ y in Metric.ball (0 : Vec3) T, (w_mk r (x + y)) ^ 2)
                  ≤ ∫ y : Vec3, (w_mk r (x + y)) ^ 2 :=
                    setIntegral_le_integral hw_trans2 (Eventually.of_forall fun _ => sq_nonneg _)
                _ = ∫ y : Vec3, (w_mk r y) ^ 2 :=
                    integral_add_left_eq_self (fun y : Vec3 => (w_mk r y) ^ 2) x
                _ ≤ I_glob :=
                    Finset.single_le_sum (f := fun q : Fin 8 => ∫ y : Vec3, (w_mk q y) ^ 2)
                      (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ r)
      calc (T ^ 3)⁻¹ * (∫ y in Metric.ball (0 : Vec3) T, |w_mk r (x + y)|)
          ≤ (T ^ 3)⁻¹ * ((1 / (m : ℝ)) * (T ^ 3 * V1) + (m : ℝ) * I_glob) :=
            mul_le_mul_of_nonneg_left hint_BT (by positivity)
        _ = V1 / (m : ℝ) + I_glob / (m : ℝ) ^ 5 := by
            dsimp [T]; field_simp [ne_of_gt hm_pos]
        _ ≤ V1 / (m : ℝ) + I_glob / (m : ℝ) := by
            refine add_le_add (le_refl _) ?_
            have hm5 : (m : ℝ) ≤ (m : ℝ) ^ 5 := le_self_pow₀ hm_ge1 (by norm_num)
            exact div_le_div_of_nonneg_left hIg_nn hm_pos hm5
        _ = (V1 + I_glob) / (m : ℝ) := by ring
    · have hw6_int : ∀ r : Fin 8, Integrable (fun y : Vec3 => (w_mk r y) ^ 6) volume := fun r => by
        have h := (hw6 r).integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
        refine h.congr ((hw_mk_ae r).mono fun y hy => ?_)
        dsimp only at hy ⊢
        rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, hy]
        have habs2 : |w_mk r y| ^ 2 = (w_mk r y) ^ 2 := sq_abs _
        calc |w_mk r y| ^ 6 = (|w_mk r y| ^ 2) ^ 3 := by ring
          _ = (w_mk r y) ^ 6 := by rw [habs2]; ring
      let I_glob : ℝ := ∑ r : Fin 8, ∫ y : Vec3, (w_mk r y) ^ 6
      have hIg_nn : 0 ≤ I_glob :=
        Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => by positivity
      refine ⟨I_glob, hIg_nn, fun r x {m} hm => ?_⟩
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
      let T : ℝ := (m : ℝ) ^ 2
      have hT_pos : 0 < T := sq_pos_of_pos hm_pos
      have hvol_BT : (volume (Metric.ball (0 : Vec3) T)).toReal = T ^ 3 * V1 := by
        have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
        rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (le_of_lt hT_pos), hfin3,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hw_trans6 : Integrable (fun y : Vec3 => (w_mk r (x + y)) ^ 6) volume :=
        (hw6_int r).comp_add_left x
      have hconst_BT : IntegrableOn (fun _ : Vec3 => 1 / (m : ℝ))
          (Metric.ball (0 : Vec3) T) volume :=
        integrableOn_const (hs := measure_ball_lt_top.ne)
      have hrhs_BT : IntegrableOn
          (fun y : Vec3 => 1 / (m : ℝ) + (m : ℝ) ^ 5 * (w_mk r (x + y)) ^ 6)
          (Metric.ball (0 : Vec3) T) volume :=
        hconst_BT.add (hw_trans6.const_mul ((m : ℝ) ^ 5)).integrableOn
      have hlhs_BT : IntegrableOn (fun y : Vec3 => |w_mk r (x + y)|)
          (Metric.ball (0 : Vec3) T) volume := by
        refine hrhs_BT.mono'
          ((continuous_abs.measurable.comp ((hw_mk_meas r).comp
            (measurable_const.add measurable_id))).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_le_inv_add_pow5_mul_pow6 (w_mk r (x + y)) hm_pos
      have hint_BT :
          (∫ y in Metric.ball (0 : Vec3) T, |w_mk r (x + y)|) ≤
            (1 / (m : ℝ)) * (T ^ 3 * V1) + (m : ℝ) ^ 5 * I_glob := by
        calc (∫ y in Metric.ball (0 : Vec3) T, |w_mk r (x + y)|)
            ≤ ∫ y in Metric.ball (0 : Vec3) T,
                (1 / (m : ℝ) + (m : ℝ) ^ 5 * (w_mk r (x + y)) ^ 6) :=
              setIntegral_mono hlhs_BT hrhs_BT fun y =>
                abs_le_inv_add_pow5_mul_pow6 (w_mk r (x + y)) hm_pos
          _ = (1 / (m : ℝ)) * (T ^ 3 * V1) +
              (m : ℝ) ^ 5 * ∫ y in Metric.ball (0 : Vec3) T, (w_mk r (x + y)) ^ 6 := by
              rw [integral_add hconst_BT (hw_trans6.const_mul ((m : ℝ) ^ 5)).integrableOn,
                setIntegral_const, smul_eq_mul, mul_comm _ (1 / (m : ℝ)),
                Measure.real_def, hvol_BT, integral_const_mul]
          _ ≤ (1 / (m : ℝ)) * (T ^ 3 * V1) + (m : ℝ) ^ 5 * I_glob := by
              refine add_le_add (le_refl _)
                (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hm_pos) 5))
              calc (∫ y in Metric.ball (0 : Vec3) T, (w_mk r (x + y)) ^ 6)
                  ≤ ∫ y : Vec3, (w_mk r (x + y)) ^ 6 :=
                    setIntegral_le_integral hw_trans6 (Eventually.of_forall fun _ => by positivity)
                _ = ∫ y : Vec3, (w_mk r y) ^ 6 :=
                    integral_add_left_eq_self (fun y : Vec3 => (w_mk r y) ^ 6) x
                _ ≤ I_glob :=
                    Finset.single_le_sum (f := fun q : Fin 8 => ∫ y : Vec3, (w_mk q y) ^ 6)
                      (fun _ _ => integral_nonneg fun _ => by positivity) (Finset.mem_univ r)
      calc (T ^ 3)⁻¹ * (∫ y in Metric.ball (0 : Vec3) T, |w_mk r (x + y)|)
          ≤ (T ^ 3)⁻¹ * ((1 / (m : ℝ)) * (T ^ 3 * V1) + (m : ℝ) ^ 5 * I_glob) :=
            mul_le_mul_of_nonneg_left hint_BT (by positivity)
        _ = (V1 + I_glob) / (m : ℝ) := by
            dsimp [T]; field_simp [ne_of_gt hm_pos]
  obtain ⟨I_glob, hIg_nn, hdistal⟩ := h_distal_bound
  let B1 : Set Vec3 := Metric.ball (0 : Vec3) 1
  let V1 : ℝ := (volume B1).toReal
  have hV1_pos : 0 < V1 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Vec3) zero_lt_one).ne'
      measure_ball_lt_top.ne
  -- Show `∫_{B(0, n + 1)} |w x r0| = 0` for every `n : ℕ` and `r0 : Fin 8`
  have hball_zero : ∀ (r0 : Fin 8) (n : ℕ),
      (∫ x in Metric.ball (0 : Vec3) ((n : ℝ) + 1), |w x r0|) = 0 := by
    intro r0 n
    let R0 : ℝ := (n : ℝ) + 1
    have hR0_pos : 0 < R0 := by dsimp [R0]; positivity
    let BR0 : Set Vec3 := Metric.ball (0 : Vec3) R0
    let VR0 : ℝ := (volume BR0).toReal
    have hVR0_nn : 0 ≤ VR0 := ENNReal.toReal_nonneg
    obtain ⟨K0, hK0_pos, hray_bd⟩ := ray_conn_integral_bound hfM_cont hfM_nn hfM2_int hR0_pos
    let L_cut : ℝ := 2 * K0 / V1 + 1
    have hL_pos : 0 < L_cut := by dsimp [L_cut]; positivity
    -- Show `∫_{BR0} |w x r0| ≤ (2 * exp L_cut / V1) * VR0 * (8 * (V1 + I_glob) / m)` for all `m ≥ 1`
    have h_for_m : ∀ {m : ℕ}, 1 ≤ m →
        (∫ x in BR0, |w x r0|) ≤
          ((2 * Real.exp L_cut / V1) * VR0 * (8 * (V1 + I_glob))) / (m : ℝ) := by
      intro m hm
      have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      let T : ℝ := (m : ℝ) ^ 2
      have h1T : 1 ≤ T := by dsimp [T]; nlinarith
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one h1T
      let R_tot : ℝ := R0 + T
      have hRtot_pos : 0 < R_tot := by dsimp [R_tot]; positivity
      let BRtot : Set Vec3 := Metric.ball (0 : Vec3) R_tot
      let VRtot : ℝ := (volume BRtot).toReal
      have hVRtot_nn : 0 ≤ VRtot := ENNReal.toReal_nonneg
      -- Pass `ε → 0⁺` via `le_of_forall_pos_le_add`
      apply le_of_forall_pos_le_add
      intro η hη
      -- Step 1: Bound `∫_{BR0} |w_ε x r0|` using cone-averaged Grönwall for any `ε > 0`
      have h_eps_bound : ∀ {ε : ℝ}, 0 < ε →
          (V1 / 2) * (∫ x in BR0, |mollifySpinor3 ε w x r0|) ≤
            Real.exp L_cut *
              (VR0 * (8 * ((V1 + I_glob) / (m : ℝ))) +
               V1 * ∑ r : Fin 8,
                (∫ u in BRtot, |mollifySpinor3 ε w u r - w u r|) +
               T * V1 * ∑ j : Fin 3, ∑ r : Fin 8,
                (∫ u in BRtot, |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|)) := by
        intro ε hε
        let wε : SpinorField3 := mollifySpinor3 ε w
        have hwε_cd1 : ∀ r : Fin 8, ContDiff ℝ 1 (fun y => wε y r) := fun r =>
          (mollifySpinor3_contDiff hε hw.1 r).of_le (by simp)
        have hcov_cont : Continuous (covNorm3 g0 k0 wε) := by
          refine continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun r _ =>
            Continuous.abs ?_
          unfold senWittenCov3 pderivSpinor3
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
          exact (contDiff_pderiv3 (n := 0) j (hwε_cd1 r)).continuous.add
            (continuous_finsetSum _ fun s _ => (hM_cont j r s).mul (hwε_cd1 s).continuous)
        -- Pointwise Markov good-ray bound for each `x ∈ BR0`
        have hpw_x : ∀ x ∈ BR0,
            (V1 / 2) * |wε x r0| ≤
              Real.exp L_cut *
                ((∑ r : Fin 8, ∫ z in B1, |wε (x + T • z) r|) +
                  ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) := by
          intro x hx
          let rayF : Vec3 → ℝ := fun z => ∫ s in (0 : ℝ)..T, connNorm3 g0 k0 (x + s • z)
          have hrayF_cont : Continuous rayF :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun (z : Vec3) (s : ℝ) => connNorm3 g0 k0 (x + s • z))
              (hfM_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))) 0 T
          have hrayF_nn : ∀ z : Vec3, 0 ≤ rayF z := fun z =>
            intervalIntegral.integral_nonneg (le_of_lt hT_pos) fun s _ => hfM_nn _
          have hrayF_int : IntegrableOn rayF B1 volume :=
            (hrayF_cont.locallyIntegrable.integrableOn_isCompact
              (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
          let Gset : Set Vec3 := B1 ∩ {z : Vec3 | rayF z ≤ L_cut}
          let Bad : Set Vec3 := B1 \ Gset
          have hG_meas : MeasurableSet Gset :=
            measurableSet_ball.inter (isClosed_le hrayF_cont continuous_const).measurableSet
          have hBad_meas : MeasurableSet Bad := measurableSet_ball.diff hG_meas
          have hG_sub : Gset ⊆ B1 := Set.inter_subset_left
          have hBad_sub : Bad ⊆ B1 := Set.sdiff_subset
          have hBad_vol : (volume Bad).toReal ≤ V1 / 2 := by
            have hBad_gt : ∀ z ∈ Bad, L_cut ≤ rayF z := fun z hz => by
              have hnot : z ∉ Gset := hz.2
              have hlt : L_cut < rayF z := lt_of_not_ge fun hle => hnot ⟨hz.1, hle⟩
              exact le_of_lt hlt
            have hmul_le : L_cut * (volume Bad).toReal ≤ K0 := by
              calc L_cut * (volume Bad).toReal
                  = ∫ _z in Bad, L_cut := by
                    rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
                _ ≤ ∫ z in Bad, rayF z :=
                    setIntegral_mono_on
                      (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hBad_sub)
                        measure_ball_lt_top).ne))
                      (hrayF_int.mono_set hBad_sub) hBad_meas hBad_gt
                _ ≤ ∫ z in B1, rayF z :=
                    setIntegral_mono_set hrayF_int (Eventually.of_forall hrayF_nn)
                      (Eventually.of_forall hBad_sub)
                _ ≤ K0 := hray_bd x hx h1T
            have h2 : (2 * K0 / V1) * (volume Bad).toReal ≤ K0 := by
              have hBad_nn : 0 ≤ (volume Bad).toReal := ENNReal.toReal_nonneg
              have hle_L : (2 * K0 / V1) * (volume Bad).toReal ≤ L_cut * (volume Bad).toReal :=
                mul_le_mul_of_nonneg_right (by dsimp [L_cut]; linarith) hBad_nn
              exact le_trans hle_L hmul_le
            have hdiv : (volume Bad).toReal ≤ K0 / (2 * K0 / V1) :=
              (le_div_iff₀ (show 0 < 2 * K0 / V1 by positivity)).mpr
                (by rw [mul_comm] at h2; exact h2)
            have hrhs : K0 / (2 * K0 / V1) = V1 / 2 := by
              field_simp [ne_of_gt hK0_pos, ne_of_gt hV1_pos]
            rwa [hrhs] at hdiv
          have hG_vol : V1 / 2 ≤ (volume Gset).toReal := by
            have hunion : Gset ∪ Bad = B1 := Set.union_sdiff_cancel hG_sub
            have hdisj : Disjoint Gset Bad := disjoint_sdiff_self_right
            have hvol_sum : (volume B1).toReal = (volume Gset).toReal + (volume Bad).toReal := by
              rw [← hunion, measure_union hdisj hBad_meas, ENNReal.toReal_add
                (lt_of_le_of_lt (measure_mono hG_sub) measure_ball_lt_top).ne
                (lt_of_le_of_lt (measure_mono hBad_sub) measure_ball_lt_top).ne]
            dsimp [V1] at hBad_vol ⊢
            linarith
          -- Integrate the Grönwall ray estimate over `z ∈ Gset`, then enlarge `Gset ⊆ B1`
          have hcov_z_cont :
              Continuous (fun z : Vec3 => ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) :=
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun (z : Vec3) (s : ℝ) => covNorm3 g0 k0 wε (x + s • z))
              (hcov_cont.comp (continuous_const.add (continuous_snd.smul continuous_fst))) 0 T
          let rhs_z : Vec3 → ℝ := fun z =>
            (∑ r : Fin 8, |wε (x + T • z) r|) +
            ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)
          have hrhs_cont : Continuous rhs_z :=
            (continuous_finsetSum _ fun r _ =>
              ((hwε_cd1 r).continuous.comp (continuous_ray3 x T)).abs).add hcov_z_cont
          have hrhs_nn : ∀ z : Vec3, 0 ≤ rhs_z z := fun z =>
            add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (intervalIntegral.integral_nonneg (le_of_lt hT_pos) fun _ _ =>
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          have hrhs_B1 : IntegrableOn rhs_z B1 volume :=
            (hrhs_cont.locallyIntegrable.integrableOn_isCompact
              (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
          have hpw_G : ∀ z ∈ Gset, |wε x r0| ≤ Real.exp L_cut * rhs_z z := fun z hz => by
            have hz_norm : ‖z‖ ≤ 1 :=
              le_of_lt (by simpa [B1, Metric.mem_ball, dist_zero_right] using hz.1)
            have hgr := gronwall_variable_coeff_spinor8 hM_cont hwε_cd1 x z hz_norm
              (le_of_lt hT_pos) r0
            exact le_trans hgr
              (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hz.2) (hrhs_nn z))
          have hint_G :
              (volume Gset).toReal * |wε x r0| ≤ Real.exp L_cut * ∫ z in B1, rhs_z z := by
            calc (volume Gset).toReal * |wε x r0|
                = ∫ _z in Gset, |wε x r0| := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def]
              _ ≤ ∫ z in Gset, Real.exp L_cut * rhs_z z :=
                  setIntegral_mono_on
                    (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono hG_sub)
                      measure_ball_lt_top).ne))
                    ((hrhs_B1.mono_set hG_sub).const_mul _) hG_meas hpw_G
              _ = Real.exp L_cut * ∫ z in Gset, rhs_z z := integral_const_mul _ _
              _ ≤ Real.exp L_cut * ∫ z in B1, rhs_z z :=
                  mul_le_mul_of_nonneg_left
                    (setIntegral_mono_set hrhs_B1 (Eventually.of_forall hrhs_nn)
                      (Eventually.of_forall hG_sub))
                    (le_of_lt (Real.exp_pos _))
          have hrhs_split :
              (∫ z in B1, rhs_z z) =
                (∑ r : Fin 8, ∫ z in B1, |wε (x + T • z) r|) +
                ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z) := by
            have hi1 : ∀ r : Fin 8, IntegrableOn (fun z : Vec3 => |wε (x + T • z) r|) B1 volume :=
              fun r => ((((hwε_cd1 r).continuous.comp
                (continuous_ray3 x T)).abs).locallyIntegrable.integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
            have hi2 : IntegrableOn
                (fun z : Vec3 => ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) B1 volume :=
              (hcov_z_cont.locallyIntegrable.integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) 1)).mono_set Metric.ball_subset_closedBall
            dsimp [rhs_z]
            rw [integral_add (integrable_finsetSum Finset.univ fun r _ => hi1 r) hi2,
              integral_finsetSum Finset.univ fun r _ => hi1 r]
          rw [← hrhs_split]
          exact le_trans (mul_le_mul_of_nonneg_right hG_vol (abs_nonneg _)) hint_G
        -- Now integrate `hpw_x` over `x ∈ BR0` and bound both RHS pieces!
        have hlhs_BR0 : IntegrableOn (fun x : Vec3 => (V1 / 2) * |wε x r0|) BR0 volume :=
          ((((hwε_cd1 r0).continuous.abs.const_mul _).locallyIntegrable).integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) R0)).mono_set Metric.ball_subset_closedBall
        have hprod_dist : ∀ r : Fin 8,
            Integrable (fun p : Vec3 × Vec3 => |wε (p.1 + T • p.2) r|)
              ((volume.restrict BR0).prod (volume.restrict B1)) := by
          intro r
          rw [Measure.prod_restrict]
          have : IsFiniteMeasure ((volume : Measure (Vec3 × Vec3)).restrict (BR0 ×ˢ B1)) := by
            refine ⟨?_⟩
            rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
          have hc : Continuous (fun p : Vec3 × Vec3 => |wε (p.1 + T • p.2) r|) :=
            ((hwε_cd1 r).continuous.comp (continuous_ray_pair3 T)).abs
          obtain ⟨M_d, hM_d⟩ :=
            ((isCompact_closedBall (0 : Vec3) R0).prod
              (isCompact_closedBall (0 : Vec3) 1)).exists_bound_of_continuousOn hc.continuousOn
          refine (integrable_const (max M_d 0)).mono' hc.aestronglyMeasurable ?_
          exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_ball) fun p hp =>
            le_trans (hM_d p ⟨Metric.ball_subset_closedBall hp.1,
              Metric.ball_subset_closedBall hp.2⟩) (le_max_left _ _)
        have hi_dist_x : ∀ r : Fin 8,
            IntegrableOn (fun x : Vec3 => ∫ z in B1, |wε (x + T • z) r|) BR0 volume :=
          fun r => (hprod_dist r).integral_prod_left
        have hcov_ray_cont : Continuous
            (fun p : Vec3 × Vec3 => ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (p.1 + s • p.2)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun (p : Vec3 × Vec3) (s : ℝ) => covNorm3 g0 k0 wε (p.1 + s • p.2))
            (hcov_cont.comp (continuous_fst.fst.add (continuous_snd.smul continuous_fst.snd))) 0 T
        have hprod_cov :
            Integrable
              (fun p : Vec3 × Vec3 => ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (p.1 + s • p.2))
              ((volume.restrict BR0).prod (volume.restrict B1)) := by
          rw [Measure.prod_restrict]
          have : IsFiniteMeasure ((volume : Measure (Vec3 × Vec3)).restrict (BR0 ×ˢ B1)) := by
            refine ⟨?_⟩
            rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
            exact ENNReal.mul_lt_top measure_ball_lt_top measure_ball_lt_top
          obtain ⟨M_c, hM_c⟩ :=
            ((isCompact_closedBall (0 : Vec3) R0).prod
              (isCompact_closedBall (0 : Vec3) 1)).exists_bound_of_continuousOn
              hcov_ray_cont.continuousOn
          refine (integrable_const (max M_c 0)).mono' hcov_ray_cont.aestronglyMeasurable ?_
          exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_ball) fun p hp =>
            le_trans (hM_c p ⟨Metric.ball_subset_closedBall hp.1,
              Metric.ball_subset_closedBall hp.2⟩) (le_max_left _ _)
        have hi_cov_x :
            IntegrableOn
              (fun x : Vec3 => ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z))
              BR0 volume :=
          hprod_cov.integral_prod_left
        have hint_BR0 :
            (V1 / 2) * (∫ x in BR0, |wε x r0|) ≤
              Real.exp L_cut *
                ((∑ r : Fin 8, ∫ x in BR0, ∫ z in B1, |wε (x + T • z) r|) +
                 (∫ x in BR0, ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z))) := by
          have hi_sum := integrable_finsetSum Finset.univ fun r _ => hi_dist_x r
          calc (V1 / 2) * (∫ x in BR0, |wε x r0|)
              = ∫ x in BR0, (V1 / 2) * |wε x r0| := (integral_const_mul _ _).symm
            _ ≤ ∫ x in BR0, Real.exp L_cut *
                  ((∑ r : Fin 8, ∫ z in B1, |wε (x + T • z) r|) +
                    ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) :=
                setIntegral_mono_on hlhs_BR0 ((hi_sum.add hi_cov_x).const_mul _)
                  measurableSet_ball hpw_x
            _ = _ := by
                rw [integral_const_mul, integral_add hi_sum hi_cov_x,
                  integral_finsetSum Finset.univ fun r _ => hi_dist_x r]
        -- Translation bound on `BR0`: for any `v` with `‖v‖ < T` (or `‖v‖ ≤ T` if `v ∈ ball` / `s ≤ T, z ∈ B1`)
        have htrans_sub : ∀ {g : Vec3 → ℝ},
            (∀ u : Vec3, 0 ≤ g u) → IntegrableOn g BRtot volume →
            ∀ v : Vec3, ‖v‖ ≤ T →
              (∫ x in BR0, g (x + v)) ≤ ∫ u in BRtot, g u := by
          intro g hg_nn hg_int v hv
          have hg_ind : Integrable (BRtot.indicator g) volume :=
            hg_int.integrable_indicator measurableSet_ball
          have hg_trans : Integrable (fun x : Vec3 => BRtot.indicator g (x + v)) volume :=
            hg_ind.comp_add_right v
          have hpw_ind : ∀ x : Vec3, BR0.indicator (fun x' => g (x' + v)) x ≤
              BRtot.indicator g (x + v) := fun x => by
            by_cases hx : x ∈ BR0
            · have hx_norm : ‖x‖ < R0 := by simpa [BR0, Metric.mem_ball, dist_zero_right] using hx
              have hxv : x + v ∈ BRtot := by
                simp only [BRtot, Metric.mem_ball, dist_zero_right]
                have h1 : ‖x + v‖ ≤ ‖x‖ + ‖v‖ := norm_add_le x v
                dsimp [R_tot]; linarith
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem hxv]
            · rw [Set.indicator_of_notMem hx]
              exact Set.indicator_nonneg (fun u _ => hg_nn u) (x + v)
          have hmeas_lhs : AEStronglyMeasurable (BR0.indicator (fun x' => g (x' + v))) volume := by
            have hm1 : AEStronglyMeasurable (fun x : Vec3 => BRtot.indicator g (x + v)) volume :=
              hg_trans.aestronglyMeasurable
            have heq : BR0.indicator (fun x' => g (x' + v)) =
                BR0.indicator (fun x' => BRtot.indicator g (x' + v)) := by
              ext x
              by_cases hx : x ∈ BR0
              · have hx_norm : ‖x‖ < R0 := by simpa [BR0, Metric.mem_ball, dist_zero_right] using hx
                have hxv : x + v ∈ BRtot := by
                  simp only [BRtot, Metric.mem_ball, dist_zero_right]
                  have h1 : ‖x + v‖ ≤ ‖x‖ + ‖v‖ := norm_add_le x v
                  dsimp [R_tot]; linarith
                rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hxv]
              · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
            rw [heq]
            exact hm1.indicator measurableSet_ball
          have hlhs_i : Integrable (BR0.indicator (fun x' => g (x' + v))) volume :=
            hg_trans.mono' hmeas_lhs (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun x' _ => hg_nn (x' + v)) x)]
              exact hpw_ind x)
          calc (∫ x in BR0, g (x + v))
              = ∫ x : Vec3, BR0.indicator (fun x' => g (x' + v)) x :=
                (integral_indicator measurableSet_ball).symm
            _ ≤ ∫ x : Vec3, BRtot.indicator g (x + v) := integral_mono hlhs_i hg_trans hpw_ind
            _ = ∫ u : Vec3, BRtot.indicator g u := integral_add_right_eq_self (BRtot.indicator g) v
            _ = ∫ u in BRtot, g u := integral_indicator measurableSet_ball
        -- Bound Piece 1: `∫_{BR0} ∫_{B1} |wε (x + T • z) r|`
        have hpiece1 : ∀ r : Fin 8,
            (∫ x in BR0, ∫ z in B1, |wε (x + T • z) r|) ≤
              VR0 * ((V1 + I_glob) / (m : ℝ)) +
              V1 * ∫ u in BRtot, |wε u r - w u r| := by
          intro r
          let BT : Set Vec3 := Metric.ball (0 : Vec3) T
          have hvol_BT : (volume BT).toReal = T ^ 3 * V1 := by
            have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
            rw [Measure.addHaar_ball (volume : Measure Vec3) (0 : Vec3) (le_of_lt hT_pos), hfin3,
              ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
          let diff_r : Vec3 → ℝ := fun u => |wε u r - w_mk r u|
          have hdiff_meas : Measurable diff_r :=
            continuous_abs.measurable.comp ((hwε_cd1 r).continuous.measurable.sub (hw_mk_meas r))
          have hdiff_ae : diff_r =ᵐ[volume] fun u => |wε u r - w u r| :=
            (hw_mk_ae r).mono fun u hu => by dsimp only at hu; dsimp [diff_r]; rw [hu]
          have hdiff_BRtot : IntegrableOn diff_r BRtot volume := by
            have hw_BRtot : IntegrableOn (fun u => |w u r|) BRtot volume :=
              (((hw.1 r).integrableOn_isCompact (isCompact_closedBall (0 : Vec3) R_tot)).mono_set
                Metric.ball_subset_closedBall).norm
            have hwε_BRtot : IntegrableOn (fun u => |wε u r|) BRtot volume :=
              ((((hwε_cd1 r).continuous.abs).locallyIntegrable).integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
            have hraw : IntegrableOn (fun u => |wε u r - w u r|) BRtot volume := by
              refine (hwε_BRtot.add hw_BRtot).mono'
                ((continuous_abs.comp_aestronglyMeasurable
                  ((hwε_cd1 r).continuous.aestronglyMeasurable.sub
                    (hw.1 r).aestronglyMeasurable)).restrict)
                (Eventually.of_forall fun u => ?_)
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact abs_sub _ _
            exact hraw.congr (ae_restrict_of_ae hdiff_ae.symm)
          -- Pointwise in `x ∈ BR0`: split `|wε (x + y) r| ≤ diff_r (x + y) + |w_mk r (x + y)|`
          have hpw_dist : ∀ x ∈ BR0,
              (∫ z in B1, |wε (x + T • z) r|) ≤
                ((V1 + I_glob) / (m : ℝ)) +
                (T ^ 3)⁻¹ * ∫ y in BT, diff_r (x + y) := by
            intro x _
            dsimp only [B1, BT]
            rw [setIntegral_unitBall_smul_eq (F := fun u => |wε u r|) x hT_pos]
            have hwε_BT : IntegrableOn (fun y => |wε (x + y) r|) BT volume :=
              (((((hwε_cd1 r).continuous.comp (continuous_const.add continuous_id)).abs).locallyIntegrable).integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) T)).mono_set Metric.ball_subset_closedBall
            have hmk_BT : IntegrableOn (fun y => |w_mk r (x + y)|) BT volume := by
              have hcomp : IntegrableOn (w_mk r) (Metric.closedBall x T) volume :=
                ((hw.1 r).integrableOn_isCompact (isCompact_closedBall x T)).congr
                  (ae_restrict_of_ae (hw_mk_ae r))
              have hpre : BT ⊆ (fun y : Vec3 => x + y) ⁻¹' Metric.closedBall x T := fun y hy => by
                simp only [BT, Set.mem_preimage, Metric.mem_ball, Metric.mem_closedBall,
                  dist_eq_norm, sub_zero, add_sub_cancel_left] at hy ⊢
                exact le_of_lt hy
              exact ((((measurePreserving_add_left volume x).integrableOn_comp_preimage
                (Homeomorph.addLeft x).measurableEmbedding).mpr hcomp).mono_set hpre).norm
            have hdiff_BT : IntegrableOn (fun y => diff_r (x + y)) BT volume := by
              refine (hwε_BT.add hmk_BT).mono'
                ((hdiff_meas.comp (measurable_const.add measurable_id)).aestronglyMeasurable.restrict)
                (Eventually.of_forall fun y => ?_)
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              dsimp [diff_r]; exact abs_sub _ _
            have hsub_BT :
                (∫ y in BT, |wε (x + y) r|) ≤
                  (∫ y in BT, diff_r (x + y)) + (∫ y in BT, |w_mk r (x + y)|) := by
              rw [← integral_add hdiff_BT hmk_BT]
              refine setIntegral_mono hwε_BT (hdiff_BT.add hmk_BT) fun y => ?_
              dsimp [diff_r]
              have h := abs_add_le (wε (x + y) r - w_mk r (x + y)) (w_mk r (x + y))
              simpa using h
            calc (T ^ 3)⁻¹ * ∫ y in BT, |wε (x + y) r|
                ≤ (T ^ 3)⁻¹ * ((∫ y in BT, diff_r (x + y)) + (∫ y in BT, |w_mk r (x + y)|)) :=
                  mul_le_mul_of_nonneg_left hsub_BT (by positivity)
              _ = (T ^ 3)⁻¹ * (∫ y in BT, |w_mk r (x + y)|) +
                  (T ^ 3)⁻¹ * (∫ y in BT, diff_r (x + y)) := by ring
              _ ≤ ((V1 + I_glob) / (m : ℝ)) +
                  (T ^ 3)⁻¹ * (∫ y in BT, diff_r (x + y)) :=
                  add_le_add (hdistal r x hm) (le_refl _)
          -- Product integrability of `(x, y) ↦ diff_r (x + y)` on `BR0 ×ˢ BT`
          let μx : Measure Vec3 := volume.restrict BR0
          let μy : Measure Vec3 := volume.restrict BT
          have hH_sm : StronglyMeasurable (fun p : Vec3 × Vec3 => diff_r (p.1 + p.2)) :=
            (hdiff_meas.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
          have hprod_diff : Integrable (fun p : Vec3 × Vec3 => diff_r (p.1 + p.2)) (μx.prod μy) := by
            rw [integrable_prod_iff' hH_sm.aestronglyMeasurable]
            refine ⟨?_, ?_⟩
            · refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
              have hy_le : ‖y‖ ≤ T :=
                le_of_lt (by simpa [BT, Metric.mem_ball, dist_zero_right] using hy)
              have hcomp : IntegrableOn diff_r (Metric.closedBall (0 : Vec3) R_tot) volume := by
                have hw_c : IntegrableOn (fun u => |w_mk r u|)
                    (Metric.closedBall (0 : Vec3) R_tot) volume :=
                  (((hw.1 r).integrableOn_isCompact (isCompact_closedBall (0 : Vec3) R_tot)).congr
                    (ae_restrict_of_ae (hw_mk_ae r))).norm
                have hwε_c : IntegrableOn (fun u => |wε u r|)
                    (Metric.closedBall (0 : Vec3) R_tot) volume :=
                  ((hwε_cd1 r).continuous.abs).locallyIntegrable.integrableOn_isCompact
                    (isCompact_closedBall (0 : Vec3) R_tot)
                refine (hwε_c.add hw_c).mono' hdiff_meas.aestronglyMeasurable.restrict
                  (Eventually.of_forall fun u => ?_)
                rw [Real.norm_of_nonneg (abs_nonneg _)]; dsimp [diff_r]; exact abs_sub _ _
              have hpre : BR0 ⊆ (fun x : Vec3 => x + y) ⁻¹' Metric.closedBall (0 : Vec3) R_tot :=
                fun x hx => by
                  have hx_lt : ‖x‖ < R0 := by simpa [BR0, Metric.mem_ball, dist_zero_right] using hx
                  simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
                  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
                  dsimp [R_tot]; linarith
              exact (((measurePreserving_add_right volume y).integrableOn_comp_preimage
                (Homeomorph.addRight y).measurableEmbedding).mpr hcomp).mono_set hpre
            · have : IsFiniteMeasure μy :=
                ⟨by dsimp [μy]; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
              have hsm_y : StronglyMeasurable
                  (fun y : Vec3 => ∫ x : Vec3, ‖diff_r (x + y)‖ ∂μx) :=
                hH_sm.norm.integral_prod_left
              refine (integrable_const (∫ u in BRtot, diff_r u)).mono'
                hsm_y.aestronglyMeasurable ?_
              refine ae_restrict_of_forall_mem measurableSet_ball fun y hy => ?_
              have hy_le : ‖y‖ ≤ T :=
                le_of_lt (by simpa [BT, Metric.mem_ball, dist_zero_right] using hy)
              have hnn_int : 0 ≤ ∫ x : Vec3, ‖diff_r (x + y)‖ ∂μx :=
                integral_nonneg fun _ => norm_nonneg _
              rw [Real.norm_of_nonneg hnn_int]
              have heq_n : (∫ x : Vec3, ‖diff_r (x + y)‖ ∂μx) = ∫ x in BR0, diff_r (x + y) :=
                integral_congr_ae (Eventually.of_forall fun _ =>
                  Real.norm_of_nonneg (abs_nonneg _))
              rw [heq_n]
              exact htrans_sub (fun _ => abs_nonneg _) hdiff_BRtot y hy_le
          have hi_diff_x : IntegrableOn (fun x : Vec3 => ∫ y in BT, diff_r (x + y)) BR0 volume :=
            hprod_diff.integral_prod_left
          have hconst_BR0 : IntegrableOn (fun _ : Vec3 => (V1 + I_glob) / (m : ℝ)) BR0 volume :=
            integrableOn_const (hs := measure_ball_lt_top.ne)
          have hswap_diff :
              (∫ x in BR0, ∫ y in BT, diff_r (x + y)) ≤
                (T ^ 3 * V1) * ∫ u in BRtot, |wε u r - w u r| := by
            rw [show (∫ x in BR0, ∫ y in BT, diff_r (x + y)) =
                ∫ y in BT, ∫ x in BR0, diff_r (x + y) from
                MeasureTheory.integral_integral_swap hprod_diff]
            have hconst_BT : IntegrableOn (fun _ : Vec3 => ∫ u in BRtot, diff_r u) BT volume :=
              integrableOn_const (hs := measure_ball_lt_top.ne)
            calc (∫ y in BT, ∫ x in BR0, diff_r (x + y))
                ≤ ∫ _y in BT, (∫ u in BRtot, diff_r u) :=
                  setIntegral_mono_on hprod_diff.integral_prod_right hconst_BT measurableSet_ball
                    fun y hy => htrans_sub (fun _ => abs_nonneg _) hdiff_BRtot y
                      (le_of_lt (by simpa [BT, Metric.mem_ball, dist_zero_right] using hy))
              _ = (T ^ 3 * V1) * ∫ u in BRtot, diff_r u := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol_BT]
              _ = (T ^ 3 * V1) * ∫ u in BRtot, |wε u r - w u r| := by
                  rw [integral_congr_ae (ae_restrict_of_ae hdiff_ae)]
          calc (∫ x in BR0, ∫ z in B1, |wε (x + T • z) r|)
              ≤ ∫ x in BR0, (((V1 + I_glob) / (m : ℝ)) +
                  (T ^ 3)⁻¹ * ∫ y in BT, diff_r (x + y)) :=
                setIntegral_mono_on (hi_dist_x r)
                  (hconst_BR0.add (hi_diff_x.const_mul _)) measurableSet_ball hpw_dist
            _ = VR0 * ((V1 + I_glob) / (m : ℝ)) +
                (T ^ 3)⁻¹ * ∫ x in BR0, ∫ y in BT, diff_r (x + y) := by
                rw [integral_add hconst_BR0 (hi_diff_x.const_mul _), setIntegral_const,
                  smul_eq_mul, Measure.real_def, integral_const_mul]
            _ ≤ VR0 * ((V1 + I_glob) / (m : ℝ)) +
                (T ^ 3)⁻¹ * ((T ^ 3 * V1) * ∫ u in BRtot, |wε u r - w u r|) :=
                add_le_add (le_refl _)
                  (mul_le_mul_of_nonneg_left hswap_diff (by positivity))
            _ = VR0 * ((V1 + I_glob) / (m : ℝ)) +
                V1 * ∫ u in BRtot, |wε u r - w u r| := by
                congr 1; field_simp [ne_of_gt hT_pos]
        -- Bound Piece 2: `∫_{BR0} ∫_{B1} ∫_0^T covNorm3 (x + s • z)`
        have hpiece2 :
            (∫ x in BR0, ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) ≤
              T * V1 * ∑ j : Fin 3, ∑ r : Fin 8,
                (∫ u in BRtot, |senWittenCov3 g0 k0 wε u j r|) := by
          rw [show (∫ x in BR0, ∫ z in B1, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) =
              ∫ z in B1, ∫ x in BR0, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z) from
              MeasureTheory.integral_integral_swap hprod_cov]
          have hcov_BRtot : IntegrableOn (covNorm3 g0 k0 wε) BRtot volume :=
            (hcov_cont.locallyIntegrable.integrableOn_isCompact
              (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
          have hz_le : ∀ z ∈ B1,
              (∫ x in BR0, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z)) ≤
                T * ∫ u in BRtot, covNorm3 g0 k0 wε u := by
            intro z hz
            have hz_norm : ‖z‖ < 1 := by simpa [B1, Metric.mem_ball, dist_zero_right] using hz
            simp_rw [intervalIntegral.integral_of_le (le_of_lt hT_pos)]
            let μx : Measure Vec3 := volume.restrict BR0
            let μs : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) T)
            have hc_xs : Continuous (fun p : Vec3 × ℝ => covNorm3 g0 k0 wε (p.1 + p.2 • z)) :=
              hcov_cont.comp (continuous_fst.add (continuous_snd.smul continuous_const))
            have hprod_xs : Integrable (fun p : Vec3 × ℝ => covNorm3 g0 k0 wε (p.1 + p.2 • z))
                (μx.prod μs) := by
              dsimp only [μx, μs]
              rw [Measure.prod_restrict]
              have : IsFiniteMeasure
                  ((volume : Measure (Vec3 × ℝ)).restrict (BR0 ×ˢ Set.Ioc (0 : ℝ) T)) := by
                refine ⟨?_⟩
                rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
                exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top
              obtain ⟨M_xs, hM_xs⟩ :=
                ((isCompact_closedBall (0 : Vec3) R0).prod
                  (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
                  hc_xs.continuousOn
              refine (integrable_const (max M_xs 0)).mono' hc_xs.aestronglyMeasurable ?_
              exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_Ioc)
                fun p hp => le_trans (hM_xs p ⟨Metric.ball_subset_closedBall hp.1,
                  Set.Ioc_subset_Icc_self hp.2⟩) (le_max_left _ _)
            rw [MeasureTheory.integral_integral_swap hprod_xs]
            have hconst_s : IntegrableOn (fun _ : ℝ => ∫ u in BRtot, covNorm3 g0 k0 wε u)
                (Set.Ioc (0 : ℝ) T) volume :=
              integrableOn_const (hs := measure_Ioc_lt_top.ne)
            calc (∫ s in Set.Ioc (0 : ℝ) T, ∫ x in BR0, covNorm3 g0 k0 wε (x + s • z))
                ≤ ∫ _s in Set.Ioc (0 : ℝ) T, (∫ u in BRtot, covNorm3 g0 k0 wε u) := by
                  refine setIntegral_mono_on hprod_xs.integral_prod_right hconst_s
                    measurableSet_Ioc fun s hs => ?_
                  have hsz : ‖s • z‖ ≤ T := by
                    rw [norm_smul, Real.norm_of_nonneg (le_of_lt hs.1)]
                    calc s * ‖z‖ ≤ T * 1 :=
                          mul_le_mul hs.2 (le_of_lt hz_norm) (norm_nonneg z) (le_of_lt hT_pos)
                      _ = T := mul_one T
                  exact htrans_sub (fun _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => abs_nonneg _) hcov_BRtot (s • z) hsz
              _ = T * ∫ u in BRtot, covNorm3 g0 k0 wε u := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
                    sub_zero, ENNReal.toReal_ofReal (le_of_lt hT_pos)]
          have hconst_z : IntegrableOn (fun _ : Vec3 => T * ∫ u in BRtot, covNorm3 g0 k0 wε u)
              B1 volume :=
            integrableOn_const (hs := measure_ball_lt_top.ne)
          have hcov_sum_eq :
              (∫ u in BRtot, covNorm3 g0 k0 wε u) =
                ∑ j : Fin 3, ∑ r : Fin 8, ∫ u in BRtot, |senWittenCov3 g0 k0 wε u j r| := by
            unfold covNorm3
            rw [integral_finsetSum Finset.univ]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [integral_finsetSum Finset.univ]
              intro r _
              refine (((Continuous.abs ?_).locallyIntegrable).integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
              unfold senWittenCov3 pderivSpinor3
              simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
              exact (contDiff_pderiv3 (n := 0) j (hwε_cd1 r)).continuous.add
                (continuous_finsetSum _ fun s _ => (hM_cont j r s).mul (hwε_cd1 s).continuous)
            · intro j _
              refine integrable_finsetSum Finset.univ fun r _ => ?_
              refine (((Continuous.abs ?_).locallyIntegrable).integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
              unfold senWittenCov3 pderivSpinor3
              simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
              exact (contDiff_pderiv3 (n := 0) j (hwε_cd1 r)).continuous.add
                (continuous_finsetSum _ fun s _ => (hM_cont j r s).mul (hwε_cd1 s).continuous)
          calc (∫ z in B1, ∫ x in BR0, ∫ s in (0 : ℝ)..T, covNorm3 g0 k0 wε (x + s • z))
              ≤ ∫ _z in B1, (T * ∫ u in BRtot, covNorm3 g0 k0 wε u) :=
                setIntegral_mono_on hprod_cov.integral_prod_right hconst_z measurableSet_ball hz_le
            _ = V1 * (T * ∫ u in BRtot, covNorm3 g0 k0 wε u) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def]
            _ = T * V1 * ∑ j : Fin 3, ∑ r : Fin 8,
                  (∫ u in BRtot, |senWittenCov3 g0 k0 wε u j r|) := by
                rw [hcov_sum_eq]; ring
        have hsum_p1 :
            (∑ r : Fin 8, ∫ x in BR0, ∫ z in B1, |wε (x + T • z) r|) ≤
              VR0 * (8 * ((V1 + I_glob) / (m : ℝ))) +
              V1 * ∑ r : Fin 8, ∫ u in BRtot, |wε u r - w u r| := by
          calc (∑ r : Fin 8, ∫ x in BR0, ∫ z in B1, |wε (x + T • z) r|)
              ≤ ∑ r : Fin 8, (VR0 * ((V1 + I_glob) / (m : ℝ)) +
                  V1 * ∫ u in BRtot, |wε u r - w u r|) :=
                Finset.sum_le_sum fun r _ => hpiece1 r
            _ = _ := by
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                  Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
                ring
        exact le_trans hint_BR0
          (mul_le_mul_of_nonneg_left (add_le_add hsum_p1 hpiece2)
            (le_of_lt (Real.exp_pos _)))
      -- Step 2: Choose `ε > 0` small enough using `tendsto_mollifyScalar3_l2_ball` and `friedrichs_dirac_cov_tendsto_zero`
      have hl1_le_l2 : ∀ {S : Set Vec3} (hS_fin : volume S ≠ ⊤) {h : Vec3 → ℝ}
          (hh2 : IntegrableOn (fun u => (h u) ^ 2) S volume)
          (hh1 : IntegrableOn (fun u => |h u|) S volume) {δ : ℝ} (hδ : 0 < δ),
          (∫ u in S, |h u|) ≤ δ * (volume S).toReal + (1 / δ) * ∫ u in S, (h u) ^ 2 := by
        intro S hS_fin h hh2 hh1 δ hδ
        have hc : IntegrableOn (fun _ : Vec3 => δ) S volume := integrableOn_const (hs := hS_fin)
        calc (∫ u in S, |h u|)
            ≤ ∫ u in S, (δ + (1 / δ) * (h u) ^ 2) := by
              refine setIntegral_mono hh1 (hc.add (hh2.const_mul _)) fun u => ?_
              have hab := abs_le_inv_add_mul_sq (h u) (inv_pos.mpr hδ)
              simpa [one_div, inv_inv] using hab
          _ = δ * (volume S).toReal + (1 / δ) * ∫ u in S, (h u) ^ 2 := by
              rw [integral_add hc (hh2.const_mul _), setIntegral_const, smul_eq_mul,
                mul_comm _ δ, Measure.real_def, integral_const_mul]
      have hmoll_tendsto : ∀ r : Fin 8,
          Tendsto (fun ε : ℝ => ∫ u in BRtot, (mollifyScalar3 ε (fun y => w y r) u - w u r) ^ 2)
            (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        fun r => tendsto_mollifyScalar3_l2_ball hRtot_pos (hw.1 r)
          (hw.2.1 (R_tot + 1) r (by positivity))
      have hcov_tendsto :
          Tendsto (fun ε : ℝ => ∑ j : Fin 3, ∑ r : Fin 8,
              ∫ u in BRtot, (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2)
            (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
        friedrichs_dirac_cov_tendsto_zero hg_smooth (fun i j => (hk_smooth i j).of_le (by norm_num))
          hvac hh_c0 hw hw_global hRtot_pos
      -- Target budget so all `ε`-dependent error terms sum to `< (V1 / 2) * η`
      let C_fac : ℝ := V1 / 2 + Real.exp L_cut * (8 * V1 + 24 * T * V1)
      have hCfac_pos : 0 < C_fac := by dsimp [C_fac]; positivity
      let η_l1 : ℝ := ((V1 / 2) * η) / (4 * C_fac)
      have hηl1_pos : 0 < η_l1 := div_pos (by positivity) (by positivity)
      let δ_q : ℝ := η_l1 / (2 * (VRtot + 1))
      have hδq_pos : 0 < δ_q := div_pos hηl1_pos (by positivity)
      let η_l2 : ℝ := δ_q * (η_l1 / 2)
      have hηl2_pos : 0 < η_l2 := mul_pos hδq_pos (by positivity)
      have hev_moll : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
          ∀ r : Fin 8,
            (∫ u in BRtot, (mollifyScalar3 ε (fun y => w y r) u - w u r) ^ 2) < η_l2 := by
        rw [Filter.eventually_all]
        intro r
        filter_upwards [(Metric.tendsto_nhds.mp (hmoll_tendsto r)) η_l2 hηl2_pos] with ε hε
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hε
        exact hε
      have hev_cov : ∀ᶠ ε in nhdsWithin 0 (Ioi 0),
          (∑ j : Fin 3, ∑ r : Fin 8,
            ∫ u in BRtot, (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2) < η_l2 := by
        filter_upwards [(Metric.tendsto_nhds.mp hcov_tendsto) η_l2 hηl2_pos] with ε hε
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            integral_nonneg fun _ => sq_nonneg _)] at hε
        exact hε
      have hev_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Ioi 0), 0 < ε := self_mem_nhdsWithin
      obtain ⟨ε, ⟨⟨hε_pos, hε_moll⟩, hε_cov⟩⟩ :=
        ((hev_pos.and hev_moll).and hev_cov).exists
      have hl1_moll_each : ∀ r : Fin 8,
          (∫ u in BRtot, |mollifySpinor3 ε w u r - w u r|) ≤ η_l1 := by
        intro r
        have hwε_cd := mollifySpinor3_contDiff hε_pos hw.1 r
        have hh2 : IntegrableOn (fun u => (mollifySpinor3 ε w u r - w u r) ^ 2) BRtot volume := by
          have hi1 : IntegrableOn (fun u => 2 * (mollifySpinor3 ε w u r) ^ 2) BRtot volume :=
            ((((continuous_pow 2).comp hwε_cd.continuous).const_mul 2).locallyIntegrable.integrableOn_isCompact
              (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
          have hi2 : IntegrableOn (fun u => 2 * (w u r) ^ 2) BRtot volume :=
            (hw.2.1 R_tot r hRtot_pos).const_mul 2
          refine (hi1.add hi2).mono'
            (((hwε_cd.continuous.aestronglyMeasurable.sub (hw.1 r).aestronglyMeasurable).pow 2).restrict)
            (Eventually.of_forall fun u => ?_)
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (mollifySpinor3 ε w u r + w u r)]
        have hh1 : IntegrableOn (fun u => |mollifySpinor3 ε w u r - w u r|) BRtot volume := by
          have hi1 : IntegrableOn (fun u => |mollifySpinor3 ε w u r|) BRtot volume :=
            ((hwε_cd.continuous.abs).locallyIntegrable.integrableOn_isCompact
              (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
          have hi2 : IntegrableOn (fun u => |w u r|) BRtot volume :=
            (((hw.1 r).integrableOn_isCompact (isCompact_closedBall (0 : Vec3) R_tot)).mono_set
              Metric.ball_subset_closedBall).norm
          refine (hi1.add hi2).mono'
            ((continuous_abs.comp_aestronglyMeasurable
              (hwε_cd.continuous.aestronglyMeasurable.sub (hw.1 r).aestronglyMeasurable)).restrict)
            (Eventually.of_forall fun u => ?_)
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_sub _ _
        have hq := hl1_le_l2 measure_ball_lt_top.ne hh2 hh1 hδq_pos
        have h1 : δ_q * VRtot ≤ η_l1 / 2 := by
          have hle : δ_q * VRtot ≤ δ_q * (VRtot + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδq_pos)
          have heq : δ_q * (VRtot + 1) = η_l1 / 2 := by
            dsimp [δ_q]; field_simp [show VRtot + 1 ≠ 0 by positivity]
          linarith
        have h2 : (1 / δ_q) * ∫ u in BRtot, (mollifySpinor3 ε w u r - w u r) ^ 2 ≤ η_l1 / 2 := by
          calc (1 / δ_q) * ∫ u in BRtot, (mollifySpinor3 ε w u r - w u r) ^ 2
              ≤ (1 / δ_q) * η_l2 :=
                mul_le_mul_of_nonneg_left (le_of_lt (hε_moll r)) (by positivity)
            _ = η_l1 / 2 := by dsimp [η_l2]; field_simp [ne_of_gt hδq_pos]
        dsimp [VRtot] at h1
        linarith
      have hl1_cov_each : ∀ (j : Fin 3) (r : Fin 8),
          (∫ u in BRtot, |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|) ≤ η_l1 := by
        intro j r
        have hc_cov : Continuous (fun u => senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) := by
          unfold senWittenCov3 pderivSpinor3
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
          exact (contDiff_pderiv3 (n := 0) j
            ((mollifySpinor3_contDiff hε_pos hw.1 r).of_le (by simp))).continuous.add
            (continuous_finsetSum _ fun s _ => (hM_cont j r s).mul
              (mollifySpinor3_contDiff hε_pos hw.1 s).continuous)
        have hh2 : IntegrableOn
            (fun u => (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2) BRtot volume :=
          (((continuous_pow 2).comp hc_cov).locallyIntegrable.integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
        have hh1 : IntegrableOn
            (fun u => |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|) BRtot volume :=
          ((hc_cov.abs).locallyIntegrable.integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
        have hq := hl1_le_l2 measure_ball_lt_top.ne hh2 hh1 hδq_pos
        have hcov_jr :
            (∫ u in BRtot, (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2) ≤ η_l2 := by
          have hj :
              (∫ u in BRtot, (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2) ≤
                ∑ q : Fin 8, ∫ u in BRtot,
                  (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j q) ^ 2 :=
            Finset.single_le_sum
              (f := fun q : Fin 8 => ∫ u in BRtot,
                (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j q) ^ 2)
              (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ r)
          have hjj :
              (∑ q : Fin 8, ∫ u in BRtot,
                (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j q) ^ 2) ≤
                ∑ i : Fin 3, ∑ q : Fin 8, ∫ u in BRtot,
                  (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u i q) ^ 2 :=
            Finset.single_le_sum
              (f := fun i : Fin 3 => ∑ q : Fin 8, ∫ u in BRtot,
                (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u i q) ^ 2)
              (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
              (Finset.mem_univ j)
          exact le_trans hj (le_trans hjj (le_of_lt hε_cov))
        have h1 : δ_q * VRtot ≤ η_l1 / 2 := by
          have hle : δ_q * VRtot ≤ δ_q * (VRtot + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδq_pos)
          have heq : δ_q * (VRtot + 1) = η_l1 / 2 := by
            dsimp [δ_q]; field_simp [show VRtot + 1 ≠ 0 by positivity]
          linarith
        have h2 : (1 / δ_q) *
            ∫ u in BRtot, (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2 ≤ η_l1 / 2 := by
          calc (1 / δ_q) * ∫ u in BRtot, (senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r) ^ 2
              ≤ (1 / δ_q) * η_l2 := mul_le_mul_of_nonneg_left hcov_jr (by positivity)
            _ = η_l1 / 2 := by dsimp [η_l2]; field_simp [ne_of_gt hδq_pos]
        dsimp [VRtot] at h1
        linarith
      -- Relate `∫_{BR0} |w x r0|` to `∫_{BR0} |mollifySpinor3 ε w x r0|`
      have hw_BR0_diff :
          (∫ x in BR0, |w x r0|) ≤
            (∫ x in BR0, |mollifySpinor3 ε w x r0|) + η_l1 := by
        have hsub : BR0 ⊆ BRtot := Metric.ball_subset_ball (by dsimp [R_tot]; linarith)
        have hw_i : IntegrableOn (fun x => |w x r0|) BR0 volume :=
          (((hw.1 r0).integrableOn_isCompact (isCompact_closedBall (0 : Vec3) R0)).mono_set
            Metric.ball_subset_closedBall).norm
        have hwε_i : IntegrableOn (fun x => |mollifySpinor3 ε w x r0|) BR0 volume :=
          ((((mollifySpinor3_contDiff hε_pos hw.1 r0).continuous.abs).locallyIntegrable).integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) R0)).mono_set Metric.ball_subset_closedBall
        have hd_tot : IntegrableOn (fun u => |mollifySpinor3 ε w u r0 - w u r0|) BRtot volume := by
          have hi1 : IntegrableOn (fun u => |mollifySpinor3 ε w u r0|) BRtot volume :=
            (((mollifySpinor3_contDiff hε_pos hw.1 r0).continuous.abs).locallyIntegrable.integrableOn_isCompact
              (isCompact_closedBall (0 : Vec3) R_tot)).mono_set Metric.ball_subset_closedBall
          have hi2 : IntegrableOn (fun u => |w u r0|) BRtot volume :=
            (((hw.1 r0).integrableOn_isCompact (isCompact_closedBall (0 : Vec3) R_tot)).mono_set
              Metric.ball_subset_closedBall).norm
          refine (hi1.add hi2).mono'
            ((continuous_abs.comp_aestronglyMeasurable
              ((mollifySpinor3_contDiff hε_pos hw.1 r0).continuous.aestronglyMeasurable.sub
                (hw.1 r0).aestronglyMeasurable)).restrict)
            (Eventually.of_forall fun u => ?_)
          simp only [Pi.add_apply]
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact abs_sub _ _
        have hd_BR0 : IntegrableOn (fun x => |mollifySpinor3 ε w x r0 - w x r0|) BR0 volume :=
          hd_tot.mono_set hsub
        have h1 : (∫ x in BR0, |w x r0|) ≤
            (∫ x in BR0, |mollifySpinor3 ε w x r0|) +
            (∫ x in BR0, |mollifySpinor3 ε w x r0 - w x r0|) := by
          rw [← integral_add hwε_i hd_BR0]
          refine setIntegral_mono hw_i (hwε_i.add hd_BR0) fun x => ?_
          have h := abs_add_le (mollifySpinor3 ε w x r0) (w x r0 - mollifySpinor3 ε w x r0)
          rw [abs_sub_comm]
          simpa using h
        have h2 : (∫ x in BR0, |mollifySpinor3 ε w x r0 - w x r0|) ≤ η_l1 :=
          le_trans (setIntegral_mono_set hd_tot (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall hsub)) (hl1_moll_each r0)
        linarith
      -- Assemble and divide by `V1 / 2`!
      have hmain_ε := h_eps_bound hε_pos
      have hsum8 : (∑ r : Fin 8, ∫ u in BRtot, |mollifySpinor3 ε w u r - w u r|) ≤ 8 * η_l1 := by
        calc (∑ r : Fin 8, ∫ u in BRtot, |mollifySpinor3 ε w u r - w u r|)
            ≤ ∑ _r : Fin 8, η_l1 := Finset.sum_le_sum fun r _ => hl1_moll_each r
          _ = 8 * η_l1 := by simp
      have hsum24 :
          (∑ j : Fin 3, ∑ r : Fin 8,
            ∫ u in BRtot, |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|) ≤ 24 * η_l1 := by
        calc (∑ j : Fin 3, ∑ r : Fin 8,
              ∫ u in BRtot, |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|)
            ≤ ∑ _j : Fin 3, ∑ _r : Fin 8, η_l1 :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hl1_cov_each j r
          _ = 24 * η_l1 := by simp; ring
      have hmul_V1 :
          (V1 / 2) * (∫ x in BR0, |w x r0|) ≤
            Real.exp L_cut * (VR0 * (8 * ((V1 + I_glob) / (m : ℝ)))) + C_fac * η_l1 := by
        have hstep1 :
            (V1 / 2) * (∫ x in BR0, |w x r0|) ≤
              (V1 / 2) * (∫ x in BR0, |mollifySpinor3 ε w x r0|) + (V1 / 2) * η_l1 := by
          have := mul_le_mul_of_nonneg_left hw_BR0_diff (by positivity : (0 : ℝ) ≤ V1 / 2)
          linarith
        have hstep2 :
            Real.exp L_cut *
              (VR0 * (8 * ((V1 + I_glob) / (m : ℝ))) +
               V1 * (∑ r : Fin 8, ∫ u in BRtot, |mollifySpinor3 ε w u r - w u r|) +
               T * V1 * ∑ j : Fin 3, ∑ r : Fin 8,
                (∫ u in BRtot, |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|)) ≤
            Real.exp L_cut * (VR0 * (8 * ((V1 + I_glob) / (m : ℝ)))) +
            (Real.exp L_cut * (8 * V1 + 24 * T * V1)) * η_l1 := by
          have hb1 : V1 * (∑ r : Fin 8, ∫ u in BRtot, |mollifySpinor3 ε w u r - w u r|) ≤
              8 * V1 * η_l1 := by
            have := mul_le_mul_of_nonneg_left hsum8 (le_of_lt hV1_pos)
            linarith
          have hb2 : T * V1 * (∑ j : Fin 3, ∑ r : Fin 8,
              ∫ u in BRtot, |senWittenCov3 g0 k0 (mollifySpinor3 ε w) u j r|) ≤
              24 * T * V1 * η_l1 := by
            have := mul_le_mul_of_nonneg_left hsum24 (show (0 : ℝ) ≤ T * V1 by positivity)
            linarith
          have hcomb := mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (le_refl (VR0 * (8 * ((V1 + I_glob) / (m : ℝ))))) hb1) hb2)
            (le_of_lt (Real.exp_pos L_cut))
          linarith
        dsimp [C_fac]
        linarith
      have hdiv :
          (∫ x in BR0, |w x r0|) ≤
            (Real.exp L_cut * (VR0 * (8 * ((V1 + I_glob) / (m : ℝ)))) + C_fac * η_l1) /
              (V1 / 2) := by
        rw [le_div_iff₀ (show 0 < V1 / 2 by positivity)]
        linarith
      have hrhs_div :
          (Real.exp L_cut * (VR0 * (8 * ((V1 + I_glob) / (m : ℝ)))) + C_fac * η_l1) / (V1 / 2) ≤
          ((2 * Real.exp L_cut / V1) * VR0 * (8 * (V1 + I_glob))) / (m : ℝ) + η := by
        have heq_alg :
            (Real.exp L_cut * (VR0 * (8 * ((V1 + I_glob) / (m : ℝ)))) + C_fac * η_l1) / (V1 / 2) =
            ((2 * Real.exp L_cut / V1) * VR0 * (8 * (V1 + I_glob))) / (m : ℝ) + η / 4 := by
          dsimp [η_l1]
          field_simp [ne_of_gt hV1_pos, ne_of_gt hm_pos, ne_of_gt hCfac_pos]
        rw [heq_alg]
        linarith
      exact le_trans hdiv hrhs_div
    -- Send `m → ∞` (`m ≥ 1`) to conclude `∫_{BR0} |w x r0| = 0`!
    have hnn_lhs : 0 ≤ ∫ x in BR0, |w x r0| := integral_nonneg fun _ => abs_nonneg _
    refine le_antisymm ?_ hnn_lhs
    by_contra hgt
    replace hgt : 0 < ∫ x in BR0, |w x r0| := lt_of_not_ge hgt
    let C_top : ℝ := (2 * Real.exp L_cut / V1) * VR0 * (8 * (V1 + I_glob))
    obtain ⟨M_nat, hM_nat⟩ := exists_nat_gt (C_top / (∫ x in BR0, |w x r0|))
    let m : ℕ := M_nat + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le M_nat)
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
    have hlt_m : C_top / (∫ x in BR0, |w x r0|) < (m : ℝ) :=
      lt_trans hM_nat (by dsimp [m]; push_cast; linarith)
    have hlt_div : C_top / (m : ℝ) < ∫ x in BR0, |w x r0| := by
      have h1 := (div_lt_iff₀ hgt).mp hlt_m
      rw [div_lt_iff₀ hm_pos, mul_comm]
      exact h1
    exact not_lt_of_ge (h_for_m hm1) hlt_div
  -- Upgrade `∀ n : ℕ, ∫_{B(0, n + 1)} |w x r0| = 0` to `w · r0 =ᵐ 0` on `ℝ³`
  intro r0
  have hae_n : ∀ n : ℕ, ∀ᵐ x ∂volume,
      x ∈ Metric.ball (0 : Vec3) ((n : ℝ) + 1) → w x r0 = 0 := fun n => by
    have hi : IntegrableOn (fun x => |w x r0|)
        (Metric.ball (0 : Vec3) ((n : ℝ) + 1)) volume :=
      (((hw.1 r0).integrableOn_isCompact (isCompact_closedBall (0 : Vec3) ((n : ℝ) + 1))).mono_set
        Metric.ball_subset_closedBall).norm
    have hae_r : (fun x => |w x r0|) =ᵐ[volume.restrict (Metric.ball (0 : Vec3) ((n : ℝ) + 1))] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) hi).mp (hball_zero r0 n)
    have hae_mem := (ae_restrict_iff' measurableSet_ball).mp hae_r
    filter_upwards [hae_mem] with x hx hmem
    exact abs_eq_zero.mp (hx hmem)
  filter_upwards [ae_all_iff.mpr hae_n] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hmem : x ∈ Metric.ball (0 : Vec3) ((n : ℝ) + 1) := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith
  exact hx n hmem


/-! ### 4. Rellich precompactness, coercivity on `𝒢`, and Lax–Milgram existence -/

lemma norm_sq_toLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, pow_two]

lemma norm_pow6_toLp_six {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 6 μ) :
    ‖hf.toLp f‖ ^ 6 = ∫ x, (f x) ^ 6 ∂μ := by
  rw [Lp.norm_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 6, Nat.cast_ofNat,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg (by norm_num)]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => by positivity)
    (by simpa only [Pi.pow_def] using hf.aestronglyMeasurable.pow 6)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _)]
  congr 1
  have habs2 : |f x| ^ 2 = (f x) ^ 2 := sq_abs (f x)
  calc |f x| ^ 6 = (|f x| ^ 2) ^ 3 := by ring
    _ = (f x) ^ 6 := by rw [habs2]; ring

lemma memLp_two_ball_of_continuous {R : ℝ} {f : Vec3 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
  have hi : IntegrableOn (fun x => (f x) ^ 2) (Metric.ball (0 : Vec3) R) volume :=
    (((continuous_pow 2).comp hf).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
  refine (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable.restrict).mpr ?_
  exact hi.congr (Eventually.of_forall fun _ => by simp [Real.norm_eq_abs, sq_abs])

/-- Quantitative `L²(B(0, R))` Poincaré-mollifier approximation: for any `C¹` function `u : ℝ³ → ℝ`
with `∂_j u ∈ L²(ℝ³)`, `∫_{B(0, R)} (ρ_ε ⋆ u - u)² ≤ 3 ε² ∑_j ∫_{ℝ³} (∂_j u)²`. -/
lemma mollifyScalar3_sub_l2_le_grad {R ε : ℝ} (_hR : 0 < R) (hε : 0 < ε)
    {u : Vec3 → ℝ} (hu : ContDiff ℝ 1 u)
    (hdu2 : ∀ j : Fin 3, Integrable (fun y : Vec3 => (pderiv3 j u y) ^ 2) volume) :
    (∫ x in Metric.ball (0 : Vec3) R, (mollifyScalar3 ε u x - u x) ^ 2) ≤
      3 * ε ^ 2 * ∑ j : Fin 3, ∫ y : Vec3, (pderiv3 j u y) ^ 2 := by
  obtain ⟨_, _, _, _, _, _, hmol⟩ := mollifier3_properties
  obtain ⟨hρ_cd, hρ_cpt, hρ_nn, _, hρ_zero, _, hρ_int, hρ_one, _, _, _, _⟩ := hmol hε
  let BR : Set Vec3 := Metric.ball (0 : Vec3) R
  have hdu_cont : ∀ j : Fin 3, Continuous (pderiv3 j u) :=
    fun j => (contDiff_pderiv3 (n := 0) j hu).continuous
  let gsum : Vec3 → ℝ := fun y => ∑ j : Fin 3, (pderiv3 j u y) ^ 2
  have hgsum_cont : Continuous gsum :=
    continuous_finsetSum _ fun j _ => (continuous_pow 2).comp (hdu_cont j)
  have hgsum_int : Integrable gsum volume :=
    integrable_finsetSum Finset.univ fun j _ => hdu2 j
  -- Pointwise FTC bound `(u (x - t) - u x)² ≤ 3 ‖t‖² ∫_0^1 gsum (x - s • t) ds`
  have hftc_sq : ∀ x t : Vec3,
      (u (x - t) - u x) ^ 2 ≤
        3 * ‖t‖ ^ 2 * ∫ s in (0 : ℝ)..1, gsum (x - s • t) := by
    intro x t
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => u (x - τ • t))
          (-∑ j : Fin 3, t j * pderiv3 j u (x - s • t)) s := by
      intro s _
      have h1 : HasDerivAt (fun τ : ℝ => x - τ • t) (-t) s := by
        have hsm : HasDerivAt (fun τ : ℝ => τ • t) t s := by
          simpa using (hasDerivAt_id' s).smul_const t
        convert (hasDerivAt_const s x).sub hsm using 1
        simp
      have hdiff : DifferentiableAt ℝ u (x - s • t) := hu.differentiable one_ne_zero (x - s • t)
      have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s h1
      have heq : fderiv ℝ u (x - s • t) (-t) = -∑ j : Fin 3, t j * pderiv3 j u (x - s • t) := by
        rw [map_neg, fderiv_apply_eq_sum_pderiv3 t]
      rwa [heq] at hcomp
    have hcont_s : Continuous (fun s : ℝ => -∑ j : Fin 3, t j * pderiv3 j u (x - s • t)) :=
      (continuous_finsetSum _ fun j _ =>
        continuous_const.mul ((hdu_cont j).comp
          (continuous_const.sub (continuous_id.smul continuous_const)))).neg
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_s.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, sub_zero] at hint_eq
    have habs_diff : |u (x - t) - u x| ≤
        ‖t‖ * ∫ s in (0 : ℝ)..1, (∑ j : Fin 3, |pderiv3 j u (x - s • t)|) := by
      rw [← hint_eq]
      have hcs1 : Continuous (fun s : ℝ => ∑ j : Fin 3, t j * pderiv3 j u (x - s • t)) :=
        continuous_finsetSum _ fun j _ =>
          continuous_const.mul ((hdu_cont j).comp
            (continuous_const.sub (continuous_id.smul continuous_const)))
      have hcs2 : Continuous (fun s : ℝ => ‖t‖ * ∑ j : Fin 3, |pderiv3 j u (x - s • t)|) :=
        continuous_const.mul (continuous_finsetSum _ fun j _ =>
          ((hdu_cont j).comp (continuous_const.sub (continuous_id.smul continuous_const))).abs)
      rw [intervalIntegral.integral_neg, abs_neg]
      refine le_trans (intervalIntegral.abs_integral_le_integral_abs zero_le_one) ?_
      have hmono :
          (∫ s in (0 : ℝ)..1, |∑ j : Fin 3, t j * pderiv3 j u (x - s • t)|) ≤
            ∫ s in (0 : ℝ)..1, (‖t‖ * ∑ j : Fin 3, |pderiv3 j u (x - s • t)|) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          (hcs1.abs.intervalIntegrable 0 1) (hcs2.intervalIntegrable 0 1) fun s _ => ?_
        rw [Finset.mul_sum]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul]
        have htj : |t j| ≤ ‖t‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t j
        exact mul_le_mul_of_nonneg_right htj (abs_nonneg _)
      rwa [intervalIntegral.integral_const_mul] at hmono
    -- Square `habs_diff` and apply `(∫_0^1 h)² ≤ ∫_0^1 h²` and `(∑_{j : Fin 3} |a_j|)² ≤ 3 ∑ a_j²`
    let h_s : ℝ → ℝ := fun s => ∑ j : Fin 3, |pderiv3 j u (x - s • t)|
    have hhs_cont : Continuous h_s :=
      continuous_finsetSum _ fun j _ =>
        ((hdu_cont j).comp (continuous_const.sub (continuous_id.smul continuous_const))).abs
    let c : ℝ := ∫ s in (0 : ℝ)..1, h_s s
    have hc_sq : c ^ 2 ≤ ∫ s in (0 : ℝ)..1, (h_s s) ^ 2 := by
      have hpw : ∀ s : ℝ, 2 * c * h_s s ≤ c ^ 2 + (h_s s) ^ 2 := fun s => by
        nlinarith [sq_nonneg (h_s s - c)]
      have hint_l : IntervalIntegrable (fun s => 2 * c * h_s s) volume 0 1 :=
        (hhs_cont.const_mul (2 * c)).intervalIntegrable 0 1
      have hint_r : IntervalIntegrable (fun s => c ^ 2 + (h_s s) ^ 2) volume 0 1 :=
        (continuous_const.add ((continuous_pow 2).comp hhs_cont)).intervalIntegrable 0 1
      have hle := intervalIntegral.integral_mono zero_le_one hint_l hint_r hpw
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (f := fun _ => c ^ 2) (g := fun s => (h_s s) ^ 2)
          intervalIntegrable_const (((continuous_pow 2).comp hhs_cont).intervalIntegrable 0 1)] at hle
      have hconst1 : (∫ _s in (0 : ℝ)..1, c ^ 2) = c ^ 2 := by simp
      rw [hconst1] at hle
      change 2 * c * c ≤ c ^ 2 + ∫ s in (0 : ℝ)..1, (h_s s) ^ 2 at hle
      linarith
    have hhs2_le : (∫ s in (0 : ℝ)..1, (h_s s) ^ 2) ≤ 3 * ∫ s in (0 : ℝ)..1, gsum (x - s • t) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono zero_le_one
        (((continuous_pow 2).comp hhs_cont).intervalIntegrable 0 1)
        (((hgsum_cont.comp (continuous_const.sub
          (continuous_id.smul continuous_const))).const_mul 3).intervalIntegrable 0 1) fun s => ?_
      dsimp [h_s, gsum]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
        (fun _ => (1 : ℝ)) (fun j => |pderiv3 j u (x - s • t)|)
      simpa [sq_abs] using hcs
    have hsq_le : (u (x - t) - u x) ^ 2 ≤ (‖t‖ * c) ^ 2 := by
      have hc_nn : 0 ≤ c :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _
      have := pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
      rwa [sq_abs] at this
    calc (u (x - t) - u x) ^ 2 ≤ ‖t‖ ^ 2 * c ^ 2 := by linarith
      _ ≤ ‖t‖ ^ 2 * (3 * ∫ s in (0 : ℝ)..1, gsum (x - s • t)) :=
          mul_le_mul_of_nonneg_left (le_trans hc_sq hhs2_le) (sq_nonneg _)
      _ = 3 * ‖t‖ ^ 2 * ∫ s in (0 : ℝ)..1, gsum (x - s • t) := by ring
  -- Pointwise convolution square bound `(mollifyScalar3 ε u x - u x)² ≤ 3 ε² ∫_t ρ_ε(t) ∫_0^1 gsum(x - s•t)`
  let K_ray : Vec3 → Vec3 → ℝ := fun x t => ∫ s in (0 : ℝ)..1, gsum (x - s • t)
  have hKray_cont : Continuous (Function.uncurry K_ray) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : Vec3 × Vec3) (s : ℝ) => gsum (p.1 - s • p.2))
      (hgsum_cont.comp (continuous_fst.fst.sub (continuous_snd.smul continuous_fst.snd))) 0 1
  have hKray_nn : ∀ x t : Vec3, 0 ≤ K_ray x t := fun x t =>
    intervalIntegral.integral_nonneg zero_le_one fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hmoll_pw_sq : ∀ x : Vec3,
      (mollifyScalar3 ε u x - u x) ^ 2 ≤
        3 * ε ^ 2 * ∫ t : Vec3, mollifier3 ε t * K_ray x t := by
    intro x
    have hdiff_eq : mollifyScalar3 ε u x - u x =
        ∫ t : Vec3, mollifier3 ε t * (u (x - t) - u x) := by
      unfold mollifyScalar3
      rw [convolution_lsmul]
      simp_rw [smul_eq_mul]
      have hi1 : Integrable (fun t : Vec3 => mollifier3 ε t * u (x - t)) volume :=
        (hρ_cd.continuous.mul (hu.continuous.comp
          (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hρ_cpt.isCompact fun t ht => by
            simp [image_eq_zero_of_notMem_tsupport ht])
      have hi2 : Integrable (fun t : Vec3 => mollifier3 ε t * u x) volume :=
        hρ_int.mul_const (u x)
      have hconst_eq : u x = ∫ t : Vec3, mollifier3 ε t * u x := by
        rw [integral_mul_const, hρ_one, one_mul]
      conv_lhs => rhs; rw [hconst_eq]
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun t => by ring)
    let c : ℝ := ∫ t : Vec3, mollifier3 ε t * |u (x - t) - u x|
    have habs_le_c : |mollifyScalar3 ε u x - u x| ≤ c := by
      rw [hdiff_eq]
      calc |∫ t : Vec3, mollifier3 ε t * (u (x - t) - u x)|
          ≤ ∫ t : Vec3, ‖mollifier3 ε t * (u (x - t) - u x)‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun t : Vec3 => mollifier3 ε t * (u (x - t) - u x))
        _ = c := by
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            dsimp only; rw [norm_mul, Real.norm_of_nonneg (hρ_nn t), Real.norm_eq_abs]
    have hc_sq : c ^ 2 ≤ ∫ t : Vec3, mollifier3 ε t * (u (x - t) - u x) ^ 2 := by
      have hi_l : Integrable (fun t : Vec3 => mollifier3 ε t * (2 * c * |u (x - t) - u x|)) volume :=
        (hρ_cd.continuous.mul (continuous_const.mul ((hu.continuous.comp
          (continuous_const.sub continuous_id)).sub continuous_const).abs)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hρ_cpt.isCompact fun t ht => by
            simp [image_eq_zero_of_notMem_tsupport ht])
      have hi_r : Integrable (fun t : Vec3 => mollifier3 ε t * (c ^ 2 + (u (x - t) - u x) ^ 2)) volume :=
        (hρ_cd.continuous.mul (continuous_const.add ((continuous_pow 2).comp
          ((hu.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const)))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hρ_cpt.isCompact fun t ht => by
            simp [image_eq_zero_of_notMem_tsupport ht])
      have hi_sq : Integrable (fun t : Vec3 => mollifier3 ε t * (u (x - t) - u x) ^ 2) volume :=
        (hρ_cd.continuous.mul ((continuous_pow 2).comp
          ((hu.continuous.comp (continuous_const.sub continuous_id)).sub
            continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hρ_cpt.isCompact fun t ht => by
            simp [image_eq_zero_of_notMem_tsupport ht])
      have hle : (∫ t : Vec3, mollifier3 ε t * (2 * c * |u (x - t) - u x|)) ≤
          ∫ t : Vec3, mollifier3 ε t * (c ^ 2 + (u (x - t) - u x) ^ 2) := by
        refine integral_mono hi_l hi_r fun t => ?_
        refine mul_le_mul_of_nonneg_left ?_ (hρ_nn t)
        have hsq : 0 ≤ (|u (x - t) - u x| - c) ^ 2 := sq_nonneg _
        have habs2 : |u (x - t) - u x| ^ 2 = (u (x - t) - u x) ^ 2 := sq_abs _
        nlinarith
      have hL : (∫ t : Vec3, mollifier3 ε t * (2 * c * |u (x - t) - u x|)) = 2 * c * c := by
        have hfn : (fun t : Vec3 => mollifier3 ε t * (2 * c * |u (x - t) - u x|)) =
            fun t : Vec3 => (2 * c) * (mollifier3 ε t * |u (x - t) - u x|) := by
          ext t; ring
        rw [hfn, integral_const_mul]
      have hR : (∫ t : Vec3, mollifier3 ε t * (c ^ 2 + (u (x - t) - u x) ^ 2)) =
          c ^ 2 + ∫ t : Vec3, mollifier3 ε t * (u (x - t) - u x) ^ 2 := by
        have hfn : (fun t : Vec3 => mollifier3 ε t * (c ^ 2 + (u (x - t) - u x) ^ 2)) =
            fun t : Vec3 => mollifier3 ε t * c ^ 2 + mollifier3 ε t * (u (x - t) - u x) ^ 2 := by
          ext t; ring
        rw [hfn, integral_add (hρ_int.mul_const (c ^ 2)) hi_sq, integral_mul_const, hρ_one, one_mul]
      linarith
    have hi_sq : Integrable (fun t : Vec3 => mollifier3 ε t * (u (x - t) - u x) ^ 2) volume :=
      (hρ_cd.continuous.mul ((continuous_pow 2).comp
        ((hu.continuous.comp (continuous_const.sub continuous_id)).sub
          continuous_const))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hρ_cpt.isCompact fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport ht])
    have hi_K : Integrable (fun t : Vec3 => mollifier3 ε t * (3 * ε ^ 2 * K_ray x t)) volume :=
      (hρ_cd.continuous.mul (continuous_const.mul
        (hKray_cont.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hρ_cpt.isCompact fun t ht => by
          simp [image_eq_zero_of_notMem_tsupport ht])
    have hK_le :
        (∫ t : Vec3, mollifier3 ε t * (u (x - t) - u x) ^ 2) ≤
          3 * ε ^ 2 * ∫ t : Vec3, mollifier3 ε t * K_ray x t := by
      have hfn : (fun t : Vec3 => mollifier3 ε t * (3 * ε ^ 2 * K_ray x t)) =
          fun t : Vec3 => (3 * ε ^ 2) * (mollifier3 ε t * K_ray x t) := by
        ext t; ring
      calc (∫ t : Vec3, mollifier3 ε t * (u (x - t) - u x) ^ 2)
          ≤ ∫ t : Vec3, mollifier3 ε t * (3 * ε ^ 2 * K_ray x t) := by
            refine integral_mono hi_sq hi_K fun t => ?_
            by_cases ht : ε ≤ ‖t‖
            · rw [hρ_zero t (by linarith), zero_mul, zero_mul]
            · replace ht : ‖t‖ < ε := lt_of_not_ge ht
              refine mul_le_mul_of_nonneg_left ?_ (hρ_nn t)
              exact le_trans (hftc_sq x t)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg t) (le_of_lt ht) 2)
                    (by norm_num))
                  (hKray_nn x t))
        _ = 3 * ε ^ 2 * ∫ t : Vec3, mollifier3 ε t * K_ray x t := by
            rw [hfn, integral_const_mul]
    have hsq_c : (mollifyScalar3 ε u x - u x) ^ 2 ≤ c ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) habs_le_c 2
      rwa [sq_abs] at this
    exact le_trans hsq_c (le_trans hc_sq hK_le)
  -- Integrate `hmoll_pw_sq` over `x ∈ BR` and swap `(x ∈ BR)` inside `t` and `s ∈ Ioc 0 1`!
  let Bε : Set Vec3 := Metric.closedBall (0 : Vec3) ε
  have hρ_supp_Bε : ∀ t : Vec3, t ∉ Bε → mollifier3 ε t = 0 := fun t ht => by
    simp only [Bε, Metric.mem_closedBall, dist_zero_right, not_le] at ht
    exact hρ_zero t (by linarith)
  have heq_Bε : ∀ x : Vec3,
      (∫ t : Vec3, mollifier3 ε t * K_ray x t) =
      ∫ t in Bε, mollifier3 ε t * K_ray x t := fun x => by
    rw [← integral_indicator measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : t ∈ Bε
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]; dsimp only; rw [hρ_supp_Bε t ht, zero_mul]
  let μx : Measure Vec3 := volume.restrict BR
  let μt : Measure Vec3 := volume.restrict Bε
  have hc_xt : Continuous (fun p : Vec3 × Vec3 => mollifier3 ε p.2 * K_ray p.1 p.2) :=
    (hρ_cd.continuous.comp continuous_snd).mul hKray_cont
  have hprod_xt : Integrable (fun p : Vec3 × Vec3 => mollifier3 ε p.2 * K_ray p.1 p.2)
      (μx.prod μt) := by
    dsimp only [μx, μt]
    rw [Measure.prod_restrict]
    have : IsFiniteMeasure ((volume : Measure (Vec3 × Vec3)).restrict (BR ×ˢ Bε)) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_ball_lt_top measure_closedBall_lt_top
    obtain ⟨M_xt, hM_xt⟩ :=
      ((isCompact_closedBall (0 : Vec3) R).prod
        (isCompact_closedBall (0 : Vec3) ε)).exists_bound_of_continuousOn hc_xt.continuousOn
    refine (integrable_const (max M_xt 0)).mono' hc_xt.aestronglyMeasurable ?_
    exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_closedBall) fun p hp =>
      le_trans (hM_xt p ⟨Metric.ball_subset_closedBall hp.1, hp.2⟩) (le_max_left _ _)
  have hlhs_BR : IntegrableOn (fun x : Vec3 => (mollifyScalar3 ε u x - u x) ^ 2) BR volume :=
    (((continuous_pow 2).comp ((mollifyScalar3_contDiff hε hu.continuous.locallyIntegrable).continuous.sub
      hu.continuous)).locallyIntegrable.integrableOn_isCompact
      (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
  have hrhs_BR : IntegrableOn
      (fun x : Vec3 => 3 * ε ^ 2 * ∫ t : Vec3, mollifier3 ε t * K_ray x t) BR volume := by
    simp_rw [heq_Bε]
    exact (hprod_xt.integral_prod_left).const_mul (3 * ε ^ 2)
  have hKray_x_le : ∀ t : Vec3,
      (∫ x in BR, K_ray x t) ≤ ∫ y : Vec3, gsum y := by
    intro t
    dsimp only [K_ray]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    let μs : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    have hc_xs : Continuous (fun p : Vec3 × ℝ => gsum (p.1 - p.2 • t)) :=
      hgsum_cont.comp (continuous_fst.sub (continuous_snd.smul continuous_const))
    have hprod_xs : Integrable (fun p : Vec3 × ℝ => gsum (p.1 - p.2 • t)) (μx.prod μs) := by
      dsimp only [μx, μs]
      rw [Measure.prod_restrict]
      have : IsFiniteMeasure
          ((volume : Measure (Vec3 × ℝ)).restrict (BR ×ˢ Set.Ioc (0 : ℝ) 1)) := by
        refine ⟨?_⟩
        rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_ball_lt_top measure_Ioc_lt_top
      obtain ⟨M_xs, hM_xs⟩ :=
        ((isCompact_closedBall (0 : Vec3) R).prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn hc_xs.continuousOn
      refine (integrable_const (max M_xs 0)).mono' hc_xs.aestronglyMeasurable ?_
      exact ae_restrict_of_forall_mem (measurableSet_ball.prod measurableSet_Ioc) fun p hp =>
        le_trans (hM_xs p ⟨Metric.ball_subset_closedBall hp.1,
          Set.Ioc_subset_Icc_self hp.2⟩) (le_max_left _ _)
    rw [MeasureTheory.integral_integral_swap hprod_xs]
    have hconst_s : IntegrableOn (fun _ : ℝ => ∫ y : Vec3, gsum y) (Set.Ioc (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    calc (∫ s in Set.Ioc (0 : ℝ) 1, ∫ x in BR, gsum (x - s • t))
        ≤ ∫ _s in Set.Ioc (0 : ℝ) 1, (∫ y : Vec3, gsum y) := by
          refine setIntegral_mono_on hprod_xs.integral_prod_right hconst_s measurableSet_Ioc
            fun s _ => ?_
          have hg_shift : Integrable (fun x : Vec3 => gsum (x - s • t)) volume :=
            hgsum_int.comp_sub_right (s • t)
          calc (∫ x in BR, gsum (x - s • t))
              ≤ ∫ x : Vec3, gsum (x - s • t) :=
                setIntegral_le_integral hg_shift
                  (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            _ = ∫ y : Vec3, gsum y := integral_sub_right_eq_self gsum (s • t)
      _ = ∫ y : Vec3, gsum y := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc]
          simp
  have hswap_xt :
      (∫ x in BR, ∫ t : Vec3, mollifier3 ε t * K_ray x t) ≤ ∫ y : Vec3, gsum y := by
    simp_rw [heq_Bε]
    rw [show (∫ x in BR, ∫ t in Bε, mollifier3 ε t * K_ray x t) =
        ∫ t in Bε, ∫ x in BR, mollifier3 ε t * K_ray x t from
        MeasureTheory.integral_integral_swap hprod_xt]
    calc (∫ t in Bε, ∫ x in BR, mollifier3 ε t * K_ray x t)
        ≤ ∫ t in Bε, mollifier3 ε t * (∫ y : Vec3, gsum y) := by
          refine setIntegral_mono_on hprod_xt.integral_prod_right
            (hρ_int.mul_const _).integrableOn measurableSet_closedBall fun t _ => ?_
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hKray_x_le t) (hρ_nn t)
      _ ≤ ∫ t : Vec3, mollifier3 ε t * (∫ y : Vec3, gsum y) :=
          setIntegral_le_integral (hρ_int.mul_const _)
            (Eventually.of_forall fun t =>
              mul_nonneg (hρ_nn t) (integral_nonneg fun _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = ∫ y : Vec3, gsum y := by rw [integral_mul_const, hρ_one, one_mul]
  have hgsum_eq : (∫ y : Vec3, gsum y) = ∑ j : Fin 3, ∫ y : Vec3, (pderiv3 j u y) ^ 2 :=
    integral_finsetSum Finset.univ fun j _ => hdu2 j
  calc (∫ x in BR, (mollifyScalar3 ε u x - u x) ^ 2)
      ≤ ∫ x in BR, (3 * ε ^ 2 * ∫ t : Vec3, mollifier3 ε t * K_ray x t) :=
        setIntegral_mono hlhs_BR hrhs_BR hmoll_pw_sq
    _ = 3 * ε ^ 2 * ∫ x in BR, ∫ t : Vec3, mollifier3 ε t * K_ray x t := integral_const_mul _ _
    _ ≤ 3 * ε ^ 2 * ∫ y : Vec3, gsum y :=
        mul_le_mul_of_nonneg_left hswap_xt (by positivity)
    _ = 3 * ε ^ 2 * ∑ j : Fin 3, ∫ y : Vec3, (pderiv3 j u y) ^ 2 := by rw [hgsum_eq]

/-- Rellich–Kondrachov total boundedness in `L²(B(0, R))` via Friedrichs mollifiers and finite
compact-box nets: any sequence `u : ℕ → ℝ³ → ℝ` of `C¹` functions with uniformly bounded
`L⁶(ℝ³)` and `L²(ℝ³)` gradient energies has totally bounded image in `L²(B(0, R))`. -/
lemma rellich_totallyBounded_ball {R B6 B2 : ℝ} (hR : 0 < R) (hB6 : 0 ≤ B6) (hB2 : 0 ≤ B2)
    {u : ℕ → Vec3 → ℝ}
    (hu_cd : ∀ n : ℕ, ContDiff ℝ 1 (u n))
    (hu6_int : ∀ n : ℕ, Integrable (fun x : Vec3 => (u n x) ^ 6) volume)
    (hu6_bd : ∀ n : ℕ, (∫ x : Vec3, (u n x) ^ 6) ≤ B6)
    (hdu2_int : ∀ (n : ℕ) (j : Fin 3), Integrable (fun x : Vec3 => (pderiv3 j (u n) x) ^ 2) volume)
    (hdu2_bd : ∀ n : ℕ, (∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (u n) x) ^ 2) ≤ B2) :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    TotallyBounded
      (Set.range fun n : ℕ =>
        (memLp_two_ball_of_continuous (R := R) (hu_cd n).continuous).toLp (u n)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let BR : Set Vec3 := Metric.ball (0 : Vec3) R
  let μR : Measure Vec3 := volume.restrict BR
  let VR : ℝ := (volume BR).toReal
  have hVR_nn : 0 ≤ VR := ENNReal.toReal_nonneg
  let U : ℕ → Lp ℝ 2 μR := fun n =>
    (memLp_two_ball_of_continuous (R := R) (hu_cd n).continuous).toLp (u n)
  rw [Metric.totallyBounded_iff]
  intro δ hδ
  -- Step 1: Pick mollification scale `ε > 0` so `‖u_n - ρ_ε ⋆ u_n‖_{L²(BR)} < δ / 3`
  let ε : ℝ := (δ / 6) / (Real.sqrt (3 * B2 + 1) + 1)
  have hε_pos : 0 < ε := div_pos (by positivity) (by positivity)
  have h3B2_ε : 3 * ε ^ 2 * B2 < (δ / 3) ^ 2 := by
    have hden_ge : Real.sqrt (3 * B2 + 1) < Real.sqrt (3 * B2 + 1) + 1 := by linarith
    have hden_pos : 0 < Real.sqrt (3 * B2 + 1) + 1 := by positivity
    have hsq_den : 3 * B2 + 1 < (Real.sqrt (3 * B2 + 1) + 1) ^ 2 := by
      have hp := pow_lt_pow_left₀ hden_ge (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hp
    have hε2 : ε ^ 2 * (3 * B2 + 1) < (δ / 6) ^ 2 := by
      dsimp [ε]
      rw [div_pow, div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos hden_pos)]
      exact mul_lt_mul_of_pos_left hsq_den (sq_pos_of_pos (by positivity : 0 < δ / 6))
    have hle1 : 3 * ε ^ 2 * B2 ≤ ε ^ 2 * (3 * B2 + 1) := by nlinarith [sq_nonneg ε]
    have hlt2 : (δ / 6) ^ 2 < (δ / 3) ^ 2 := by nlinarith
    linarith
  let v : ℕ → Vec3 → ℝ := fun n => mollifyScalar3 ε (u n)
  have hv_cd : ∀ n : ℕ, ContDiff ℝ (⊤ : ℕ∞) (v n) :=
    fun n => mollifyScalar3_contDiff hε_pos (hu_cd n).continuous.locallyIntegrable
  let V : ℕ → Lp ℝ 2 μR := fun n =>
    (memLp_two_ball_of_continuous (R := R) (hv_cd n).continuous).toLp (v n)
  have hdist_UV : ∀ n : ℕ, dist (U n) (V n) < δ / 3 := by
    intro n
    rw [dist_eq_norm]
    have hsub_mem : MemLp (fun x => u n x - v n x) 2 μR :=
      (memLp_two_ball_of_continuous (R := R) (hu_cd n).continuous).sub
        (memLp_two_ball_of_continuous (R := R) (hv_cd n).continuous)
    have htoLp_sub : U n - V n = hsub_mem.toLp (fun x => u n x - v n x) := by
      dsimp [U, V]; rw [← MemLp.toLp_sub]; rfl
    rw [htoLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_two,
      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 3)]
    refine Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) ?_
    have heq_rev : (∫ x in BR, (u n x - v n x) ^ 2) = ∫ x in BR, (v n x - u n x) ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun _ => by ring)
    rw [heq_rev]
    exact lt_of_le_of_lt (mollifyScalar3_sub_l2_le_grad hR hε_pos (hu_cd n) (hdu2_int n))
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hdu2_bd n) (by positivity)) h3B2_ε)
  -- Step 2: Uniform `C⁰` and Lipschitz bounds on `v n = ρ_ε ⋆ u_n`
  obtain ⟨C0, C1, _, hC0_pos, hC1_pos, _, hmol⟩ := mollifier3_properties
  obtain ⟨hρ_cd, hρ_cpt, hρ_nn, _, hρ_zero, _, _, _, hρ_bd, hdρ_zero, hdρ_bd, _⟩ := hmol hε_pos
  let Bε_set : Set Vec3 := Metric.ball (0 : Vec3) ε
  let Vε : ℝ := (volume Bε_set).toReal
  have hVε_nn : 0 ≤ Vε := ENNReal.toReal_nonneg
  let M_v : ℝ := (C0 / ε ^ 3) * (Vε + B6)
  let L_d : ℝ := (C1 / ε ^ 4) * (Vε + B6)
  have hMv_nn : 0 ≤ M_v := by dsimp [M_v]; positivity
  have hLd_nn : 0 ≤ L_d := by dsimp [L_d]; positivity
  have hu_ball_l1 : ∀ (n : ℕ) (x : Vec3),
      (∫ t in Bε_set, |u n (x - t)|) ≤ Vε + B6 := by
    intro n x
    have hu6_shift : Integrable (fun t : Vec3 => (u n (x - t)) ^ 6) volume :=
      (hu6_int n).comp_sub_left x
    have hconst_ε : IntegrableOn (fun _ : Vec3 => (1 : ℝ)) Bε_set volume :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hlhs_ε : IntegrableOn (fun t : Vec3 => |u n (x - t)|) Bε_set volume :=
      ((((hu_cd n).continuous.comp (continuous_const.sub continuous_id)).abs).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) ε)).mono_set Metric.ball_subset_closedBall
    calc (∫ t in Bε_set, |u n (x - t)|)
        ≤ ∫ t in Bε_set, ((1 : ℝ) + (u n (x - t)) ^ 6) := by
          refine setIntegral_mono hlhs_ε (hconst_ε.add hu6_shift.integrableOn) fun t => ?_
          simpa using abs_le_inv_add_pow5_mul_pow6 (u n (x - t)) zero_lt_one
      _ = Vε + ∫ t in Bε_set, (u n (x - t)) ^ 6 := by
          rw [integral_add hconst_ε hu6_shift.integrableOn, setIntegral_const,
            smul_eq_mul, mul_one, Measure.real_def]
      _ ≤ Vε + B6 := by
          refine add_le_add (le_refl _) ?_
          calc (∫ t in Bε_set, (u n (x - t)) ^ 6)
              ≤ ∫ t : Vec3, (u n (x - t)) ^ 6 :=
                setIntegral_le_integral hu6_shift (Eventually.of_forall fun _ => by positivity)
            _ = ∫ y : Vec3, (u n y) ^ 6 :=
                integral_sub_left_eq_self (fun y => (u n y) ^ 6) volume x
            _ ≤ B6 := hu6_bd n
  have hv_bd : ∀ (n : ℕ) (x : Vec3), |v n x| ≤ M_v := by
    intro n x
    dsimp only [v, mollifyScalar3]
    rw [convolution_lsmul]
    simp_rw [smul_eq_mul]
    have hsupp_eq :
        (∫ t : Vec3, mollifier3 ε t * u n (x - t)) =
        ∫ t in Bε_set, mollifier3 ε t * u n (x - t) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Bε_set
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; dsimp only
        simp only [Bε_set, Metric.mem_ball, dist_zero_right, not_lt] at ht
        rw [hρ_zero t (by linarith), zero_mul]
    rw [hsupp_eq]
    have hlhs_ε : IntegrableOn (fun t : Vec3 => |u n (x - t)|) Bε_set volume :=
      ((((hu_cd n).continuous.comp (continuous_const.sub continuous_id)).abs).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) ε)).mono_set Metric.ball_subset_closedBall
    have hprod_ε : IntegrableOn (fun t : Vec3 => mollifier3 ε t * |u n (x - t)|) Bε_set volume :=
      (((hρ_cd.continuous.mul (((hu_cd n).continuous.comp
        (continuous_const.sub continuous_id)).abs)).locallyIntegrable).integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) ε)).mono_set Metric.ball_subset_closedBall
    calc |∫ t in Bε_set, mollifier3 ε t * u n (x - t)|
        ≤ ∫ t in Bε_set, ‖mollifier3 ε t * u n (x - t)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict Bε_set)
              (fun t : Vec3 => mollifier3 ε t * u n (x - t))
      _ = ∫ t in Bε_set, mollifier3 ε t * |u n (x - t)| := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only; rw [norm_mul, Real.norm_of_nonneg (hρ_nn t), Real.norm_eq_abs]
      _ ≤ ∫ t in Bε_set, (C0 / ε ^ 3) * |u n (x - t)| :=
          setIntegral_mono hprod_ε (hlhs_ε.const_mul _) fun t =>
            mul_le_mul_of_nonneg_right (hρ_bd t) (abs_nonneg _)
      _ = (C0 / ε ^ 3) * ∫ t in Bε_set, |u n (x - t)| := integral_const_mul _ _
      _ ≤ M_v := mul_le_mul_of_nonneg_left (hu_ball_l1 n x) (by positivity)
  have hdv_bd : ∀ (n : ℕ) (i : Fin 3) (x : Vec3), |pderiv3 i (v n) x| ≤ L_d := by
    intro n i x
    dsimp only [v]
    rw [pderiv3_mollifyScalar3 i hε_pos (hu_cd n).continuous.locallyIntegrable x,
      convolution_lsmul]
    simp_rw [smul_eq_mul]
    have hdρ_cd : Continuous (pderiv3 i (mollifier3 ε)) :=
      (contDiff_pderiv3 (n := 0) i (hρ_cd.of_le (by simp))).continuous
    have hsupp_eq :
        (∫ t : Vec3, pderiv3 i (mollifier3 ε) t * u n (x - t)) =
        ∫ t in Bε_set, pderiv3 i (mollifier3 ε) t * u n (x - t) := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Bε_set
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; dsimp only
        simp only [Bε_set, Metric.mem_ball, dist_zero_right, not_lt] at ht
        rw [hdρ_zero i t (by linarith), zero_mul]
    rw [hsupp_eq]
    have hlhs_ε : IntegrableOn (fun t : Vec3 => |u n (x - t)|) Bε_set volume :=
      ((((hu_cd n).continuous.comp (continuous_const.sub continuous_id)).abs).locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) ε)).mono_set Metric.ball_subset_closedBall
    have hprod_ε : IntegrableOn
        (fun t : Vec3 => |pderiv3 i (mollifier3 ε) t| * |u n (x - t)|) Bε_set volume :=
      (((hdρ_cd.abs.mul (((hu_cd n).continuous.comp
        (continuous_const.sub continuous_id)).abs)).locallyIntegrable).integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) ε)).mono_set Metric.ball_subset_closedBall
    calc |∫ t in Bε_set, pderiv3 i (mollifier3 ε) t * u n (x - t)|
        ≤ ∫ t in Bε_set, ‖pderiv3 i (mollifier3 ε) t * u n (x - t)‖ := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict Bε_set)
              (fun t : Vec3 => pderiv3 i (mollifier3 ε) t * u n (x - t))
      _ = ∫ t in Bε_set, |pderiv3 i (mollifier3 ε) t| * |u n (x - t)| := by
          refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          dsimp only; rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ∫ t in Bε_set, (C1 / ε ^ 4) * |u n (x - t)| :=
          setIntegral_mono hprod_ε (hlhs_ε.const_mul _) fun t =>
            mul_le_mul_of_nonneg_right (hdρ_bd i t) (abs_nonneg _)
      _ = (C1 / ε ^ 4) * ∫ t in Bε_set, |u n (x - t)| := integral_const_mul _ _
      _ ≤ L_d := mul_le_mul_of_nonneg_left (hu_ball_l1 n x) (by positivity)
  have hv_lip : ∀ (n : ℕ) (x y : Vec3), |v n x - v n y| ≤ (3 * L_d) * ‖x - y‖ := by
    intro n x y
    have hcd1 : ContDiff ℝ 1 (v n) := (hv_cd n).of_le (by simp)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun τ : ℝ => v n (y + τ • (x - y)))
          (∑ i : Fin 3, (x - y) i * pderiv3 i (v n) (y + s • (x - y))) s := by
      intro s _
      have h1 : HasDerivAt (fun τ : ℝ => y + τ • (x - y)) (x - y) s := by
        have hsm : HasDerivAt (fun τ : ℝ => τ • (x - y)) (x - y) s := by
          simpa using (hasDerivAt_id' s).smul_const (x - y)
        exact hsm.const_add y
      have hcomp := (hcd1.differentiable one_ne_zero (y + s • (x - y))).hasFDerivAt.comp_hasDerivAt s h1
      rwa [fderiv_apply_eq_sum_pderiv3 (x - y)] at hcomp
    have hcs : Continuous (fun s : ℝ =>
        ∑ i : Fin 3, (x - y) i * pderiv3 i (v n) (y + s • (x - y))) :=
      continuous_finsetSum _ fun i _ =>
        continuous_const.mul ((contDiff_pderiv3 (n := 0) i hcd1).continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const)))
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcs.intervalIntegrable 0 1)
    simp only [one_smul, zero_smul, add_zero, add_sub_cancel] at hint_eq
    rw [← hint_eq]
    refine le_trans (intervalIntegral.abs_integral_le_integral_abs zero_le_one) ?_
    calc (∫ s in (0 : ℝ)..1, |∑ i : Fin 3, (x - y) i * pderiv3 i (v n) (y + s • (x - y))|)
        ≤ ∫ _s in (0 : ℝ)..1, ((3 * L_d) * ‖x - y‖) := by
          refine intervalIntegral.integral_mono zero_le_one
            (hcs.abs.intervalIntegrable 0 1) intervalIntegrable_const fun s => ?_
          have hstep : |∑ i : Fin 3, (x - y) i * pderiv3 i (v n) (y + s • (x - y))| ≤
              ∑ _i : Fin 3, ‖x - y‖ * L_d := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
            rw [abs_mul]
            have hc_le : |(x - y) i| ≤ ‖x - y‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
            exact mul_le_mul hc_le (hdv_bd n i _) (abs_nonneg _) (norm_nonneg _)
          refine le_trans hstep ?_
          simp; ring_nf; exact le_refl _
      _ = (3 * L_d) * ‖x - y‖ := by simp
  -- Step 3: Finite spatial net on `closedBall 0 R` + finite box net on `[-M_v, M_v]^F`
  let η_sup : ℝ := (δ / 3) / (4 * (Real.sqrt (VR + 1) + 1))
  have hηsup_pos : 0 < η_sup := div_pos (by positivity) (by positivity)
  let η_pt : ℝ := η_sup / (3 * L_d + 1)
  have hηpt_pos : 0 < η_pt := div_pos hηsup_pos (by positivity)
  obtain ⟨t_pts, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall (0 : Vec3) R).totallyBounded η_pt hηpt_pos
  let F : Finset Vec3 := ht_fin.toFinset
  let Box : Set (F → ℝ) := Set.pi Set.univ fun _ : F => Set.Icc (-M_v) M_v
  have hBox_cpt : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨c_box, hc_fin, hc_cov⟩ :=
    Metric.totallyBounded_iff.mp hBox_cpt.totallyBounded η_sup hηsup_pos
  let evalF : ℕ → (F → ℝ) := fun n p => v n p.1
  have heval_mem : ∀ n : ℕ, evalF n ∈ Box := fun n p _ => abs_le.mp (hv_bd n p.1)
  -- For each inhabited box ball `{c ∈ c_box | ∃ n, dist (evalF n) c < η_sup}`, choose one witness `U n_c`
  let inhab : Set (F → ℝ) := {c ∈ c_box | ∃ n : ℕ, dist (evalF n) c < η_sup}
  have hinhab_fin : inhab.Finite := hc_fin.subset fun _ hc => hc.1
  classical
  let witnessIdx : inhab → ℕ := fun c => Classical.choose c.2.2
  have hwitness_dist : ∀ c : inhab, dist (evalF (witnessIdx c)) c.1 < η_sup :=
    fun c => Classical.choose_spec c.2.2
  let centers : Set (Lp ℝ 2 μR) := Set.range fun c : inhab => U (witnessIdx c)
  have : Finite inhab := hinhab_fin.to_subtype
  refine ⟨centers, Set.finite_range _, ?_⟩
  rintro _ ⟨n, rfl⟩
  obtain ⟨c, hc_mem, hnc_dist⟩ := Set.mem_iUnion₂.mp (hc_cov (heval_mem n))
  rw [Metric.mem_ball] at hnc_dist
  let c_sub : inhab := ⟨c, hc_mem, ⟨n, hnc_dist⟩⟩
  let m : ℕ := witnessIdx c_sub
  refine Set.mem_iUnion₂.mpr ⟨U m, ⟨c_sub, rfl⟩, ?_⟩
  rw [Metric.mem_ball]
  -- Pointwise bound `|v n x - v m x| < 4 * η_sup` for all `x ∈ BR`
  have hpw_vm : ∀ x ∈ BR, |v n x - v m x| ≤ 4 * η_sup := by
    intro x hx
    obtain ⟨p, hp_mem, hxp⟩ := Set.mem_iUnion₂.mp (ht_cov (Metric.ball_subset_closedBall hx))
    rw [Metric.mem_ball, dist_eq_norm] at hxp
    let pF : F := ⟨p, ht_fin.mem_toFinset.mpr hp_mem⟩
    have h1 : |v n x - v n p| ≤ η_sup := by
      calc |v n x - v n p| ≤ (3 * L_d) * ‖x - p‖ := hv_lip n x p
        _ ≤ (3 * L_d + 1) * η_pt :=
            mul_le_mul (by linarith) (le_of_lt hxp) (norm_nonneg _) (by positivity)
        _ = η_sup := by dsimp [η_pt]; field_simp [show 3 * L_d + 1 ≠ 0 by positivity]
    have h3 : |v m p - v m x| ≤ η_sup := by
      rw [abs_sub_comm]
      calc |v m x - v m p| ≤ (3 * L_d) * ‖x - p‖ := hv_lip m x p
        _ ≤ (3 * L_d + 1) * η_pt :=
            mul_le_mul (by linarith) (le_of_lt hxp) (norm_nonneg _) (by positivity)
        _ = η_sup := by dsimp [η_pt]; field_simp [show 3 * L_d + 1 ≠ 0 by positivity]
    have h2 : |v n p - v m p| ≤ 2 * η_sup := by
      have ha : |evalF n pF - c pF| < η_sup :=
        lt_of_le_of_lt (dist_le_pi_dist (evalF n) c pF) hnc_dist
      have hb : |evalF m pF - c pF| < η_sup :=
        lt_of_le_of_lt (dist_le_pi_dist (evalF m) c pF) (hwitness_dist c_sub)
      dsimp [evalF, pF] at ha hb
      have htri := abs_sub_le (v n p) (c pF) (v m p)
      rw [abs_sub_comm (c pF) (v m p)] at htri
      linarith
    have htri1 := abs_sub_le (v n x) (v n p) (v m x)
    have htri2 := abs_sub_le (v n p) (v m p) (v m x)
    linarith
  have hdist_VV : dist (V n) (V m) < δ / 3 := by
    rw [dist_eq_norm]
    have hsub_mem : MemLp (fun x => v n x - v m x) 2 μR :=
      (memLp_two_ball_of_continuous (R := R) (hv_cd n).continuous).sub
        (memLp_two_ball_of_continuous (R := R) (hv_cd m).continuous)
    have htoLp_sub : V n - V m = hsub_mem.toLp (fun x => v n x - v m x) := by
      dsimp [V]; rw [← MemLp.toLp_sub]; rfl
    rw [htoLp_sub, ← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp_two]
    have hint_le : (∫ x in BR, (v n x - v m x) ^ 2) ≤ VR * (4 * η_sup) ^ 2 := by
      have hl : IntegrableOn (fun x => (v n x - v m x) ^ 2) BR volume :=
        (((continuous_pow 2).comp ((hv_cd n).continuous.sub
          (hv_cd m).continuous)).locallyIntegrable.integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) R)).mono_set Metric.ball_subset_closedBall
      calc (∫ x in BR, (v n x - v m x) ^ 2)
          ≤ ∫ _x in BR, (4 * η_sup) ^ 2 := by
            refine setIntegral_mono_on hl (integrableOn_const (hs := measure_ball_lt_top.ne))
              measurableSet_ball fun x hx => ?_
            have := pow_le_pow_left₀ (abs_nonneg _) (hpw_vm x hx) 2
            rwa [sq_abs] at this
        _ = VR * (4 * η_sup) ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]
    have hlt_sq : VR * (4 * η_sup) ^ 2 < (δ / 3) ^ 2 := by
      have hden_pos : 0 < Real.sqrt (VR + 1) + 1 := by positivity
      have hVR_lt : VR < (Real.sqrt (VR + 1) + 1) ^ 2 := by
        have h1 : Real.sqrt (VR + 1) < Real.sqrt (VR + 1) + 1 := by linarith
        have hp := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        rw [Real.sq_sqrt (by positivity)] at hp
        linarith
      have h4η : (4 * η_sup) ^ 2 = (δ / 3) ^ 2 / (Real.sqrt (VR + 1) + 1) ^ 2 := by
        dsimp [η_sup]; field_simp [ne_of_gt hden_pos]
      rw [h4η, mul_div_assoc', div_lt_iff₀ (sq_pos_of_pos hden_pos)]
      have := mul_lt_mul_of_pos_left hVR_lt (sq_pos_of_pos (show 0 < δ / 3 by positivity))
      linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ δ / 3)]
    exact Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) (lt_of_le_of_lt hint_le hlt_sq)
  have htri1 := dist_triangle (U n) (V n) (U m)
  have htri2 := dist_triangle (V n) (V m) (U m)
  have hUmVm : dist (V m) (U m) < δ / 3 := by rw [dist_comm]; exact hdist_UV m
  linarith [hdist_UV n]


private lemma continuous_connMat_mulVec3 {g0 k0 : Sym2Field3} {u : SpinorField3}
    (hcd_M : ∀ (j : Fin 3) (r s : Fin 8), ContDiff ℝ 2 (fun x => senWittenConnMat3 g0 k0 x j r s))
    (hu_cont : ∀ r : Fin 8, Continuous (fun x => u x r)) (j : Fin 3) (r : Fin 8) :
    Continuous (fun x : Vec3 => (senWittenConnMat3 g0 k0 x j).mulVec (u x) r) := by
  unfold Matrix.mulVec dotProduct
  exact continuous_finsetSum Finset.univ fun s _ => (hcd_M j r s).continuous.mul (hu_cont s)

private lemma coercive_interior_mass_lower_bound
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {u : ℕ → SpinorField3}
    (hu_cd : ∀ (n : ℕ) (r : Fin 8), ContDiff ℝ 2 (fun x => u n x r))
    (hu_cpt : ∀ (n : ℕ) (r : Fin 8), HasCompactSupport (fun x => u n x r))
    (hu_grad1 : ∀ n : ℕ,
      (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) = 1)
    (hu_dirac : ∀ n : ℕ,
      (∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 (u n) x) (senWittenDirac3 g0 k0 (u n) x)) <
        1 / ((n : ℝ) + 1) ^ 2) :
    (∀ (n : ℕ) (r : Fin 8) (j : Fin 3),
      Integrable (fun x : Vec3 => (pderiv3 j (fun y => u n y r) x) ^ 2) volume) ∧
    (∀ (n : ℕ) (r : Fin 8),
      (∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) ≤ 1) ∧
    (∀ (n : ℕ) (r : Fin 8),
      MemLp (fun x : Vec3 => u n x r) 6 volume ∧
      Integrable (fun x : Vec3 => (u n x r) ^ 6) volume ∧
      (∫ x : Vec3, (u n x r) ^ 6) ≤ 4096) ∧
    ∃ (N0 N_start : ℕ) (δ0 : ℝ), 0 < δ0 ∧
      ∀ n : ℕ, N_start ≤ n →
        δ0 ≤ ∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) ((N0 : ℝ) + 1), (u n x r) ^ 2 := by
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨c_vol, B, _, hcvol_pos, _, _, hvol_bds, hFEB_bds, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous)
      hvac.riemannian hh_c0
  obtain ⟨hcd_M, hLp_M⟩ :=
    senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hvac.riemannian hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3
  have hdu2_int : ∀ (n : ℕ) (r : Fin 8) (j : Fin 3),
      Integrable (fun x : Vec3 => (pderiv3 j (fun y => u n y r) x) ^ 2) volume := by
    intro n r j
    refine (((continuous_pow 2).comp (contDiff_pderiv3 j (hu_cd n r)).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hu_cpt n r).isCompact fun x hx => ?_))
    have hopen : IsOpen (tsupport fun y => u n y r)ᶜ :=
      isOpen_compl_iff.mpr (hu_cpt n r).isCompact.isClosed
    have hev : (fun y => u n y r) =ᶠ[nhds x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy using
        image_eq_zero_of_notMem_tsupport (f := fun y => u n y r) hy
    change (pderiv3 j (fun y => u n y r) x) ^ 2 = 0
    simp [pderiv3, hev.fderiv_eq]
  have hdu2_bd_r : ∀ (n : ℕ) (r : Fin 8),
      (∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) ≤ 1 := by
    intro n r
    rw [← hu_grad1 n, Finset.sum_comm]
    exact Finset.single_le_sum
      (f := fun q : Fin 8 => ∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (fun y => u n y q) x) ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (Finset.mem_univ r)
  have hu6_all : ∀ (n : ℕ) (r : Fin 8),
      MemLp (fun x : Vec3 => u n x r) 6 volume ∧
      Integrable (fun x : Vec3 => (u n x r) ^ 6) volume ∧
      (∫ x : Vec3, (u n x r) ^ 6) ≤ 4096 := by
    intro n r
    obtain ⟨hL6, hle⟩ := memLp_six_and_norm_le_of_compactSupport_grad_L2_3
      ((hu_cd n r).of_le (by norm_num)) (hu_cpt n r)
    have hi6 : Integrable (fun x : Vec3 => (u n x r) ^ 6) volume :=
      (((hu_cd n r).continuous.pow 6).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (hu_cpt n r).isCompact fun x hx => by
          change (u n x r) ^ 6 = 0
          rw [image_eq_zero_of_notMem_tsupport (f := fun y => u n y r) hx]; ring))
    refine ⟨hL6, hi6, le_trans hle ?_⟩
    calc 4096 * (∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) ^ 3
        ≤ 4096 * (1 : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
              (hdu2_bd_r n r) 3)
            (by norm_num)
      _ = 4096 := by norm_num
  have hcov_l2_decay : ∀ n : ℕ,
      (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) ≤
        ((9 * B ^ 2) / c_vol) * (1 / ((n : ℝ) + 1) ^ 2) := by
    intro n
    have hnw := nester_witten_vacuum_compactSupport_integral hg_smooth
      (fun i j => (hk_smooth i j).of_le (by norm_num)) hvac (hu_cd n) (hu_cpt n)
    have hK_u : IsCompact (⋃ r : Fin 8, tsupport fun y => u n y r) :=
      isCompact_iUnion fun r => (hu_cpt n r).isCompact
    have hcov_zero : ∀ x ∉ (⋃ r : Fin 8, tsupport fun y => u n y r),
        ∀ j : Fin 3, senWittenCov3 g0 k0 (u n) x j = 0 := by
      intro x hx j
      simp only [Set.mem_iUnion, not_exists] at hx
      have hev : ∀ r : Fin 8, (fun y => u n y r) =ᶠ[nhds x] 0 := fun r => by
        have hopen : IsOpen (tsupport fun y => u n y r)ᶜ :=
          isOpen_compl_iff.mpr (hu_cpt n r).isCompact.isClosed
        filter_upwards [hopen.mem_nhds (hx r)] with y hy using
          image_eq_zero_of_notMem_tsupport (f := fun y => u n y r) hy
      unfold senWittenCov3 pderivSpinor3
      ext r
      have hpd0 : pderiv3 j (fun y => u n y r) x = 0 := by simp [pderiv3, (hev r).fderiv_eq]
      have hu0 : u n x = 0 := by
        ext q; exact image_eq_zero_of_notMem_tsupport (f := fun y => u n y q) (hx q)
      simp [hpd0, hu0]
    have hcov_cont : ∀ (j : Fin 3) (r : Fin 8),
        Continuous (fun x => senWittenCov3 g0 k0 (u n) x j r) := by
      intro j r
      show Continuous (fun x => pderiv3 j (fun y => u n y r) x +
        (senWittenConnMat3 g0 k0 x j).mulVec (u n x) r)
      exact (contDiff_pderiv3 j (hu_cd n r)).continuous.add
        (continuous_connMat_mulVec3 hcd_M (fun s => (hu_cd n s).continuous) j r)
    have hcov2_int : ∀ (j : Fin 3) (r : Fin 8),
        Integrable (fun x : Vec3 => (senWittenCov3 g0 k0 (u n) x j r) ^ 2) volume := by
      intro j r
      refine (((hcov_cont j r).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hK_u fun x hx => ?_))
      change (senWittenCov3 g0 k0 (u n) x j r) ^ 2 = 0
      simp [hcov_zero x hx j]
    have hframe_int : Integrable (fun x : Vec3 =>
        volForm3 g0 x * ∑ a : Fin 3,
          dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
            (senWittenFrameCov3 g0 k0 (u n) x a)) volume := by
      have hfr_cont : ∀ (a : Fin 3) (r : Fin 8),
          Continuous (fun x : Vec3 => senWittenFrameCov3 g0 k0 (u n) x a r) := by
        intro a r
        have hfn : (fun x : Vec3 => senWittenFrameCov3 g0 k0 (u n) x a r) =
            fun x : Vec3 => ∑ i : Fin 3, choleskyE g0 x a i * senWittenCov3 g0 k0 (u n) x i r := by
          ext x; simp [senWittenFrameCov3]
        rw [hfn]
        exact continuous_finsetSum Finset.univ fun i _ => (hc_E a i).continuous.mul (hcov_cont i r)
      have htot_cont : Continuous (fun x : Vec3 =>
          volForm3 g0 x * ∑ a : Fin 3,
            dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
              (senWittenFrameCov3 g0 k0 (u n) x a)) := by
        refine hc_vol.continuous.mul (continuous_finsetSum Finset.univ fun a _ => ?_)
        unfold dotProduct
        exact continuous_finsetSum Finset.univ fun r _ => (hfr_cont a r).mul (hfr_cont a r)
      refine htot_cont.integrable_of_hasCompactSupport (HasCompactSupport.intro hK_u fun x hx => ?_)
      have hf0 : ∀ a : Fin 3, senWittenFrameCov3 g0 k0 (u n) x a = 0 := fun a => by
        unfold senWittenFrameCov3; simp [hcov_zero x hx]
      simp [hf0]
    have hpw_frame : ∀ x : Vec3,
        (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) ≤
          ((9 * B ^ 2) / c_vol) *
            (volForm3 g0 x * ∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
                (senWittenFrameCov3 g0 k0 (u n) x a)) := by
      intro x
      have hcov_eq_F : ∀ (j : Fin 3) (r : Fin 8),
          senWittenCov3 g0 k0 (u n) x j r =
            ∑ a : Fin 3, choleskyF g0 x j a * senWittenFrameCov3 g0 k0 (u n) x a r := by
        intro j r
        unfold senWittenFrameCov3
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hFE := (cholesky_algebraic_identities (hvac.riemannian x (Set.mem_univ x))).2.2.2.2.2.2.1
        calc senWittenCov3 g0 k0 (u n) x j r
            = ∑ i : Fin 3, (if j = i then (1 : ℝ) else 0) * senWittenCov3 g0 k0 (u n) x i r := by
              simp
          _ = ∑ i : Fin 3, (∑ a : Fin 3, choleskyF g0 x j a * choleskyE g0 x a i) *
                senWittenCov3 g0 k0 (u n) x i r := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hji := congrFun (congrFun hFE j) i
              simp only [Matrix.mul_apply, Matrix.one_apply] at hji
              rw [hji]
          _ = _ := by
              simp only [Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun i _ => by ring
      have hstep_jr : ∀ (j : Fin 3) (r : Fin 8),
          (senWittenCov3 g0 k0 (u n) x j r) ^ 2 ≤
            (3 * B ^ 2) * ∑ a : Fin 3, (senWittenFrameCov3 g0 k0 (u n) x a r) ^ 2 := by
        intro j r
        rw [hcov_eq_F j r]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
          (fun a => choleskyF g0 x j a) (fun a => senWittenFrameCov3 g0 k0 (u n) x a r)
        have hF2 : (∑ a : Fin 3, (choleskyF g0 x j a) ^ 2) ≤ 3 * B ^ 2 := by
          calc (∑ a : Fin 3, (choleskyF g0 x j a) ^ 2)
              ≤ ∑ _a : Fin 3, B ^ 2 := Finset.sum_le_sum fun a _ => by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hFEB_bds x j a).1 2
            _ = 3 * B ^ 2 := by simp
        exact le_trans hcs
          (mul_le_mul_of_nonneg_right hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      have hstep1 :
          (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) ≤
            (9 * B ^ 2) * ∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
                (senWittenFrameCov3 g0 k0 (u n) x a) := by
        calc (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 (u n) x j r) ^ 2)
            ≤ ∑ _j : Fin 3, ∑ r : Fin 8,
                (3 * B ^ 2) * ∑ a : Fin 3, (senWittenFrameCov3 g0 k0 (u n) x a r) ^ 2 :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hstep_jr j r
          _ = (9 * B ^ 2) * ∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
                  (senWittenFrameCov3 g0 k0 (u n) x a) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_ofNat, ← Finset.mul_sum, dotProduct]
              rw [Finset.sum_comm]
              simp_rw [pow_two]
              ring
      have hfr_nn : 0 ≤ ∑ a : Fin 3,
          dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
            (senWittenFrameCov3 g0 k0 (u n) x a) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      calc (∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 (u n) x j r) ^ 2)
          ≤ ((9 * B ^ 2) / c_vol) * (c_vol * ∑ a : Fin 3,
              dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
                (senWittenFrameCov3 g0 k0 (u n) x a)) := by
            have heq : ((9 * B ^ 2) / c_vol) * (c_vol * ∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
                  (senWittenFrameCov3 g0 k0 (u n) x a)) =
                (9 * B ^ 2) * ∑ a : Fin 3,
                  dotProduct (senWittenFrameCov3 g0 k0 (u n) x a)
                    (senWittenFrameCov3 g0 k0 (u n) x a) := by
              field_simp [ne_of_gt hcvol_pos]
            rw [heq]; exact hstep1
        _ ≤ _ :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hvol_bds x).1 hfr_nn)
              (by positivity)
    have hsum_int : Integrable
        (fun x : Vec3 => ∑ j : Fin 3, ∑ r : Fin 8, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) volume :=
      integrable_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun r _ => hcov2_int j r
    have hint_le := integral_mono hsum_int (hframe_int.const_mul _) hpw_frame
    rw [integral_finsetSum Finset.univ (fun j _ =>
      integrable_finsetSum Finset.univ fun r _ => hcov2_int j r)] at hint_le
    simp_rw [integral_finsetSum Finset.univ (fun r _ => hcov2_int _ r)] at hint_le
    rw [integral_const_mul, ← hnw] at hint_le
    exact le_trans hint_le
      (mul_le_mul_of_nonneg_left (le_of_lt (hu_dirac n)) (by positivity))
  let ε_ext : ℝ := 1 / (8 * 192 * 6)
  have hεext_pos : 0 < ε_ext := by dsimp [ε_ext]; norm_num
  let ιM : Type := Fin 3 × Fin 8 × Fin 8
  have hex_R : ∀ idx : ιM,
      ∃ R_i : ℝ, 1 ≤ R_i ∧
        ∀ {v : Vec3 → ℝ}, ContDiff ℝ 1 v → HasCompactSupport v →
          (∫ x in (Metric.ball (0 : Vec3) R_i)ᶜ,
            (senWittenConnMat3 g0 k0 x idx.1 idx.2.1 idx.2.2 * v x) ^ 2) ≤
            ε_ext * ∑ a : Fin 3, ∫ x : Vec3, (pderiv3 a v x) ^ 2 :=
    fun idx => exterior_l3_l6_to_l2_bound (hLp_M idx.1 idx.2.1 idx.2.2).2 hεext_pos
  let R_sum : ℝ := ∑ idx : ιM, Classical.choose (hex_R idx)
  obtain ⟨N0, hN0_gt⟩ := exists_nat_gt R_sum
  let R0 : ℝ := (N0 : ℝ) + 1
  have hR0_ge : ∀ idx : ιM, Classical.choose (hex_R idx) ≤ R0 := fun idx => by
    have h1 : Classical.choose (hex_R idx) ≤ R_sum :=
      Finset.single_le_sum (f := fun i : ιM => Classical.choose (hex_R i))
        (fun i _ => le_trans zero_le_one (Classical.choose_spec (hex_R i)).1)
        (Finset.mem_univ idx)
    dsimp [R0]; linarith
  have hext_Mu_bd : ∀ n : ℕ,
      (∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
          ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) ≤ 1 / 6 := by
    intro n
    have hjr : ∀ (j : Fin 3) (r : Fin 8),
        (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
          ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) ≤
          8 * ∑ s : Fin 8, ε_ext := by
      intro j r
      have hMu_s_int : ∀ s : Fin 8,
          IntegrableOn (fun x : Vec3 => (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2)
            (Metric.ball (0 : Vec3) R0)ᶜ volume := fun s =>
        ((memLp_two_mul_of_memLp_three_six (hLp_M j r s).2 (hu6_all n s).1).integrable_sq).integrableOn
      have hlhs_i :
          IntegrableOn (fun x : Vec3 => ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)
            (Metric.ball (0 : Vec3) R0)ᶜ volume := by
        have hdom := (integrable_finsetSum Finset.univ fun s _ => hMu_s_int s).const_mul 8
        refine hdom.mono'
          (((continuous_connMat_mulVec3 hcd_M (fun s => (hu_cd n s).continuous) j r).pow 2).aestronglyMeasurable.restrict)
          (Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        simp only [Matrix.mulVec, dotProduct]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
          (fun _ => (1 : ℝ)) (fun s => senWittenConnMat3 g0 k0 x j r s * u n x s)
        simpa using hcs
      calc (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
              ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)
          ≤ ∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
              (8 * ∑ s : Fin 8, (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2) := by
            refine setIntegral_mono hlhs_i
              ((integrable_finsetSum Finset.univ fun s _ => hMu_s_int s).const_mul 8) fun x => ?_
            simp only [Matrix.mulVec, dotProduct]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
              (fun _ => (1 : ℝ)) (fun s => senWittenConnMat3 g0 k0 x j r s * u n x s)
            simpa using hcs
        _ = 8 * ∑ s : Fin 8, ∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
              (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2 := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ => hMu_s_int s]
        _ ≤ 8 * ∑ s : Fin 8, ε_ext := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => ?_) (by norm_num)
            let idx : ιM := (j, r, s)
            have hsub_compl : (Metric.ball (0 : Vec3) R0)ᶜ ⊆
                (Metric.ball (0 : Vec3) (Classical.choose (hex_R idx)))ᶜ :=
              Set.compl_subset_compl.mpr (Metric.ball_subset_ball (hR0_ge idx))
            have hRi_int : IntegrableOn
                (fun x : Vec3 => (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2)
                (Metric.ball (0 : Vec3) (Classical.choose (hex_R idx)))ᶜ volume :=
              ((memLp_two_mul_of_memLp_three_six (hLp_M j r s).2 (hu6_all n s).1).integrable_sq).integrableOn
            calc (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
                    (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2)
                ≤ ∫ x in (Metric.ball (0 : Vec3) (Classical.choose (hex_R idx)))ᶜ,
                    (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2 :=
                  setIntegral_mono_set hRi_int (Eventually.of_forall fun _ => sq_nonneg _)
                    (Eventually.of_forall hsub_compl)
              _ ≤ ε_ext * ∑ a : Fin 3, ∫ x : Vec3, (pderiv3 a (fun y => u n y s) x) ^ 2 :=
                  (Classical.choose_spec (hex_R idx)).2
                    ((hu_cd n s).of_le (by norm_num)) (hu_cpt n s)
              _ ≤ ε_ext * 1 :=
                  mul_le_mul_of_nonneg_left (hdu2_bd_r n s) (le_of_lt hεext_pos)
              _ = ε_ext := mul_one _
    calc (∑ j : Fin 3, ∑ r : Fin 8,
            ∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
              ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)
        ≤ ∑ _j : Fin 3, ∑ _r : Fin 8, (8 * ∑ _s : Fin 8, ε_ext) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hjr j r
      _ = 1 / 6 := by dsimp [ε_ext]; simp; norm_num
  obtain ⟨M_box, hM_box⟩ :=
    (isCompact_closedBall (0 : Vec3) R0).exists_bound_of_continuousOn
      (continuous_finsetSum Finset.univ fun j _ =>
        continuous_finsetSum Finset.univ fun r _ =>
          continuous_finsetSum Finset.univ fun s _ => (hcd_M j r s).continuous.abs).continuousOn
  let M_cap : ℝ := max M_box 0 + 1
  have hMcap_pos : 0 < M_cap := by dsimp [M_cap]; positivity
  obtain ⟨N_start, hN_start⟩ := exists_nat_gt (Real.sqrt ((54 * B ^ 2) / c_vol))
  let δ0 : ℝ := (1 / 12) / (24 * 8 * M_cap ^ 2)
  have hδ0_pos : 0 < δ0 := by dsimp [δ0]; positivity
  refine ⟨hdu2_int, hdu2_bd_r, hu6_all, N0, N_start, δ0, hδ0_pos, fun n hn => ?_⟩
  have hcov_small :
      (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) ≤ 1 / 6 := by
    have hn1_gt : Real.sqrt ((54 * B ^ 2) / c_vol) < (n : ℝ) + 1 := by
      have hle : (N_start : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hsq_gt : (54 * B ^ 2) / c_vol < ((n : ℝ) + 1) ^ 2 := by
      have hp := pow_lt_pow_left₀ hn1_gt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt (by positivity)] at hp
    have hle_six : ((9 * B ^ 2) / c_vol) * (1 / ((n : ℝ) + 1) ^ 2) ≤ 1 / 6 := by
      have hpos_n : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
      have h1 : (54 * B ^ 2) / c_vol ≤ ((n : ℝ) + 1) ^ 2 := le_of_lt hsq_gt
      have hmul := (div_le_iff₀ hcvol_pos).mp h1
      rw [mul_one_div, div_le_iff₀ hpos_n]
      have h2 := (div_le_iff₀ hcvol_pos).mpr
        (show 9 * B ^ 2 ≤ ((n : ℝ) + 1) ^ 2 / 6 * c_vol by linarith)
      linarith
    exact le_trans (hcov_l2_decay n) hle_six
  have hMu_tot_ge :
      (1 / 12 : ℝ) ≤ ∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in Metric.ball (0 : Vec3) R0,
          ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2 := by
    have hMu_glob_int : ∀ (j : Fin 3) (r : Fin 8),
        Integrable (fun x : Vec3 => ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) volume := by
      intro j r
      refine (((continuous_connMat_mulVec3 hcd_M (fun s => (hu_cd n s).continuous) j r).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_iUnion fun q => (hu_cpt n q).isCompact) fun x hx => ?_))
      simp only [Set.mem_iUnion, not_exists] at hx
      have hu0 : u n x = 0 := by
        ext q; exact image_eq_zero_of_notMem_tsupport (f := fun y => u n y q) (hx q)
      change ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2 = 0
      simp [hu0]
    have hcov_glob_int : ∀ (j : Fin 3) (r : Fin 8),
        Integrable (fun x : Vec3 => (senWittenCov3 g0 k0 (u n) x j r) ^ 2) volume := by
      intro j r
      have hfn : (fun x : Vec3 => (senWittenCov3 g0 k0 (u n) x j r) ^ 2) =
          fun x : Vec3 => (pderiv3 j (fun y => u n y r) x +
            (senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2 := by
        ext x; rfl
      rw [hfn]
      refine (((hdu2_int n r j).const_mul 2).add ((hMu_glob_int j r).const_mul 2)).mono'
        ((((contDiff_pderiv3 j (hu_cd n r)).continuous.add
          (continuous_connMat_mulVec3 hcd_M (fun s => (hu_cd n s).continuous) j r)).pow 2).aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (pderiv3 j (fun y => u n y r) x -
        (senWittenConnMat3 g0 k0 x j).mulVec (u n x) r)]
    have hgrad_le_cov_Mu : ∀ (j : Fin 3) (r : Fin 8),
        (∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) ≤
          2 * (∫ x : Vec3, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) +
          2 * (∫ x : Vec3, ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) := by
      intro j r
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hcov_glob_int j r).const_mul 2) ((hMu_glob_int j r).const_mul 2)]
      refine integral_mono (hdu2_int n r j)
        (((hcov_glob_int j r).const_mul 2).add ((hMu_glob_int j r).const_mul 2)) fun x => ?_
      have hcov_eq : senWittenCov3 g0 k0 (u n) x j r =
          pderiv3 j (fun y => u n y r) x +
          (senWittenConnMat3 g0 k0 x j).mulVec (u n x) r := rfl
      change (pderiv3 j (fun y => u n y r) x) ^ 2 ≤
        2 * (senWittenCov3 g0 k0 (u n) x j r) ^ 2 +
        2 * ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2
      rw [hcov_eq]
      nlinarith [sq_nonneg (pderiv3 j (fun y => u n y r) x +
        2 * (senWittenConnMat3 g0 k0 x j).mulVec (u n x) r)]
    have hsum_grad :
        (1 : ℝ) ≤
          2 * (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) +
          2 * (∑ j : Fin 3, ∑ r : Fin 8,
            ∫ x : Vec3, ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) := by
      rw [← hu_grad1 n]
      calc (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2)
          ≤ ∑ j : Fin 3, ∑ r : Fin 8,
              (2 * (∫ x : Vec3, (senWittenCov3 g0 k0 (u n) x j r) ^ 2) +
               2 * (∫ x : Vec3, ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)) :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hgrad_le_cov_Mu j r
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsplit_Mu : ∀ (j : Fin 3) (r : Fin 8),
        (∫ x : Vec3, ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) =
          (∫ x in Metric.ball (0 : Vec3) R0,
            ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) +
          (∫ x in (Metric.ball (0 : Vec3) R0)ᶜ,
            ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) :=
      fun j r => (integral_add_compl measurableSet_ball (hMu_glob_int j r)).symm
    simp_rw [hsplit_Mu, Finset.sum_add_distrib] at hsum_grad
    linarith [hext_Mu_bd n]
  have hin_le :
      (∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x in Metric.ball (0 : Vec3) R0,
          ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) ≤
        (24 * 8 * M_cap ^ 2) * ∑ s : Fin 8,
          ∫ x in Metric.ball (0 : Vec3) R0, (u n x s) ^ 2 := by
    have hu2_BR0 : ∀ s : Fin 8,
        IntegrableOn (fun x : Vec3 => (u n x s) ^ 2) (Metric.ball (0 : Vec3) R0) volume :=
      fun s => ((((hu_cd n s).continuous.pow 2).locallyIntegrable).integrableOn_isCompact
        (isCompact_closedBall (0 : Vec3) R0)).mono_set Metric.ball_subset_closedBall
    have hjr_in : ∀ (j : Fin 3) (r : Fin 8),
        (∫ x in Metric.ball (0 : Vec3) R0,
          ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2) ≤
          (8 * M_cap ^ 2) * ∑ s : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) R0, (u n x s) ^ 2 := by
      intro j r
      have hl : IntegrableOn
          (fun x : Vec3 => ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)
          (Metric.ball (0 : Vec3) R0) volume :=
        ((((continuous_connMat_mulVec3 hcd_M (fun s => (hu_cd n s).continuous) j r).pow 2).locallyIntegrable).integrableOn_isCompact
          (isCompact_closedBall (0 : Vec3) R0)).mono_set Metric.ball_subset_closedBall
      calc (∫ x in Metric.ball (0 : Vec3) R0,
              ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)
          ≤ ∫ x in Metric.ball (0 : Vec3) R0,
              ((8 * M_cap ^ 2) * ∑ s : Fin 8, (u n x s) ^ 2) := by
            refine setIntegral_mono_on hl
              ((integrable_finsetSum Finset.univ fun s _ => hu2_BR0 s).const_mul _)
              measurableSet_ball fun x hx => ?_
            have hM_le : ∀ s : Fin 8, |senWittenConnMat3 g0 k0 x j r s| ≤ M_cap := fun s => by
              have h1 : |senWittenConnMat3 g0 k0 x j r s| ≤
                  ∑ j' : Fin 3, ∑ r' : Fin 8, ∑ s' : Fin 8,
                    |senWittenConnMat3 g0 k0 x j' r' s'| := by
                have ha := Finset.single_le_sum
                  (f := fun s' : Fin 8 => |senWittenConnMat3 g0 k0 x j r s'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
                have hb := Finset.single_le_sum
                  (f := fun r' : Fin 8 => ∑ s' : Fin 8, |senWittenConnMat3 g0 k0 x j r' s'|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
                have hc := Finset.single_le_sum
                  (f := fun j' : Fin 3 => ∑ r' : Fin 8, ∑ s' : Fin 8,
                    |senWittenConnMat3 g0 k0 x j' r' s'|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
                exact le_trans ha (le_trans hb hc)
              have h2 := le_of_abs_le (hM_box x (Metric.ball_subset_closedBall hx))
              dsimp [M_cap]; linarith [le_max_left M_box 0]
            simp only [Matrix.mulVec, dotProduct]
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 8))
              (fun _ => (1 : ℝ)) (fun s => senWittenConnMat3 g0 k0 x j r s * u n x s)
            have hsum_s : (∑ s : Fin 8, (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2) ≤
                M_cap ^ 2 * ∑ s : Fin 8, (u n x s) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun s _ => ?_
              rw [mul_pow, ← sq_abs (senWittenConnMat3 g0 k0 x j r s)]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (abs_nonneg _) (hM_le s) 2) (sq_nonneg _)
            have hcs' : (∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2 ≤
                8 * ∑ s : Fin 8, (senWittenConnMat3 g0 k0 x j r s * u n x s) ^ 2 := by
              simpa using hcs
            nlinarith
        _ = (8 * M_cap ^ 2) * ∑ s : Fin 8,
              ∫ x in Metric.ball (0 : Vec3) R0, (u n x s) ^ 2 := by
            rw [integral_const_mul, integral_finsetSum Finset.univ fun s _ => hu2_BR0 s]
    calc (∑ j : Fin 3, ∑ r : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) R0,
              ((senWittenConnMat3 g0 k0 x j).mulVec (u n x) r) ^ 2)
        ≤ ∑ _j : Fin 3, ∑ _r : Fin 8,
            ((8 * M_cap ^ 2) * ∑ s : Fin 8,
              ∫ x in Metric.ball (0 : Vec3) R0, (u n x s) ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun r _ => hjr_in j r
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_ofNat]
          ring
  have h12 := le_trans hMu_tot_ge hin_le
  dsimp [δ0]
  rw [div_le_iff₀ (show 0 < 24 * 8 * M_cap ^ 2 by positivity)]
  linarith

private lemma coercive_rellich_diagonal_weak_limit
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    {u : ℕ → SpinorField3}
    (hu_cd : ∀ (n : ℕ) (r : Fin 8), ContDiff ℝ 2 (fun x => u n x r))
    (hu_cpt : ∀ (n : ℕ) (r : Fin 8), HasCompactSupport (fun x => u n x r))
    (hu_dirac : ∀ n : ℕ,
      (∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 (u n) x) (senWittenDirac3 g0 k0 (u n) x)) <
        1 / ((n : ℝ) + 1) ^ 2)
    (hdu2_int : ∀ (n : ℕ) (r : Fin 8) (j : Fin 3),
      Integrable (fun x : Vec3 => (pderiv3 j (fun y => u n y r) x) ^ 2) volume)
    (hdu2_bd_r : ∀ (n : ℕ) (r : Fin 8),
      (∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) ≤ 1)
    (hu6_all : ∀ (n : ℕ) (r : Fin 8),
      MemLp (fun x : Vec3 => u n x r) 6 volume ∧
      Integrable (fun x : Vec3 => (u n x r) ^ 6) volume ∧
      (∫ x : Vec3, (u n x r) ^ 6) ≤ 4096) :
    ∃ (φ : ℕ → ℕ) (w : SpinorField3),
      StrictMono φ ∧
      (∀ r : Fin 8, MemLp (fun x : Vec3 => w x r) 6 volume) ∧
      IsWeakSenWittenDiracZero3 g0 k0 w ∧
      ∀ m : ℕ,
        Tendsto (fun k : ℕ => ∑ r : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) ((m : ℝ) + 1), (u (φ k) x r) ^ 2)
          atTop (nhds (∑ r : Fin 8,
            ∫ x in Metric.ball (0 : Vec3) ((m : ℝ) + 1), (w x r) ^ 2)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨c_vol, _, _, hcvol_pos, _, _, hvol_bds, _, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous)
      hvac.riemannian hh_c0
  obtain ⟨hcd_M, _⟩ :=
    senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hvac.riemannian hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3
  let Bm : ℕ → Set Vec3 := fun m => Metric.ball (0 : Vec3) ((m : ℝ) + 1)
  let μm : ℕ → Measure Vec3 := fun m => volume.restrict (Bm m)
  let U_seq : ℕ → (∀ m : ℕ, Fin 8 → Lp ℝ 2 (μm m)) := fun n m r =>
    (memLp_two_ball_of_continuous (R := (m : ℝ) + 1) (hu_cd n r).continuous).toLp (fun x => u n x r)
  let K_mr : ∀ m : ℕ, Fin 8 → Set (Lp ℝ 2 (μm m)) := fun m r =>
    closure (Set.range fun n : ℕ => U_seq n m r)
  have hK_mr_cpt : ∀ (m : ℕ) (r : Fin 8), IsCompact (K_mr m r) := fun m r => by
    have htb := rellich_totallyBounded_ball (R := (m : ℝ) + 1) (B6 := 4096) (B2 := 1)
      (by positivity) (by norm_num) zero_le_one
      (u := fun n x => u n x r)
      (fun n => (hu_cd n r).of_le (by norm_num))
      (fun n => (hu6_all n r).2.1)
      (fun n => (hu6_all n r).2.2)
      (fun n j => hdu2_int n r j)
      (fun n => hdu2_bd_r n r)
    exact isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure, isClosed_closure.isComplete⟩
  let K_m : ∀ m : ℕ, Set (Fin 8 → Lp ℝ 2 (μm m)) := fun m =>
    Set.pi Set.univ (K_mr m)
  have hKm_cpt : ∀ m : ℕ, IsCompact (K_m m) := fun m =>
    isCompact_univ_pi fun r => hK_mr_cpt m r
  have hKall_cpt : IsCompact (Set.pi Set.univ K_m) := isCompact_univ_pi hKm_cpt
  obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ :=
    hKall_cpt.tendsto_subseq (x := U_seq) (fun n m _ r _ => subset_closure ⟨n, rfl⟩)
  have hlim_mr : ∀ (m : ℕ) (r : Fin 8),
      Tendsto (fun k : ℕ => U_seq (φ k) m r) atTop (nhds (y m r)) := fun m r => by
    have hm := (tendsto_pi_nhds.mp hφ_lim) m
    exact (tendsto_pi_nhds.mp hm) r
  have hlim_l2_sub : ∀ (m : ℕ) (r : Fin 8),
      Tendsto (fun j : ℕ => ∫ x in Bm m, (u (φ j) x r - (y m r : Vec3 → ℝ) x) ^ 2)
        atTop (nhds 0) := by
    intro m r
    have hnorm : Tendsto (fun j : ℕ => ‖U_seq (φ j) m r - y m r‖ ^ 2) atTop (nhds (0 ^ 2)) :=
      ((tendsto_iff_norm_sub_tendsto_zero.mp (hlim_mr m r))).pow 2
    rw [zero_pow two_ne_zero] at hnorm
    refine hnorm.congr' (Eventually.of_forall fun j => ?_)
    change ‖U_seq (φ j) m r - y m r‖ ^ 2 =
      ∫ x in Bm m, (u (φ j) x r - (y m r : Vec3 → ℝ) x) ^ 2
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U_seq (φ j) m r) (y m r),
      (memLp_two_ball_of_continuous (R := (m : ℝ) + 1)
        (hu_cd (φ j) r).continuous).coeFn_toLp] with x hx1 hx2
    have hx_sub : ((U_seq (φ j) m r - y m r : Lp ℝ 2 (μm m)) : Vec3 → ℝ) x =
        u (φ j) x r - (y m r : Vec3 → ℝ) x := by
      rw [hx1, Pi.sub_apply]
      dsimp only [U_seq]
      rw [hx2]
    rw [hx_sub, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hy_consist : ∀ {k M : ℕ} (_hkM : k ≤ M) (r : Fin 8),
      (y k r : Vec3 → ℝ) =ᵐ[μm k] (y M r : Vec3 → ℝ) := by
    intro k M hkM r
    have hsub_BM : Bm k ⊆ Bm M :=
      Metric.ball_subset_ball (add_le_add (Nat.cast_le.mpr hkM) le_rfl)
    have hyk_L2 : IntegrableOn (fun x : Vec3 => ((y k r : Vec3 → ℝ) x) ^ 2) (Bm k) volume :=
      (Lp.memLp (y k r)).integrable_sq
    have hyM_all : IntegrableOn (fun x : Vec3 => ((y M r : Vec3 → ℝ) x) ^ 2) (Bm M) volume :=
      (Lp.memLp (y M r)).integrable_sq
    have hyM_L2 : IntegrableOn (fun x : Vec3 => ((y M r : Vec3 → ℝ) x) ^ 2) (Bm k) volume :=
      hyM_all.mono_set hsub_BM
    have hdiff_int : IntegrableOn
        (fun x : Vec3 => ((y k r : Vec3 → ℝ) x - (y M r : Vec3 → ℝ) x) ^ 2) (Bm k) volume := by
      refine ((hyk_L2.const_mul 2).add (hyM_L2.const_mul 2)).mono'
        (((Lp.aestronglyMeasurable (y k r)).sub
          ((Lp.aestronglyMeasurable (y M r)).mono_set hsub_BM)).pow 2)
        (Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg ((y k r : Vec3 → ℝ) x + (y M r : Vec3 → ℝ) x)]
    have hint0 : (∫ x in Bm k, ((y k r : Vec3 → ℝ) x - (y M r : Vec3 → ℝ) x) ^ 2) = 0 := by
      refine le_antisymm ?_ (integral_nonneg fun _ => sq_nonneg _)
      apply le_of_forall_pos_le_add
      intro η hη
      rw [zero_add]
      have hev1 := (Metric.tendsto_nhds.mp (hlim_l2_sub k r)) (η / 4) (by positivity)
      have hev2 := (Metric.tendsto_nhds.mp (hlim_l2_sub M r)) (η / 4) (by positivity)
      obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hj1 hj2
      have hi_jk : IntegrableOn (fun x : Vec3 => (u (φ j) x r - (y k r : Vec3 → ℝ) x) ^ 2)
          (Bm k) volume := by
        have hu_k : IntegrableOn (fun x : Vec3 => (u (φ j) x r) ^ 2) (Bm k) volume :=
          ((((hu_cd (φ j) r).continuous.pow 2).locallyIntegrable).integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) ((k : ℝ) + 1))).mono_set Metric.ball_subset_closedBall
        refine ((hu_k.const_mul 2).add (hyk_L2.const_mul 2)).mono'
          ((((hu_cd (φ j) r).continuous.aestronglyMeasurable.restrict).sub
            (Lp.aestronglyMeasurable (y k r))).pow 2)
          (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (u (φ j) x r + (y k r : Vec3 → ℝ) x)]
      have hi_jM_all : IntegrableOn (fun x : Vec3 => (u (φ j) x r - (y M r : Vec3 → ℝ) x) ^ 2)
          (Bm M) volume := by
        have hu_M : IntegrableOn (fun x : Vec3 => (u (φ j) x r) ^ 2) (Bm M) volume :=
          ((((hu_cd (φ j) r).continuous.pow 2).locallyIntegrable).integrableOn_isCompact
            (isCompact_closedBall (0 : Vec3) ((M : ℝ) + 1))).mono_set Metric.ball_subset_closedBall
        refine ((hu_M.const_mul 2).add (hyM_all.const_mul 2)).mono'
          ((((hu_cd (φ j) r).continuous.aestronglyMeasurable.restrict).sub
            (Lp.aestronglyMeasurable (y M r))).pow 2)
          (Eventually.of_forall fun x => ?_)
        simp only [Pi.add_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (u (φ j) x r + (y M r : Vec3 → ℝ) x)]
      have hi_jM : IntegrableOn (fun x : Vec3 => (u (φ j) x r - (y M r : Vec3 → ℝ) x) ^ 2)
          (Bm k) volume := hi_jM_all.mono_set hsub_BM
      have hle_j :
          (∫ x in Bm k, ((y k r : Vec3 → ℝ) x - (y M r : Vec3 → ℝ) x) ^ 2) ≤
            2 * (∫ x in Bm k, (u (φ j) x r - (y k r : Vec3 → ℝ) x) ^ 2) +
            2 * (∫ x in Bm k, (u (φ j) x r - (y M r : Vec3 → ℝ) x) ^ 2) := by
        rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hi_jk.const_mul 2) (hi_jM.const_mul 2)]
        refine setIntegral_mono hdiff_int ((hi_jk.const_mul 2).add (hi_jM.const_mul 2)) fun x => ?_
        change ((y k r : Vec3 → ℝ) x - (y M r : Vec3 → ℝ) x) ^ 2 ≤
          2 * (u (φ j) x r - (y k r : Vec3 → ℝ) x) ^ 2 +
          2 * (u (φ j) x r - (y M r : Vec3 → ℝ) x) ^ 2
        nlinarith [sq_nonneg ((u (φ j) x r - (y k r : Vec3 → ℝ) x) +
          (u (φ j) x r - (y M r : Vec3 → ℝ) x))]
      have hsub_jM :
          (∫ x in Bm k, (u (φ j) x r - (y M r : Vec3 → ℝ) x) ^ 2) ≤
          (∫ x in Bm M, (u (φ j) x r - (y M r : Vec3 → ℝ) x) ^ 2) :=
        setIntegral_mono_set hi_jM_all (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall hsub_BM)
      linarith
    have hae_sq : (fun x : Vec3 => ((y k r : Vec3 → ℝ) x - (y M r : Vec3 → ℝ) x) ^ 2) =ᵐ[μm k] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hdiff_int).mp hint0
    filter_upwards [hae_sq] with x hx
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hx)
  let w : SpinorField3 := fun x r => (y (Nat.floor ‖x‖) r : Vec3 → ℝ) x
  have hw_ae_ball : ∀ (M : ℕ) (r : Fin 8),
      (fun x : Vec3 => w x r) =ᵐ[μm M] (y M r : Vec3 → ℝ) := by
    intro M r
    have hall_k : ∀ k ∈ Finset.range (M + 1),
        ∀ᵐ x ∂volume, x ∈ Bm k → (y k r : Vec3 → ℝ) x = (y M r : Vec3 → ℝ) x := by
      intro k hk
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact (ae_restrict_iff' measurableSet_ball).mp (hy_consist hkM r)
    have hae_fin : ∀ᵐ x ∂volume, ∀ k ∈ Finset.range (M + 1),
        x ∈ Bm k → (y k r : Vec3 → ℝ) x = (y M r : Vec3 → ℝ) x :=
      (eventually_all_finset (Finset.range (M + 1))).mpr hall_k
    refine (ae_restrict_iff' measurableSet_ball).mpr ?_
    filter_upwards [hae_fin] with x hx hx_BM
    have hx_lt : ‖x‖ < (M : ℝ) + 1 := by simpa [Bm, Metric.mem_ball, dist_zero_right] using hx_BM
    let k : ℕ := Nat.floor ‖x‖
    have hk_le_x : (k : ℝ) ≤ ‖x‖ := Nat.floor_le (norm_nonneg x)
    have hx_lt_k1 : ‖x‖ < (k : ℝ) + 1 := Nat.lt_floor_add_one ‖x‖
    have hk_lt_M1 : k < M + 1 := by
      have : (k : ℝ) < (M + 1 : ℕ) := by push_cast; linarith
      exact Nat.cast_lt.mp this
    have hx_Bk : x ∈ Bm k := by simpa [Bm, Metric.mem_ball, dist_zero_right] using hx_lt_k1
    exact hx k (Finset.mem_range.mpr hk_lt_M1) hx_Bk
  have hw_aesm : ∀ r : Fin 8, AEStronglyMeasurable (fun x : Vec3 => w x r) volume := by
    intro r
    have hcover : (⋃ M : ℕ, Bm M) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Bm, Metric.mem_ball, dist_zero_right]
      obtain ⟨M, hM⟩ := exists_nat_gt ‖x‖
      exact ⟨M, by linarith⟩
    have hm_each : ∀ M : ℕ, AEStronglyMeasurable (fun x : Vec3 => w x r) (μm M) :=
      fun M => (Lp.aestronglyMeasurable (y M r)).congr (hw_ae_ball M r).symm
    rw [← Measure.restrict_univ (μ := volume), ← hcover, aestronglyMeasurable_iUnion_iff]
    exact hm_each
  have hw_L2_Bm : ∀ (M : ℕ) (r : Fin 8),
      MemLp (fun x : Vec3 => w x r) 2 (μm M) ∧
      IntegrableOn (fun x : Vec3 => (w x r) ^ 2) (Bm M) volume := by
    intro M r
    have hmem : MemLp (fun x : Vec3 => w x r) 2 (μm M) :=
      (Lp.memLp (y M r)).ae_eq (hw_ae_ball M r).symm
    exact ⟨hmem, hmem.integrable_sq⟩
  have hw_loc : ∀ r : Fin 8, LocallyIntegrable (fun x : Vec3 => w x r) volume := by
    intro r
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R_K, hK_sub⟩ := hK.isBounded.subset_ball (0 : Vec3)
    obtain ⟨M, hM_gt⟩ := exists_nat_gt (max R_K 0)
    have hsub : K ⊆ Bm M := fun x hx => by
      have h1 : ‖x‖ < R_K := by simpa [Metric.mem_ball, dist_zero_right] using hK_sub hx
      have h2 : R_K < (M : ℝ) + 1 := by linarith [le_max_left R_K 0]
      simpa [Bm, Metric.mem_ball, dist_zero_right] using lt_trans h1 h2
    have : IsFiniteMeasure (μm M) :=
      ⟨by dsimp [μm]; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hiM : IntegrableOn (fun x : Vec3 => w x r) (Bm M) volume := (hw_L2_Bm M r).1.integrable one_le_two
    exact hiM.mono_set hsub
  have hw_L6 : ∀ r : Fin 8, MemLp (fun x : Vec3 => w x r) 6 volume := by
    intro r
    have hl6_BM : ∀ M : ℕ,
        (∫⁻ x in Bm M, ENNReal.ofReal ((w x r) ^ 6)) ≤ ENNReal.ofReal 4096 := by
      intro M
      have htoLp_w : (hw_L2_Bm M r).1.toLp (fun x => w x r) = y M r := by
        rw [← Lp.toLp_coeFn (y M r) (Lp.memLp (y M r)), MemLp.toLp_eq_toLp_iff]; exact hw_ae_ball M r
      have htend_eLp : Tendsto
          (fun k : ℕ => eLpNorm ((fun x => u (φ k) x r) - (fun x => w x r)) 2 (μm M))
          atTop (nhds 0) := by
        have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'
          (fun k : ℕ => U_seq (φ k) M r) ((hw_L2_Bm M r).1.toLp (fun x => w x r))).mp
          (by rw [htoLp_w]; exact hlim_mr M r)
        refine h1.congr' (Eventually.of_forall fun k => ?_)
        refine eLpNorm_congr_ae ?_
        filter_upwards [(memLp_two_ball_of_continuous (R := (M : ℝ) + 1)
          (hu_cd (φ k) r).continuous).coeFn_toLp, (hw_L2_Bm M r).1.coeFn_toLp] with x hx1 hx2
        change (U_seq (φ k) M r : Vec3 → ℝ) x - ((hw_L2_Bm M r).1.toLp (fun x => w x r) : Vec3 → ℝ) x =
          u (φ k) x r - w x r
        dsimp only [U_seq]
        rw [hx1, hx2]
      have htend_meas : TendstoInMeasure (μm M) (fun k x => u (φ k) x r) atTop (fun x => w x r) :=
        tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero htend_eLp
      obtain ⟨ns, _, hns_ae⟩ := htend_meas.exists_seq_tendsto_ae
      have hae_ofReal : ∀ᵐ x ∂(μm M),
          Tendsto (fun i : ℕ => ENNReal.ofReal ((u (φ (ns i)) x r) ^ 6))
            atTop (nhds (ENNReal.ofReal ((w x r) ^ 6))) := by
        filter_upwards [hns_ae] with x hx
        exact (ENNReal.continuous_ofReal.comp (continuous_pow 6)).continuousAt.tendsto.comp hx
      have hfatou :
          (∫⁻ x, ENNReal.ofReal ((w x r) ^ 6) ∂(μm M)) ≤
            Filter.liminf (fun i : ℕ => ∫⁻ x, ENNReal.ofReal ((u (φ (ns i)) x r) ^ 6) ∂(μm M))
              atTop := by
        calc (∫⁻ x, ENNReal.ofReal ((w x r) ^ 6) ∂(μm M))
            = ∫⁻ x, Filter.liminf (fun i : ℕ => ENNReal.ofReal ((u (φ (ns i)) x r) ^ 6)) atTop ∂(μm M) := by
              refine lintegral_congr_ae ?_
              filter_upwards [hae_ofReal] with x hx using hx.liminf_eq.symm
          _ ≤ _ := lintegral_liminf_le' fun i =>
              (ENNReal.continuous_ofReal.comp (f := fun x : Vec3 => (u (φ (ns i)) x r) ^ 6) ((hu_cd (φ (ns i)) r).continuous.pow 6)).aemeasurable
      have hbd_i : ∀ i : ℕ,
          (∫⁻ x, ENNReal.ofReal ((u (φ (ns i)) x r) ^ 6) ∂(μm M)) ≤ ENNReal.ofReal 4096 := by
        intro i
        calc (∫⁻ x, ENNReal.ofReal ((u (φ (ns i)) x r) ^ 6) ∂(μm M))
            ≤ ∫⁻ x : Vec3, ENNReal.ofReal ((u (φ (ns i)) x r) ^ 6) :=
              lintegral_mono' Measure.restrict_le_self le_rfl
          _ = ENNReal.ofReal (∫ x : Vec3, (u (φ (ns i)) x r) ^ 6) :=
              (ofReal_integral_eq_lintegral_ofReal (hu6_all (φ (ns i)) r).2.1
                (Eventually.of_forall fun _ => by positivity)).symm
          _ ≤ ENNReal.ofReal 4096 := ENNReal.ofReal_le_ofReal (hu6_all (φ (ns i)) r).2.2
      exact le_trans hfatou (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hbd_i).frequently)
    let fM : ℕ → Vec3 → ℝ≥0∞ := fun M =>
      (Bm M).indicator fun x => ENNReal.ofReal ((w x r) ^ 6)
    have hfM_mono : Monotone fM := fun M1 M2 h12 x =>
      Set.indicator_le_indicator_of_subset
        (Metric.ball_subset_ball (add_le_add (Nat.cast_le.mpr h12) le_rfl))
        (fun _ => bot_le) x
    have hfM_aem : ∀ M : ℕ, AEMeasurable (fM M) volume := fun M => by
      have hm6 : AEStronglyMeasurable (fun x : Vec3 => (w x r) ^ 6) volume :=
        by simpa only [Pi.pow_def] using (hw_aesm r).pow 6
      exact (ENNReal.measurable_ofReal.comp_aemeasurable hm6.aemeasurable).indicator
        measurableSet_ball
    have hsup_eq : (fun x : Vec3 => ⨆ M : ℕ, fM M x) =
        fun x : Vec3 => ENNReal.ofReal ((w x r) ^ 6) := by
      ext x
      obtain ⟨M0, hM0⟩ := exists_nat_gt ‖x‖
      refine le_antisymm (iSup_le fun M => ?_) ?_
      · dsimp [fM]
        by_cases hx : x ∈ Bm M
        · rw [Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx]; exact bot_le
      · have hx0 : x ∈ Bm M0 := by
          simp only [Bm, Metric.mem_ball, dist_zero_right]; linarith
        calc ENNReal.ofReal ((w x r) ^ 6)
            = fM M0 x := (Set.indicator_of_mem hx0 (fun y : Vec3 => ENNReal.ofReal ((w y r) ^ 6))).symm
          _ ≤ ⨆ M : ℕ, fM M x := le_iSup (fun M => fM M x) M0
    have htot_lt : (∫⁻ x : Vec3, ENNReal.ofReal ((w x r) ^ 6)) < ⊤ := by
      rw [← hsup_eq, lintegral_iSup' hfM_aem (Eventually.of_forall fun x M1 M2 h12 => hfM_mono h12 x)]
      refine lt_of_le_of_lt (b := ENNReal.ofReal 4096) (iSup_le fun M => ?_) ENNReal.ofReal_lt_top
      dsimp [fM]
      rw [lintegral_indicator measurableSet_ball]
      exact hl6_BM M
    show eLpNorm (fun x : Vec3 => w x r) 6 volume < ⊤
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) (hw_aesm r)]
    simp only [ENNReal.toReal_ofNat]
    refine lt_of_eq_of_lt (lintegral_congr fun x => ?_) htot_lt
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _)]
    congr 1
    have habs2 : |w x r| ^ 2 = (w x r) ^ 2 := sq_abs (w x r)
    calc |w x r| ^ 6 = (|w x r| ^ 2) ^ 3 := by ring
      _ = (w x r) ^ 6 := by rw [habs2]; ring
  have hDirac_cont : ∀ {ψ : SpinorField3}
      (_hψ : ∀ r : Fin 8, ContDiff ℝ 2 (fun x => ψ x r)) (r : Fin 8),
      Continuous (fun x : Vec3 => senWittenDirac3 g0 k0 ψ x r) := by
    intro ψ hψ r
    have hcov_c : ∀ (i : Fin 3) (s : Fin 8), Continuous (fun x => senWittenCov3 g0 k0 ψ x i s) :=
      fun i s => (contDiff_pderiv3 i (hψ s)).continuous.add
        (continuous_connMat_mulVec3 hcd_M (fun q => (hψ q).continuous) i s)
    have hgam_c : ∀ (i : Fin 3) (r' s : Fin 8), Continuous (fun x => cliffGamma3 g0 x i r' s) := by
      intro i r' s
      have hfn : (fun x : Vec3 => cliffGamma3 g0 x i r' s) =
          fun x : Vec3 => ∑ a : Fin 3, choleskyE g0 x a i * cliffEa a r' s := by
        ext x; simp [cliffGamma3, Matrix.sum_apply]
      rw [hfn]
      exact continuous_finsetSum Finset.univ fun a _ => (hc_E a i).continuous.mul continuous_const
    have hfnD : (fun x : Vec3 => senWittenDirac3 g0 k0 ψ x r) =
        fun x : Vec3 => ∑ i : Fin 3, ∑ s : Fin 8, cliffGamma3 g0 x i r s * senWittenCov3 g0 k0 ψ x i s := by
      ext x; simp [senWittenDirac3, Matrix.mulVec, dotProduct]
    rw [hfnD]
    exact continuous_finsetSum Finset.univ fun i _ =>
      continuous_finsetSum Finset.univ fun s _ => (hgam_c i r s).mul (hcov_c i s)
  have hw_weak : IsWeakSenWittenDiracZero3 g0 k0 w := by
    refine ⟨hw_loc, fun R r _ => ?_, fun ψ hψ_cd hψ_cpt => ?_⟩
    · obtain ⟨M, hM⟩ := exists_nat_gt (max R 0)
      have hsub : Metric.ball (0 : Vec3) R ⊆ Bm M :=
        Metric.ball_subset_ball (show R ≤ (M : ℝ) + 1 by linarith [le_max_left R 0])
      exact (hw_L2_Bm M r).2.mono_set hsub
    · let Kψ : Set Vec3 := ⋃ r : Fin 8, tsupport fun y => ψ y r
      have hKψ : IsCompact Kψ := isCompact_iUnion fun r => (hψ_cpt r).isCompact
      obtain ⟨Rψ, hRψ_sub⟩ := hKψ.isBounded.subset_ball (0 : Vec3)
      obtain ⟨M, hM_gt⟩ := exists_nat_gt (max Rψ 0)
      have hsub_BM : Kψ ⊆ Bm M := fun x hx => by
        have h1 : ‖x‖ < Rψ := by simpa [Metric.mem_ball, dist_zero_right] using hRψ_sub hx
        have h2 : Rψ < (M : ℝ) + 1 := by linarith [le_max_left Rψ 0]
        simpa [Bm, Metric.mem_ball, dist_zero_right] using lt_trans h1 h2
      have hDψ_zero : ∀ x ∉ Bm M, senWittenDirac3 g0 k0 ψ x = 0 := by
        intro x hx
        have hxK : x ∉ Kψ := fun hmem => hx (hsub_BM hmem)
        simp only [Kψ, Set.mem_iUnion, not_exists] at hxK
        have hev : ∀ r : Fin 8, (fun y => ψ y r) =ᶠ[nhds x] 0 := fun r => by
          have hopen : IsOpen (tsupport fun y => ψ y r)ᶜ :=
            isOpen_compl_iff.mpr (hψ_cpt r).isCompact.isClosed
          filter_upwards [hopen.mem_nhds (hxK r)] with y hy using
            image_eq_zero_of_notMem_tsupport (f := fun y => ψ y r) hy
        have hcov0 : ∀ j : Fin 3, senWittenCov3 g0 k0 ψ x j = 0 := fun j => by
          unfold senWittenCov3 pderivSpinor3
          ext r
          have hpd0 : pderiv3 j (fun y => ψ y r) x = 0 := by simp [pderiv3, (hev r).fderiv_eq]
          have hψ0 : ψ x = 0 := by
            ext q; exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y q) (hxK q)
          simp [hpd0, hψ0]
        unfold senWittenDirac3; simp [hcov0]
      have hDψ_cont : ∀ r : Fin 8,
          Continuous (fun x : Vec3 => volForm3 g0 x * senWittenDirac3 g0 k0 ψ x r) :=
        fun r => hc_vol.continuous.mul (hDirac_cont hψ_cd r)
      have hlhs_tend :
          Tendsto (fun k : ℕ => ∫ x : Vec3, volForm3 g0 x *
              dotProduct (u (φ k) x) (senWittenDirac3 g0 k0 ψ x))
            atTop (nhds (∫ x : Vec3, volForm3 g0 x *
              dotProduct (w x) (senWittenDirac3 g0 k0 ψ x))) := by
        let G : Fin 8 → Lp ℝ 2 (μm M) := fun r =>
          (memLp_two_ball_of_continuous (R := (M : ℝ) + 1) (hDψ_cont r)).toLp
            (fun x => volForm3 g0 x * senWittenDirac3 g0 k0 ψ x r)
        have htoLp_w : ∀ r : Fin 8,
            (hw_L2_Bm M r).1.toLp (fun x => w x r) = y M r := fun r => by
          rw [← Lp.toLp_coeFn (y M r) (Lp.memLp (y M r)), MemLp.toLp_eq_toLp_iff]; exact hw_ae_ball M r
        have hinner_tend :
            Tendsto (fun k : ℕ => ∑ r : Fin 8, inner ℝ (U_seq (φ k) M r) (G r))
              atTop (nhds (∑ r : Fin 8, inner ℝ (y M r) (G r))) :=
          tendsto_finsetSum Finset.univ fun r _ => (hlim_mr M r).inner tendsto_const_nhds
        have heq_k : ∀ k : ℕ,
            (∑ r : Fin 8, inner ℝ (U_seq (φ k) M r) (G r)) =
            ∫ x : Vec3, volForm3 g0 x * dotProduct (u (φ k) x) (senWittenDirac3 g0 k0 ψ x) := by
          intro k
          have hsum_BM :
              (∑ r : Fin 8, inner ℝ (U_seq (φ k) M r) (G r)) =
              ∫ x in Bm M, volForm3 g0 x *
                dotProduct (u (φ k) x) (senWittenDirac3 g0 k0 ψ x) := by
            have hr_eq : ∀ r : Fin 8,
                inner ℝ (U_seq (φ k) M r) (G r) =
                ∫ x in Bm M, u (φ k) x r * (volForm3 g0 x * senWittenDirac3 g0 k0 ψ x r) := by
              intro r
              rw [L2.inner_def]
              refine integral_congr_ae ?_
              filter_upwards [(memLp_two_ball_of_continuous (R := (M : ℝ) + 1)
                (hu_cd (φ k) r).continuous).coeFn_toLp,
                (memLp_two_ball_of_continuous (R := (M : ℝ) + 1) (hDψ_cont r)).coeFn_toLp]
                with x hx1 hx2
              change inner ℝ ((U_seq (φ k) M r : Vec3 → ℝ) x) ((G r : Vec3 → ℝ) x) = _
              dsimp only [U_seq, G]
              rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
              simp only [RCLike.re_to_real]; ring
            simp_rw [hr_eq]
            rw [← integral_finsetSum Finset.univ]
            · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              dsimp [dotProduct]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ => by ring
            · intro r _
              exact ((((hu_cd (φ k) r).continuous.mul (hDψ_cont r)).locallyIntegrable).integrableOn_isCompact
                (isCompact_closedBall (0 : Vec3) ((M : ℝ) + 1))).mono_set Metric.ball_subset_closedBall
          rw [hsum_BM, ← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Bm M
          · rw [Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem hx]; dsimp only; simp [hDψ_zero x hx]
        have heq_w :
            (∑ r : Fin 8, inner ℝ (y M r) (G r)) =
            ∫ x : Vec3, volForm3 g0 x * dotProduct (w x) (senWittenDirac3 g0 k0 ψ x) := by
          have hr_eq : ∀ r : Fin 8,
              inner ℝ (y M r) (G r) =
              ∫ x in Bm M, w x r * (volForm3 g0 x * senWittenDirac3 g0 k0 ψ x r) := by
            intro r
            rw [← htoLp_w r, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [(hw_L2_Bm M r).1.coeFn_toLp,
              (memLp_two_ball_of_continuous (R := (M : ℝ) + 1) (hDψ_cont r)).coeFn_toLp]
              with x hx1 hx2
            change inner ℝ (((hw_L2_Bm M r).1.toLp (fun x => w x r) : Vec3 → ℝ) x)
              ((G r : Vec3 → ℝ) x) = _
            dsimp only [G]
            rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
            simp only [RCLike.re_to_real]; ring
          have hr_int : ∀ r : Fin 8,
              IntegrableOn (fun x : Vec3 => w x r * (volForm3 g0 x * senWittenDirac3 g0 k0 ψ x r))
                (Bm M) volume := fun r =>
            (hw_L2_Bm M r).1.integrable_mul
              (memLp_two_ball_of_continuous (R := (M : ℝ) + 1) (hDψ_cont r))
          simp_rw [hr_eq]
          rw [← integral_finsetSum Finset.univ (fun r _ => hr_int r)]
          rw [← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ Bm M
          · rw [Set.indicator_of_mem hx]; dsimp [dotProduct]; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
          · rw [Set.indicator_of_notMem hx]; dsimp only; simp [hDψ_zero x hx]
        simp_rw [heq_k] at hinner_tend
        rwa [heq_w] at hinner_tend
      have hrhs_tend0 :
          Tendsto (fun k : ℕ => ∫ x : Vec3, volForm3 g0 x *
              dotProduct (u (φ k) x) (senWittenDirac3 g0 k0 ψ x))
            atTop (nhds 0) := by
        let I_ψ : ℝ := ∫ x : Vec3, volForm3 g0 x * dotProduct (ψ x) (ψ x)
        have hIψ_int : Integrable (fun x : Vec3 => volForm3 g0 x * dotProduct (ψ x) (ψ x)) volume := by
          have hc_ψ2 : Continuous (fun x : Vec3 => volForm3 g0 x * dotProduct (ψ x) (ψ x)) := by
            refine hc_vol.continuous.mul ?_
            unfold dotProduct
            exact continuous_finsetSum Finset.univ fun r _ => (hψ_cd r).continuous.mul (hψ_cd r).continuous
          refine hc_ψ2.integrable_of_hasCompactSupport (HasCompactSupport.intro hKψ fun x hx => ?_)
          simp only [Kψ, Set.mem_iUnion, not_exists] at hx
          have h0 : ψ x = 0 := by
            ext r; exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y r) (hx r)
          simp [h0]
        rw [Metric.tendsto_atTop]
        intro η hη
        obtain ⟨K_idx, hK_idx⟩ := exists_nat_gt ((I_ψ + 1) / η)
        refine ⟨K_idx, fun k hk => ?_⟩
        have hφk_ge : K_idx ≤ φ k := le_trans hk (hφ_mono.id_le k)
        let lam : ℝ := (φ k : ℝ) + 1
        have hlam_pos : 0 < lam := by dsimp [lam]; positivity
        have hsa := senWittenDirac3_integral_selfAdjoint hg_smooth
          (fun i j => (hk_smooth i j).continuous) hvac.riemannian hvac.symExtrinsic
          (fun r => (hu_cd (φ k) r).of_le (by norm_num)) (fun r => (hψ_cd r).of_le (by norm_num)) (Or.inr hψ_cpt)
        have hK_uk : IsCompact (⋃ r : Fin 8, tsupport fun y => u (φ k) y r) :=
          isCompact_iUnion fun r => (hu_cpt (φ k) r).isCompact
        have hDu_int : Integrable (fun x : Vec3 =>
            volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
              (senWittenDirac3 g0 k0 (u (φ k)) x)) volume := by
          have hc_Du : Continuous (fun x : Vec3 =>
              volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
                (senWittenDirac3 g0 k0 (u (φ k)) x)) := by
            refine hc_vol.continuous.mul ?_
            unfold dotProduct
            exact continuous_finsetSum Finset.univ fun r _ =>
              (hDirac_cont (hu_cd (φ k)) r).mul (hDirac_cont (hu_cd (φ k)) r)
          refine hc_Du.integrable_of_hasCompactSupport (HasCompactSupport.intro hK_uk fun x hx => ?_)
          simp only [Set.mem_iUnion, not_exists] at hx
          have hev : ∀ r : Fin 8, (fun y => u (φ k) y r) =ᶠ[nhds x] 0 := fun r => by
            have hopen : IsOpen (tsupport fun y => u (φ k) y r)ᶜ :=
              isOpen_compl_iff.mpr (hu_cpt (φ k) r).isCompact.isClosed
            filter_upwards [hopen.mem_nhds (hx r)] with y hy using
              image_eq_zero_of_notMem_tsupport (f := fun y => u (φ k) y r) hy
          have hcov0 : ∀ j : Fin 3, senWittenCov3 g0 k0 (u (φ k)) x j = 0 := fun j => by
            unfold senWittenCov3 pderivSpinor3; ext r
            have hpd0 : pderiv3 j (fun y => u (φ k) y r) x = 0 := by
              simp [pderiv3, (hev r).fderiv_eq]
            have hu0 : u (φ k) x = 0 := by
              ext q; exact image_eq_zero_of_notMem_tsupport (f := fun y => u (φ k) y q) (hx q)
            simp [hpd0, hu0]
          have hd0 : senWittenDirac3 g0 k0 (u (φ k)) x = 0 := by
            unfold senWittenDirac3; simp [hcov0]
          simp [hd0]
        have hcross_int : Integrable (fun x : Vec3 =>
            |volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)|) volume := by
          have hc_cr : Continuous (fun x : Vec3 =>
              |volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)|) := by
            refine (hc_vol.continuous.mul ?_).abs
            unfold dotProduct
            exact continuous_finsetSum Finset.univ fun r _ =>
              (hDirac_cont (hu_cd (φ k)) r).mul (hψ_cd r).continuous
          refine hc_cr.integrable_of_hasCompactSupport (HasCompactSupport.intro hKψ fun x hx => ?_)
          simp only [Kψ, Set.mem_iUnion, not_exists] at hx
          have h0 : ψ x = 0 := by
            ext r; exact image_eq_zero_of_notMem_tsupport (f := fun y => ψ y r) (hx r)
          change |volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)| = 0
          simp [h0]
        have habs_le :
            |∫ x : Vec3, volForm3 g0 x *
                dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)| ≤
              ((lam / 2) * (1 / lam ^ 2)) + ((1 / (2 * lam)) * I_ψ) := by
          calc |∫ x : Vec3, volForm3 g0 x *
                  dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)|
              ≤ ∫ x : Vec3, |volForm3 g0 x *
                  dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)| := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm
                    (fun x : Vec3 => volForm3 g0 x *
                      dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x))
            _ ≤ ∫ x : Vec3,
                  ((lam / 2) * (volForm3 g0 x *
                      dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
                        (senWittenDirac3 g0 k0 (u (φ k)) x)) +
                   (1 / (2 * lam)) * (volForm3 g0 x * dotProduct (ψ x) (ψ x))) := by
                refine integral_mono hcross_int
                  ((hDu_int.const_mul _).add (hIψ_int.const_mul _)) fun x => ?_
                change |volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)| ≤
                  (lam / 2) * (volForm3 g0 x * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
                    (senWittenDirac3 g0 k0 (u (φ k)) x)) +
                  (1 / (2 * lam)) * (volForm3 g0 x * dotProduct (ψ x) (ψ x))
                have hv_nn : 0 ≤ volForm3 g0 x :=
                  le_trans (le_of_lt hcvol_pos) (hvol_bds x).1
                rw [abs_mul, abs_of_nonneg hv_nn]
                have hdot_le :
                    |dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)| ≤
                      (lam / 2) * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
                        (senWittenDirac3 g0 k0 (u (φ k)) x) +
                      (1 / (2 * lam)) * dotProduct (ψ x) (ψ x) := by
                  dsimp [dotProduct]
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_le_sum fun r _ => ?_
                  rw [abs_mul]
                  let a : ℝ := |senWittenDirac3 g0 k0 (u (φ k)) x r|
                  let b : ℝ := |ψ x r|
                  have hsq : 0 ≤ (lam * a - b) ^ 2 := sq_nonneg _
                  have ha2 : a ^ 2 = senWittenDirac3 g0 k0 (u (φ k)) x r *
                      senWittenDirac3 g0 k0 (u (φ k)) x r := by
                    dsimp [a]; rw [sq_abs, pow_two]
                  have hb2 : b ^ 2 = ψ x r * ψ x r := by
                    dsimp [b]; rw [sq_abs, pow_two]
                  have hexp : (lam * a - b) ^ 2 = lam ^ 2 * a ^ 2 - 2 * lam * (a * b) + b ^ 2 := by
                    ring
                  rw [hexp, ha2, hb2] at hsq
                  have hdiv := (le_div_iff₀ (show 0 < 2 * lam by positivity)).mpr
                    (show (a * b) * (2 * lam) ≤
                      lam ^ 2 * (senWittenDirac3 g0 k0 (u (φ k)) x r *
                        senWittenDirac3 g0 k0 (u (φ k)) x r) +
                      ψ x r * ψ x r by linarith)
                  have halg :
                      (lam ^ 2 * (senWittenDirac3 g0 k0 (u (φ k)) x r *
                        senWittenDirac3 g0 k0 (u (φ k)) x r) + ψ x r * ψ x r) / (2 * lam) =
                      (lam / 2) * (senWittenDirac3 g0 k0 (u (φ k)) x r *
                        senWittenDirac3 g0 k0 (u (φ k)) x r) +
                      (1 / (2 * lam)) * (ψ x r * ψ x r) := by
                    field_simp [ne_of_gt hlam_pos]
                  rwa [halg] at hdiv
                calc volForm3 g0 x * |dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x) (ψ x)|
                    ≤ volForm3 g0 x *
                        ((lam / 2) * dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
                          (senWittenDirac3 g0 k0 (u (φ k)) x) +
                         (1 / (2 * lam)) * dotProduct (ψ x) (ψ x)) :=
                      mul_le_mul_of_nonneg_left hdot_le hv_nn
                  _ = _ := by ring
            _ = (lam / 2) * (∫ x : Vec3, volForm3 g0 x *
                  dotProduct (senWittenDirac3 g0 k0 (u (φ k)) x)
                    (senWittenDirac3 g0 k0 (u (φ k)) x)) +
                (1 / (2 * lam)) * I_ψ := by
                rw [integral_add (hDu_int.const_mul _) (hIψ_int.const_mul _),
                  integral_const_mul, integral_const_mul]
            _ ≤ (lam / 2) * (1 / lam ^ 2) + (1 / (2 * lam)) * I_ψ :=
                add_le_add
                  (mul_le_mul_of_nonneg_left (le_of_lt (hu_dirac (φ k))) (by positivity))
                  (le_refl _)
        rw [Real.dist_eq, sub_zero, hsa]
        have hlam_gt : (I_ψ + 1) / η < lam := by
          have : (K_idx : ℝ) ≤ (φ k : ℝ) := Nat.cast_le.mpr hφk_ge
          dsimp [lam]; linarith
        have hdiv_lt : (I_ψ + 1) / (2 * lam) < η := by
          have h1 := (div_lt_iff₀ hη).mp hlam_gt
          rw [div_lt_iff₀ (show 0 < 2 * lam by positivity)]
          nlinarith [mul_pos hη hlam_pos]
        have halg_lam : (lam / 2) * (1 / lam ^ 2) + (1 / (2 * lam)) * I_ψ =
            (I_ψ + 1) / (2 * lam) := by
          field_simp [ne_of_gt hlam_pos]; ring_nf
        rw [halg_lam] at habs_le
        exact lt_of_le_of_lt habs_le hdiv_lt
      exact tendsto_nhds_unique hlhs_tend hrhs_tend0
  refine ⟨φ, w, hφ_mono, hw_L6, hw_weak, fun m => ?_⟩
  have hw_norm_eq :
      (∑ r : Fin 8, ‖y m r‖ ^ 2) = ∑ r : Fin 8, ∫ x in Bm m, (w x r) ^ 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have htoLp_w : (hw_L2_Bm m r).1.toLp (fun x => w x r) = y m r := by
      rw [← Lp.toLp_coeFn (y m r) (Lp.memLp (y m r)), MemLp.toLp_eq_toLp_iff]; exact hw_ae_ball m r
    rw [← htoLp_w, norm_sq_toLp_two]
  have hlim_sum :
      Tendsto (fun k : ℕ => ∑ r : Fin 8, ‖U_seq (φ k) m r‖ ^ 2)
        atTop (nhds (∑ r : Fin 8, ‖y m r‖ ^ 2)) :=
    tendsto_finsetSum Finset.univ fun r _ => ((hlim_mr m r).norm).pow 2
  rw [hw_norm_eq] at hlim_sum
  refine hlim_sum.congr' (Eventually.of_forall fun k => ?_)
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only [U_seq]
  exact norm_sq_toLp_two (memLp_two_ball_of_continuous (R := (m : ℝ) + 1) (hu_cd (φ k) r).continuous)

/-- **Global Homogeneous `L²`-Gradient Coercivity of `senWittenDirac3` on `C²_c(ℝ³; ℝ⁸)`**:
Under `g₀ - I₃ ∈ C⁰₀(ℝ³)` and `∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`, combining the exact vacuum
Nester–Witten isometry `∫ volForm3 ‖𝒟̂ u‖² = ∫ volForm3 ∑_a ‖∇̂_{e_a} u‖²`, exterior `L³ · L⁶ ↪ L²`
smallness of `M_j`, Rellich precompactness on all balls `B(0, m + 1)`, and
`ker_weak(𝒟̂) ∩ L⁶(ℝ³; ℝ⁸) = {0}` yields a uniform constant `c_* > 0` such that
`c_* ∑_{j, r} ∫ (∂_j u_r)² ≤ ∫ volForm3 ‖𝒟̂ u‖²` for every `u ∈ C²_c(ℝ³; ℝ⁸)`. -/
theorem coercive_senWittenDirac3_on_C2c
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3)) :
    ∃ c_star : ℝ, 0 < c_star ∧
      ∀ u : SpinorField3,
        (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) →
        (∀ r : Fin 8, HasCompactSupport (fun x => u x r)) →
        c_star * (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => u y r) x) ^ 2) ≤
          ∫ x : Vec3, volForm3 g0 x *
            dotProduct (senWittenDirac3 g0 k0 u x) (senWittenDirac3 g0 k0 u x) := by
  obtain ⟨c_vol, _, _, hcvol_pos, _, _, hvol_bds, _, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous)
      hvac.riemannian hh_c0
  by_contra hnot
  have hex_seq : ∀ n : ℕ,
      ∃ u : SpinorField3,
        (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) ∧
        (∀ r : Fin 8, HasCompactSupport (fun x => u x r)) ∧
        (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => u y r) x) ^ 2) = 1 ∧
        (∫ x : Vec3, volForm3 g0 x *
          dotProduct (senWittenDirac3 g0 k0 u x) (senWittenDirac3 g0 k0 u x)) <
          1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    let cn : ℝ := 1 / ((n : ℝ) + 1) ^ 2
    have hfail : ¬ (∀ v : SpinorField3,
        (∀ r : Fin 8, ContDiff ℝ 2 (fun x => v x r)) →
        (∀ r : Fin 8, HasCompactSupport (fun x => v x r)) →
        cn * (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => v y r) x) ^ 2) ≤
          ∫ x : Vec3, volForm3 g0 x *
            dotProduct (senWittenDirac3 g0 k0 v x) (senWittenDirac3 g0 k0 v x)) :=
      fun hall => hnot ⟨cn, by dsimp [cn]; positivity, hall⟩
    simp only [not_forall] at hfail
    obtain ⟨v, hv_cd, hv_cpt, hnot_le⟩ := hfail
    have hlt := lt_of_not_ge hnot_le
    let S : ℝ := ∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => v y r) x) ^ 2
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        integral_nonneg fun _ => sq_nonneg _
    have hdir_nn : 0 ≤ ∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 v x) (senWittenDirac3 g0 k0 v x) :=
      integral_nonneg fun x => mul_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)
        (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hS_pos : 0 < S := by
      by_contra hS0
      have hSeq : S = 0 := le_antisymm (le_of_not_gt hS0) hS_nn
      change S = 0 at hSeq
      have : cn * S = 0 := by rw [hSeq, mul_zero]
      change _ < cn * S at hlt
      linarith
    let α : ℝ := 1 / Real.sqrt S
    have hα_pos : 0 < α := div_pos zero_lt_one (Real.sqrt_pos.mpr hS_pos)
    have hα2 : α ^ 2 = 1 / S := by
      dsimp [α]; rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hS_pos)]
    let u : SpinorField3 := fun x r => α * v x r
    refine ⟨u, fun r => contDiff_const.mul (hv_cd r),
      fun r => HasCompactSupport.comp_left (hv_cpt r) (mul_zero α), ?_, ?_⟩
    · have hpd : ∀ (j : Fin 3) (r : Fin 8),
          (∫ x : Vec3, (pderiv3 j (fun y => u y r) x) ^ 2) =
            α ^ 2 * ∫ x : Vec3, (pderiv3 j (fun y => v y r) x) ^ 2 := by
        intro j r
        have hfn : (fun x : Vec3 => (pderiv3 j (fun y => u y r) x) ^ 2) =
            fun x : Vec3 => α ^ 2 * (pderiv3 j (fun y => v y r) x) ^ 2 := by
          ext x
          have hd : pderiv3 j (fun y => α * v y r) x = α * pderiv3 j (fun y => v y r) x :=
            pderiv3_const_mul j α ((hv_cd r).differentiable (by norm_num) x)
          dsimp [u]; rw [hd]; ring
        rw [hfn, integral_const_mul]
      simp_rw [hpd, ← Finset.mul_sum]
      change α ^ 2 * S = 1
      rw [hα2, one_div_mul_cancel (ne_of_gt hS_pos)]
    · have hD : ∀ x : Vec3, senWittenDirac3 g0 k0 u x = α • senWittenDirac3 g0 k0 v x := by
        intro x
        have hcov : ∀ i : Fin 3, senWittenCov3 g0 k0 u x i = α • senWittenCov3 g0 k0 v x i := by
          intro i; ext r
          have hd : pderiv3 i (fun y => α * v y r) x = α * pderiv3 i (fun y => v y r) x :=
            pderiv3_const_mul i α ((hv_cd r).differentiable (by norm_num) x)
          have hmv : (senWittenConnMat3 g0 k0 x i).mulVec (u x) r =
              α * (senWittenConnMat3 g0 k0 x i).mulVec (v x) r := by
            simp only [Matrix.mulVec, dotProduct, u]
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ => by ring
          show pderiv3 i (fun y => u y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (u x) r =
            α * (pderiv3 i (fun y => v y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (v x) r)
          dsimp only [u]
          rw [hd, hmv]; ring
        unfold senWittenDirac3
        simp_rw [hcov, Matrix.mulVec_smul, ← Finset.smul_sum]
      have hfn : (fun x : Vec3 => volForm3 g0 x *
          dotProduct (senWittenDirac3 g0 k0 u x) (senWittenDirac3 g0 k0 u x)) =
          fun x : Vec3 => α ^ 2 * (volForm3 g0 x *
            dotProduct (senWittenDirac3 g0 k0 v x) (senWittenDirac3 g0 k0 v x)) := by
        ext x
        rw [hD x, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        ring
      rw [hfn, integral_const_mul]
      calc α ^ 2 * (∫ x : Vec3, volForm3 g0 x *
              dotProduct (senWittenDirac3 g0 k0 v x) (senWittenDirac3 g0 k0 v x))
          < α ^ 2 * (cn * S) := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hα_pos)
        _ = cn := by rw [hα2]; field_simp [ne_of_gt hS_pos]
  classical
  let u : ℕ → SpinorField3 := fun n => Classical.choose (hex_seq n)
  have hu_cd : ∀ (n : ℕ) (r : Fin 8), ContDiff ℝ 2 (fun x => u n x r) :=
    fun n => (Classical.choose_spec (hex_seq n)).1
  have hu_cpt : ∀ (n : ℕ) (r : Fin 8), HasCompactSupport (fun x => u n x r) :=
    fun n => (Classical.choose_spec (hex_seq n)).2.1
  have hu_grad1 : ∀ n : ℕ,
      (∑ j : Fin 3, ∑ r : Fin 8, ∫ x : Vec3, (pderiv3 j (fun y => u n y r) x) ^ 2) = 1 :=
    fun n => (Classical.choose_spec (hex_seq n)).2.2.1
  have hu_dirac : ∀ n : ℕ,
      (∫ x : Vec3, volForm3 g0 x *
        dotProduct (senWittenDirac3 g0 k0 (u n) x) (senWittenDirac3 g0 k0 (u n) x)) <
        1 / ((n : ℝ) + 1) ^ 2 :=
    fun n => (Classical.choose_spec (hex_seq n)).2.2.2
  obtain ⟨hdu2_int, hdu2_bd_r, hu6_all, N0, N_start, δ0, hδ0_pos, h_interior_mass⟩ :=
    coercive_interior_mass_lower_bound hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hu_cd hu_cpt hu_grad1 hu_dirac
  obtain ⟨φ, w, hφ_mono, hw_L6, hw_weak, hlim_balls⟩ :=
    coercive_rellich_diagonal_weak_limit hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 hu_cd hu_cpt hu_dirac hdu2_int hdu2_bd_r hu6_all
  have hw_zero := weakSenWittenDiracZero_eq_zero_ae hg_smooth hk_smooth hvac hh_c0
    hdh_L2 hdh_L3 hk_L2 hk_L3 hw_weak (Or.inr hw_L6)
  have hw_int0 : (∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) ((N0 : ℝ) + 1), (w x r) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun r _ => integral_eq_zero_of_ae ?_
    refine ae_restrict_of_ae ?_
    filter_upwards [hw_zero r] with x hx
    dsimp only [Pi.zero_apply] at hx ⊢
    rw [hx]; ring
  have hge_δ0 : ∀ᶠ k : ℕ in atTop,
      δ0 ≤ ∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) ((N0 : ℝ) + 1), (u (φ k) x r) ^ 2 := by
    filter_upwards [Filter.eventually_ge_atTop N_start] with k hk
    exact h_interior_mass (φ k) (le_trans hk (hφ_mono.id_le k))
  have hδ0_le0 : δ0 ≤ ∑ r : Fin 8, ∫ x in Metric.ball (0 : Vec3) ((N0 : ℝ) + 1), (w x r) ^ 2 :=
    ge_of_tendsto (hlim_balls N0) hge_δ0
  rw [hw_int0] at hδ0_le0
  linarith

/-! ### 4B. Hilbert orthogonal projection and `L⁶` weak harmonic Sen–Witten spinor existence -/

abbrev SpinorL2Space3 : Type :=
  PiLp 2 (fun _ : Fin 8 => Lp ℝ 2 (volume : Measure Vec3))

private lemma lp_coeFn_finsetSum {ι : Type*} [DecidableEq ι] {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → Lp ℝ p (volume : Measure Vec3)) :
    (((∑ i ∈ s, f i : Lp ℝ p (volume : Measure Vec3)) : Vec3 → ℝ)) =ᵐ[volume]
      fun x : Vec3 => ∑ i ∈ s, (f i : Vec3 → ℝ) x := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ p (volume : Measure Vec3)] with x hx
      exact hx
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx hsum
      change ((f a + ∑ i ∈ s, f i : Lp ℝ p volume) : Vec3 → ℝ) x = _
      rw [hx, Pi.add_apply, hsum]

private lemma memLp_two_bdd_mul3 {b f : Vec3 → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hb_meas : AEStronglyMeasurable b volume)
    (hb_bd : ∀ x : Vec3, |b x| ≤ C)
    (hf : MemLp f 2 (volume : Measure Vec3)) :
    MemLp (fun x => b x * f x) 2 (volume : Measure Vec3) ∧
      (∫ x : Vec3, (b x * f x) ^ 2) ≤ C ^ 2 * ∫ x : Vec3, (f x) ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x : Vec3 => b x * f x) volume :=
    hb_meas.mul hf.aestronglyMeasurable
  have hpw : ∀ x : Vec3, (b x * f x) ^ 2 ≤ C ^ 2 * (f x) ^ 2 := fun x => by
    rw [mul_pow, ← sq_abs (b x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb_bd x) 2) (sq_nonneg _)
  have hint : Integrable (fun x : Vec3 => (b x * f x) ^ 2) volume := by
    refine (hf.integrable_sq.const_mul (C ^ 2)).mono' (hmeas.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpw x
  have hmem : MemLp (fun x => b x * f x) 2 (volume : Measure Vec3) := by
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine hint.congr (Eventually.of_forall fun x => ?_)
    dsimp only; rw [Real.norm_eq_abs, sq_abs]
  rw [← integral_const_mul]
  exact ⟨hmem, integral_mono hint (hf.integrable_sq.const_mul (C ^ 2)) hpw⟩

private lemma tendsto_lp_two_bdd_mul3 [Fact ((1 : ℝ≥0∞) ≤ 2)]
    {b : Vec3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb_meas : AEStronglyMeasurable b volume)
    (hb_bd : ∀ x : Vec3, |b x| ≤ C)
    {F : ℕ → Lp ℝ 2 (volume : Measure Vec3)}
    {f : Lp ℝ 2 (volume : Measure Vec3)}
    (hF : Tendsto F atTop (nhds f)) :
    Tendsto
      (fun n : ℕ =>
        (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp (F n))).1.toLp
          (fun x => b x * (F n : Vec3 → ℝ) x))
      atTop
      (nhds
        ((memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp f)).1.toLp
          (fun x => b x * (f : Vec3 → ℝ) x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun n : ℕ => C ^ 2 * ‖F n - f‖ ^ 2) atTop (nhds 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hF).pow 2).const_mul (C ^ 2))
  have hdiff_sq : ∀ n : ℕ,
      ‖(memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp (F n))).1.toLp
          (fun x => b x * (F n : Vec3 → ℝ) x) -
        (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp f)).1.toLp
          (fun x => b x * (f : Vec3 → ℝ) x)‖ ^ 2 ≤
        C ^ 2 * ‖F n - f‖ ^ 2 := by
    intro n
    have hsub_eq :
        (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp (F n))).1.toLp
          (fun x => b x * (F n : Vec3 → ℝ) x) -
        (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp f)).1.toLp
          (fun x => b x * (f : Vec3 → ℝ) x) =
        (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp (F n - f))).1.toLp
          (fun x => b x * ((F n - f : Lp ℝ 2 (volume : Measure Vec3)) : Vec3 → ℝ) x) := by
      rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
      filter_upwards [Lp.coeFn_sub (F n) f] with x hx
      change b x * (F n : Vec3 → ℝ) x - b x * (f : Vec3 → ℝ) x =
        b x * ((F n - f : Lp ℝ 2 volume) : Vec3 → ℝ) x
      rw [hx, Pi.sub_apply]; ring
    rw [hsub_eq, norm_sq_toLp_two]
    have hle := (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp (F n - f))).2
    have hfn_norm : ‖F n - f‖ ^ 2 =
        ∫ x : Vec3, (((F n - f : Lp ℝ 2 (volume : Measure Vec3)) : Vec3 → ℝ) x) ^ 2 := by
      have hid : F n - f = (Lp.memLp (F n - f)).toLp ((F n - f : Lp ℝ 2 volume) : Vec3 → ℝ) :=
        (Lp.toLp_coeFn (F n - f) (Lp.memLp (F n - f))).symm
      conv_lhs => rw [hid]
      exact norm_sq_toLp_two (Lp.memLp (F n - f))
    rwa [← hfn_norm] at hle
  have hsq0 : Tendsto (fun n : ℕ =>
      ‖(memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp (F n))).1.toLp
          (fun x => b x * (F n : Vec3 → ℝ) x) -
        (memLp_two_bdd_mul3 hC hb_meas hb_bd (Lp.memLp f)).1.toLp
          (fun x => b x * (f : Vec3 → ℝ) x)‖ ^ 2) atTop (nhds 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hdiff_sq hsq_tend
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_lp_two_mul_of_memLp_three_tendsto_lp_six
    [Fact ((1 : ℝ≥0∞) ≤ 2)] [Fact ((1 : ℝ≥0∞) ≤ 6)]
    {M : Vec3 → ℝ}
    (hM : MemLp M 3 (volume : Measure Vec3))
    {Φ : ℕ → Lp ℝ 6 (volume : Measure Vec3)}
    {φ : Lp ℝ 6 (volume : Measure Vec3)}
    (hΦ : Tendsto Φ atTop (nhds φ)) :
    Tendsto
      (fun n : ℕ =>
        (memLp_two_mul_of_memLp_three_six hM (Lp.memLp (Φ n))).toLp
          (fun x => M x * (Φ n : Vec3 → ℝ) x))
      atTop
      (nhds
        ((memLp_two_mul_of_memLp_three_six hM (Lp.memLp φ)).toLp
          (fun x => M x * (φ : Vec3 → ℝ) x))) := by
  have hM3 : Integrable (fun x : Vec3 => |M x| ^ 3) volume := by
    have h := hM.integrable_norm_rpow (by norm_num : (3 : ℝ≥0∞) ≠ 0) (by norm_num)
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat] using h
  let I_M : ℝ := ∫ x : Vec3, |M x| ^ 3
  have hIM_nn : 0 ≤ I_M := integral_nonneg fun _ => by positivity
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq0 : Tendsto (fun n : ℕ =>
      ‖(memLp_two_mul_of_memLp_three_six hM (Lp.memLp (Φ n))).toLp
          (fun x => M x * (Φ n : Vec3 → ℝ) x) -
        (memLp_two_mul_of_memLp_three_six hM (Lp.memLp φ)).toLp
          (fun x => M x * (φ : Vec3 → ℝ) x)‖ ^ 2) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (max ((I_M + 1) / (ε / 2)) 1)
    have hK_gt1 : (1 : ℝ) < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK
    let t : ℝ := 1 / (K : ℝ)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have ht_lt1 : t < 1 := by dsimp [t]; rw [div_lt_one (by positivity)]; exact hK_gt1
    have ht5_le : t ^ 5 ≤ t := by
      have h1 : t ^ 5 ≤ t ^ 1 :=
        pow_le_pow_of_le_one (le_of_lt ht_pos) (le_of_lt ht_lt1) (by norm_num)
      simpa using h1
    have ht_term : (2 / 3 : ℝ) * t ^ 5 * I_M < ε / 2 := by
      have h1 : (I_M + 1) / (ε / 2) < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
      have h2 : t < (ε / 2) / (I_M + 1) := by
        dsimp [t]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < ε / 2)).mp h1
        linarith
      calc (2 / 3 : ℝ) * t ^ 5 * I_M
          ≤ 1 * t * I_M := by nlinarith
        _ < ((ε / 2) / (I_M + 1)) * (I_M + 1) := by
            nlinarith [mul_lt_mul_of_pos_right h2 (show 0 < I_M + 1 by positivity)]
        _ = ε / 2 := div_mul_cancel₀ (ε / 2) (by positivity)
    have hΦ6_tend : Tendsto (fun n : ℕ => ‖Φ n - φ‖ ^ 6) atTop (nhds 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hΦ).pow 6)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hΦ6_tend)
      ((ε / 2) / ((1 / 3 : ℝ) * (t⁻¹) ^ 10)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have hsub_eq :
        (memLp_two_mul_of_memLp_three_six hM (Lp.memLp (Φ n))).toLp
          (fun x => M x * (Φ n : Vec3 → ℝ) x) -
        (memLp_two_mul_of_memLp_three_six hM (Lp.memLp φ)).toLp
          (fun x => M x * (φ : Vec3 → ℝ) x) =
        (memLp_two_mul_of_memLp_three_six hM (Lp.memLp (Φ n - φ))).toLp
          (fun x => M x * ((Φ n - φ : Lp ℝ 6 (volume : Measure Vec3)) : Vec3 → ℝ) x) := by
      rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
      filter_upwards [Lp.coeFn_sub (Φ n) φ] with x hx
      change M x * (Φ n : Vec3 → ℝ) x - M x * (φ : Vec3 → ℝ) x =
        M x * ((Φ n - φ : Lp ℝ 6 volume) : Vec3 → ℝ) x
      rw [hx, Pi.sub_apply]; ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), hsub_eq, norm_sq_toLp_two]
    let δn : Vec3 → ℝ := ((Φ n - φ : Lp ℝ 6 (volume : Measure Vec3)) : Vec3 → ℝ)
    have hδ6_int : Integrable (fun x : Vec3 => (δn x) ^ 6) volume := by
      have h := (Lp.memLp (Φ n - φ)).integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
      refine h.congr (Eventually.of_forall fun x => ?_)
      change ‖δn x‖ ^ (6 : ℝ≥0∞).toReal = (δn x) ^ 6
      rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
      have habs2 : |δn x| ^ 2 = (δn x) ^ 2 := sq_abs _
      calc |δn x| ^ 6 = (|δn x| ^ 2) ^ 3 := by ring
        _ = (δn x) ^ 6 := by rw [habs2]; ring
    have hδ6_eq : (∫ x : Vec3, (δn x) ^ 6) = ‖Φ n - φ‖ ^ 6 := by
      have hid : Φ n - φ = (Lp.memLp (Φ n - φ)).toLp δn :=
        (Lp.toLp_coeFn (Φ n - φ) (Lp.memLp (Φ n - φ))).symm
      conv_rhs => rw [hid]
      exact (norm_pow6_toLp_six (Lp.memLp (Φ n - φ))).symm
    have hMδ_int : Integrable (fun x : Vec3 => (M x * δn x) ^ 2) volume :=
      (memLp_two_mul_of_memLp_three_six hM (Lp.memLp (Φ n - φ))).integrable_sq
    have hpw : ∀ x : Vec3,
        (M x * δn x) ^ 2 ≤
          ((2 / 3 : ℝ) * t ^ 5) * |M x| ^ 3 + ((1 / 3 : ℝ) * (t⁻¹) ^ 10) * (δn x) ^ 6 := by
      intro x
      have hy := three_mul_sq_mul_sq_le (u := t * |M x|) (by positivity) ((t⁻¹) ^ 2 * δn x)
      have hlhs : (t ^ 2 / 3) * (3 * (t * |M x|) ^ 2 * ((t⁻¹) ^ 2 * δn x) ^ 2) =
          (M x * δn x) ^ 2 := by
        have habs : |M x| ^ 2 = (M x) ^ 2 := sq_abs (M x)
        field_simp [ne_of_gt ht_pos]
        nlinarith [habs]
      have hrhs : (t ^ 2 / 3) * (2 * (t * |M x|) ^ 3 + ((t⁻¹) ^ 2 * δn x) ^ 6) =
          ((2 / 3 : ℝ) * t ^ 5) * |M x| ^ 3 + ((1 / 3 : ℝ) * (t⁻¹) ^ 10) * (δn x) ^ 6 := by
        field_simp [ne_of_gt ht_pos]
      have hm := mul_le_mul_of_nonneg_left hy (show 0 ≤ t ^ 2 / 3 by positivity)
      rwa [hlhs, hrhs] at hm
    have hint_le : (∫ x : Vec3, (M x * δn x) ^ 2) ≤
        ∫ x : Vec3, (((2 / 3 : ℝ) * t ^ 5) * |M x| ^ 3 +
          ((1 / 3 : ℝ) * (t⁻¹) ^ 10) * (δn x) ^ 6) :=
      integral_mono hMδ_int ((hM3.const_mul _).add (hδ6_int.const_mul _)) hpw
    rw [integral_add (hM3.const_mul _) (hδ6_int.const_mul _),
      integral_const_mul, integral_const_mul, hδ6_eq] at hint_le
    have hN_lt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_lt
    have h2 : ((1 / 3 : ℝ) * (t⁻¹) ^ 10) * ‖Φ n - φ‖ ^ 6 < ε / 2 := by
      have := (lt_div_iff₀ (show 0 < (1 / 3 : ℝ) * (t⁻¹) ^ 10 by positivity)).mp hN_lt
      linarith
    change (∫ x : Vec3, (M x * δn x) ^ 2) < ε
    linarith
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

private lemma integral_c1_mul_pderiv3_cpt (j : Fin 3) {u ζ : Vec3 → ℝ}
    (hu : ContDiff ℝ 1 u) (hζ : ContDiff ℝ 1 ζ) (hζ_cpt : HasCompactSupport ζ) :
    (∫ x : Vec3, u x * pderiv3 j ζ x) = -∫ x : Vec3, pderiv3 j u x * ζ x := by
  have hprod_cd : ContDiff ℝ 1 (fun x : Vec3 => u x * ζ x) := hu.mul hζ
  have hprod_cpt : HasCompactSupport (fun x : Vec3 => u x * ζ x) :=
    HasCompactSupport.intro hζ_cpt.isCompact fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have h0 := integral_pderiv3_eq_zero_of_hasCompactSupport j hprod_cd hprod_cpt
  have hpt : (fun x : Vec3 => pderiv3 j (fun y => u y * ζ y) x) =
      fun x : Vec3 => pderiv3 j u x * ζ x + u x * pderiv3 j ζ x := by
    ext x
    exact pderiv3_mul j (hu.differentiable one_ne_zero x) (hζ.differentiable one_ne_zero x)
  have hi1 : Integrable (fun x : Vec3 => pderiv3 j u x * ζ x) volume :=
    (((contDiff_pderiv3 j hu).continuous.mul hζ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hζ_cpt.isCompact fun x hx => by
        simp only [Pi.mul_apply]; rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]))
  have hi2 : Integrable (fun x : Vec3 => u x * pderiv3 j ζ x) volume :=
    ((hu.continuous.mul (contDiff_pderiv3 j hζ).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hζ_cpt.isCompact fun x hx => by
        have hopen : IsOpen (tsupport ζ)ᶜ := isOpen_compl_iff.mpr hζ_cpt.isCompact.isClosed
        have hev : ζ =ᶠ[nhds x] 0 := by
          filter_upwards [hopen.mem_nhds hx] with y hy using image_eq_zero_of_notMem_tsupport hy
        change u x * pderiv3 j ζ x = 0
        simp [pderiv3, hev.fderiv_eq]))
  rw [hpt, integral_add hi1 hi2] at h0
  linarith

/-- **Existence of an `L⁶` Weak Harmonic Sen–Witten Spinor Perturbation `φ^{(A)}`**
(Hilbert orthogonal projection + `coercive_senWittenDirac3_on_C2c` + `ker_weak(𝒟̂) ∩ L² = {0}`):
For every `C³ × C²` vacuum initial data set `(g₀, k₀)` on `ℝ³` with `g₀ - I₃ ∈ C⁰₀(ℝ³)` and
`∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)` and every spinor index `A : Fin 8`, there exist `φ : SpinorField3`
and `g : Fin 3 → SpinorField3` such that `φ ∈ L⁶(ℝ³; ℝ⁸)`, `g_j ∈ L²(ℝ³; ℝ⁸)` is the distributional
partial derivative `∂_j φ`, and `∑_i γ^i(x) (g_i(x) + M_i(x) (e_A + φ(x))) = 0` a.e. on `ℝ³`. -/
theorem exists_weak_harmonic_senWitten_spinor_L6
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    (A : Fin 8) :
    ∃ (φ : SpinorField3) (g : Fin 3 → SpinorField3),
      (∀ r : Fin 8, MemLp (fun x : Vec3 => φ x r) 6 (volume : Measure Vec3)) ∧
      (∀ (j : Fin 3) (r : Fin 8), MemLp (fun x : Vec3 => g j x r) 2 (volume : Measure Vec3)) ∧
      (∀ (j : Fin 3) (r : Fin 8) (ζ : Vec3 → ℝ),
        ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          (∫ x : Vec3, φ x r * pderiv3 j ζ x) = -∫ x : Vec3, g j x r * ζ x) ∧
      (∀ᵐ x : Vec3 ∂volume,
        ∑ i : Fin 3,
          (cliffGamma3 g0 x i).mulVec
            (g i x + (senWittenConnMat3 g0 k0 x i).mulVec
              ((Pi.single A (1 : ℝ) : Spinor8) + φ x)) = 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨c_vol, B, _, hcvol_pos, hB1, _, hvol_bds, hFEB_bds, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous)
      hvac.riemannian hh_c0
  obtain ⟨hcd_M, hLp_M⟩ :=
    senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hvac.riemannian hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3
  obtain ⟨c_star, hcstar_pos, hcoerc⟩ :=
    coercive_senWittenDirac3_on_C2c hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3
  have hsqrt_vol_cont : Continuous (fun x : Vec3 => Real.sqrt (volForm3 g0 x)) :=
    Real.continuous_sqrt.comp hc_vol.continuous
  have hDirac_memLp : ∀ {u : SpinorField3},
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) →
      (∀ r : Fin 8, HasCompactSupport (fun x => u x r)) →
      ∀ r : Fin 8,
        MemLp (fun x : Vec3 => Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 u x r) 2 volume := by
    intro u hu_cd hu_cpt r
    have hgam_c : ∀ (i : Fin 3) (r' s : Fin 8), Continuous (fun x => cliffGamma3 g0 x i r' s) := by
      intro i r' s
      have hfn : (fun x : Vec3 => cliffGamma3 g0 x i r' s) =
          fun x : Vec3 => ∑ a : Fin 3, choleskyE g0 x a i * cliffEa a r' s := by
        ext x; simp [cliffGamma3, Matrix.sum_apply]
      rw [hfn]
      exact continuous_finsetSum Finset.univ fun a _ => (hc_E a i).continuous.mul continuous_const
    have hcov_c : ∀ (i : Fin 3) (s : Fin 8), Continuous (fun x => senWittenCov3 g0 k0 u x i s) :=
      fun i s => (contDiff_pderiv3 i (hu_cd s)).continuous.add
        (continuous_connMat_mulVec3 hcd_M (fun q => (hu_cd q).continuous) i s)
    have hc : Continuous (fun x : Vec3 =>
        Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 u x r) := by
      refine hsqrt_vol_cont.mul ?_
      have hfnD : (fun x : Vec3 => senWittenDirac3 g0 k0 u x r) =
          fun x : Vec3 => ∑ i : Fin 3, ∑ s : Fin 8,
            cliffGamma3 g0 x i r s * senWittenCov3 g0 k0 u x i s := by
        ext x; simp [senWittenDirac3, Matrix.mulVec, dotProduct]
      rw [hfnD]
      exact continuous_finsetSum Finset.univ fun i _ =>
        continuous_finsetSum Finset.univ fun s _ => (hgam_c i r s).mul (hcov_c i s)
    have hcpt : HasCompactSupport (fun x : Vec3 =>
        Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 u x r) := by
      refine HasCompactSupport.intro (isCompact_iUnion fun q => (hu_cpt q).isCompact) fun x hx => ?_
      simp only [Set.mem_iUnion, not_exists] at hx
      have hev : ∀ q : Fin 8, (fun y => u y q) =ᶠ[nhds x] 0 := fun q => by
        have hopen : IsOpen (tsupport fun y => u y q)ᶜ :=
          isOpen_compl_iff.mpr (hu_cpt q).isCompact.isClosed
        filter_upwards [hopen.mem_nhds (hx q)] with y hy using
          image_eq_zero_of_notMem_tsupport (f := fun y => u y q) hy
      have hcov0 : ∀ i : Fin 3, senWittenCov3 g0 k0 u x i = 0 := fun i => by
        unfold senWittenCov3 pderivSpinor3; ext q
        have hpd0 : pderiv3 i (fun y => u y q) x = 0 := by simp [pderiv3, (hev q).fderiv_eq]
        have hu0 : u x = 0 := by
          ext s; exact image_eq_zero_of_notMem_tsupport (f := fun y => u y s) (hx s)
        simp [hpd0, hu0]
      have hd0 : senWittenDirac3 g0 k0 u x = 0 := by unfold senWittenDirac3; simp [hcov0]
      change Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 u x r = 0
      rw [hd0]; simp
    exact hc.memLp_of_hasCompactSupport hcpt
  have hDirac_add : ∀ {u v : SpinorField3},
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) →
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => v x r)) →
      ∀ x : Vec3, senWittenDirac3 g0 k0 (u + v) x =
        senWittenDirac3 g0 k0 u x + senWittenDirac3 g0 k0 v x := by
    intro u v hu hv x
    have hcov : ∀ i : Fin 3, senWittenCov3 g0 k0 (u + v) x i =
        senWittenCov3 g0 k0 u x i + senWittenCov3 g0 k0 v x i := by
      intro i; ext r
      have hd : pderiv3 i (fun y => u y r + v y r) x =
          pderiv3 i (fun y => u y r) x + pderiv3 i (fun y => v y r) x :=
        pderiv3_add i ((hu r).differentiable (by norm_num) x) ((hv r).differentiable (by norm_num) x)
      have hmv : (senWittenConnMat3 g0 k0 x i).mulVec ((u + v) x) =
          (senWittenConnMat3 g0 k0 x i).mulVec (u x) +
          (senWittenConnMat3 g0 k0 x i).mulVec (v x) := Matrix.mulVec_add _ _ _
      show pderiv3 i (fun y => u y r + v y r) x +
          (senWittenConnMat3 g0 k0 x i).mulVec ((u + v) x) r =
        (pderiv3 i (fun y => u y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (u x) r) +
        (pderiv3 i (fun y => v y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (v x) r)
      rw [hd, hmv]; simp only [Pi.add_apply]; ring
    unfold senWittenDirac3
    simp_rw [hcov, Matrix.mulVec_add, Finset.sum_add_distrib]
  have hDirac_sub : ∀ {u v : SpinorField3},
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) →
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => v x r)) →
      ∀ x : Vec3, senWittenDirac3 g0 k0 (u - v) x =
        senWittenDirac3 g0 k0 u x - senWittenDirac3 g0 k0 v x := by
    intro u v hu hv x
    have hcov : ∀ i : Fin 3, senWittenCov3 g0 k0 (u - v) x i =
        senWittenCov3 g0 k0 u x i - senWittenCov3 g0 k0 v x i := by
      intro i; ext r
      have hd : pderiv3 i (fun y => u y r - v y r) x =
          pderiv3 i (fun y => u y r) x - pderiv3 i (fun y => v y r) x :=
        pderiv3_sub i ((hu r).differentiable (by norm_num) x) ((hv r).differentiable (by norm_num) x)
      have hmv : (senWittenConnMat3 g0 k0 x i).mulVec ((u - v) x) =
          (senWittenConnMat3 g0 k0 x i).mulVec (u x) -
          (senWittenConnMat3 g0 k0 x i).mulVec (v x) := Matrix.mulVec_sub _ _ _
      show pderiv3 i (fun y => u y r - v y r) x +
          (senWittenConnMat3 g0 k0 x i).mulVec ((u - v) x) r =
        (pderiv3 i (fun y => u y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (u x) r) -
        (pderiv3 i (fun y => v y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (v x) r)
      rw [hd, hmv]; simp only [Pi.sub_apply]; ring
    unfold senWittenDirac3
    simp_rw [hcov, Matrix.mulVec_sub, Finset.sum_sub_distrib]
  have hDirac_smul : ∀ (c : ℝ) {u : SpinorField3},
      (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) →
      ∀ x : Vec3, senWittenDirac3 g0 k0 (c • u) x = c • senWittenDirac3 g0 k0 u x := by
    intro c u hu x
    have hcov : ∀ i : Fin 3, senWittenCov3 g0 k0 (c • u) x i =
        c • senWittenCov3 g0 k0 u x i := by
      intro i; ext r
      have hd : pderiv3 i (fun y => c * u y r) x = c * pderiv3 i (fun y => u y r) x :=
        pderiv3_const_mul i c ((hu r).differentiable (by norm_num) x)
      have hmv : (senWittenConnMat3 g0 k0 x i).mulVec (c • u x) =
          c • (senWittenConnMat3 g0 k0 x i).mulVec (u x) := Matrix.mulVec_smul _ _ _
      show pderiv3 i (fun y => c * u y r) x +
          (senWittenConnMat3 g0 k0 x i).mulVec (c • u x) r =
        c * (pderiv3 i (fun y => u y r) x + (senWittenConnMat3 g0 k0 x i).mulVec (u x) r)
      rw [hd, hmv]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    unfold senWittenDirac3
    simp_rw [hcov, Matrix.mulVec_smul, ← Finset.smul_sum]
  let V0 : Submodule ℝ SpinorL2Space3 :=
    { carrier := {Y : SpinorL2Space3 |
        ∃ u : SpinorField3,
          (∀ r : Fin 8, ContDiff ℝ 2 (fun x => u x r)) ∧
          (∀ r : Fin 8, HasCompactSupport (fun x => u x r)) ∧
          ∀ r : Fin 8, (Y.ofLp r : Vec3 → ℝ) =ᵐ[volume]
            fun x => Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 u x r}
      zero_mem' := by
        refine ⟨0, fun _ => contDiff_const,
          fun _ => HasCompactSupport.intro isCompact_empty (fun _ _ => rfl), fun r => ?_⟩
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure Vec3)] with x hx
        have hd0 : senWittenDirac3 g0 k0 0 x r = 0 := by
          unfold senWittenDirac3 senWittenCov3 pderivSpinor3
          have h0 : (fun _ : Fin 8 => (0 : ℝ)) = (0 : Spinor8) := rfl
          simp [pderiv3_const, h0]
        change ((0 : Lp ℝ 2 volume) : Vec3 → ℝ) x = _
        rw [hx, hd0]; simp
      add_mem' := by
        rintro Y1 Y2 ⟨u, hu_cd, hu_cpt, hu_ae⟩ ⟨v, hv_cd, hv_cpt, hv_ae⟩
        refine ⟨u + v, fun r => (hu_cd r).add (hv_cd r),
          fun r => (hu_cpt r).add (hv_cpt r), fun r => ?_⟩
        filter_upwards [Lp.coeFn_add (Y1.ofLp r) (Y2.ofLp r), hu_ae r, hv_ae r]
          with x hx h1 h2
        change ((Y1.ofLp r + Y2.ofLp r : Lp ℝ 2 volume) : Vec3 → ℝ) x = _
        rw [hx, Pi.add_apply, h1, h2, hDirac_add hu_cd hv_cd x, Pi.add_apply]
        ring
      smul_mem' := by
        rintro c Y ⟨u, hu_cd, hu_cpt, hu_ae⟩
        refine ⟨c • u, fun r => contDiff_const.mul (hu_cd r),
          fun r => HasCompactSupport.comp_left (hu_cpt r) (mul_zero c), fun r => ?_⟩
        filter_upwards [Lp.coeFn_smul c (Y.ofLp r), hu_ae r] with x hx h1
        change ((c • Y.ofLp r : Lp ℝ 2 volume) : Vec3 → ℝ) x = _
        rw [hx, Pi.smul_apply, smul_eq_mul, h1, hDirac_smul c hu_cd x, Pi.smul_apply, smul_eq_mul]
        ring }
  let W : Submodule ℝ SpinorL2Space3 := V0.topologicalClosure
  have hW_closed : IsClosed (W : Set SpinorL2Space3) := V0.isClosed_topologicalClosure
  have : CompleteSpace W := hW_closed.completeSpace_coe
  let eA : Spinor8 := Pi.single A (1 : ℝ)
  let b_coeff : Fin 3 → Fin 8 → Fin 8 → Vec3 → ℝ := fun i r s x =>
    Real.sqrt (volForm3 g0 x) * cliffGamma3 g0 x i r s
  let B_gam : ℝ := Real.sqrt B * (3 * B * ∑ a : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8, |cliffEa a r s|)
  have hBgam_nn : 0 ≤ B_gam := by
    dsimp [B_gam]
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hb_cont : ∀ (i : Fin 3) (r s : Fin 8), Continuous (b_coeff i r s) := by
    intro i r s
    refine hsqrt_vol_cont.mul ?_
    have hfn : (fun x : Vec3 => cliffGamma3 g0 x i r s) =
        fun x : Vec3 => ∑ a : Fin 3, choleskyE g0 x a i * cliffEa a r s := by
      ext x; simp [cliffGamma3, Matrix.sum_apply]
    rw [hfn]
    exact continuous_finsetSum Finset.univ fun a _ => (hc_E a i).continuous.mul continuous_const
  have hb_bd : ∀ (i : Fin 3) (r s : Fin 8) (x : Vec3), |b_coeff i r s x| ≤ B_gam := by
    intro i r s x
    dsimp [b_coeff]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : Real.sqrt (volForm3 g0 x) ≤ Real.sqrt B := Real.sqrt_le_sqrt (hvol_bds x).2
    have h2 : |cliffGamma3 g0 x i r s| ≤
        3 * B * ∑ a : Fin 3, ∑ r' : Fin 8, ∑ s' : Fin 8, |cliffEa a r' s'| := by
      have hfn : cliffGamma3 g0 x i r s = ∑ a : Fin 3, choleskyE g0 x a i * cliffEa a r s := by
        simp [cliffGamma3, Matrix.sum_apply]
      rw [hfn]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have hsum_le : (∑ a : Fin 3, |choleskyE g0 x a i * cliffEa a r s|) ≤
          ∑ a : Fin 3, B * (∑ a' : Fin 3, ∑ r' : Fin 8, ∑ s' : Fin 8, |cliffEa a' r' s'|) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [abs_mul]
        refine mul_le_mul (hFEB_bds x i a).2.1 ?_ (abs_nonneg _) (by positivity)
        have ha1 := Finset.single_le_sum (f := fun s' : Fin 8 => |cliffEa a r s'|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
        have ha2 := Finset.single_le_sum (f := fun r' : Fin 8 => ∑ s' : Fin 8, |cliffEa a r' s'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
        have ha3 := Finset.single_le_sum
          (f := fun a' : Fin 3 => ∑ r' : Fin 8, ∑ s' : Fin 8, |cliffEa a' r' s'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ a)
        exact le_trans ha1 (le_trans ha2 ha3)
      refine le_trans hsum_le ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      linarith
    exact mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
  let fA_raw : Fin 8 → Vec3 → ℝ := fun r x =>
    Real.sqrt (volForm3 g0 x) *
      (∑ i : Fin 3, (cliffGamma3 g0 x i).mulVec ((senWittenConnMat3 g0 k0 x i).mulVec eA) r)
  have hfA_mem : ∀ r : Fin 8, MemLp (fA_raw r) 2 volume := by
    intro r
    have hfn : fA_raw r = fun x : Vec3 =>
        ∑ i : Fin 3, ∑ s : Fin 8, b_coeff i r s x * senWittenConnMat3 g0 k0 x i s A := by
      ext x
      dsimp [fA_raw, b_coeff, eA]
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hfn]
    exact memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum Finset.univ fun s _ =>
        (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
          (hb_bd i r s) (hLp_M i s A).1).1
  let F_A : SpinorL2Space3 := (WithLp.equiv 2 _).symm fun r => (hfA_mem r).toLp (fA_raw r)
  let P_A : SpinorL2Space3 := W.starProjection (-F_A)
  have hPA_mem_W : P_A ∈ W := Submodule.starProjection_apply_mem W (-F_A)
  have horth : ∀ Y ∈ V0, inner ℝ Y (F_A + P_A) = 0 := by
    intro Y hY
    have hYW : Y ∈ W := Submodule.le_topologicalClosure V0 hY
    have hmem_orth := Submodule.sub_starProjection_mem_orthogonal (K := W) (-F_A)
    have h0 : inner ℝ Y ((-F_A) - P_A) = 0 :=
      (Submodule.mem_orthogonal W ((-F_A) - P_A)).mp hmem_orth Y hYW
    have hneg : (-F_A) - P_A = -(F_A + P_A) := by abel
    rw [hneg, inner_neg_right, neg_eq_zero] at h0
    exact h0
  have hPA_cl : P_A ∈ closure (V0 : Set SpinorL2Space3) := by
    rwa [← V0.topologicalClosure_coe]
  have hex_Y : ∀ n : ℕ, ∃ Y ∈ V0, dist Y P_A < 1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨Y, hYV0, hdist⟩ :=
      Metric.mem_closure_iff.mp hPA_cl (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨Y, hYV0, by rwa [dist_comm]⟩
  classical
  let Y_seq : ℕ → SpinorL2Space3 := fun n => Classical.choose (hex_Y n)
  have hY_mem : ∀ n : ℕ, Y_seq n ∈ V0 := fun n => (Classical.choose_spec (hex_Y n)).1
  have hY_dist : ∀ n : ℕ, dist (Y_seq n) P_A < 1 / ((n : ℝ) + 1) :=
    fun n => (Classical.choose_spec (hex_Y n)).2
  have hY_tend : Tendsto Y_seq atTop (nhds P_A) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => lt_trans (hY_dist n) ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have := (div_lt_iff₀ hε).mp h1
    linarith
  let u : ℕ → SpinorField3 := fun n => Classical.choose (hY_mem n)
  have hu_cd : ∀ (n : ℕ) (r : Fin 8), ContDiff ℝ 2 (fun x => u n x r) :=
    fun n => (Classical.choose_spec (hY_mem n)).1
  have hu_cpt : ∀ (n : ℕ) (r : Fin 8), HasCompactSupport (fun x => u n x r) :=
    fun n => (Classical.choose_spec (hY_mem n)).2.1
  have hu_Yae : ∀ (n : ℕ) (r : Fin 8),
      ((Y_seq n).ofLp r : Vec3 → ℝ) =ᵐ[volume]
        fun x => Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 (u n) x r :=
    fun n => (Classical.choose_spec (hY_mem n)).2.2
  have hY_diff_norm : ∀ n m : ℕ,
      ‖Y_seq n - Y_seq m‖ ^ 2 =
        ∫ x : Vec3, volForm3 g0 x *
          dotProduct (senWittenDirac3 g0 k0 (u n - u m) x)
            (senWittenDirac3 g0 k0 (u n - u m) x) := by
    intro n m
    rw [PiLp.norm_sq_eq_of_L2]
    have hdiff_cd : ∀ q : Fin 8, ContDiff ℝ 2 (fun x => (u n - u m) x q) :=
      fun q => (hu_cd n q).sub (hu_cd m q)
    have hdiff_cpt : ∀ q : Fin 8, HasCompactSupport (fun x => (u n - u m) x q) :=
      fun q => (hu_cpt n q).sub (hu_cpt m q)
    have hr_eq : ∀ r : Fin 8,
        ‖(Y_seq n - Y_seq m).ofLp r‖ ^ 2 =
          ∫ x : Vec3, volForm3 g0 x * (senWittenDirac3 g0 k0 (u n - u m) x r) ^ 2 := by
      intro r
      have hmem_nm := hDirac_memLp (u := u n - u m) hdiff_cd hdiff_cpt r
      have htoLp_eq : (Y_seq n - Y_seq m).ofLp r =
          hmem_nm.toLp (fun x => Real.sqrt (volForm3 g0 x) *
            senWittenDirac3 g0 k0 (u n - u m) x r) := by
        rw [← Lp.toLp_coeFn ((Y_seq n - Y_seq m).ofLp r)
          (Lp.memLp ((Y_seq n - Y_seq m).ofLp r)), MemLp.toLp_eq_toLp_iff]
        filter_upwards [Lp.coeFn_sub ((Y_seq n).ofLp r) ((Y_seq m).ofLp r),
          hu_Yae n r, hu_Yae m r] with x hx h1 h2
        change (((Y_seq n).ofLp r - (Y_seq m).ofLp r : Lp ℝ 2 volume) : Vec3 → ℝ) x = _
        rw [hx, Pi.sub_apply, h1, h2, hDirac_sub (hu_cd n) (hu_cd m) x, Pi.sub_apply]
        ring
      rw [htoLp_eq, norm_sq_toLp_two]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [mul_pow, Real.sq_sqrt (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
    simp_rw [hr_eq]
    have hint_r : ∀ r : Fin 8,
        Integrable (fun x : Vec3 =>
          volForm3 g0 x * (senWittenDirac3 g0 k0 (u n - u m) x r) ^ 2) volume := by
      intro r
      have hmem_nm := hDirac_memLp (u := u n - u m) hdiff_cd hdiff_cpt r
      refine hmem_nm.integrable_sq.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [mul_pow, Real.sq_sqrt (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
    rw [← integral_finsetSum Finset.univ (fun r _ => hint_r r)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [dotProduct]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hgrad_mem : ∀ (n : ℕ) (j : Fin 3) (r : Fin 8),
      MemLp (pderiv3 j (fun y => u n y r)) 2 volume := by
    intro n j r
    refine (contDiff_pderiv3 j (hu_cd n r)).continuous.memLp_of_hasCompactSupport
      (HasCompactSupport.intro (hu_cpt n r).isCompact fun x hx => ?_)
    have hopen : IsOpen (tsupport fun y => u n y r)ᶜ :=
      isOpen_compl_iff.mpr (hu_cpt n r).isCompact.isClosed
    have hev : (fun y => u n y r) =ᶠ[nhds x] 0 := by
      filter_upwards [hopen.mem_nhds hx] with y hy using
        image_eq_zero_of_notMem_tsupport (f := fun y => u n y r) hy
    simp [pderiv3, hev.fderiv_eq]
  have hu_mem6 : ∀ (n : ℕ) (r : Fin 8), MemLp (fun x : Vec3 => u n x r) 6 volume :=
    fun n r => (hu_cd n r).continuous.memLp_of_hasCompactSupport (hu_cpt n r)
  let G_seq : ℕ → Fin 3 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun n j r =>
    (hgrad_mem n j r).toLp (pderiv3 j (fun y => u n y r))
  let Φ_seq : ℕ → Fin 8 → Lp ℝ 6 (volume : Measure Vec3) := fun n r =>
    (hu_mem6 n r).toLp (fun x => u n x r)
  have hY_cauchy : CauchySeq Y_seq := hY_tend.cauchySeq
  have hgrad_diff_le : ∀ n m : ℕ,
      (∑ j : Fin 3, ∑ r : Fin 8,
        ∫ x : Vec3, (pderiv3 j (fun y => (u n - u m) y r) x) ^ 2) ≤
        ‖Y_seq n - Y_seq m‖ ^ 2 / c_star := by
    intro n m
    have hc := hcoerc (u n - u m) (fun r => (hu_cd n r).sub (hu_cd m r))
      (fun r => (hu_cpt n r).sub (hu_cpt m r))
    rw [← hY_diff_norm n m] at hc
    exact (le_div_iff₀ hcstar_pos).mpr (by linarith)
  have hG_cauchy : ∀ (j : Fin 3) (r : Fin 8), CauchySeq (fun n => G_seq n j r) := by
    intro j r
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hY_cauchy (Real.sqrt c_star * ε)
      (mul_pos (Real.sqrt_pos.mpr hcstar_pos) hε)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hnorm_sq_eq : ‖G_seq n j r - G_seq m j r‖ ^ 2 =
        ∫ x : Vec3, (pderiv3 j (fun y => (u n - u m) y r) x) ^ 2 := by
      have hsub : G_seq n j r - G_seq m j r =
          ((hgrad_mem n j r).sub (hgrad_mem m j r)).toLp
            (pderiv3 j (fun y => u n y r) - pderiv3 j (fun y => u m y r)) := by
        dsimp [G_seq]; rw [← MemLp.toLp_sub]
      rw [hsub, norm_sq_toLp_two]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Pi.sub_apply]
      rw [← pderiv3_sub j ((hu_cd n r).differentiable (by norm_num) x)
        ((hu_cd m r).differentiable (by norm_num) x)]
    have hnorm_sq : ‖G_seq n j r - G_seq m j r‖ ^ 2 ≤ ‖Y_seq n - Y_seq m‖ ^ 2 / c_star := by
      rw [hnorm_sq_eq]
      have hsingle : (∫ x : Vec3, (pderiv3 j (fun y => (u n - u m) y r) x) ^ 2) ≤
          ∑ j' : Fin 3, ∑ r' : Fin 8,
            ∫ x : Vec3, (pderiv3 j' (fun y => (u n - u m) y r') x) ^ 2 := by
        have h1 := Finset.single_le_sum
          (f := fun r' : Fin 8 => ∫ x : Vec3, (pderiv3 j (fun y => (u n - u m) y r') x) ^ 2)
          (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ r)
        have h2 := Finset.single_le_sum
          (f := fun j' : Fin 3 => ∑ r' : Fin 8,
            ∫ x : Vec3, (pderiv3 j' (fun y => (u n - u m) y r') x) ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
          (Finset.mem_univ j)
        exact le_trans h1 h2
      exact le_trans hsingle (hgrad_diff_le n m)
    have hY_lt : ‖Y_seq n - Y_seq m‖ < Real.sqrt c_star * ε := by
      simpa [dist_eq_norm] using hN n hn m hm
    have hsq_lt : ‖G_seq n j r - G_seq m j r‖ ^ 2 < ε ^ 2 := by
      have h1 : ‖Y_seq n - Y_seq m‖ ^ 2 < (Real.sqrt c_star * ε) ^ 2 :=
        pow_lt_pow_left₀ hY_lt (norm_nonneg _) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (le_of_lt hcstar_pos)] at h1
      have h2 := (div_lt_iff₀ hcstar_pos).mpr (by linarith : ‖Y_seq n - Y_seq m‖ ^ 2 < ε ^ 2 * c_star)
      exact lt_of_le_of_lt hnorm_sq h2
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (le_of_lt hε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  have hΦ_cauchy : ∀ r : Fin 8, CauchySeq (fun n => Φ_seq n r) := by
    intro r
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δY : ℝ := Real.sqrt (c_star * (ε ^ 2 / 16))
    have hδY_pos : 0 < δY := by dsimp [δY]; positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hY_cauchy δY hδY_pos
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    have hsub_toLp : Φ_seq n r - Φ_seq m r =
        ((hu_mem6 n r).sub (hu_mem6 m r)).toLp (fun x => (u n - u m) x r) := by
      dsimp [Φ_seq]; rw [← MemLp.toLp_sub]; rfl
    have hgns := (memLp_six_and_norm_le_of_compactSupport_grad_L2_3
      (((hu_cd n r).sub (hu_cd m r)).of_le (by norm_num))
      ((hu_cpt n r).sub (hu_cpt m r))).2
    have hsum_r_le :
        (∑ j : Fin 3, ∫ x : Vec3, (pderiv3 j (fun y => (u n - u m) y r) x) ^ 2) ≤
          ‖Y_seq n - Y_seq m‖ ^ 2 / c_star := by
      refine le_trans ?_ (hgrad_diff_le n m)
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
      exact Finset.single_le_sum
        (f := fun r' : Fin 8 => ∑ j : Fin 3,
          ∫ x : Vec3, (pderiv3 j (fun y => (u n - u m) y r') x) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        (Finset.mem_univ r)
    have hpow6_le : ‖Φ_seq n r - Φ_seq m r‖ ^ 6 ≤ 4096 * (‖Y_seq n - Y_seq m‖ ^ 2 / c_star) ^ 3 := by
      rw [hsub_toLp, norm_pow6_toLp_six]
      exact le_trans hgns
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
            hsum_r_le 3)
          (by norm_num))
    have hY_lt : ‖Y_seq n - Y_seq m‖ < δY := by simpa [dist_eq_norm] using hN n hn m hm
    have hY2_lt : ‖Y_seq n - Y_seq m‖ ^ 2 / c_star < ε ^ 2 / 16 := by
      have h1 : ‖Y_seq n - Y_seq m‖ ^ 2 < δY ^ 2 :=
        pow_lt_pow_left₀ hY_lt (norm_nonneg _) two_ne_zero
      have hδ2 : δY ^ 2 = c_star * (ε ^ 2 / 16) := by
        dsimp [δY]; exact Real.sq_sqrt (by positivity)
      rw [hδ2] at h1
      exact (div_lt_iff₀ hcstar_pos).mpr (by linarith)
    have hpow6_lt : ‖Φ_seq n r - Φ_seq m r‖ ^ 6 < ε ^ 6 := by
      have hcube : (‖Y_seq n - Y_seq m‖ ^ 2 / c_star) ^ 3 < (ε ^ 2 / 16) ^ 3 :=
        pow_lt_pow_left₀ hY2_lt (by positivity) (by norm_num)
      have halg : (4096 : ℝ) * (ε ^ 2 / 16) ^ 3 = ε ^ 6 := by ring
      linarith
    by_contra hge
    have hle : ε ≤ ‖Φ_seq n r - Φ_seq m r‖ := le_of_not_gt hge
    have hge6 : ε ^ 6 ≤ ‖Φ_seq n r - Φ_seq m r‖ ^ 6 :=
      pow_le_pow_left₀ (le_of_lt hε) hle 6
    linarith
  have hex_G : ∀ (j : Fin 3) (r : Fin 8),
      ∃ g_lp : Lp ℝ 2 (volume : Measure Vec3), Tendsto (fun n => G_seq n j r) atTop (nhds g_lp) :=
    fun j r => cauchySeq_tendsto_of_complete (hG_cauchy j r)
  have hex_Φ : ∀ r : Fin 8,
      ∃ φ_lp : Lp ℝ 6 (volume : Measure Vec3), Tendsto (fun n => Φ_seq n r) atTop (nhds φ_lp) :=
    fun r => cauchySeq_tendsto_of_complete (hΦ_cauchy r)
  let G_lim : Fin 3 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) :=
    fun j r => Classical.choose (hex_G j r)
  have hG_tend : ∀ (j : Fin 3) (r : Fin 8),
      Tendsto (fun n => G_seq n j r) atTop (nhds (G_lim j r)) :=
    fun j r => Classical.choose_spec (hex_G j r)
  let Φ_lim : Fin 8 → Lp ℝ 6 (volume : Measure Vec3) :=
    fun r => Classical.choose (hex_Φ r)
  have hΦ_tend : ∀ r : Fin 8, Tendsto (fun n => Φ_seq n r) atTop (nhds (Φ_lim r)) :=
    fun r => Classical.choose_spec (hex_Φ r)
  let φ : SpinorField3 := fun x r => (Φ_lim r : Vec3 → ℝ) x
  let g : Fin 3 → SpinorField3 := fun j x r => (G_lim j r : Vec3 → ℝ) x
  have hφ_L6 : ∀ r : Fin 8, MemLp (fun x : Vec3 => φ x r) 6 volume :=
    fun r => Lp.memLp (Φ_lim r)
  have hg_L2 : ∀ (j : Fin 3) (r : Fin 8), MemLp (fun x : Vec3 => g j x r) 2 volume :=
    fun j r => Lp.memLp (G_lim j r)
  -- Property 3: Distributional weak derivative `∫ φ_r ∂_j ζ = -∫ g_{j, r} ζ`
  have hweak_deriv : ∀ (j : Fin 3) (r : Fin 8) (ζ : Vec3 → ℝ),
      ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        (∫ x : Vec3, φ x r * pderiv3 j ζ x) = -∫ x : Vec3, g j x r * ζ x := by
    intro j r ζ hζ_cd hζ_cpt
    have hstep_n : ∀ n : ℕ,
        (∫ x : Vec3, u n x r * pderiv3 j ζ x) = -∫ x : Vec3, pderiv3 j (fun y => u n y r) x * ζ x :=
      fun n => integral_c1_mul_pderiv3_cpt j ((hu_cd n r).of_le (by norm_num)) hζ_cd hζ_cpt
    have hζ_L2 : MemLp ζ 2 volume := hζ_cd.continuous.memLp_of_hasCompactSupport hζ_cpt
    have hrhs_lim :
        Tendsto (fun n : ℕ => -∫ x : Vec3, pderiv3 j (fun y => u n y r) x * ζ x)
          atTop (nhds (-∫ x : Vec3, g j x r * ζ x)) := by
      refine Tendsto.neg ?_
      have hinner := Filter.Tendsto.inner (𝕜 := ℝ) (hG_tend j r) (tendsto_const_nhds (x := hζ_L2.toLp ζ))
      have heq_n : ∀ n : ℕ,
          inner ℝ (G_seq n j r) (hζ_L2.toLp ζ) =
            ∫ x : Vec3, pderiv3 j (fun y => u n y r) x * ζ x := by
        intro n
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hgrad_mem n j r).coeFn_toLp, hζ_L2.coeFn_toLp] with x hx1 hx2
        change inner ℝ (((hgrad_mem n j r).toLp _ : Vec3 → ℝ) x) ((hζ_L2.toLp ζ : Vec3 → ℝ) x) = _
        rw [hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
        simp only [RCLike.re_to_real]; ring
      have heq_lim :
          inner ℝ (G_lim j r) (hζ_L2.toLp ζ) = ∫ x : Vec3, g j x r * ζ x := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hζ_L2.coeFn_toLp] with x hx2
        change inner ℝ ((G_lim j r : Vec3 → ℝ) x) ((hζ_L2.toLp ζ : Vec3 → ℝ) x) = _
        rw [hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
        simp only [RCLike.re_to_real, g]; ring
      simp_rw [heq_n] at hinner
      rwa [heq_lim] at hinner
    have hlhs_lim :
        Tendsto (fun n : ℕ => ∫ x : Vec3, u n x r * pderiv3 j ζ x)
          atTop (nhds (∫ x : Vec3, φ x r * pderiv3 j ζ x)) := by
      obtain ⟨R0, hR0_sub⟩ := hζ_cpt.isCompact.isBounded.subset_ball (0 : Vec3)
      let Rζ : ℝ := max R0 1
      have hRζ_pos : 0 < Rζ := lt_of_lt_of_le zero_lt_one (le_max_right R0 1)
      have hsub_Rζ : tsupport ζ ⊆ Metric.ball (0 : Vec3) Rζ :=
        Set.Subset.trans hR0_sub (Metric.ball_subset_ball (le_max_left R0 1))
      have hdζ_zero : ∀ x ∉ Metric.ball (0 : Vec3) Rζ, pderiv3 j ζ x = 0 := by
        intro x hx
        have hx_ts : x ∉ tsupport ζ := fun hm => hx (hsub_Rζ hm)
        have hopen : IsOpen (tsupport ζ)ᶜ := isOpen_compl_iff.mpr hζ_cpt.isCompact.isClosed
        have hev : ζ =ᶠ[nhds x] 0 := by
          filter_upwards [hopen.mem_nhds hx_ts] with y hy using image_eq_zero_of_notMem_tsupport hy
        simp [pderiv3, hev.fderiv_eq]
      obtain ⟨M_dζ, hM_dζ⟩ :=
        (isCompact_closedBall (0 : Vec3) Rζ).exists_bound_of_continuousOn
          (contDiff_pderiv3 j hζ_cd).continuous.continuousOn
      let C_dζ : ℝ := max M_dζ 0 + 1
      have hCdζ_pos : 0 < C_dζ := by dsimp [C_dζ]; positivity
      have hdζ_bd : ∀ x : Vec3, |pderiv3 j ζ x| ≤ C_dζ := by
        intro x
        by_cases hx : x ∈ Metric.ball (0 : Vec3) Rζ
        · have h := hM_dζ x (Metric.ball_subset_closedBall hx)
          rw [Real.norm_eq_abs] at h
          dsimp [C_dζ]; linarith [le_max_left M_dζ 0]
        · rw [hdζ_zero x hx, abs_zero]; exact le_of_lt hCdζ_pos
      obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
      obtain ⟨hχ_cd, hχ_cpt, hχ_Icc, hχ_one, _, _, _, _, _⟩ := hrad_prop hRζ_pos
      have hχ_int : Integrable (radCutoff3 Rζ) volume :=
        hχ_cd.continuous.integrable_of_hasCompactSupport hχ_cpt
      let V_ball : ℝ := ∫ x : Vec3, radCutoff3 Rζ x
      have hVb_nn : 0 ≤ V_ball := integral_nonneg fun x => (hχ_Icc x).1
      have hφ_int_dζ : Integrable (fun x : Vec3 => φ x r * pderiv3 j ζ x) volume := by
        have hφ6 : Integrable (fun x : Vec3 => (φ x r) ^ 6) volume := by
          have h := (hφ_L6 r).integrable_norm_rpow (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
          refine h.congr (Eventually.of_forall fun x => ?_)
          change ‖φ x r‖ ^ (6 : ℝ≥0∞).toReal = (φ x r) ^ 6
          rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat]
          have habs2 : |φ x r| ^ 2 = (φ x r) ^ 2 := sq_abs _
          calc |φ x r| ^ 6 = (|φ x r| ^ 2) ^ 3 := by ring
            _ = (φ x r) ^ 6 := by rw [habs2]; ring
        refine (((hχ_int.const_mul C_dζ).add (hφ6.const_mul C_dζ))).mono'
          ((hφ_L6 r).aestronglyMeasurable.mul (contDiff_pderiv3 j hζ_cd).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun x => ?_)
        change ‖φ x r * pderiv3 j ζ x‖ ≤ C_dζ * radCutoff3 Rζ x + C_dζ * (φ x r) ^ 6
        by_cases hx : x ∈ Metric.ball (0 : Vec3) Rζ
        · have hx_norm : ‖x‖ ≤ Rζ := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
          rw [hχ_one x hx_norm, mul_one, Real.norm_eq_abs, abs_mul]
          have h6 := abs_le_inv_add_pow5_mul_pow6 (φ x r) zero_lt_one
          simp only [one_div, inv_one, one_pow, one_mul] at h6
          calc |φ x r| * |pderiv3 j ζ x|
              ≤ (1 + (φ x r) ^ 6) * C_dζ :=
                mul_le_mul h6 (hdζ_bd x) (abs_nonneg _) (by positivity)
            _ = C_dζ + C_dζ * (φ x r) ^ 6 := by ring
        · rw [hdζ_zero x hx, mul_zero, norm_zero]
          exact add_nonneg (mul_nonneg (le_of_lt hCdζ_pos) (hχ_Icc x).1)
            (mul_nonneg (le_of_lt hCdζ_pos) (by positivity))
      have hun_int_dζ : ∀ n : ℕ, Integrable (fun x : Vec3 => u n x r * pderiv3 j ζ x) volume :=
        fun n => (((hu_cd n r).continuous.mul (contDiff_pderiv3 j hζ_cd).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) Rζ) fun x hx => by
            have hxb : x ∉ Metric.ball (0 : Vec3) Rζ := fun hm => hx (Metric.ball_subset_closedBall hm)
            change u n x r * pderiv3 j ζ x = 0
            rw [hdζ_zero x hxb, mul_zero]))
      rw [Metric.tendsto_atTop]
      intro ε hε
      let m_scale : ℝ := (C_dζ * (V_ball + 1)) / (ε / 2)
      have hm_pos : 0 < m_scale := by dsimp [m_scale]; positivity
      have hΦ6_tend : Tendsto (fun n : ℕ => ‖Φ_seq n r - Φ_lim r‖ ^ 6) atTop (nhds 0) := by
        simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hΦ_tend r)).pow 6)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hΦ6_tend)
        ((ε / 2) / (C_dζ * m_scale ^ 5)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, ← integral_sub (hun_int_dζ n) hφ_int_dζ]
      have hae_sub6 : ∀ᵐ x : Vec3 ∂volume,
          ((Φ_seq n r - Φ_lim r : Lp ℝ 6 volume) : Vec3 → ℝ) x = u n x r - φ x r := by
        filter_upwards [Lp.coeFn_sub (Φ_seq n r) (Φ_lim r), (hu_mem6 n r).coeFn_toLp]
          with x hx1 hx2
        rw [hx1, Pi.sub_apply]
        dsimp only [Φ_seq, φ]
        rw [hx2]
      have hdiff6_int : Integrable (fun x : Vec3 => (u n x r - φ x r) ^ 6) volume := by
        have h := (Lp.memLp (Φ_seq n r - Φ_lim r)).integrable_norm_rpow
          (by norm_num : (6 : ℝ≥0∞) ≠ 0) (by norm_num)
        refine h.congr ?_
        filter_upwards [hae_sub6] with x hsub_x
        change ‖((Φ_seq n r - Φ_lim r : Lp ℝ 6 volume) : Vec3 → ℝ) x‖ ^ (6 : ℝ≥0∞).toReal =
          (u n x r - φ x r) ^ 6
        rw [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_ofNat, hsub_x]
        have habs2 : |u n x r - φ x r| ^ 2 = (u n x r - φ x r) ^ 2 := sq_abs _
        calc |u n x r - φ x r| ^ 6 = (|u n x r - φ x r| ^ 2) ^ 3 := by ring
          _ = (u n x r - φ x r) ^ 6 := by rw [habs2]; ring
      have hdiff6_eq : (∫ x : Vec3, (u n x r - φ x r) ^ 6) = ‖Φ_seq n r - Φ_lim r‖ ^ 6 := by
        have hid : Φ_seq n r - Φ_lim r =
            (Lp.memLp (Φ_seq n r - Φ_lim r)).toLp ((Φ_seq n r - Φ_lim r : Lp ℝ 6 volume) : Vec3 → ℝ) :=
          (Lp.toLp_coeFn (Φ_seq n r - Φ_lim r) (Lp.memLp (Φ_seq n r - Φ_lim r))).symm
        conv_rhs => rw [hid]
        rw [norm_pow6_toLp_six]
        refine integral_congr_ae ?_
        filter_upwards [hae_sub6] with x hx
        rw [hx]
      have hdom_ball : Integrable
          (fun x : Vec3 =>
            (C_dζ * (1 / m_scale)) * radCutoff3 Rζ x +
            (C_dζ * m_scale ^ 5) * (u n x r - φ x r) ^ 6) volume :=
        (hχ_int.const_mul _).add (hdiff6_int.const_mul _)
      have habs_int_le :
          |∫ x : Vec3, (u n x r * pderiv3 j ζ x - φ x r * pderiv3 j ζ x)| ≤
            (C_dζ * (1 / m_scale)) * V_ball +
            (C_dζ * m_scale ^ 5) * ‖Φ_seq n r - Φ_lim r‖ ^ 6 := by
        calc |∫ x : Vec3, (u n x r * pderiv3 j ζ x - φ x r * pderiv3 j ζ x)|
            ≤ ∫ x : Vec3, |u n x r * pderiv3 j ζ x - φ x r * pderiv3 j ζ x| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (fun x : Vec3 => u n x r * pderiv3 j ζ x - φ x r * pderiv3 j ζ x)
          _ ≤ ∫ x : Vec3,
                ((C_dζ * (1 / m_scale)) * radCutoff3 Rζ x +
                 (C_dζ * m_scale ^ 5) * (u n x r - φ x r) ^ 6) := by
              refine integral_mono ((hun_int_dζ n).sub hφ_int_dζ).norm hdom_ball fun x => ?_
              change |u n x r * pderiv3 j ζ x - φ x r * pderiv3 j ζ x| ≤
                (C_dζ * (1 / m_scale)) * radCutoff3 Rζ x +
                (C_dζ * m_scale ^ 5) * (u n x r - φ x r) ^ 6
              rw [← sub_mul, abs_mul]
              by_cases hx : x ∈ Metric.ball (0 : Vec3) Rζ
              · have hx_norm : ‖x‖ ≤ Rζ :=
                  le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hx)
                rw [hχ_one x hx_norm, mul_one]
                have hy := abs_le_inv_add_pow5_mul_pow6 (u n x r - φ x r) hm_pos
                have hm1 := mul_le_mul hy (hdζ_bd x) (abs_nonneg _) (by positivity)
                linarith
              · rw [hdζ_zero x hx, abs_zero, mul_zero]
                exact add_nonneg (mul_nonneg (by positivity) (hχ_Icc x).1)
                  (mul_nonneg (by positivity) (by positivity))
          _ = _ := by
              rw [integral_add (hχ_int.const_mul _) (hdiff6_int.const_mul _),
                integral_const_mul, integral_const_mul, hdiff6_eq]
      have hterm1 : (C_dζ * (1 / m_scale)) * V_ball < ε / 2 := by
        have heq : (C_dζ * (1 / m_scale)) * (V_ball + 1) = ε / 2 := by
          dsimp [m_scale]; field_simp [ne_of_gt hCdζ_pos, ne_of_gt hε]
        have : (C_dζ * (1 / m_scale)) * V_ball < (C_dζ * (1 / m_scale)) * (V_ball + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        linarith
      have hN_lt := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_lt
      have hterm2 : (C_dζ * m_scale ^ 5) * ‖Φ_seq n r - Φ_lim r‖ ^ 6 < ε / 2 := by
        have := (lt_div_iff₀ (show 0 < C_dζ * m_scale ^ 5 by positivity)).mp hN_lt
        linarith
      linarith
    have hrhs_lim' :
        Tendsto (fun n : ℕ => ∫ x : Vec3, u n x r * pderiv3 j ζ x)
          atTop (nhds (-∫ x : Vec3, g j x r * ζ x)) :=
      hrhs_lim.congr' (Eventually.of_forall fun n => (hstep_n n).symm)
    exact tendsto_nhds_unique hlhs_lim hrhs_lim'
  -- Property 4: Identify `P_A.ofLp r` as `√volForm3 * ∑_i γ^i (g_i + M_i φ)_r`
  let p_lim_raw : Fin 8 → Vec3 → ℝ := fun r x =>
    Real.sqrt (volForm3 g0 x) *
      (∑ i : Fin 3, (cliffGamma3 g0 x i).mulVec
        (g i x + (senWittenConnMat3 g0 k0 x i).mulVec (φ x)) r)
  have hp_lim_expand : ∀ (r : Fin 8) (x : Vec3),
      p_lim_raw r x =
        (∑ i : Fin 3, ∑ s : Fin 8, b_coeff i r s x * g i x s) +
        (∑ i : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
          b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * φ x q)) := by
    intro r x
    dsimp [p_lim_raw, b_coeff]
    have hmv : ∀ (i : Fin 3) (s : Fin 8),
        (senWittenConnMat3 g0 k0 x i).mulVec (φ x) s =
          ∑ q : Fin 8, senWittenConnMat3 g0 k0 x i s q * φ x q := fun _ _ => rfl
    have hgam_mv : ∀ i : Fin 3,
        (cliffGamma3 g0 x i).mulVec (g i x + (senWittenConnMat3 g0 k0 x i).mulVec (φ x)) r =
          ∑ s : Fin 8, cliffGamma3 g0 x i r s *
            (g i x s + ∑ q : Fin 8, senWittenConnMat3 g0 k0 x i s q * φ x q) := by
      intro i; simp [Matrix.mulVec, dotProduct]
    simp only [hgam_mv, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun q _ => by ring
  have hp_lim_mem : ∀ r : Fin 8, MemLp (p_lim_raw r) 2 volume := by
    intro r
    have hfn : p_lim_raw r = fun x : Vec3 =>
        (∑ i : Fin 3, ∑ s : Fin 8, b_coeff i r s x * g i x s) +
        (∑ i : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
          b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * φ x q)) := by
      ext x; exact hp_lim_expand r x
    rw [hfn]
    refine (memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum Finset.univ fun s _ =>
        (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
          (hb_bd i r s) (hg_L2 i s)).1).add ?_
    exact memLp_finsetSum Finset.univ fun i _ =>
      memLp_finsetSum Finset.univ fun s _ =>
        memLp_finsetSum Finset.univ fun q _ =>
          (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
            (hb_bd i r s) (memLp_two_mul_of_memLp_three_six (hLp_M i s q).2 (hφ_L6 q))).1
  have hPA_ae : ∀ r : Fin 8, (P_A.ofLp r : Vec3 → ℝ) =ᵐ[volume] p_lim_raw r := by
    intro r
    have hYr_tend_PA : Tendsto (fun n : ℕ => (Y_seq n).ofLp r) atTop (nhds (P_A.ofLp r)) :=
      ((PiLp.continuous_apply 2 _ r).tendsto P_A).comp hY_tend
    let T1_n : ℕ → Fin 3 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun n i s =>
      (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
        (hb_bd i r s) (Lp.memLp (G_seq n i s))).1.toLp
        (fun x => b_coeff i r s x * (G_seq n i s : Vec3 → ℝ) x)
    let T1_lim : Fin 3 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun i s =>
      (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
        (hb_bd i r s) (Lp.memLp (G_lim i s))).1.toLp
        (fun x => b_coeff i r s x * (G_lim i s : Vec3 → ℝ) x)
    let MΦ_n : ℕ → Fin 3 → Fin 8 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun n i s q =>
      (memLp_two_mul_of_memLp_three_six (hLp_M i s q).2 (Lp.memLp (Φ_seq n q))).toLp
        (fun y => senWittenConnMat3 g0 k0 y i s q * (Φ_seq n q : Vec3 → ℝ) y)
    let MΦ_lim : Fin 3 → Fin 8 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun i s q =>
      (memLp_two_mul_of_memLp_three_six (hLp_M i s q).2 (Lp.memLp (Φ_lim q))).toLp
        (fun y => senWittenConnMat3 g0 k0 y i s q * (Φ_lim q : Vec3 → ℝ) y)
    let T2_n : ℕ → Fin 3 → Fin 8 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun n i s q =>
      (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable (hb_bd i r s)
        (Lp.memLp (MΦ_n n i s q))).1.toLp
        (fun x => b_coeff i r s x * (MΦ_n n i s q : Vec3 → ℝ) x)
    let T2_lim : Fin 3 → Fin 8 → Fin 8 → Lp ℝ 2 (volume : Measure Vec3) := fun i s q =>
      (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable (hb_bd i r s)
        (Lp.memLp (MΦ_lim i s q))).1.toLp
        (fun x => b_coeff i r s x * (MΦ_lim i s q : Vec3 → ℝ) x)
    have hYr_tend_plim :
        Tendsto (fun n : ℕ => (Y_seq n).ofLp r) atTop
          (nhds ((hp_lim_mem r).toLp (p_lim_raw r))) := by
      have hterm1 : ∀ (i : Fin 3) (s : Fin 8),
          Tendsto (fun n => T1_n n i s) atTop (nhds (T1_lim i s)) :=
        fun i s => tendsto_lp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
          (hb_bd i r s) (hG_tend i s)
      have hterm2 : ∀ (i : Fin 3) (s q : Fin 8),
          Tendsto (fun n => T2_n n i s q) atTop (nhds (T2_lim i s q)) :=
        fun i s q => tendsto_lp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
          (hb_bd i r s)
          (tendsto_lp_two_mul_of_memLp_three_tendsto_lp_six (hLp_M i s q).2 (hΦ_tend q))
      have hsum_tend :=
        (tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun s _ => hterm1 i s).add
        (tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun s _ =>
            tendsto_finsetSum Finset.univ fun q _ => hterm2 i s q)
      have hlim_eq :
          (∑ i : Fin 3, ∑ s : Fin 8, T1_lim i s) +
          (∑ i : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8, T2_lim i s q) =
          (hp_lim_mem r).toLp (p_lim_raw r) := by
        rw [Lp.ext_iff]
        have hae1 : ∀ (i : Fin 3) (s : Fin 8),
            (T1_lim i s : Vec3 → ℝ) =ᵐ[volume] fun x => b_coeff i r s x * g i x s :=
          fun i s => (memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
            (hb_bd i r s) (Lp.memLp (G_lim i s))).1.coeFn_toLp
        have hae2 : ∀ (i : Fin 3) (s q : Fin 8),
            (T2_lim i s q : Vec3 → ℝ) =ᵐ[volume]
              fun x => b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * φ x q) := by
          intro i s q
          filter_upwards [(memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
            (hb_bd i r s) (Lp.memLp (MΦ_lim i s q))).1.coeFn_toLp,
            (memLp_two_mul_of_memLp_three_six (hLp_M i s q).2 (Lp.memLp (Φ_lim q))).coeFn_toLp]
            with x hx1 hx2
          dsimp only [T2_lim, MΦ_lim] at hx1 hx2 ⊢
          rw [hx1, hx2]
        have hae1_i : ∀ i : Fin 3,
            ((∑ s : Fin 8, T1_lim i s : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
              fun x => ∑ s : Fin 8, b_coeff i r s x * g i x s := by
          intro i
          filter_upwards [lp_coeFn_finsetSum Finset.univ (fun s => T1_lim i s),
            (eventually_all_finset Finset.univ).mpr fun s _ => hae1 i s] with x hxs hxl
          rw [hxs]; exact Finset.sum_congr rfl fun s hs => hxl s hs
        have hae2_is : ∀ (i : Fin 3) (s : Fin 8),
            ((∑ q : Fin 8, T2_lim i s q : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
              fun x => ∑ q : Fin 8, b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * φ x q) := by
          intro i s
          filter_upwards [lp_coeFn_finsetSum Finset.univ (fun q => T2_lim i s q),
            (eventually_all_finset Finset.univ).mpr fun q _ => hae2 i s q] with x hxq hxl
          rw [hxq]; exact Finset.sum_congr rfl fun q hq => hxl q hq
        have hae2_i : ∀ i : Fin 3,
            ((∑ s : Fin 8, ∑ q : Fin 8, T2_lim i s q : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
              fun x => ∑ s : Fin 8, ∑ q : Fin 8,
                b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * φ x q) := by
          intro i
          filter_upwards [lp_coeFn_finsetSum Finset.univ (fun s => ∑ q : Fin 8, T2_lim i s q),
            (eventually_all_finset Finset.univ).mpr fun s _ => hae2_is i s] with x hxs hxl
          rw [hxs]; exact Finset.sum_congr rfl fun s hs => hxl s hs
        filter_upwards [Lp.coeFn_add (∑ i : Fin 3, ∑ s : Fin 8, T1_lim i s)
          (∑ i : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8, T2_lim i s q),
          lp_coeFn_finsetSum Finset.univ (fun i => ∑ s : Fin 8, T1_lim i s),
          (eventually_all_finset Finset.univ).mpr fun i _ => hae1_i i,
          lp_coeFn_finsetSum Finset.univ (fun i => ∑ s : Fin 8, ∑ q : Fin 8, T2_lim i s q),
          (eventually_all_finset Finset.univ).mpr fun i _ => hae2_i i,
          (hp_lim_mem r).coeFn_toLp] with x hx_add hx1 hx1i hx2 hx2i hxp
        rw [hx_add, Pi.add_apply, hx1, hx2, hxp, hp_lim_expand r x]
        congr 1
        · exact Finset.sum_congr rfl fun i hi => hx1i i hi
        · exact Finset.sum_congr rfl fun i hi => hx2i i hi
      rw [hlim_eq] at hsum_tend
      refine hsum_tend.congr' (Eventually.of_forall fun n => ?_)
      rw [Lp.ext_iff]
      have hae1 : ∀ (i : Fin 3) (s : Fin 8),
          (T1_n n i s : Vec3 → ℝ) =ᵐ[volume]
            fun x => b_coeff i r s x * pderiv3 i (fun y => u n y s) x := by
        intro i s
        filter_upwards [(memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
          (hb_bd i r s) (Lp.memLp (G_seq n i s))).1.coeFn_toLp,
          (hgrad_mem n i s).coeFn_toLp] with x hx1 hx2
        dsimp only [T1_n, G_seq] at hx1 ⊢
        rw [hx1, hx2]
      have hae2 : ∀ (i : Fin 3) (s q : Fin 8),
          (T2_n n i s q : Vec3 → ℝ) =ᵐ[volume]
            fun x => b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * u n x q) := by
        intro i s q
        filter_upwards [(memLp_two_bdd_mul3 hBgam_nn (hb_cont i r s).aestronglyMeasurable
          (hb_bd i r s) (Lp.memLp (MΦ_n n i s q))).1.coeFn_toLp,
          (memLp_two_mul_of_memLp_three_six (hLp_M i s q).2 (Lp.memLp (Φ_seq n q))).coeFn_toLp,
          (hu_mem6 n q).coeFn_toLp] with x hx1 hx2 hx3
        dsimp only [T2_n, MΦ_n, Φ_seq] at hx1 hx2 ⊢
        rw [hx1, hx2, hx3]
      have hae1_i : ∀ i : Fin 3,
          ((∑ s : Fin 8, T1_n n i s : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
            fun x => ∑ s : Fin 8, b_coeff i r s x * pderiv3 i (fun y => u n y s) x := by
        intro i
        filter_upwards [lp_coeFn_finsetSum Finset.univ (fun s => T1_n n i s),
          (eventually_all_finset Finset.univ).mpr fun s _ => hae1 i s] with x hxs hxl
        rw [hxs]; exact Finset.sum_congr rfl fun s hs => hxl s hs
      have hae2_is : ∀ (i : Fin 3) (s : Fin 8),
          ((∑ q : Fin 8, T2_n n i s q : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
            fun x => ∑ q : Fin 8, b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * u n x q) := by
        intro i s
        filter_upwards [lp_coeFn_finsetSum Finset.univ (fun q => T2_n n i s q),
          (eventually_all_finset Finset.univ).mpr fun q _ => hae2 i s q] with x hxq hxl
        rw [hxq]; exact Finset.sum_congr rfl fun q hq => hxl q hq
      have hae2_i : ∀ i : Fin 3,
          ((∑ s : Fin 8, ∑ q : Fin 8, T2_n n i s q : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
            fun x => ∑ s : Fin 8, ∑ q : Fin 8,
              b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * u n x q) := by
        intro i
        filter_upwards [lp_coeFn_finsetSum Finset.univ (fun s => ∑ q : Fin 8, T2_n n i s q),
          (eventually_all_finset Finset.univ).mpr fun s _ => hae2_is i s] with x hxs hxl
        rw [hxs]; exact Finset.sum_congr rfl fun s hs => hxl s hs
      filter_upwards [Lp.coeFn_add (∑ i : Fin 3, ∑ s : Fin 8, T1_n n i s)
        (∑ i : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8, T2_n n i s q),
        lp_coeFn_finsetSum Finset.univ (fun i => ∑ s : Fin 8, T1_n n i s),
        (eventually_all_finset Finset.univ).mpr fun i _ => hae1_i i,
        lp_coeFn_finsetSum Finset.univ (fun i => ∑ s : Fin 8, ∑ q : Fin 8, T2_n n i s q),
        (eventually_all_finset Finset.univ).mpr fun i _ => hae2_i i,
        hu_Yae n r] with x hx_add hx1 hx1i hx2 hx2i hxY
      rw [hx_add, Pi.add_apply, hx1, hx2, hxY]
      have hs1 : (∑ i : Fin 3, ((∑ s : Fin 8, T1_n n i s : Lp ℝ 2 volume) : Vec3 → ℝ) x) =
          ∑ i : Fin 3, ∑ s : Fin 8, b_coeff i r s x * pderiv3 i (fun y => u n y s) x :=
        Finset.sum_congr rfl fun i hi => hx1i i hi
      have hs2 : (∑ i : Fin 3, ((∑ s : Fin 8, ∑ q : Fin 8, T2_n n i s q : Lp ℝ 2 volume) : Vec3 → ℝ) x) =
          ∑ i : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
            b_coeff i r s x * (senWittenConnMat3 g0 k0 x i s q * u n x q) :=
        Finset.sum_congr rfl fun i hi => hx2i i hi
      rw [hs1, hs2]
      have hmv : ∀ (i : Fin 3) (s : Fin 8),
          (senWittenConnMat3 g0 k0 x i).mulVec (u n x) s =
            ∑ q : Fin 8, senWittenConnMat3 g0 k0 x i s q * u n x q := fun _ _ => rfl
      have hgam_mv : ∀ i : Fin 3,
          (cliffGamma3 g0 x i).mulVec (senWittenCov3 g0 k0 (u n) x i) r =
            ∑ s : Fin 8, cliffGamma3 g0 x i r s *
              (pderiv3 i (fun y => u n y s) x +
               ∑ q : Fin 8, senWittenConnMat3 g0 k0 x i s q * u n x q) := by
        intro i; simp [senWittenCov3, pderivSpinor3, Matrix.mulVec, dotProduct]
      dsimp [b_coeff, senWittenDirac3]
      simp only [Finset.sum_apply, hgam_mv, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ =>
          Finset.sum_congr rfl fun q _ => by ring
    have heq_lp : P_A.ofLp r = (hp_lim_mem r).toLp (p_lim_raw r) :=
      tendsto_nhds_unique hYr_tend_PA hYr_tend_plim
    rw [heq_lp]
    exact (hp_lim_mem r).coeFn_toLp
  let wA : SpinorField3 := fun x =>
    ∑ i : Fin 3,
      (cliffGamma3 g0 x i).mulVec
        (g i x + (senWittenConnMat3 g0 k0 x i).mulVec (eA + φ x))
  have hwA_eq_sum : ∀ (r : Fin 8) (x : Vec3),
      Real.sqrt (volForm3 g0 x) * wA x r = fA_raw r x + p_lim_raw r x := by
    intro r x
    dsimp [wA, fA_raw, p_lim_raw]
    simp only [Finset.sum_apply, Matrix.mulVec_add, Pi.add_apply, Finset.sum_add_distrib]
    ring
  have hwA_FPA_ae : ∀ r : Fin 8,
      (((F_A + P_A).ofLp r : Lp ℝ 2 volume) : Vec3 → ℝ) =ᵐ[volume]
        fun x => Real.sqrt (volForm3 g0 x) * wA x r := by
    intro r
    filter_upwards [Lp.coeFn_add (F_A.ofLp r) (P_A.ofLp r),
      (hfA_mem r).coeFn_toLp, hPA_ae r] with x hx hf hp
    have hFA_r : F_A.ofLp r = (hfA_mem r).toLp (fA_raw r) := rfl
    change ((F_A.ofLp r + P_A.ofLp r : Lp ℝ 2 volume) : Vec3 → ℝ) x = _
    rw [hx, Pi.add_apply, hFA_r, hf, hp, hwA_eq_sum r x]
  have hwA_L2 : ∀ r : Fin 8, MemLp (fun x : Vec3 => wA x r) 2 volume := by
    intro r
    have hinv_cont : Continuous (fun x : Vec3 => (Real.sqrt (volForm3 g0 x))⁻¹) :=
      hsqrt_vol_cont.inv₀ fun x => ne_of_gt (Real.sqrt_pos.mpr
        (lt_of_lt_of_le hcvol_pos (hvol_bds x).1))
    have hinv_bd : ∀ x : Vec3, |(Real.sqrt (volForm3 g0 x))⁻¹| ≤ (Real.sqrt c_vol)⁻¹ := by
      intro x
      rw [abs_of_nonneg (by positivity)]
      exact inv_anti₀ (Real.sqrt_pos.mpr hcvol_pos) (Real.sqrt_le_sqrt (hvol_bds x).1)
    have hprod := (memLp_two_bdd_mul3 (by positivity) hinv_cont.aestronglyMeasurable
      hinv_bd ((hfA_mem r).add (hp_lim_mem r))).1
    refine hprod.ae_eq ?_
    refine Eventually.of_forall fun x => ?_
    change (Real.sqrt (volForm3 g0 x))⁻¹ * (fA_raw r x + p_lim_raw r x) = wA x r
    rw [← hwA_eq_sum r x]
    have hne : Real.sqrt (volForm3 g0 x) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (lt_of_lt_of_le hcvol_pos (hvol_bds x).1))
    field_simp [hne]
  have hwA_weak : IsWeakSenWittenDiracZero3 g0 k0 wA := by
    refine ⟨fun r => ?_, fun R r _ => (hwA_L2 r).integrable_sq.integrableOn,
      fun ψ hψ_cd hψ_cpt => ?_⟩
    · rw [locallyIntegrable_iff]
      intro K hK
      obtain ⟨R_K, hK_sub⟩ := hK.isBounded.subset_ball (0 : Vec3)
      have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) (max R_K 1))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hi_ball : IntegrableOn (fun x : Vec3 => wA x r)
          (Metric.ball (0 : Vec3) (max R_K 1)) volume :=
        ((hwA_L2 r).restrict (Metric.ball (0 : Vec3) (max R_K 1))).integrable one_le_two
      exact hi_ball.mono_set (Set.Subset.trans hK_sub (Metric.ball_subset_ball (le_max_left _ _)))
    · let Y_ψ : SpinorL2Space3 :=
        (WithLp.equiv 2 _).symm fun r =>
          (hDirac_memLp hψ_cd hψ_cpt r).toLp
            (fun x => Real.sqrt (volForm3 g0 x) * senWittenDirac3 g0 k0 ψ x r)
      have hYψ_mem : Y_ψ ∈ V0 :=
        ⟨ψ, hψ_cd, hψ_cpt, fun r => (hDirac_memLp hψ_cd hψ_cpt r).coeFn_toLp⟩
      have h0 := horth Y_ψ hYψ_mem
      rw [PiLp.inner_apply] at h0
      have hr_int_eq : ∀ r : Fin 8,
          inner ℝ (Y_ψ.ofLp r) ((F_A + P_A).ofLp r) =
            ∫ x : Vec3, volForm3 g0 x * (wA x r * senWittenDirac3 g0 k0 ψ x r) := by
        intro r
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(hDirac_memLp hψ_cd hψ_cpt r).coeFn_toLp, hwA_FPA_ae r]
          with x hx1 hx2
        have hYψ_r : Y_ψ.ofLp r =
            (hDirac_memLp hψ_cd hψ_cpt r).toLp
              (fun y => Real.sqrt (volForm3 g0 y) * senWittenDirac3 g0 k0 ψ y r) := rfl
        change inner ℝ ((Y_ψ.ofLp r : Vec3 → ℝ) x) (((F_A + P_A).ofLp r : Vec3 → ℝ) x) = _
        rw [hYψ_r, hx1, hx2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
        simp only [RCLike.re_to_real]
        have hsq : Real.sqrt (volForm3 g0 x) * Real.sqrt (volForm3 g0 x) = volForm3 g0 x :=
          Real.mul_self_sqrt (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)
        linear_combination (wA x r * senWittenDirac3 g0 k0 ψ x r) * hsq
      have hr_integrable : ∀ r : Fin 8,
          Integrable (fun x : Vec3 =>
            volForm3 g0 x * (wA x r * senWittenDirac3 g0 k0 ψ x r)) volume := by
        intro r
        have hi := (hDirac_memLp hψ_cd hψ_cpt r).integrable_mul
          ((hfA_mem r).add (hp_lim_mem r))
        refine hi.congr (Eventually.of_forall fun x => ?_)
        simp only [Pi.mul_apply, Pi.add_apply]
        rw [← hwA_eq_sum r x]
        have hsq : Real.sqrt (volForm3 g0 x) * Real.sqrt (volForm3 g0 x) = volForm3 g0 x :=
          Real.mul_self_sqrt (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)
        linear_combination (wA x r * senWittenDirac3 g0 k0 ψ x r) * hsq
      simp_rw [hr_int_eq] at h0
      rw [← integral_finsetSum Finset.univ (fun r _ => hr_integrable r)] at h0
      rw [← h0]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [dotProduct]
      rw [Finset.mul_sum]
  have hwA_zero := weakSenWittenDiracZero_eq_zero_ae hg_smooth hk_smooth hvac hh_c0
    hdh_L2 hdh_L3 hk_L2 hk_L3 hwA_weak (Or.inl hwA_L2)
  refine ⟨φ, g, hφ_L6, hg_L2, hweak_deriv, ?_⟩
  have hall : ∀ᵐ x : Vec3 ∂volume, ∀ r ∈ (Finset.univ : Finset (Fin 8)), wA x r = 0 :=
    (eventually_all_finset Finset.univ).mpr fun r _ => hwA_zero r
  filter_upwards [hall] with x hx
  ext r
  exact hx r (Finset.mem_univ r)

/-! ### 5A. Borderline-`L²` ADM flux vanishing and cutoff Nester–Witten a.e. parallel identity -/

private lemma lipschitz_prod_bound3 {δ : Vec3 → ℝ} (hδ_nn : ∀ x, 0 ≤ δ x)
    {u v : Vec3 → ℝ} {u0 v0 Bu Bv Cu Cv : ℝ}
    (_hBu : 0 ≤ Bu) (_hBv : 0 ≤ Bv) (hCu : 0 ≤ Cu) (_hCv : 0 ≤ Cv)
    (hu_bd : ∀ x, |u x| ≤ Bu) (hv_bd : ∀ x, |v x| ≤ Bv)
    (hu_lip : ∀ x, |u x - u0| ≤ Cu * δ x) (hv_lip : ∀ x, |v x - v0| ≤ Cv * δ x) :
    (∀ x, |u x * v x| ≤ Bu * Bv) ∧
    (∀ x, |u x * v x - u0 * v0| ≤ (Cu * Bv + |u0| * Cv) * δ x) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [abs_mul]; exact mul_le_mul (hu_bd x) (hv_bd x) (abs_nonneg _) _hBu
  · have hsplit : u x * v x - u0 * v0 = (u x - u0) * v x + u0 * (v x - v0) := by ring
    rw [hsplit]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul]
    have h1 : |u x - u0| * |v x| ≤ (Cu * δ x) * Bv :=
      mul_le_mul (hu_lip x) (hv_bd x) (abs_nonneg _) (mul_nonneg hCu (hδ_nn x))
    have h2 : |u0| * |v x - v0| ≤ |u0| * (Cv * δ x) :=
      mul_le_mul_of_nonneg_left (hv_lip x) (abs_nonneg _)
    linarith

private lemma tendsto_cutoff_pderiv_mul_coeff_deriv_zero
    {g0 : Sym2Field3}
    (hh_L2 : ∀ p q : Fin 3, MemLp (fun x : Vec3 => g0 x p q - euclidMetric3 x p q) 2 volume)
    (i k : Fin 3)
    {Φ f : Vec3 → ℝ}
    (hΦ_cont : Continuous Φ)
    (hΦ_lip : ∃ (Φ_inf C_Φ : ℝ), 0 ≤ C_Φ ∧
      ∀ x : Vec3, |Φ x - Φ_inf| ≤ C_Φ * ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|)
    (hf_cd : ContDiff ℝ 1 f)
    (hf_L2 : MemLp f 2 volume)
    (hdf_L2 : MemLp (pderiv3 k f) 2 volume) :
    Tendsto
      (fun n : ℕ =>
        ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * (Φ x * pderiv3 k f x))
      atTop (nhds 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨Φ_inf, C_Φ, hCΦ_nn, hΦ_bd⟩ := hΦ_lip
  obtain ⟨C1, C2, hC1_pos, hC2_pos, hrad_prop⟩ := radCutoff3_properties
  have hη := isLittlewoodPaleyCutoff3_standard
  have hη_cpt : HasCompactSupport standardLPCutoff3 :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) 2) fun y hy => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact hη.eq_zero_of_two_le y (le_of_lt hy)
  have hη_int : Integrable standardLPCutoff3 volume :=
    hη.contDiff.continuous.integrable_of_hasCompactSupport hη_cpt
  let I0 : ℝ := ∫ y : Vec3, standardLPCutoff3 y
  have hI0_nn : 0 ≤ I0 := integral_nonneg fun y => (hη.mem_Icc y).1
  -- Term 2 (`(Φ - Φ_inf) * ∂_k f ∈ L¹(ℝ³)`) tends to `0` at rate `O((n + 1)⁻¹)`
  have hQ_int : Integrable (fun x : Vec3 => (Φ x - Φ_inf) * pderiv3 k f x) volume := by
    have hdom : Integrable (fun x : Vec3 =>
        C_Φ * ∑ p : Fin 3, ∑ q : Fin 3,
          |g0 x p q - euclidMetric3 x p q| * |pderiv3 k f x|) volume :=
      (integrable_finsetSum Finset.univ fun p _ =>
        integrable_finsetSum Finset.univ fun q _ =>
          ((hh_L2 p q).norm.integrable_mul hdf_L2.norm)).const_mul C_Φ
    refine hdom.mono'
      ((hΦ_cont.sub continuous_const).aestronglyMeasurable.mul hdf_L2.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |Φ x - Φ_inf| * |pderiv3 k f x|
        ≤ (C_Φ * ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|) * |pderiv3 k f x| :=
          mul_le_mul_of_nonneg_right (hΦ_bd x) (abs_nonneg _)
      _ = C_Φ * ∑ p : Fin 3, ∑ q : Fin 3,
            (|g0 x p q - euclidMetric3 x p q| * |pderiv3 k f x|) := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
  let IQ : ℝ := ∫ x : Vec3, |(Φ x - Φ_inf) * pderiv3 k f x|
  have hIQ_nn : 0 ≤ IQ := integral_nonneg fun _ => abs_nonneg _
  have hterm2 : Tendsto
      (fun n : ℕ =>
        ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * ((Φ x - Φ_inf) * pderiv3 k f x))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((C1 * (IQ + 1)) / ε)
    refine ⟨N, fun n hn => ?_⟩
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    obtain ⟨hχ_cd, hχ_cpt, _, _, _, hd1_zero, hd1_bd, _, _⟩ := hrad_prop hR_pos
    rw [Real.dist_eq, sub_zero]
    have hprod_int : Integrable
        (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x)) volume := by
      refine (hQ_int.norm.const_mul (C1 / R)).mono'
        ((contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous.aestronglyMeasurable.mul
          hQ_int.aestronglyMeasurable)
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hd1_bd i x) (abs_nonneg _)
    have habs_le :
        |∫ x : Vec3, pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x)| ≤
          (C1 / R) * IQ := by
      calc |∫ x : Vec3, pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x)|
          ≤ ∫ x : Vec3, |pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x))
        _ ≤ ∫ x : Vec3, (C1 / R) * |(Φ x - Φ_inf) * pderiv3 k f x| := by
            refine integral_mono hprod_int.norm (hQ_int.norm.const_mul (C1 / R)) fun x => ?_
            dsimp only [Real.norm_eq_abs]
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hd1_bd i x) (abs_nonneg _)
        _ = (C1 / R) * IQ := integral_const_mul _ _
    have hlt : (C1 / R) * IQ < ε := by
      have hR_gt : (C1 * (IQ + 1)) / ε < R := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [R]; linarith
      have h1 := (div_lt_iff₀ hε).mp hR_gt
      rw [div_mul_eq_mul_div, div_lt_iff₀ hR_pos]
      nlinarith
    exact lt_of_le_of_lt habs_le hlt
  -- Term 1 (`Φ_inf * ∫ ∂_i χ_R * ∂_k f = -Φ_inf * ∫ f * ∂_k ∂_i χ_R`) tends to `0` at rate `O((n + 1)^{-1/2})`
  have hterm1 : Tendsto
      (fun n : ℕ =>
        Φ_inf * ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * pderiv3 k f x)
      atTop (nhds 0) := by
    suffices hraw : Tendsto
        (fun n : ℕ => ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * pderiv3 k f x)
        atTop (nhds 0) by
      simpa using hraw.const_mul Φ_inf
    let If2 : ℝ := ∫ x : Vec3, (f x) ^ 2
    have hIf2_nn : 0 ≤ If2 := integral_nonneg fun _ => sq_nonneg _
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((8 * C2 ^ 2 * (I0 + 1) * (If2 + 1)) / ε ^ 2)
    refine ⟨N, fun n hn => ?_⟩
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, hd2_zero, hd2_bd⟩ := hrad_prop hR_pos
    obtain ⟨hχ2_cd, hχ2_cpt, hχ2_Icc, hχ2_one, _, _, _, _, _⟩ :=
      hrad_prop (show 0 < 2 * R by positivity)
    have hd1_cd : ContDiff ℝ 1 (pderiv3 i (radCutoff3 R)) :=
      contDiff_pderiv3 i (hχ_cd.of_le (by norm_num))
    have hd1_cpt : HasCompactSupport (pderiv3 i (radCutoff3 R)) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hd1_zero i x (Or.inr hx)
    have hibp : (∫ x : Vec3, pderiv3 i (radCutoff3 R) x * pderiv3 k f x) =
        -∫ x : Vec3, f x * pderiv3 k (pderiv3 i (radCutoff3 R)) x := by
      have h := integral_c1_mul_pderiv3_cpt k hf_cd hd1_cd hd1_cpt
      have hcomm : (∫ x : Vec3, pderiv3 k f x * pderiv3 i (radCutoff3 R) x) =
          ∫ x : Vec3, pderiv3 i (radCutoff3 R) x * pderiv3 k f x :=
        integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
      linarith
    rw [Real.dist_eq, sub_zero, hibp, abs_neg]
    let Kn : Vec3 → ℝ := pderiv3 k (pderiv3 i (radCutoff3 R))
    have hKn_cont : Continuous Kn :=
      (contDiff_pderiv3 (n := 0) k (contDiff_pderiv3 (n := 1) i (hχ_cd.of_le (by norm_num)))).continuous
    have hKn_cpt : HasCompactSupport Kn :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hd2_zero k i x (Or.inr hx)
    have hKn2_int : Integrable (fun x : Vec3 => (Kn x) ^ 2) volume :=
      (hKn_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hKn_cpt.isCompact fun x hx => by
          change (Kn x) ^ 2 = 0
          rw [image_eq_zero_of_notMem_tsupport hx]; ring)
    have hfKn_int : Integrable (fun x : Vec3 => f x * Kn x) volume :=
      hf_L2.integrable_mul (hKn_cont.memLp_of_hasCompactSupport (p := 2) hKn_cpt)
    have hcs := sq_integral_le_of_integrable_sq hf_L2.integrable_sq hKn2_int hfKn_int
    have hχ2_int_eq : (∫ x : Vec3, radCutoff3 (2 * R) x) = 8 * R ^ 3 * I0 := by
      have hfin3 : Module.finrank ℝ Vec3 = 3 := by simp [Vec3]
      have hcomp := Measure.integral_comp_smul_of_nonneg (volume : Measure Vec3)
        standardLPCutoff3 ((2 * R)⁻¹) (hR := by positivity)
      change (∫ x : Vec3, radCutoff3 (2 * R) x) =
        (((2 * R)⁻¹) ^ Module.finrank ℝ Vec3)⁻¹ • I0 at hcomp
      rw [hcomp, hfin3, smul_eq_mul, inv_pow, inv_inv]
      ring
    have hKn2_le : (∫ x : Vec3, (Kn x) ^ 2) ≤ (C2 / R ^ 2) ^ 2 * (8 * R ^ 3 * I0) := by
      rw [← hχ2_int_eq, ← integral_const_mul]
      refine integral_mono hKn2_int
        ((hχ2_cd.continuous.integrable_of_hasCompactSupport hχ2_cpt).const_mul _) fun x => ?_
      dsimp only
      by_cases hx : ‖x‖ ≤ 2 * R
      · rw [hχ2_one x hx, mul_one, ← sq_abs (Kn x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hd2_bd k i x) 2
      · rw [not_le] at hx
        have h0 : Kn x = 0 := hd2_zero k i x (Or.inr hx)
        rw [h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (sq_nonneg _) (hχ2_Icc x).1
    have hsq_le : (∫ x : Vec3, f x * Kn x) ^ 2 ≤ (8 * C2 ^ 2 * I0 * If2) / R := by
      have h1 := le_trans hcs (mul_le_mul_of_nonneg_left hKn2_le hIf2_nn)
      have halg : If2 * ((C2 / R ^ 2) ^ 2 * (8 * R ^ 3 * I0)) = (8 * C2 ^ 2 * I0 * If2) / R := by
        field_simp [ne_of_gt hR_pos]
      rwa [halg] at h1
    have hsq_lt : (∫ x : Vec3, f x * Kn x) ^ 2 < ε ^ 2 := by
      have hR_gt : (8 * C2 ^ 2 * (I0 + 1) * (If2 + 1)) / ε ^ 2 < R := by
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        dsimp [R]; linarith
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hR_gt
      have h2 : (8 * C2 ^ 2 * I0 * If2) / R < ε ^ 2 := by
        rw [div_lt_iff₀ hR_pos]
        have hle_prod : I0 * If2 ≤ (I0 + 1) * (If2 + 1) := by nlinarith
        have hle8 : 8 * C2 ^ 2 * I0 * If2 ≤ 8 * C2 ^ 2 * (I0 + 1) * (If2 + 1) := by
          nlinarith [sq_nonneg C2]
        by_cases hC2_z : 8 * C2 ^ 2 * (I0 + 1) * (If2 + 1) = 0
        · nlinarith [sq_pos_of_pos hC2_pos, hI0_nn, hIf2_nn]
        · linarith
      exact lt_of_le_of_lt hsq_le h2
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs, ← Real.sqrt_sq (le_of_lt hε)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  -- Combine `hterm1` and `hterm2`
  have hsum := hterm1.add hterm2
  rw [add_zero] at hsum
  refine hsum.congr' (Eventually.of_forall fun n => ?_)
  let R : ℝ := (n : ℝ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨hχ_cd, _, _, _, _, hd1_zero, hd1_bd, _, _⟩ := hrad_prop hR_pos
  have hd1_cd : ContDiff ℝ 1 (pderiv3 i (radCutoff3 R)) :=
    contDiff_pderiv3 i (hχ_cd.of_le (by norm_num))
  have hd1_cpt : HasCompactSupport (pderiv3 i (radCutoff3 R)) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hd1_zero i x (Or.inr hx)
  have hi1 : Integrable (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * pderiv3 k f x) volume :=
    (hd1_cd.continuous.memLp_of_hasCompactSupport (p := 2) hd1_cpt).integrable_mul hdf_L2
  have hi2 : Integrable
      (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x)) volume := by
    refine (hQ_int.norm.const_mul (C1 / R)).mono'
      (hd1_cd.continuous.aestronglyMeasurable.mul hQ_int.aestronglyMeasurable)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hd1_bd i x) (abs_nonneg _)
  dsimp only
  change (Φ_inf * ∫ x : Vec3, pderiv3 i (radCutoff3 R) x * pderiv3 k f x) +
    (∫ x : Vec3, pderiv3 i (radCutoff3 R) x * ((Φ x - Φ_inf) * pderiv3 k f x)) =
    ∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (Φ x * pderiv3 k f x)
  rw [← integral_const_mul, ← integral_add (hi1.const_mul Φ_inf) hi2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; ring

private lemma constant_spinor_nester_eq_spinConn3
    (g0 k0 : Sym2Field3) (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (A : Fin 8) (x : Vec3) (i j : Fin 3) :
    dotProduct (Pi.single A (1 : ℝ) : Spinor8)
      ((nesterBiv3 g0 x i j).mulVec
        ((senWittenConnMat3 g0 k0 x j).mulVec (Pi.single A (1 : ℝ)))) =
      (1 / 2 : ℝ) * ∑ a : Fin 3, ∑ b : Fin 3,
        choleskyE g0 x a i * choleskyE g0 x b j * spinConn3 g0 x j a b := by
  let eA : Spinor8 := Pi.single A (1 : ℝ)
  have heA_norm : dotProduct eA eA = 1 := by
    simp [eA, dotProduct, Pi.single_apply]
  obtain ⟨_, hω_anti, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  unfold senWittenConnMat3
  rw [Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add]
  have hboost0 :
      dotProduct eA ((nesterBiv3 g0 x i j).mulVec ((extrinsicConnMat3 g0 k0 x j).mulVec eA)) = 0 := by
    unfold nesterBiv3
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    unfold extrinsicConnMat3
    simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sum,
      dotProduct_smul, dotProduct_sum, smul_eq_mul]
    suffices h0 : ∑ c : Fin 3, (∑ l : Fin 3, k0 x j l * choleskyE g0 x c l) *
        dotProduct eA ((cliffBiv a b).mulVec ((cliffBoost c).mulVec eA)) = 0 by
      rw [h0, mul_zero, mul_zero]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hmul : (cliffBiv a b).mulVec ((cliffBoost c).mulVec eA) =
        (cliffBiv a b * cliffBoost c).mulVec eA :=
      Matrix.mulVec_mulVec eA (cliffBiv a b) (cliffBoost c)
    rw [hmul, nester_momentum_quad a b c eA,
      dotProduct_basis_cliffBoost_self b A, dotProduct_basis_cliffBoost_self a A]
    ring
  rw [hboost0, add_zero]
  unfold nesterBiv3
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold spinConnMat3
  simp only [Matrix.smul_mulVec, Matrix.sum_mulVec, Matrix.mulVec_smul, Matrix.mulVec_sum,
    dotProduct_smul, dotProduct_sum, smul_eq_mul]
  have hab_eval :
      (∑ c : Fin 3, ∑ d : Fin 3,
        spinConn3 g0 x j c d * dotProduct eA ((cliffBiv a b).mulVec ((cliffBiv c d).mulVec eA))) =
      -2 * spinConn3 g0 x j a b := by
    have hcd : ∀ c d : Fin 3,
        spinConn3 g0 x j c d * dotProduct eA ((cliffBiv a b).mulVec ((cliffBiv c d).mulVec eA)) =
          -(if a = c ∧ b = d then spinConn3 g0 x j c d else 0) +
           (if a = d ∧ b = c then spinConn3 g0 x j c d else 0) := by
      intro c d
      have hmul : (cliffBiv a b).mulVec ((cliffBiv c d).mulVec eA) =
          (cliffBiv a b * cliffBiv c d).mulVec eA :=
        Matrix.mulVec_mulVec eA (cliffBiv a b) (cliffBiv c d)
      rw [hmul, nester_spatial_quad a b c d eA, heA_norm, mul_one]
      split_ifs <;> ring
    simp_rw [hcd, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hs1 : (∑ c : Fin 3, ∑ d : Fin 3,
        if a = c ∧ b = d then spinConn3 g0 x j c d else 0) = spinConn3 g0 x j a b := by
      simp [ite_and]
    have hs2 : (∑ c : Fin 3, ∑ d : Fin 3,
        if a = d ∧ b = c then spinConn3 g0 x j c d else 0) = spinConn3 g0 x j b a := by
      rw [Finset.sum_comm]
      simp [ite_and]
    rw [hs1, hs2, hω_anti x j b a]
    ring
  rw [hab_eval]
  ring

private lemma constant_spinor_adm_flux_tendsto_zero
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hpos : IsRiemannianMetric3 g0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (A : Fin 8) :
    Tendsto
      (fun n : ℕ =>
        ∫ x : Vec3, volForm3 g0 x * ∑ i : Fin 3,
          pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
            ∑ j : Fin 3,
              dotProduct (Pi.single A (1 : ℝ) : Spinor8)
                ((nesterBiv3 g0 x i j).mulVec
                  ((senWittenConnMat3 g0 k0 x j).mulVec (Pi.single A (1 : ℝ)))))
      atTop (nhds 0) := by
  obtain ⟨hc_F, hc_E, hc_vol, hc_inv, _⟩ := contDiff_cholesky_all hg_smooth hpos
  obtain ⟨_, B, C_lip, _, hB1, hClip_pos, hvol_bds, hFEB_bds, hvol_lip, hFEB_lip⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous) hpos hh_c0
  obtain ⟨_, hdFE_bds, _⟩ := cholesky_pderiv3_identities_and_bounds hg_smooth hpos
  have hB_nn : 0 ≤ B := le_trans zero_le_one hB1
  have hClip_nn : 0 ≤ C_lip := le_of_lt hClip_pos
  let δg : Vec3 → ℝ := fun x => ∑ p : Fin 3, ∑ q : Fin 3, |g0 x p q - euclidMetric3 x p q|
  have hδg_nn : ∀ x : Vec3, 0 ≤ δg x :=
    fun x => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hδg_L2 : MemLp δg 2 volume :=
    memLp_finsetSum Finset.univ fun p _ =>
      memLp_finsetSum Finset.univ fun q _ => (hh_L2 p q).norm
  -- Helper: any finite product of `{volForm3, choleskyE, choleskyF, g0⁻¹}` is Lipschitz in `δg`
  have hlip4 : ∀ (a b i j k : Fin 3),
      ∃ (Φ_inf C_Φ : ℝ), 0 ≤ C_Φ ∧
        ∀ x : Vec3,
          |volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a - Φ_inf| ≤
            C_Φ * δg x := by
    intro a b i j k
    have hp1 := lipschitz_prod_bound3 hδg_nn hB_nn hB_nn hClip_nn hClip_nn
      (fun x => by rw [abs_of_nonneg (le_trans (by positivity) (hvol_bds x).1)]; exact (hvol_bds x).2)
      (fun x => (hFEB_bds x i a).2.1)
      hvol_lip (fun x => (hFEB_lip x i a).2.1)
    have hp2 := lipschitz_prod_bound3 hδg_nn (mul_nonneg hB_nn hB_nn) hB_nn
      (by positivity) hClip_nn hp1.1 (fun x => (hFEB_bds x j b).2.1)
      hp1.2 (fun x => (hFEB_lip x j b).2.1)
    have hp3 := lipschitz_prod_bound3 hδg_nn (by positivity) hB_nn
      (by positivity) hClip_nn hp2.1 (fun x => (hFEB_bds x k a).1)
      hp2.2 (fun x => (hFEB_lip x k a).1)
    exact ⟨_, _, by positivity, hp3.2⟩
  have hlip6 : ∀ (a b i j k m σ : Fin 3),
      ∃ (Φ_inf C_Φ : ℝ), 0 ≤ C_Φ ∧
        ∀ x : Vec3,
          |volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a *
              choleskyE g0 x b m * (g0 x)⁻¹ k σ - Φ_inf| ≤ C_Φ * δg x := by
    intro a b i j k m σ
    obtain ⟨Φ4, C4, hC4_nn, h4⟩ := hlip4 a b i j k
    have hbd4 : ∀ x : Vec3,
        |volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a| ≤ B ^ 4 := by
      intro x
      rw [abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (le_trans (by positivity) (hvol_bds x).1)]
      have h1 : volForm3 g0 x * |choleskyE g0 x a i| ≤ B * B :=
        mul_le_mul (hvol_bds x).2 (hFEB_bds x i a).2.1 (abs_nonneg _) hB_nn
      have h2 : volForm3 g0 x * |choleskyE g0 x a i| * |choleskyE g0 x b j| ≤ B * B * B :=
        mul_le_mul h1 (hFEB_bds x j b).2.1 (abs_nonneg _) (by positivity)
      calc volForm3 g0 x * |choleskyE g0 x a i| * |choleskyE g0 x b j| * |choleskyF g0 x k a|
          ≤ (B * B * B) * B :=
            mul_le_mul h2 (hFEB_bds x k a).1 (abs_nonneg _) (by positivity)
        _ = B ^ 4 := by ring
    have hp5 := lipschitz_prod_bound3 hδg_nn (by positivity) hB_nn hC4_nn hClip_nn
      hbd4 (fun x => (hFEB_bds x m b).2.1) h4 (fun x => (hFEB_lip x m b).2.1)
    have hp6 := lipschitz_prod_bound3 hδg_nn (by positivity) hB_nn (by positivity) hClip_nn
      hp5.1 (fun x => (hFEB_bds x k σ).2.2) hp5.2 (fun x => (hFEB_lip x k σ).2.2)
    exact ⟨_, _, by positivity, hp6.2⟩
  -- `choleskyE g0 · b k - δ_{bk}` and its `pderiv3` belong to `L²(ℝ³)`
  have hE_sub_L2 : ∀ b k : Fin 3,
      MemLp (fun x : Vec3 => choleskyE g0 x b k - euclidMetric3 x b k) 2 volume := by
    intro b k
    have hmeas : AEStronglyMeasurable
        (fun x : Vec3 => choleskyE g0 x b k - euclidMetric3 x b k) volume :=
      ((hc_E b k).continuous.sub continuous_const).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (hδg_L2.integrable_sq.const_mul (C_lip ^ 2)).mono' (hmeas.norm.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hle := (hFEB_lip x k b).2.1
    calc |choleskyE g0 x b k - euclidMetric3 x b k| ^ 2
        ≤ (C_lip * δg x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = C_lip ^ 2 * (δg x) ^ 2 := by ring
  have hdE_L2 : ∀ (j b k : Fin 3),
      MemLp (pderiv3 j (fun y => choleskyE g0 y b k - euclidMetric3 y b k)) 2 volume := by
    intro j b k
    have hpd_eq : pderiv3 j (fun y => choleskyE g0 y b k - euclidMetric3 y b k) =
        pderiv3 j (fun y => choleskyE g0 y b k) := by
      ext x
      exact (pderiv3_sub j (f := fun y => choleskyE g0 y b k) (g := fun _ => euclidMetric3 0 b k)
        ((hc_E b k).differentiable (by norm_num) x) (differentiableAt_const _)).trans
        (by rw [pderiv3_const, sub_zero])
    rw [hpd_eq]
    have hδ1_L2 : MemLp (fun x : Vec3 =>
        ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 j (fun y => g0 y p q) x|) 2 volume :=
      memLp_finsetSum Finset.univ fun p _ =>
        memLp_finsetSum Finset.univ fun q _ => (hdh_L2 j p q).norm
    have hmeas : AEStronglyMeasurable (pderiv3 j (fun y => choleskyE g0 y b k)) volume :=
      (contDiff_pderiv3 (n := 0) j ((hc_E b k).of_le (by norm_num))).continuous.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    refine (hδ1_L2.integrable_sq.const_mul ((3 * B ^ 3) ^ 2)).mono' (hmeas.norm.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    have hle := (hdFE_bds j x B hB1 (hFEB_bds x) k b).2
    calc |pderiv3 j (fun y => choleskyE g0 y b k) x| ^ 2
        ≤ ((3 * B ^ 3) * ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 j (fun y => g0 y p q) x|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ = (3 * B ^ 3) ^ 2 *
            (∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 j (fun y => g0 y p q) x|) ^ 2 := by ring
  have hdg_sub_L2 : ∀ (l p q : Fin 3),
      MemLp (pderiv3 l (fun y => g0 y p q - euclidMetric3 y p q)) 2 volume := by
    intro l p q
    have hpd_eq : pderiv3 l (fun y => g0 y p q - euclidMetric3 y p q) =
        pderiv3 l (fun y => g0 y p q) := by
      ext x
      exact (pderiv3_sub l (f := fun y => g0 y p q) (g := fun _ => euclidMetric3 0 p q)
        ((hg_smooth p q).differentiable (by norm_num) x) (differentiableAt_const _)).trans
        (by rw [pderiv3_const, sub_zero])
    rw [hpd_eq]
    exact hdh_L2 l p q
  -- Decompose the integral into a finite sum of `tendsto_cutoff_pderiv_mul_coeff_deriv_zero` terms
  have hterm_ijab : ∀ (i j a b : Fin 3),
      Tendsto
        (fun n : ℕ =>
          ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
            (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * spinConn3 g0 x j a b))
        atTop (nhds 0) := by
    intro i j a b
    have hk_tend : ∀ k : Fin 3,
        Tendsto
          (fun n : ℕ =>
            ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a *
                (pderiv3 j (fun y => choleskyE g0 y b k) x +
                  ∑ m : Fin 3, christoffel3 g0 x k j m * choleskyE g0 x b m)))
          atTop (nhds 0) := by
      intro k
      have hpartE :
          Tendsto
            (fun n : ℕ =>
              ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a) *
                  pderiv3 j (fun y => choleskyE g0 y b k - euclidMetric3 y b k) x))
            atTop (nhds 0) :=
        tendsto_cutoff_pderiv_mul_coeff_deriv_zero hh_L2 i j
          (((hc_vol.continuous.mul (hc_E a i).continuous).mul (hc_E b j).continuous).mul
            (hc_F k a).continuous)
          (hlip4 a b i j k)
          (((hc_E b k).of_le (by norm_num)).sub contDiff_const)
          (hE_sub_L2 b k)
          (hdE_L2 j b k)
      have hpartΓ : ∀ (m σ : Fin 3),
          Tendsto
            (fun n : ℕ =>
              (1 / 2 : ℝ) *
                ((∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                    ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                        choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                      pderiv3 j (fun y => g0 y m σ - euclidMetric3 y m σ) x)) +
                 (∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                    ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                        choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                      pderiv3 m (fun y => g0 y j σ - euclidMetric3 y j σ) x)) -
                 (∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                    ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                        choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                      pderiv3 σ (fun y => g0 y j m - euclidMetric3 y j m) x))))
            atTop (nhds 0) := by
        intro m σ
        have hΦ6_cont : Continuous (fun x : Vec3 =>
            volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
              choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) :=
          ((((hc_vol.continuous.mul (hc_E a i).continuous).mul (hc_E b j).continuous).mul
            (hc_F k a).continuous).mul (hc_E b m).continuous).mul (hc_inv k σ).continuous
        have ht1 := tendsto_cutoff_pderiv_mul_coeff_deriv_zero hh_L2 i j hΦ6_cont
          (hlip6 a b i j k m σ) (((hg_smooth m σ).of_le (by norm_num)).sub contDiff_const)
          (hh_L2 m σ) (hdg_sub_L2 j m σ)
        have ht2 := tendsto_cutoff_pderiv_mul_coeff_deriv_zero hh_L2 i m hΦ6_cont
          (hlip6 a b i j k m σ) (((hg_smooth j σ).of_le (by norm_num)).sub contDiff_const)
          (hh_L2 j σ) (hdg_sub_L2 m j σ)
        have ht3 := tendsto_cutoff_pderiv_mul_coeff_deriv_zero hh_L2 i σ hΦ6_cont
          (hlip6 a b i j k m σ) (((hg_smooth j m).of_le (by norm_num)).sub contDiff_const)
          (hh_L2 j m) (hdg_sub_L2 σ j m)
        have h0 := ((ht1.add ht2).sub ht3).const_mul (1 / 2 : ℝ)
        rwa [add_zero, sub_zero, mul_zero] at h0
      have hcomb := hpartE.add
        (tendsto_finsetSum Finset.univ fun m _ =>
          tendsto_finsetSum Finset.univ fun σ _ => hpartΓ m σ)
      simp only [Finset.sum_const_zero, add_zero] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun n => ?_)
      obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
      obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, _, _⟩ :=
        hrad_prop (show 0 < (n : ℝ) + 1 by positivity)
      have hd1_cont : Continuous (pderiv3 i (radCutoff3 ((n : ℝ) + 1))) :=
        (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
      have hd1_cpt : HasCompactSupport (pderiv3 i (radCutoff3 ((n : ℝ) + 1))) :=
        HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * ((n : ℝ) + 1))) fun x hx => by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact hd1_zero i x (Or.inr hx)
      have hint_cpt : ∀ {F : Vec3 → ℝ}, Continuous F →
          Integrable (fun x : Vec3 => pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * F x) volume :=
        fun hF => (hd1_cont.mul hF).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hd1_cpt.isCompact fun x hx => by
            change pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * _ = 0
            rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
      have hΦ4_cont : Continuous (fun x : Vec3 =>
          volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a) :=
        (((hc_vol.continuous.mul (hc_E a i).continuous).mul (hc_E b j).continuous).mul
          (hc_F k a).continuous)
      have hpd_sub_eq : ∀ (l p q : Fin 3) (x : Vec3),
          pderiv3 l (fun y => g0 y p q - euclidMetric3 y p q) x =
            pderiv3 l (fun y => g0 y p q) x := by
        intro l p q x
        exact (pderiv3_sub l (f := fun y => g0 y p q) (g := fun _ => euclidMetric3 0 p q)
          ((hg_smooth p q).differentiable (by norm_num) x) (differentiableAt_const _)).trans
          (by rw [pderiv3_const, sub_zero])
      have hpdE_sub_eq : ∀ x : Vec3,
          pderiv3 j (fun y => choleskyE g0 y b k - euclidMetric3 y b k) x =
            pderiv3 j (fun y => choleskyE g0 y b k) x := by
        intro x
        exact (pderiv3_sub j (f := fun y => choleskyE g0 y b k) (g := fun _ => euclidMetric3 0 b k)
          ((hc_E b k).differentiable (by norm_num) x) (differentiableAt_const _)).trans
          (by rw [pderiv3_const, sub_zero])
      have hΓ_mσ_eq : ∀ (m σ : Fin 3),
          (1 / 2 : ℝ) *
            ((∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                    choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                  pderiv3 j (fun y => g0 y m σ - euclidMetric3 y m σ) x)) +
             (∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                    choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                  pderiv3 m (fun y => g0 y j σ - euclidMetric3 y j σ) x)) -
             (∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
                ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                    choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                  pderiv3 σ (fun y => g0 y j m - euclidMetric3 y j m) x))) =
          ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
            (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a *
              choleskyE g0 x b m *
              ((1 / 2 : ℝ) * ((g0 x)⁻¹ k σ *
                (pderiv3 j (fun y => g0 y m σ) x +
                 pderiv3 m (fun y => g0 y j σ) x -
                 pderiv3 σ (fun y => g0 y j m) x)))) := by
        intro m σ
        have hΦ6_c : Continuous (fun x : Vec3 =>
            volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
              choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) :=
          (hΦ4_cont.mul (hc_E b m).continuous).mul (hc_inv k σ).continuous
        simp_rw [hpd_sub_eq]
        have hi_a := hint_cpt (F := fun x =>
          (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
            choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
          pderiv3 j (fun y => g0 y m σ) x)
          (hΦ6_c.mul (contDiff_pderiv3 (n := 0) j ((hg_smooth m σ).of_le (by norm_num))).continuous)
        have hi_b := hint_cpt (F := fun x =>
          (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
            choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
          pderiv3 m (fun y => g0 y j σ) x)
          (hΦ6_c.mul (contDiff_pderiv3 (n := 0) m ((hg_smooth j σ).of_le (by norm_num))).continuous)
        have hi_c := hint_cpt (F := fun x =>
          (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
            choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
          pderiv3 σ (fun y => g0 y j m) x)
          (hΦ6_c.mul (contDiff_pderiv3 (n := 0) σ ((hg_smooth j m).of_le (by norm_num))).continuous)
        have hi_ab : Integrable (fun x : Vec3 =>
            pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                  choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                pderiv3 j (fun y => g0 y m σ) x) +
            pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              ((volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j *
                  choleskyF g0 x k a * choleskyE g0 x b m * (g0 x)⁻¹ k σ) *
                pderiv3 m (fun y => g0 y j σ) x)) volume := hi_a.add hi_b
        rw [← integral_add hi_a hi_b, ← integral_sub hi_ab hi_c, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        ring
      simp_rw [hΓ_mσ_eq, hpdE_sub_eq]
      have hsum_σ : ∀ m : Fin 3,
          (∑ σ : Fin 3,
            ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a *
                choleskyE g0 x b m *
                ((1 / 2 : ℝ) * ((g0 x)⁻¹ k σ *
                  (pderiv3 j (fun y => g0 y m σ) x +
                   pderiv3 m (fun y => g0 y j σ) x -
                   pderiv3 σ (fun y => g0 y j m) x))))) =
          ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
            (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a *
              (christoffel3 g0 x k j m * choleskyE g0 x b m)) := by
        intro m
        rw [← integral_finsetSum Finset.univ]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          unfold christoffel3
          simp only [Fin.sum_univ_three]
          ring
        · intro σ _
          exact hint_cpt (((hΦ4_cont.mul (hc_E b m).continuous).mul
            (continuous_const.mul ((hc_inv k σ).continuous.mul
              (((contDiff_pderiv3 (n := 0) j ((hg_smooth m σ).of_le (by norm_num))).continuous.add
                (contDiff_pderiv3 (n := 0) m ((hg_smooth j σ).of_le (by norm_num))).continuous).sub
                (contDiff_pderiv3 (n := 0) σ ((hg_smooth j m).of_le (by norm_num))).continuous)))))
      simp_rw [hsum_σ]
      rw [← integral_finsetSum Finset.univ]
      · have hi_E := hint_cpt (F := fun x =>
          (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a) *
          pderiv3 j (fun y => choleskyE g0 y b k) x)
          (hΦ4_cont.mul (contDiff_pderiv3 (n := 0) j ((hc_E b k).of_le (by norm_num))).continuous)
        have hi_Γ : Integrable (fun x : Vec3 => ∑ m : Fin 3,
            pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a *
                (christoffel3 g0 x k j m * choleskyE g0 x b m))) volume :=
          integrable_finsetSum Finset.univ fun m _ =>
            hint_cpt (F := fun x =>
              (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a) *
              (christoffel3 g0 x k j m * choleskyE g0 x b m))
              (hΦ4_cont.mul (((contDiff_cholesky_all hg_smooth hpos).2.2.2.2 k j m).continuous.mul
                (hc_E b m).continuous))
        rw [← integral_add hi_E hi_Γ]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      · intro m _
        exact hint_cpt (F := fun x =>
          (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * choleskyF g0 x k a) *
          (christoffel3 g0 x k j m * choleskyE g0 x b m))
          (hΦ4_cont.mul (((contDiff_cholesky_all hg_smooth hpos).2.2.2.2 k j m).continuous.mul
            (hc_E b m).continuous))
    have hsum_k := tendsto_finsetSum Finset.univ fun k _ => hk_tend k
    simp only [Finset.sum_const_zero] at hsum_k
    refine hsum_k.congr' (Eventually.of_forall fun n => ?_)
    obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
    obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, _, _⟩ :=
      hrad_prop (show 0 < (n : ℝ) + 1 by positivity)
    have hd1_cont : Continuous (pderiv3 i (radCutoff3 ((n : ℝ) + 1))) :=
      (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
    have hd1_cpt : HasCompactSupport (pderiv3 i (radCutoff3 ((n : ℝ) + 1))) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * ((n : ℝ) + 1))) fun x hx => by
        simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact hd1_zero i x (Or.inr hx)
    rw [← integral_finsetSum Finset.univ]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      unfold spinConn3
      simp only [Fin.sum_univ_three]
      ring
    · intro k _
      refine (hd1_cont.mul ?_).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hd1_cpt.isCompact fun x hx => by
          change pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * _ = 0
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
      exact ((((hc_vol.continuous.mul (hc_E a i).continuous).mul (hc_E b j).continuous).mul
        (hc_F k a).continuous).mul
        ((contDiff_pderiv3 (n := 0) j ((hc_E b k).of_le (by norm_num))).continuous.add
          (continuous_finsetSum Finset.univ fun m _ =>
            ((contDiff_cholesky_all hg_smooth hpos).2.2.2.2 k j m).continuous.mul
              (hc_E b m).continuous)))
  have htot := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ =>
      tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun b _ => hterm_ijab i j a b).const_mul (1 / 2 : ℝ)
  simp only [Finset.sum_const_zero, mul_zero] at htot
  refine htot.congr' (Eventually.of_forall fun n => ?_)
  obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
  obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, _, _⟩ :=
    hrad_prop (show 0 < (n : ℝ) + 1 by positivity)
  obtain ⟨hc_omega, _, _, _, _, _, _⟩ := spinConn3_and_curv3_identities hg_smooth hpos
  have hd1_cont : ∀ i : Fin 3, Continuous (pderiv3 i (radCutoff3 ((n : ℝ) + 1))) :=
    fun i => (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
  have hd1_cpt : ∀ i : Fin 3, HasCompactSupport (pderiv3 i (radCutoff3 ((n : ℝ) + 1))) :=
    fun i => HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * ((n : ℝ) + 1))) fun x hx => by
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact hd1_zero i x (Or.inr hx)
  have hint_ijab : ∀ i j a b : Fin 3,
      Integrable (fun x : Vec3 =>
        pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
          (volForm3 g0 x * choleskyE g0 x a i * choleskyE g0 x b j * spinConn3 g0 x j a b)) volume := by
    intro i j a b
    refine ((hd1_cont i).mul
      ((((hc_vol.continuous.mul (hc_E a i).continuous).mul (hc_E b j).continuous).mul
        (hc_omega j a b).continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hd1_cpt i).isCompact fun x hx => by
        change pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * _ = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul])
  simp_rw [← integral_finsetSum Finset.univ (fun b _ => hint_ijab _ _ _ b)]
  simp_rw [← integral_finsetSum Finset.univ (fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => hint_ijab _ _ a b)]
  simp_rw [← integral_finsetSum Finset.univ (fun j _ =>
    integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => hint_ijab _ j a b)]
  rw [← integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ fun j _ =>
      integrable_finsetSum Finset.univ fun a _ =>
        integrable_finsetSum Finset.univ fun b _ => hint_ijab i j a b),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  simp_rw [constant_spinor_nester_eq_spinConn3 g0 k0 hpos hg_smooth A x]
  simp only [Fin.sum_univ_three]
  ring

private lemma tendsto_inv_add_one_nhdsWithin_Ioi :
    Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (nhdsWithin (0 : ℝ) (Ioi 0)) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    tendsto_one_div_add_atTop_nhds_zero_nat
    (Eventually.of_forall fun m => Set.mem_Ioi.mpr (by positivity))

private lemma pderiv3_finsetSum {ι : Type*} (s : Finset ι) (F : ι → Vec3 → ℝ)
    (j : Fin 3) (x : Vec3) (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) x) :
    pderiv3 j (fun y => ∑ a ∈ s, F a y) x = ∑ a ∈ s, pderiv3 j (F a) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact pderiv3_const j 0 x
  | @insert a s ha ih =>
      have h1 : (fun y : Vec3 => ∑ b ∈ insert a s, F b y) =
          fun y => F a y + ∑ b ∈ s, F b y := by
        ext y; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha,
        pderiv3_add j (hF a (Finset.mem_insert_self a s))
          (DifferentiableAt.fun_sum fun b hb => hF b (Finset.mem_insert_of_mem hb)),
        ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))]

private lemma tendsto_toLp_two_ball_of_sq [Fact ((1 : ℝ≥0∞) ≤ 2)]
    {R : ℝ} {u : ℕ → Vec3 → ℝ} {u0 : Vec3 → ℝ}
    (hu : ∀ m : ℕ, MemLp (u m) 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hu0 : MemLp u0 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (htend : Tendsto (fun m : ℕ => ∫ x in Metric.ball (0 : Vec3) R, (u m x - u0 x) ^ 2)
      atTop (nhds 0)) :
    Tendsto (fun m : ℕ => (hu m).toLp (u m)) atTop (nhds (hu0.toLp u0)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun m : ℕ => ‖(hu m).toLp (u m) - hu0.toLp u0‖ ^ 2) atTop (nhds 0) := by
    refine htend.congr' (Eventually.of_forall fun m => ?_)
    dsimp only
    rw [← MemLp.toLp_sub]
    exact (norm_sq_toLp_two ((hu m).sub hu0)).symm
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Eventually.of_forall fun m => ?_)
  dsimp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

private lemma memLp_two_ball_cont_mul {R : ℝ} {b f : Vec3 → ℝ}
    (hb : Continuous b)
    (hf : MemLp f 2 (volume.restrict (Metric.ball (0 : Vec3) R))) :
    MemLp (fun x => b x * f x) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Vec3) (max R 0)).exists_bound_of_continuousOn
    hb.continuousOn
  let C : ℝ := max C0 0
  have hmeas : AEStronglyMeasurable (fun x => b x * f x)
      (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    hb.aestronglyMeasurable.mul hf.aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  refine (hf.integrable_sq.const_mul (C ^ 2)).mono' (hmeas.norm.pow 2) ?_
  refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
  have hx_cb : x ∈ Metric.closedBall (0 : Vec3) (max R 0) := by
    simp only [Metric.mem_ball, Metric.mem_closedBall] at hx ⊢
    exact le_trans (le_of_lt hx) (le_max_left R 0)
  have hbd : |b x| ≤ C :=
    le_trans (by simpa [Real.norm_eq_abs] using hC0 x hx_cb) (le_max_left C0 0)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs, mul_pow, ← sq_abs (b x)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 2) (sq_nonneg _)

private lemma tendsto_toLp_two_ball_cont_mul [Fact ((1 : ℝ≥0∞) ≤ 2)]
    {R : ℝ} {b : Vec3 → ℝ} (hb : Continuous b)
    {F : ℕ → Lp ℝ 2 (volume.restrict (Metric.ball (0 : Vec3) R))}
    {f : Lp ℝ 2 (volume.restrict (Metric.ball (0 : Vec3) R))}
    (hF : Tendsto F atTop (nhds f)) :
    Tendsto
      (fun m : ℕ =>
        (memLp_two_ball_cont_mul hb (Lp.memLp (F m))).toLp
          (fun x => b x * (F m : Vec3 → ℝ) x))
      atTop
      (nhds
        ((memLp_two_ball_cont_mul hb (Lp.memLp f)).toLp
          (fun x => b x * (f : Vec3 → ℝ) x))) := by
  obtain ⟨C0, hC0⟩ := (isCompact_closedBall (0 : Vec3) (max R 0)).exists_bound_of_continuousOn
    hb.continuousOn
  let C : ℝ := max C0 0
  have hC_nn : 0 ≤ C := le_max_right C0 0
  have hb_bd : ∀ x ∈ Metric.ball (0 : Vec3) R, |b x| ≤ C := by
    intro x hx
    have hx_cb : x ∈ Metric.closedBall (0 : Vec3) (max R 0) := by
      simp only [Metric.mem_ball, Metric.mem_closedBall] at hx ⊢
      exact le_trans (le_of_lt hx) (le_max_left R 0)
    exact le_trans ( by simpa [Real.norm_eq_abs] using hC0 x hx_cb ) (le_max_left C0 0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun m : ℕ => C ^ 2 * ‖F m - f‖ ^ 2) atTop (nhds 0) := by
    simpa using (((tendsto_iff_norm_sub_tendsto_zero.mp hF).pow 2).const_mul (C ^ 2))
  have hdiff_le : ∀ m : ℕ,
      ‖(memLp_two_ball_cont_mul hb (Lp.memLp (F m))).toLp (fun x => b x * (F m : Vec3 → ℝ) x) -
        (memLp_two_ball_cont_mul hb (Lp.memLp f)).toLp (fun x => b x * (f : Vec3 → ℝ) x)‖ ^ 2 ≤
        C ^ 2 * ‖F m - f‖ ^ 2 := by
    intro m
    let μB := volume.restrict (Metric.ball (0 : Vec3) R)
    have hsub_eq :
        (memLp_two_ball_cont_mul hb (Lp.memLp (F m))).toLp (fun x => b x * (F m : Vec3 → ℝ) x) -
        (memLp_two_ball_cont_mul hb (Lp.memLp f)).toLp (fun x => b x * (f : Vec3 → ℝ) x) =
        (memLp_two_ball_cont_mul hb (Lp.memLp (F m - f))).toLp
          (fun x => b x * ((F m - f : Lp ℝ 2 μB) : Vec3 → ℝ) x) := by
      rw [← MemLp.toLp_sub, MemLp.toLp_eq_toLp_iff]
      filter_upwards [Lp.coeFn_sub (F m) f] with x hx
      change b x * (F m : Vec3 → ℝ) x - b x * (f : Vec3 → ℝ) x =
        b x * ((F m - f : Lp ℝ 2 μB) : Vec3 → ℝ) x
      rw [hx, Pi.sub_apply]; ring
    rw [hsub_eq, norm_sq_toLp_two]
    have hfn_norm : ‖F m - f‖ ^ 2 =
        ∫ x in Metric.ball (0 : Vec3) R, (((F m - f : Lp ℝ 2 μB) : Vec3 → ℝ) x) ^ 2 := by
      have hid : F m - f = (Lp.memLp (F m - f)).toLp ((F m - f : Lp ℝ 2 μB) : Vec3 → ℝ) :=
        (Lp.toLp_coeFn (F m - f) (Lp.memLp (F m - f))).symm
      conv_lhs => rw [hid]
      exact norm_sq_toLp_two (Lp.memLp (F m - f))
    rw [hfn_norm, ← integral_const_mul]
    refine integral_mono_ae
      ((memLp_two_ball_cont_mul hb (Lp.memLp (F m - f))).integrable_sq)
      ((Lp.memLp (F m - f)).integrable_sq.const_mul (C ^ 2)) ?_
    refine ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_
    dsimp only
    rw [mul_pow, ← sq_abs (b x)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb_bd x hx) 2)
      (sq_nonneg _)
  have hsq0 := squeeze_zero (fun _ => sq_nonneg _) hdiff_le hsq_tend
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr' (Eventually.of_forall fun m => ?_)
  dsimp only [Function.comp_apply]
  exact Real.sqrt_sq (norm_nonneg _)

private lemma radCutoff3_deriv_zero_compl_annulus {R : ℝ} (hR : 0 < R) (i : Fin 3)
    {x : Vec3} (hx : x ∉ Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R) :
    pderiv3 i (radCutoff3 R) x = 0 := by
  obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
  obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, _, _⟩ := hrad_prop hR
  have hd1_cont : Continuous (pderiv3 i (radCutoff3 R)) :=
    (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
  by_cases hx1 : x ∈ Metric.ball (0 : Vec3) R
  · rw [Metric.mem_ball, dist_zero_right] at hx1
    exact hd1_zero i x (Or.inl hx1)
  · have hx2 : x ∉ Metric.ball (0 : Vec3) (2 * R) := fun h => hx ⟨h, hx1⟩
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx2
    have hsc_tend : Tendsto (fun k : ℕ => (1 + 1 / ((k : ℝ) + 1)) • x) atTop (nhds x) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).add
        tendsto_one_div_add_atTop_nhds_zero_nat).smul_const x
      simpa using h
    have heq0 : ∀ k : ℕ, pderiv3 i (radCutoff3 R) ((1 + 1 / ((k : ℝ) + 1)) • x) = 0 := by
      intro k
      apply hd1_zero i
      right
      have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by positivity) hx2
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have ht1 := hd1_cont.continuousAt.tendsto.comp hsc_tend
    have ht2 : Tendsto (fun k : ℕ => pderiv3 i (radCutoff3 R) ((1 + 1 / ((k : ℝ) + 1)) • x))
        atTop (nhds 0) := by
      simp_rw [heq0]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht1 ht2

private lemma tendsto_annulus_cutoff_pderiv_l6_l2_zero
    (i : Fin 3) {φ ψ : Vec3 → ℝ}
    (hφ : MemLp φ 6 (volume : Measure Vec3))
    (hψ : MemLp ψ 2 (volume : Measure Vec3)) :
    Tendsto
      (fun n : ℕ =>
        ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * (φ x * ψ x))
      atTop (nhds 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨C1, _, hC1_pos, _, hrad_prop⟩ := radCutoff3_properties
  have hann_nat :
      Tendsto
        (fun n : ℕ =>
          (1 / ((n : ℝ) + 1)) ^ 2 *
            ∫ x in Metric.ball (0 : Vec3) (2 * ((n : ℝ) + 1)) \
              Metric.ball (0 : Vec3) ((n : ℝ) + 1), (φ x) ^ 2)
        atTop (nhds 0) :=
    (tendsto_annulus_inv_R_l2_of_memLp_six hφ).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Iψ2 : ℝ := ∫ x : Vec3, (ψ x) ^ 2
  have hIψ2_nn : 0 ≤ Iψ2 := integral_nonneg fun _ => sq_nonneg _
  have hdom_sq :
      Tendsto
        (fun n : ℕ =>
          C1 ^ 2 * Iψ2 *
            ((1 / ((n : ℝ) + 1)) ^ 2 *
              ∫ x in Metric.ball (0 : Vec3) (2 * ((n : ℝ) + 1)) \
                Metric.ball (0 : Vec3) ((n : ℝ) + 1), (φ x) ^ 2))
        atTop (nhds 0) := by
    simpa using (hann_nat.const_mul (C1 ^ 2 * Iψ2))
  have hsq_le : ∀ n : ℕ,
      (∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * (φ x * ψ x)) ^ 2 ≤
        C1 ^ 2 * Iψ2 *
          ((1 / ((n : ℝ) + 1)) ^ 2 *
            ∫ x in Metric.ball (0 : Vec3) (2 * ((n : ℝ) + 1)) \
              Metric.ball (0 : Vec3) ((n : ℝ) + 1), (φ x) ^ 2) := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    obtain ⟨hχ_cd, _, _, _, _, hd1_zero, hd1_bd, _, _⟩ := hrad_prop hR_pos
    let A : Set Vec3 := Metric.ball (0 : Vec3) (2 * R) \ Metric.ball (0 : Vec3) R
    have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
    have hA_fin : IsFiniteMeasure (volume.restrict A) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono Set.sdiff_subset) measure_ball_lt_top⟩
    have hB2R_fin : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) (2 * R))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hφ_A2 : MemLp φ 2 (volume.restrict A) :=
      (hφ.restrict A).mono_exponent (by norm_num)
    let F : Vec3 → ℝ := A.indicator (fun x => |pderiv3 i (radCutoff3 R) x * φ x|)
    let G : Vec3 → ℝ := fun x => |ψ x|
    have hd1_cont : Continuous (pderiv3 i (radCutoff3 R)) :=
      (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
    have hF_L2 : MemLp F 2 volume := by
      have hsub : MemLp (fun x => |pderiv3 i (radCutoff3 R) x * φ x|) 2 (volume.restrict A) :=
        (memLp_two_ball_cont_mul hd1_cont
          ((hφ.restrict (Metric.ball (0 : Vec3) (2 * R))).mono_exponent
            (by norm_num))).norm.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)
      rwa [memLp_indicator_iff_restrict hA_meas.nullMeasurableSet]
    have hFG_int : Integrable (fun x : Vec3 => F x * G x) volume :=
      hF_L2.integrable_mul hψ.norm
    have hraw_int : Integrable
        (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * (φ x * ψ x)) volume := by
      refine hFG_int.mono'
        ((hd1_cont.aestronglyMeasurable.mul
          (hφ.aestronglyMeasurable.mul hψ.aestronglyMeasurable)))
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs]
      dsimp only [F, G]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, ← abs_mul, mul_assoc]
      · rw [Set.indicator_of_notMem hx, radCutoff3_deriv_zero_compl_annulus hR_pos i hx]
        simp
    have habs_le :
        |∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (φ x * ψ x)| ≤ ∫ x : Vec3, F x * G x := by
      have hni : |∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (φ x * ψ x)| ≤
          ∫ x : Vec3, |pderiv3 i (radCutoff3 R) x * (φ x * ψ x)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm
            (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * (φ x * ψ x))
      refine le_trans hni ?_
      refine integral_mono hraw_int.norm hFG_int fun x => ?_
      dsimp only [F, G]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, ← abs_mul, mul_assoc]
      · rw [Set.indicator_of_notMem hx, radCutoff3_deriv_zero_compl_annulus hR_pos i hx]
        simp
    have hcs := sq_integral_le_of_integrable_sq hF_L2.integrable_sq hψ.norm.integrable_sq hFG_int
    have hG2_eq : (∫ x : Vec3, ‖ψ x‖ ^ 2) = Iψ2 :=
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [Real.norm_eq_abs, sq_abs])
    have hF2_le : (∫ x : Vec3, (F x) ^ 2) ≤ C1 ^ 2 * (1 / R) ^ 2 * ∫ x in A, (φ x) ^ 2 := by
      have hind_eq : (fun x : Vec3 => (F x) ^ 2) =
          A.indicator (fun x => (pderiv3 i (radCutoff3 R) x * φ x) ^ 2) := by
        ext x; dsimp only [F]
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, sq_abs]
        · simp [Set.indicator_of_notMem hx]
      rw [hind_eq, integral_indicator hA_meas, ← integral_const_mul]
      refine integral_mono_ae
        ((integrable_indicator_iff hA_meas).mp
          (hF_L2.integrable_sq.congr (Eventually.of_forall fun x => congrFun hind_eq x)))
        (hφ_A2.integrable_sq.const_mul _) ?_
      refine ae_restrict_of_forall_mem hA_meas fun x _ => ?_
      dsimp only
      rw [mul_pow, ← sq_abs (pderiv3 i (radCutoff3 R) x)]
      have h1 : |pderiv3 i (radCutoff3 R) x| ^ 2 ≤ (C1 / R) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hd1_bd i x) 2
      have h2 : (C1 / R) ^ 2 = C1 ^ 2 * (1 / R) ^ 2 := by ring
      rw [← h2]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hsq1 : (∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (φ x * ψ x)) ^ 2 ≤
        (∫ x : Vec3, F x * ‖ψ x‖) ^ 2 := by
      have hFG_eq : (∫ x : Vec3, F x * G x) = ∫ x : Vec3, F x * ‖ψ x‖ := rfl
      rw [← hFG_eq, ← sq_abs (∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (φ x * ψ x))]
      exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [hG2_eq] at hcs
    calc (∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (φ x * ψ x)) ^ 2
        ≤ (∫ x : Vec3, F x * ‖ψ x‖) ^ 2 := hsq1
      _ ≤ (∫ x : Vec3, (F x) ^ 2) * Iψ2 := hcs
      _ ≤ (C1 ^ 2 * (1 / R) ^ 2 * ∫ x in A, (φ x) ^ 2) * Iψ2 :=
          mul_le_mul_of_nonneg_right hF2_le hIψ2_nn
      _ = C1 ^ 2 * Iψ2 * ((1 / R) ^ 2 * ∫ x in A, (φ x) ^ 2) := by ring
  have hsq0 := squeeze_zero (fun _ => sq_nonneg _) hsq_le hdom_sq
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
  rw [Real.sqrt_zero] at hsqrt
  have habs0 : Tendsto
      (fun n : ℕ => |∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * (φ x * ψ x)|)
      atTop (nhds 0) := by
    refine hsqrt.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Function.comp_apply]
    exact Real.sqrt_sq_eq_abs _
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs0)

private lemma lp_coeFn_finsetSum_meas {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} {p : ℝ≥0∞} (s : Finset ι) (f : ι → Lp ℝ p μ) :
    (((∑ idx ∈ s, f idx : Lp ℝ p μ) : α → ℝ)) =ᵐ[μ]
      fun x : α => ∑ idx ∈ s, (f idx : α → ℝ) x := by
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
      exact hx
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (f a) (∑ idx ∈ s, f idx), ih] with x hx hsum
      change ((f a + ∑ idx ∈ s, f idx : Lp ℝ p μ) : α → ℝ) x = _
      rw [hx, Pi.add_apply, hsum]

private lemma tendsto_toLp_finsetSum_cont_mul_ball [Fact ((1 : ℝ≥0∞) ≤ 2)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ℝ}
    (b : ι → Vec3 → ℝ) (hb : ∀ idx, Continuous (b idx))
    {u : ℕ → ι → Vec3 → ℝ} {u0 : ι → Vec3 → ℝ}
    (hu : ∀ m idx, MemLp (u m idx) 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hu0 : ∀ idx, MemLp (u0 idx) 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hsum_m : ∀ m, MemLp (fun x => ∑ idx : ι, b idx x * u m idx x) 2
      (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hsum_0 : MemLp (fun x => ∑ idx : ι, b idx x * u0 idx x) 2
      (volume.restrict (Metric.ball (0 : Vec3) R)))
    (htend : ∀ idx : ι,
      Tendsto (fun m : ℕ => (hu m idx).toLp (u m idx)) atTop (nhds ((hu0 idx).toLp (u0 idx)))) :
    Tendsto (fun m : ℕ => (hsum_m m).toLp (fun x => ∑ idx : ι, b idx x * u m idx x))
      atTop (nhds (hsum_0.toLp (fun x => ∑ idx : ι, b idx x * u0 idx x))) := by
  let μB := volume.restrict (Metric.ball (0 : Vec3) R)
  have hterm : ∀ idx : ι,
      Tendsto
        (fun m : ℕ =>
          (memLp_two_ball_cont_mul (hb idx) (Lp.memLp ((hu m idx).toLp (u m idx)))).toLp
            (fun x => b idx x * (((hu m idx).toLp (u m idx) : Lp ℝ 2 μB) : Vec3 → ℝ) x))
        atTop
        (nhds
          ((memLp_two_ball_cont_mul (hb idx) (Lp.memLp ((hu0 idx).toLp (u0 idx)))).toLp
            (fun x => b idx x * (((hu0 idx).toLp (u0 idx) : Lp ℝ 2 μB) : Vec3 → ℝ) x))) :=
    fun idx => tendsto_toLp_two_ball_cont_mul (hb idx) (htend idx)
  have hsum_tend := tendsto_finsetSum Finset.univ fun idx _ => hterm idx
  have heq0 :
      (∑ idx : ι,
        (memLp_two_ball_cont_mul (hb idx) (Lp.memLp ((hu0 idx).toLp (u0 idx)))).toLp
          (fun x => b idx x * (((hu0 idx).toLp (u0 idx) : Lp ℝ 2 μB) : Vec3 → ℝ) x)) =
      hsum_0.toLp (fun x => ∑ idx : ι, b idx x * u0 idx x) := by
    rw [Lp.ext_iff]
    have hall : ∀ᵐ x : Vec3 ∂μB, ∀ idx ∈ (Finset.univ : Finset ι),
        ((((memLp_two_ball_cont_mul (hb idx) (Lp.memLp ((hu0 idx).toLp (u0 idx)))).toLp
            (fun y => b idx y * (((hu0 idx).toLp (u0 idx) : Lp ℝ 2 μB) : Vec3 → ℝ) y) :
              Lp ℝ 2 μB) : Vec3 → ℝ) x = b idx x * u0 idx x) := by
      rw [eventually_all_finset]
      intro idx _
      filter_upwards [(memLp_two_ball_cont_mul (hb idx)
        (Lp.memLp ((hu0 idx).toLp (u0 idx)))).coeFn_toLp, (hu0 idx).coeFn_toLp] with x hx1 hx2
      rw [hx1, hx2]
    filter_upwards [lp_coeFn_finsetSum_meas (Finset.univ : Finset ι) _, hsum_0.coeFn_toLp, hall]
      with x h1 h2 h3
    rw [h1, h2]
    exact Finset.sum_congr rfl fun idx hidx => h3 idx hidx
  rw [heq0] at hsum_tend
  refine hsum_tend.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [Lp.ext_iff]
  have hall : ∀ᵐ x : Vec3 ∂μB, ∀ idx ∈ (Finset.univ : Finset ι),
      ((((memLp_two_ball_cont_mul (hb idx) (Lp.memLp ((hu m idx).toLp (u m idx)))).toLp
          (fun y => b idx y * (((hu m idx).toLp (u m idx) : Lp ℝ 2 μB) : Vec3 → ℝ) y) :
            Lp ℝ 2 μB) : Vec3 → ℝ) x = b idx x * u m idx x) := by
    rw [eventually_all_finset]
    intro idx _
    filter_upwards [(memLp_two_ball_cont_mul (hb idx)
      (Lp.memLp ((hu m idx).toLp (u m idx)))).coeFn_toLp, (hu m idx).coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  filter_upwards [lp_coeFn_finsetSum_meas (Finset.univ : Finset ι) _, (hsum_m m).coeFn_toLp, hall]
    with x h1 h2 h3
  rw [h1, h2]
  exact Finset.sum_congr rfl fun idx hidx => h3 idx hidx

private lemma tendsto_setIntegral_ball_cont_mul_of_toLp [Fact ((1 : ℝ≥0∞) ≤ 2)]
    {R : ℝ} (b : Vec3 → ℝ) (hb : Continuous b)
    {u v : ℕ → Vec3 → ℝ} {u0 v0 : Vec3 → ℝ}
    (hu : ∀ m, MemLp (u m) 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hv : ∀ m, MemLp (v m) 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hu0 : MemLp u0 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hv0 : MemLp v0 2 (volume.restrict (Metric.ball (0 : Vec3) R)))
    (hut : Tendsto (fun m : ℕ => (hu m).toLp (u m)) atTop (nhds (hu0.toLp u0)))
    (hvt : Tendsto (fun m : ℕ => (hv m).toLp (v m)) atTop (nhds (hv0.toLp v0))) :
    Tendsto (fun m : ℕ => ∫ x in Metric.ball (0 : Vec3) R, b x * (u m x * v m x))
      atTop (nhds (∫ x in Metric.ball (0 : Vec3) R, b x * (u0 x * v0 x))) := by
  let μB := volume.restrict (Metric.ball (0 : Vec3) R)
  have hbu_t := tendsto_toLp_two_ball_cont_mul hb hut
  have hin_t := Filter.Tendsto.inner (𝕜 := ℝ) hbu_t hvt
  have hlim_eq :
      inner ℝ
        ((memLp_two_ball_cont_mul hb (Lp.memLp (hu0.toLp u0))).toLp
          (fun x => b x * ((hu0.toLp u0 : Lp ℝ 2 μB) : Vec3 → ℝ) x))
        (hv0.toLp v0) =
      ∫ x in Metric.ball (0 : Vec3) R, b x * (u0 x * v0 x) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_ball_cont_mul hb (Lp.memLp (hu0.toLp u0))).coeFn_toLp,
      hu0.coeFn_toLp, hv0.coeFn_toLp] with x hx1 hx2 hx3
    change inner ℝ (((memLp_two_ball_cont_mul hb (Lp.memLp (hu0.toLp u0))).toLp _ : Vec3 → ℝ) x)
      ((hv0.toLp v0 : Vec3 → ℝ) x) = _
    rw [hx1, hx2, hx3, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp only [RCLike.re_to_real]; ring
  rw [hlim_eq] at hin_t
  refine hin_t.congr' (Eventually.of_forall fun m => ?_)
  dsimp only
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_ball_cont_mul hb (Lp.memLp ((hu m).toLp (u m)))).coeFn_toLp,
    (hu m).coeFn_toLp, (hv m).coeFn_toLp] with x hx1 hx2 hx3
  change inner ℝ (((memLp_two_ball_cont_mul hb (Lp.memLp ((hu m).toLp (u m)))).toLp _ : Vec3 → ℝ) x)
    (((hv m).toLp (v m) : Vec3 → ℝ) x) = _
  rw [hx1, hx2, hx3, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
  simp only [RCLike.re_to_real]; ring

private lemma harmonic_spinor_cov_eq_zero_ae
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    (A : Fin 8)
    {φ : SpinorField3} {g : Fin 3 → SpinorField3}
    (hφ_L6 : ∀ r : Fin 8, MemLp (fun x : Vec3 => φ x r) 6 (volume : Measure Vec3))
    (hg_L2 : ∀ (j : Fin 3) (r : Fin 8), MemLp (fun x : Vec3 => g j x r) 2 (volume : Measure Vec3))
    (hweak_deriv : ∀ (j : Fin 3) (r : Fin 8) (ζ : Vec3 → ℝ),
      ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        (∫ x : Vec3, φ x r * pderiv3 j ζ x) = -∫ x : Vec3, g j x r * ζ x)
    (hdirac_ae : ∀ᵐ x : Vec3 ∂volume,
      ∑ i : Fin 3,
        (cliffGamma3 g0 x i).mulVec
          (g i x + (senWittenConnMat3 g0 k0 x i).mulVec
            ((Pi.single A (1 : ℝ) : Spinor8) + φ x)) = 0) :
    ∀ (j : Fin 3) (r : Fin 8),
      ∀ᵐ x : Vec3 ∂volume,
        g j x r +
          ((senWittenConnMat3 g0 k0 x j).mulVec
            ((Pi.single A (1 : ℝ) : Spinor8) + φ x)) r = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  obtain ⟨_, hc_E, hc_vol, _, _⟩ := contDiff_cholesky_all hg_smooth hvac.riemannian
  obtain ⟨c_vol, B, _, hcvol_pos, hB1, _, hvol_bds, hFEB_bds, _, _⟩ :=
    cholesky_uniform_and_perturbation_bounds (fun i j => (hg_smooth i j).continuous)
      hvac.riemannian hh_c0
  obtain ⟨hpderiv_vol, hdFE_bds, hΓ_bds⟩ :=
    cholesky_pderiv3_identities_and_bounds hg_smooth hvac.riemannian
  obtain ⟨hM_cd, hM_Lp⟩ := senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth
    hvac.riemannian hh_c0 hdh_L2 hdh_L3 hk_L2 hk_L3
  have hB_nn : 0 ≤ B := le_trans zero_le_one hB1
  let eA : Spinor8 := Pi.single A (1 : ℝ)
  let V : Fin 3 → SpinorField3 := fun j x =>
    g j x + (senWittenConnMat3 g0 k0 x j).mulVec (eA + φ x)
  let Vf : Fin 3 → SpinorField3 := fun a x =>
    ∑ i : Fin 3, choleskyE g0 x a i • V i x
  have hV_L2 : ∀ (j : Fin 3) (r : Fin 8), MemLp (fun x : Vec3 => V j x r) 2 volume := by
    intro j r
    have hmul_mem : MemLp
        (fun x : Vec3 => ∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * (eA s + φ x s))
        2 volume := by
      refine memLp_finsetSum Finset.univ fun s _ => ?_
      have h1 : MemLp (fun x : Vec3 => senWittenConnMat3 g0 k0 x j r s * eA s) 2 volume :=
        (hM_Lp j r s).1.mul_const (eA s)
      have h2 : MemLp (fun x : Vec3 => senWittenConnMat3 g0 k0 x j r s * φ x s) 2 volume :=
        memLp_two_mul_of_memLp_three_six (hM_Lp j r s).2 (hφ_L6 s)
      exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
        change senWittenConnMat3 g0 k0 x j r s * eA s + senWittenConnMat3 g0 k0 x j r s * φ x s =
          senWittenConnMat3 g0 k0 x j r s * (eA s + φ x s)
        ring)
    exact ((hg_L2 j r).add hmul_mem).ae_eq (Eventually.of_forall fun x => by
      rfl)
  have hVf_L2 : ∀ (a : Fin 3) (r : Fin 8), MemLp (fun x : Vec3 => Vf a x r) 2 volume := by
    intro a r
    have hsum := memLp_finsetSum Finset.univ fun i _ =>
      (memLp_two_bdd_mul3 hB_nn (hc_E a i).continuous.aestronglyMeasurable
        (fun x => (hFEB_bds x i a).2.1) (hV_L2 i r)).1
    exact hsum.ae_eq (Eventually.of_forall fun x => by
      change (∑ i : Fin 3, choleskyE g0 x a i * V i x r) = Vf a x r
      simp [Vf])
  have hcliffBiv_bd : ∀ (a b : Fin 3) (r s : Fin 8), |cliffBiv a b r s| ≤ 2 := by
    intro a b r s
    have hZ : |cliffBiv2Z a b r s| ≤ 4 := by revert a b r s; decide
    rw [cliffBiv_eq_half_map]
    simp only [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
      eq_intCast]
    have hR : |(cliffBiv2Z a b r s : ℝ)| ≤ 4 := by exact_mod_cast hZ
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hnester_cd : ∀ (i j : Fin 3) (r s : Fin 8),
      ContDiff ℝ 3 (fun x : Vec3 => nesterBiv3 g0 x i j r s) := by
    intro i j r s
    unfold nesterBiv3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      ((hc_E a i).mul (hc_E b j)).mul contDiff_const
  have hnester_bd : ∀ (i j : Fin 3) (r s : Fin 8) (x : Vec3),
      |nesterBiv3 g0 x i j r s| ≤ 18 * B ^ 2 := by
    intro i j r s x
    unfold nesterBiv3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc |∑ a : Fin 3, ∑ b : Fin 3, choleskyE g0 x a i * choleskyE g0 x b j * cliffBiv a b r s|
        ≤ ∑ a : Fin 3, ∑ b : Fin 3,
            |choleskyE g0 x a i| * |choleskyE g0 x b j| * |cliffBiv a b r s| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
          rw [abs_mul, abs_mul]
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, B * B * 2 := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have h1 : |choleskyE g0 x a i| * |choleskyE g0 x b j| ≤ B * B :=
            mul_le_mul (hFEB_bds x i a).2.1 (hFEB_bds x j b).2.1 (abs_nonneg _) hB_nn
          exact mul_le_mul h1 (hcliffBiv_bd a b r s) (abs_nonneg _) (by positivity)
      _ = 18 * B ^ 2 := by simp; ring
  have hgam_cd : ∀ (i : Fin 3) (r s : Fin 8),
      ContDiff ℝ 3 (fun x : Vec3 => cliffGamma3 g0 x i r s) := by
    intro i r s
    unfold cliffGamma3
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact ContDiff.sum fun a _ => (hc_E a i).mul contDiff_const
  -- Local integrability and ball-`L²` integrability of `φ` and `g`
  have hφ_ball2 : ∀ (R0 : ℝ) (r : Fin 8),
      MemLp (fun x : Vec3 => φ x r) 2 (volume.restrict (Metric.ball (0 : Vec3) R0)) := by
    intro R0 r
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R0)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact ((hφ_L6 r).restrict (Metric.ball (0 : Vec3) R0)).mono_exponent (by norm_num)
  have hφ_loc : ∀ r : Fin 8, LocallyIntegrable (fun x : Vec3 => φ x r) volume := by
    intro r; rw [locallyIntegrable_iff]; intro K hK
    obtain ⟨R_K, hK_sub⟩ := hK.isBounded.subset_ball (0 : Vec3)
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) (max R_K 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hi : IntegrableOn (fun x : Vec3 => φ x r) (Metric.ball (0 : Vec3) (max R_K 1)) volume :=
      ((hφ_L6 r).restrict (Metric.ball (0 : Vec3) (max R_K 1))).integrable (by norm_num)
    exact hi.mono_set (Set.Subset.trans hK_sub (Metric.ball_subset_ball (le_max_left _ _)))
  have hg_loc : ∀ (j : Fin 3) (r : Fin 8), LocallyIntegrable (fun x : Vec3 => g j x r) volume := by
    intro j r; rw [locallyIntegrable_iff]; intro K hK
    obtain ⟨R_K, hK_sub⟩ := hK.isBounded.subset_ball (0 : Vec3)
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) (max R_K 1))) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hi : IntegrableOn (fun x : Vec3 => g j x r) (Metric.ball (0 : Vec3) (max R_K 1)) volume :=
      ((hg_L2 j r).restrict (Metric.ball (0 : Vec3) (max R_K 1))).integrable one_le_two
    exact hi.mono_set (Set.Subset.trans hK_sub (Metric.ball_subset_ball (le_max_left _ _)))
  -- Step A: For each `n : ℕ` (`R = n + 1`), pass `m → ∞` in `nester_witten_vacuum_cutoff_integral`
  obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
  have hcutoff_id : ∀ n : ℕ,
      (∫ x : Vec3,
        radCutoff3 ((n : ℝ) + 1) x * volForm3 g0 x *
          ∑ a : Fin 3, dotProduct (Vf a x) (Vf a x)) =
      -∫ x : Vec3,
        volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
          ∑ j : Fin 3, dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)) := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    have h3R_pos : 0 < 3 * R := by positivity
    obtain ⟨hχ_cd, hχ_cpt, _, _, hχ_zero, hd1_zero, _, _, _⟩ := hrad_prop hR_pos
    let B3R : Set Vec3 := Metric.ball (0 : Vec3) (3 * R)
    have hχ_compl : ∀ x ∉ B3R, radCutoff3 R x = 0 := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
      exact hχ_zero x (by linarith)
    have hd1_compl : ∀ (i : Fin 3), ∀ x ∉ B3R, pderiv3 i (radCutoff3 R) x = 0 := by
      intro i x hx
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
      exact hd1_zero i x (Or.inr (by linarith))
    let εSeq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
    have hε_pos : ∀ m : ℕ, 0 < εSeq m := fun m => by dsimp [εSeq]; positivity
    let ψSeq : ℕ → SpinorField3 := fun m x r =>
      eA r + mollifyScalar3 (εSeq m) (fun y => φ y r) x
    have hψ_cd_top : ∀ (m : ℕ) (r : Fin 8), ContDiff ℝ (⊤ : ℕ∞) (fun x => ψSeq m x r) :=
      fun m r => contDiff_const.add (mollifyScalar3_contDiff (hε_pos m) (hφ_loc r))
    have hψ_cd2 : ∀ (m : ℕ) (r : Fin 8), ContDiff ℝ 2 (fun x => ψSeq m x r) :=
      fun m r => (hψ_cd_top m r).of_le (by simp)
    have hpderiv_ψ : ∀ (m : ℕ) (j : Fin 3) (r : Fin 8) (x : Vec3),
        pderivSpinor3 j (ψSeq m) x r =
          mollifyScalar3 (εSeq m) (fun y => g j y r) x := by
      intro m j r x
      unfold pderivSpinor3
      dsimp only [ψSeq]
      rw [pderiv3_add j (differentiableAt_const _)
        ((mollifyScalar3_contDiff (hε_pos m) (hφ_loc r)).differentiable (by simp) x),
        pderiv3_const, zero_add]
      exact pderiv3_mollifyScalar3_of_weakDeriv j (hε_pos m) (hφ_loc r) (hg_loc j r)
        (fun ζ hζ hζ_cpt => hweak_deriv j r ζ (hζ.of_le (by norm_num)) hζ_cpt) x
    have hψ_mem : ∀ (m : ℕ) (r : Fin 8),
        MemLp (fun x => ψSeq m x r) 2 (volume.restrict B3R) :=
      fun m r => memLp_two_ball_of_continuous (hψ_cd_top m r).continuous
    have hψ0_mem : ∀ r : Fin 8,
        MemLp (fun x => eA r + φ x r) 2 (volume.restrict B3R) :=
      fun r => (memLp_two_ball_of_continuous continuous_const).add (hφ_ball2 (3 * R) r)
    have hψ_tend : ∀ r : Fin 8,
        Tendsto (fun m : ℕ => (hψ_mem m r).toLp (fun x => ψSeq m x r))
          atTop (nhds ((hψ0_mem r).toLp (fun x => eA r + φ x r))) := by
      intro r
      refine tendsto_toLp_two_ball_of_sq (fun m => hψ_mem m r) (hψ0_mem r) ?_
      have ht := (tendsto_mollifyScalar3_l2_ball h3R_pos (hφ_loc r)
        ((hφ_ball2 (3 * R + 1) r).integrable_sq)).comp tendsto_inv_add_one_nhdsWithin_Ioi
      refine ht.congr' (Eventually.of_forall fun m => ?_)
      dsimp only [Function.comp_apply, ψSeq, εSeq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have hdψ_mem : ∀ (m : ℕ) (j : Fin 3) (r : Fin 8),
        MemLp (fun x => pderivSpinor3 j (ψSeq m) x r) 2 (volume.restrict B3R) :=
      fun m j r => memLp_two_ball_of_continuous
        (contDiff_pderiv3 (n := 0) j ((hψ_cd2 m r).of_le (by norm_num))).continuous
    have hg_B3R : ∀ (j : Fin 3) (r : Fin 8),
        MemLp (fun x => g j x r) 2 (volume.restrict B3R) :=
      fun j r => (hg_L2 j r).restrict B3R
    have hdψ_tend : ∀ (j : Fin 3) (r : Fin 8),
        Tendsto (fun m : ℕ => (hdψ_mem m j r).toLp (fun x => pderivSpinor3 j (ψSeq m) x r))
          atTop (nhds ((hg_B3R j r).toLp (fun x => g j x r))) := by
      intro j r
      refine tendsto_toLp_two_ball_of_sq (fun m => hdψ_mem m j r) (hg_B3R j r) ?_
      have ht := (tendsto_mollifyScalar3_l2_ball h3R_pos (hg_loc j r)
        (((hg_L2 j r).restrict (Metric.ball (0 : Vec3) (3 * R + 1))).integrable_sq)).comp
        tendsto_inv_add_one_nhdsWithin_Ioi
      refine ht.congr' (Eventually.of_forall fun m => ?_)
      dsimp only [Function.comp_apply, εSeq]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [← hpderiv_ψ m j r x]
    have hcov_cont : ∀ (m : ℕ) (j : Fin 3) (r : Fin 8),
        Continuous (fun x => senWittenCov3 g0 k0 (ψSeq m) x j r) := by
      intro m j r
      unfold senWittenCov3 pderivSpinor3
      exact (contDiff_pderiv3 (n := 0) j ((hψ_cd2 m r).of_le (by norm_num))).continuous.add
        (continuous_connMat_mulVec3 hM_cd (fun s => (hψ_cd2 m s).continuous) j r)
    have hcov_mem : ∀ (m : ℕ) (j : Fin 3) (r : Fin 8),
        MemLp (fun x => senWittenCov3 g0 k0 (ψSeq m) x j r) 2 (volume.restrict B3R) :=
      fun m j r => memLp_two_ball_of_continuous (hcov_cont m j r)
    have hV_B3R : ∀ (j : Fin 3) (r : Fin 8),
        MemLp (fun x => V j x r) 2 (volume.restrict B3R) :=
      fun j r => (hV_L2 j r).restrict B3R
    have hcov_tend : ∀ (j : Fin 3) (r : Fin 8),
        Tendsto (fun m : ℕ => (hcov_mem m j r).toLp (fun x => senWittenCov3 g0 k0 (ψSeq m) x j r))
          atTop (nhds ((hV_B3R j r).toLp (fun x => V j x r))) := by
      intro j r
      have hMψ_m : ∀ m : ℕ,
          MemLp (fun x => ∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * ψSeq m x s) 2
            (volume.restrict B3R) :=
        fun m => memLp_two_ball_of_continuous
          (continuous_connMat_mulVec3 hM_cd (fun s => (hψ_cd2 m s).continuous) j r)
      have hMψ_0 :
          MemLp (fun x => ∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * (eA s + φ x s)) 2
            (volume.restrict B3R) :=
        (memLp_finsetSum Finset.univ fun s _ =>
          memLp_two_ball_cont_mul (hM_cd j r s).continuous (hψ0_mem s)).ae_eq
          (Eventually.of_forall fun x => by simp)
      have hM_tend := tendsto_toLp_finsetSum_cont_mul_ball
        (fun s x => senWittenConnMat3 g0 k0 x j r s)
        (fun s => (hM_cd j r s).continuous)
        (fun m s => hψ_mem m s) hψ0_mem hMψ_m hMψ_0 hψ_tend
      have hadd := (hdψ_tend j r).add hM_tend
      have heq0 :
          (hg_B3R j r).toLp (fun x => g j x r) +
            hMψ_0.toLp (fun x => ∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * (eA s + φ x s)) =
          (hV_B3R j r).toLp (fun x => V j x r) := by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact Eventually.of_forall fun x => by
          dsimp only [Pi.add_apply, V, Matrix.mulVec, dotProduct]
      rw [heq0] at hadd
      refine hadd.congr' (Eventually.of_forall fun m => ?_)
      dsimp only
      rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
      exact Eventually.of_forall fun x => by
        dsimp only [Pi.add_apply, senWittenCov3, Matrix.mulVec, dotProduct]
    have hfcov_mem : ∀ (m : ℕ) (a : Fin 3) (r : Fin 8),
        MemLp (fun x => senWittenFrameCov3 g0 k0 (ψSeq m) x a r) 2 (volume.restrict B3R) :=
      fun m a r => memLp_two_ball_of_continuous
        (by
          have : (fun x => senWittenFrameCov3 g0 k0 (ψSeq m) x a r) =
              fun x => ∑ i : Fin 3, choleskyE g0 x a i * senWittenCov3 g0 k0 (ψSeq m) x i r := by
            ext x; simp [senWittenFrameCov3]
          rw [this]
          exact continuous_finsetSum Finset.univ fun i _ =>
            (hc_E a i).continuous.mul (hcov_cont m i r))
    have hVf_B3R : ∀ (a : Fin 3) (r : Fin 8),
        MemLp (fun x => Vf a x r) 2 (volume.restrict B3R) :=
      fun a r => (hVf_L2 a r).restrict B3R
    have hfcov_tend : ∀ (a : Fin 3) (r : Fin 8),
        Tendsto
          (fun m : ℕ => (hfcov_mem m a r).toLp (fun x => senWittenFrameCov3 g0 k0 (ψSeq m) x a r))
          atTop (nhds ((hVf_B3R a r).toLp (fun x => Vf a x r))) := by
      intro a r
      have hfc_m : ∀ m : ℕ,
          MemLp (fun x => ∑ i : Fin 3, choleskyE g0 x a i * senWittenCov3 g0 k0 (ψSeq m) x i r) 2
            (volume.restrict B3R) :=
        fun m => (hfcov_mem m a r).ae_eq (Eventually.of_forall fun x => by
          simp [senWittenFrameCov3])
      have hfc_0 :
          MemLp (fun x => ∑ i : Fin 3, choleskyE g0 x a i * V i x r) 2
            (volume.restrict B3R) :=
        (hVf_B3R a r).ae_eq (Eventually.of_forall fun x => by
          simp [Vf])
      have h1 := tendsto_toLp_finsetSum_cont_mul_ball
        (fun i x => choleskyE g0 x a i)
        (fun i => (hc_E a i).continuous)
        (fun m i => hcov_mem m i r)
        (fun i => hV_B3R i r)
        hfc_m hfc_0
        (fun i => hcov_tend i r)
      have heq0 :
          hfc_0.toLp (fun x => ∑ i : Fin 3, choleskyE g0 x a i * V i x r) =
          (hVf_B3R a r).toLp (fun x => Vf a x r) := by
        rw [MemLp.toLp_eq_toLp_iff]
        exact Eventually.of_forall fun x => by simp [Vf]
      rw [heq0] at h1
      refine h1.congr' (Eventually.of_forall fun m => ?_)
      dsimp only
      rw [MemLp.toLp_eq_toLp_iff]
      exact Eventually.of_forall fun x => by simp [senWittenFrameCov3]
    have hdirac_mem : ∀ (m : ℕ) (r : Fin 8),
        MemLp (fun x => senWittenDirac3 g0 k0 (ψSeq m) x r) 2 (volume.restrict B3R) :=
      fun m r => memLp_two_ball_of_continuous
        (by
          have : (fun x => senWittenDirac3 g0 k0 (ψSeq m) x r) =
              fun x => ∑ i : Fin 3, ∑ s : Fin 8,
                cliffGamma3 g0 x i r s * senWittenCov3 g0 k0 (ψSeq m) x i s := by
            ext x; simp [senWittenDirac3, Matrix.mulVec, dotProduct]
          rw [this]
          exact continuous_finsetSum Finset.univ fun i _ =>
            continuous_finsetSum Finset.univ fun s _ =>
              (hgam_cd i r s).continuous.mul (hcov_cont m i s))
    have hdirac0_mem : ∀ r : Fin 8,
        MemLp (fun _ : Vec3 => (0 : ℝ)) 2 (volume.restrict B3R) :=
      fun _ => MemLp.zero
    have hdirac_tend : ∀ r : Fin 8,
        Tendsto
          (fun m : ℕ => (hdirac_mem m r).toLp (fun x => senWittenDirac3 g0 k0 (ψSeq m) x r))
          atTop (nhds ((hdirac0_mem r).toLp (fun _ => 0))) := by
      intro r
      have hDm : ∀ m : ℕ,
          MemLp (fun x => ∑ p : Fin 3 × Fin 8,
            cliffGamma3 g0 x p.1 r p.2 * senWittenCov3 g0 k0 (ψSeq m) x p.1 p.2) 2
            (volume.restrict B3R) :=
        fun m => (hdirac_mem m r).ae_eq (Eventually.of_forall fun x => by
          simp [senWittenDirac3, Matrix.mulVec, dotProduct, Fintype.sum_prod_type])
      have hD0_mem :
          MemLp (fun x => ∑ p : Fin 3 × Fin 8, cliffGamma3 g0 x p.1 r p.2 * V p.1 x p.2) 2
            (volume.restrict B3R) :=
        (memLp_finsetSum (Finset.univ : Finset (Fin 3 × Fin 8)) fun p _ =>
          memLp_two_ball_cont_mul (hgam_cd p.1 r p.2).continuous (hV_B3R p.1 p.2)).ae_eq
          (Eventually.of_forall fun x => by simp)
      have h1 := tendsto_toLp_finsetSum_cont_mul_ball
        (fun (p : Fin 3 × Fin 8) x => cliffGamma3 g0 x p.1 r p.2)
        (fun p => (hgam_cd p.1 r p.2).continuous)
        (fun m p => hcov_mem m p.1 p.2)
        (fun p => hV_B3R p.1 p.2)
        hDm hD0_mem
        (fun p => hcov_tend p.1 p.2)
      have heq0 :
          hD0_mem.toLp
            (fun x => ∑ p : Fin 3 × Fin 8, cliffGamma3 g0 x p.1 r p.2 * V p.1 x p.2) =
          (hdirac0_mem r).toLp (fun _ => 0) := by
        rw [MemLp.toLp_eq_toLp_iff]
        filter_upwards [ae_restrict_of_ae hdirac_ae] with x hx
        have hxr := congrFun hx r
        simpa [V, Matrix.mulVec, dotProduct, Fintype.sum_prod_type] using hxr
      rw [heq0] at h1
      refine h1.congr' (Eventually.of_forall fun m => ?_)
      dsimp only
      rw [MemLp.toLp_eq_toLp_iff]
      exact Eventually.of_forall fun x => by
        simp [senWittenDirac3, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    have hnester_mem : ∀ (m : ℕ) (i j : Fin 3) (r : Fin 8),
        MemLp (fun x => ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r) 2
          (volume.restrict B3R) :=
      fun m i j r => memLp_two_ball_of_continuous
        (by
          have : (fun x => ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r) =
              fun x => ∑ s : Fin 8, nesterBiv3 g0 x i j r s * senWittenCov3 g0 k0 (ψSeq m) x j s :=
            rfl
          rw [this]
          exact continuous_finsetSum Finset.univ fun s _ =>
            (hnester_cd i j r s).continuous.mul (hcov_cont m j s))
    have hnester0_mem : ∀ (i j : Fin 3) (r : Fin 8),
        MemLp (fun x => ((nesterBiv3 g0 x i j).mulVec (V j x)) r) 2 (volume.restrict B3R) :=
      fun i j r =>
        (memLp_finsetSum Finset.univ fun s _ =>
          memLp_two_ball_cont_mul (hnester_cd i j r s).continuous (hV_B3R j s)).ae_eq
          (Eventually.of_forall fun x => by
            change (∑ s : Fin 8, nesterBiv3 g0 x i j r s * V j x s) =
              ((nesterBiv3 g0 x i j).mulVec (V j x)) r
            rfl)
    have hnester_tend : ∀ (i j : Fin 3) (r : Fin 8),
        Tendsto
          (fun m : ℕ =>
            (hnester_mem m i j r).toLp
              (fun x => ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r))
          atTop
          (nhds ((hnester0_mem i j r).toLp (fun x => ((nesterBiv3 g0 x i j).mulVec (V j x)) r))) :=
      fun i j r =>
        tendsto_toLp_finsetSum_cont_mul_ball
          (fun s x => nesterBiv3 g0 x i j r s)
          (fun s => (hnester_cd i j r s).continuous)
          (fun m s => hcov_mem m j s)
          (fun s => hV_B3R j s)
          (fun m => hnester_mem m i j r)
          (hnester0_mem i j r)
          (fun s => hcov_tend j s)
    -- Pass `m → ∞` in both sides of `nester_witten_vacuum_cutoff_integral`
    have hlhs_m :
        Tendsto
          (fun m : ℕ =>
            ∫ x : Vec3,
              radCutoff3 R x * volForm3 g0 x *
                ((∑ a : Fin 3,
                    dotProduct (senWittenFrameCov3 g0 k0 (ψSeq m) x a)
                      (senWittenFrameCov3 g0 k0 (ψSeq m) x a)) -
                 dotProduct (senWittenDirac3 g0 k0 (ψSeq m) x)
                   (senWittenDirac3 g0 k0 (ψSeq m) x)))
          atTop
          (nhds (∫ x : Vec3,
            radCutoff3 R x * volForm3 g0 x *
              ∑ a : Fin 3, dotProduct (Vf a x) (Vf a x))) := by
      have hb_cont : Continuous (fun x : Vec3 => radCutoff3 R x * volForm3 g0 x) :=
        hχ_cd.continuous.mul hc_vol.continuous
      have hfc_ar : ∀ (a : Fin 3) (r : Fin 8),
          Tendsto
            (fun m : ℕ =>
              ∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) *
                (senWittenFrameCov3 g0 k0 (ψSeq m) x a r *
                 senWittenFrameCov3 g0 k0 (ψSeq m) x a r))
            atTop
            (nhds (∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) *
              (Vf a x r * Vf a x r))) :=
        fun a r => tendsto_setIntegral_ball_cont_mul_of_toLp _ hb_cont
          (fun m => hfcov_mem m a r) (fun m => hfcov_mem m a r)
          (hVf_B3R a r) (hVf_B3R a r) (hfcov_tend a r) (hfcov_tend a r)
      have hd_r : ∀ r : Fin 8,
          Tendsto
            (fun m : ℕ =>
              ∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) *
                (senWittenDirac3 g0 k0 (ψSeq m) x r *
                 senWittenDirac3 g0 k0 (ψSeq m) x r))
            atTop (nhds 0) := by
        intro r
        have ht := tendsto_setIntegral_ball_cont_mul_of_toLp _ hb_cont
          (fun m => hdirac_mem m r) (fun m => hdirac_mem m r)
          (hdirac0_mem r) (hdirac0_mem r) (hdirac_tend r) (hdirac_tend r)
        simpa using ht
      have hcomb := (tendsto_finsetSum Finset.univ fun a _ =>
        tendsto_finsetSum Finset.univ fun r _ => hfc_ar a r).sub
        (tendsto_finsetSum Finset.univ fun r _ => hd_r r)
      simp only [Finset.sum_const_zero, sub_zero] at hcomb
      have hlim_eq :
          (∑ a : Fin 3, ∑ r : Fin 8,
            ∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) * (Vf a x r * Vf a x r)) =
          ∫ x : Vec3, radCutoff3 R x * volForm3 g0 x *
            ∑ a : Fin 3, dotProduct (Vf a x) (Vf a x) := by
        have hint_ar : ∀ (a : Fin 3) (r : Fin 8),
            Integrable (fun x : Vec3 =>
              (radCutoff3 R x * volForm3 g0 x) * (Vf a x r * Vf a x r)) volume := by
          intro a r
          exact ((memLp_two_bdd_mul3 (mul_nonneg zero_le_one hB_nn)
            hb_cont.aestronglyMeasurable
            (fun x => by
              rw [abs_mul, abs_of_nonneg ((hrad_prop hR_pos).2.2.1 x).1,
                abs_of_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
              exact mul_le_mul ((hrad_prop hR_pos).2.2.1 x).2 (hvol_bds x).2
                (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1) zero_le_one)
            (hVf_L2 a r)).1.integrable_mul (hVf_L2 a r)).congr
            (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
        have hset_eq : ∀ (a : Fin 3) (r : Fin 8),
            (∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) * (Vf a x r * Vf a x r)) =
            ∫ x : Vec3, (radCutoff3 R x * volForm3 g0 x) * (Vf a x r * Vf a x r) :=
          fun a r => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [hχ_compl x hx]; ring
        simp_rw [hset_eq, ← integral_finsetSum Finset.univ (fun r _ => hint_ar _ r),
          ← integral_finsetSum Finset.univ (fun a _ =>
            integrable_finsetSum Finset.univ fun r _ => hint_ar a r)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [dotProduct]
        simp only [Finset.mul_sum]
      rw [hlim_eq] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun m => ?_)
      dsimp only
      have hint_fc : ∀ (a : Fin 3) (r : Fin 8),
          Integrable (fun x : Vec3 =>
            (radCutoff3 R x * volForm3 g0 x) *
              (senWittenFrameCov3 g0 k0 (ψSeq m) x a r *
               senWittenFrameCov3 g0 k0 (ψSeq m) x a r)) volume := by
        intro a r
        have hcont : Continuous (fun x => senWittenFrameCov3 g0 k0 (ψSeq m) x a r) := by
          have : (fun x => senWittenFrameCov3 g0 k0 (ψSeq m) x a r) =
              fun x => ∑ i : Fin 3, choleskyE g0 x a i * senWittenCov3 g0 k0 (ψSeq m) x i r := by
            ext x; simp [senWittenFrameCov3]
          rw [this]
          exact continuous_finsetSum Finset.univ fun i _ =>
            (hc_E a i).continuous.mul (hcov_cont m i r)
        exact (hb_cont.mul (hcont.mul hcont)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
            change (radCutoff3 R x * volForm3 g0 x) * _ = 0
            rw [image_eq_zero_of_notMem_tsupport hx]; ring)
      have hint_d : ∀ r : Fin 8,
          Integrable (fun x : Vec3 =>
            (radCutoff3 R x * volForm3 g0 x) *
              (senWittenDirac3 g0 k0 (ψSeq m) x r *
               senWittenDirac3 g0 k0 (ψSeq m) x r)) volume := by
        intro r
        have hcont : Continuous (fun x => senWittenDirac3 g0 k0 (ψSeq m) x r) := by
          have : (fun x => senWittenDirac3 g0 k0 (ψSeq m) x r) =
              fun x => ∑ i : Fin 3, ∑ s : Fin 8,
                cliffGamma3 g0 x i r s * senWittenCov3 g0 k0 (ψSeq m) x i s := by
            ext x; simp [senWittenDirac3, Matrix.mulVec, dotProduct]
          rw [this]
          exact continuous_finsetSum Finset.univ fun i _ =>
            continuous_finsetSum Finset.univ fun s _ =>
              (hgam_cd i r s).continuous.mul (hcov_cont m i s)
        exact (hb_cont.mul (hcont.mul hcont)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro hχ_cpt.isCompact fun x hx => by
            change (radCutoff3 R x * volForm3 g0 x) * _ = 0
            rw [image_eq_zero_of_notMem_tsupport hx]; ring)
      have hset_fc : ∀ (a : Fin 3) (r : Fin 8),
          (∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) *
            (senWittenFrameCov3 g0 k0 (ψSeq m) x a r *
             senWittenFrameCov3 g0 k0 (ψSeq m) x a r)) =
          ∫ x : Vec3, (radCutoff3 R x * volForm3 g0 x) *
            (senWittenFrameCov3 g0 k0 (ψSeq m) x a r *
             senWittenFrameCov3 g0 k0 (ψSeq m) x a r) :=
        fun a r => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hχ_compl x hx]; ring
      have hset_d : ∀ r : Fin 8,
          (∫ x in B3R, (radCutoff3 R x * volForm3 g0 x) *
            (senWittenDirac3 g0 k0 (ψSeq m) x r *
             senWittenDirac3 g0 k0 (ψSeq m) x r)) =
          ∫ x : Vec3, (radCutoff3 R x * volForm3 g0 x) *
            (senWittenDirac3 g0 k0 (ψSeq m) x r *
             senWittenDirac3 g0 k0 (ψSeq m) x r) :=
        fun r => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hχ_compl x hx]; ring
      simp_rw [hset_fc, hset_d,
        ← integral_finsetSum Finset.univ (fun r _ => hint_fc _ r),
        ← integral_finsetSum Finset.univ (fun a _ =>
          integrable_finsetSum Finset.univ fun r _ => hint_fc a r),
        ← integral_finsetSum Finset.univ (fun r _ => hint_d r)]
      rw [← integral_sub
        (integrable_finsetSum Finset.univ fun a _ =>
          integrable_finsetSum Finset.univ fun r _ => hint_fc a r)
        (integrable_finsetSum Finset.univ fun r _ => hint_d r)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [dotProduct]
      simp only [mul_sub, Finset.mul_sum]
    have hrhs_m :
        Tendsto
          (fun m : ℕ =>
            -∫ x : Vec3,
              volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
                nesterVec3 g0 k0 (ψSeq m) x i)
          atTop
          (nhds (-∫ x : Vec3,
            volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
              ∑ j : Fin 3, dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)))) := by
      refine Filter.Tendsto.neg ?_
      have hd1_cont : ∀ i : Fin 3, Continuous (pderiv3 i (radCutoff3 R)) :=
        fun i => (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
      have hb_i : ∀ i : Fin 3, Continuous (fun x : Vec3 => volForm3 g0 x * pderiv3 i (radCutoff3 R) x) :=
        fun i => hc_vol.continuous.mul (hd1_cont i)
      have hijr : ∀ (i j : Fin 3) (r : Fin 8),
          Tendsto
            (fun m : ℕ =>
              ∫ x in B3R, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
                (ψSeq m x r *
                 ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r))
            atTop
            (nhds (∫ x in B3R, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
              ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r))) :=
        fun i j r => tendsto_setIntegral_ball_cont_mul_of_toLp _ (hb_i i)
          (fun m => hψ_mem m r) (fun m => hnester_mem m i j r)
          (hψ0_mem r) (hnester0_mem i j r) (hψ_tend r) (hnester_tend i j r)
      have hcomb := tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ =>
          tendsto_finsetSum Finset.univ fun r _ => hijr i j r
      have hlim_eq :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8,
            ∫ x in B3R, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
              ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r)) =
          ∫ x : Vec3, volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
            ∑ j : Fin 3, dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)) := by
        have hint0 : ∀ (i j : Fin 3) (r : Fin 8),
            Integrable (fun x : Vec3 =>
              (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
                ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r)) volume := by
          intro i j r
          have hsub : IntegrableOn (fun x : Vec3 =>
              (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
                ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r)) B3R volume :=
            ((memLp_two_ball_cont_mul (hb_i i) (hψ0_mem r)).integrable_mul
              (hnester0_mem i j r)).congr (Eventually.of_forall fun x => by
                dsimp only [Pi.mul_apply]; ring)
          have h1 : Integrable (B3R.indicator fun x : Vec3 =>
              (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
                ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r)) volume :=
            hsub.integrable_indicator measurableSet_ball
          refine h1.congr (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ B3R
          · exact Set.indicator_of_mem hx _
          · dsimp only
            rw [Set.indicator_of_notMem hx, hd1_compl i x hx]; ring
        have hset0 : ∀ (i j : Fin 3) (r : Fin 8),
            (∫ x in B3R, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
              ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r)) =
            ∫ x : Vec3, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
              ((eA r + φ x r) * ((nesterBiv3 g0 x i j).mulVec (V j x)) r) :=
          fun i j r => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
            rw [hd1_compl i x hx]; ring
        simp_rw [hset0, ← integral_finsetSum Finset.univ (fun r _ => hint0 _ _ r),
          ← integral_finsetSum Finset.univ (fun j _ =>
            integrable_finsetSum Finset.univ fun r _ => hint0 _ j r),
          ← integral_finsetSum Finset.univ (fun i _ =>
            integrable_finsetSum Finset.univ fun j _ =>
              integrable_finsetSum Finset.univ fun r _ => hint0 i j r)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only [dotProduct, Pi.add_apply]
        simp only [Finset.mul_sum, mul_assoc]
      rw [hlim_eq] at hcomb
      refine hcomb.congr' (Eventually.of_forall fun m => ?_)
      dsimp only
      have hd1_cpt : ∀ i : Fin 3, HasCompactSupport (pderiv3 i (radCutoff3 R)) :=
        fun i => HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact hd1_zero i x (Or.inr hx)
      have hint_m : ∀ (i j : Fin 3) (r : Fin 8),
          Integrable (fun x : Vec3 =>
            (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
              (ψSeq m x r *
               ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r)) volume := by
        intro i j r
        have hcont : Continuous (fun x =>
            ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r) := by
          have : (fun x => ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r) =
              fun x => ∑ s : Fin 8, nesterBiv3 g0 x i j r s * senWittenCov3 g0 k0 (ψSeq m) x j s :=
            rfl
          rw [this]
          exact continuous_finsetSum Finset.univ fun s _ =>
            (hnester_cd i j r s).continuous.mul (hcov_cont m j s)
        exact ((hb_i i).mul ((hψ_cd_top m r).continuous.mul hcont)).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (hd1_cpt i).isCompact fun x hx => by
            change (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) * _ = 0
            rw [image_eq_zero_of_notMem_tsupport hx]; ring)
      have hset_m : ∀ (i j : Fin 3) (r : Fin 8),
          (∫ x in B3R, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
            (ψSeq m x r *
             ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r)) =
          ∫ x : Vec3, (volForm3 g0 x * pderiv3 i (radCutoff3 R) x) *
            (ψSeq m x r *
             ((nesterBiv3 g0 x i j).mulVec (senWittenCov3 g0 k0 (ψSeq m) x j)) r) :=
        fun i j r => setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [hd1_compl i x hx]; ring
      simp_rw [hset_m, ← integral_finsetSum Finset.univ (fun r _ => hint_m _ _ r),
        ← integral_finsetSum Finset.univ (fun j _ =>
          integrable_finsetSum Finset.univ fun r _ => hint_m _ j r),
        ← integral_finsetSum Finset.univ (fun i _ =>
          integrable_finsetSum Finset.univ fun j _ =>
            integrable_finsetSum Finset.univ fun r _ => hint_m i j r)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [nesterVec3, dotProduct]
      simp only [Finset.mul_sum, mul_assoc]
    have hnw_eq : ∀ m : ℕ,
        (∫ x : Vec3,
          radCutoff3 R x * volForm3 g0 x *
            ((∑ a : Fin 3,
                dotProduct (senWittenFrameCov3 g0 k0 (ψSeq m) x a)
                  (senWittenFrameCov3 g0 k0 (ψSeq m) x a)) -
             dotProduct (senWittenDirac3 g0 k0 (ψSeq m) x)
               (senWittenDirac3 g0 k0 (ψSeq m) x))) =
        -∫ x : Vec3,
          volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
            nesterVec3 g0 k0 (ψSeq m) x i :=
      fun m => nester_witten_vacuum_cutoff_integral hg_smooth
        (fun i j => (hk_smooth i j).of_le (by norm_num)) hvac (hψ_cd2 m)
        (hχ_cd.of_le (by simp)) hχ_cpt
    exact tendsto_nhds_unique hlhs_m (by simpa [← hnw_eq] using hrhs_m)
  -- Step B: Pass `n → ∞` (`R = n + 1 → ∞`) on the RHS of `hcutoff_id`
  have hSdg_L2 : MemLp
      (fun x : Vec3 => ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|)
      2 volume :=
    memLp_finsetSum Finset.univ fun k _ =>
      memLp_finsetSum Finset.univ fun p _ =>
        memLp_finsetSum Finset.univ fun q _ => (hdh_L2 k p q).norm
  let W : Fin 3 → Fin 3 → Fin 8 → Vec3 → ℝ := fun i j s x =>
    volForm3 g0 x * nesterBiv3 g0 x i j A s
  have hW_cd : ∀ (i j : Fin 3) (s : Fin 8), ContDiff ℝ 3 (W i j s) :=
    fun i j s => hc_vol.mul (hnester_cd i j A s)
  have hW_anti : ∀ (i j : Fin 3) (s : Fin 8) (x : Vec3), W j i s x = -W i j s x := by
    intro i j s x
    dsimp only [W]
    have h := congrFun (congrFun (nesterBiv3_antisymm g0 x i j) A) s
    simp only [Matrix.neg_apply] at h
    rw [h]; ring
  have hdW_L2 : ∀ (i j : Fin 3) (s : Fin 8), MemLp (pderiv3 j (W i j s)) 2 volume := by
    intro i j s
    have hmeas : AEStronglyMeasurable (pderiv3 j (W i j s)) volume :=
      (contDiff_pderiv3 (n := 0) j ((hW_cd i j s).of_le (by norm_num))).continuous.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
    let CW : ℝ := 500 * B ^ 5
    refine (hSdg_L2.integrable_sq.const_mul (CW ^ 2)).mono' (hmeas.norm.pow 2)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_eq_abs]
    let Sx : ℝ := ∑ k : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|
    have hSx_nn : 0 ≤ Sx :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdvol_bd : |pderiv3 j (volForm3 g0) x| ≤ (27 / 2) * B ^ 2 * Sx := by
      rw [hpderiv_vol j x, abs_mul,
        abs_of_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
      have h1 : |∑ m : Fin 3, christoffel3 g0 x m j m| ≤ 3 * ((9 / 2) * B * Sx) := by
        calc |∑ m : Fin 3, christoffel3 g0 x m j m|
            ≤ ∑ m : Fin 3, |christoffel3 g0 x m j m| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m : Fin 3, ((9 / 2) * B * Sx) :=
              Finset.sum_le_sum fun m _ => hΓ_bds x B (fun p q => (hFEB_bds x p q).2.2) m j m
          _ = 3 * ((9 / 2) * B * Sx) := by simp
      calc volForm3 g0 x * |∑ m : Fin 3, christoffel3 g0 x m j m|
          ≤ B * (3 * ((9 / 2) * B * Sx)) :=
            mul_le_mul (hvol_bds x).2 h1 (abs_nonneg _) hB_nn
        _ = (27 / 2) * B ^ 2 * Sx := by ring
    have hdE_le : ∀ (a l : Fin 3), |pderiv3 j (fun y => choleskyE g0 y a l) x| ≤ 3 * B ^ 3 * Sx := by
      intro a l
      have hle_j : (∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 j (fun y => g0 y p q) x|) ≤ Sx :=
        Finset.single_le_sum
          (f := fun k : Fin 3 => ∑ p : Fin 3, ∑ q : Fin 3, |pderiv3 k (fun y => g0 y p q) x|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      exact le_trans (hdFE_bds j x B hB1 (hFEB_bds x) l a).2
        (mul_le_mul_of_nonneg_left hle_j (by positivity))
    have hdN_bd : |pderiv3 j (fun y => nesterBiv3 g0 y i j A s) x| ≤ 108 * B ^ 4 * Sx := by
      have hN_eq : (fun y : Vec3 => nesterBiv3 g0 y i j A s) =
          fun y => ∑ a : Fin 3, ∑ b : Fin 3,
            cliffBiv a b A s * (choleskyE g0 y a i * choleskyE g0 y b j) := by
        ext y; unfold nesterBiv3
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hp_ab : ∀ a b : Fin 3,
          pderiv3 j (fun y => cliffBiv a b A s * (choleskyE g0 y a i * choleskyE g0 y b j)) x =
            cliffBiv a b A s *
              (pderiv3 j (fun y => choleskyE g0 y a i) x * choleskyE g0 x b j +
               choleskyE g0 x a i * pderiv3 j (fun y => choleskyE g0 y b j) x) := by
        intro a b
        have hd1 := (hc_E a i).differentiable (by norm_num) x
        have hd2 := (hc_E b j).differentiable (by norm_num) x
        exact (pderiv3_const_mul j (cliffBiv a b A s)
          (f := fun y => choleskyE g0 y a i * choleskyE g0 y b j) (hd1.mul hd2)).trans
          (by rw [pderiv3_mul j (f := fun y => choleskyE g0 y a i)
            (g := fun y => choleskyE g0 y b j) hd1 hd2])
      have hsum_pderiv :
          pderiv3 j (fun y => nesterBiv3 g0 y i j A s) x =
            ∑ a : Fin 3, ∑ b : Fin 3,
              cliffBiv a b A s *
                (pderiv3 j (fun y => choleskyE g0 y a i) x * choleskyE g0 x b j +
                 choleskyE g0 x a i * pderiv3 j (fun y => choleskyE g0 y b j) x) := by
        rw [hN_eq]
        refine (pderiv3_finsetSum Finset.univ
          (fun a y => ∑ b : Fin 3, cliffBiv a b A s * (choleskyE g0 y a i * choleskyE g0 y b j))
          j x (fun a _ => DifferentiableAt.fun_sum fun b _ =>
            (((hc_E a i).differentiable (by norm_num) x).mul
              ((hc_E b j).differentiable (by norm_num) x)).const_mul _)).trans ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (pderiv3_finsetSum Finset.univ
          (fun b y => cliffBiv a b A s * (choleskyE g0 y a i * choleskyE g0 y b j))
          j x (fun b _ =>
            (((hc_E a i).differentiable (by norm_num) x).mul
              ((hc_E b j).differentiable (by norm_num) x)).const_mul _)).trans ?_
        exact Finset.sum_congr rfl fun b _ => hp_ab a b
      rw [hsum_pderiv]
      calc |∑ a : Fin 3, ∑ b : Fin 3,
              cliffBiv a b A s *
                (pderiv3 j (fun y => choleskyE g0 y a i) x * choleskyE g0 x b j +
                 choleskyE g0 x a i * pderiv3 j (fun y => choleskyE g0 y b j) x)|
          ≤ ∑ a : Fin 3, ∑ b : Fin 3,
              |cliffBiv a b A s| *
                (|pderiv3 j (fun y => choleskyE g0 y a i) x| * |choleskyE g0 x b j| +
                 |choleskyE g0 x a i| * |pderiv3 j (fun y => choleskyE g0 y b j) x|) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun a _ => ?_)
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun b _ => ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul, abs_mul]
        _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, 2 * ((3 * B ^ 3 * Sx) * B + B * (3 * B ^ 3 * Sx)) := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            refine mul_le_mul (hcliffBiv_bd a b A s) ?_ (by positivity) (by norm_num)
            exact add_le_add
              (mul_le_mul (hdE_le a i) (hFEB_bds x j b).2.1 (abs_nonneg _) (by positivity))
              (mul_le_mul (hFEB_bds x i a).2.1 (hdE_le b j) (abs_nonneg _) hB_nn)
        _ = 108 * B ^ 4 * Sx := by simp; ring
    have hdW_pt : |pderiv3 j (W i j s) x| ≤ CW * Sx := by
      dsimp only [W]
      rw [pderiv3_mul j (hc_vol.differentiable (by norm_num) x)
        ((hnester_cd i j A s).differentiable (by norm_num) x)]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
      have h1 : |pderiv3 j (volForm3 g0) x| * |nesterBiv3 g0 x i j A s| ≤
          ((27 / 2) * B ^ 2 * Sx) * (18 * B ^ 2) :=
        mul_le_mul hdvol_bd (hnester_bd i j A s x) (abs_nonneg _) (by positivity)
      have h2 : volForm3 g0 x * |pderiv3 j (fun y => nesterBiv3 g0 y i j A s) x| ≤
          B * (108 * B ^ 4 * Sx) :=
        mul_le_mul (hvol_bds x).2 hdN_bd (abs_nonneg _) hB_nn
      have hB45 : B ^ 4 ≤ B ^ 5 := by
        calc B ^ 4 = B ^ 4 * 1 := (mul_one _).symm
          _ ≤ B ^ 4 * B := mul_le_mul_of_nonneg_left hB1 (by positivity)
          _ = B ^ 5 := by ring
      have hB45_Sx : B ^ 4 * Sx ≤ B ^ 5 * Sx := mul_le_mul_of_nonneg_right hB45 hSx_nn
      have hB5_nn : 0 ≤ B ^ 5 * Sx := mul_nonneg (by positivity) hSx_nn
      dsimp only [CW]
      linarith
    calc |pderiv3 j (W i j s) x| ^ 2
        ≤ (CW * Sx) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdW_pt 2
      _ = CW ^ 2 * Sx ^ 2 := by ring
  -- Piece 1 (`φ` on left, `V j` on right)
  have hP1 : Tendsto
      (fun n : ℕ =>
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
          ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
            (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s)))
      atTop (nhds 0) := by
    have ht : ∀ (i j : Fin 3) (r s : Fin 8),
        Tendsto
          (fun n : ℕ =>
            ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s)))
          atTop (nhds 0) := by
      intro i j r s
      have hψ_mem : MemLp (fun x : Vec3 => volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s) 2 volume :=
        (memLp_two_bdd_mul3 (b := fun x => volForm3 g0 x * nesterBiv3 g0 x i j r s)
          (C := B * (18 * B ^ 2)) (by positivity)
          (hc_vol.continuous.mul (hnester_cd i j r s).continuous).aestronglyMeasurable
          (fun x => by
            rw [abs_mul, abs_of_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
            exact mul_le_mul (hvol_bds x).2 (hnester_bd i j r s x) (abs_nonneg _) hB_nn)
          (hV_L2 j s)).1
      exact tendsto_annulus_cutoff_pderiv_l6_l2_zero i (hφ_L6 r) hψ_mem
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum Finset.univ fun r _ =>
          tendsto_finsetSum Finset.univ fun s _ => ht i j r s
  -- Piece 2 (`eA` on left, `(M_j φ)` on right)
  have hP2 : Tendsto
      (fun n : ℕ =>
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
          ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
            (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q)))
      atTop (nhds 0) := by
    have ht : ∀ (i j : Fin 3) (s q : Fin 8),
        Tendsto
          (fun n : ℕ =>
            ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q)))
          atTop (nhds 0) := by
      intro i j s q
      have hψ_mem : MemLp (fun x : Vec3 => W i j s x * senWittenConnMat3 g0 k0 x j s q) 2 volume :=
        (memLp_two_bdd_mul3 (b := W i j s) (C := B * (18 * B ^ 2)) (by positivity)
          (hW_cd i j s).continuous.aestronglyMeasurable
          (fun x => by
            dsimp only [W]
            rw [abs_mul, abs_of_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
            exact mul_le_mul (hvol_bds x).2 (hnester_bd i j A s x) (abs_nonneg _) hB_nn)
          (hM_Lp j s q).1).1
      exact tendsto_annulus_cutoff_pderiv_l6_l2_zero i (hφ_L6 q) hψ_mem
    simpa using tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ =>
        tendsto_finsetSum Finset.univ fun s _ =>
          tendsto_finsetSum Finset.univ fun q _ => ht i j s q
  -- Piece 3 (`eA` on left, `g j` on right, via distributional IBP + `(∂_j ∂_i χ) W_{ij} = 0`)
  have hP3 : Tendsto
      (fun n : ℕ =>
        ∑ j : Fin 3, ∑ s : Fin 8,
          ∫ x : Vec3, g j x s *
            (∑ i : Fin 3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x * W i j s x))
      atTop (nhds 0) := by
    have hP3_ibp_tend : Tendsto
        (fun n : ℕ =>
          -∑ s : Fin 8, ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ x : Vec3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              (φ x s * pderiv3 j (W i j s) x))
        atTop (nhds 0) := by
      have ht := tendsto_finsetSum Finset.univ fun s _ =>
        tendsto_finsetSum Finset.univ fun i _ =>
          tendsto_finsetSum Finset.univ fun j _ =>
            tendsto_annulus_cutoff_pderiv_l6_l2_zero i (hφ_L6 s) (hdW_L2 i j s)
      simpa using ht.neg
    refine hP3_ibp_tend.congr' (Eventually.of_forall fun n => ?_)
    dsimp only
    let R : ℝ := (n : ℝ) + 1
    have hR_pos : 0 < R := by dsimp [R]; positivity
    obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, hd2_zero, _⟩ := hrad_prop hR_pos
    let ζ : Fin 3 → Fin 8 → Vec3 → ℝ := fun j s x =>
      ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x
    have hζ_cd1 : ∀ (j : Fin 3) (s : Fin 8), ContDiff ℝ 1 (ζ j s) := by
      intro j s
      exact ContDiff.sum fun i _ =>
        (contDiff_pderiv3 (n := 1) i (hχ_cd.of_le (by simp))).mul
          ((hW_cd i j s).of_le (by norm_num))
    have hζ_cpt : ∀ (j : Fin 3) (s : Fin 8), HasCompactSupport (ζ j s) := by
      intro j s
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (2 * R)) fun x hx => ?_
      simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      dsimp only [ζ]
      exact Finset.sum_eq_zero fun i _ => by rw [hd1_zero i x (Or.inr hx), zero_mul]
    have hjs_ibp : ∀ (j : Fin 3) (s : Fin 8),
        (∫ x : Vec3, g j x s * ζ j s x) = -∫ x : Vec3, φ x s * pderiv3 j (ζ j s) x := by
      intro j s
      have h := hweak_deriv j s (ζ j s) (hζ_cd1 j s) (hζ_cpt j s)
      linarith
    have hpderiv_ζ : ∀ (j : Fin 3) (s : Fin 8) (x : Vec3),
        pderiv3 j (ζ j s) x =
          ∑ i : Fin 3,
            (pderiv3 j (pderiv3 i (radCutoff3 R)) x * W i j s x +
             pderiv3 i (radCutoff3 R) x * pderiv3 j (W i j s) x) := by
      intro j s x
      dsimp only [ζ]
      refine (pderiv3_finsetSum Finset.univ
        (fun i y => pderiv3 i (radCutoff3 R) y * W i j s y) j x (fun i _ =>
          ((contDiff_pderiv3 (n := 1) i (hχ_cd.of_le (by simp))).differentiable one_ne_zero x).mul
            ((hW_cd i j s).differentiable (by norm_num) x))).trans ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      exact pderiv3_mul j (f := pderiv3 i (radCutoff3 R)) (g := W i j s)
        ((contDiff_pderiv3 (n := 1) i (hχ_cd.of_le (by simp))).differentiable one_ne_zero x)
        ((hW_cd i j s).differentiable (by norm_num) x)
    have hcancel : ∀ (s : Fin 8) (x : Vec3),
        (∑ j : Fin 3, ∑ i : Fin 3, pderiv3 j (pderiv3 i (radCutoff3 R)) x * W i j s x) = 0 := by
      intro s x
      have hc10 := pderiv3_comm 1 0 (hχ_cd.of_le (by simp)) x
      have hc20 := pderiv3_comm 2 0 (hχ_cd.of_le (by simp)) x
      have hc21 := pderiv3_comm 2 1 (hχ_cd.of_le (by simp)) x
      have hw00 : W 0 0 s x = 0 := by linarith [hW_anti 0 0 s x]
      have hw11 : W 1 1 s x = 0 := by linarith [hW_anti 1 1 s x]
      have hw22 : W 2 2 s x = 0 := by linarith [hW_anti 2 2 s x]
      simp only [Fin.sum_univ_three, hw00, hw11, hw22,
        hW_anti 0 1 s x, hW_anti 0 2 s x, hW_anti 1 2 s x, hc10, hc20, hc21]
      ring
    change -∑ s : Fin 8, ∑ i : Fin 3, ∑ j : Fin 3,
        (∫ x : Vec3, pderiv3 i (radCutoff3 R) x * (φ x s * pderiv3 j (W i j s) x)) =
      ∑ j : Fin 3, ∑ s : Fin 8, ∫ x : Vec3, g j x s * ζ j s x
    simp_rw [hjs_ibp]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
    simp only [Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    let B3R : Set Vec3 := Metric.ball (0 : Vec3) (3 * R)
    have hint_B3R : ∀ {F : Vec3 → ℝ},
        MemLp F 2 (volume.restrict B3R) → (∀ x ∉ B3R, F x = 0) →
        Integrable (fun x : Vec3 => φ x s * F x) volume := by
      intro F hF_B hF_z
      have hi0 : IntegrableOn (fun x : Vec3 => φ x s * F x) B3R volume :=
        (hφ_ball2 (3 * R) s).integrable_mul hF_B
      have hi : Integrable (B3R.indicator fun x : Vec3 => φ x s * F x) volume :=
        hi0.integrable_indicator measurableSet_ball
      refine hi.congr (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B3R
      · exact Set.indicator_of_mem hx _
      · dsimp only
        rw [Set.indicator_of_notMem hx, hF_z x hx, mul_zero]
    have hint_pζ : ∀ j : Fin 3, Integrable (fun x : Vec3 => φ x s * pderiv3 j (ζ j s) x) volume := by
      intro j
      refine hint_B3R (memLp_two_ball_of_continuous (contDiff_pderiv3 (n := 0) j (hζ_cd1 j s)).continuous)
        fun x hx => ?_
      rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
      rw [hpderiv_ζ j s x]
      exact Finset.sum_eq_zero fun i _ => by
        rw [hd2_zero j i x (Or.inr (by linarith)), hd1_zero i x (Or.inr (by linarith))]; ring
    have hint_dW : ∀ i j : Fin 3,
        Integrable (fun x : Vec3 => pderiv3 i (radCutoff3 R) x * (φ x s * pderiv3 j (W i j s) x)) volume := by
      intro i j
      have hi := hint_B3R
        (memLp_two_ball_cont_mul
          (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
          ((hdW_L2 i j s).restrict B3R))
        fun x hx => by
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
          rw [hd1_zero i x (Or.inr (by linarith)), zero_mul]
      exact hi.congr (Eventually.of_forall fun x => by dsimp only; ring)
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_pζ j)]
    simp_rw [← integral_finsetSum Finset.univ (fun j _ => hint_dW _ j)]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ fun j _ => hint_dW i j)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    simp_rw [hpderiv_ζ]
    have hlin :
        (∑ j : Fin 3, φ x s *
          ∑ i : Fin 3,
            (pderiv3 j (pderiv3 i (radCutoff3 R)) x * W i j s x +
             pderiv3 i (radCutoff3 R) x * pderiv3 j (W i j s) x)) =
        φ x s * (∑ j : Fin 3, ∑ i : Fin 3, pderiv3 j (pderiv3 i (radCutoff3 R)) x * W i j s x) +
        ∑ i : Fin 3, ∑ j : Fin 3,
          pderiv3 i (radCutoff3 R) x * (φ x s * pderiv3 j (W i j s) x) := by
      simp only [Fin.sum_univ_three]
      ring
    rw [hlin, hcancel s x, mul_zero, zero_add]
  -- Piece 4 (ADM flux on `eA`) + sum of Pieces 1–4
  have hP4 := constant_spinor_adm_flux_tendsto_zero (k0 := k0)
    hg_smooth hvac.riemannian hh_c0 hh_L2 hdh_L2 A
  have hlhs_tend_zero :
      Tendsto
        (fun n : ℕ =>
          ∫ x : Vec3, radCutoff3 ((n : ℝ) + 1) x * volForm3 g0 x *
            ∑ a : Fin 3, dotProduct (Vf a x) (Vf a x))
        atTop (nhds 0) := by
    have hrhs_neg0 :
        Tendsto
          (fun n : ℕ =>
            ∫ x : Vec3, volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 ((n : ℝ) + 1)) x *
              ∑ j : Fin 3, dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)))
          atTop (nhds 0) := by
      have htot := ((hP1.add hP2).add hP3).add hP4
      simp only [add_zero] at htot
      refine htot.congr' (Eventually.of_forall fun n => ?_)
      dsimp only
      let R : ℝ := (n : ℝ) + 1
      have hR_pos : 0 < R := by dsimp [R]; positivity
      obtain ⟨hχ_cd, _, _, _, _, hd1_zero, _, _, _⟩ := hrad_prop hR_pos
      let B3R : Set Vec3 := Metric.ball (0 : Vec3) (3 * R)
      have hd1_cont : ∀ i : Fin 3, Continuous (pderiv3 i (radCutoff3 R)) :=
        fun i => (contDiff_pderiv3 (n := 0) i (hχ_cd.of_le (by norm_num))).continuous
      have hd1_z : ∀ (i : Fin 3), ∀ x ∉ B3R, pderiv3 i (radCutoff3 R) x = 0 := by
        intro i x hx
        rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
        exact hd1_zero i x (Or.inr (by linarith))
      have hint_B : ∀ {F : Vec3 → ℝ},
          IntegrableOn F B3R volume → (∀ x ∉ B3R, F x = 0) → Integrable F volume := by
        intro F hFB hFz
        refine (hFB.integrable_indicator measurableSet_ball).congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ B3R
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, hFz x hx]
      have hi1 : ∀ (i j : Fin 3) (r s : Fin 8),
          Integrable (fun x : Vec3 =>
            pderiv3 i (radCutoff3 R) x *
              (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s))) volume := by
        intro i j r s
        refine hint_B ?_ (fun x hx => by rw [hd1_z i x hx, zero_mul])
        exact ((memLp_two_ball_cont_mul (hd1_cont i) (hφ_ball2 (3 * R) r)).integrable_mul
          (memLp_two_ball_cont_mul
            (hc_vol.continuous.mul (hnester_cd i j r s).continuous)
            ((hV_L2 j s).restrict B3R))).congr
          (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
      have hi2 : ∀ (i j : Fin 3) (s q : Fin 8),
          Integrable (fun x : Vec3 =>
            pderiv3 i (radCutoff3 R) x *
              (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q))) volume := by
        intro i j s q
        refine hint_B ?_ (fun x hx => by rw [hd1_z i x hx, zero_mul])
        exact ((memLp_two_ball_cont_mul (hd1_cont i) (hφ_ball2 (3 * R) q)).integrable_mul
          (memLp_two_ball_cont_mul (hW_cd i j s).continuous
            ((hM_Lp j s q).1.restrict B3R))).congr
          (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
      have hi3 : ∀ (j : Fin 3) (s : Fin 8),
          Integrable (fun x : Vec3 =>
            g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x)) volume := by
        intro j s
        refine hint_B ?_ (fun x hx => by
          have hs0 : (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hd1_z i x hx, zero_mul]
          rw [hs0, mul_zero])
        exact (((hg_L2 j s).restrict B3R).integrable_mul
          (memLp_two_ball_of_continuous
            (continuous_finsetSum Finset.univ fun i _ =>
              (hd1_cont i).mul (hW_cd i j s).continuous)))
      have hi4 : Integrable (fun x : Vec3 =>
          volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
            ∑ j : Fin 3, dotProduct eA
              ((nesterBiv3 g0 x i j).mulVec
                ((senWittenConnMat3 g0 k0 x j).mulVec eA))) volume := by
        refine hint_B ?_ (fun x hx => by
          have hs0 : (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
              ∑ j : Fin 3, dotProduct eA
                ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec eA))) = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hd1_z i x hx, zero_mul]
          rw [hs0, mul_zero])
        have hcont4 : Continuous (fun x : Vec3 =>
            volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
              ∑ j : Fin 3, dotProduct eA
                ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec eA))) := by
          refine hc_vol.continuous.mul (continuous_finsetSum Finset.univ fun i _ =>
            (hd1_cont i).mul (continuous_finsetSum Finset.univ fun j _ => ?_))
          change Continuous (fun x : Vec3 =>
            ∑ r : Fin 8, eA r * ∑ s : Fin 8, nesterBiv3 g0 x i j r s *
              ∑ q : Fin 8, senWittenConnMat3 g0 k0 x j s q * eA q)
          exact continuous_finsetSum Finset.univ fun r _ =>
            continuous_const.mul (continuous_finsetSum Finset.univ fun s _ =>
              (hnester_cd i j r s).continuous.mul
                (continuous_finsetSum Finset.univ fun q _ =>
                  (hM_cd j s q).continuous.mul continuous_const))
        have : IsFiniteMeasure (volume.restrict B3R) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
        exact (memLp_two_ball_of_continuous hcont4).integrable one_le_two
      have hsum_int1 :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
            ∫ x : Vec3, pderiv3 i (radCutoff3 R) x *
              (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s))) =
          ∫ x : Vec3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
            pderiv3 i (radCutoff3 R) x *
              (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s)) := by
        refine (Finset.sum_congr rfl fun i _ => ?_).trans
          (integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun j _ =>
              integrable_finsetSum Finset.univ fun r _ =>
                integrable_finsetSum Finset.univ fun s _ => hi1 i j r s).symm
        refine (Finset.sum_congr rfl fun j _ => ?_).trans
          (integral_finsetSum Finset.univ fun j _ =>
            integrable_finsetSum Finset.univ fun r _ =>
              integrable_finsetSum Finset.univ fun s _ => hi1 i j r s).symm
        refine (Finset.sum_congr rfl fun r _ => ?_).trans
          (integral_finsetSum Finset.univ fun r _ =>
            integrable_finsetSum Finset.univ fun s _ => hi1 i j r s).symm
        exact (integral_finsetSum Finset.univ fun s _ => hi1 i j r s).symm
      have hsum_int2 :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
            ∫ x : Vec3, pderiv3 i (radCutoff3 R) x *
              (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q))) =
          ∫ x : Vec3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
            pderiv3 i (radCutoff3 R) x *
              (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q)) := by
        refine (Finset.sum_congr rfl fun i _ => ?_).trans
          (integral_finsetSum Finset.univ fun i _ =>
            integrable_finsetSum Finset.univ fun j _ =>
              integrable_finsetSum Finset.univ fun s _ =>
                integrable_finsetSum Finset.univ fun q _ => hi2 i j s q).symm
        refine (Finset.sum_congr rfl fun j _ => ?_).trans
          (integral_finsetSum Finset.univ fun j _ =>
            integrable_finsetSum Finset.univ fun s _ =>
              integrable_finsetSum Finset.univ fun q _ => hi2 i j s q).symm
        refine (Finset.sum_congr rfl fun s _ => ?_).trans
          (integral_finsetSum Finset.univ fun s _ =>
            integrable_finsetSum Finset.univ fun q _ => hi2 i j s q).symm
        exact (integral_finsetSum Finset.univ fun q _ => hi2 i j s q).symm
      have hsum_int3 :
          (∑ j : Fin 3, ∑ s : Fin 8,
            ∫ x : Vec3, g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x)) =
          ∫ x : Vec3, ∑ j : Fin 3, ∑ s : Fin 8,
            g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x) := by
        refine (Finset.sum_congr rfl fun j _ => ?_).trans
          (integral_finsetSum Finset.univ fun j _ =>
            integrable_finsetSum Finset.univ fun s _ => hi3 j s).symm
        exact (integral_finsetSum Finset.univ fun s _ => hi3 j s).symm
      rw [hsum_int1, hsum_int2, hsum_int3]
      have hI1 := integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun r _ =>
            integrable_finsetSum Finset.univ fun s _ => hi1 i j r s
      have hI2 := integrable_finsetSum Finset.univ fun i _ =>
        integrable_finsetSum Finset.univ fun j _ =>
          integrable_finsetSum Finset.univ fun s _ =>
            integrable_finsetSum Finset.univ fun q _ => hi2 i j s q
      have hI3 := integrable_finsetSum Finset.univ fun j _ =>
        integrable_finsetSum Finset.univ fun s _ => hi3 j s
      have hI12 : Integrable (fun x : Vec3 =>
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
            pderiv3 i (radCutoff3 R) x *
              (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s))) +
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
            pderiv3 i (radCutoff3 R) x *
              (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q)))) volume := hI1.add hI2
      have hI123 : Integrable (fun x : Vec3 =>
          ((∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
              pderiv3 i (radCutoff3 R) x *
                (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s))) +
           (∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
              pderiv3 i (radCutoff3 R) x *
                (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q)))) +
          (∑ j : Fin 3, ∑ s : Fin 8,
            g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x))) volume := hI12.add hI3
      rw [← integral_add hI1 hI2, ← integral_add hI12 hI3, ← integral_add hI123 hi4]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      have heA_dot : ∀ u : Spinor8, dotProduct eA u = u A := fun u => by
        change (∑ r : Fin 8, Pi.single (M := fun _ : Fin 8 => ℝ) A (1 : ℝ) r * u r) = u A
        simp [Pi.single_apply]
      have hsplit_dot : ∀ (i j : Fin 3),
          dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)) =
          dotProduct (φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)) +
          ((nesterBiv3 g0 x i j).mulVec (g j x)) A +
          ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec (φ x))) A +
          dotProduct eA ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec eA)) := by
        intro i j
        rw [add_dotProduct, heA_dot]
        have hV_exp : ((nesterBiv3 g0 x i j).mulVec (V j x)) A =
            ((nesterBiv3 g0 x i j).mulVec (g j x)) A +
            ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec eA)) A +
            ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec (φ x))) A := by
          dsimp only [V]
          rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_add, Pi.add_apply]
          ring
        rw [hV_exp, heA_dot]
        ring
      have h1_sum :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ r : Fin 8, ∑ s : Fin 8,
            pderiv3 i (radCutoff3 R) x *
              (φ x r * (volForm3 g0 x * nesterBiv3 g0 x i j r s * V j x s))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            volForm3 g0 x * pderiv3 i (radCutoff3 R) x *
              dotProduct (φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [dotProduct, Matrix.mulVec]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      have h2_sum :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ s : Fin 8, ∑ q : Fin 8,
            pderiv3 i (radCutoff3 R) x *
              (φ x q * (W i j s x * senWittenConnMat3 g0 k0 x j s q))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            volForm3 g0 x * pderiv3 i (radCutoff3 R) x *
              ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec (φ x))) A := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        dsimp only [W, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      have h3_eq :
          (∑ j : Fin 3, ∑ s : Fin 8, g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x)) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            volForm3 g0 x * pderiv3 i (radCutoff3 R) x *
              ((nesterBiv3 g0 x i j).mulVec (g j x)) A := by
        have hswap :
            (∑ j : Fin 3, ∑ s : Fin 8, g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x)) =
            ∑ j : Fin 3, ∑ i : Fin 3,
              volForm3 g0 x * pderiv3 i (radCutoff3 R) x *
                ((nesterBiv3 g0 x i j).mulVec (g j x)) A := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hmul_in : ∀ s : Fin 8,
              g j x s * (∑ i : Fin 3, pderiv3 i (radCutoff3 R) x * W i j s x) =
              ∑ i : Fin 3, g j x s * (pderiv3 i (radCutoff3 R) x * W i j s x) :=
            fun s => Finset.mul_sum Finset.univ _ (g j x s)
          refine (Finset.sum_congr rfl fun s _ => hmul_in s).trans ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [W, Matrix.mulVec, dotProduct]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ => by ring
        rw [hswap, Finset.sum_comm]
      have h4_eq :
          (volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
            ∑ j : Fin 3, dotProduct eA
              ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec eA))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            volForm3 g0 x * pderiv3 i (radCutoff3 R) x *
              dotProduct eA ((nesterBiv3 g0 x i j).mulVec ((senWittenConnMat3 g0 k0 x j).mulVec eA)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
      have hrhs_eq :
          (volForm3 g0 x * ∑ i : Fin 3, pderiv3 i (radCutoff3 R) x *
            ∑ j : Fin 3, dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x))) =
          ∑ i : Fin 3, ∑ j : Fin 3,
            volForm3 g0 x * pderiv3 i (radCutoff3 R) x *
              dotProduct (eA + φ x) ((nesterBiv3 g0 x i j).mulVec (V j x)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, Finset.mul_sum]
      rw [h1_sum, h2_sum, h3_eq, h4_eq, hrhs_eq]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsplit_dot i j]
      ring
    have h0 := hrhs_neg0.neg
    rw [neg_zero] at h0
    exact h0.congr' (Eventually.of_forall fun n => (hcutoff_id n).symm)
  -- Step C: Monotonicity on fixed balls `B_{n0}` forces `Vf a x r = 0` a.e., hence `V j x r = 0` a.e.
  have hF_int : Integrable
      (fun x : Vec3 => volForm3 g0 x * ∑ a : Fin 3, dotProduct (Vf a x) (Vf a x)) volume := by
    have har : ∀ (a : Fin 3) (r : Fin 8),
        Integrable (fun x : Vec3 => volForm3 g0 x * (Vf a x r) ^ 2) volume := by
      intro a r
      exact ((memLp_two_bdd_mul3 hB_nn hc_vol.continuous.aestronglyMeasurable
        (fun x => by
          rw [abs_of_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)]
          exact (hvol_bds x).2)
        (hVf_L2 a r)).1.integrable_mul (hVf_L2 a r)).congr
        (Eventually.of_forall fun x => by dsimp only [Pi.mul_apply]; ring)
    refine (integrable_finsetSum Finset.univ fun a _ =>
      integrable_finsetSum Finset.univ fun r _ => har a r).congr
      (Eventually.of_forall fun x => ?_)
    dsimp only [dotProduct]
    simp only [Finset.mul_sum, sq]
  have hVf_ball_ae : ∀ (n0 : ℕ) (a : Fin 3) (r : Fin 8),
      ∀ᵐ x : Vec3 ∂volume.restrict (Metric.ball (0 : Vec3) ((n0 : ℝ) + 1)), Vf a x r = 0 := by
    intro n0 a r
    let B0 : Set Vec3 := Metric.ball (0 : Vec3) ((n0 : ℝ) + 1)
    let F0 : Vec3 → ℝ := fun x => volForm3 g0 x * ∑ b : Fin 3, dotProduct (Vf b x) (Vf b x)
    have hF0_nn : ∀ x : Vec3, 0 ≤ F0 x := fun x =>
      mul_nonneg (le_trans (le_of_lt hcvol_pos) (hvol_bds x).1)
        (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun s _ => mul_self_nonneg _)
    have hI0_le : ∀ᶠ n : ℕ in atTop,
        (∫ x in B0, F0 x) ≤
          ∫ x : Vec3, radCutoff3 ((n : ℝ) + 1) x * volForm3 g0 x *
            ∑ b : Fin 3, dotProduct (Vf b x) (Vf b x) := by
      filter_upwards [Filter.eventually_ge_atTop n0] with n hn
      obtain ⟨hχ_cd, _, hχ_Icc, hχ_one, _, _, _, _, _⟩ :=
        hrad_prop (show 0 < (n : ℝ) + 1 by positivity)
      rw [← integral_indicator measurableSet_ball]
      have hcut_int : Integrable
          (fun x : Vec3 => radCutoff3 ((n : ℝ) + 1) x * volForm3 g0 x *
            ∑ b : Fin 3, dotProduct (Vf b x) (Vf b x)) volume := by
        refine (hF_int.bdd_mul hχ_cd.continuous.aestronglyMeasurable
          (Eventually.of_forall fun x => by
            rw [Real.norm_of_nonneg (hχ_Icc x).1]; exact (hχ_Icc x).2)).congr
          (Eventually.of_forall fun x => by dsimp only [F0]; ring)
      refine integral_mono (hF_int.integrableOn.integrable_indicator measurableSet_ball)
        hcut_int fun x => ?_
      dsimp only
      by_cases hx : x ∈ B0
      · rw [Set.indicator_of_mem hx]
        rw [Metric.mem_ball, dist_zero_right] at hx
        have hle : (n0 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        rw [hχ_one x (by linarith), one_mul]
      · rw [Set.indicator_of_notMem hx]
        have : radCutoff3 ((n : ℝ) + 1) x * volForm3 g0 x *
            (∑ b : Fin 3, dotProduct (Vf b x) (Vf b x)) =
            radCutoff3 ((n : ℝ) + 1) x * F0 x := by dsimp [F0]; ring
        rw [this]
        exact mul_nonneg (hχ_Icc x).1 (hF0_nn x)
    have hI0_eq : (∫ x in B0, F0 x) = 0 :=
      le_antisymm (ge_of_tendsto hlhs_tend_zero hI0_le) (integral_nonneg hF0_nn)
    have hF0_ae : F0 =ᵐ[volume.restrict B0] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hF0_nn)
        hF_int.integrableOn).mp hI0_eq
    filter_upwards [hF0_ae] with x hx
    change volForm3 g0 x * ∑ b : Fin 3, ∑ s : Fin 8, Vf b x s * Vf b x s = 0 at hx
    have hvol_pos : 0 < volForm3 g0 x := lt_of_lt_of_le hcvol_pos (hvol_bds x).1
    have hsum0 : (∑ b : Fin 3, ∑ s : Fin 8, Vf b x s * Vf b x s) = 0 :=
      (mul_eq_zero.mp hx).resolve_left (ne_of_gt hvol_pos)
    have hle1 : Vf a x r * Vf a x r ≤ ∑ s : Fin 8, Vf a x s * Vf a x s :=
      Finset.single_le_sum (f := fun s : Fin 8 => Vf a x s * Vf a x s)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ r)
    have hle2 : (∑ s : Fin 8, Vf a x s * Vf a x s) ≤
        ∑ b : Fin 3, ∑ s : Fin 8, Vf b x s * Vf b x s :=
      Finset.single_le_sum (f := fun b : Fin 3 => ∑ s : Fin 8, Vf b x s * Vf b x s)
        (fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Finset.mem_univ a)
    exact mul_self_eq_zero.mp (le_antisymm (hsum0 ▸ le_trans hle1 hle2) (mul_self_nonneg _))
  have hVf_ae : ∀ (a : Fin 3) (r : Fin 8), ∀ᵐ x : Vec3 ∂volume, Vf a x r = 0 := by
    intro a r
    have hall_n0 : ∀ᵐ x : Vec3 ∂volume,
        ∀ n0 : ℕ, x ∈ Metric.ball (0 : Vec3) ((n0 : ℝ) + 1) → Vf a x r = 0 :=
      eventually_countable_forall.mpr fun n0 => by
        have h := hVf_ball_ae n0 a r
        rwa [ae_restrict_eq measurableSet_ball, eventually_inf_principal] at h
    filter_upwards [hall_n0] with x hx
    obtain ⟨n0, hn0⟩ := exists_nat_gt ‖x‖
    exact hx n0 (by rw [Metric.mem_ball, dist_zero_right]; linarith)
  intro j r
  have hall_a : ∀ᵐ x : Vec3 ∂volume, ∀ a ∈ (Finset.univ : Finset (Fin 3)), Vf a x r = 0 :=
    (eventually_all_finset Finset.univ).mpr fun a _ => hVf_ae a r
  filter_upwards [hall_a] with x hx
  have hFE := (cholesky_algebraic_identities (hvac.riemannian x (Set.mem_univ x))).2.2.2.2.2.2.1
  have hinv_V : V j x r = ∑ a : Fin 3, choleskyF g0 x j a * Vf a x r := by
    dsimp only [Vf]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc V j x r
        = ∑ i : Fin 3, (if j = i then (1 : ℝ) else 0) * V i x r := by simp
      _ = ∑ i : Fin 3, (∑ a : Fin 3, choleskyF g0 x j a * choleskyE g0 x a i) * V i x r := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h := congrFun (congrFun hFE j) i
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * V i x r) h.symm
      _ = ∑ a : Fin 3, choleskyF g0 x j a * ∑ i : Fin 3, choleskyE g0 x a i * V i x r := by
          simp only [Fin.sum_univ_three]; ring
  change V j x r = 0
  rw [hinv_V]
  exact Finset.sum_eq_zero fun a ha => by rw [hx a ha, mul_zero]

/-! ### 5B. Agmon `H²(ℝ³) ↪ L^∞(ℝ³)` inequality, mollifier `C⁰`–`C¹` limit, and `C³` parallel spinor basis -/

lemma agmon_sobolev_linfty_le_h2_c2c :
    ∃ C_agmon : ℝ, 0 < C_agmon ∧
      ∀ f : Vec3 → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        ∀ x : Vec3,
          (f x) ^ 2 ≤
            C_agmon *
              ((∫ y : Vec3, (f y) ^ 2) +
                ∑ a : Fin 3, ∫ y : Vec3, (pderiv3 a (pderiv3 a f) y) ^ 2) := by
  have hinv4_int : Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 4)⁻¹) volume := by
    let B1 : Set Vec3 := Metric.ball (0 : Vec3) 1
    have hcont : Continuous (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 4)⁻¹) :=
      (continuous_const.add (continuous_norm.pow 4)).inv₀ fun ξ =>
        ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 4)
    have hB1 : IntegrableOn (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 4)⁻¹) B1 volume := by
      have : IsFiniteMeasure (volume.restrict B1) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact (memLp_two_ball_of_continuous hcont).integrable one_le_two
    have hB1c : IntegrableOn (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 4)⁻¹) B1ᶜ volume := by
      refine (integrableOn_compl_ball_inv_norm_pow4_3 zero_lt_one).1.mono'
        hcont.aestronglyMeasurable.restrict ?_
      refine ae_restrict_of_forall_mem measurableSet_ball.compl fun ξ hξ => ?_
      have h1 : (1 : ℝ) ≤ ‖ξ‖ := by
        simpa [B1, Metric.mem_ball, dist_zero_right, not_lt] using hξ
      have hpos4 : 0 < ‖ξ‖ ^ 4 := pow_pos (lt_of_lt_of_le zero_lt_one h1) 4
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ hpos4 (by linarith)
    have hsum := (hB1.integrable_indicator measurableSet_ball).add
      (hB1c.integrable_indicator measurableSet_ball.compl)
    refine hsum.congr (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.add_apply]
    by_cases hξ : ξ ∈ B1
    · rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξ), add_zero]
    · rw [Set.indicator_of_notMem hξ, Set.indicator_of_mem (Set.mem_compl hξ), zero_add]
  let I_w : ℝ := ∫ ξ : Vec3, (1 + ‖ξ‖ ^ 4)⁻¹
  have hIw_nn : 0 ≤ I_w := integral_nonneg fun _ => by positivity
  refine ⟨3 * I_w + 1, by positivity, ?_⟩
  intro f hf_cd2 hf_cpt x
  have hf_cd1 : ContDiff ℝ 1 f := hf_cd2.of_le (by norm_num)
  have hdf_cd1 : ∀ a : Fin 3, ContDiff ℝ 1 (pderiv3 a f) :=
    fun a => contDiff_pderiv3 (n := 1) a hf_cd2
  have hddf_cont : ∀ a : Fin 3, Continuous (pderiv3 a (pderiv3 a f)) :=
    fun a => (contDiff_pderiv3 (n := 0) a (hdf_cd1 a)).continuous
  have hdf_cpt : ∀ a : Fin 3, HasCompactSupport (pderiv3 a f) := by
    intro a
    refine HasCompactSupport.intro hf_cpt.isCompact fun y hy => ?_
    have hz : f =ᶠ[nhds y] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport f)ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
        isOpen_compl_iff.mpr hf_cpt.isCompact.isClosed, hy⟩
    simp [pderiv3, hz.fderiv_eq]
  have hddf_cpt : ∀ a : Fin 3, HasCompactSupport (pderiv3 a (pderiv3 a f)) := by
    intro a
    refine HasCompactSupport.intro (hdf_cpt a).isCompact fun y hy => ?_
    have hz : pderiv3 a f =ᶠ[nhds y] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport (pderiv3 a f))ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
        isOpen_compl_iff.mpr (hdf_cpt a).isCompact.isClosed, hy⟩
    simp [pderiv3, hz.fderiv_eq]
  have hf_L2 : MemLp f 2 volume :=
    hf_cd2.continuous.memLp_of_hasCompactSupport (p := 2) hf_cpt
  have hdf_L2 : ∀ a : Fin 3, MemLp (pderiv3 a f) 2 volume :=
    fun a => (hdf_cd1 a).continuous.memLp_of_hasCompactSupport (p := 2) (hdf_cpt a)
  have hddf_L2 : ∀ a : Fin 3, MemLp (pderiv3 a (pderiv3 a f)) 2 volume :=
    fun a => (hddf_cont a).memLp_of_hasCompactSupport (p := 2) (hddf_cpt a)
  have hae1 : ∀ a : Fin 3, ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (pderiv3 a f) ξ = (2 * Real.pi * Complex.I * (ξ a : ℂ)) * l2Fourier3 f ξ :=
    fun a => l2Fourier3_pderiv3_ae a hf_cd1 hf_L2 (hdf_L2 a)
  have hae2 : ∀ a : Fin 3, ∀ᵐ ξ : Vec3 ∂volume,
      l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ =
        (2 * Real.pi * Complex.I * (ξ a : ℂ)) * l2Fourier3 (pderiv3 a f) ξ :=
    fun a => l2Fourier3_pderiv3_ae a (hdf_cd1 a) (hdf_L2 a) (hddf_L2 a)
  have hpw_ae : ∀ᵐ ξ : Vec3 ∂volume,
      (1 + ‖ξ‖ ^ 4) * ‖l2Fourier3 f ξ‖ ^ 2 ≤
        ‖l2Fourier3 f ξ‖ ^ 2 +
          3 * ∑ a : Fin 3, ‖l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ‖ ^ 2 := by
    filter_upwards [hae1 0, hae1 1, hae1 2, hae2 0, hae2 1, hae2 2]
      with ξ h10 h11 h12 h20 h21 h22
    have hmul_sq : ∀ a : Fin 3,
        l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ =
          (2 * Real.pi * Complex.I * (ξ a : ℂ)) *
            ((2 * Real.pi * Complex.I * (ξ a : ℂ)) * l2Fourier3 f ξ) →
        (ξ a) ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2 ≤ ‖l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ‖ ^ 2 := by
      intro a hEq
      have hfac : ‖(2 * Real.pi * Complex.I * (ξ a : ℂ))‖ = 2 * Real.pi * |ξ a| := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_of_nonneg Real.pi_nonneg,
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        ring
      rw [hEq, norm_mul, hfac, norm_mul, hfac]
      have hpi_ge1 : (1 : ℝ) ≤ (2 * Real.pi) ^ 4 :=
        one_le_pow₀ (by linarith [Real.two_le_pi])
      have hnn : 0 ≤ (ξ a) ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2 := by positivity
      calc (ξ a) ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2
          = 1 * ((ξ a) ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2) := (one_mul _).symm
        _ ≤ (2 * Real.pi) ^ 4 * ((ξ a) ^ 4 * ‖l2Fourier3 f ξ‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hpi_ge1 hnn
        _ = (2 * Real.pi) ^ 4 * ((|ξ a| ^ 2) ^ 2 * ‖l2Fourier3 f ξ‖ ^ 2) := by
            rw [sq_abs]; ring
        _ = (2 * Real.pi * |ξ a| * (2 * Real.pi * |ξ a| * ‖l2Fourier3 f ξ‖)) ^ 2 := by
            ring
    have hb0 := hmul_sq 0 (h20.trans (by rw [h10]))
    have hb1 := hmul_sq 1 (h21.trans (by rw [h11]))
    have hb2 := hmul_sq 2 (h22.trans (by rw [h12]))
    have hnorm4 : ‖ξ‖ ^ 4 ≤ 3 * ((ξ 0) ^ 4 + (ξ 1) ^ 4 + (ξ 2) ^ 4) := by
      have hn2 : ‖ξ‖ ^ 2 = (ξ 0) ^ 2 + (ξ 1) ^ 2 + (ξ 2) ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      have h4 : ‖ξ‖ ^ 4 = (‖ξ‖ ^ 2) ^ 2 := by ring
      rw [h4, hn2]
      nlinarith [sq_nonneg ((ξ 0) ^ 2 - (ξ 1) ^ 2),
        sq_nonneg ((ξ 0) ^ 2 - (ξ 2) ^ 2), sq_nonneg ((ξ 1) ^ 2 - (ξ 2) ^ 2)]
    have hmul_n4 := mul_le_mul_of_nonneg_right hnorm4 (sq_nonneg ‖l2Fourier3 f ξ‖)
    simp only [Fin.sum_univ_three]
    linarith
  have hdom_int : Integrable
      (fun ξ : Vec3 =>
        ‖l2Fourier3 f ξ‖ ^ 2 +
          3 * ∑ a : Fin 3, ‖l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ‖ ^ 2) volume :=
    (integrable_norm_sq_l2Fourier3 f).add
      ((integrable_finsetSum Finset.univ fun a _ =>
        integrable_norm_sq_l2Fourier3 (pderiv3 a (pderiv3 a f))).const_mul 3)
  have hw_F2_int : Integrable (fun ξ : Vec3 => (1 + ‖ξ‖ ^ 4) * ‖l2Fourier3 f ξ‖ ^ 2) volume := by
    refine hdom_int.mono'
      (((continuous_const.add (continuous_norm.pow 4)).aestronglyMeasurable).mul
        ((integrable_norm_sq_l2Fourier3 f).aestronglyMeasurable)) ?_
    filter_upwards [hpw_ae] with ξ hξ
    rw [Real.norm_of_nonneg (by positivity)]
    exact hξ
  let A_fn : Vec3 → ℝ := fun ξ => Real.sqrt ((1 + ‖ξ‖ ^ 4)⁻¹)
  let B_fn : Vec3 → ℝ := fun ξ => Real.sqrt (1 + ‖ξ‖ ^ 4) * ‖l2Fourier3 f ξ‖
  have hAB_eq : ∀ ξ : Vec3, A_fn ξ * B_fn ξ = ‖l2Fourier3 f ξ‖ := by
    intro ξ
    dsimp only [A_fn, B_fn]
    rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
      inv_mul_cancel₀ (by positivity), Real.sqrt_one, one_mul]
  have hA2_int : Integrable (fun ξ : Vec3 => (A_fn ξ) ^ 2) volume :=
    hinv4_int.congr (Eventually.of_forall fun ξ => by
      dsimp only [A_fn]; exact (Real.sq_sqrt (by positivity)).symm)
  have hB2_int : Integrable (fun ξ : Vec3 => (B_fn ξ) ^ 2) volume :=
    hw_F2_int.congr (Eventually.of_forall fun ξ => by
      dsimp only [B_fn]
      rw [mul_pow, Real.sq_sqrt (by positivity)])
  have hF1_int : Integrable (l2Fourier3 f) volume := by
    refine ((hA2_int.add hB2_int).const_mul (1 / 2 : ℝ)).mono'
      (memLp_l2Fourier3 f).aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp only [Pi.add_apply]
    rw [← hAB_eq ξ]
    nlinarith [sq_nonneg (A_fn ξ - B_fn ξ)]
  have hAB_int : Integrable (fun ξ : Vec3 => A_fn ξ * B_fn ξ) volume :=
    hF1_int.norm.congr (Eventually.of_forall fun ξ => (hAB_eq ξ).symm)
  have hcs := sq_integral_le_of_integrable_sq hA2_int hB2_int hAB_int
  have hinv_x := fourierInv_eq_of_continuous_memLp_integrable_fourier
    hf_cd2.continuous hf_L2 hF1_int x
  have hfx_le : |f x| ≤ ∫ ξ : Vec3, A_fn ξ * B_fn ξ := by
    have h1 : ‖(f x : ℂ)‖ ≤ ∫ ξ : Vec3, ‖Real.fourierChar (inner ℝ ξ x) • l2Fourier3 f ξ‖ := by
      rw [hinv_x]
      exact norm_integral_le_integral_norm _
    have h2 : (∫ ξ : Vec3, ‖Real.fourierChar (inner ℝ ξ x) • l2Fourier3 f ξ‖) =
        ∫ ξ : Vec3, A_fn ξ * B_fn ξ := by
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp only
      rw [Circle.norm_smul, hAB_eq ξ]
    rwa [Complex.norm_real, Real.norm_eq_abs, h2] at h1
  have hA2_eq : (∫ ξ : Vec3, (A_fn ξ) ^ 2) = I_w :=
    integral_congr_ae (Eventually.of_forall fun ξ => by
      dsimp only [A_fn]; exact Real.sq_sqrt (by positivity))
  have hB2_le : (∫ ξ : Vec3, (B_fn ξ) ^ 2) ≤
      3 * ((∫ y : Vec3, (f y) ^ 2) +
        ∑ a : Fin 3, ∫ y : Vec3, (pderiv3 a (pderiv3 a f) y) ^ 2) := by
    have h1 : (∫ ξ : Vec3, (B_fn ξ) ^ 2) ≤
        ∫ ξ : Vec3,
          (‖l2Fourier3 f ξ‖ ^ 2 +
            3 * ∑ a : Fin 3, ‖l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ‖ ^ 2) := by
      refine integral_mono_ae hB2_int hdom_int ?_
      filter_upwards [hpw_ae] with ξ hξ
      dsimp only [B_fn]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact hξ
    have h2 :
        (∫ ξ : Vec3,
          (‖l2Fourier3 f ξ‖ ^ 2 +
            3 * ∑ a : Fin 3, ‖l2Fourier3 (pderiv3 a (pderiv3 a f)) ξ‖ ^ 2)) =
        (∫ y : Vec3, (f y) ^ 2) +
          3 * ∑ a : Fin 3, ∫ y : Vec3, (pderiv3 a (pderiv3 a f) y) ^ 2 := by
      rw [integral_add (integrable_norm_sq_l2Fourier3 f)
        ((integrable_finsetSum Finset.univ fun a _ =>
          integrable_norm_sq_l2Fourier3 (pderiv3 a (pderiv3 a f))).const_mul 3),
        integral_const_mul,
        integral_finsetSum Finset.univ (fun a _ =>
          integrable_norm_sq_l2Fourier3 (pderiv3 a (pderiv3 a f))),
        integral_norm_sq_l2Fourier3 hf_L2]
      congr 2
      exact Finset.sum_congr rfl fun a _ => integral_norm_sq_l2Fourier3 (hddf_L2 a)
    have h3 : 0 ≤ ∫ y : Vec3, (f y) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith
  have hE_nn : 0 ≤ (∫ y : Vec3, (f y) ^ 2) +
      ∑ a : Fin 3, ∫ y : Vec3, (pderiv3 a (pderiv3 a f) y) ^ 2 :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
  calc (f x) ^ 2 = |f x| ^ 2 := (sq_abs (f x)).symm
    _ ≤ (∫ ξ : Vec3, A_fn ξ * B_fn ξ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hfx_le 2
    _ ≤ (∫ ξ : Vec3, (A_fn ξ) ^ 2) * (∫ ξ : Vec3, (B_fn ξ) ^ 2) := hcs
    _ ≤ I_w * (3 * ((∫ y : Vec3, (f y) ^ 2) +
          ∑ a : Fin 3, ∫ y : Vec3, (pderiv3 a (pderiv3 a f) y) ^ 2)) := by
        rw [hA2_eq]
        exact mul_le_mul_of_nonneg_left hB2_le hIw_nn
    _ ≤ (3 * I_w + 1) * ((∫ y : Vec3, (f y) ^ 2) +
          ∑ a : Fin 3, ∫ y : Vec3, (pderiv3 a (pderiv3 a f) y) ^ 2) := by
        nlinarith

private lemma locallyIntegrable_cont_mul {b u : Vec3 → ℝ}
    (hb : Continuous b) (hu : LocallyIntegrable u volume) :
    LocallyIntegrable (fun x => b x * u x) volume := by
  rw [locallyIntegrable_iff] at hu ⊢
  intro K hK
  obtain ⟨C0, hC0⟩ := hK.exists_bound_of_continuousOn hb.continuousOn
  let C : ℝ := max C0 0
  refine ((hu K hK).norm.const_mul C).mono'
    (hb.aestronglyMeasurable.restrict.mul (hu K hK).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  have hbd : |b x| ≤ C :=
    le_trans (by simpa [Real.norm_eq_abs] using hC0 x hx) (le_max_left C0 0)
  exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)

private lemma weakDeriv_c1_mul (a : Fin 3) {b u du : Vec3 → ℝ}
    (hb : ContDiff ℝ 1 b)
    (hu : LocallyIntegrable u volume)
    (hdu : LocallyIntegrable du volume)
    (hweak : ∀ η : Vec3 → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      (∫ x : Vec3, u x * pderiv3 a η x) = -∫ x : Vec3, du x * η x) :
    LocallyIntegrable (fun x => b x * u x) volume ∧
    LocallyIntegrable (fun x => pderiv3 a b x * u x + b x * du x) volume ∧
    ∀ ζ : Vec3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      (∫ x : Vec3, (b x * u x) * pderiv3 a ζ x) =
        -∫ x : Vec3, (pderiv3 a b x * u x + b x * du x) * ζ x := by
  have hdb_cont : Continuous (pderiv3 a b) :=
    (contDiff_pderiv3 (n := 0) a hb).continuous
  have hbu_loc : LocallyIntegrable (fun x => b x * u x) volume :=
    locallyIntegrable_cont_mul hb.continuous hu
  have hdbu_loc : LocallyIntegrable (fun x => pderiv3 a b x * u x) volume :=
    locallyIntegrable_cont_mul hdb_cont hu
  have hbdu_loc : LocallyIntegrable (fun x => b x * du x) volume :=
    locallyIntegrable_cont_mul hb.continuous hdu
  refine ⟨hbu_loc, hdbu_loc.add hbdu_loc, fun ζ hζ hζ_cpt => ?_⟩
  let η : Vec3 → ℝ := fun x => b x * ζ x
  have hη_cd : ContDiff ℝ 1 η := hb.mul hζ
  have hη_cpt : HasCompactSupport η :=
    HasCompactSupport.intro hζ_cpt.isCompact fun x hx => by
      dsimp only [η]
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hpderiv_η : ∀ x : Vec3,
      pderiv3 a η x = pderiv3 a b x * ζ x + b x * pderiv3 a ζ x :=
    fun x => pderiv3_mul a (hb.differentiable one_ne_zero x) (hζ.differentiable one_ne_zero x)
  have h1 := hweak η hη_cd hη_cpt
  have hint_cpt : ∀ {F G : Vec3 → ℝ}, LocallyIntegrable F volume →
      Continuous G → HasCompactSupport G →
      Integrable (fun x : Vec3 => F x * G x) volume := by
    intro F G hF hG hGcpt
    have hFG_loc := locallyIntegrable_cont_mul hG hF
    have hon : IntegrableOn (fun x : Vec3 => G x * F x) (tsupport G) volume :=
      (locallyIntegrable_iff.mp hFG_loc) (tsupport G) hGcpt.isCompact
    refine (hon.integrable_indicator hGcpt.isCompact.measurableSet).congr
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport G
    · rw [Set.indicator_of_mem hx]; exact mul_comm _ _
    · dsimp only
      rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  have hdpζ_cont : Continuous (pderiv3 a ζ) :=
    (contDiff_pderiv3 (n := 0) a hζ).continuous
  have hdpζ_cpt : HasCompactSupport (pderiv3 a ζ) := by
    refine HasCompactSupport.intro hζ_cpt.isCompact fun x hx => ?_
    have hz : ζ =ᶠ[nhds x] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport ζ)ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
        isOpen_compl_iff.mpr hζ_cpt.isCompact.isClosed, hx⟩
    simp [pderiv3, hz.fderiv_eq]
  have hi_u_dbζ : Integrable (fun x : Vec3 => u x * (pderiv3 a b x * ζ x)) volume :=
    (hint_cpt hu (hdb_cont.mul hζ.continuous)
      (HasCompactSupport.intro hζ_cpt.isCompact fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]))
  have hi_u_bdζ : Integrable (fun x : Vec3 => u x * (b x * pderiv3 a ζ x)) volume :=
    (hint_cpt hu (hb.continuous.mul hdpζ_cont)
      (HasCompactSupport.intro hdpζ_cpt.isCompact fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]))
  have hi_dbu_ζ : Integrable (fun x : Vec3 => (pderiv3 a b x * u x) * ζ x) volume :=
    hi_u_dbζ.congr (Eventually.of_forall fun x => by dsimp only; ring)
  have hi_bdu_ζ : Integrable (fun x : Vec3 => (b x * du x) * ζ x) volume :=
    hint_cpt hbdu_loc hζ.continuous hζ_cpt
  have hlhs_split :
      (∫ x : Vec3, u x * pderiv3 a η x) =
        (∫ x : Vec3, (pderiv3 a b x * u x) * ζ x) +
        (∫ x : Vec3, (b x * u x) * pderiv3 a ζ x) := by
    have hcongr :
        (∫ x : Vec3, u x * pderiv3 a η x) =
          ∫ x : Vec3, (u x * (pderiv3 a b x * ζ x) + u x * (b x * pderiv3 a ζ x)) :=
      integral_congr_ae (Eventually.of_forall fun x => by
        dsimp only; rw [hpderiv_η x]; ring)
    rw [hcongr, integral_add hi_u_dbζ hi_u_bdζ]
    congr 1
    · exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
    · exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
  have hrhs_split :
      (∫ x : Vec3, (pderiv3 a b x * u x + b x * du x) * ζ x) =
        (∫ x : Vec3, (pderiv3 a b x * u x) * ζ x) +
        (∫ x : Vec3, du x * η x) := by
    have hcongr :
        (∫ x : Vec3, (pderiv3 a b x * u x + b x * du x) * ζ x) =
          ∫ x : Vec3, ((pderiv3 a b x * u x) * ζ x + (b x * du x) * ζ x) :=
      integral_congr_ae (Eventually.of_forall fun x => by dsimp only; ring)
    rw [hcongr, integral_add hi_dbu_ζ hi_bdu_ζ]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [η]; ring)
  linarith

private lemma mollifyScalar3_const {ε : ℝ} (hε : 0 < ε) (c : ℝ) (x : Vec3) :
    mollifyScalar3 ε (fun _ => c) x = c := by
  obtain ⟨_, _, _, _, _, _, hρ_prop⟩ := mollifier3_properties
  obtain ⟨_, _, _, _, _, _, _, hρ_int1, _, _, _, _⟩ := hρ_prop hε
  rw [mollifyScalar3_eq_integral_sub]
  have hsub := MeasureTheory.integral_sub_left_eq_self (fun z : Vec3 => mollifier3 ε z * c)
    volume x
  rw [hsub, integral_mul_const, hρ_int1, one_mul]

private lemma mollifyScalar3_congr_ae (ε : ℝ) {f g : Vec3 → ℝ}
    (hfg : f =ᵐ[volume] g) (x : Vec3) :
    mollifyScalar3 ε f x = mollifyScalar3 ε g x := by
  rw [mollifyScalar3_eq_integral_sub, mollifyScalar3_eq_integral_sub]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with y hy
  rw [hy]

private lemma mollifyScalar3_eq_on_ball_of_eq_on_larger_ball
    {ε R1 R2 : ℝ} (hε : 0 < ε) (hR : R1 + ε ≤ R2)
    {f g : Vec3 → ℝ}
    (hfg : ∀ y : Vec3, ‖y‖ ≤ R2 → f y = g y)
    {x : Vec3} (hx : ‖x‖ ≤ R1) :
    mollifyScalar3 ε f x = mollifyScalar3 ε g x := by
  obtain ⟨_, _, _, _, _, _, hρ_prop⟩ := mollifier3_properties
  obtain ⟨_, _, _, _, hρ_zero, _, _, _, _, _, _, _⟩ := hρ_prop hε
  rw [mollifyScalar3_eq_integral_sub, mollifyScalar3_eq_integral_sub]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hxy : (2 / 3 : ℝ) * ε ≤ ‖x - y‖
  · rw [hρ_zero (x - y) hxy, zero_mul, zero_mul]
  · rw [not_le] at hxy
    have hy_le : ‖y‖ ≤ R2 := by
      have htri : ‖y‖ ≤ ‖x‖ + ‖x - y‖ := by
        calc ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
      linarith
    rw [hfg y hy_le]

private lemma mollifyScalar3_zero_outside_of_zero_outside
    {ε R : ℝ} (hε : 0 < ε) {f : Vec3 → ℝ}
    (hf_zero : ∀ y : Vec3, R ≤ ‖y‖ → f y = 0)
    {x : Vec3} (hx : R + ε ≤ ‖x‖) :
    mollifyScalar3 ε f x = 0 := by
  obtain ⟨_, _, _, _, _, _, hρ_prop⟩ := mollifier3_properties
  obtain ⟨_, _, _, _, hρ_zero, _, _, _, _, _, _, _⟩ := hρ_prop hε
  rw [mollifyScalar3_eq_integral_sub]
  have h0 : (fun y : Vec3 => mollifier3 ε (x - y) * f y) = fun _ => 0 := by
    ext y
    by_cases hxy : (2 / 3 : ℝ) * ε ≤ ‖x - y‖
    · rw [hρ_zero (x - y) hxy, zero_mul]
    · rw [not_le] at hxy
      have hy_ge : R ≤ ‖y‖ := by
        have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
          calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
            _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
        linarith
      rw [hf_zero y hy_ge, mul_zero]
  rw [h0, integral_zero]

private lemma hasFDerivAt_of_uniform_limit_on_balls
    {u : ℕ → Vec3 → ℝ} {u0 : Vec3 → ℝ} {w : Fin 3 → Vec3 → ℝ}
    (hu_cd : ∀ k : ℕ, ContDiff ℝ 1 (u k))
    (hw_cont : ∀ j : Fin 3, Continuous (w j))
    (hu_unif : ∀ R : ℝ, 0 ≤ R →
      TendstoUniformlyOn u u0 atTop (Metric.closedBall (0 : Vec3) R))
    (hdu_unif : ∀ (j : Fin 3) (R : ℝ), 0 ≤ R →
      TendstoUniformlyOn (fun k => pderiv3 j (u k)) (w j) atTop
        (Metric.closedBall (0 : Vec3) R)) :
    Continuous u0 ∧
    (∀ x : Vec3, HasFDerivAt u0 (∑ j : Fin 3, w j x • EuclideanSpace.proj (𝕜 := ℝ) j) x) := by
  have hu0_cont : Continuous u0 := by
    rw [continuous_iff_continuousAt]
    intro x
    let R : ℝ := ‖x‖ + 1
    have hR_nn : 0 ≤ R := by dsimp [R]; positivity
    have hon : ContinuousOn u0 (Metric.closedBall (0 : Vec3) R) :=
      (hu_unif R hR_nn).continuousOn
        (Eventually.of_forall fun k => (hu_cd k).continuous.continuousOn).frequently
    refine hon.continuousAt ?_
    exact Metric.closedBall_mem_nhds_of_mem
      (by simp only [Metric.mem_ball, dist_zero_right, R]; linarith)
  refine ⟨hu0_cont, fun x => ?_⟩
  let R : ℝ := ‖x‖ + 1
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  let K : Set Vec3 := Metric.closedBall (0 : Vec3) R
  have hseg_in_K : ∀ {h : Vec3} (_hh : ‖h‖ ≤ 1) {t : ℝ} (_ht : t ∈ Icc (0 : ℝ) 1),
      x + t • h ∈ K := by
    intro h hh t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x + t • h‖
        ≤ ‖x‖ + ‖t • h‖ := norm_add_le _ _
      _ = ‖x‖ + t * ‖h‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ ‖x‖ + 1 * 1 := by
          have : t * ‖h‖ ≤ 1 * 1 := mul_le_mul ht.2 hh (norm_nonneg _) zero_le_one
          linarith
      _ = R := by dsimp [R]; ring
  -- Step 1: For every `h` with `‖h‖ ≤ 1`, `u0 (x + h) - u0 x = ∫_0^1 ∑ j, h j * w j (x + t • h)`
  have hftc_u0 : ∀ {h : Vec3}, ‖h‖ ≤ 1 →
      u0 (x + h) - u0 x =
        ∫ t in (0 : ℝ)..1, ∑ j : Fin 3, h j * w j (x + t • h) := by
    intro h hh
    have hpt_lim : Tendsto (fun k : ℕ => u k (x + h) - u k x) atTop (nhds (u0 (x + h) - u0 x)) := by
      have hx_in : x ∈ K := by
        simpa using hseg_in_K (h := 0) (by simp) (t := 0) ⟨le_rfl, zero_le_one⟩
      have hxh_in : x + h ∈ K := by
        simpa using hseg_in_K hh (t := 1) ⟨zero_le_one, le_rfl⟩
      exact ((hu_unif R hR_nn).tendsto_at hxh_in).sub ((hu_unif R hR_nn).tendsto_at hx_in)
    have hftc_k : ∀ k : ℕ,
        u k (x + h) - u k x =
          ∫ t in (0 : ℝ)..1, ∑ j : Fin 3, h j * pderiv3 j (u k) (x + t • h) := by
      intro k
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => u k (x + s • h))
            (∑ j : Fin 3, h j * pderiv3 j (u k) (x + t • h)) t := by
        intro t _
        have hray : HasDerivAt (fun s : ℝ => x + s • h) h t := by
          simpa using ((hasDerivAt_id t).smul_const h).const_add x
        have hcomp := (((hu_cd k).differentiable one_ne_zero (x + t • h)).hasFDerivAt).comp_hasDerivAt
          t hray
        rwa [fderiv_apply_eq_sum_pderiv3 h] at hcomp
      have hint_k : IntervalIntegrable
          (fun t : ℝ => ∑ j : Fin 3, h j * pderiv3 j (u k) (x + t • h)) volume 0 1 := by
        refine Continuous.intervalIntegrable ?_ 0 1
        exact continuous_finsetSum Finset.univ fun j _ =>
          continuous_const.mul
            ((contDiff_pderiv3 (n := 0) j (hu_cd k)).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const)))
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_k
      simpa using h.symm
    have hint_lim :
        Tendsto
          (fun k : ℕ => ∫ t in (0 : ℝ)..1, ∑ j : Fin 3, h j * pderiv3 j (u k) (x + t • h))
          atTop
          (nhds (∫ t in (0 : ℝ)..1, ∑ j : Fin 3, h j * w j (x + t • h))) := by
      have hj_tend : ∀ j : Fin 3,
          Tendsto
            (fun k : ℕ => ∫ t in (0 : ℝ)..1, h j * pderiv3 j (u k) (x + t • h))
            atTop
            (nhds (∫ t in (0 : ℝ)..1, h j * w j (x + t • h))) := by
        intro j
        rw [Metric.tendsto_atTop]
        intro ε hε
        let δ : ℝ := ε / (|h j| + 1)
        have hδ_pos : 0 < δ := div_pos hε (by positivity)
        have hunif := Metric.tendstoUniformlyOn_iff.mp (hdu_unif j R hR_nn) δ hδ_pos
        rw [Filter.eventually_atTop] at hunif
        obtain ⟨N, hN⟩ := hunif
        refine ⟨N, fun k hk => ?_⟩
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun t : ℝ => h j * pderiv3 j (u k) (x + t • h)) volume 0 1 :=
          (continuous_const.mul
            ((contDiff_pderiv3 (n := 0) j (hu_cd k)).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun t : ℝ => h j * w j (x + t • h)) volume 0 1 :=
          (continuous_const.mul
            ((hw_cont j).comp
              (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hle1 :
            |∫ t in (0 : ℝ)..1, (h j * pderiv3 j (u k) (x + t • h) - h j * w j (x + t • h))| ≤
              ∫ t in (0 : ℝ)..1, |h j| * δ := by
          have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
            (f := fun t : ℝ => h j * pderiv3 j (u k) (x + t • h) - h j * w j (x + t • h))
            (g := fun _ : ℝ => |h j| * δ) zero_le_one
            (Eventually.of_forall fun t ht => by
              have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
              have hd := hN k hk (x + t • h) (hseg_in_K hh ht_Icc)
              rw [Real.dist_eq] at hd
              rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (le_of_lt hd) (abs_nonneg _))
            (intervalIntegrable_const (μ := volume))
          simpa only [Real.norm_eq_abs] using hnorm_le
        have hconst_int : (∫ _t in (0 : ℝ)..1, |h j| * δ) = |h j| * δ := by
          simp
        rw [hconst_int] at hle1
        have hlt : |h j| * δ < ε := by
          dsimp [δ]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg (h j)]
        exact lt_of_le_of_lt hle1 hlt
      have hsum := tendsto_finsetSum Finset.univ fun j _ => hj_tend j
      have hlim_sum :
          (∑ j : Fin 3, ∫ t in (0 : ℝ)..1, h j * w j (x + t • h)) =
            ∫ t in (0 : ℝ)..1, ∑ j : Fin 3, h j * w j (x + t • h) :=
        (intervalIntegral.integral_finsetSum fun j _ =>
          (continuous_const.mul
            ((hw_cont j).comp
              (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1).symm
      rw [hlim_sum] at hsum
      refine hsum.congr' (Eventually.of_forall fun k => ?_)
      dsimp only
      exact (intervalIntegral.integral_finsetSum fun j _ =>
        (continuous_const.mul
          ((contDiff_pderiv3 (n := 0) j (hu_cd k)).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1).symm
    exact tendsto_nhds_unique hpt_lim (by simpa only [← hftc_k] using hint_lim)
  -- Step 2: Conclude `HasFDerivAt u0 (∑ j : Fin 3, w j x • EuclideanSpace.proj j) x`
  let L : Vec3 →L[ℝ] ℝ := ∑ j : Fin 3, w j x • EuclideanSpace.proj (𝕜 := ℝ) j
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hj_nhds : ∀ j : Fin 3, ∀ᶠ y : Vec3 in nhds x, |w j y - w j x| < c / 3 := by
    intro j
    have hcont_at :=
      Metric.continuousAt_iff.mp ((hw_cont j).continuousAt (x := x)) (c / 3) (by positivity)
    obtain ⟨δj, hδj_pos, hδj⟩ := hcont_at
    filter_upwards [Metric.ball_mem_nhds x hδj_pos] with y hy
    simpa [Real.dist_eq] using hδj hy
  have hall_nhds : ∀ᶠ y : Vec3 in nhds x, ∀ j : Fin 3, |w j y - w j x| < c / 3 :=
    Filter.eventually_all.mpr hj_nhds
  rw [Metric.eventually_nhds_iff] at hall_nhds
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hall_nhds
  let δ : ℝ := min δ0 1
  have hδ_pos : 0 < δ := lt_min hδ0_pos zero_lt_one
  filter_upwards [Metric.ball_mem_nhds (0 : Vec3) hδ_pos] with h hh_ball
  rw [Metric.mem_ball, dist_zero_right] at hh_ball
  have hh_le1 : ‖h‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hh_ball (min_le_right _ _))
  have hh_lt_δ0 : ‖h‖ < δ0 := lt_of_lt_of_le hh_ball (min_le_left _ _)
  have hL_eq : L h = ∫ _t in (0 : ℝ)..1, ∑ j : Fin 3, h j * w j x := by
    have h1 : L h = ∑ j : Fin 3, h j * w j x := by
      dsimp only [L]
      simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      change w j x * h j = h j * w j x
      ring
    simp [h1]
  rw [hftc_u0 hh_le1, hL_eq]
  have hi_w1 : IntervalIntegrable (fun t : ℝ => ∑ j : Fin 3, h j * w j (x + t • h)) volume 0 1 :=
    (continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul
        ((hw_cont j).comp
          (continuous_const.add (continuous_id.smul continuous_const)))).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub hi_w1 intervalIntegrable_const]
  have hcoord_le : ∀ j : Fin 3, |h j| ≤ ‖h‖ := fun j => by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (p := 2) h j)
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (f := fun t : ℝ =>
      (∑ j : Fin 3, h j * w j (x + t • h)) - (∑ j : Fin 3, h j * w j x))
    (g := fun _ : ℝ => c * ‖h‖) zero_le_one
    (Eventually.of_forall fun t ht => by
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, ht.2⟩
      have hdist_x : dist (x + t • h) x < δ0 := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_Icc.1]
        by_cases hh0 : ‖h‖ = 0
        · rw [hh0, mul_zero]; exact hδ0_pos
        · have hh_pos : 0 < ‖h‖ := lt_of_le_of_ne (norm_nonneg h) (Ne.symm hh0)
          calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht_Icc.2 (le_of_lt hh_pos)
            _ = ‖h‖ := one_mul _
            _ < δ0 := hh_lt_δ0
      have hw_lt : ∀ j : Fin 3, |w j (x + t • h) - w j x| ≤ c / 3 :=
        fun j => le_of_lt (hδ0 hdist_x j)
      rw [← Finset.sum_sub_distrib]
      refine le_trans (norm_sum_le _ _) ?_
      calc ∑ j : Fin 3, ‖h j * w j (x + t • h) - h j * w j x‖
          = ∑ j : Fin 3, |h j| * |w j (x + t • h) - w j x| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
        _ ≤ ∑ _j : Fin 3, ‖h‖ * (c / 3) :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul (hcoord_le j) (hw_lt j) (abs_nonneg _) (norm_nonneg _)
        _ = c * ‖h‖ := by simp; ring)
    (intervalIntegrable_const (μ := volume))
  have hconst_c : (∫ _t in (0 : ℝ)..1, c * ‖h‖) = c * ‖h‖ := by simp
  rwa [hconst_c] at hnorm_le


private lemma contDiff_succ_of_hasFDerivAt_sum (n : ℕ)
    {f : Vec3 → ℝ} {w : Fin 3 → Vec3 → ℝ}
    (hf : ∀ x : Vec3, HasFDerivAt f (∑ j : Fin 3, w j x • EuclideanSpace.proj (𝕜 := ℝ) j) x)
    (hw : ∀ j : Fin 3, ContDiff ℝ n (w j)) :
    ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f := by
  have hcast : (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by norm_cast
  rw [hcast, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hf x).differentiableAt, fun h => absurd h WithTop.coe_ne_top, ?_⟩
  have hfd_eq :
      fderiv ℝ f = fun x : Vec3 => ∑ j : Fin 3, w j x • EuclideanSpace.proj (𝕜 := ℝ) j := by
    ext x v
    rw [(hf x).fderiv]
  rw [hfd_eq]
  exact ContDiff.sum fun j _ => (hw j).smul contDiff_const

private lemma locallyIntegrable_of_memLp_ball_two {f : Vec3 → ℝ}
    (hf : ∀ R : ℝ, MemLp f 2 (volume.restrict (Metric.ball (0 : Vec3) R))) :
    LocallyIntegrable f volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_ball (0 : Vec3)
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hint : IntegrableOn f (Metric.ball (0 : Vec3) R) volume := (hf R).integrable one_le_two
  exact hint.mono_set hKR

private lemma integrable_locallyIntegrable_mul_compactSupport
    {F G : Vec3 → ℝ} (hF : LocallyIntegrable F volume)
    (hG : Continuous G) (hGcpt : HasCompactSupport G) :
    Integrable (fun x : Vec3 => F x * G x) volume := by
  have hGF_loc := locallyIntegrable_cont_mul hG hF
  have hon : IntegrableOn (fun x : Vec3 => G x * F x) (tsupport G) volume :=
    (locallyIntegrable_iff.mp hGF_loc) (tsupport G) hGcpt.isCompact
  refine (hon.integrable_indicator hGcpt.isCompact.measurableSet).congr
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport G
  · rw [Set.indicator_of_mem hx]; exact mul_comm _ _
  · dsimp only
    rw [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]

private lemma locallyIntegrable_finsetSum {ι : Type*} (s : Finset ι)
    {U : ι → Vec3 → ℝ} (hU : ∀ i ∈ s, LocallyIntegrable (U i) volume) :
    LocallyIntegrable (fun x : Vec3 => ∑ i ∈ s, U i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (locallyIntegrable_const (0 : ℝ) : LocallyIntegrable (fun _ : Vec3 => (0 : ℝ)) volume)
  | @insert a s ha ih =>
      have h1 : LocallyIntegrable (U a) volume := hU a (Finset.mem_insert_self a s)
      have h2 : LocallyIntegrable (fun x : Vec3 => ∑ i ∈ s, U i x) volume :=
        ih fun i hi => hU i (Finset.mem_insert_of_mem hi)
      refine (h1.add h2).congr (Eventually.of_forall fun x => ?_)
      simp [Finset.sum_insert ha]

private lemma weakDeriv_finsetSum {ι : Type*} (a : Fin 3) (s : Finset ι)
    {U dU : ι → Vec3 → ℝ}
    (hU : ∀ i ∈ s, LocallyIntegrable (U i) volume)
    (hdU : ∀ i ∈ s, LocallyIntegrable (dU i) volume)
    (hweak : ∀ i ∈ s, ∀ ζ : Vec3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      (∫ x : Vec3, U i x * pderiv3 a ζ x) = -∫ x : Vec3, dU i x * ζ x) :
    LocallyIntegrable (fun x => ∑ i ∈ s, U i x) volume ∧
    LocallyIntegrable (fun x => ∑ i ∈ s, dU i x) volume ∧
    ∀ ζ : Vec3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
      (∫ x : Vec3, (∑ i ∈ s, U i x) * pderiv3 a ζ x) =
        -∫ x : Vec3, (∑ i ∈ s, dU i x) * ζ x := by
  refine ⟨locallyIntegrable_finsetSum s hU, locallyIntegrable_finsetSum s hdU, ?_⟩
  intro ζ hζ hζ_cpt
  have hdpζ_cont : Continuous (pderiv3 a ζ) :=
    (contDiff_pderiv3 (n := 0) a hζ).continuous
  have hdpζ_cpt : HasCompactSupport (pderiv3 a ζ) := by
    refine HasCompactSupport.intro hζ_cpt.isCompact fun x hx => ?_
    have hz : ζ =ᶠ[nhds x] 0 := by
      rw [Filter.EventuallyEq, eventually_nhds_iff]
      exact ⟨(tsupport ζ)ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
        isOpen_compl_iff.mpr hζ_cpt.isCompact.isClosed, hx⟩
    simp [pderiv3, hz.fderiv_eq]
  have hint_U : ∀ i ∈ s, Integrable (fun x : Vec3 => U i x * pderiv3 a ζ x) volume :=
    fun i hi => integrable_locallyIntegrable_mul_compactSupport (hU i hi) hdpζ_cont hdpζ_cpt
  have hint_dU : ∀ i ∈ s, Integrable (fun x : Vec3 => dU i x * ζ x) volume :=
    fun i hi => integrable_locallyIntegrable_mul_compactSupport (hdU i hi) hζ.continuous hζ_cpt
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum s hint_U, integral_finsetSum s hint_dU, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i hi => hweak i hi ζ hζ hζ_cpt

private lemma integral_eq_setIntegral_ball_of_zero_outside
    {R : ℝ} {H : Vec3 → ℝ}
    (hzero : ∀ y : Vec3, R ≤ ‖y‖ → H y = 0) :
    (∫ y : Vec3, H y) = ∫ y in Metric.ball (0 : Vec3) R, H y := by
  rw [← MeasureTheory.integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Metric.ball (0 : Vec3) R
  · exact (Set.indicator_of_mem hy H).symm
  · rw [Set.indicator_of_notMem hy]
    have hge : R ≤ ‖y‖ := by
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hy
    exact hzero y hge

private lemma memLp_two_ball_finsetSum {ι : Type*} {R : ℝ} (s : Finset ι)
    {U : ι → Vec3 → ℝ}
    (hU : ∀ i ∈ s, MemLp (U i) 2 (volume.restrict (Metric.ball (0 : Vec3) R))) :
    MemLp (fun x : Vec3 => ∑ i ∈ s, U i x) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact MemLp.zero
  | @insert a s ha ih =>
      have h1 := hU a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi => hU i (Finset.mem_insert_of_mem hi)
      exact (h1.add h2).ae_eq (Eventually.of_forall fun x => by
        simp [Finset.sum_insert ha])

private lemma pderiv3_sub_of_diff (a : Fin 3) {f1 f2 : Vec3 → ℝ} {x : Vec3}
    (hf1 : DifferentiableAt ℝ f1 x) (hf2 : DifferentiableAt ℝ f2 x) :
    pderiv3 a (fun y => f1 y - f2 y) x = pderiv3 a f1 x - pderiv3 a f2 x := by
  unfold pderiv3
  rw [fderiv_fun_sub hf1 hf2, _root_.sub_apply]

private lemma exists_parallel_senWitten_spinor_single_L2
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3))
    (A : Fin 8) :
    ∃ ψA : SpinorField3,
      (∀ r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψA x r)) ∧
      (∀ r : Fin 8,
        MemLp (fun x : Vec3 => ψA x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
          (volume : Measure Vec3)) ∧
      (∀ (r : Fin 8) (j : Fin 3),
        MemLp (pderiv3 j (fun x : Vec3 => ψA x r)) 2 (volume : Measure Vec3)) ∧
      (∀ (x : Vec3) (j : Fin 3),
        senWittenCov3 g0 k0 ψA x j = 0) := by
  obtain ⟨hcd_M, _⟩ :=
    senWittenConnMat3_smooth_and_Lp hg_smooth hk_smooth hvac.riemannian hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3
  obtain ⟨φ, g, hφ_L6, hg_L2, hweak_deriv, hdirac_ae⟩ :=
    exists_weak_harmonic_senWitten_spinor_L6 hg_smooth hk_smooth hvac hh_c0
      hdh_L2 hdh_L3 hk_L2 hk_L3 A
  have hcov_ae :=
    harmonic_spinor_cov_eq_zero_ae hg_smooth hk_smooth hvac hh_c0 hh_L2
      hdh_L2 hdh_L3 hk_L2 hk_L3 A hφ_L6 hg_L2 hweak_deriv hdirac_ae
  let eA : Spinor8 := Pi.single A (1 : ℝ)
  let u0 : SpinorField3 := fun x r => eA r + φ x r
  have hu0_ball2 : ∀ (R : ℝ) (r : Fin 8),
      MemLp (fun x : Vec3 => u0 x r) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
    intro R r
    have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (memLp_two_ball_of_continuous continuous_const).add
      (((hφ_L6 r).restrict (Metric.ball (0 : Vec3) R)).mono_exponent (by norm_num))
  have hg_ball2 : ∀ (R : ℝ) (j : Fin 3) (r : Fin 8),
      MemLp (fun x : Vec3 => g j x r) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) :=
    fun R j r => (hg_L2 j r).restrict (Metric.ball (0 : Vec3) R)
  have hu0_loc : ∀ r : Fin 8, LocallyIntegrable (fun x : Vec3 => u0 x r) volume :=
    fun r => locallyIntegrable_of_memLp_ball_two (fun R => hu0_ball2 R r)
  have hg_loc : ∀ (j : Fin 3) (r : Fin 8), LocallyIntegrable (fun x : Vec3 => g j x r) volume :=
    fun j r => locallyIntegrable_of_memLp_ball_two (fun R => hg_ball2 R j r)
  have hu0_weak : ∀ (j : Fin 3) (r : Fin 8) (ζ : Vec3 → ℝ),
      ContDiff ℝ 1 ζ → HasCompactSupport ζ →
        (∫ x : Vec3, u0 x r * pderiv3 j ζ x) = -∫ x : Vec3, g j x r * ζ x := by
    intro j r ζ hζ hζ_cpt
    have hdpζ_cont : Continuous (pderiv3 j ζ) :=
      (contDiff_pderiv3 (n := 0) j hζ).continuous
    have hdpζ_cpt : HasCompactSupport (pderiv3 j ζ) := by
      refine HasCompactSupport.intro hζ_cpt.isCompact fun x hx => ?_
      have hz : ζ =ᶠ[nhds x] 0 := by
        rw [Filter.EventuallyEq, eventually_nhds_iff]
        exact ⟨(tsupport ζ)ᶜ, fun z hz => image_eq_zero_of_notMem_tsupport hz,
          isOpen_compl_iff.mpr hζ_cpt.isCompact.isClosed, hx⟩
      simp [pderiv3, hz.fderiv_eq]
    have hi1 : Integrable (fun x : Vec3 => eA r * pderiv3 j ζ x) volume :=
      integrable_locallyIntegrable_mul_compactSupport (locallyIntegrable_const (eA r))
        hdpζ_cont hdpζ_cpt
    have hi2 : Integrable (fun x : Vec3 => φ x r * pderiv3 j ζ x) volume :=
      integrable_locallyIntegrable_mul_compactSupport
        (locallyIntegrable_of_memLp_ball_two fun R => by
          have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Vec3) R)) :=
            ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
          exact ((hφ_L6 r).restrict (Metric.ball (0 : Vec3) R)).mono_exponent (by norm_num))
        hdpζ_cont hdpζ_cpt
    have hconst0 : (∫ x : Vec3, eA r * pderiv3 j ζ x) = 0 := by
      rw [integral_c1_mul_pderiv3_cpt j contDiff_const hζ hζ_cpt]
      simp [pderiv3]
    have hsplit :
        (∫ x : Vec3, u0 x r * pderiv3 j ζ x) =
          (∫ x : Vec3, eA r * pderiv3 j ζ x) + (∫ x : Vec3, φ x r * pderiv3 j ζ x) := by
      rw [← integral_add hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [u0]; ring)
    rw [hsplit, hconst0, zero_add, hweak_deriv j r ζ hζ hζ_cpt]
  let ε_fn : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε_fn k := fun k => by dsimp [ε_fn]; positivity
  have hε_le1 : ∀ k : ℕ, ε_fn k ≤ 1 := fun k => by
    dsimp [ε_fn]
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  let U : Fin 8 → ℕ → Vec3 → ℝ := fun r k => mollifyScalar3 (ε_fn k) (fun y => u0 y r)
  have hU_cd_top : ∀ (r : Fin 8) (k : ℕ), ContDiff ℝ (⊤ : ℕ∞) (U r k) :=
    fun r k => mollifyScalar3_contDiff (hε_pos k) (hu0_loc r)
  -- Step 1: Cutoff `H² ↪ L^∞` Agmon bootstrap giving uniform Cauchyness of `U r` on every ball
  obtain ⟨C_agmon, hC_agmon_pos, h_agmon⟩ := agmon_sobolev_linfty_le_h2_c2c
  obtain ⟨_, _, _, _, hrad_prop⟩ := radCutoff3_properties
  have hU_unif_cauchy :
      ∀ (r : Fin 8) (m : ℕ) {ε : ℝ}, 0 < ε →
        ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, ∀ x ∈ Metric.closedBall (0 : Vec3) ((m : ℝ) + 1),
          |U r k x - U r l x| < ε := by
    intro r m ε hε
    let Rm : ℝ := (m : ℝ) + 3
    have hRm_pos : 0 < Rm := by dsimp [Rm]; positivity
    obtain ⟨hχ_cd, _, _, hχ_one, hχ_zero, hχ_d1_zero, _, hχ_d2_zero, _⟩ := hrad_prop hRm_pos
    let χ : Vec3 → ℝ := radCutoff3 Rm
    let R_out : ℝ := 2 * Rm + 1
    let B_big : Set Vec3 := Metric.ball (0 : Vec3) (R_out + 2)
    have hB_big_pos : 0 < R_out + 2 := by dsimp [R_out, Rm]; positivity
    let v : Vec3 → ℝ := fun x => χ x * u0 x r
    let b0 : Fin 3 → Vec3 → ℝ := fun a => pderiv3 a χ
    let bs : Fin 3 → Fin 8 → Vec3 → ℝ :=
      fun a s x => -χ x * senWittenConnMat3 g0 k0 x a r s
    let w1' : Fin 3 → Vec3 → ℝ :=
      fun a x => b0 a x * u0 x r + ∑ s : Fin 8, bs a s x * u0 x s
    let z0 : Fin 3 → Vec3 → ℝ :=
      fun a x => pderiv3 a (b0 a) x * u0 x r + b0 a x * g a x r
    let zs : Fin 3 → Fin 8 → Vec3 → ℝ :=
      fun a s x => pderiv3 a (bs a s) x * u0 x s + bs a s x * g a x s
    let z : Fin 3 → Vec3 → ℝ :=
      fun a x => z0 a x + ∑ s : Fin 8, zs a s x
    have hb0_cd1 : ∀ a : Fin 3, ContDiff ℝ 1 (b0 a) :=
      fun a => contDiff_pderiv3 (n := 1) a (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top))
    have hbs_cd2 : ∀ (a : Fin 3) (s : Fin 8), ContDiff ℝ 2 (bs a s) :=
      fun a s => ((hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)).neg).mul (hcd_M a r s)
    have hbs_cd1 : ∀ (a : Fin 3) (s : Fin 8), ContDiff ℝ 1 (bs a s) :=
      fun a s => (hbs_cd2 a s).of_le one_le_two
    have hw1_first : ∀ a : Fin 3,
        LocallyIntegrable v volume ∧
        ∀ ζ : Vec3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          (∫ x : Vec3, v x * pderiv3 a ζ x) = -∫ x : Vec3, w1' a x * ζ x := by
      intro a
      obtain ⟨hv_loc_a, _, hvw1⟩ :=
        weakDeriv_c1_mul a (hχ_cd.of_le (WithTop.coe_le_coe.mpr le_top)) (hu0_loc r) (hg_loc a r) (hu0_weak a r)
      refine ⟨hv_loc_a, fun ζ hζ hζ_cpt => ?_⟩
      rw [hvw1 ζ hζ hζ_cpt]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hcov_ae a r] with x hx
      have hmulVec :
          ((senWittenConnMat3 g0 k0 x a).mulVec (eA + φ x)) r =
            ∑ s : Fin 8, senWittenConnMat3 g0 k0 x a r s * u0 x s := by
        simp [Matrix.mulVec, dotProduct, u0, eA]
      rw [hmulVec] at hx
      have hgx : g a x r = -(∑ s : Fin 8, senWittenConnMat3 g0 k0 x a r s * u0 x s) :=
        eq_neg_of_add_eq_zero_left hx
      dsimp only [w1', b0, bs, χ]
      rw [hgx]
      congr 1
      congr 1
      rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    have hv_loc : LocallyIntegrable v volume := (hw1_first 0).1
    have hw1'_second : ∀ a : Fin 3,
        LocallyIntegrable (w1' a) volume ∧
        LocallyIntegrable (z a) volume ∧
        ∀ ζ : Vec3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
          (∫ x : Vec3, w1' a x * pderiv3 a ζ x) = -∫ x : Vec3, z a x * ζ x := by
      intro a
      obtain ⟨hbu0_loc, hz0_loc, hbu0_weak⟩ :=
        weakDeriv_c1_mul a (hb0_cd1 a) (hu0_loc r) (hg_loc a r) (hu0_weak a r)
      have hbs_all : ∀ s : Fin 8,
          LocallyIntegrable (fun x => bs a s x * u0 x s) volume ∧
          LocallyIntegrable (zs a s) volume ∧
          ∀ ζ : Vec3 → ℝ, ContDiff ℝ 1 ζ → HasCompactSupport ζ →
            (∫ x : Vec3, (bs a s x * u0 x s) * pderiv3 a ζ x) =
              -∫ x : Vec3, zs a s x * ζ x :=
        fun s => weakDeriv_c1_mul a (hbs_cd1 a s) (hu0_loc s) (hg_loc a s) (hu0_weak a s)
      obtain ⟨hsum_u_loc, hsum_z_loc, hsum_weak⟩ :=
        weakDeriv_finsetSum a Finset.univ
          (U := fun s x => bs a s x * u0 x s) (dU := fun s => zs a s)
          (fun s _ => (hbs_all s).1) (fun s _ => (hbs_all s).2.1) (fun s _ => (hbs_all s).2.2)
      refine ⟨hbu0_loc.add hsum_u_loc, hz0_loc.add hsum_z_loc, fun ζ hζ hζ_cpt => ?_⟩
      have hdpζ_cont : Continuous (pderiv3 a ζ) :=
        (contDiff_pderiv3 (n := 0) a hζ).continuous
      have hdpζ_cpt : HasCompactSupport (pderiv3 a ζ) := by
        refine HasCompactSupport.intro hζ_cpt.isCompact fun x hx => ?_
        have hz_eq : ζ =ᶠ[nhds x] 0 := by
          rw [Filter.EventuallyEq, eventually_nhds_iff]
          exact ⟨(tsupport ζ)ᶜ, fun y hy => image_eq_zero_of_notMem_tsupport hy,
            isOpen_compl_iff.mpr hζ_cpt.isCompact.isClosed, hx⟩
        simp [pderiv3, hz_eq.fderiv_eq]
      have hi_l1 := integrable_locallyIntegrable_mul_compactSupport hbu0_loc hdpζ_cont hdpζ_cpt
      have hi_l2 := integrable_locallyIntegrable_mul_compactSupport hsum_u_loc hdpζ_cont hdpζ_cpt
      have hi_r1 := integrable_locallyIntegrable_mul_compactSupport hz0_loc hζ.continuous hζ_cpt
      have hi_r2 := integrable_locallyIntegrable_mul_compactSupport hsum_z_loc hζ.continuous hζ_cpt
      have hlhs :
          (∫ x : Vec3, w1' a x * pderiv3 a ζ x) =
            (∫ x : Vec3, (b0 a x * u0 x r) * pderiv3 a ζ x) +
            (∫ x : Vec3, (∑ s : Fin 8, bs a s x * u0 x s) * pderiv3 a ζ x) := by
        rw [← integral_add hi_l1 hi_l2]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [w1']; ring)
      have hrhs :
          (∫ x : Vec3, z a x * ζ x) =
            (∫ x : Vec3, z0 a x * ζ x) +
            (∫ x : Vec3, (∑ s : Fin 8, zs a s x) * ζ x) := by
        rw [← integral_add hi_r1 hi_r2]
        exact integral_congr_ae (Eventually.of_forall fun x => by dsimp only [z]; ring)
      rw [hlhs, hrhs, hbu0_weak ζ hζ hζ_cpt, hsum_weak ζ hζ hζ_cpt]
      ring
    -- Support and local `L²` properties of `v` and `z a`
    have hv_zero_out : ∀ y : Vec3, R_out ≤ ‖y‖ → v y = 0 := by
      intro y hy
      have h2Rm : 2 * Rm ≤ ‖y‖ := by dsimp [R_out] at hy; linarith
      dsimp only [v, χ]
      rw [hχ_zero y h2Rm, zero_mul]
    have hz_zero_out : ∀ (a : Fin 3) (y : Vec3), R_out ≤ ‖y‖ → z a y = 0 := by
      intro a y hy
      have hgt : 2 * Rm < ‖y‖ := by dsimp [R_out] at hy; linarith
      have hχ0 : χ y = 0 := hχ_zero y (le_of_lt hgt)
      have hb0_0 : b0 a y = 0 := hχ_d1_zero a y (Or.inr hgt)
      have hdb0_0 : pderiv3 a (b0 a) y = 0 := hχ_d2_zero a a y (Or.inr hgt)
      have hbs_0 : ∀ s : Fin 8, bs a s y = 0 := fun s => by
        dsimp only [bs]; rw [hχ0, neg_zero, zero_mul]
      have hdbs_0 : ∀ s : Fin 8, pderiv3 a (bs a s) y = 0 := by
        intro s
        have hnhds : bs a s =ᶠ[nhds y] 0 := by
          rw [Filter.EventuallyEq, eventually_nhds_iff]
          refine ⟨{w : Vec3 | 2 * Rm < ‖w‖}, fun w hw => ?_,
            isOpen_lt continuous_const continuous_norm, hgt⟩
          dsimp only [bs, χ, Pi.zero_apply]
          rw [hχ_zero w (le_of_lt hw), neg_zero, zero_mul]
        simp [pderiv3, hnhds.fderiv_eq]
      dsimp only [z, z0, zs]
      simp [hb0_0, hdb0_0, hbs_0, hdbs_0]
    have hv_ball_L2 : ∀ R : ℝ, MemLp v 2 (volume.restrict (Metric.ball (0 : Vec3) R)) :=
      fun R => memLp_two_ball_cont_mul hχ_cd.continuous (hu0_ball2 R r)
    have hz_ball_L2 : ∀ (a : Fin 3) (R : ℝ),
        MemLp (z a) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) := by
      intro a R
      have hz0_R : MemLp (z0 a) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) :=
        (memLp_two_ball_cont_mul (contDiff_pderiv3 (n := 0) a (hb0_cd1 a)).continuous
          (hu0_ball2 R r)).add
          (memLp_two_ball_cont_mul (hb0_cd1 a).continuous (hg_ball2 R a r))
      have hzs_R : ∀ s : Fin 8, MemLp (zs a s) 2 (volume.restrict (Metric.ball (0 : Vec3) R)) :=
        fun s =>
          (memLp_two_ball_cont_mul (contDiff_pderiv3 (n := 0) a (hbs_cd1 a s)).continuous
            (hu0_ball2 R s)).add
            (memLp_two_ball_cont_mul (hbs_cd1 a s).continuous (hg_ball2 R a s))
      exact hz0_R.add (memLp_two_ball_finsetSum Finset.univ fun s _ => hzs_R s)
    let V : ℕ → Vec3 → ℝ := fun k => mollifyScalar3 (ε_fn k) v
    have hV_cd : ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (V k) :=
      fun k => mollifyScalar3_contDiff (hε_pos k) hv_loc
    have hV_zero_out : ∀ (k : ℕ) (y : Vec3), R_out + 1 ≤ ‖y‖ → V k y = 0 := by
      intro k y hy
      exact mollifyScalar3_zero_outside_of_zero_outside (hε_pos k) hv_zero_out
        (by linarith [hε_le1 k])
    have hV_cpt : ∀ k : ℕ, HasCompactSupport (V k) := by
      intro k
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec3) (R_out + 1)) fun y hy => ?_
      have hge : R_out + 1 ≤ ‖y‖ :=
        le_of_lt (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy)
      exact hV_zero_out k y hge
    have hddV_eq : ∀ (k : ℕ) (a : Fin 3) (y : Vec3),
        pderiv3 a (pderiv3 a (V k)) y = mollifyScalar3 (ε_fn k) (z a) y := by
      intro k a y
      have hd1 : pderiv3 a (V k) = mollifyScalar3 (ε_fn k) (w1' a) := by
        ext w
        exact pderiv3_mollifyScalar3_of_weakDeriv a (hε_pos k) hv_loc (hw1'_second a).1
          (fun φ hφ hφ_cpt => (hw1_first a).2 φ (hφ.of_le one_le_two) hφ_cpt) w
      rw [hd1]
      exact pderiv3_mollifyScalar3_of_weakDeriv a (hε_pos k) (hw1'_second a).1 (hw1'_second a).2.1
        (fun φ hφ hφ_cpt => (hw1'_second a).2.2 φ (hφ.of_le one_le_two) hφ_cpt) y
    have hddV_zero_out : ∀ (k : ℕ) (a : Fin 3) (y : Vec3),
        R_out + 1 ≤ ‖y‖ → pderiv3 a (pderiv3 a (V k)) y = 0 := by
      intro k a y hy
      rw [hddV_eq k a y]
      exact mollifyScalar3_zero_outside_of_zero_outside (hε_pos k) (hz_zero_out a)
        (by linarith [hε_le1 k])
    let E_seq : ℕ → ℝ := fun k =>
      (∫ y in B_big, (V k y - v y) ^ 2) +
        ∑ a : Fin 3, ∫ y in B_big, (pderiv3 a (pderiv3 a (V k)) y - z a y) ^ 2
    have hE_tend : Tendsto E_seq atTop (nhds 0) := by
      have hv_lim : Tendsto (fun k : ℕ => ∫ y in B_big, (V k y - v y) ^ 2) atTop (nhds 0) :=
        (tendsto_mollifyScalar3_l2_ball hB_big_pos hv_loc
          (hv_ball_L2 ((R_out + 2) + 1)).integrable_sq).comp tendsto_inv_add_one_nhdsWithin_Ioi
      have hz_lim : ∀ a : Fin 3,
          Tendsto (fun k : ℕ => ∫ y in B_big, (pderiv3 a (pderiv3 a (V k)) y - z a y) ^ 2)
            atTop (nhds 0) := by
        intro a
        have h := (tendsto_mollifyScalar3_l2_ball hB_big_pos (hw1'_second a).2.1
          (hz_ball_L2 a ((R_out + 2) + 1)).integrable_sq).comp tendsto_inv_add_one_nhdsWithin_Ioi
        refine h.congr' (Eventually.of_forall fun k => ?_)
        dsimp only [Function.comp_apply]
        exact integral_congr_ae (Eventually.of_forall fun y => by
          dsimp only; rw [hddV_eq k a y])
      have hsum := hv_lim.add (tendsto_finsetSum Finset.univ fun a _ => hz_lim a)
      simpa [E_seq] using hsum
    have hV_diff_agmon : ∀ (k l : ℕ) (x : Vec3),
        (V k x - V l x) ^ 2 ≤ C_agmon * (2 * E_seq k + 2 * E_seq l) := by
      intro k l x
      have hcd_kl : ContDiff ℝ 2 (fun y => V k y - V l y) :=
        ((hV_cd k).of_le (WithTop.coe_le_coe.mpr le_top)).sub ((hV_cd l).of_le (WithTop.coe_le_coe.mpr le_top))
      have hcpt_kl : HasCompactSupport (fun y => V k y - V l y) := (hV_cpt k).sub (hV_cpt l)
      have hag := h_agmon (fun y => V k y - V l y) hcd_kl hcpt_kl x
      have hdd_sub : ∀ (a : Fin 3) (y : Vec3),
          pderiv3 a (pderiv3 a (fun w => V k w - V l w)) y =
            pderiv3 a (pderiv3 a (V k)) y - pderiv3 a (pderiv3 a (V l)) y := by
        intro a y
        have hd1_eq : pderiv3 a (fun w => V k w - V l w) =
            fun w => pderiv3 a (V k) w - pderiv3 a (V l) w := by
          ext w
          exact pderiv3_sub_of_diff a
            (((hV_cd k).of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero w)
            (((hV_cd l).of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero w)
        rw [hd1_eq]
        exact pderiv3_sub_of_diff a
          ((contDiff_pderiv3 (n := 1) a ((hV_cd k).of_le (WithTop.coe_le_coe.mpr le_top))).differentiable one_ne_zero y)
          ((contDiff_pderiv3 (n := 1) a ((hV_cd l).of_le (WithTop.coe_le_coe.mpr le_top))).differentiable one_ne_zero y)
      have h0_L2 :
          (∫ y : Vec3, (V k y - V l y) ^ 2) ≤
            2 * (∫ y in B_big, (V k y - v y) ^ 2) +
            2 * (∫ y in B_big, (V l y - v y) ^ 2) := by
        rw [integral_eq_setIntegral_ball_of_zero_outside (R := R_out + 2) fun y hy => by
          have hge : R_out + 1 ≤ ‖y‖ := by linarith
          rw [hV_zero_out k y hge, hV_zero_out l y hge]; ring]
        have hi_kl : IntegrableOn (fun y => (V k y - V l y) ^ 2) B_big volume :=
          ((memLp_two_ball_of_continuous (hV_cd k).continuous).sub
            (memLp_two_ball_of_continuous (hV_cd l).continuous)).integrable_sq
        have hi_kv : IntegrableOn (fun y => (V k y - v y) ^ 2) B_big volume :=
          ((memLp_two_ball_of_continuous (hV_cd k).continuous).sub
            (hv_ball_L2 (R_out + 2))).integrable_sq
        have hi_lv : IntegrableOn (fun y => (V l y - v y) ^ 2) B_big volume :=
          ((memLp_two_ball_of_continuous (hV_cd l).continuous).sub
            (hv_ball_L2 (R_out + 2))).integrable_sq
        have hdom : IntegrableOn (fun y => 2 * (V k y - v y) ^ 2 + 2 * (V l y - v y) ^ 2) B_big volume :=
          (hi_kv.const_mul 2).add (hi_lv.const_mul 2)
        have hmono := integral_mono hi_kl hdom fun y => by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg ((V k y - v y) + (V l y - v y))]
        rwa [integral_add (hi_kv.const_mul 2) (hi_lv.const_mul 2),
          integral_const_mul, integral_const_mul] at hmono
      have ha_L2 : ∀ a : Fin 3,
          (∫ y : Vec3, (pderiv3 a (pderiv3 a (fun w => V k w - V l w)) y) ^ 2) ≤
            2 * (∫ y in B_big, (pderiv3 a (pderiv3 a (V k)) y - z a y) ^ 2) +
            2 * (∫ y in B_big, (pderiv3 a (pderiv3 a (V l)) y - z a y) ^ 2) := by
        intro a
        simp_rw [hdd_sub a]
        rw [integral_eq_setIntegral_ball_of_zero_outside (R := R_out + 2) fun y hy => by
          have hge : R_out + 1 ≤ ‖y‖ := by linarith
          rw [hddV_zero_out k a y hge, hddV_zero_out l a y hge]; ring]
        have hddVk_cont : Continuous (pderiv3 a (pderiv3 a (V k))) :=
          (contDiff_pderiv3 (n := 0) a
            (contDiff_pderiv3 (n := 1) a ((hV_cd k).of_le (WithTop.coe_le_coe.mpr le_top)))).continuous
        have hddVl_cont : Continuous (pderiv3 a (pderiv3 a (V l))) :=
          (contDiff_pderiv3 (n := 0) a
            (contDiff_pderiv3 (n := 1) a ((hV_cd l).of_le (WithTop.coe_le_coe.mpr le_top)))).continuous
        have hi_kl : IntegrableOn
            (fun y => (pderiv3 a (pderiv3 a (V k)) y - pderiv3 a (pderiv3 a (V l)) y) ^ 2)
            B_big volume :=
          ((memLp_two_ball_of_continuous hddVk_cont).sub
            (memLp_two_ball_of_continuous hddVl_cont)).integrable_sq
        have hi_kz : IntegrableOn
            (fun y => (pderiv3 a (pderiv3 a (V k)) y - z a y) ^ 2) B_big volume :=
          ((memLp_two_ball_of_continuous hddVk_cont).sub
            (hz_ball_L2 a (R_out + 2))).integrable_sq
        have hi_lz : IntegrableOn
            (fun y => (pderiv3 a (pderiv3 a (V l)) y - z a y) ^ 2) B_big volume :=
          ((memLp_two_ball_of_continuous hddVl_cont).sub
            (hz_ball_L2 a (R_out + 2))).integrable_sq
        have hdom : IntegrableOn (fun y => 2 * (pderiv3 a (pderiv3 a (V k)) y - z a y) ^ 2 + 2 * (pderiv3 a (pderiv3 a (V l)) y - z a y) ^ 2) B_big volume :=
          (hi_kz.const_mul 2).add (hi_lz.const_mul 2)
        have hmono := integral_mono hi_kl hdom fun y => by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg ((pderiv3 a (pderiv3 a (V k)) y - z a y) +
            (pderiv3 a (pderiv3 a (V l)) y - z a y))]
        rwa [integral_add (hi_kz.const_mul 2) (hi_lz.const_mul 2),
          integral_const_mul, integral_const_mul] at hmono
      have hsum_a := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => ha_L2 a
      have htot_le :
          (∫ y : Vec3, (V k y - V l y) ^ 2) +
            (∑ a : Fin 3, ∫ y : Vec3,
              (pderiv3 a (pderiv3 a (fun w => V k w - V l w)) y) ^ 2) ≤
            2 * E_seq k + 2 * E_seq l := by
        dsimp only [E_seq]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_a
        linarith
      exact le_trans hag (mul_le_mul_of_nonneg_left htot_le (le_of_lt hC_agmon_pos))
    have hV_eq_U : ∀ (k : ℕ) {x : Vec3},
        x ∈ Metric.closedBall (0 : Vec3) ((m : ℝ) + 1) → V k x = U r k x := by
      intro k x hx
      rw [Metric.mem_closedBall, dist_zero_right] at hx
      refine mollifyScalar3_eq_on_ball_of_eq_on_larger_ball (hε_pos k)
        (R1 := (m : ℝ) + 1) (R2 := Rm) (by dsimp [Rm]; linarith [hε_le1 k])
        (fun y hy => ?_) hx
      dsimp only [v, χ]
      rw [hχ_one y hy, one_mul]
    have hδ_pos : 0 < ε ^ 2 / (4 * C_agmon) := div_pos (sq_pos_of_pos hε) (by positivity)
    have hev := (Metric.tendsto_atTop.mp hE_tend) (ε ^ 2 / (4 * C_agmon)) hδ_pos
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk l hl x hx => ?_⟩
    have hEk : E_seq k < ε ^ 2 / (4 * C_agmon) := by
      have hd := hN k hk
      have hEnn : 0 ≤ E_seq k :=
        add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hEnn] at hd
    have hEl : E_seq l < ε ^ 2 / (4 * C_agmon) := by
      have hd := hN l hl
      have hEnn : 0 ≤ E_seq l :=
        add_nonneg (integral_nonneg fun _ => sq_nonneg _)
          (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg hEnn] at hd
    have hsq_lt : (U r k x - U r l x) ^ 2 < ε ^ 2 := by
      rw [← hV_eq_U k hx, ← hV_eq_U l hx]
      have h1 := hV_diff_agmon k l x
      have h2 : C_agmon * (2 * E_seq k + 2 * E_seq l) <
          C_agmon * (2 * (ε ^ 2 / (4 * C_agmon)) + 2 * (ε ^ 2 / (4 * C_agmon))) :=
        mul_lt_mul_of_pos_left (by linarith) hC_agmon_pos
      have h3 : C_agmon * (2 * (ε ^ 2 / (4 * C_agmon)) + 2 * (ε ^ 2 / (4 * C_agmon))) = ε ^ 2 := by
        field_simp [ne_of_gt hC_agmon_pos]
        ring
      linarith
    rw [← sq_abs] at hsq_lt
    exact lt_of_pow_lt_pow_left₀ 2 (le_of_lt hε) hsq_lt
  -- Step 2: Construct `ψA` as the uniform limit on every closed ball
  have hcauchy_pt : ∀ (r : Fin 8) (x : Vec3), CauchySeq (fun k : ℕ => U r k x) := by
    intro r x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let m : ℕ := Nat.ceil ‖x‖
    have hx_mem : x ∈ Metric.closedBall (0 : Vec3) ((m : ℝ) + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hceil : ‖x‖ ≤ (m : ℝ) := Nat.le_ceil ‖x‖
      linarith
    obtain ⟨N, hN⟩ := hU_unif_cauchy r m hε
    refine ⟨N, fun k hk l hl => ?_⟩
    rw [Real.dist_eq]
    exact hN k hk l hl x hx_mem
  let ψA : SpinorField3 := fun x r =>
    Classical.choose (cauchySeq_tendsto_of_complete (hcauchy_pt r x))
  have hU_pt : ∀ (r : Fin 8) (x : Vec3),
      Tendsto (fun k : ℕ => U r k x) atTop (nhds (ψA x r)) :=
    fun r x => Classical.choose_spec (cauchySeq_tendsto_of_complete (hcauchy_pt r x))
  have hU_unif : ∀ (r : Fin 8) (R : ℝ), 0 ≤ R →
      TendstoUniformlyOn (U r) (fun x => ψA x r) atTop (Metric.closedBall (0 : Vec3) R) := by
    intro r R _hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let m : ℕ := Nat.ceil R
    have hR_le : R ≤ (m : ℝ) + 1 := by
      have hceil : R ≤ (m : ℝ) := Nat.le_ceil R
      linarith
    obtain ⟨N, hN⟩ := hU_unif_cauchy r m (half_pos hε)
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk x hx => ?_⟩
    have hx_m : x ∈ Metric.closedBall (0 : Vec3) ((m : ℝ) + 1) :=
      Metric.closedBall_subset_closedBall hR_le hx
    have hle_half : |ψA x r - U r k x| ≤ ε / 2 := by
      have hlim : Tendsto (fun l : ℕ => |U r l x - U r k x|) atTop (nhds |ψA x r - U r k x|) :=
        ((hU_pt r x).sub tendsto_const_nhds).abs
      refine le_of_tendsto hlim ?_
      rw [Filter.eventually_atTop]
      refine ⟨N, fun l hl => ?_⟩
      rw [abs_sub_comm]
      exact le_of_lt (hN k hk l hl x hx_m)
    rw [Real.dist_eq]
    linarith
  have hψA_cont : ∀ r : Fin 8, Continuous (fun x : Vec3 => ψA x r) := by
    intro r
    rw [continuous_iff_continuousAt]
    intro x
    let R : ℝ := ‖x‖ + 1
    have hR_nn : 0 ≤ R := by dsimp [R]; positivity
    have hon : ContinuousOn (fun y => ψA y r) (Metric.closedBall (0 : Vec3) R) :=
      (hU_unif r R hR_nn).continuousOn
        (Eventually.of_forall fun k => (hU_cd_top r k).continuous.continuousOn).frequently
    exact hon.continuousAt (Metric.closedBall_mem_nhds_of_mem
      (by simp only [Metric.mem_ball, dist_zero_right, R]; linarith))
  -- Step 3: `ψA · r =ᵐ[volume] u0 · r`, hence `ψA · r - eA r ∈ L⁶(ℝ³)`
  have hψA_ae : ∀ r : Fin 8, (fun x : Vec3 => ψA x r) =ᵐ[volume] (fun x : Vec3 => u0 x r) := by
    intro r
    have hball_ae : ∀ n : ℕ,
        ∀ᵐ x : Vec3 ∂(volume.restrict (Metric.ball (0 : Vec3) ((n : ℝ) + 1))),
          ψA x r = u0 x r := by
      intro n
      let Rn : ℝ := (n : ℝ) + 1
      have hRn_pos : 0 < Rn := by dsimp [Rn]; positivity
      let Bn : Set Vec3 := Metric.ball (0 : Vec3) Rn
      have : IsFiniteMeasure (volume.restrict Bn) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hunif_L2 :
          Tendsto (fun k : ℕ => ∫ x in Bn, (U r k x - ψA x r) ^ 2) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        let M_vol : ℝ := (volume Bn).toReal + 1
        have hM_pos : 0 < M_vol := by dsimp [M_vol]; positivity
        let δ : ℝ := Real.sqrt (ε / M_vol)
        have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hM_pos)
        have hunif := Metric.tendstoUniformlyOn_iff.mp (hU_unif r Rn (le_of_lt hRn_pos)) δ hδ_pos
        rw [Filter.eventually_atTop] at hunif
        obtain ⟨N, hN⟩ := hunif
        refine ⟨N, fun k hk => ?_⟩
        have hnn : 0 ≤ ∫ x in Bn, (U r k x - ψA x r) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
        have hi_diff : IntegrableOn (fun x => (U r k x - ψA x r) ^ 2) Bn volume :=
          ((memLp_two_ball_of_continuous (hU_cd_top r k).continuous).sub
            (memLp_two_ball_of_continuous (hψA_cont r))).integrable_sq
        have hmono :
            (∫ x in Bn, (U r k x - ψA x r) ^ 2) ≤ ∫ _x in Bn, δ ^ 2 := by
          refine setIntegral_mono_on hi_diff (integrableOn_const (hs := measure_ball_lt_top.ne))
            measurableSet_ball fun x hx => ?_
          have hx_cb : x ∈ Metric.closedBall (0 : Vec3) Rn := Metric.ball_subset_closedBall hx
          have hd := hN k hk x hx_cb
          rw [Real.dist_eq, abs_sub_comm] at hd
          calc (U r k x - ψA x r) ^ 2 = |U r k x - ψA x r| ^ 2 := (sq_abs _).symm
            _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (le_of_lt hd) 2
        have hconst_Bn : (∫ _x in Bn, δ ^ 2) = (volume Bn).toReal * δ ^ 2 := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
        rw [hconst_Bn] at hmono
        have hδ2 : δ ^ 2 = ε / M_vol := Real.sq_sqrt (le_of_lt (div_pos hε hM_pos))
        rw [hδ2] at hmono
        have hlt : (volume Bn).toReal * (ε / M_vol) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hM_pos]
          dsimp [M_vol]
          nlinarith [ENNReal.toReal_nonneg (a := volume Bn)]
        exact lt_of_le_of_lt hmono hlt
      have hmoll_L2 :
          Tendsto (fun k : ℕ => ∫ x in Bn, (U r k x - u0 x r) ^ 2) atTop (nhds 0) :=
        (tendsto_mollifyScalar3_l2_ball hRn_pos (hu0_loc r)
          (hu0_ball2 (Rn + 1) r).integrable_sq).comp tendsto_inv_add_one_nhdsWithin_Ioi
      have hi_ψu : IntegrableOn (fun x => (ψA x r - u0 x r) ^ 2) Bn volume :=
        ((memLp_two_ball_of_continuous (hψA_cont r)).sub (hu0_ball2 Rn r)).integrable_sq
      have hle_k : ∀ k : ℕ,
          (∫ x in Bn, (ψA x r - u0 x r) ^ 2) ≤
            2 * (∫ x in Bn, (U r k x - ψA x r) ^ 2) +
            2 * (∫ x in Bn, (U r k x - u0 x r) ^ 2) := by
        intro k
        have hi1 : IntegrableOn (fun x => (U r k x - ψA x r) ^ 2) Bn volume :=
          ((memLp_two_ball_of_continuous (hU_cd_top r k).continuous).sub
            (memLp_two_ball_of_continuous (hψA_cont r))).integrable_sq
        have hi2 : IntegrableOn (fun x => (U r k x - u0 x r) ^ 2) Bn volume :=
          ((memLp_two_ball_of_continuous (hU_cd_top r k).continuous).sub
            (hu0_ball2 Rn r)).integrable_sq
        have hdom : IntegrableOn (fun x => 2 * (U r k x - ψA x r) ^ 2 + 2 * (U r k x - u0 x r) ^ 2) Bn volume :=
          (hi1.const_mul 2).add (hi2.const_mul 2)
        have hmono := integral_mono hi_ψu hdom fun x => by
          dsimp only [Pi.add_apply]
          nlinarith [sq_nonneg ((U r k x - ψA x r) + (U r k x - u0 x r))]
        rwa [integral_add (hi1.const_mul 2) (hi2.const_mul 2),
          integral_const_mul, integral_const_mul] at hmono
      have hrhs_tend :
          Tendsto
            (fun k : ℕ =>
              2 * (∫ x in Bn, (U r k x - ψA x r) ^ 2) +
              2 * (∫ x in Bn, (U r k x - u0 x r) ^ 2))
            atTop (nhds 0) := by
        simpa using (hunif_L2.const_mul 2).add (hmoll_L2.const_mul 2)
      have hle0 : (∫ x in Bn, (ψA x r - u0 x r) ^ 2) ≤ 0 :=
        ge_of_tendsto hrhs_tend (Eventually.of_forall hle_k)
      have hnn0 : 0 ≤ ∫ x in Bn, (ψA x r - u0 x r) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      have hint_zero : (∫ x in Bn, (ψA x r - u0 x r) ^ 2) = 0 := le_antisymm hle0 hnn0
      have hae_sq := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun _ => sq_nonneg _) hi_ψu).mp hint_zero
      filter_upwards [hae_sq] with x hx
      dsimp only [Pi.zero_apply] at hx
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    rw [Filter.EventuallyEq, ae_iff]
    let S : Set Vec3 := {x : Vec3 | ¬ψA x r = u0 x r}
    have hS_union : S = ⋃ n : ℕ, (S ∩ Metric.ball (0 : Vec3) ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
      refine ⟨fun hx => ?_, fun ⟨_, hx, _⟩ => hx⟩
      refine ⟨Nat.ceil ‖x‖, hx, ?_⟩
      have hceil : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil ‖x‖
      linarith
    rw [show {a : Vec3 | ¬ψA a r = u0 a r} = S from rfl, hS_union]
    refine measure_iUnion_null fun n => ?_
    have hn := ae_iff.mp (hball_ae n)
    rwa [Measure.restrict_apply' measurableSet_ball] at hn
  have hψA_sub_L6 : ∀ r : Fin 8,
      MemLp (fun x : Vec3 => ψA x r - eA r) 6 (volume : Measure Vec3) := by
    intro r
    refine (hφ_L6 r).ae_eq ?_
    filter_upwards [hψA_ae r] with x hx
    dsimp only [u0] at hx
    linarith
  -- Step 4: Uniform convergence of `pderiv3 j (U r k)` to `w r j := -(M_j ψA)_r`, `C³` bootstrap
  let w : Fin 8 → Fin 3 → Vec3 → ℝ :=
    fun r j x => -((senWittenConnMat3 g0 k0 x j).mulVec (ψA x)) r
  have hw_cont : ∀ (r : Fin 8) (j : Fin 3), Continuous (w r j) :=
    fun r j => (continuous_connMat_mulVec3 hcd_M hψA_cont j r).neg
  have hg_ae_w : ∀ (j : Fin 3) (r : Fin 8),
      (fun x : Vec3 => g j x r) =ᵐ[volume] w r j := by
    intro j r
    have hall_ψ : ∀ᵐ x : Vec3 ∂volume, ∀ s : Fin 8, ψA x s = u0 x s :=
      Filter.eventually_all.mpr hψA_ae
    filter_upwards [hcov_ae j r, hall_ψ] with x hcov hx_all
    have hvec_eq : ψA x = eA + φ x := by
      ext s; exact hx_all s
    dsimp only [w]
    rw [hvec_eq]
    linarith
  have hdU_eq_moll : ∀ (r : Fin 8) (j : Fin 3) (k : ℕ),
      pderiv3 j (U r k) = mollifyScalar3 (ε_fn k) (w r j) := by
    intro r j k
    ext x
    have h1 := pderiv3_mollifyScalar3_of_weakDeriv j (hε_pos k) (hu0_loc r) (hg_loc j r)
      (fun φ hφ hφ_cpt => hu0_weak j r φ (hφ.of_le one_le_two) hφ_cpt) x
    exact h1.trans (mollifyScalar3_congr_ae (ε_fn k) (hg_ae_w j r) x)
  have hdU_unif : ∀ (r : Fin 8) (j : Fin 3) (R : ℝ), 0 ≤ R →
      TendstoUniformlyOn (fun k : ℕ => pderiv3 j (U r k)) (w r j) atTop
        (Metric.closedBall (0 : Vec3) R) := by
    intro r j R hR
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_mollifyScalar3_closedBall hR (hw_cont r j)) ε hε
    have hev := tendsto_inv_add_one_nhdsWithin_Ioi.eventually hunif
    rw [Filter.eventually_atTop] at hev ⊢
    obtain ⟨N, hN⟩ := hev
    refine ⟨N, fun k hk x hx => ?_⟩
    rw [hdU_eq_moll r j k]
    exact hN k hk x hx
  have hfderiv : ∀ (r : Fin 8) (x : Vec3),
      HasFDerivAt (fun y : Vec3 => ψA y r)
        (∑ j : Fin 3, w r j x • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    fun r =>
      (hasFDerivAt_of_uniform_limit_on_balls
        (fun k => (hU_cd_top r k).of_le (WithTop.coe_le_coe.mpr le_top))
        (hw_cont r) (hU_unif r) (hdU_unif r)).2
  have hpderiv_eq : ∀ (r : Fin 8) (i : Fin 3) (x : Vec3),
      pderiv3 i (fun y : Vec3 => ψA y r) x = w r i x := by
    intro r i x
    unfold pderiv3 basisVec3
    rw [(hfderiv r x).fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
    have hproj : ∀ j : Fin 3,
        (EuclideanSpace.proj (𝕜 := ℝ) j) (EuclideanSpace.single i (1 : ℝ)) =
          if j = i then (1 : ℝ) else 0 := by
      intro j
      change (EuclideanSpace.single i (1 : ℝ) : Vec3) j = if j = i then (1 : ℝ) else 0
      fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.single]
    simp_rw [hproj]
    simp
  have hcov_zero : ∀ (x : Vec3) (j : Fin 3), senWittenCov3 g0 k0 ψA x j = 0 := by
    intro x j
    ext r
    unfold senWittenCov3 pderivSpinor3
    simp only [Pi.add_apply, Pi.zero_apply, hpderiv_eq r j x]
    dsimp only [w]
    ring
  have hpderiv_L2 : ∀ (r : Fin 8) (j : Fin 3),
      MemLp (pderiv3 j (fun x : Vec3 => ψA x r)) 2 (volume : Measure Vec3) := by
    intro r j
    refine (hg_L2 j r).ae_eq ?_
    filter_upwards [hg_ae_w j r] with x hx
    rw [hpderiv_eq r j x, hx]
  -- Bootstrap `ContDiff ℝ 1 → ContDiff ℝ 2 → ContDiff ℝ 3`
  have hw_cd_of : ∀ {n : ℕ}, (n : WithTop ℕ∞) ≤ 2 →
      (∀ s : Fin 8, ContDiff ℝ n (fun x : Vec3 => ψA x s)) →
      ∀ (r : Fin 8) (j : Fin 3), ContDiff ℝ n (w r j) := by
    intro n hn hψ_n r j
    have hexpr : w r j = fun x : Vec3 =>
        -(∑ s : Fin 8, senWittenConnMat3 g0 k0 x j r s * ψA x s) := by
      ext x
      simp [w, Matrix.mulVec, dotProduct]
    rw [hexpr]
    exact (ContDiff.sum fun s _ => ((hcd_M j r s).of_le hn).mul (hψ_n s)).neg
  have hψA_cd1 : ∀ r : Fin 8, ContDiff ℝ 1 (fun x : Vec3 => ψA x r) := by
    intro r
    simpa using contDiff_succ_of_hasFDerivAt_sum 0 (hfderiv r)
      (fun j => contDiff_zero.mpr (hw_cont r j))
  have hψA_cd2 : ∀ r : Fin 8, ContDiff ℝ 2 (fun x : Vec3 => ψA x r) := by
    intro r
    simpa using contDiff_succ_of_hasFDerivAt_sum 1 (hfderiv r)
      (hw_cd_of (by norm_num) hψA_cd1 r)
  have hψA_cd3 : ∀ r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψA x r) := by
    intro r
    simpa using contDiff_succ_of_hasFDerivAt_sum 2 (hfderiv r)
      (hw_cd_of (by norm_num) hψA_cd2 r)
  exact ⟨ψA, hψA_cd3, hψA_sub_L6, hpderiv_L2, hcov_zero⟩

/-- **Borderline-`L²` Sen–Witten parallel spinor basis theorem**: for any `C³ × C²` 3D Einstein
vacuum initial data set `(g₀, k₀)` on `ℝ³` satisfying `g₀ - I₃ ∈ C⁰₀(ℝ³) ∩ L²(ℝ³)` and
`∂g₀, k₀ ∈ L²(ℝ³) ∩ L³(ℝ³)`, there exists a global `8`-element `C³` basis of `∇̂`-parallel
spacetime spinors `ψ^{(A)}` (`A ∈ Fin 8`) asymptotic to the standard basis `e_A` in `L⁶(ℝ³)` with
`∂_j ψ^{(A)} ∈ L²(ℝ³)`. -/
theorem exists_parallel_senWitten_spinor_basis_L2
    {g0 k0 : Sym2Field3}
    (hg_smooth : ∀ i j : Fin 3, ContDiff ℝ 3 (fun x => g0 x i j))
    (hk_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => k0 x i j))
    (hvac : SatisfiesVacuumConstraints3 g0 k0 Set.univ)
    (hh_c0 : ∀ i j : Fin 3,
      Tendsto (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) (cocompact Vec3) (nhds 0))
    (hh_L2 : ∀ i j : Fin 3,
      MemLp (fun x : Vec3 => g0 x i j - euclidMetric3 x i j) 2 (volume : Measure Vec3))
    (hdh_L2 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 2 (volume : Measure Vec3))
    (hdh_L3 : ∀ a i j : Fin 3,
      MemLp (pderiv3 a (fun x => g0 x i j)) 3 (volume : Measure Vec3))
    (hk_L2 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 2 (volume : Measure Vec3))
    (hk_L3 : ∀ i j : Fin 3, MemLp (fun x : Vec3 => k0 x i j) 3 (volume : Measure Vec3)) :
    ∃ ψ : Fin 8 → SpinorField3,
      (∀ (A r : Fin 8), ContDiff ℝ 3 (fun x : Vec3 => ψ A x r)) ∧
      (∀ (A r : Fin 8),
        MemLp (fun x : Vec3 => ψ A x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
          (volume : Measure Vec3)) ∧
      (∀ (A r : Fin 8) (j : Fin 3),
        MemLp (pderiv3 j (fun x : Vec3 => ψ A x r)) 2 (volume : Measure Vec3)) ∧
      (∀ (A : Fin 8) (x : Vec3) (j : Fin 3),
        senWittenCov3 g0 k0 (ψ A) x j = 0) := by
  have hex : ∀ A : Fin 8,
      ∃ ψA : SpinorField3,
        (∀ r : Fin 8, ContDiff ℝ 3 (fun x : Vec3 => ψA x r)) ∧
        (∀ r : Fin 8,
          MemLp (fun x : Vec3 => ψA x r - (Pi.single A (1 : ℝ) : Spinor8) r) 6
            (volume : Measure Vec3)) ∧
        (∀ (r : Fin 8) (j : Fin 3),
          MemLp (pderiv3 j (fun x : Vec3 => ψA x r)) 2 (volume : Measure Vec3)) ∧
        (∀ (x : Vec3) (j : Fin 3),
          senWittenCov3 g0 k0 ψA x j = 0) :=
    fun A =>
      exists_parallel_senWitten_spinor_single_L2 hg_smooth hk_smooth hvac hh_c0 hh_L2
        hdh_L2 hdh_L3 hk_L2 hk_L3 A
  refine ⟨fun A => Classical.choose (hex A), ?_, ?_, ?_, ?_⟩
  · exact fun A r => (Classical.choose_spec (hex A)).1 r
  · exact fun A r => (Classical.choose_spec (hex A)).2.1 r
  · exact fun A r j => (Classical.choose_spec (hex A)).2.2.1 r j
  · exact fun A x j => (Classical.choose_spec (hex A)).2.2.2 x j

end TruthMines.LukMoschidisProblem22

end
