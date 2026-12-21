module

public import TruthMines.VacuumApparentHorizonPenrose.MaximumPrinciple

/-!
# Schwarzschild Calibration and Non-Vacuity Theorem (`|S_throat|_g = 16 * π * m²`)

Complete proof (`0 sorry`) that for every `m > 0`, the time-symmetric isotropic Schwarzschild
initial data `(isotropicSchwarzschildMetric3 m, zeroSym2Field3)` on `ℝ³ \ {0}` satisfies
`IsCompleteTwoEndedAFVacuumData3 g 0 m 0 m` and admits the minimal throat `{‖x‖ = m / 2}` as an
outermost future MOTS (`IsOutermostFutureMOTSP3`) whose intrinsic Riemannian area equals
`16 * π * m ^ 2`, calibrating the exact `1 / (16π)` ADM energy normalization and `μHE[2]` area
functional in `Defs.lean`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Metric Set
open scoped ContDiff ENNReal NNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-- Isotropic Schwarzschild conformal factor `Ψ_m(u) = (1 + m / (2u))⁴`. -/
def schwarzschildConformalFactor (m : ℝ) (u : ℝ) : ℝ :=
  (1 + m / (2 * u)) ^ 4

/-- Isotropic Schwarzschild spatial 3-metric `g_{ij}(x) = (1 + m / (2 ‖x‖))⁴ δ_{ij}` on `ℝ³ \ {0}`. -/
def isotropicSchwarzschildMetric3 (m : ℝ) : Sym2Field3 :=
  fun x => ((1 + m / (2 * ‖x‖)) ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Zero extrinsic curvature tensor `k ≡ 0` on `ℝ³`. -/
def zeroSym2Field3 : Sym2Field3 :=
  fun _ => (0 : Matrix (Fin 3) (Fin 3) ℝ)

lemma isotropicSchwarzschildMetric3_eq_conformal (m : ℝ) :
    isotropicSchwarzschildMetric3 m = conformalMetric3 (schwarzschildConformalFactor m) :=
  rfl

/-! ### 1. Round `2`-sphere `BoundingSurfaceP3` of radius `R > 0` -/

/-- Round `2`-sphere `{x ∈ ℝ³ \ {0} | ‖x‖² - R² = 0}` of radius `R > 0` as a `BoundingSurfaceP3`. -/
def roundBoundingSurfaceP3 (R : ℝ) (hR : 0 < R) : BoundingSurfaceP3 where
  definingFn := roundSphereDefiningFn3 R
  contDiffOn_definingFn :=
    ((contDiff_roundSphereDefiningFn3 R).of_le (by norm_num)).contDiffOn
  subset_punctured := by
    intro x hx
    unfold roundSphereDefiningFn3 at hx
    have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hx
    have hpos : 0 < R ^ 2 := pow_pos hR 2
    exact norm_pos_iff.mp (by nlinarith [norm_nonneg x])
  compact_carrier := by
    have heq : {x : Vec3 | roundSphereDefiningFn3 R x = 0} = Metric.sphere (0 : Vec3) R := by
      ext x
      simp only [Set.mem_ofPred_eq, roundSphereDefiningFn3, Metric.mem_sphere, dist_zero_right]
      constructor
      · intro h
        have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp h
        exact sq_eq_iff_eq_of_nonneg (norm_nonneg x) hR.le hsq
      · intro h; rw [h, sub_self]
    rw [heq]
    exact isCompact_sphere (0 : Vec3) R
  nonempty_carrier := by
    refine ⟨R • basisVec3 0, ?_⟩
    change ‖R • basisVec3 0‖ ^ 2 - R ^ 2 = 0
    have hb : ‖basisVec3 0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_fin3]; simp [basisVec3_apply]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hb, mul_one, sub_self]
  regular_carrier := by
    intro x hx
    change roundSphereDefiningFn3 R x = 0 at hx
    unfold roundSphereDefiningFn3 at hx
    have hsq : ‖x‖ ^ 2 = R ^ 2 := sub_eq_zero.mp hx
    change ∑ i : Fin 3, (pderiv3 i (fun y : Vec3 => ‖y‖ ^ 2 - R ^ 2) x) ^ 2 ≠ 0
    simp_rw [pderiv3_norm_sq_sub]
    rw [Fin.sum_univ_three]
    have hsum : (2 * x 0) ^ 2 + (2 * x 1) ^ 2 + (2 * x 2) ^ 2 = 4 * R ^ 2 := by
      have hn := norm_sq_eq_sum_fin3 x
      linarith
    rw [hsum]
    positivity
  inner_end_neg := by
    refine ⟨R / 2, half_pos hR, fun x _ hx => ?_⟩
    unfold roundSphereDefiningFn3
    have hle : ‖x‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith [pow_pos hR 2]
  outer_end_pos := by
    refine ⟨2 * R, by positivity, fun x hx => ?_⟩
    unfold roundSphereDefiningFn3
    have hge : (2 * R) ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
    linarith [pow_pos hR 2]

@[simp]
lemma roundBoundingSurfaceP3_carrier (R : ℝ) {hR : 0 < R} :
    (roundBoundingSurfaceP3 R hR).carrier = Metric.sphere (0 : Vec3) R := by
  ext x
  simp only [BoundingSurfaceP3.carrier, roundBoundingSurfaceP3, Set.mem_ofPred_eq,
    roundSphereDefiningFn3, Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    exact sq_eq_iff_eq_of_nonneg (norm_nonneg x) hR.le (sub_eq_zero.mp h)
  · intro h; rw [h, sub_self]

/-! ### 2. Analytic calculus of `schwarzschildConformalFactor m` on `(0, ∞)` -/

private lemma schwarzschildConformalFactor_pos {m u : ℝ} (hm : 0 < m) (hu : 0 < u) :
    0 < schwarzschildConformalFactor m u := by
  unfold schwarzschildConformalFactor
  positivity

private lemma contDiffOn_schwarzschildConformalFactor {n : WithTop ℕ∞} (m : ℝ) :
    ContDiffOn ℝ n (schwarzschildConformalFactor m) (Ioi 0) := by
  unfold schwarzschildConformalFactor
  have hden : ∀ u ∈ Ioi (0 : ℝ), 2 * u ≠ 0 := fun u hu => by
    have : 0 < u := hu; positivity
  exact (contDiffOn_const.add
    (contDiffOn_const.div (contDiffOn_const.mul contDiffOn_id) hden)).pow 4

private lemma contDiffAt_schwarzschildConformalFactor {n : WithTop ℕ∞} (m : ℝ) {u : ℝ}
    (hu : 0 < u) :
    ContDiffAt ℝ n (schwarzschildConformalFactor m) u :=
  (contDiffOn_schwarzschildConformalFactor m).contDiffAt (isOpen_Ioi.mem_nhds hu)

private lemma hasDerivAt_schwarzschild_base (m : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun v : ℝ => 1 + m / (2 * v)) (-m / (2 * u ^ 2)) u := by
  have hfn : (fun v : ℝ => 1 + m / (2 * v)) = fun v => 1 + (m / 2) * v⁻¹ := by
    ext v; ring
  rw [hfn]
  convert ((hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_inv hu.ne').const_mul (m / 2))) using 1
  field_simp [hu.ne']
  ring

private lemma hasDerivAt_schwarzschildConformalFactor (m : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (schwarzschildConformalFactor m)
      (-(2 * m / u ^ 2) * (1 + m / (2 * u)) ^ 3) u := by
  unfold schwarzschildConformalFactor
  convert (hasDerivAt_schwarzschild_base m hu).pow 4 using 1
  push_cast
  ring

private lemma deriv_schwarzschildConformalFactor (m : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (schwarzschildConformalFactor m) u =
      -(2 * m / u ^ 2) * (1 + m / (2 * u)) ^ 3 :=
  (hasDerivAt_schwarzschildConformalFactor m hu).deriv

private lemma deriv2_schwarzschildConformalFactor (m : ℝ) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (schwarzschildConformalFactor m)) u =
      (4 * m / u ^ 3) * (1 + m / (2 * u)) ^ 3 +
      (3 * m ^ 2 / u ^ 4) * (1 + m / (2 * u)) ^ 2 := by
  let F₁ : ℝ → ℝ := fun v => -(2 * m) * (v ^ 2)⁻¹ * (1 + m / (2 * v)) ^ 3
  have hev : deriv (schwarzschildConformalFactor m) =ᶠ[𝓝 u] F₁ := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv
    rw [deriv_schwarzschildConformalFactor m hv]
    dsimp [F₁]; ring
  have hd_inv2 : HasDerivAt (fun v : ℝ => -(2 * m) * (v ^ 2)⁻¹) (4 * m / u ^ 3) u := by
    convert (((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 hu.ne')).const_mul (-(2 * m))) using 1
    push_cast; field_simp [hu.ne']; ring
  have hd_pow3 : HasDerivAt (fun v : ℝ => (1 + m / (2 * v)) ^ 3)
      (3 * (1 + m / (2 * u)) ^ 2 * (-m / (2 * u ^ 2))) u := by
    convert (hasDerivAt_schwarzschild_base m hu).pow 3 using 1
  have hd_F1 : HasDerivAt F₁
      ((4 * m / u ^ 3) * (1 + m / (2 * u)) ^ 3 +
        (3 * m ^ 2 / u ^ 4) * (1 + m / (2 * u)) ^ 2) u := by
    dsimp [F₁]
    convert hd_inv2.mul hd_pow3 using 1
    field_simp [hu.ne']
  exact (hd_F1.congr_of_eventuallyEq hev).deriv

private lemma schwarzschild_af_profile_bounds {m : ℝ} (hm : 0 < m) :
    ∀ u : ℝ, m ≤ u →
      |schwarzschildConformalFactor m u - 1| ≤ (21 * m) * u⁻¹ ∧
      |deriv (schwarzschildConformalFactor m) u| ≤ (21 * m) * (u ^ 2)⁻¹ ∧
      |deriv (deriv (schwarzschildConformalFactor m)) u| ≤ (21 * m) * (u ^ 3)⁻¹ := by
  intro u hu
  have hu_pos : 0 < u := lt_of_lt_of_le hm hu
  let t : ℝ := m / (2 * u)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le : t ≤ 1 / 2 := by
    dsimp [t]; rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have ht3 : t ^ 3 ≤ 1 / 8 := by nlinarith
  have hbase_pos : 0 < 1 + t := by linarith
  have hbase_le : 1 + t ≤ 3 / 2 := by linarith
  have hpow2 : (1 + t) ^ 2 ≤ 9 / 4 := by
    calc (1 + t) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ hbase_pos.le hbase_le 2
      _ = 9 / 4 := by norm_num
  have hpow3 : (1 + t) ^ 3 ≤ 27 / 8 := by
    calc (1 + t) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hbase_pos.le hbase_le 3
      _ = 27 / 8 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · have hexp : schwarzschildConformalFactor m u - 1 =
        t * (4 + 6 * t + 4 * t ^ 2 + t ^ 3) := by
      unfold schwarzschildConformalFactor; dsimp [t]; ring
    rw [hexp, abs_of_pos (by positivity)]
    have hpoly : 4 + 6 * t + 4 * t ^ 2 + t ^ 3 ≤ 9 := by linarith
    calc t * (4 + 6 * t + 4 * t ^ 2 + t ^ 3)
        ≤ t * 9 := mul_le_mul_of_nonneg_left hpoly ht_pos.le
      _ = (9 / 2) * m * u⁻¹ := by dsimp [t]; field_simp [hu_pos.ne']
      _ ≤ (21 * m) * u⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [deriv_schwarzschildConformalFactor m hu_pos]
    have hrew : |-(2 * m / u ^ 2) * (1 + m / (2 * u)) ^ 3| =
        (2 * m * (u ^ 2)⁻¹) * (1 + t) ^ 3 := by
      dsimp [t]
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 * m / u ^ 2),
        abs_of_pos (pow_pos hbase_pos 3)]
      ring
    rw [hrew]
    calc (2 * m * (u ^ 2)⁻¹) * (1 + t) ^ 3
        ≤ (2 * m * (u ^ 2)⁻¹) * (27 / 8) :=
          mul_le_mul_of_nonneg_left hpow3 (by positivity)
      _ ≤ (21 * m) * (u ^ 2)⁻¹ := by
          have : 0 < (u ^ 2)⁻¹ := by positivity
          nlinarith
  · rw [deriv2_schwarzschildConformalFactor m hu_pos]
    have hpos_d2 : 0 < (4 * m / u ^ 3) * (1 + t) ^ 3 + (3 * m ^ 2 / u ^ 4) * (1 + t) ^ 2 := by
      positivity
    change |(4 * m / u ^ 3) * (1 + t) ^ 3 + (3 * m ^ 2 / u ^ 4) * (1 + t) ^ 2| ≤ _
    rw [abs_of_pos hpos_d2]
    have hm_div_u : m / u ≤ 1 := (div_le_one hu_pos).mpr hu
    have hterm2 : (3 * m ^ 2 / u ^ 4) * (1 + t) ^ 2 ≤ (3 * m / u ^ 3) * (9 / 4) := by
      have h1 : 3 * m ^ 2 / u ^ 4 = (3 * m / u ^ 3) * (m / u) := by
        field_simp [hu_pos.ne']
      rw [h1]
      calc (3 * m / u ^ 3) * (m / u) * (1 + t) ^ 2
          ≤ (3 * m / u ^ 3) * 1 * (9 / 4) := by
            have hc : 0 ≤ 3 * m / u ^ 3 := by positivity
            have hmu_pow : (m / u) * (1 + t) ^ 2 ≤ 1 * (9 / 4) :=
              mul_le_mul hm_div_u hpow2 (sq_nonneg _) zero_le_one
            calc (3 * m / u ^ 3) * (m / u) * (1 + t) ^ 2
                = (3 * m / u ^ 3) * ((m / u) * (1 + t) ^ 2) := by ring
              _ ≤ (3 * m / u ^ 3) * (1 * (9 / 4)) := mul_le_mul_of_nonneg_left hmu_pow hc
              _ = (3 * m / u ^ 3) * 1 * (9 / 4) := by ring
        _ = (3 * m / u ^ 3) * (9 / 4) := by ring
    have hterm1 : (4 * m / u ^ 3) * (1 + t) ^ 3 ≤ (4 * m / u ^ 3) * (27 / 8) :=
      mul_le_mul_of_nonneg_left hpow3 (by positivity)
    have hsum : (4 * m / u ^ 3) * (27 / 8) + (3 * m / u ^ 3) * (9 / 4) =
        (81 / 4) * m * (u ^ 3)⁻¹ := by
      field_simp [hu_pos.ne']; ring
    have hle21 : (81 / 4) * m * (u ^ 3)⁻¹ ≤ (21 * m) * (u ^ 3)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-! ### 3. Zero-tensor identities and Schwarzschild saturation proof -/

lemma covTrace3_zeroSym2Field3 (g : Sym2Field3) (x : Vec3) :
    covTrace3 g zeroSym2Field3 x = 0 := by
  simp [covTrace3, zeroSym2Field3]

lemma covNormSq3_zeroSym2Field3 (g : Sym2Field3) (x : Vec3) :
    covNormSq3 g zeroSym2Field3 x = 0 := by
  simp [covNormSq3, zeroSym2Field3]

lemma covDiv3_zeroSym2Field3 (g : Sym2Field3) (x : Vec3) (i : Fin 3) :
    covDiv3 g zeroSym2Field3 x i = 0 := by
  unfold covDiv3 zeroSym2Field3
  simp [pderiv3_const]

lemma surfaceTrace3_zeroSym2Field3 (g : Sym2Field3) (F : Vec3 → ℝ) (x : Vec3) :
    surfaceTrace3 g zeroSym2Field3 F x = 0 := by
  simp [surfaceTrace3, zeroSym2Field3]

lemma admMomentumSphere3_zeroSym2Field3 (g : Sym2Field3) (i : Fin 3) (R : ℝ) :
    admMomentumSphere3 g zeroSym2Field3 i R = 0 := by
  unfold admMomentumSphere3 admMomentumFluxDensity3
  simp [covTrace3_zeroSym2Field3, zeroSym2Field3]

lemma kelvinPullbackSym2_3_zeroSym2Field3 (c : ℝ) :
    kelvinPullbackSym2_3 c zeroSym2Field3 = zeroSym2Field3 := by
  ext y i j
  simp [kelvinPullbackSym2_3, zeroSym2Field3]

/-- **Calibration & Non-Vacuity Theorem (Schwarzschild Saturation)**:
For every `m > 0`, the time-symmetric isotropic Schwarzschild initial data
`(isotropicSchwarzschildMetric3 m, zeroSym2Field3)` on `ℝ³ \ {0}` is a complete, two-ended
asymptotically flat 3D Einstein vacuum initial data set of ADM energy `m`, ADM momentum `0`, and
ADM mass `m`, admitting an outermost future MOTS `S_throat` (the minimal sphere `{‖x‖ = m / 2}`)
whose intrinsic Riemannian area saturates `|S_throat|_g = 16 * π * m ^ 2`. -/
theorem schwarzschild_isotropic_saturates_apparent_horizon_penrose
    {m : ℝ} (hm : 0 < m) :
    IsCompleteTwoEndedAFVacuumData3
      (isotropicSchwarzschildMetric3 m) zeroSym2Field3 m 0 m ∧
    ∃ S_throat : BoundingSurfaceP3,
      S_throat.carrier = Metric.sphere (0 : Vec3) (m / 2) ∧
      IsOutermostFutureMOTSP3 (isotropicSchwarzschildMetric3 m) zeroSym2Field3 S_throat ∧
      riemannianSurfaceAreaP3 (isotropicSchwarzschildMetric3 m) S_throat =
        16 * Real.pi * m ^ 2 := by
  let Ψ := schwarzschildConformalFactor m
  have hg_eq : isotropicSchwarzschildMetric3 m = conformalMetric3 Ψ :=
    isotropicSchwarzschildMetric3_eq_conformal m
  have hΨ_pos : ∀ u : ℝ, 0 < u → 0 < Ψ u :=
    fun u hu => schwarzschildConformalFactor_pos hm hu
  have haf_bounds := schwarzschild_af_profile_bounds hm
  have hzero_k0 : ∀ x : Vec3, m ≤ ‖x‖ → ∀ i j : Fin 3,
      |zeroSym2Field3 x i j| ≤ (21 * m) * (‖x‖ ^ 2)⁻¹ := by
    intro x _ i j; simp [zeroSym2Field3]; positivity
  have hzero_k1 : ∀ x : Vec3, m ≤ ‖x‖ → ∀ i j a : Fin 3,
      |pderiv3 a (fun z => zeroSym2Field3 z i j) x| ≤ (21 * m) * (‖x‖ ^ 3)⁻¹ := by
    intro x _ i j a; simp [zeroSym2Field3, pderiv3_const]; positivity
  constructor
  · -- Part 1: `IsCompleteTwoEndedAFVacuumData3 (isotropicSchwarzschildMetric3 m) zeroSym2Field3 m 0 m`
    rw [hg_eq]
    refine
      { smooth_g := contDiffOn_conformalMetric3 (contDiffOn_schwarzschildConformalFactor m)
        smooth_k := fun _ _ => contDiffOn_const
        vacuum := ?_
        complete := ?_
        outer_af := ?_
        inner_af := ?_
        tendsto_energy := ?_
        tendsto_momentum := ?_
        causal_energy_momentum := by simp [hm.le]
        mass_eq := by simp [Real.sqrt_sq hm.le] }
    · -- `SatisfiesVacuumConstraints3`
      refine
        { riemannian := fun x hx => conformalMetric3_posDef (hΨ_pos ‖x‖ (norm_pos_iff.mpr hx))
          symExtrinsic := fun _ _ => Matrix.isSymm_zero
          hamiltonian := fun x hx => ?_
          momentum := fun x _ i => ?_ }
      · have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [covTrace3_zeroSym2Field3, covNormSq3_zeroSym2Field3,
          scalarCurvature3_conformalMetric3 hx (hΨ_pos ‖x‖ hu)
            (contDiffAt_schwarzschildConformalFactor m hu),
          deriv_schwarzschildConformalFactor m hu,
          deriv2_schwarzschildConformalFactor m hu]
        dsimp [Ψ, schwarzschildConformalFactor]
        have hbase_ne : 1 + m / (2 * ‖x‖) ≠ 0 := by positivity
        field_simp [hu.ne', hbase_ne]
        ring
      · rw [covDiv3_zeroSym2Field3]
        have htr : covTrace3 (conformalMetric3 Ψ) zeroSym2Field3 = fun _ => 0 := by
          ext z; exact covTrace3_zeroSym2Field3 _ z
        rw [htr, pderiv3_const, sub_self]
    · -- `IsGeodesicallyCompleteP3`
      refine isGeodesicallyCompleteP3_conformalMetric3
        (c₁ := (m / 2) ^ 4) (c₂ := 1)
        (contDiffOn_schwarzschildConformalFactor (n := (0 : ℕ)) m).continuousOn
        (pow_pos (half_pos hm) 4) one_pos ?_ ?_
      · intro u hu_pos hu_le1
        dsimp [Ψ, schwarzschildConformalFactor]
        have h1 : m / (2 * u) ≤ 1 + m / (2 * u) := by linarith
        have hpow : (m / (2 * u)) ^ 4 ≤ (1 + m / (2 * u)) ^ 4 :=
          pow_le_pow_left₀ (by positivity) h1 4
        have hu4_le_u2 : u ^ 4 ≤ u ^ 2 := by
          have hu2_le1 : u ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg u]
        have hdiv : (m / 2) ^ 4 / u ^ 2 ≤ (m / (2 * u)) ^ 4 := by
          have hrew : (m / (2 * u)) ^ 4 = (m / 2) ^ 4 / u ^ 4 := by
            field_simp [hu_pos.ne']
          rw [hrew, div_le_div_iff₀ (pow_pos hu_pos 2) (pow_pos hu_pos 4)]
          exact mul_le_mul_of_nonneg_left hu4_le_u2 (by positivity)
        exact hdiv.trans hpow
      · intro u hu_ge1
        have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu_ge1
        dsimp [Ψ, schwarzschildConformalFactor]
        have h1 : (1 : ℝ) ≤ 1 + m / (2 * u) := by
          have : 0 < m / (2 * u) := by positivity
          linarith
        calc (1 : ℝ) = 1 ^ 4 := by norm_num
          _ ≤ (1 + m / (2 * u)) ^ 4 := pow_le_pow_left₀ zero_le_one h1 4
    · -- `outer_af`
      exact hasStandardAFEndDecay3_of_conformal_eqOn hm (by positivity)
        (fun _ _ => rfl)
        (fun u hu => contDiffAt_schwarzschildConformalFactor m (lt_of_lt_of_le hm hu))
        (fun u hu => (haf_bounds u hu).1)
        (fun u hu => (haf_bounds u hu).2.1)
        (fun u hu => (haf_bounds u hu).2.2)
        hzero_k0 hzero_k1
    · -- `inner_af` via exact Kelvin inversion invariance at `c = m / 2`
      refine ⟨m / 2, half_pos hm, ?_⟩
      rw [kelvinPullbackSym2_3_zeroSym2Field3]
      refine hasStandardAFEndDecay3_of_conformal_eqOn hm (by positivity)
        (Ψ := Ψ) ?_
        (fun u hu => contDiffAt_schwarzschildConformalFactor m (lt_of_lt_of_le hm hu))
        (fun u hu => (haf_bounds u hu).1)
        (fun u hu => (haf_bounds u hu).2.1)
        (fun u hu => (haf_bounds u hu).2.2)
        hzero_k0 hzero_k1
      intro z hz
      have hz_pos : 0 < ‖z‖ := lt_trans (half_pos hm) hz
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
      rw [kelvinPullbackSym2_3_conformalMetric3 (half_pos hm) Ψ hz_ne]
      ext i j
      simp only [conformalMetric3_apply]
      split_ifs with hij
      · dsimp [Ψ, schwarzschildConformalFactor]
        field_simp [hm.ne', hz_pos.ne']
        ring
      · rfl
    · -- `tendsto_energy`
      have hev_E : admEnergySphere3 (conformalMetric3 Ψ) =ᶠ[atTop]
          fun R : ℝ => m * (1 + (m / 2) * R⁻¹) ^ 3 := by
        filter_upwards [eventually_gt_atTop 0] with R hR
        rw [admEnergySphere3_conformalMetric3 hR
          ((contDiffAt_schwarzschildConformalFactor (n := (1 : ℕ)) m hR).differentiableAt
            one_ne_zero),
          deriv_schwarzschildConformalFactor m hR]
        field_simp [hR.ne']
      rw [tendsto_congr' hev_E]
      have hinv : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hlim : Tendsto (fun R : ℝ => m * (1 + (m / 2) * R⁻¹) ^ 3) atTop
          (𝓝 (m * (1 + (m / 2) * 0) ^ 3)) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).pow 3)
      simpa using hlim
    · -- `tendsto_momentum`
      intro i
      have h0 : admMomentumSphere3 (conformalMetric3 Ψ) zeroSym2Field3 i = fun _ => 0 := by
        ext R; exact admMomentumSphere3_zeroSym2Field3 _ i R
      rw [h0]
      have hz0 : ((0 : Vec3) i) = 0 := by simp
      rw [hz0]
      exact tendsto_const_nhds
  · -- Part 2: Outermost future MOTS `S_throat = {‖x‖ = m / 2}` and area saturation `16 * π * m²`
    let S_throat : BoundingSurfaceP3 := roundBoundingSurfaceP3 (m / 2) (half_pos hm)
    refine ⟨S_throat, roundBoundingSurfaceP3_carrier (m / 2), ?_, ?_⟩
    · -- `IsOutermostFutureMOTSP3`
      rw [hg_eq]
      have hexp_formula : ∀ x : Vec3, x ≠ 0 →
          futureOuterExpansion3 (conformalMetric3 Ψ) zeroSym2Field3 S_throat.definingFn x =
            (2 * (1 + m / (2 * ‖x‖)) ^ 3 * (1 - m / (2 * ‖x‖))) /
              (‖x‖ * (Real.sqrt (Ψ ‖x‖)) ^ 3) := by
        intro x hx
        have hu : 0 < ‖x‖ := norm_pos_iff.mpr hx
        unfold futureOuterExpansion3
        rw [surfaceTrace3_zeroSym2Field3, add_zero]
        change meanCurvature3 (conformalMetric3 Ψ) (roundSphereDefiningFn3 (m / 2)) x = _
        rw [meanCurvature3_conformal_roundSphere (m / 2) hx (hΨ_pos ‖x‖ hu)
          ((contDiffAt_schwarzschildConformalFactor (n := (1 : ℕ)) m hu).differentiableAt
            one_ne_zero),
          deriv_schwarzschildConformalFactor m hu]
        congr 1
        dsimp [Ψ, schwarzschildConformalFactor]
        field_simp [hu.ne']
        ring
      have hmots : IsFutureMOTSP3 (conformalMetric3 Ψ) zeroSym2Field3 S_throat := by
        intro x hx
        have hcar : x ∈ Metric.sphere (0 : Vec3) (m / 2) := by
          simpa [S_throat] using hx
        have hnorm : ‖x‖ = m / 2 := by
          simpa [Metric.mem_sphere, dist_zero_right] using hcar
        have hx_ne : x ≠ 0 := norm_pos_iff.mp (hnorm ▸ half_pos hm)
        rw [hexp_formula x hx_ne, hnorm]
        have h1 : 1 - m / (2 * (m / 2)) = 0 := by field_simp [hm.ne']; ring
        rw [h1, mul_zero, zero_div]
      refine isOutermostFutureMOTSP3_of_confinement hmots fun S hS => ?_
      refine boundingSurface_le_of_barrier zeroSym2Field3 S
        (U := puncturedSpace3) (r_low := m / 4)
        hΨ_pos hS S_throat.contDiffOn_definingFn (by positivity) ?_
        (fun x hx _ _ => hx) ?_ ?_
      · intro x _ hx_le
        change ‖x‖ ^ 2 - (m / 2) ^ 2 ≤ 0
        have hsq : ‖x‖ ^ 2 ≤ (m / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        linarith [pow_pos hm 2]
      · intro x hx _
        change ∑ i : Fin 3, (pderiv3 i (fun y : Vec3 => ‖y‖ ^ 2 - (m / 2) ^ 2) x) ^ 2 ≠ 0
        simp_rw [pderiv3_norm_sq_sub]
        rw [Fin.sum_univ_three]
        have hn := norm_sq_eq_sum_fin3 x
        have hpos : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) 2
        linarith
      · intro x hx hF_pos
        change 0 < ‖x‖ ^ 2 - (m / 2) ^ 2 at hF_pos
        have hu_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hu_gt : m / 2 < ‖x‖ := by
          by_contra hle; push Not at hle
          have : ‖x‖ ^ 2 ≤ (m / 2) ^ 2 := pow_le_pow_left₀ hu_pos.le hle 2
          linarith
        rw [hexp_formula x hx]
        have h1 : 0 < 1 - m / (2 * ‖x‖) := by
          rw [sub_pos, div_lt_one (by positivity)]
          linarith
        have hspos : 0 < Real.sqrt (Ψ ‖x‖) := Real.sqrt_pos.mpr (hΨ_pos ‖x‖ hu_pos)
        positivity
    · -- `riemannianSurfaceAreaP3 (isotropicSchwarzschildMetric3 m) S_throat = 16 * π * m ^ 2`
      rw [hg_eq, riemannianSurfaceAreaP3_conformal_sphere (half_pos hm)
        (roundBoundingSurfaceP3_carrier (m / 2)) (hΨ_pos (m / 2) (half_pos hm))]
      dsimp [Ψ, schwarzschildConformalFactor]
      field_simp [hm.ne']
      ring

end TruthMines.VacuumApparentHorizonPenrose
