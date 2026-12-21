module

public import TruthMines.BlackHoleUniqueness.NHEKEigenmodes
public import TruthMines.BlackHoleUniqueness.WeylErnstPullback

/-!
# Collar Geometry, Degenerate Killing Horizon, and Simultaneous Pole Regularity

Proves the two-sided horizon collar, degenerate (`κ = 0`) Killing horizon, North-Pole Killing norm,
and simultaneous North/South Pole regularity (zero conical deficit and zero NUT twist) theorems for
the universal all-multipole `C^∞` 4D pure-vacuum family `distortedExtremalKerrMetric4 a₀ N q`:
1. `exists_twoSidedCollar_distortedExtremalKerrDomain4`
2. `isDegenerateKillingHorizon4_distortedExtremalKerr`
3. `distortedExtremalKerr_northPole_killingNorm`
4. `distortedExtremalKerr_zero_conical_deficit`
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff Topology

namespace TruthMines.BlackHoleUniqueness

/-! ### 1. Denominator identity and two-sided open horizon collar -/

lemma dekBs_eq_distortedExtremalKerrB (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    dekBs a₀ N q r y = distortedExtremalKerrB a₀ N q r y := by
  set p2 := weylReducedPhi N q r y
  set s2 := weylReducedSigma N q r y
  set Phi := r ^ 2 * p2
  have hPhi_eq : weylPotentialPhi N q r y = Phi := weylPotentialPhi_eq_r_sq_mul N q r y
  have hSig_eq : weylPotentialSigma N q r y = r ^ 2 * s2 :=
    weylPotentialSigma_eq_r_sq_mul N q r y
  set sh := dekSh N q r y
  set ch := dekCh N q r y
  set E := Real.exp Phi
  set Ei := Real.exp (-Phi)
  have hEEi : E * Ei - 1 = 0 := by dsimp [E, Ei]; rw [← Real.exp_add]; simp
  have hr2sh : r ^ 2 * sh = E - Ei := by
    dsimp [sh, dekSh, E, Ei, p2, Phi]
    have h1 := mul_expSlope (r ^ 2 * weylReducedPhi N q r y)
    have h2 := mul_expSlope (-(r ^ 2 * weylReducedPhi N q r y))
    linarith
  have hr4sh2 : r ^ 4 * sh ^ 2 = (E - Ei) ^ 2 := by
    calc
      r ^ 4 * sh ^ 2 = (r ^ 2 * sh) ^ 2 := by ring
      _ = (E - Ei) ^ 2 := by rw [hr2sh]
  have hE2 : Real.exp (2 * Phi) = E ^ 2 := by
    dsimp [E]; rw [← Real.exp_nat_mul]; push_cast; rfl
  have hEi2 : Real.exp (-2 * Phi) = Ei ^ 2 := by
    dsimp [Ei]; rw [← Real.exp_nat_mul]; push_cast; ring_nf
  rw [distortedExtremalKerrB_eq_Bh]
  unfold dekBs dekDB weylErnstX weylErnstC weylErnstS
  rw [hPhi_eq, hSig_eq, hE2, hEi2]
  change (a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2) +
      r ^ 2 * ((1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
        (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
        4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)) =
    (r + 2 * a₀ * (r ^ 2 * s2) + a₀) ^ 2 +
      (y * ((1 / 2 : ℝ) * a₀ * (E ^ 2 + Ei ^ 2)) +
        (1 / 2 : ℝ) * a₀ * (E ^ 2 - Ei ^ 2)) ^ 2
  have hsub : r ^ 2 * ((1 / 4 : ℝ) * a₀ ^ 2 * (y * r ^ 2 * sh ^ 2 + sh * ch) *
        (4 * y + y * r ^ 4 * sh ^ 2 + r ^ 2 * sh * ch) +
        4 * a₀ * s2 * (a₀ + r + a₀ * r ^ 2 * s2)) =
      (1 / 4 : ℝ) * a₀ ^ 2 * (y * (r ^ 4 * sh ^ 2) + (r ^ 2 * sh) * ch) *
        (4 * y + y * (r ^ 4 * sh ^ 2) + (r ^ 2 * sh) * ch) +
        4 * a₀ * (r ^ 2 * s2) * (a₀ + r + a₀ * (r ^ 2 * s2)) := by ring
  rw [hsub, hr4sh2, hr2sh]
  dsimp [ch, dekCh, E, Ei, Phi, p2]
  linear_combination
    (-(a₀ ^ 2 * y * ((Real.exp (r ^ 2 * weylReducedPhi N q r y)) ^ 2 * y +
      (Real.exp (r ^ 2 * weylReducedPhi N q r y)) ^ 2 -
      Real.exp (r ^ 2 * weylReducedPhi N q r y) *
        Real.exp (-(r ^ 2 * weylReducedPhi N q r y)) * y +
      (Real.exp (-(r ^ 2 * weylReducedPhi N q r y))) ^ 2 * y -
      (Real.exp (-(r ^ 2 * weylReducedPhi N q r y))) ^ 2 + y))) * hEEi

lemma distortedExtremalKerrB_at_horizon (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (y : ℝ) :
    distortedExtremalKerrB a₀ N q 0 y = extKerrGamma0 a₀ y := by
  rw [← dekBs_eq_distortedExtremalKerrB]
  unfold dekBs extKerrGamma0
  ring

lemma nhekHorizon4_subset_distortedExtremalKerrDomain4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    nhekHorizon4 ⊆ distortedExtremalKerrDomain4 a₀ N q := by
  intro x hx
  refine ⟨hx.2, ?_⟩
  rw [hx.1, distortedExtremalKerrB_at_horizon]
  unfold extKerrGamma0
  positivity

/-- Uniform two-sided open collar `{x = (v, r, y, φ) | |r| < r_* ∧ |y| < 1}` around the degenerate
Killing horizon `nhekHorizon4` inside `distortedExtremalKerrDomain4 a₀ N q`. -/
theorem exists_twoSidedCollar_distortedExtremalKerrDomain4 {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      {x : Vec4 | |x 1| < r_star ∧ |x 2| < 1} ⊆ distortedExtremalKerrDomain4 a₀ N q := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => |dekDB a₀ N q p.1 p.2|) K :=
    (continuous_abs.comp (contDiff_dekDB a₀ N q).continuous).continuousOn
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  let M : ℝ := |dekDB a₀ N q p₀.1 p₀.2| + 1
  have hM_pos : 0 < M := by
    dsimp [M]; linarith [abs_nonneg (dekDB a₀ N q p₀.1 p₀.2)]
  let r_star : ℝ := min (min 1 (a₀ / 2)) (a₀ ^ 2 / (8 * M))
  have hr_star_pos : 0 < r_star := by
    dsimp [r_star]
    refine lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨r_star, hr_star_pos, ?_⟩
  intro x ⟨hx1, hx2⟩
  have hr_min1 : |x 1| < min 1 (a₀ / 2) := lt_of_lt_of_le hx1 (min_le_left _ _)
  have hr1 : |x 1| < 1 := lt_of_lt_of_le hr_min1 (min_le_left _ _)
  have hra : |x 1| < a₀ / 2 := lt_of_lt_of_le hr_min1 (min_le_right _ _)
  have hrM : |x 1| < a₀ ^ 2 / (8 * M) := lt_of_lt_of_le hx1 (min_le_right _ _)
  have hmemK : (x 1, x 2) ∈ K := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · linarith [(abs_lt.mp hr1).1]
    · linarith [(abs_lt.mp hr1).2]
    · linarith [(abs_lt.mp hx2).1]
    · linarith [(abs_lt.mp hx2).2]
  have habs_le : |dekDB a₀ N q (x 1) (x 2)| ≤ M := by
    have hle := isMaxOn_iff.mp hp₀_max (x 1, x 2) hmemK
    dsimp [M] at hle ⊢
    linarith
  have hdb_ge : -M ≤ dekDB a₀ N q (x 1) (x 2) := neg_le_of_abs_le habs_le
  have hr2_le : (x 1) ^ 2 ≤ |x 1| := by
    have h0 : 0 ≤ |x 1| := abs_nonneg (x 1)
    have hsq : (x 1) ^ 2 = |x 1| * |x 1| := by rw [← sq, sq_abs]
    nlinarith
  have hr2M : (x 1) ^ 2 * M < a₀ ^ 2 / 8 := by
    have h1 : (x 1) ^ 2 * M ≤ |x 1| * M := mul_le_mul_of_nonneg_right hr2_le (le_of_lt hM_pos)
    have h2 : |x 1| * M < (a₀ ^ 2 / (8 * M)) * M := mul_lt_mul_of_pos_right hrM hM_pos
    have h3 : (a₀ ^ 2 / (8 * M)) * M = a₀ ^ 2 / 8 := by
      field_simp [ne_of_gt hM_pos]
    linarith
  have ha_sq : a₀ ^ 2 / 4 < (a₀ + x 1) ^ 2 := by
    have hlow : -(a₀ / 2) < x 1 := (abs_lt.mp hra).1
    nlinarith
  have hprod_ge : -((x 1) ^ 2 * M) ≤ (x 1) ^ 2 * dekDB a₀ N q (x 1) (x 2) := by
    have h := mul_le_mul_of_nonneg_left hdb_ge (sq_nonneg (x 1))
    linarith
  refine ⟨hx2, ?_⟩
  rw [← dekBs_eq_distortedExtremalKerrB]
  unfold dekBs
  nlinarith [sq_nonneg (a₀ * x 2)]

/-! ### 2. Two-sided degenerate (`κ = 0`) Killing horizon and commuting axial symmetry -/

lemma isKillingField4_horizonGenerator_and_axial_dek (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    IsKillingField4 horizonGeneratorVec4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) ∧
    IsKillingField4 axialVec4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  have hp0 : ∀ x ∈ distortedExtremalKerrDomain4 a₀ N q, ∀ μ ν : Fin 4,
      pderiv4 0 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x = 0 := by
    intro x hx μ ν
    have hd : DifferentiableAt ℝ (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x :=
      ((contDiffOn_distortedExtremalKerrMetric4 a₀ N q μ ν).contDiffAt
        ((isOpen_distortedExtremalKerrDomain4 a₀ N q).mem_nhds hx)).differentiableAt (by simp)
    refine pderiv4_eq_zero_of_indep hd fun t => ?_
    have h1 : (x + t • basisVec4 0) 1 = x 1 := by simp [basisVec4_apply]
    have h2 : (x + t • basisVec4 0) 2 = x 2 := by simp [basisVec4_apply]
    dsimp only [distortedExtremalKerrMetric4]
    rw [h1, h2]
  have hp3 : ∀ x ∈ distortedExtremalKerrDomain4 a₀ N q, ∀ μ ν : Fin 4,
      pderiv4 3 (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x = 0 := by
    intro x hx μ ν
    have hd : DifferentiableAt ℝ (fun z => distortedExtremalKerrMetric4 a₀ N q z μ ν) x :=
      ((contDiffOn_distortedExtremalKerrMetric4 a₀ N q μ ν).contDiffAt
        ((isOpen_distortedExtremalKerrDomain4 a₀ N q).mem_nhds hx)).differentiableAt (by simp)
    refine pderiv4_eq_zero_of_indep hd fun t => ?_
    have h1 : (x + t • basisVec4 3) 1 = x 1 := by simp [basisVec4_apply]
    have h2 : (x + t • basisVec4 3) 2 = x 2 := by simp [basisVec4_apply]
    dsimp only [distortedExtremalKerrMetric4]
    rw [h1, h2]
  refine ⟨?_, ?_⟩
  · intro x hx μ ν
    unfold lieDerivMetric4 horizonGeneratorVec4
    simp only [Fin.sum_univ_four]
    simp [basisVec4_apply, pderiv4_const, hp0 x hx μ ν]
  · intro x hx μ ν
    unfold lieDerivMetric4 axialVec4
    simp only [Fin.sum_univ_four]
    simp [basisVec4_apply, pderiv4_const, hp3 x hx μ ν]

lemma killingNorm4_horizonGeneratorVec4_eq (g : Sym2Field4) (x : Vec4) :
    killingNorm4 horizonGeneratorVec4 g x = g x 0 0 := by
  unfold killingNorm4 quadForm4 bilinForm4 horizonGeneratorVec4
  simp only [Fin.sum_univ_four]
  simp [basisVec4_apply]

/-- **Main Theorem 2(b) — Two-sided degenerate (`κ = 0`) Killing horizon & commuting axial symmetry**. -/
theorem isDegenerateKillingHorizon4_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) :
    IsDegenerateKillingHorizon4 (distortedExtremalKerrMetric4 a₀ N q) horizonGeneratorVec4
      (distortedExtremalKerrDomain4 a₀ N q) nhekHorizon4 ∧
    IsKillingField4 axialVec4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) := by
  have hkill := isKillingField4_horizonGenerator_and_axial_dek a₀ N q
  refine ⟨?_, hkill.2⟩
  refine
    { subset_domain := nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q
      nonempty_horizon := ⟨mkVec4 0 0 0 0, by simp [nhekHorizon4]⟩
      embedded_null_hypersurface := by
        refine embedded_null_hypersurface_coord1 ?_ ?_ ?_
        · ext x
          constructor
          · intro hx
            exact ⟨nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx, hx.1⟩
          · intro ⟨hxΩ, hx1⟩
            exact ⟨hx1, hxΩ.1⟩
        · intro x hx
          exact ne_of_lt (isLorentzianMetric4_distortedExtremalKerr ha₀ N q x
            (nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx)).det_neg
        · intro x hx
          have h00 : distortedExtremalKerrMetric4 a₀ N q x 0 0 = 0 := by
            dsimp only [distortedExtremalKerrMetric4, dekF00, Matrix.of_apply,
              Matrix.cons_val_zero]
            rw [hx.1]; ring
          have h01 : distortedExtremalKerrMetric4 a₀ N q x 0 1 ≠ 0 := by
            dsimp only [distortedExtremalKerrMetric4, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            rw [hx.1]
            have hf01 : dekF01 a₀ N q 0 (x 2) = (a₀ ^ 2 * (1 + (x 2) ^ 2)) ^ 2 := by
              unfold dekF01; ring
            have hden : dekDen a₀ N q 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
              unfold dekDen dekEUs dekBs; ring
            rw [hf01, hden]
            exact div_ne_zero (by positivity) (by positivity)
          have h02 : distortedExtremalKerrMetric4 a₀ N q x 0 2 = 0 := rfl
          have h03 : distortedExtremalKerrMetric4 a₀ N q x 0 3 = 0 := by
            simp only [distortedExtremalKerrMetric4, dekF03, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
            rw [hx.1]; ring
          exact ⟨h00, h01, h02, h03⟩
      killing := hkill.1
      generator_nonvanishing := by
        intro x _ hzero
        have h0 : horizonGeneratorVec4 x 0 = (0 : Vec4) 0 :=
          congr_arg (fun v : Vec4 => v 0) hzero
        simp [horizonGeneratorVec4, basisVec4_apply] at h0
      null_on_horizon := by
        intro x hx
        rw [killingNorm4_horizonGeneratorVec4_eq]
        dsimp only [distortedExtremalKerrMetric4, dekF00, Matrix.of_apply, Matrix.cons_val_zero]
        rw [hx.1]
        ring
      zero_surface_gravity := by
        intro x hx μ
        have hxΩ : x ∈ distortedExtremalKerrDomain4 a₀ N q :=
          nhekHorizon4_subset_distortedExtremalKerrDomain4 ha₀ N q hx
        let H00 : Vec4 → ℝ := fun z =>
          (-a₀ ^ 2 * (a₀ ^ 2 * ((z 2) ^ 4 + 6 * (z 2) ^ 2 - 3) +
              (4 * a₀ * z 1 + (z 1) ^ 2) * ((z 2) ^ 2 - 1)) +
            a₀ ^ 2 * dekDDt a₀ N q (z 1) (z 2) * (z 1) ^ 2) /
            dekDen a₀ N q (z 1) (z 2)
        have hfn : killingNorm4 horizonGeneratorVec4 (distortedExtremalKerrMetric4 a₀ N q) =
            fun z : Vec4 => (z 1 * z 1) * H00 z := by
          ext z
          rw [killingNorm4_horizonGeneratorVec4_eq]
          dsimp only [distortedExtremalKerrMetric4, dekF00, H00, Matrix.of_apply,
            Matrix.cons_val_zero]
          ring
        have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => (z 1, z 2)) :=
          (contDiff_coord4 1).prodMk (contDiff_coord4 2)
        have hnum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 =>
            -a₀ ^ 2 * (a₀ ^ 2 * ((z 2) ^ 4 + 6 * (z 2) ^ 2 - 3) +
              (4 * a₀ * z 1 + (z 1) ^ 2) * ((z 2) ^ 2 - 1)) +
            a₀ ^ 2 * dekDDt a₀ N q (z 1) (z 2) * (z 1) ^ 2) := by
          have hc1 := contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1
          have hc2 := contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2
          have hddt := (contDiff_dekDDt a₀ N q).comp hpair
          fun_prop
        have hden_cd : ContDiff ℝ (⊤ : ℕ∞) (fun z : Vec4 => dekDen a₀ N q (z 1) (z 2)) :=
          (contDiff_dekDen a₀ N q).comp hpair
        have hden_ne : dekDen a₀ N q (x 1) (x 2) ≠ 0 := by
          unfold dekDen
          rw [dekEUs_eq_exp, dekBs_eq_distortedExtremalKerrB]
          exact mul_ne_zero (Real.exp_ne_zero _) (ne_of_gt hxΩ.2)
        have hH_diff : DifferentiableAt ℝ H00 x :=
          (hnum_cd.contDiffAt.div hden_cd.contDiffAt hden_ne).differentiableAt (by simp)
        have hr_diff : DifferentiableAt ℝ (fun z : Vec4 => z 1) x := differentiableAt_coord4 1 x
        have hr2_diff : DifferentiableAt ℝ (fun z : Vec4 => z 1 * z 1) x := hr_diff.mul hr_diff
        rw [hfn, pderiv4_mul hr2_diff hH_diff μ, pderiv4_mul hr_diff hr_diff μ, hx.1]
        ring }

/-! ### 3. North-Pole Killing norm and simultaneous North/South Pole regularity -/

/-- Exact closed-form North-Pole (`y = +1`) Killing norm invariant:
`G(∂_v, ∂_v)(v, r, +1, φ) = -4 a₀⁴ r² e^{2 u(r)} / (a₀² e^{4 u(r)} + (a₀ + r)²)` where
`u(r) = ∑_{n=2}^N q_n r^n`. -/
theorem distortedExtremalKerr_northPole_killingNorm (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ)
    (v r φ : ℝ) :
    let u := ∑ n ∈ Finset.Icc 2 N, q n * r ^ n
    killingNorm4 horizonGeneratorVec4 (distortedExtremalKerrMetric4 a₀ N q) (mkVec4 v r 1 φ) =
      -4 * a₀ ^ 4 * r ^ 2 * Real.exp (2 * u) /
        (a₀ ^ 2 * Real.exp (4 * u) + (a₀ + r) ^ 2) := by
  dsimp only
  set u := ∑ n ∈ Finset.Icc 2 N, q n * r ^ n
  rw [killingNorm4_horizonGeneratorVec4_eq]
  have hent := (distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 v r 1 φ)).1
  simp only [mkVec4_one, mkVec4_two] at hent
  have hU1 : weylPotentialU N q r 1 = u := by
    dsimp [u]; unfold weylPotentialU
    refine Finset.sum_congr rfl fun n _ => by rw [legendreP_eval_one, mul_one]
  have hPhi1 : weylPotentialPhi N q r 1 = u := by
    rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one, ← weylPotentialU_eq_r_sq_mul, hU1]
  have hSig1 : weylPotentialSigma N q r 1 = 0 := by
    rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_one, mul_zero]
  have hexp4 : Real.exp (4 * u) = Real.exp (2 * u) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  have hDt1 : weylErnstDt a₀ N q r 1 = -4 * a₀ ^ 2 * Real.exp (4 * u) := by
    unfold weylErnstDt weylErnstX
    rw [hPhi1, hSig1]; ring
  have hB1 : distortedExtremalKerrB a₀ N q r 1 = a₀ ^ 2 * Real.exp (4 * u) + (a₀ + r) ^ 2 := by
    unfold distortedExtremalKerrB
    rw [hPhi1, hSig1, hexp4]; ring
  rw [hent, hU1, hDt1, hB1]
  have hnum : a₀ ^ 2 * r ^ 2 * (-4 * a₀ ^ 2 * Real.exp (4 * u)) =
      Real.exp (2 * u) * (-4 * a₀ ^ 4 * r ^ 2 * Real.exp (2 * u)) := by
    rw [hexp4]; ring
  rw [hnum, mul_div_mul_left _ _ (Real.exp_ne_zero (2 * u))]

private def dekNum33 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  r ^ 2 * weylErnstDt a₀ N q r y -
    4 * a₀ ^ 2 * (Real.exp (2 * weylPotentialU N q r y)) ^ 2 * weylErnstA a₀ N q r y +
    8 * a₀ * r * Real.exp (2 * weylPotentialU N q r y) * weylErnstCt a₀ N q r y

private lemma hasDerivAt_dekNum33_pole (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    HasDerivAt (dekNum33 a₀ N q r) (-2 * (distortedExtremalKerrB a₀ N q r 1) ^ 2) 1 ∧
    HasDerivAt (dekNum33 a₀ N q r) (2 * (distortedExtremalKerrB a₀ N q r (-1)) ^ 2) (-1) := by
  have hpair_y : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (r, y)) :=
    contDiff_const.prodMk contDiff_id
  have hU_diff : ∀ y₀ : ℝ, HasDerivAt (fun y => weylPotentialU N q r y)
      (deriv (fun y => weylPotentialU N q r y) y₀) y₀ := fun y₀ =>
    (((contDiff_weylPotentialU_2d N q).comp hpair_y).contDiffAt.differentiableAt (by simp)).hasDerivAt
  have hPhi_diff : ∀ y₀ : ℝ, HasDerivAt (fun y => weylPotentialPhi N q r y)
      (deriv (fun y => weylPotentialPhi N q r y) y₀) y₀ := fun y₀ =>
    (((contDiff_weylPotentialPhi_2d N q).comp hpair_y).contDiffAt.differentiableAt
      (by simp)).hasDerivAt
  have hSig_diff : ∀ y₀ : ℝ, HasDerivAt (fun y => weylPotentialSigma N q r y)
      (deriv (fun y => weylPotentialSigma N q r y) y₀) y₀ := fun y₀ =>
    (((contDiff_weylPotentialSigma_2d N q).comp hpair_y).contDiffAt.differentiableAt
      (by simp)).hasDerivAt
  have hgen : ∀ y₀ : ℝ,
      let U₀ := weylPotentialU N q r y₀
      let P₀ := weylPotentialPhi N q r y₀
      let S₀ := weylPotentialSigma N q r y₀
      let Uy := deriv (fun y => weylPotentialU N q r y) y₀
      let Py := deriv (fun y => weylPotentialPhi N q r y) y₀
      let Sy := deriv (fun y => weylPotentialSigma N q r y) y₀
      let X₀ := r + 2 * a₀ * S₀
      let dX := 2 * a₀ * Sy
      let E2P := Real.exp (2 * P₀)
      let EM2P := Real.exp (-2 * P₀)
      let E4P := Real.exp (4 * P₀)
      let EM4P := Real.exp (-4 * P₀)
      let E2U := Real.exp (2 * U₀)
      let C₀ := (1 / 2 : ℝ) * a₀ * (E2P + EM2P)
      let dC := (1 / 2 : ℝ) * a₀ * (2 * Py * E2P - 2 * Py * EM2P)
      let Sh₀ := (1 / 2 : ℝ) * a₀ * (E2P - EM2P)
      let dSh := (1 / 2 : ℝ) * a₀ * (2 * Py * E2P + 2 * Py * EM2P)
      let A₀ := X₀ ^ 2 - (1 - y₀ ^ 2) * C₀ ^ 2
      let dA := 2 * X₀ * dX - (-2 * y₀ * C₀ ^ 2 + (1 - y₀ ^ 2) * (2 * C₀ * dC))
      let Ct₀ := a₀ * (1 - y₀ ^ 2) * C₀ + X₀ * (C₀ + y₀ * Sh₀)
      let dCt := a₀ * (-2 * y₀ * C₀ + (1 - y₀ ^ 2) * dC) +
        dX * (C₀ + y₀ * Sh₀) + X₀ * (dC + Sh₀ + y₀ * dSh)
      let dDt := -(1 / 4 : ℝ) * a₀ ^ 2 *
          ((4 * (1 + y₀) ^ 3 * E4P + (1 + y₀) ^ 4 * (4 * Py * E4P)) +
           (-4 * (1 - y₀) ^ 3 * EM4P + (1 - y₀) ^ 4 * (-4 * Py * EM4P))) +
        (-2 * y₀) * ((2 * a₀ + X₀) ^ 2 - (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y₀ ^ 2)) +
        (1 - y₀ ^ 2) * (2 * (2 * a₀ + X₀) * dX - (1 / 2 : ℝ) * a₀ ^ 2 * (-2 * y₀))
      HasDerivAt (dekNum33 a₀ N q r)
        (r ^ 2 * dDt -
          4 * a₀ ^ 2 * (2 * E2U * (2 * Uy * E2U) * A₀ + E2U ^ 2 * dA) +
          8 * a₀ * r * ((2 * Uy * E2U) * Ct₀ + E2U * dCt)) y₀ := by
    intro y₀
    dsimp only
    have hy : HasDerivAt (fun y : ℝ => y) 1 y₀ := hasDerivAt_id y₀
    have h1my2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-2 * y₀) y₀ := by
      convert (hasDerivAt_const y₀ (1 : ℝ)).sub (hy.pow 2) using 1
      ring
    have h1py4 : HasDerivAt (fun y : ℝ => (1 + y) ^ 4) (4 * (1 + y₀) ^ 3) y₀ := by
      convert (hy.const_add (1 : ℝ)).pow 4 using 1
      ring
    have h1my4 : HasDerivAt (fun y : ℝ => (1 - y) ^ 4) (-4 * (1 - y₀) ^ 3) y₀ := by
      convert ((hasDerivAt_const y₀ (1 : ℝ)).fun_sub hy).pow 4 using 1
      ring
    have hE2U : HasDerivAt (fun y => Real.exp (2 * weylPotentialU N q r y))
        (2 * deriv (fun y => weylPotentialU N q r y) y₀ *
          Real.exp (2 * weylPotentialU N q r y₀)) y₀ := by
      convert ((hU_diff y₀).const_mul 2).exp using 1; ring
    have hE2P : HasDerivAt (fun y => Real.exp (2 * weylPotentialPhi N q r y))
        (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (2 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul 2).exp using 1; ring
    have hEM2P : HasDerivAt (fun y => Real.exp (-2 * weylPotentialPhi N q r y))
        (-2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-2 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul (-2)).exp using 1; ring
    have hE4P : HasDerivAt (fun y => Real.exp (4 * weylPotentialPhi N q r y))
        (4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (4 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul 4).exp using 1; ring
    have hEM4P : HasDerivAt (fun y => Real.exp (-4 * weylPotentialPhi N q r y))
        (-4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-4 * weylPotentialPhi N q r y₀)) y₀ := by
      convert ((hPhi_diff y₀).const_mul (-4)).exp using 1; ring
    have hX : HasDerivAt (fun y => weylErnstX a₀ N q r y)
        (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) y₀ := by
      unfold weylErnstX
      convert ((hSig_diff y₀).const_mul (2 * a₀)).const_add r using 1
    have hC : HasDerivAt (fun y => weylErnstC a₀ N q r y)
        ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (2 * weylPotentialPhi N q r y₀) -
          2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-2 * weylPotentialPhi N q r y₀))) y₀ := by
      unfold weylErnstC
      convert (hE2P.fun_add hEM2P).const_mul ((1 / 2 : ℝ) * a₀) using 1; ring
    have hSh : HasDerivAt (fun y => weylErnstS a₀ N q r y)
        ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (2 * weylPotentialPhi N q r y₀) +
          2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
          Real.exp (-2 * weylPotentialPhi N q r y₀))) y₀ := by
      unfold weylErnstS
      convert (hE2P.fun_sub hEM2P).const_mul ((1 / 2 : ℝ) * a₀) using 1; ring
    have hC2 : HasDerivAt (fun y => (weylErnstC a₀ N q r y) ^ 2)
        (2 * weylErnstC a₀ N q r y₀ *
          ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (2 * weylPotentialPhi N q r y₀) -
            2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (-2 * weylPotentialPhi N q r y₀)))) y₀ := by
      convert hC.pow 2 using 1; ring
    have hA : HasDerivAt (fun y => weylErnstA a₀ N q r y)
        (2 * weylErnstX a₀ N q r y₀ * (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) -
          (-2 * y₀ * (weylErnstC a₀ N q r y₀) ^ 2 +
            (1 - y₀ ^ 2) * (2 * weylErnstC a₀ N q r y₀ *
              ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (2 * weylPotentialPhi N q r y₀) -
                2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (-2 * weylPotentialPhi N q r y₀)))))) y₀ := by
      unfold weylErnstA
      convert (hX.pow 2).fun_sub (h1my2.fun_mul hC2) using 1; ring
    have hCt : HasDerivAt (fun y => weylErnstCt a₀ N q r y)
        (a₀ * (-2 * y₀ * weylErnstC a₀ N q r y₀ +
          (1 - y₀ ^ 2) * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (2 * weylPotentialPhi N q r y₀) -
            2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (-2 * weylPotentialPhi N q r y₀)))) +
          (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) *
            (weylErnstC a₀ N q r y₀ + y₀ * weylErnstS a₀ N q r y₀) +
          weylErnstX a₀ N q r y₀ *
            (((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (2 * weylPotentialPhi N q r y₀) -
              2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-2 * weylPotentialPhi N q r y₀))) +
              weylErnstS a₀ N q r y₀ +
              y₀ * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (2 * weylPotentialPhi N q r y₀) +
                2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
                Real.exp (-2 * weylPotentialPhi N q r y₀))))) y₀ := by
      have h1 : HasDerivAt (fun y => a₀ * (1 - y ^ 2) * weylErnstC a₀ N q r y)
          (a₀ * (-2 * y₀ * weylErnstC a₀ N q r y₀ +
            (1 - y₀ ^ 2) * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (2 * weylPotentialPhi N q r y₀) -
              2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-2 * weylPotentialPhi N q r y₀))))) y₀ := by
        convert ((h1my2.const_mul a₀).fun_mul hC) using 1; ring
      have h2 : HasDerivAt (fun y => weylErnstC a₀ N q r y + y * weylErnstS a₀ N q r y)
          (((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (2 * weylPotentialPhi N q r y₀) -
            2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
            Real.exp (-2 * weylPotentialPhi N q r y₀))) +
            weylErnstS a₀ N q r y₀ +
            y₀ * ((1 / 2 : ℝ) * a₀ * (2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (2 * weylPotentialPhi N q r y₀) +
              2 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-2 * weylPotentialPhi N q r y₀)))) y₀ := by
        convert hC.fun_add (hy.fun_mul hSh) using 1; ring
      unfold weylErnstCt
      convert h1.fun_add (hX.fun_mul h2) using 1; ring
    have hDt : HasDerivAt (fun y => weylErnstDt a₀ N q r y)
        (-(1 / 4 : ℝ) * a₀ ^ 2 *
          ((4 * (1 + y₀) ^ 3 * Real.exp (4 * weylPotentialPhi N q r y₀) +
            (1 + y₀) ^ 4 * (4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (4 * weylPotentialPhi N q r y₀))) +
           (-4 * (1 - y₀) ^ 3 * Real.exp (-4 * weylPotentialPhi N q r y₀) +
            (1 - y₀) ^ 4 * (-4 * deriv (fun y => weylPotentialPhi N q r y) y₀ *
              Real.exp (-4 * weylPotentialPhi N q r y₀)))) +
        (-2 * y₀) * ((2 * a₀ + weylErnstX a₀ N q r y₀) ^ 2 -
          (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y₀ ^ 2)) +
        (1 - y₀ ^ 2) * (2 * (2 * a₀ + weylErnstX a₀ N q r y₀) *
          (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) -
          (1 / 2 : ℝ) * a₀ ^ 2 * (-2 * y₀))) y₀ := by
      have hp1 := (h1py4.fun_mul hE4P).fun_add (h1my4.fun_mul hEM4P)
      have hx2 : HasDerivAt (fun y => (2 * a₀ + weylErnstX a₀ N q r y) ^ 2 -
          (1 / 2 : ℝ) * a₀ ^ 2 * (1 - y ^ 2))
          (2 * (2 * a₀ + weylErnstX a₀ N q r y₀) *
            (2 * a₀ * deriv (fun y => weylPotentialSigma N q r y) y₀) -
            (1 / 2 : ℝ) * a₀ ^ 2 * (-2 * y₀)) y₀ := by
        convert ((hX.const_add (2 * a₀)).pow 2).fun_sub
          (h1my2.const_mul ((1 / 2 : ℝ) * a₀ ^ 2)) using 1; ring
      unfold weylErnstDt
      convert (hp1.const_mul (-(1 / 4 : ℝ) * a₀ ^ 2)).fun_add (h1my2.fun_mul hx2) using 1; ring
    have hE2U_sq : HasDerivAt (fun y => (Real.exp (2 * weylPotentialU N q r y)) ^ 2)
        (2 * Real.exp (2 * weylPotentialU N q r y₀) *
          (2 * deriv (fun y => weylPotentialU N q r y) y₀ *
            Real.exp (2 * weylPotentialU N q r y₀))) y₀ := by
      convert hE2U.pow 2 using 1; ring
    have ht1 := hDt.const_mul (r ^ 2)
    have ht2 := (hE2U_sq.fun_mul hA).const_mul (4 * a₀ ^ 2)
    have ht3 := (hE2U.fun_mul hCt).const_mul (8 * a₀ * r)
    have hsum := (ht1.fun_sub ht2).fun_add ht3
    have hfn : (fun y => r ^ 2 * weylErnstDt a₀ N q r y -
        4 * a₀ ^ 2 * ((Real.exp (2 * weylPotentialU N q r y)) ^ 2 * weylErnstA a₀ N q r y) +
        8 * a₀ * r * (Real.exp (2 * weylPotentialU N q r y) * weylErnstCt a₀ N q r y)) =
        dekNum33 a₀ N q r := by
      ext y; unfold dekNum33; ring
    rw [hfn] at hsum
    exact hsum
  refine ⟨?_, ?_⟩
  · -- y = +1
    set uN := weylPotentialU N q r 1
    have hPhiN : weylPotentialPhi N q r 1 = uN := by
      dsimp [uN]
      rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one, ← weylPotentialU_eq_r_sq_mul]
    have hSigN : weylPotentialSigma N q r 1 = 0 := by
      rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_one, mul_zero]
    have hp_y := weylPotential_pde_phi_y N q r 1
    have hs_y := weylPotential_pde_sigma_y N q r 1
    have hp_r := weylPotential_pde_phi_r N q r 1
    have hsr : deriv (fun y => weylPotentialSigma N q r y) 1 =
        r * deriv (fun s => weylPotentialU N q s 1) r := by
      rw [hs_y, hp_r]; ring
    convert hgen 1 using 1
    unfold distortedExtremalKerrB
    rw [show weylPotentialU N q r 1 = uN from rfl, hPhiN, hSigN, hp_y, hsr]
    set E := Real.exp (2 * uN)
    set Ei := Real.exp (-2 * uN)
    have hE4 : Real.exp (4 * uN) = E ^ 2 := by
      dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
    have hEM4 : Real.exp (-4 * uN) = Ei ^ 2 := by
      dsimp [Ei]; rw [sq, ← Real.exp_add]; ring_nf
    have hEEi : E * Ei - 1 = 0 := by
      dsimp [E, Ei]; rw [← Real.exp_add]; simp
    rw [hE4, hEM4]
    linear_combination
      (4 * E ^ 2 * a₀ ^ 4 + 2 * E * Ei * a₀ ^ 4 + 2 * a₀ ^ 4 +
        8 * a₀ ^ 3 * r + 4 * a₀ ^ 2 * r ^ 2) * hEEi
  · -- y = -1
    set uS := weylPotentialU N q r (-1)
    have hPhiS : weylPotentialPhi N q r (-1) = -uS := by
      dsimp [uS]
      rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_neg_one, mul_neg,
        ← weylPotentialU_eq_r_sq_mul]
    have hSigS : weylPotentialSigma N q r (-1) = 0 := by
      rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_neg_one, mul_zero]
    have hp_y := weylPotential_pde_phi_y N q r (-1)
    have hs_y := weylPotential_pde_sigma_y N q r (-1)
    have hp_r := weylPotential_pde_phi_r N q r (-1)
    have hsr : deriv (fun y => weylPotentialSigma N q r y) (-1) =
        -(r * deriv (fun s => weylPotentialU N q s (-1)) r) := by
      rw [hs_y, hp_r]; ring
    convert hgen (-1) using 1
    unfold distortedExtremalKerrB
    dsimp only
    rw [show weylPotentialU N q r (-1) = uS from rfl, hPhiS, hSigS, hp_y, hsr]
    have hneg2 : 2 * -uS = -2 * uS := by ring
    have hnegm2 : -2 * -uS = 2 * uS := by ring
    have hneg4 : 4 * -uS = -4 * uS := by ring
    have hnegm4 : -4 * -uS = 4 * uS := by ring
    rw [hneg2, hnegm2, hneg4, hnegm4]
    set E := Real.exp (2 * uS)
    set Ei := Real.exp (-2 * uS)
    have hE4 : Real.exp (4 * uS) = E ^ 2 := by
      dsimp [E]; rw [sq, ← Real.exp_add]; ring_nf
    have hEM4 : Real.exp (-4 * uS) = Ei ^ 2 := by
      dsimp [Ei]; rw [sq, ← Real.exp_add]; ring_nf
    have hEEi : E * Ei - 1 = 0 := by
      dsimp [E, Ei]; rw [← Real.exp_add]; simp
    rw [hE4, hEM4]
    linear_combination
      (-(4 * E ^ 2 * a₀ ^ 4 + 2 * E * Ei * a₀ ^ 4 + 2 * a₀ ^ 4 +
        8 * a₀ ^ 3 * r + 4 * a₀ ^ 2 * r ^ 2)) * hEEi

private lemma conical_ratio_north_alg {N33 B EU EV y : ℝ}
    (h1my2 : 1 - y ^ 2 ≠ 0) (hy1 : y - 1 ≠ 0) (hyp1 : 1 + y ≠ 0)
    (hB : B ≠ 0) (hEU : EU ≠ 0) (hEV : EV ≠ 0) :
    (N33 / (y - 1)) / (-((1 + y) * B ^ 2 * EV)) =
      (N33 / (EU * B)) / ((1 - y ^ 2) ^ 2 * (B * EV / (EU * (1 - y ^ 2)))) := by
  apply sub_eq_zero.mp
  field_simp [h1my2, hy1, hyp1, hB, hEU, hEV]
  ring

private lemma conical_ratio_south_alg {N33 B EU EV y : ℝ}
    (h1my2 : 1 - y ^ 2 ≠ 0) (hym1 : y - (-1) ≠ 0) (h1my : 1 - y ≠ 0)
    (hB : B ≠ 0) (hEU : EU ≠ 0) (hEV : EV ≠ 0) :
    (N33 / (y - (-1))) / ((1 - y) * B ^ 2 * EV) =
      (N33 / (EU * B)) / ((1 - y ^ 2) ^ 2 * (B * EV / (EU * (1 - y ^ 2)))) := by
  apply sub_eq_zero.mp
  field_simp [h1my2, hym1, h1my, hB, hEU, hEV]
  ring

private lemma dek_pole_entries_and_num33 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (v r φ : ℝ) :
    let G := distortedExtremalKerrMetric4 a₀ N q
    G (mkVec4 v r 1 φ) 0 3 = 0 ∧
    G (mkVec4 v r 1 φ) 1 3 = 0 ∧
    G (mkVec4 v r 1 φ) 3 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 0 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 1 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 3 3 = 0 ∧
    dekNum33 a₀ N q r 1 = 0 ∧
    dekNum33 a₀ N q r (-1) = 0 ∧
    weylPotentialV N q r 1 = 0 ∧
    weylPotentialV N q r (-1) = 0 := by
  dsimp only
  set uN := weylPotentialU N q r 1
  have hPhiN : weylPotentialPhi N q r 1 = uN := by
    dsimp [uN]
    rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one, ← weylPotentialU_eq_r_sq_mul]
  have hSigN : weylPotentialSigma N q r 1 = 0 := by
    rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_one, mul_zero]
  have hVN : weylPotentialV N q r 1 = 0 := by
    rw [weylPotentialV_eq_r_pow4_mul, weylReducedV_pole_one, mul_zero]
  have hAN : weylErnstA a₀ N q r 1 = r ^ 2 := by
    unfold weylErnstA weylErnstX weylErnstC; rw [hPhiN, hSigN]; ring
  have hCtN : weylErnstCt a₀ N q r 1 = a₀ * r * Real.exp (2 * uN) := by
    unfold weylErnstCt weylErnstX weylErnstC weylErnstS; rw [hPhiN, hSigN]; ring
  have hDtN : weylErnstDt a₀ N q r 1 = -4 * a₀ ^ 2 * (Real.exp (2 * uN)) ^ 2 := by
    unfold weylErnstDt weylErnstX; rw [hPhiN, hSigN]
    have h4 : Real.exp (4 * uN) = (Real.exp (2 * uN)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [h4]; ring
  set uS := weylPotentialU N q r (-1)
  have hPhiS : weylPotentialPhi N q r (-1) = -uS := by
    dsimp [uS]
    rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_neg_one, mul_neg,
      ← weylPotentialU_eq_r_sq_mul]
  have hSigS : weylPotentialSigma N q r (-1) = 0 := by
    rw [weylPotentialSigma_eq_r_sq_mul, weylReducedSigma_pole_neg_one, mul_zero]
  have hVS : weylPotentialV N q r (-1) = 0 := by
    rw [weylPotentialV_eq_r_pow4_mul, weylReducedV_pole_neg_one, mul_zero]
  have hAS : weylErnstA a₀ N q r (-1) = r ^ 2 := by
    unfold weylErnstA weylErnstX weylErnstC; rw [hPhiS, hSigS]; ring
  have hCtS : weylErnstCt a₀ N q r (-1) = a₀ * r * Real.exp (2 * uS) := by
    unfold weylErnstCt weylErnstX weylErnstC weylErnstS; rw [hPhiS, hSigS]
    have hneg : -2 * -uS = 2 * uS := by ring
    rw [hneg]; ring
  have hDtS : weylErnstDt a₀ N q r (-1) = -4 * a₀ ^ 2 * (Real.exp (2 * uS)) ^ 2 := by
    unfold weylErnstDt weylErnstX; rw [hPhiS, hSigS]
    have hneg : -4 * -uS = 4 * uS := by ring
    have h4 : Real.exp (4 * uS) = (Real.exp (2 * uS)) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    rw [hneg, h4]; ring
  have hentN := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 v r 1 φ)
  simp only [mkVec4_one, mkVec4_two] at hentN
  have hG03_N : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 0 3 = 0 := by
    rw [hentN.2.2.2.1]; change a₀ * r * (4 * a₀ * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1 +
      r * weylErnstDt a₀ N q r 1) / (Real.exp (2 * uN) * distortedExtremalKerrB a₀ N q r 1) = 0
    rw [hCtN, hDtN]; ring
  have hG33_N : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 3 3 = 0 := by
    rw [hentN.2.2.2.2.2.2.1]
    change (r ^ 2 * weylErnstDt a₀ N q r 1 - 4 * a₀ ^ 2 * (Real.exp (2 * uN)) ^ 2 *
        weylErnstA a₀ N q r 1 + 8 * a₀ * r * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1) /
      (Real.exp (2 * uN) * distortedExtremalKerrB a₀ N q r 1) = 0
    rw [hAN, hCtN, hDtN]; ring
  have hG13_N : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 1 3 = 0 := by
    by_cases hr : r = 0
    · subst hr
      simp only [distortedExtremalKerrMetric4, dekF13, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_one, mkVec4_two]
      ring
    · have hmul := hentN.2.2.2.2.2.2.2.1
      change r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 1 3 =
        (-a₀ * r * weylErnstDt a₀ N q r 1 -
          2 * a₀ * (2 * a₀ + r) * (Real.exp (2 * uN)) ^ 2 * weylErnstA a₀ N q r 1 +
          2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1) /
        (Real.exp (2 * uN) * distortedExtremalKerrB a₀ N q r 1) at hmul
      rw [hAN, hCtN, hDtN] at hmul
      have h0 : r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r 1 φ) 1 3 = 0 := by
        rw [hmul]; ring
      exact (mul_eq_zero.mp h0).resolve_left hr
  clear hentN
  have hentS := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 v r (-1) φ)
  simp only [mkVec4_one, mkVec4_two] at hentS
  have hG03_S : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 0 3 = 0 := by
    rw [hentS.2.2.2.1]; change a₀ * r * (4 * a₀ * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1) +
      r * weylErnstDt a₀ N q r (-1)) /
      (Real.exp (2 * uS) * distortedExtremalKerrB a₀ N q r (-1)) = 0
    rw [hCtS, hDtS]; ring
  have hG33_S : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 3 3 = 0 := by
    rw [hentS.2.2.2.2.2.2.1]
    change (r ^ 2 * weylErnstDt a₀ N q r (-1) - 4 * a₀ ^ 2 * (Real.exp (2 * uS)) ^ 2 *
        weylErnstA a₀ N q r (-1) + 8 * a₀ * r * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1)) /
      (Real.exp (2 * uS) * distortedExtremalKerrB a₀ N q r (-1)) = 0
    rw [hAS, hCtS, hDtS]; ring
  have hG13_S : distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 1 3 = 0 := by
    by_cases hr : r = 0
    · subst hr
      simp only [distortedExtremalKerrMetric4, dekF13, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_one, mkVec4_two]
      ring
    · have hmul := hentS.2.2.2.2.2.2.2.1
      change r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 1 3 =
        (-a₀ * r * weylErnstDt a₀ N q r (-1) -
          2 * a₀ * (2 * a₀ + r) * (Real.exp (2 * uS)) ^ 2 * weylErnstA a₀ N q r (-1) +
          2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1)) /
        (Real.exp (2 * uS) * distortedExtremalKerrB a₀ N q r (-1)) at hmul
      rw [hAS, hCtS, hDtS] at hmul
      have h0 : r * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r (-1) φ) 1 3 = 0 := by
        rw [hmul]; ring
      exact (mul_eq_zero.mp h0).resolve_left hr
  clear hentS
  have hNum33_N : dekNum33 a₀ N q r 1 = 0 := by
    unfold dekNum33
    change r ^ 2 * weylErnstDt a₀ N q r 1 -
      4 * a₀ ^ 2 * (Real.exp (2 * uN)) ^ 2 * weylErnstA a₀ N q r 1 +
      8 * a₀ * r * Real.exp (2 * uN) * weylErnstCt a₀ N q r 1 = 0
    rw [hAN, hCtN, hDtN]; ring
  have hNum33_S : dekNum33 a₀ N q r (-1) = 0 := by
    unfold dekNum33
    change r ^ 2 * weylErnstDt a₀ N q r (-1) -
      4 * a₀ ^ 2 * (Real.exp (2 * uS)) ^ 2 * weylErnstA a₀ N q r (-1) +
      8 * a₀ * r * Real.exp (2 * uS) * weylErnstCt a₀ N q r (-1) = 0
    rw [hAS, hCtS, hDtS]; ring
  exact ⟨hG03_N, hG13_N, hG33_N, hG03_S, hG13_S, hG33_S, hNum33_N, hNum33_S, hVN, hVS⟩

/-- **Main Theorem 2(c) — Simultaneous North- and South-Pole regularity (zero conical deficit and
zero NUT twist for arbitrary mixed even & odd multipoles)**. -/
theorem distortedExtremalKerr_zero_conical_deficit {a₀ : ℝ} (_ha₀ : 0 < a₀)
    (N : ℕ) (q : ℕ → ℝ) (v r φ : ℝ)
    (hB_north : 0 < distortedExtremalKerrB a₀ N q r 1)
    (hB_south : 0 < distortedExtremalKerrB a₀ N q r (-1)) :
    let G := distortedExtremalKerrMetric4 a₀ N q
    G (mkVec4 v r 1 φ) 0 3 = 0 ∧
    G (mkVec4 v r 1 φ) 1 3 = 0 ∧
    G (mkVec4 v r 1 φ) 3 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 0 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 1 3 = 0 ∧
    G (mkVec4 v r (-1) φ) 3 3 = 0 ∧
    Tendsto (fun y => G (mkVec4 v r y φ) 3 3 / ((1 - y ^ 2) ^ 2 * G (mkVec4 v r y φ) 2 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) ∧
    Tendsto (fun y => G (mkVec4 v r y φ) 3 3 / ((1 - y ^ 2) ^ 2 * G (mkVec4 v r y φ) 2 2))
      (𝓝[>] (-1 : ℝ)) (𝓝 (1 : ℝ)) := by
  obtain ⟨h03N, h13N, h33N, h03S, h13S, h33S, hNum33_N, hNum33_S, hVN, hVS⟩ :=
    dek_pole_entries_and_num33 a₀ N q v r φ
  obtain ⟨hNum33_hasDeriv_N, hNum33_hasDeriv_S⟩ := hasDerivAt_dekNum33_pole a₀ N q r
  have hpair_y : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => (r, y)) :=
    contDiff_const.prodMk contDiff_id
  have hB_cont : Continuous (fun y : ℝ => distortedExtremalKerrB a₀ N q r y) :=
    ((contDiff_distortedExtremalKerrB_2d a₀ N q).comp hpair_y).continuous
  have hV_cont : Continuous (fun y : ℝ => weylPotentialV N q r y) :=
    ((contDiff_weylPotentialV_2d N q).comp hpair_y).continuous
  have hG33_22 : ∀ y : ℝ,
      distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r y φ) 3 3 =
        dekNum33 a₀ N q r y /
          (Real.exp (2 * weylPotentialU N q r y) * distortedExtremalKerrB a₀ N q r y) ∧
      distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r y φ) 2 2 =
        distortedExtremalKerrB a₀ N q r y * Real.exp (2 * weylPotentialV N q r y) /
          (Real.exp (2 * weylPotentialU N q r y) * (1 - y ^ 2)) := by
    intro y
    have hent := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 v r y φ)
    exact ⟨hent.2.2.2.2.2.2.1, hent.2.2.2.2.2.1⟩
  have hlim_N : Tendsto (fun y =>
      distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r y φ) 3 3 /
        ((1 - y ^ 2) ^ 2 * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r y φ) 2 2))
      (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hslope : Tendsto (slope (dekNum33 a₀ N q r) 1) (𝓝[<] (1 : ℝ))
        (𝓝 (-2 * (distortedExtremalKerrB a₀ N q r 1) ^ 2)) :=
      (hasDerivAt_iff_tendsto_slope.mp hNum33_hasDeriv_N).mono_left
        (nhdsWithin_mono 1 fun y hy => ne_of_lt hy)
    have hden_cont : ContinuousAt
        (fun y : ℝ => -((1 + y) * (distortedExtremalKerrB a₀ N q r y) ^ 2 *
          Real.exp (2 * weylPotentialV N q r y))) 1 := by
      fun_prop
    have hden_ne : -((1 + (1 : ℝ)) * (distortedExtremalKerrB a₀ N q r 1) ^ 2 *
        Real.exp (2 * weylPotentialV N q r 1)) ≠ 0 := by
      rw [hVN, mul_zero, Real.exp_zero, mul_one]
      have hB2 : 0 < (distortedExtremalKerrB a₀ N q r 1) ^ 2 := sq_pos_of_pos hB_north
      linarith
    have hquot : Tendsto (fun y : ℝ => slope (dekNum33 a₀ N q r) 1 y /
        (-((1 + y) * (distortedExtremalKerrB a₀ N q r y) ^ 2 *
          Real.exp (2 * weylPotentialV N q r y))))
        (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h := hslope.div (hden_cont.tendsto.mono_left nhdsWithin_le_nhds) hden_ne
      have hval : (-2 * (distortedExtremalKerrB a₀ N q r 1) ^ 2) /
          (-((1 + (1 : ℝ)) * (distortedExtremalKerrB a₀ N q r 1) ^ 2 *
            Real.exp (2 * weylPotentialV N q r 1))) = 1 := by
        rw [hVN, mul_zero, Real.exp_zero]
        have hBne : distortedExtremalKerrB a₀ N q r 1 ≠ 0 := ne_of_gt hB_north
        apply sub_eq_zero.mp
        field_simp [hBne]
        ring
      rwa [hval] at h
    refine hquot.congr' ?_
    have hB_ev : ∀ᶠ y in 𝓝[<] (1 : ℝ), 0 < distortedExtremalKerrB a₀ N q r y :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const hB_cont).mem_nhds hB_north)
    have hIoo_ev : ∀ᶠ y in 𝓝[<] (1 : ℝ), y ∈ Ioo (-1 : ℝ) 1 :=
      eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.mono (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))
          fun y hy1 hy2 => ⟨hy1, hy2⟩)
    filter_upwards [hB_ev, hIoo_ev] with y hBy hy
    rw [(hG33_22 y).1, (hG33_22 y).2, slope_def_field, hNum33_N, sub_zero]
    exact conical_ratio_north_alg (by nlinarith [hy.1, hy.2]) (by linarith [hy.2])
      (by linarith [hy.1]) (ne_of_gt hBy) (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have hlim_S : Tendsto (fun y =>
      distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r y φ) 3 3 /
        ((1 - y ^ 2) ^ 2 * distortedExtremalKerrMetric4 a₀ N q (mkVec4 v r y φ) 2 2))
      (𝓝[>] (-1 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hslope : Tendsto (slope (dekNum33 a₀ N q r) (-1)) (𝓝[>] (-1 : ℝ))
        (𝓝 (2 * (distortedExtremalKerrB a₀ N q r (-1)) ^ 2)) :=
      (hasDerivAt_iff_tendsto_slope.mp hNum33_hasDeriv_S).mono_left
        (nhdsWithin_mono (-1) fun y hy => ne_of_gt hy)
    have hden_cont : ContinuousAt
        (fun y : ℝ => (1 - y) * (distortedExtremalKerrB a₀ N q r y) ^ 2 *
          Real.exp (2 * weylPotentialV N q r y)) (-1) := by
      fun_prop
    have hden_ne : (1 - (-1 : ℝ)) * (distortedExtremalKerrB a₀ N q r (-1)) ^ 2 *
        Real.exp (2 * weylPotentialV N q r (-1)) ≠ 0 := by
      rw [hVS, mul_zero, Real.exp_zero, mul_one]
      have hB2 : 0 < (distortedExtremalKerrB a₀ N q r (-1)) ^ 2 := sq_pos_of_pos hB_south
      linarith
    have hquot : Tendsto (fun y : ℝ => slope (dekNum33 a₀ N q r) (-1) y /
        ((1 - y) * (distortedExtremalKerrB a₀ N q r y) ^ 2 *
          Real.exp (2 * weylPotentialV N q r y)))
        (𝓝[>] (-1 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h := hslope.div (hden_cont.tendsto.mono_left nhdsWithin_le_nhds) hden_ne
      have hval : (2 * (distortedExtremalKerrB a₀ N q r (-1)) ^ 2) /
          ((1 - (-1 : ℝ)) * (distortedExtremalKerrB a₀ N q r (-1)) ^ 2 *
            Real.exp (2 * weylPotentialV N q r (-1))) = 1 := by
        rw [hVS, mul_zero, Real.exp_zero]
        have hBne : distortedExtremalKerrB a₀ N q r (-1) ≠ 0 := ne_of_gt hB_south
        apply sub_eq_zero.mp
        field_simp [hBne]
        ring
      rwa [hval] at h
    refine hquot.congr' ?_
    have hB_ev : ∀ᶠ y in 𝓝[>] (-1 : ℝ), 0 < distortedExtremalKerrB a₀ N q r y :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const hB_cont).mem_nhds hB_south)
    have hIoo_ev : ∀ᶠ y in 𝓝[>] (-1 : ℝ), y ∈ Ioo (-1 : ℝ) 1 :=
      eventually_nhdsWithin_iff.mpr
        (Filter.Eventually.mono (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 1))
          fun y hy2 hy1 => ⟨hy1, hy2⟩)
    filter_upwards [hB_ev, hIoo_ev] with y hBy hy
    rw [(hG33_22 y).1, (hG33_22 y).2, slope_def_field, hNum33_S, sub_zero]
    exact conical_ratio_south_alg (by nlinarith [hy.1, hy.2]) (by linarith [hy.1])
      (by linarith [hy.2]) (ne_of_gt hBy) (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  exact ⟨h03N, h13N, h33N, h03S, h13S, h33S, hlim_N, hlim_S⟩

end TruthMines.BlackHoleUniqueness
