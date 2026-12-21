module

public import TruthMines.BlackHoleUniqueness.DistortedExtremalKerrCollar
public import TruthMines.BlackHoleUniqueness.PolarCharts4

/-!
# Smooth `S²` Polar-Chart Extension and All-16-Component Gaussian-Null Spin-2 Realization

Completes two foundational geometric bridges for `distortedExtremalKerrMetric4 a₀ N q`:

1. **Smooth Two-Chart `S²` Polar Horizon Extension (`exists_polarCollar_distortedExtremalKerr`)**:
   Constructs `distortedExtremalKerrPolarData4 a₀ N q : AxisymPolarData4` via double-pole smooth
   Hadamard division (`hadamardQuotY2`) of `dekF03`, `dekF13`, `dekF33`, and the conical regularity
   numerator `dekConeDelta`, proving that for every `a₀ > 0`, `N : ℕ`, and arbitrary multipole
   sequence `q : ℕ → ℝ` (including mixed even and odd multipoles simultaneously), both the North
   (`isNorth = true`, covering `y = +1`) and South (`isNorth = false`, covering `y = -1`) 4D
   stereographic polar metrics `distortedExtremalKerrPolarMetric4 isNorth a₀ N q` are smooth `C^∞`
   4D Lorentzian pure-vacuum (`SatisfiesEinsteinVacuum4`) spacetimes across a uniform two-sided
   open collar `{z ∈ ℝ⁴ | |z 1| < r_*}` around the degenerate (`κ = 0`) Killing horizon `{z 1 = 0}`,
   compatible via `pullbackSym2_4 stereoTransition4` on `{X² + Y² ≠ 0}`.

2. **All-16-Component Gaussian-Null Spin-2 Eigenmode Realization
   (`distortedExtremalKerr_gaussianNull_all16_spin2_realization`)**:
   Constructs the global `C^∞(ℝ⁴)` near-horizon gauge diffeomorphism `dekToGaussianNull4 n c`
   `(v, r, y, φ) ↦ (v, r + r^{n+1} α_n(y), y, φ + r^n β_n(y))` fixing `{r = 0}` pointwise with
   identity Jacobian on `{r = 0}`, proving that for every `a₀ > 0`, `n ≥ 2`, and `c ∈ ℝ`, the
   pulled-back exact vacuum metric `pullbackSym2_4 (dekToGaussianNull4 n c) G_DEK` matches the
   4D linearized NHEK spin-2 eigenmode `nhekSpin2EigenPert4 a₀ n (-2c / (n(n-1))) 0` across all 16 tensor components `(μ, ν) ∈ Fin 4 × Fin 4` simultaneously at boost-homogeneous radial order
   `nhekRadialPow n (nhekWeight μ + nhekWeight ν) r = r^{n + w(μ) + w(ν)}`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix Polynomial Set Topology
open scoped ContDiff

namespace TruthMines.BlackHoleUniqueness

@[simp] lemma expSlope_zero : expSlope 0 = 1 := by
  simp [expSlope, dslope_same, Real.deriv_exp]

@[fun_prop] lemma continuous_expSlope : Continuous expSlope :=
  contDiff_expSlope.continuous

/-! ### 1. Pole positivity of `dekBs`, Hadamard division of `dekF03, dekF13, dekF33`, and `dekConeDelta` -/

lemma dekEUs_pos (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) :
    0 < dekEUs N q r y := by
  rw [dekEUs_eq_exp]; exact Real.exp_pos _

lemma dekBs_pole_pos {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    0 < dekBs a₀ N q r 1 ∧ 0 < dekBs a₀ N q r (-1) := by
  rw [dekBs_eq_distortedExtremalKerrB, dekBs_eq_distortedExtremalKerrB,
    distortedExtremalKerrB_eq_Bh, distortedExtremalKerrB_eq_Bh]
  have hCS1 : 1 * weylErnstC a₀ N q r 1 + weylErnstS a₀ N q r 1 =
      a₀ * Real.exp (2 * weylPotentialPhi N q r 1) := by
    unfold weylErnstC weylErnstS; ring
  have hCS2 : (-1 : ℝ) * weylErnstC a₀ N q r (-1) + weylErnstS a₀ N q r (-1) =
      -a₀ * Real.exp (-2 * weylPotentialPhi N q r (-1)) := by
    unfold weylErnstC weylErnstS; ring
  rw [hCS1, hCS2]
  have h1 : 0 < (a₀ * Real.exp (2 * weylPotentialPhi N q r 1)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero ha₀ (Real.exp_ne_zero _))
  have h2 : 0 < (-a₀ * Real.exp (-2 * weylPotentialPhi N q r (-1))) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha₀) (Real.exp_ne_zero _))
  exact ⟨by nlinarith [sq_nonneg (weylErnstX a₀ N q r 1 + a₀)],
         by nlinarith [sq_nonneg (weylErnstX a₀ N q r (-1) + a₀)]⟩

lemma dekDen_pole_ne_zero {a₀ : ℝ} (ha₀ : a₀ ≠ 0) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekDen a₀ N q r 1 ≠ 0 ∧ dekDen a₀ N q r (-1) ≠ 0 := by
  rcases dekBs_pole_pos ha₀ N q r with ⟨h1, h2⟩
  unfold dekDen
  exact ⟨ne_of_gt (mul_pos (dekEUs_pos N q r 1) h1),
         ne_of_gt (mul_pos (dekEUs_pos N q r (-1)) h2)⟩

lemma dekF03_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekF03 a₀ N q r 1 = 0 ∧ dekF03 a₀ N q r (-1) = 0 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF03 dekDDt dekCombCt dekDCt; constructor <;> ring
  · rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
    have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
    have h1 : dekF03 a₀ N q r 1 / dekDen a₀ N q r 1 = 0 := hp.1
    have h2 : dekF03 a₀ N q r (-1) / dekDen a₀ N q r (-1) = 0 := hp.2.2.2.1
    exact ⟨(div_eq_zero_iff.mp h1).resolve_right hd1,
           (div_eq_zero_iff.mp h2).resolve_right hd2⟩

lemma dekF13_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekF13 a₀ N q r 1 = 0 ∧ dekF13 a₀ N q r (-1) = 0 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF13 dekDDt dekCombCt dekDCt dekDA3; constructor <;> ring
  · rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
    have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
    have h1 : dekF13 a₀ N q r 1 / dekDen a₀ N q r 1 = 0 := hp.2.1
    have h2 : dekF13 a₀ N q r (-1) / dekDen a₀ N q r (-1) = 0 := hp.2.2.2.2.1
    exact ⟨(div_eq_zero_iff.mp h1).resolve_right hd1,
           (div_eq_zero_iff.mp h2).resolve_right hd2⟩

lemma dekF33_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekF33 a₀ N q r 1 = 0 ∧ dekF33 a₀ N q r (-1) = 0 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF33 dekDDt dekCombCt dekDCt dekDA3; constructor <;> ring
  · rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
    have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
    have h1 : dekF33 a₀ N q r 1 / dekDen a₀ N q r 1 = 0 := hp.2.2.1
    have h2 : dekF33 a₀ N q r (-1) / dekDen a₀ N q r (-1) = 0 := hp.2.2.2.2.2.1
    exact ⟨(div_eq_zero_iff.mp h1).resolve_right hd1,
           (div_eq_zero_iff.mp h2).resolve_right hd2⟩

lemma contDiff_dekF03_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF03 a₀ N q)) :=
  contDiff_dekF03 a₀ N q

lemma contDiff_dekF13_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF13 a₀ N q)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekF13 a₀ N q p.1 p.2)
  unfold dekF13
  have hddt := contDiff_dekDDt a₀ N q
  have heus := contDiff_dekEUs N q
  have hda3 := contDiff_dekDA3 a₀ N q
  have hup := contDiff_dekUp N q
  have hcct := contDiff_dekCombCt a₀ N q
  fun_prop

lemma contDiff_dekF33_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekF33 a₀ N q)) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => dekF33 a₀ N q p.1 p.2)
  unfold dekF33
  have hddt := contDiff_dekDDt a₀ N q
  have heus := contDiff_dekEUs N q
  have hda3 := contDiff_dekDA3 a₀ N q
  have hup := contDiff_dekUp N q
  have hcct := contDiff_dekCombCt a₀ N q
  fun_prop

lemma hasDerivAt_dekF33_pole (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    HasDerivAt (dekF33 a₀ N q r) (-2 * (dekBs a₀ N q r 1) ^ 2) 1 ∧
    HasDerivAt (dekF33 a₀ N q r) (2 * (dekBs a₀ N q r (-1)) ^ 2) (-1) := by
  by_cases ha : a₀ = 0
  · subst ha
    have hBs : ∀ y, dekBs 0 N q r y = r ^ 2 := by
      intro y; unfold dekBs dekDB; ring
    have hF : dekF33 0 N q r = fun y : ℝ => -(y ^ 2 - 1) * r ^ 4 := by
      ext y; unfold dekF33 dekDDt dekCombCt dekDCt dekDA3; ring
    rw [hBs 1, hBs (-1), hF]
    constructor
    · exact ((((hasDerivAt_pow 2 (1 : ℝ)).sub_const (1 : ℝ)).neg).mul_const (r ^ 4)).congr_deriv
        (by ring)
    · exact ((((hasDerivAt_pow 2 (-1 : ℝ)).sub_const (1 : ℝ)).neg).mul_const (r ^ 4)).congr_deriv
        (by ring)
  · rcases hasDerivAt_dekNum33_pole a₀ N q r with ⟨hd1, hd2⟩
    rw [← dekBs_eq_distortedExtremalKerrB] at hd1 hd2
    rcases dekDen_pole_ne_zero ha N q r with ⟨hden1, hden2⟩
    have hden_cont : Continuous (fun y : ℝ => dekDen a₀ N q r y) :=
      ((contDiff_dekDen a₀ N q).comp (contDiff_const.prodMk contDiff_id)).continuous
    have heq_of_ne : ∀ y : ℝ, dekDen a₀ N q r y ≠ 0 →
        dekF33 a₀ N q r y = dekNum33 a₀ N q r y := by
      intro y hy_ne
      have hent := (distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 0 r y 0)).2.2.2.2.2.2.1
      simp only [mkVec4_one, mkVec4_two] at hent
      change dekF33 a₀ N q r y / dekDen a₀ N q r y =
        dekNum33 a₀ N q r y / (Real.exp (2 * weylPotentialU N q r y) *
          distortedExtremalKerrB a₀ N q r y) at hent
      rw [← dekEUs_eq_exp, ← dekBs_eq_distortedExtremalKerrB] at hent
      change dekF33 a₀ N q r y / dekDen a₀ N q r y = dekNum33 a₀ N q r y / dekDen a₀ N q r y at hent
      exact (div_left_inj' hy_ne).mp hent
    have hev1 : dekF33 a₀ N q r =ᶠ[𝓝 (1 : ℝ)] dekNum33 a₀ N q r := by
      filter_upwards [hden_cont.continuousAt.eventually_ne hden1] with y hy
      exact heq_of_ne y hy
    have hev2 : dekF33 a₀ N q r =ᶠ[𝓝 (-1 : ℝ)] dekNum33 a₀ N q r := by
      filter_upwards [hden_cont.continuousAt.eventually_ne hden2] with y hy
      exact heq_of_ne y hy
    exact ⟨hd1.congr_of_eventuallyEq hev1, hd2.congr_of_eventuallyEq hev2⟩

lemma hadamardQuotY2_dekF33_pole (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    hadamardQuotY2 (dekF33 a₀ N q) r 1 = (dekBs a₀ N q r 1) ^ 2 ∧
    hadamardQuotY2 (dekF33 a₀ N q) r (-1) = (dekBs a₀ N q r (-1)) ^ 2 := by
  have hpv := hadamardQuotY2_pole_values (contDiff_dekF33_2d a₀ N q)
    (fun s => (dekF33_pole_zero a₀ N q s).1)
    (fun s => (dekF33_pole_zero a₀ N q s).2) r
  rcases hasDerivAt_dekF33_pole a₀ N q r with ⟨hd1, hd2⟩
  rw [hd1.deriv, hd2.deriv] at hpv
  exact ⟨by linarith [hpv.1], by linarith [hpv.2]⟩

/-- Conical-regularity numerator `(dekBs)² * dekEVs - hadamardQuotY2 dekF33`, which is jointly `C^∞`
on `ℝ²` and vanishes identically at both poles `y = ±1` for all `(a₀, r) ∈ ℝ²`. -/
def dekConeDelta (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r y : ℝ) : ℝ :=
  (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y

lemma contDiff_dekConeDelta_2d (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (dekConeDelta a₀ N q)) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => (dekBs a₀ N q p.1 p.2) ^ 2 * dekEVs N q p.1 p.2) :=
    ((contDiff_dekBs a₀ N q).pow 2).mul (contDiff_dekEVs N q)
  exact h1.sub (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ N q))

lemma dekConeDelta_pole_zero (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) :
    dekConeDelta a₀ N q r 1 = 0 ∧ dekConeDelta a₀ N q r (-1) = 0 := by
  rcases hadamardQuotY2_dekF33_pole a₀ N q r with ⟨hq1, hq2⟩
  have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
  have hv1 : dekEVs N q r 1 = 1 := by rw [dekEVs_eq_exp, hp.2.2.2.2.2.2.2.2.1]; simp
  have hv2 : dekEVs N q r (-1) = 1 := by rw [dekEVs_eq_exp, hp.2.2.2.2.2.2.2.2.2]; simp
  unfold dekConeDelta
  rw [hq1, hq2, hv1, hv2]
  exact ⟨by ring, by ring⟩

/-- `AxisymPolarData4` record for `distortedExtremalKerrMetric4 a₀ N q`. -/
def distortedExtremalKerrPolarData4 (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) : AxisymPolarData4 where
  F00 := fun r y => dekF00 a₀ N q r y / dekDen a₀ N q r y
  F01 := fun r y => dekF01 a₀ N q r y / dekDen a₀ N q r y
  F11 := fun r y => dekF11 a₀ N q r y / dekDen a₀ N q r y
  F02 := fun _ _ => 0
  H03 := fun r y => hadamardQuotY2 (dekF03 a₀ N q) r y / dekDen a₀ N q r y
  H13 := fun r y => hadamardQuotY2 (dekF13 a₀ N q) r y / dekDen a₀ N q r y
  H22 := fun r y => ((dekBs a₀ N q r y) ^ 2 * dekEVs N q r y) / dekDen a₀ N q r y
  H23 := fun _ _ => 0
  H33 := fun r y => hadamardQuotY2 (dekF33 a₀ N q) r y / dekDen a₀ N q r y
  Qpos := fun r y => ((1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y) / dekDen a₀ N q r y
  Qneg := fun r y => ((1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y) / dekDen a₀ N q r y
  hQpos := by
    intro r y
    have hfac := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N q)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).1)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).2) r y
    have hsub : (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y =
        (1 - y ^ 2) * hadamardQuotY2 (dekConeDelta a₀ N q) r y := hfac.symm
    simp only [div_eq_mul_inv]
    linear_combination (dekDen a₀ N q r y)⁻¹ * hsub
  hQneg := by
    intro r y
    have hfac := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N q)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).1)
      (fun s => (dekConeDelta_pole_zero a₀ N q s).2) r y
    have hsub : (dekBs a₀ N q r y) ^ 2 * dekEVs N q r y - hadamardQuotY2 (dekF33 a₀ N q) r y =
        (1 - y ^ 2) * hadamardQuotY2 (dekConeDelta a₀ N q) r y := hfac.symm
    simp only [div_eq_mul_inv]
    linear_combination (dekDen a₀ N q r y)⁻¹ * hsub

/-- Smooth North (`isNorth = true`) and South (`isNorth = false`) 4D stereographic polar metrics
extending `distortedExtremalKerrMetric4 a₀ N q` across both poles `(X, Y) = (0, 0)` (`y = ±1`). -/
def distortedExtremalKerrPolarMetric4 (isNorth : Bool) (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) :
    Sym2Field4 :=
  stereoSym2OfPolarData4 isNorth (distortedExtremalKerrPolarData4 a₀ N q)

lemma cylSym2_distortedExtremalKerrPolarData4_eq {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {x : Vec4}
    (hB : dekBs a₀ N q (x 1) (x 2) ≠ 0) :
    cylSym2OfPolarData4 (distortedExtremalKerrPolarData4 a₀ N q) x =
      distortedExtremalKerrMetric4 a₀ N q x := by
  have h03 := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekF03_2d a₀ N q)
    (fun s => (dekF03_pole_zero a₀ N q s).1)
    (fun s => (dekF03_pole_zero a₀ N q s).2) (x 1) (x 2)
  have h13 := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekF13_2d a₀ N q)
    (fun s => (dekF13_pole_zero a₀ N q s).1)
    (fun s => (dekF13_pole_zero a₀ N q s).2) (x 1) (x 2)
  have h33 := one_sub_sq_mul_hadamardQuotY2 (contDiff_dekF33_2d a₀ N q)
    (fun s => (dekF33_pole_zero a₀ N q s).1)
    (fun s => (dekF33_pole_zero a₀ N q s).2) (x 1) (x 2)
  have h22 : (((dekBs a₀ N q (x 1) (x 2)) ^ 2 * dekEVs N q (x 1) (x 2)) /
        dekDen a₀ N q (x 1) (x 2)) / (1 - (x 2) ^ 2) =
      dekBs a₀ N q (x 1) (x 2) * dekEVs N q (x 1) (x 2) /
        (dekEUs N q (x 1) (x 2) * (1 - (x 2) ^ 2)) := by
    unfold dekDen
    rw [div_div]
    have hmul : (dekBs a₀ N q (x 1) (x 2)) ^ 2 * dekEVs N q (x 1) (x 2) /
        (dekEUs N q (x 1) (x 2) * dekBs a₀ N q (x 1) (x 2) * (1 - (x 2) ^ 2)) =
        (dekBs a₀ N q (x 1) (x 2) * (dekBs a₀ N q (x 1) (x 2) * dekEVs N q (x 1) (x 2))) /
          (dekBs a₀ N q (x 1) (x 2) * (dekEUs N q (x 1) (x 2) * (1 - (x 2) ^ 2))) := by
      congr 1 <;> ring
    rw [hmul, mul_div_mul_left _ _ hB]
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [cylSym2OfPolarData4, distortedExtremalKerrPolarData4, distortedExtremalKerrMetric4,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero]
  · rw [← mul_div_assoc, h03]
  · rw [← mul_div_assoc, h13]
  · exact h22
  · rw [← mul_div_assoc, h03]
  · rw [← mul_div_assoc, h13]
  · rw [← mul_div_assoc, h33]

lemma dek_pole_vr_det (a₀ : ℝ) (N : ℕ) (q : ℕ → ℝ) (r : ℝ) (isNorth : Bool) :
    (dekF01 a₀ N q r (poleSign isNorth)) ^ 2 -
      dekF00 a₀ N q r (poleSign isNorth) * dekF11 a₀ N q r (poleSign isNorth) =
    4 * a₀ ^ 4 * (dekDen a₀ N q r (poleSign isNorth)) ^ 2 := by
  by_cases ha : a₀ = 0
  · subst ha; unfold dekF01 dekF00; ring
  · by_cases hr : r = 0
    · subst hr
      unfold dekF01 dekF00 dekDen dekEUs dekBs
      cases isNorth <;> simp [poleSign] <;> ring
    · set y₀ := poleSign isNorth
      have hy0_sq : y₀ ^ 2 = 1 := poleSign_sq isNorth
      rcases dekDen_pole_ne_zero ha N q r with ⟨hd1, hd2⟩
      have hden_ne : dekDen a₀ N q r y₀ ≠ 0 := by
        dsimp [y₀, poleSign]; cases isNorth <;> simp [hd1, hd2]
      have hent := distortedExtremalKerrMetric4_entries a₀ N q (mkVec4 0 r y₀ 0)
      simp only [mkVec4_one, mkVec4_two] at hent
      set EU2 := Real.exp (2 * weylPotentialU N q r y₀)
      set EV2 := Real.exp (2 * weylPotentialV N q r y₀)
      set Ah := weylErnstA a₀ N q r y₀
      set Bh := distortedExtremalKerrB a₀ N q r y₀
      set Ct := weylErnstCt a₀ N q r y₀
      set Dt := weylErnstDt a₀ N q r y₀
      have hden_eq : EU2 * Bh = dekDen a₀ N q r y₀ := by
        dsimp [EU2, Bh]; rw [← dekEUs_eq_exp, ← dekBs_eq_distortedExtremalKerrB]; rfl
      have h00 : dekF00 a₀ N q r y₀ = a₀ ^ 2 * r ^ 2 * Dt := by
        have h := hent.1
        change dekF00 a₀ N q r y₀ / dekDen a₀ N q r y₀ = a₀ ^ 2 * r ^ 2 * Dt / (EU2 * Bh) at h
        rw [hden_eq] at h; exact (div_left_inj' hden_ne).mp h
      have h01 : dekF01 a₀ N q r y₀ = a₀ * (2 * (2 * a₀ + r) * EU2 * Ct - a₀ * Dt) := by
        have h := hent.2.1
        change dekF01 a₀ N q r y₀ / dekDen a₀ N q r y₀ =
          a₀ * (2 * (2 * a₀ + r) * EU2 * Ct - a₀ * Dt) / (EU2 * Bh) at h
        rw [hden_eq] at h; exact (div_left_inj' hden_ne).mp h
      have h11 : r ^ 2 * dekF11 a₀ N q r y₀ =
          a₀ ^ 2 * Dt + Bh ^ 2 * EV2 - (2 * a₀ + r) ^ 2 * EU2 ^ 2 * Ah -
            4 * a₀ * (2 * a₀ + r) * EU2 * Ct := by
        have h := hent.2.2.2.2.2.2.2.2.2.1
        change r ^ 2 * (dekF11 a₀ N q r y₀ / dekDen a₀ N q r y₀) =
          (a₀ ^ 2 * Dt + Bh ^ 2 * EV2 - (2 * a₀ + r) ^ 2 * EU2 ^ 2 * Ah -
            4 * a₀ * (2 * a₀ + r) * EU2 * Ct) / (EU2 * Bh) at h
        rw [← mul_div_assoc, hden_eq] at h; exact (div_left_inj' hden_ne).mp h
      have hADt := weylErnst_A_Dt_eq a₀ N q r y₀
      change Ah * Dt = (1 - y₀ ^ 2) * Bh ^ 2 - 4 * Ct ^ 2 at hADt
      rw [hy0_sq, sub_self, zero_mul, zero_sub] at hADt
      have hEV_pole : EV2 = 1 := by
        have hp := dek_pole_entries_and_num33 a₀ N q 0 r 0
        dsimp [EV2, y₀, poleSign]
        cases isNorth <;> simp [hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2]
      have hDt_pole : Dt = -4 * a₀ ^ 2 * EU2 ^ 2 := by
        dsimp [Dt, EU2, y₀, poleSign]
        cases isNorth
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hPhiS : weylPotentialPhi N q r (-1) = -weylPotentialU N q r (-1) := by
            rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_neg_one, mul_neg,
              ← weylPotentialU_eq_r_sq_mul]
          unfold weylErnstDt
          rw [hPhiS]
          have hneg : -4 * -weylPotentialU N q r (-1) = 4 * weylPotentialU N q r (-1) := by ring
          have h4 : Real.exp (4 * weylPotentialU N q r (-1)) =
              (Real.exp (2 * weylPotentialU N q r (-1))) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [hneg, h4]; ring
        · simp only [↓reduceIte]
          have hPhiN : weylPotentialPhi N q r 1 = weylPotentialU N q r 1 := by
            rw [weylPotentialPhi_eq_r_sq_mul, weylReducedPhi_pole_one,
              ← weylPotentialU_eq_r_sq_mul]
          unfold weylErnstDt
          rw [hPhiN]
          have h4 : Real.exp (4 * weylPotentialU N q r 1) =
              (Real.exp (2 * weylPotentialU N q r 1)) ^ 2 := by
            rw [sq, ← Real.exp_add]; ring_nf
          rw [h4]; ring
      apply mul_left_cancel₀ (pow_ne_zero 2 hr)
      have hmul : r ^ 2 * ((dekF01 a₀ N q r y₀) ^ 2 -
            dekF00 a₀ N q r y₀ * dekF11 a₀ N q r y₀) =
          r ^ 2 * (dekF01 a₀ N q r y₀) ^ 2 -
            (a₀ ^ 2 * r ^ 2 * Dt) * (r ^ 2 * dekF11 a₀ N q r y₀) := by
        rw [h00]; ring
      rw [hmul, h01, h11, ← hden_eq, hEV_pole, hDt_pole]
      have hADt' : Ah * (-4 * a₀ ^ 2 * EU2 ^ 2) + 4 * Ct ^ 2 = 0 := by
        rw [← hDt_pole]; linarith
      linear_combination (r ^ 2 * a₀ ^ 2 * (2 * a₀ + r) ^ 2 * EU2 ^ 2) * hADt'

/-- Uniform collar `{r | |r| < r_*} × (-2, 2)` on which `dekBs a₀ N q r y > 0`. -/
lemma exists_polarRadius_dekBs_pos {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      ∀ r ∈ Ioo (-r_star) r_star, ∀ y ∈ Ioo (-2 : ℝ) 2, 0 < dekBs a₀ N q r y := by
  let K : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by norm_num, by norm_num⟩⟩
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ => |dekDB a₀ N q p.1 p.2|) K :=
    (continuous_abs.comp (contDiff_dekDB a₀ N q).continuous).continuousOn
  obtain ⟨p₀, _, hp₀_max⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  let M : ℝ := |dekDB a₀ N q p₀.1 p₀.2| + 1
  have hM_pos : 0 < M := by dsimp [M]; linarith [abs_nonneg (dekDB a₀ N q p₀.1 p₀.2)]
  let r_star : ℝ := min (min 1 (a₀ / 2)) (a₀ ^ 2 / (8 * M))
  have hr_star_pos : 0 < r_star :=
    lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  refine ⟨r_star, hr_star_pos, ?_⟩
  intro r hr y hy
  have hr_abs : |r| < r_star := abs_lt.mpr hr
  have hr_min1 : |r| < min 1 (a₀ / 2) := lt_of_lt_of_le hr_abs (min_le_left _ _)
  have hr1 : |r| < 1 := lt_of_lt_of_le hr_min1 (min_le_left _ _)
  have hra : |r| < a₀ / 2 := lt_of_lt_of_le hr_min1 (min_le_right _ _)
  have hrM : |r| < a₀ ^ 2 / (8 * M) := lt_of_lt_of_le hr_abs (min_le_right _ _)
  have hmemK : (r, y) ∈ K :=
    ⟨⟨le_of_lt (abs_lt.mp hr1).1, le_of_lt (abs_lt.mp hr1).2⟩,
     ⟨le_of_lt hy.1, le_of_lt hy.2⟩⟩
  have habs_le : |dekDB a₀ N q r y| ≤ M := by
    have hle := isMaxOn_iff.mp hp₀_max (r, y) hmemK
    dsimp [M] at hle ⊢; linarith
  have hdb_ge : -M ≤ dekDB a₀ N q r y := neg_le_of_abs_le habs_le
  have hr2_le : r ^ 2 ≤ |r| := by
    have h0 : 0 ≤ |r| := abs_nonneg r
    have hsq : r ^ 2 = |r| * |r| := by rw [← sq, sq_abs]
    nlinarith
  have hr2M : r ^ 2 * M < a₀ ^ 2 / 8 := by
    have h1 : r ^ 2 * M ≤ |r| * M := mul_le_mul_of_nonneg_right hr2_le (le_of_lt hM_pos)
    have h2 : |r| * M < (a₀ ^ 2 / (8 * M)) * M := mul_lt_mul_of_pos_right hrM hM_pos
    have h3 : (a₀ ^ 2 / (8 * M)) * M = a₀ ^ 2 / 8 := by field_simp [ne_of_gt hM_pos]
    linarith
  have ha_sq : a₀ ^ 2 / 4 < (a₀ + r) ^ 2 := by
    have hlow : -(a₀ / 2) < r := (abs_lt.mp hra).1
    nlinarith
  have hprod_ge : -(r ^ 2 * M) ≤ r ^ 2 * dekDB a₀ N q r y := by
    have h := mul_le_mul_of_nonneg_left hdb_ge (sq_nonneg r)
    linarith
  unfold dekBs
  nlinarith [sq_nonneg (a₀ * y)]

private lemma contDiffOn_div_dekDen {a₀ : ℝ} {N : ℕ} {q : ℕ → ℝ} {S : Set (ℝ × ℝ)}
    (N_fn : ℝ → ℝ → ℝ)
    (hN : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => N_fn p.1 p.2))
    (hden : ∀ p ∈ S, dekDen a₀ N q p.1 p.2 ≠ 0) :
    ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry fun r y => N_fn r y / dekDen a₀ N q r y) S :=
  hN.contDiffOn.div (contDiff_dekDen a₀ N q).contDiffOn hden

set_option maxHeartbeats 800000 in
/-- Two-chart `S²` stereographic polar extension of `distortedExtremalKerrMetric4 a₀ N q` across both poles `y = ±1`:
For every `a₀ > 0`, `N : ℕ`, and multipole sequence `q : ℕ → ℝ`, there exists `r_star > 0` such
that on the entire two-sided open 4D polar collar `Ω_pol = {z ∈ ℝ⁴ | |z 1| < r_star}` (`(X, Y) ∈ ℝ²`
unrestricted, covering `(X, Y) = (0, 0)` corresponding to `y = +1` for `isNorth = true` and
`y = -1` for `isNorth = false`):
1. Both `distortedExtremalKerrPolarMetric4 true a₀ N q` and
   `distortedExtremalKerrPolarMetric4 false a₀ N q` satisfy `SatisfiesEinsteinVacuum4` (`C^∞`,
   Lorentzian signature `(-, +, +, +)`, `Ric = 0` everywhere on `Ω_pol`, including at the poles).
2. Both admit `{z ∈ ℝ⁴ | z 1 = 0}` as a smooth embedded degenerate (`κ = 0`) Killing horizon
   (`IsDegenerateKillingHorizon4`) across the poles.
3. Away from the poles, both agree via `pullbackSym2_4` with `distortedExtremalKerrMetric4 a₀ N q`
   and glue smoothly to each other on `{X² + Y² ≠ 0}` via `pullbackSym2_4 stereoTransition4`. -/
theorem exists_polarCollar_distortedExtremalKerr {a₀ : ℝ} (ha₀ : 0 < a₀) (N : ℕ) (q : ℕ → ℝ) :
    ∃ r_star : ℝ, 0 < r_star ∧
      (∀ isNorth : Bool,
        SatisfiesEinsteinVacuum4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
          {z : Vec4 | |z 1| < r_star} ∧
        IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
          horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0}) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, |z 1| < r_star → z 2 ≠ 0 →
        pullbackSym2_4 (stereoToCylX4 isNorth) (distortedExtremalKerrMetric4 a₀ N q) z =
          distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
      (∀ isNorth : Bool, ∀ z : Vec4, |z 1| < r_star → z 3 ≠ 0 →
        pullbackSym2_4 (stereoToCylY4 isNorth) (distortedExtremalKerrMetric4 a₀ N q) z =
          distortedExtremalKerrPolarMetric4 isNorth a₀ N q z) ∧
      (∀ z : Vec4, (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 →
        pullbackSym2_4 stereoTransition4 (distortedExtremalKerrPolarMetric4 false a₀ N q) z =
          distortedExtremalKerrPolarMetric4 true a₀ N q z) := by
  obtain ⟨r_star, hr_pos, hBs_pos⟩ := exists_polarRadius_dekBs_pos ha₀ N q
  let I : Set ℝ := Ioo (-r_star) r_star
  let S2 : Set (ℝ × ℝ) := I ×ˢ Ioo (-2 : ℝ) 2
  let D := distortedExtremalKerrPolarData4 a₀ N q
  have hI_eq : {z : Vec4 | |z 1| < r_star} = {z : Vec4 | z 1 ∈ I} := by
    ext z; simp [I, abs_lt]
  have hden_ne : ∀ p ∈ S2, dekDen a₀ N q p.1 p.2 ≠ 0 := fun p hp =>
    ne_of_gt (mul_pos (dekEUs_pos N q p.1 p.2) (hBs_pos p.1 hp.1 p.2 hp.2))
  have hvac_dek := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q
  let V_cyl : Set Vec4 := {x : Vec4 | x 1 ∈ I ∧ |x 2| < 1}
  have hV_open : IsOpen V_cyl :=
    (isOpen_Ioo.preimage (coordCLM4 1).continuous).inter
      (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
  have hV_sub : V_cyl ⊆ distortedExtremalKerrDomain4 a₀ N q := by
    intro x ⟨hx1, hx2⟩
    have hy2 : x 2 ∈ Ioo (-2 : ℝ) 2 :=
      ⟨by linarith [(abs_lt.mp hx2).1], by linarith [(abs_lt.mp hx2).2]⟩
    refine ⟨hx2, ?_⟩
    rw [← dekBs_eq_distortedExtremalKerrB]
    exact hBs_pos (x 1) hx1 (x 2) hy2
  have hcyl_eq : ∀ x ∈ V_cyl, cylSym2OfPolarData4 D x = distortedExtremalKerrMetric4 a₀ N q x := by
    intro x ⟨hx1, hx2⟩
    have hy2 : x 2 ∈ Ioo (-2 : ℝ) 2 :=
      ⟨by linarith [(abs_lt.mp hx2).1], by linarith [(abs_lt.mp hx2).2]⟩
    exact cylSym2_distortedExtremalKerrPolarData4_eq (ne_of_gt (hBs_pos (x 1) hx1 (x 2) hy2))
  have hvac_cyl : SatisfiesEinsteinVacuum4 (cylSym2OfPolarData4 D) V_cyl :=
    { isOpen_domain := hV_open
      smooth := fun μ ν =>
        ((hvac_dek.smooth μ ν).mono hV_sub).congr fun x hx =>
          congr_fun (congr_fun (hcyl_eq x hx) μ) ν
      lorentzian := fun x hx => by
        rw [hcyl_eq x hx]; exact hvac_dek.lorentzian x (hV_sub hx)
      ricci_zero := fun x hx μ ν => by
        rw [ricci4_congr_open hV_open hcyl_eq hx μ ν]
        exact hvac_dek.ricci_zero x (hV_sub hx) μ ν }
  have hF00_0 : ∀ y : ℝ, D.F00 0 y = 0 := by
    intro y; dsimp only [D, distortedExtremalKerrPolarData4]; unfold dekF00; ring
  have hdF00_0 : ∀ y : ℝ, deriv (fun r => D.F00 r y) 0 = 0 := by
    intro y
    let g : ℝ → ℝ := fun r =>
      (-a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) +
        a₀ ^ 2 * dekDDt a₀ N q r y * r ^ 2) / dekDen a₀ N q r y
    have hEq : (fun r => D.F00 r y) = fun r => r ^ 2 * g r := by
      ext r; dsimp only [D, distortedExtremalKerrPolarData4, g]; unfold dekF00; ring
    have hden0 : dekDen a₀ N q 0 y ≠ 0 := by
      have hden_eq : dekDen a₀ N q 0 y = a₀ ^ 2 * (y ^ 2 + 1) := by
        unfold dekDen dekEUs dekBs; ring
      rw [hden_eq]
      exact ne_of_gt (mul_pos (sq_pos_of_pos ha₀) (by linarith [sq_nonneg y]))
    have hg_diff : DifferentiableAt ℝ g 0 := by
      have hddt : DifferentiableAt ℝ (fun r : ℝ => dekDDt a₀ N q r y) 0 :=
        ((contDiff_dekDDt a₀ N q).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by decide) 0
      have hpoly : DifferentiableAt ℝ (fun r : ℝ =>
          -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1))) 0 :=
        (((differentiableAt_id.const_mul (4 * a₀)).add (differentiableAt_id.pow 2)).mul_const
          (y ^ 2 - 1) |>.const_add (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3))).const_mul (-a₀ ^ 2)
      have hnum_d : DifferentiableAt ℝ (fun r : ℝ =>
          -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)) +
            a₀ ^ 2 * dekDDt a₀ N q r y * r ^ 2) 0 :=
        hpoly.add ((hddt.const_mul (a₀ ^ 2)).mul (differentiableAt_id.pow 2))
      have hden_d : DifferentiableAt ℝ (fun r : ℝ => dekDen a₀ N q r y) 0 :=
        ((contDiff_dekDen a₀ N q).comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by decide) 0
      exact hnum_d.div hden_d hden0
    have hd_pow : HasDerivAt (fun r : ℝ => r ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    have hd : HasDerivAt (fun r => r ^ 2 * g r) 0 0 := by
      simpa using hd_pow.fun_mul hg_diff.hasDerivAt
    rw [hEq, hd.deriv]
  have hF01_ne : ∀ y : ℝ, D.F01 0 y ≠ 0 := by
    intro y
    dsimp only [D, distortedExtremalKerrPolarData4]
    have hnum : dekF01 a₀ N q 0 y = (a₀ ^ 2 * (y ^ 2 + 1)) ^ 2 := by unfold dekF01; ring
    have hden : dekDen a₀ N q 0 y = a₀ ^ 2 * (y ^ 2 + 1) := by unfold dekDen dekEUs dekBs; ring
    have hpos : 0 < a₀ ^ 2 * (y ^ 2 + 1) :=
      mul_pos (sq_pos_of_pos ha₀) (by linarith [sq_nonneg y])
    rw [hnum, hden]
    exact div_ne_zero (ne_of_gt (sq_pos_of_pos hpos)) (ne_of_gt hpos)
  have hH03_0 : ∀ y : ℝ, D.H03 0 y = 0 := by
    intro y
    dsimp only [D, distortedExtremalKerrPolarData4]
    have hf0 : dekF03 a₀ N q 0 = fun _ => (0 : ℝ) := by ext s; unfold dekF03; ring
    have hq0 : hadamardQuotY2 (dekF03 a₀ N q) 0 y = 0 := by
      unfold hadamardQuotY2 hadamardQuotY
      simp [hf0]
    rw [hq0, zero_div]
  have hqCone_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ => hadamardQuotY2 (dekConeDelta a₀ N q) p.1 p.2) :=
    contDiff_hadamardQuotY2 (contDiff_dekConeDelta_2d a₀ N q)
  have hmain : ∀ isNorth : Bool,
      SatisfiesEinsteinVacuum4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
        {z : Vec4 | |z 1| < r_star} ∧
      IsDegenerateKillingHorizon4 (distortedExtremalKerrPolarMetric4 isNorth a₀ N q)
        horizonGeneratorVec4 {z : Vec4 | |z 1| < r_star} {z : Vec4 | z 1 = 0} := by
    intro isNorth
    rw [hI_eq]
    have hvac_pol : SatisfiesEinsteinVacuum4
        (distortedExtremalKerrPolarMetric4 isNorth a₀ N q) {z : Vec4 | z 1 ∈ I} := by
      refine satisfiesEinsteinVacuum4_stereoSym2OfPolarData4 isNorth D isOpen_Ioo
        (contDiffOn_div_dekDen (dekF00 a₀ N q) (contDiff_dekF00 a₀ N q) hden_ne)
        (contDiffOn_div_dekDen (dekF01 a₀ N q) (contDiff_dekF01 a₀ N q) hden_ne)
        (contDiffOn_div_dekDen (dekF11 a₀ N q) (contDiff_dekF11 a₀ N q) hden_ne)
        contDiffOn_const
        (contDiffOn_div_dekDen (hadamardQuotY2 (dekF03 a₀ N q))
          (contDiff_hadamardQuotY2 (contDiff_dekF03_2d a₀ N q)) hden_ne)
        (contDiffOn_div_dekDen (hadamardQuotY2 (dekF13 a₀ N q))
          (contDiff_hadamardQuotY2 (contDiff_dekF13_2d a₀ N q)) hden_ne)
        contDiffOn_const
        (contDiffOn_div_dekDen (hadamardQuotY2 (dekF33 a₀ N q))
          (contDiff_hadamardQuotY2 (contDiff_dekF33_2d a₀ N q)) hden_ne)
        (contDiffOn_div_dekDen (fun r y => (1 + y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y)
          ((contDiff_const.add contDiff_snd).mul hqCone_cd) hden_ne)
        (contDiffOn_div_dekDen (fun r y => (1 - y) * hadamardQuotY2 (dekConeDelta a₀ N q) r y)
          ((contDiff_const.sub contDiff_snd).mul hqCone_cd) hden_ne)
        hvac_cyl ?_ ?_
      · intro r hr
        have hy0_mem : poleSign isNorth ∈ Ioo (-2 : ℝ) 2 := by
          cases isNorth <;> simp [poleSign] <;> norm_num
        have hden : dekDen a₀ N q r (poleSign isNorth) ≠ 0 := hden_ne (r, _) ⟨hr, hy0_mem⟩
        dsimp only [D, distortedExtremalKerrPolarData4]
        have hdet := dek_pole_vr_det a₀ N q r isNorth
        have hcalc : (dekF01 a₀ N q r (poleSign isNorth) / dekDen a₀ N q r (poleSign isNorth)) ^ 2 -
            (dekF00 a₀ N q r (poleSign isNorth) / dekDen a₀ N q r (poleSign isNorth)) *
              (dekF11 a₀ N q r (poleSign isNorth) / dekDen a₀ N q r (poleSign isNorth)) =
            ((dekF01 a₀ N q r (poleSign isNorth)) ^ 2 -
              dekF00 a₀ N q r (poleSign isNorth) * dekF11 a₀ N q r (poleSign isNorth)) /
              (dekDen a₀ N q r (poleSign isNorth)) ^ 2 := by
          field_simp [hden]
        rw [hcalc, hdet, mul_div_cancel_right₀ _ (pow_ne_zero 2 hden)]
        exact mul_pos (by norm_num) (pow_pos ha₀ 4)
      · intro r hr
        have hy0_mem : poleSign isNorth ∈ Ioo (-2 : ℝ) 2 := by
          cases isNorth <;> simp [poleSign] <;> norm_num
        dsimp only [D, distortedExtremalKerrPolarData4]
        have hq33 : hadamardQuotY2 (dekF33 a₀ N q) r (poleSign isNorth) =
            (dekBs a₀ N q r (poleSign isNorth)) ^ 2 := by
          rcases hadamardQuotY2_dekF33_pole a₀ N q r with ⟨h1, h2⟩
          cases isNorth <;> simpa [poleSign]
        rw [hq33]
        have hB := hBs_pos r hr _ hy0_mem
        have hden_pos : 0 < dekDen a₀ N q r (poleSign isNorth) :=
          mul_pos (dekEUs_pos N q r _) hB
        exact div_pos (sq_pos_of_pos hB) hden_pos
    have hhor_pol := isDegenerateKillingHorizon4_stereoSym2OfPolarData4 isNorth D
      (by simp [I, hr_pos] : (0 : ℝ) ∈ I) hvac_pol hF00_0 hdF00_0 hF01_ne
      (fun _ => rfl) hH03_0
    exact ⟨hvac_pol, hhor_pol⟩
  refine ⟨r_star, hr_pos, hmain, ?_, ?_, ?_⟩
  · intro isNorth z hz1 hz2
    have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz2) (by linarith [sq_nonneg (z 3)]))
    have hmem : stereoToCylX4 isNorth z ∈ V_cyl :=
      ⟨abs_lt.mp hz1, abs_stereoY_lt_one_of_ne hXY isNorth⟩
    unfold distortedExtremalKerrPolarMetric4
    change _ = stereoSym2OfPolarData4 isNorth D z
    rw [← pullback_stereoToCylX4_eq isNorth D hz2]
    unfold pullbackSym2_4
    rw [hcyl_eq _ hmem]
  · intro isNorth z hz1 hz3
    have hXY : (z 2) ^ 2 + (z 3) ^ 2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (sq_pos_of_ne_zero hz3) (by linarith [sq_nonneg (z 2)]))
    have hmem : stereoToCylY4 isNorth z ∈ V_cyl :=
      ⟨abs_lt.mp hz1, abs_stereoY_lt_one_of_ne hXY isNorth⟩
    unfold distortedExtremalKerrPolarMetric4
    change _ = stereoSym2OfPolarData4 isNorth D z
    rw [← pullback_stereoToCylY4_eq isNorth D hz3]
    unfold pullbackSym2_4
    rw [hcyl_eq _ hmem]
  · intro z hz
    exact pullback_stereoTransition4_eq D hz

/-! ### 2. All-16-Component Gaussian-Null Spin-2 Eigenmode Realization (Risk 3) -/

/-- Radial Gaussian-null gauge profile `α_n(y) = 2 c (1 - y²)² P_n''(y) / (n (n - 1) (n + 1) (1 + y²))`. -/
def dekGaugeAlpha (n : ℕ) (c y : ℝ) : ℝ :=
  (2 * c / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1))) *
    ((1 - y ^ 2) ^ 2 * (nhekEigenP2Poly n).eval y / (1 + y ^ 2))

/-- Azimuthal Gaussian-null gauge profile `β_n(y) = 2 c (P_n(y) - y P_n'(y)) / (n (n - 1))`. -/
def dekGaugeBeta (n : ℕ) (c y : ℝ) : ℝ :=
  (2 * c / ((n : ℝ) * ((n : ℝ) - 1))) *
    (legendreP n y - y * (legendrePoly n).derivative.eval y)

/-- Global `C^∞(ℝ⁴)` near-horizon coordinate transformation
`Φ_GN(n, c)(v, r, y, φ) = (v, r + r^{n+1} α_n(y), y, φ + r^n β_n(y))` aligning the order-`n`
distorted extremal Kerr single-multipole jet with boosted Gaussian-null NHEK gauge across all 16
tensor components `(μ, ν) ∈ Fin 4 × Fin 4`. -/
def dekToGaussianNull4 (n : ℕ) (c : ℝ) (x : Vec4) : Vec4 :=
  mkVec4
    (x 0)
    (x 1 + (x 1) ^ (n + 1) * dekGaugeAlpha n c (x 2))
    (x 2)
    (x 3 + (x 1) ^ n * dekGaugeBeta n c (x 2))

lemma contDiff_dekGaugeAlpha (n : ℕ) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dekGaugeAlpha n c) := by
  unfold dekGaugeAlpha
  have hnum : ContDiff ℝ (⊤ : ℕ∞)
      (fun y : ℝ => (1 - y ^ 2) ^ 2 * (nhekEigenP2Poly n).eval y) :=
    ((contDiff_const.sub (contDiff_id.pow 2)).pow 2).mul (contDiff_eval_poly _)
  have hden : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 1 + y ^ 2) :=
    contDiff_const.add (contDiff_id.pow 2)
  exact contDiff_const.mul (hnum.div hden fun y => by positivity)

lemma contDiff_dekGaugeBeta (n : ℕ) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dekGaugeBeta n c) := by
  unfold dekGaugeBeta legendreP
  exact contDiff_const.mul
    ((contDiff_eval_poly _).sub (contDiff_id.mul (contDiff_eval_poly _)))

lemma hasDerivAt_dekGaugeAlpha (n : ℕ) (c y : ℝ) :
    HasDerivAt (dekGaugeAlpha n c)
      ((2 * c / ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) + 1))) *
        ((((1 - y ^ 2) ^ 2 * (nhekEigenP3Poly n).eval y -
            4 * y * (1 - y ^ 2) * (nhekEigenP2Poly n).eval y) * (1 + y ^ 2) -
          2 * y * (1 - y ^ 2) ^ 2 * (nhekEigenP2Poly n).eval y) /
          (1 + y ^ 2) ^ 2)) y := by
  unfold dekGaugeAlpha
  have h1p : 1 + y ^ 2 ≠ 0 := by positivity
  have hp2 : HasDerivAt (fun s : ℝ => (nhekEigenP2Poly n).eval s) ((nhekEigenP3Poly n).eval y) y :=
    (nhekEigenP2Poly n).hasDerivAt y
  have hw : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2) (-4 * y * (1 - y ^ 2)) y := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-2 * y) y :=
      ((hasDerivAt_pow 2 y).const_sub (1 : ℝ)).congr_deriv (by ring)
    exact (h1.pow 2).congr_deriv (by ring)
  have hnum : HasDerivAt (fun s : ℝ => (1 - s ^ 2) ^ 2 * (nhekEigenP2Poly n).eval s)
      ((1 - y ^ 2) ^ 2 * (nhekEigenP3Poly n).eval y -
        4 * y * (1 - y ^ 2) * (nhekEigenP2Poly n).eval y) y :=
    (hw.fun_mul hp2).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * y) y :=
    ((hasDerivAt_pow 2 y).const_add (1 : ℝ)).congr_deriv (by ring)
  exact ((hnum.div hden h1p).const_mul _).congr_deriv (by field_simp [h1p])

lemma hasDerivAt_dekGaugeBeta (n : ℕ) (c y : ℝ) :
    HasDerivAt (dekGaugeBeta n c)
      (-(2 * c * y * (nhekEigenP2Poly n).eval y) / ((n : ℝ) * ((n : ℝ) - 1))) y := by
  unfold dekGaugeBeta legendreP
  have h0 : HasDerivAt (fun s : ℝ => (legendrePoly n).eval s)
      ((legendrePoly n).derivative.eval y) y := (legendrePoly n).hasDerivAt y
  have h1 : HasDerivAt (fun s : ℝ => (legendrePoly n).derivative.eval s)
      ((nhekEigenP2Poly n).eval y) y := ((legendrePoly n).derivative).hasDerivAt y
  have hsub := h0.sub ((hasDerivAt_id y).fun_mul h1)
  exact (hsub.const_mul (2 * c / ((n : ℝ) * ((n : ℝ) - 1)))).congr_deriv (by dsimp [id]; ring)

lemma contDiff_dekToGaussianNull4 (n : ℕ) (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (dekToGaussianNull4 n c) := by
  have heq : dekToGaussianNull4 n c = fun x : Vec4 =>
      (x 0) • basisVec4 0 +
      (x 1 + (x 1) ^ (n + 1) * dekGaugeAlpha n c (x 2)) • basisVec4 1 +
      (x 2) • basisVec4 2 +
      (x 3 + (x 1) ^ n * dekGaugeBeta n c (x 2)) • basisVec4 3 := by
    ext x i; rw [dekToGaussianNull4, mkVec4_eq_sum_basisVec4]
  rw [heq]
  have hc0 := contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 0
  have hc1 := contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 1
  have hc2 := contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 2
  have hc3 := contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) 3
  have ha := (contDiff_dekGaugeAlpha n c).comp hc2
  have hb := (contDiff_dekGaugeBeta n c).comp hc2
  exact ((((hc0.smul contDiff_const).add
    ((hc1.add ((hc1.pow (n + 1)).mul ha)).smul contDiff_const)).add
    (hc2.smul contDiff_const)).add
    ((hc3.add ((hc1.pow n).mul hb)).smul contDiff_const))

lemma dekToGaussianNull4_at_horizon {n : ℕ} (hn : 1 ≤ n) (c : ℝ) {x : Vec4} (hx : x 1 = 0) :
    dekToGaussianNull4 n c x = x := by
  have hn0 : n ≠ 0 := by omega
  ext i
  fin_cases i <;> simp [dekToGaussianNull4, hx, zero_pow hn0]

lemma jacobianMat4_dekToGaussianNull4 {n : ℕ} (_hn : 1 ≤ n) (c : ℝ) (x : Vec4) :
    jacobianMat4 (dekToGaussianNull4 n c) x =
      !![1, 0, 0, 0;
         0, 1 + ((n : ℝ) + 1) * (x 1) ^ n * dekGaugeAlpha n c (x 2),
            (x 1) ^ (n + 1) * deriv (dekGaugeAlpha n c) (x 2), 0;
         0, 0, 1, 0;
         0, (n : ℝ) * (x 1) ^ (n - 1) * dekGaugeBeta n c (x 2),
            (x 1) ^ n * deriv (dekGaugeBeta n c) (x 2), 1] := by
  have ha_cd := contDiff_dekGaugeAlpha n c
  have hb_cd := contDiff_dekGaugeBeta n c
  have ha_diff : DifferentiableAt ℝ (fun w : Vec4 => dekGaugeAlpha n c (w 2)) x := by
    change DifferentiableAt ℝ ((dekGaugeAlpha n c) ∘ fun w : Vec4 => w 2) x
    exact DifferentiableAt.comp x (ha_cd.differentiable (by simp) (x 2)) (differentiableAt_coord4 2 x)
  have hb_diff : DifferentiableAt ℝ (fun w : Vec4 => dekGaugeBeta n c (w 2)) x := by
    change DifferentiableAt ℝ ((dekGaugeBeta n c) ∘ fun w : Vec4 => w 2) x
    exact DifferentiableAt.comp x (hb_cd.differentiable (by simp) (x 2)) (differentiableAt_coord4 2 x)
  have hd1 : DifferentiableAt ℝ
      (fun w : Vec4 => w 1 + (w 1) ^ (n + 1) * dekGaugeAlpha n c (w 2)) x :=
    (differentiableAt_coord4 1 x).add (((differentiableAt_coord4 1 x).pow (n + 1)).mul ha_diff)
  have hd3_mul : DifferentiableAt ℝ (fun w : Vec4 => (w 1) ^ n * dekGaugeBeta n c (w 2)) x :=
    ((differentiableAt_coord4 1 x).pow n).mul hb_diff
  have hd3 : DifferentiableAt ℝ
      (fun w : Vec4 => w 3 + (w 1) ^ n * dekGaugeBeta n c (w 2)) x :=
    (differentiableAt_coord4 3 x).add hd3_mul
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [jacobianMat4, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      dekToGaussianNull4, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
  · exact pderiv4_coord 0 0 x
  · exact pderiv4_coord 1 0 x
  · exact pderiv4_coord 2 0 x
  · exact pderiv4_coord 3 0 x
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd1 ?_
    have hsh : (fun t : ℝ => (x + t • basisVec4 1) 1 +
        ((x + t • basisVec4 1) 1) ^ (n + 1) * dekGaugeAlpha n c ((x + t • basisVec4 1) 2)) =
        fun t : ℝ => (x 1 + t) + (x 1 + t) ^ (n + 1) * dekGaugeAlpha n c (x 2) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have hl : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    exact (hl.add ((hl.pow (n + 1)).mul_const (dekGaugeAlpha n c (x 2)))).congr_deriv
      (by push_cast; simp)
  · refine pderiv4_eq_of_hasDerivAt hd1 ?_
    have hsh : (fun t : ℝ => (x + t • basisVec4 2) 1 +
        ((x + t • basisVec4 2) 1) ^ (n + 1) * dekGaugeAlpha n c ((x + t • basisVec4 2) 2)) =
        fun t : ℝ => x 1 + (x 1) ^ (n + 1) * dekGaugeAlpha n c (x 2 + t) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have ha0 : HasDerivAt (dekGaugeAlpha n c) (deriv (dekGaugeAlpha n c) (x 2)) (x 2 + 0) := by
      rw [add_zero]; exact (ha_cd.differentiable (by simp) (x 2)).hasDerivAt
    have hc : HasDerivAt (fun t : ℝ => dekGaugeAlpha n c (x 2 + t))
        (deriv (dekGaugeAlpha n c) (x 2)) 0 :=
      (ha0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 2))).congr_deriv (by ring)
    exact ((hc.const_mul ((x 1) ^ (n + 1))).const_add (x 1)).congr_deriv (by ring)
  · exact pderiv4_eq_zero_of_indep hd1 fun t => by simp [basisVec4_apply]
  · exact pderiv4_coord 0 2 x
  · exact pderiv4_coord 1 2 x
  · exact pderiv4_coord 2 2 x
  · exact pderiv4_coord 3 2 x
  · exact pderiv4_eq_zero_of_indep hd3 fun t => by simp [basisVec4_apply]
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ => (x + t • basisVec4 1) 3 +
        ((x + t • basisVec4 1) 1) ^ n * dekGaugeBeta n c ((x + t • basisVec4 1) 2)) =
        fun t : ℝ => x 3 + (x 1 + t) ^ n * dekGaugeBeta n c (x 2) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have hl : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x 1)
    exact (((hl.pow n).mul_const (dekGaugeBeta n c (x 2))).const_add (x 3)).congr_deriv
      (by simp)
  · refine pderiv4_eq_of_hasDerivAt hd3 ?_
    have hsh : (fun t : ℝ => (x + t • basisVec4 2) 3 +
        ((x + t • basisVec4 2) 1) ^ n * dekGaugeBeta n c ((x + t • basisVec4 2) 2)) =
        fun t : ℝ => x 3 + (x 1) ^ n * dekGaugeBeta n c (x 2 + t) := by
      ext t; simp [basisVec4_apply]
    rw [hsh]
    have hb0 : HasDerivAt (dekGaugeBeta n c) (deriv (dekGaugeBeta n c) (x 2)) (x 2 + 0) := by
      rw [add_zero]; exact (hb_cd.differentiable (by simp) (x 2)).hasDerivAt
    have hc : HasDerivAt (fun t : ℝ => dekGaugeBeta n c (x 2 + t))
        (deriv (dekGaugeBeta n c) (x 2)) 0 :=
      (hb0.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (x 2))).congr_deriv (by ring)
    exact ((hc.const_mul ((x 1) ^ n)).const_add (x 3)).congr_deriv (by ring)
  · rw [pderiv4_add (differentiableAt_coord4 3 x) hd3_mul 3, pderiv4_coord 3 3 x,
      pderiv4_eq_zero_of_indep hd3_mul (fun t => by simp [basisVec4_apply])]
    simp

lemma det_jacobianMat4_dekToGaussianNull4 {n : ℕ} (hn : 1 ≤ n) (c : ℝ) (x : Vec4) :
    (jacobianMat4 (dekToGaussianNull4 n c) x).det =
      1 + ((n : ℝ) + 1) * (x 1) ^ n * dekGaugeAlpha n c (x 2) := by
  rw [jacobianMat4_dekToGaussianNull4 hn c x, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Fin.succAbove, Matrix.det_fin_three]

lemma jacobianMat4_dekToGaussianNull4_at_horizon {n : ℕ} (hn : 2 ≤ n) (c : ℝ)
    {x : Vec4} (hx : x 1 = 0) :
    jacobianMat4 (dekToGaussianNull4 n c) x = 1 := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n - 1 ≠ 0 := by omega
  rw [jacobianMat4_dekToGaussianNull4 (by omega) c x, hx]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zero_pow hn0, zero_pow hn1]

/-! #### 2.1 Unpulled single-multipole limit matrix `dekSingleUnpulledLim` across all 16 entries -/

/-- Exact boost-homogeneous (`r^{n + w(μ) + w(ν)}`) limit matrix of the unpulled single-multipole
metric difference `distortedExtremalKerrMetric4 a₀ n q_single - extremalKerrMetric4 a₀`. -/
def dekSingleUnpulledLim (a₀ y u₀ p₀ s₀ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let m00 := 2 * a₀ ^ 2 * (-2 * p₀ * y ^ 5 + 4 * p₀ * y ^ 3 - 10 * p₀ * y -
    2 * s₀ * y ^ 4 + 12 * s₀ * y ^ 2 - 2 * s₀ +
    u₀ * y ^ 6 + 7 * u₀ * y ^ 4 + 3 * u₀ * y ^ 2 - 3 * u₀) / (y ^ 2 + 1) ^ 2
  let m01 := -2 * a₀ ^ 2 * (-2 * p₀ * y ^ 3 - 2 * p₀ * y - 2 * s₀ * y ^ 2 + 2 * s₀ +
    u₀ * y ^ 4 + 6 * u₀ * y ^ 2 - 3 * u₀) / (y ^ 2 + 1)
  let m03 := 8 * a₀ ^ 2 * (2 * p₀ * y ^ 3 - 2 * p₀ * y + 3 * s₀ * y ^ 2 - s₀) / (y ^ 2 + 1) ^ 2
  let m13 := -8 * a₀ ^ 2 * (s₀ + u₀ * y ^ 2 - u₀) / (y ^ 2 + 1)
  let m22 := 2 * a₀ ^ 2 * (-2 * p₀ * y - 2 * s₀ + u₀ * y ^ 2 + u₀) / (y ^ 2 - 1)
  let m33 := -8 * a₀ ^ 2 * (y ^ 2 - 1) * (-2 * p₀ * y - 2 * s₀ + u₀ * y ^ 2 + u₀) / (y ^ 2 + 1) ^ 2
  !![m00, m01, 0,   m03;
     m01, 0,   0,   m13;
     0,   0,   m22, 0;
     m03, m13, 0,   m33]

/-- Exact boost-homogeneous (`r^{n + w(μ) + w(ν)}`) limit matrix of the pure extremal-Kerr gauge
pullback `pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) - extremalKerrMetric4 a₀`. -/
def dekKerrGaugeLim (a₀ : ℝ) (n : ℕ) (y α dα β dβ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let k00 := -2 * a₀ ^ 2 * α * (y ^ 6 + 7 * y ^ 4 + 3 * y ^ 2 - 3) / (y ^ 2 + 1) ^ 2
  let k01 := a₀ ^ 2 * (((n : ℝ) + 1) * α * (y ^ 2 + 1) ^ 2 - 4 * β * (n : ℝ) * (y ^ 2 - 1)) /
    (y ^ 2 + 1)
  let k02 := a₀ ^ 2 * (dα * (y ^ 2 + 1) ^ 2 - 4 * dβ * (y ^ 2 - 1)) / (y ^ 2 + 1)
  let k03 := -4 * a₀ ^ 2 * α * (y ^ 4 - 1) / (y ^ 2 + 1) ^ 2
  let k13 := -4 * a₀ ^ 2 * (y ^ 2 - 1) * β * (n : ℝ) / (y ^ 2 + 1)
  let k23 := -4 * a₀ ^ 2 * dβ * (y ^ 2 - 1) / (y ^ 2 + 1)
  !![k00, k01, k02, k03;
     k01, 0,   0,   k13;
     k02, 0,   0,   k23;
     k03, k13, k23, 0]

set_option maxHeartbeats 800000 in
lemma tendsto_dekSingleUnpulled {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (c v y φ : ℝ) (hy : |y| < 1) :
    let q_single : ℕ → ℝ := fun m => if m = n then c else 0
    let u₀ := c * legendreP n y
    let p₀ := c * legendreP (n - 1) y
    let s₀ := c * (y * legendreP (n - 1) y - legendreP (n - 2) y)
    ∀ μ ν : Fin 4,
      Tendsto
        (fun r =>
          (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
            extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν /
            nhekRadialPow n (nhekWeight μ + nhekWeight ν) r)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ μ ν)) := by
  dsimp only
  set q_single : ℕ → ℝ := fun m => if m = n then c else 0
  set u₀ := c * legendreP n y
  set p₀ := c * legendreP (n - 1) y
  set s₀ := c * (y * legendreP (n - 1) y - legendreP (n - 2) y)
  have hlt := abs_lt.mp hy
  have h1my2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hy2m1 : y ^ 2 - 1 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hy2p1 : y ^ 2 + 1 ≠ 0 := by positivity
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
  have hn0 : n ≠ 0 := by omega
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have hr0_pow : (0 : ℝ) ^ n = 0 := zero_pow hn0
  let v₀ : ℝ := ((n : ℝ) / 2) * c ^ 2 * ((legendreP n y) ^ 2 - (legendreP (n - 1) y) ^ 2)
  let du : ℝ → ℝ := fun r => 2 * u₀ * expSlope (2 * u₀ * r ^ n)
  let dv : ℝ → ℝ := fun r => 2 * v₀ * r ^ n * expSlope (2 * v₀ * r ^ (2 * n))
  let dp2 : ℝ → ℝ := fun r => 2 * p₀ * expSlope (2 * p₀ * r ^ n)
  let dpm2 : ℝ → ℝ := fun r => -2 * p₀ * expSlope (-2 * p₀ * r ^ n)
  let dp4 : ℝ → ℝ := fun r => 4 * p₀ * expSlope (4 * p₀ * r ^ n)
  let dpm4 : ℝ → ℝ := fun r => -4 * p₀ * expSlope (-4 * p₀ * r ^ n)
  have hexp_eq : ∀ r : ℝ,
      Real.exp (2 * weylPotentialU n q_single r y) = 1 + r ^ n * du r ∧
      Real.exp (2 * weylPotentialV n q_single r y) = 1 + r ^ n * dv r ∧
      Real.exp (2 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dp2 r ∧
      Real.exp (-2 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dpm2 r ∧
      Real.exp (4 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dp4 r ∧
      Real.exp (-4 * weylPotentialPhi n q_single r y) = 1 + r ^ n * dpm4 r := by
    intro r
    have hpot := weylPotentials_single_multipole hn c r y
    have hpotU : weylPotentialU n q_single r y = r ^ n * u₀ := hpot.1
    have hpotP : weylPotentialPhi n q_single r y = r ^ n * p₀ := hpot.2.1
    have hpotV : 2 * weylPotentialV n q_single r y = 2 * v₀ * r ^ (2 * n) := by
      rw [hpot.2.2.2]; dsimp [v₀]
      have hpow2 : r ^ (2 * n) = r ^ n * r ^ n := by rw [two_mul, pow_add]
      rw [hpow2]; field_simp [hn_ne]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpotU]; dsimp [du]
      have hm := mul_expSlope (2 * u₀ * r ^ n)
      have ha : 2 * (r ^ n * u₀) = 2 * u₀ * r ^ n := by ring
      rw [ha]; linear_combination -hm
    · rw [hpotV]; dsimp [dv]
      have hm := mul_expSlope (2 * v₀ * r ^ (2 * n))
      have hpow2 : r ^ (2 * n) = r ^ n * r ^ n := by rw [two_mul, pow_add]
      rw [hpow2] at hm ⊢; linear_combination -hm
    · rw [hpotP]; dsimp [dp2]
      have hm := mul_expSlope (2 * p₀ * r ^ n)
      have ha : 2 * (r ^ n * p₀) = 2 * p₀ * r ^ n := by ring
      rw [ha]; linear_combination -hm
    · rw [hpotP]; dsimp [dpm2]
      have hm := mul_expSlope (-2 * p₀ * r ^ n)
      have ha : -2 * (r ^ n * p₀) = -2 * p₀ * r ^ n := by ring
      rw [ha]; linear_combination -hm
    · rw [hpotP]; dsimp [dp4]
      have hm := mul_expSlope (4 * p₀ * r ^ n)
      have ha : 4 * (r ^ n * p₀) = 4 * p₀ * r ^ n := by ring
      rw [ha]; linear_combination -hm
    · rw [hpotP]; dsimp [dpm4]
      have hm := mul_expSlope (-4 * p₀ * r ^ n)
      have ha : -4 * (r ^ n * p₀) = -4 * p₀ * r ^ n := by ring
      rw [ha]; linear_combination -hm
  let AK : ℝ → ℝ := fun r => -a₀ ^ 2 * (1 - y ^ 2) + r ^ 2
  let BK : ℝ → ℝ := fun r => a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
  let CtK : ℝ → ℝ := fun r => a₀ * (a₀ * (1 - y ^ 2) + r)
  let DtK : ℝ → ℝ := fun r => -a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) - (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1)
  let dC_n : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (dp2 r + dpm2 r)
  let dS_n : ℝ → ℝ := fun r => (1 / 2 : ℝ) * a₀ * (dp2 r - dpm2 r)
  let dA_n : ℝ → ℝ := fun r =>
    4 * a₀ * r * s₀ + 4 * a₀ ^ 2 * r ^ n * s₀ ^ 2 -
      (1 - y ^ 2) * (2 * a₀ * dC_n r + r ^ n * (dC_n r) ^ 2)
  let dB_n : ℝ → ℝ := fun r =>
    4 * a₀ * (a₀ + r) * s₀ + 4 * a₀ ^ 2 * r ^ n * s₀ ^ 2 +
      2 * a₀ * y * (y * dC_n r + dS_n r) + r ^ n * (y * dC_n r + dS_n r) ^ 2
  let dCt_n : ℝ → ℝ := fun r =>
    a₀ * (1 - y ^ 2) * dC_n r + r * (dC_n r + y * dS_n r) +
      2 * a₀ * s₀ * (a₀ + r ^ n * (dC_n r + y * dS_n r))
  let dDt_n : ℝ → ℝ := fun r =>
    -(1 / 4 : ℝ) * a₀ ^ 2 * ((1 + y) ^ 4 * dp4 r + (1 - y) ^ 4 * dpm4 r) +
      (1 - y ^ 2) * (4 * a₀ * (2 * a₀ + r) * s₀ + 4 * a₀ ^ 2 * r ^ n * s₀ ^ 2)
  let dDen_n : ℝ → ℝ := fun r => dB_n r + du r * (BK r + r ^ n * dB_n r)
  let dEU_sq : ℝ → ℝ := fun r => 2 * du r + r ^ n * (du r) ^ 2
  have hABCD_single : ∀ r : ℝ,
      weylErnstA a₀ n q_single r y = AK r + r ^ n * dA_n r ∧
      distortedExtremalKerrB a₀ n q_single r y = BK r + r ^ n * dB_n r ∧
      weylErnstCt a₀ n q_single r y = CtK r + r ^ n * dCt_n r ∧
      weylErnstDt a₀ n q_single r y = DtK r + r ^ n * dDt_n r := by
    intro r
    have hpot := weylPotentials_single_multipole hn c r y
    have hsig : weylPotentialSigma n q_single r y = r ^ n * s₀ := hpot.2.2.1
    have he := hexp_eq r
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold weylErnstA weylErnstX weylErnstC
      rw [hsig, he.2.2.1, he.2.2.2.1]; dsimp [AK, dA_n, dC_n]; ring
    · rw [distortedExtremalKerrB_eq_Bh]
      unfold weylErnstX weylErnstC weylErnstS
      rw [hsig, he.2.2.1, he.2.2.2.1]; dsimp [BK, dB_n, dC_n, dS_n]; ring
    · unfold weylErnstCt weylErnstX weylErnstC weylErnstS
      rw [hsig, he.2.2.1, he.2.2.2.1]; dsimp [CtK, dCt_n, dC_n, dS_n]; ring
    · unfold weylErnstDt weylErnstX
      rw [hsig, he.2.2.2.2.1, he.2.2.2.2.2]; dsimp [DtK, dDt_n]; ring
  have hABCD_kerr : ∀ r : ℝ,
      weylPotentialU 2 (fun _ => 0) r y = 0 ∧
      weylPotentialV 2 (fun _ => 0) r y = 0 ∧
      weylErnstA a₀ 2 (fun _ => 0) r y = AK r ∧
      distortedExtremalKerrB a₀ 2 (fun _ => 0) r y = BK r ∧
      weylErnstCt a₀ 2 (fun _ => 0) r y = CtK r ∧
      weylErnstDt a₀ 2 (fun _ => 0) r y = DtK r := by
    intro r
    have hu0 : weylPotentialU 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialU_eq_r_sq_mul]; simp
    have hp0 : weylPotentialPhi 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialPhi_eq_r_sq_mul]; simp
    have hs0 : weylPotentialSigma 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialSigma_eq_r_sq_mul]; simp
    have hv0 : weylPotentialV 2 (fun _ => 0) r y = 0 := by
      rw [weylPotentialV_eq_r_pow4_mul]; simp
    refine ⟨hu0, hv0, ?_, ?_, ?_, ?_⟩
    · unfold weylErnstA weylErnstX weylErnstC; rw [hp0, hs0]; simp; dsimp [AK]; ring
    · rw [distortedExtremalKerrB_eq_Bh]; unfold weylErnstX weylErnstC weylErnstS
      rw [hp0, hs0]; simp; dsimp [BK]; ring
    · unfold weylErnstCt weylErnstX weylErnstC weylErnstS; rw [hp0, hs0]; simp; dsimp [CtK]; ring
    · unfold weylErnstDt weylErnstX; rw [hp0, hs0]; simp; dsimp [DtK]; ring
  have hdu0 : du 0 = 2 * u₀ := by simp [du, hr0_pow]
  have hdv0 : dv 0 = 0 := by simp [dv, hr0_pow]
  have hdp2_0 : dp2 0 = 2 * p₀ := by simp [dp2, hr0_pow]
  have hdpm2_0 : dpm2 0 = -2 * p₀ := by simp [dpm2, hr0_pow]
  have hdp4_0 : dp4 0 = 4 * p₀ := by simp [dp4, hr0_pow]
  have hdpm4_0 : dpm4 0 = -4 * p₀ := by simp [dpm4, hr0_pow]
  have hBK0 : BK 0 = a₀ ^ 2 * (y ^ 2 + 1) := by dsimp [BK]; ring
  have hBK0_ne : BK 0 ≠ 0 := by rw [hBK0]; exact mul_ne_zero ha2 hy2p1
  let Den2 : ℝ → ℝ := fun r => (1 + r ^ n * du r) * (BK r + r ^ n * dB_n r) * BK r
  let Den1 : ℝ → ℝ := fun r => (1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)
  have hDen2_cont : Continuous Den2 := by dsimp [Den2, du, BK, dB_n, dC_n, dS_n, dp2, dpm2]; fun_prop
  have hDen1_cont : Continuous Den1 := by dsimp [Den1, du, BK, dB_n, dC_n, dS_n, dp2, dpm2]; fun_prop
  have hDen2_0 : Den2 0 = a₀ ^ 4 * (y ^ 2 + 1) ^ 2 := by
    dsimp [Den2]; rw [hr0_pow, hBK0]; ring
  have hDen1_0 : Den1 0 = a₀ ^ 2 * (y ^ 2 + 1) := by
    dsimp [Den1]; rw [hr0_pow, hBK0]; ring
  have hDen2_ne0 : Den2 0 ≠ 0 := by rw [hDen2_0]; exact mul_ne_zero (pow_ne_zero 4 ha_ne) (pow_ne_zero 2 hy2p1)
  have hDen1_ne0 : Den1 0 ≠ 0 := by rw [hDen1_0]; exact mul_ne_zero ha2 hy2p1
  have hBs_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), BK r + r ^ n * dB_n r ≠ 0 := by
    have hc : ContinuousAt (fun r => BK r + r ^ n * dB_n r) 0 :=
      (by dsimp [BK, dB_n, dC_n, dS_n, dp2, dpm2]; fun_prop : Continuous _).continuousAt
    have h0 : BK 0 + (0 : ℝ) ^ n * dB_n 0 ≠ 0 := by simpa [hr0_pow] using hBK0_ne
    exact nhdsWithin_le_nhds (hc.eventually_ne h0)
  have hBK_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), BK r ≠ 0 :=
    nhdsWithin_le_nhds ((by dsimp [BK]; fun_prop : Continuous BK).continuousAt.eventually_ne hBK0_ne)
  -- (0, 0) limit:
  let Q00 : ℝ → ℝ := fun r => a₀ ^ 2 * (dDt_n r * BK r - DtK r * dDen_n r)
  have hQ00_cont : Continuous Q00 := by
    dsimp [Q00, dDt_n, BK, DtK, dDen_n, dB_n, dC_n, dS_n, du, dp2, dpm2, dp4, dpm4]; fun_prop
  have hlim00 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 0 / nhekRadialPow n 2 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 0)) := by
    have hq : Tendsto (fun r => Q00 r / Den2 r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q00 0 / Den2 0)) :=
      ((hQ00_cont.continuousAt.div hDen2_cont.continuousAt hDen2_ne0).tendsto).mono_left nhdsWithin_le_nhds
    have hv00 : Q00 0 / Den2 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 0 := by
      rw [hDen2_0]
      dsimp [Q00, dDt_n, BK, DtK, dDen_n, dB_n, dC_n, dS_n, dekSingleUnpulledLim]
      rw [hr0_pow, hdu0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv00] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBs_ev, hBK_ev] with r hr_mem hBs hBK
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    change Q00 r / Den2 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 0 0 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 0 0) /
        nhekRadialPow n 2 r
    rw [he1, he0, (hABCD_kerr r).1, (hABCD_kerr r).2.2.2.1, (hABCD_kerr r).2.2.2.2.2,
      (hexp_eq r).1, (hABCD_single r).2.1, (hABCD_single r).2.2.2, nhekRadialPow_two, pow_add]
    simp only [mul_zero, Real.exp_zero, one_mul]
    have hnum : a₀ ^ 2 * r ^ 2 * (DtK r + r ^ n * dDt_n r) * BK r -
        ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)) * (a₀ ^ 2 * r ^ 2 * DtK r) =
        r ^ n * r ^ 2 * Q00 r := by dsimp [Q00, dDen_n]; ring
    rw [div_sub_div _ _ (mul_ne_zero heu hBs) hBK, hnum]
    dsimp [Den2]
    field_simp [heu, hBs, hBK, hrn, hr2]
  -- (0, 1) limit:
  let dNum01_n : ℝ → ℝ := fun r =>
    a₀ * (2 * (2 * a₀ + r) * (du r * CtK r + (1 + r ^ n * du r) * dCt_n r) - a₀ * dDt_n r)
  let Q01 : ℝ → ℝ := fun r =>
    dNum01_n r * BK r - a₀ * (2 * (2 * a₀ + r) * CtK r - a₀ * DtK r) * dDen_n r
  have hQ01_cont : Continuous Q01 := by
    dsimp [Q01, dNum01_n, CtK, DtK, BK, dCt_n, dDt_n, dDen_n, dB_n, dC_n, dS_n, du, dp2, dpm2, dp4, dpm4]
    fun_prop
  have hlim01 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 1 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 1)) := by
    have hq : Tendsto (fun r => Q01 r / Den2 r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q01 0 / Den2 0)) :=
      ((hQ01_cont.continuousAt.div hDen2_cont.continuousAt hDen2_ne0).tendsto).mono_left nhdsWithin_le_nhds
    have hv01 : Q01 0 / Den2 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 1 := by
      rw [hDen2_0]
      dsimp [Q01, dNum01_n, CtK, DtK, BK, dCt_n, dDt_n, dDen_n, dB_n, dC_n, dS_n, dekSingleUnpulledLim]
      rw [hr0_pow, hdu0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv01] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBs_ev, hBK_ev] with r hr_mem hBs hBK
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    change Q01 r / Den2 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 0 1 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 0 1) /
        nhekRadialPow n 0 r
    rw [he1, he0, (hABCD_kerr r).1, (hABCD_kerr r).2.2.2.1, (hABCD_kerr r).2.2.2.2.1,
      (hABCD_kerr r).2.2.2.2.2, (hexp_eq r).1, (hABCD_single r).2.1,
      (hABCD_single r).2.2.1, (hABCD_single r).2.2.2, nhekRadialPow_zero]
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
    have hnum : a₀ * (2 * (2 * a₀ + r) * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r) -
          a₀ * (DtK r + r ^ n * dDt_n r)) * BK r -
        ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)) *
          (a₀ * (2 * (2 * a₀ + r) * CtK r - a₀ * DtK r)) =
        r ^ n * Q01 r := by dsimp [Q01, dNum01_n, dDen_n]; ring
    rw [div_sub_div _ _ (mul_ne_zero heu hBs) hBK, hnum]
    dsimp [Den2]
    field_simp [heu, hBs, hBK, hrn]
  -- (0, 3) limit:
  let dNum03_n : ℝ → ℝ := fun r =>
    a₀ * (4 * a₀ * (du r * CtK r + (1 + r ^ n * du r) * dCt_n r) + r * dDt_n r)
  let Q03 : ℝ → ℝ := fun r =>
    dNum03_n r * BK r - a₀ * (4 * a₀ * CtK r + r * DtK r) * dDen_n r
  have hQ03_cont : Continuous Q03 := by
    dsimp [Q03, dNum03_n, CtK, DtK, BK, dCt_n, dDt_n, dDen_n, dB_n, dC_n, dS_n, du, dp2, dpm2, dp4, dpm4]
    fun_prop
  have hlim03 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 3 / nhekRadialPow n 1 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 3)) := by
    have hq : Tendsto (fun r => Q03 r / Den2 r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q03 0 / Den2 0)) :=
      ((hQ03_cont.continuousAt.div hDen2_cont.continuousAt hDen2_ne0).tendsto).mono_left nhdsWithin_le_nhds
    have hv03 : Q03 0 / Den2 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 0 3 := by
      rw [hDen2_0]
      dsimp [Q03, dNum03_n, CtK, DtK, BK, dCt_n, dDt_n, dDen_n, dB_n, dC_n, dS_n, dekSingleUnpulledLim]
      rw [hr0_pow, hdu0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv03] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBs_ev, hBK_ev] with r hr_mem hBs hBK
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    change Q03 r / Den2 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 0 3 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 0 3) /
        nhekRadialPow n 1 r
    rw [he1, he0, (hABCD_kerr r).1, (hABCD_kerr r).2.2.2.1, (hABCD_kerr r).2.2.2.2.1,
      (hABCD_kerr r).2.2.2.2.2, (hexp_eq r).1, (hABCD_single r).2.1,
      (hABCD_single r).2.2.1, (hABCD_single r).2.2.2, nhekRadialPow_one, pow_succ]
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
    have hnum : a₀ * r * (4 * a₀ * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r) +
          r * (DtK r + r ^ n * dDt_n r)) * BK r -
        ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)) *
          (a₀ * r * (4 * a₀ * CtK r + r * DtK r)) =
        (r ^ n * r) * Q03 r := by dsimp [Q03, dNum03_n, dDen_n]; ring
    rw [div_sub_div _ _ (mul_ne_zero heu hBs) hBK, hnum]
    dsimp [Den2]
    field_simp [heu, hBs, hBK, hrn, hr]
  -- (1, 3) limit:
  let dNum13_n : ℝ → ℝ := fun r =>
    -a₀ * r * dDt_n r -
      2 * a₀ * (2 * a₀ + r) * (dEU_sq r * AK r + (1 + r ^ n * dEU_sq r) * dA_n r) +
      2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * (du r * CtK r + (1 + r ^ n * du r) * dCt_n r)
  let Q13 : ℝ → ℝ := fun r => dNum13_n r - r * a₀ * (y ^ 2 - 1) * dDen_n r
  have hQ13_cont : Continuous Q13 := by
    dsimp [Q13, dNum13_n, dEU_sq, AK, BK, CtK, dA_n, dB_n, dCt_n, dDt_n, dDen_n, dC_n, dS_n, du, dp2, dpm2, dp4, dpm4]
    fun_prop
  have hlim13 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 3 / nhekRadialPow n (-1) r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 1 3)) := by
    have hq : Tendsto (fun r => Q13 r / Den1 r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q13 0 / Den1 0)) :=
      ((hQ13_cont.continuousAt.div hDen1_cont.continuousAt hDen1_ne0).tendsto).mono_left nhdsWithin_le_nhds
    have hv13 : Q13 0 / Den1 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 1 3 := by
      rw [hDen1_0]
      dsimp [Q13, dNum13_n, dEU_sq, AK, BK, CtK, dA_n, dB_n, dCt_n, dDt_n, dDen_n, dC_n, dS_n, dekSingleUnpulledLim]
      rw [hr0_pow, hdu0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv13] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBs_ev, hBK_ev] with r hr_mem hBs hBK
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.2.2.2.2.1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).2.2.2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    have hk13 : extremalKerrMetric4 a₀ (mkVec4 v r y φ) 1 3 = a₀ * (y ^ 2 - 1) := by
      change distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 1 3 = a₀ * (y ^ 2 - 1)
      apply mul_left_cancel₀ hr
      rw [he0, (hABCD_kerr r).1, (hABCD_kerr r).2.2.1, (hABCD_kerr r).2.2.2.1,
        (hABCD_kerr r).2.2.2.2.1, (hABCD_kerr r).2.2.2.2.2]
      simp only [mul_zero, Real.exp_zero, one_pow, one_mul]
      field_simp [hBK]; dsimp [AK, BK, CtK, DtK]; ring
    change Q13 r / Den1 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 1 3 -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ) 1 3) / nhekRadialPow n (-1) r
    rw [hk13]
    rw [(hexp_eq r).1, (hABCD_single r).1, (hABCD_single r).2.1,
      (hABCD_single r).2.2.1, (hABCD_single r).2.2.2] at he1
    have hnum13 : (-a₀ * r * (DtK r + r ^ n * dDt_n r) -
          2 * a₀ * (2 * a₀ + r) * (1 + r ^ n * du r) ^ 2 * (AK r + r ^ n * dA_n r) +
          2 * (-2 * a₀ ^ 2 + 2 * a₀ * r + r ^ 2) * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r)) =
        r * a₀ * (y ^ 2 - 1) * ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)) + r ^ n * Q13 r := by
      dsimp [Q13, dNum13_n, dEU_sq, dDen_n, AK, BK, CtK, DtK]; ring
    rw [hnum13] at he1
    have hG13 : distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 1 3 =
        a₀ * (y ^ 2 - 1) + r ^ n * Q13 r / (r * Den1 r) := by
      apply mul_left_cancel₀ hr
      rw [he1]; dsimp [Den1]; field_simp [hr, heu, hBs]
    rw [hG13]
    unfold nhekRadialPow
    rw [zpow_neg_one]
    have hden1_ne : Den1 r ≠ 0 := mul_ne_zero heu hBs
    field_simp [hden1_ne, hr, hrn]; ring
  -- (1, 1) limit:
  let dNum11_n : ℝ → ℝ := fun r =>
    a₀ ^ 2 * dDt_n r + (2 * BK r * dB_n r + r ^ n * (dB_n r) ^ 2) * (1 + r ^ n * dv r) +
      (BK r) ^ 2 * dv r -
      (2 * a₀ + r) ^ 2 * (dEU_sq r * AK r + (1 + r ^ n * dEU_sq r) * dA_n r) -
      4 * a₀ * (2 * a₀ + r) * (du r * CtK r + (1 + r ^ n * du r) * dCt_n r)
  have hdNum11_cont : Continuous dNum11_n := by
    dsimp [dNum11_n, dEU_sq, AK, BK, CtK, dA_n, dB_n, dCt_n, dDt_n, dC_n, dS_n, du, dv, dp2, dpm2, dp4, dpm4]
    fun_prop
  have hlim11 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 1 / nhekRadialPow n (-2) r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 1 1)) := by
    have hq : Tendsto (fun r => dNum11_n r / Den1 r) (𝓝[≠] (0 : ℝ)) (𝓝 (dNum11_n 0 / Den1 0)) :=
      ((hdNum11_cont.continuousAt.div hDen1_cont.continuousAt hDen1_ne0).tendsto).mono_left nhdsWithin_le_nhds
    have hv11 : dNum11_n 0 / Den1 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 1 1 := by
      have h0 : dNum11_n 0 = 0 := by
        dsimp [dNum11_n, dEU_sq, AK, BK, CtK, dA_n, dB_n, dCt_n, dDt_n, dC_n, dS_n]
        rw [hr0_pow, hdu0, hdv0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]; ring
      rw [h0, zero_div]; rfl
    rw [hv11] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBs_ev, hBK_ev] with r hr_mem hBs hBK
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.2.2.2.2.2.2.1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).2.2.2.2.2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    have hk11 : extremalKerrMetric4 a₀ (mkVec4 v r y φ) 1 1 = 0 := by
      change distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 1 1 = 0
      apply mul_left_cancel₀ hr2
      rw [he0, (hABCD_kerr r).1, (hABCD_kerr r).2.1, (hABCD_kerr r).2.2.1,
        (hABCD_kerr r).2.2.2.1, (hABCD_kerr r).2.2.2.2.1, (hABCD_kerr r).2.2.2.2.2]
      simp only [mul_zero, Real.exp_zero, one_pow, mul_one, one_mul]
      dsimp [AK, BK, CtK, DtK]; field_simp [hBK]; ring
    change dNum11_n r / Den1 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 1 1 -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ) 1 1) / nhekRadialPow n (-2) r
    rw [hk11, sub_zero]
    rw [(hexp_eq r).1, (hexp_eq r).2.1, (hABCD_single r).1, (hABCD_single r).2.1,
      (hABCD_single r).2.2.1, (hABCD_single r).2.2.2] at he1
    have hnum11 : a₀ ^ 2 * (DtK r + r ^ n * dDt_n r) +
          (BK r + r ^ n * dB_n r) ^ 2 * (1 + r ^ n * dv r) -
          (2 * a₀ + r) ^ 2 * (1 + r ^ n * du r) ^ 2 * (AK r + r ^ n * dA_n r) -
          4 * a₀ * (2 * a₀ + r) * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r) =
        r ^ n * dNum11_n r := by
      dsimp [dNum11_n, dEU_sq, AK, BK, CtK, DtK]; ring
    rw [hnum11] at he1
    have hG11 : distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 1 1 =
        r ^ n * dNum11_n r / (r ^ 2 * Den1 r) := by
      apply mul_left_cancel₀ hr2
      rw [he1]; dsimp [Den1]; field_simp [hr2, heu, hBs]
    rw [hG11]
    unfold nhekRadialPow
    have hzm2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := zpow_neg r 2
    rw [hzm2]
    have hden1_ne : Den1 r ≠ 0 := mul_ne_zero heu hBs
    field_simp [hden1_ne, hr2, hrn]
  -- (2, 2) and (3, 3) limits via Q22 and Q33:
  let Q22 : ℝ → ℝ := fun r => dB_n r * (1 + r ^ n * dv r) + BK r * (dv r - du r)
  have hQ22_cont : Continuous Q22 := by
    dsimp [Q22, dB_n, BK, dC_n, dS_n, dv, du, dp2, dpm2]; fun_prop
  have hlim22 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 2 2 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 2 2)) := by
    let den22 : ℝ → ℝ := fun r => (1 + r ^ n * du r) * (1 - y ^ 2)
    have hden22_cont : Continuous den22 := by dsimp [den22, du]; fun_prop
    have hden22_0 : den22 0 ≠ 0 := by dsimp [den22]; rw [hr0_pow]; simpa using h1my2
    have hq : Tendsto (fun r => Q22 r / den22 r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q22 0 / den22 0)) :=
      ((hQ22_cont.continuousAt.div hden22_cont.continuousAt hden22_0).tendsto).mono_left nhdsWithin_le_nhds
    have hv22 : Q22 0 / den22 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 2 2 := by
      dsimp [Q22, den22, dB_n, BK, dC_n, dS_n, dekSingleUnpulledLim]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [hr0_pow, hdu0, hdv0, hdp2_0, hdpm2_0]
      field_simp [h1my2, hy2m1]; ring
    rw [hv22] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr_mem
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.2.2.1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    change Q22 r / den22 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 2 2 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 2 2) / nhekRadialPow n 0 r
    rw [he1, he0, (hABCD_kerr r).1, (hABCD_kerr r).2.1, (hABCD_kerr r).2.2.2.1,
      (hexp_eq r).1, (hexp_eq r).2.1, (hABCD_single r).2.1, nhekRadialPow_zero]
    simp only [mul_zero, Real.exp_zero, mul_one, one_mul]
    have hnum : (BK r + r ^ n * dB_n r) * (1 + r ^ n * dv r) - BK r * (1 + r ^ n * du r) =
        r ^ n * Q22 r := by dsimp [Q22]; ring
    rw [div_sub_div _ _ (mul_ne_zero heu h1my2) h1my2]
    dsimp [den22]
    apply sub_eq_zero.mp
    field_simp [heu, h1my2, hrn]
    linear_combination -(1 - y ^ 2) * hnum
  let Num33K : ℝ → ℝ := fun r => r ^ 2 * DtK r - 4 * a₀ ^ 2 * AK r + 8 * a₀ * r * CtK r
  let dNum33_n : ℝ → ℝ := fun r =>
    r ^ 2 * dDt_n r - 4 * a₀ ^ 2 * (dEU_sq r * AK r + (1 + r ^ n * dEU_sq r) * dA_n r) +
      8 * a₀ * r * (du r * CtK r + (1 + r ^ n * du r) * dCt_n r)
  let Q33 : ℝ → ℝ := fun r => dNum33_n r * BK r - Num33K r * dDen_n r
  have hQ33_cont : Continuous Q33 := by
    dsimp [Q33, dNum33_n, dEU_sq, Num33K, dDen_n, AK, BK, CtK, DtK, dA_n, dB_n, dCt_n, dDt_n, dC_n, dS_n, du, dp2, dpm2, dp4, dpm4]
    fun_prop
  have hlim33 : Tendsto
      (fun r => (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 3 3 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 3 3)) := by
    have hq : Tendsto (fun r => Q33 r / Den2 r) (𝓝[≠] (0 : ℝ)) (𝓝 (Q33 0 / Den2 0)) :=
      ((hQ33_cont.continuousAt.div hDen2_cont.continuousAt hDen2_ne0).tendsto).mono_left nhdsWithin_le_nhds
    have hv33 : Q33 0 / Den2 0 = dekSingleUnpulledLim a₀ y u₀ p₀ s₀ 3 3 := by
      rw [hDen2_0]
      dsimp [Q33, dNum33_n, dEU_sq, Num33K, dDen_n, AK, BK, CtK, DtK, dA_n, dB_n, dCt_n, dDt_n,
        dC_n, dS_n, dekSingleUnpulledLim]
      simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [hr0_pow, hdu0, hdp2_0, hdpm2_0, hdp4_0, hdpm4_0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv33] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBs_ev, hBK_ev] with r hr_mem hBs hBK
    have hr : r ≠ 0 := hr_mem
    have heu : 1 + r ^ n * du r ≠ 0 := by rw [← (hexp_eq r).1]; exact Real.exp_ne_zero _
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have he1 := (distortedExtremalKerrMetric4_entries a₀ n q_single (mkVec4 v r y φ)).2.2.2.2.2.2.1
    have he0 := (distortedExtremalKerrMetric4_entries a₀ 2 (fun _ => 0) (mkVec4 v r y φ)).2.2.2.2.2.2.1
    simp only [mkVec4_one, mkVec4_two] at he1 he0
    change Q33 r / Den2 r =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) 3 3 -
        distortedExtremalKerrMetric4 a₀ 2 (fun _ => 0) (mkVec4 v r y φ) 3 3) / nhekRadialPow n 0 r
    rw [he1, he0, (hABCD_kerr r).1, (hABCD_kerr r).2.2.1, (hABCD_kerr r).2.2.2.1,
      (hABCD_kerr r).2.2.2.2.1, (hABCD_kerr r).2.2.2.2.2, (hexp_eq r).1,
      (hABCD_single r).1, (hABCD_single r).2.1, (hABCD_single r).2.2.1,
      (hABCD_single r).2.2.2, nhekRadialPow_zero]
    simp only [mul_zero, Real.exp_zero, one_pow, mul_one, one_mul]
    have hnum : (r ^ 2 * (DtK r + r ^ n * dDt_n r) -
          4 * a₀ ^ 2 * (1 + r ^ n * du r) ^ 2 * (AK r + r ^ n * dA_n r) +
          8 * a₀ * r * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r)) * BK r -
        ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r)) * Num33K r =
        r ^ n * Q33 r := by dsimp [Q33, dNum33_n, dEU_sq, Num33K, dDen_n]; ring
    rw [div_sub_div _ _ (mul_ne_zero heu hBs) hBK]
    change (Q33 r / Den2 r) =
      ((r ^ 2 * (DtK r + r ^ n * dDt_n r) -
          4 * a₀ ^ 2 * (1 + r ^ n * du r) ^ 2 * (AK r + r ^ n * dA_n r) +
          8 * a₀ * r * (1 + r ^ n * du r) * (CtK r + r ^ n * dCt_n r)) * BK r -
        (1 + r ^ n * du r) * (BK r + r ^ n * dB_n r) * Num33K r) /
        ((1 + r ^ n * du r) * (BK r + r ^ n * dB_n r) * BK r) / r ^ n
    rw [hnum]; dsimp [Den2]; field_simp [heu, hBs, hBK, hrn]
  -- Dispatch all 16 components by symmetry and structural zeros:
  have hsymm : ∀ r : ℝ, ∀ a b : Fin 4,
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) a b =
      (distortedExtremalKerrMetric4 a₀ n q_single (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) b a := by
    intro r a b
    fin_cases a <;> fin_cases b <;> rfl
  intro μ ν
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  · simpa [nhekWeight] using hlim00
  · simpa [nhekWeight] using hlim01
  · simp [distortedExtremalKerrMetric4, extremalKerrMetric4, dekSingleUnpulledLim]
  · simpa [nhekWeight] using hlim03
  · simp_rw [hsymm _ 1 0]
    simpa [nhekWeight, dekSingleUnpulledLim] using hlim01
  · simpa [nhekWeight] using hlim11
  · simp [distortedExtremalKerrMetric4, extremalKerrMetric4, dekSingleUnpulledLim]
  · simpa [nhekWeight] using hlim13
  · simp [distortedExtremalKerrMetric4, extremalKerrMetric4, dekSingleUnpulledLim]
  · simp [distortedExtremalKerrMetric4, extremalKerrMetric4, dekSingleUnpulledLim]
  · simpa [nhekWeight] using hlim22
  · simp [distortedExtremalKerrMetric4, extremalKerrMetric4, dekSingleUnpulledLim]
  · simp_rw [hsymm _ 3 0]
    simpa [nhekWeight, dekSingleUnpulledLim] using hlim03
  · simp_rw [hsymm _ 3 1]
    simpa [nhekWeight, dekSingleUnpulledLim] using hlim13
  · simp [distortedExtremalKerrMetric4, extremalKerrMetric4, dekSingleUnpulledLim]
  · simpa [nhekWeight] using hlim33

/-! #### 2.2 Universal boost-weighted Jacobian limit invariance under `dekToGaussianNull4` -/

lemma tendsto_jacobian_boostWeight_dekToGaussianNull4 {n : ℕ} (hn : 2 ≤ n)
    (c v y φ : ℝ) (a μ : Fin 4) :
    Tendsto
      (fun r : ℝ =>
        jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) a μ *
          r ^ (nhekWeight a - nhekWeight μ))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (if a = μ then (1 : ℝ) else 0)) := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : 1 ≤ n := by omega
  have hr0_pow : (0 : ℝ) ^ n = 0 := zero_pow hn0
  have hcont_rn : Tendsto (fun r : ℝ => r ^ n) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa [hr0_pow] using ((continuous_pow n).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  revert a μ
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  all_goals
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte,
      nhekWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, sub_self, zpow_zero, mul_one]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; rfl
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · have h1 : Tendsto (fun r : ℝ =>
        1 + ((n : ℝ) + 1) * r ^ n * dekGaugeAlpha n c y) (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hcont_rn).mul tendsto_const_nhds)
    refine h1.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; rfl
  · have h1 : Tendsto (fun r : ℝ => r ^ n * deriv (dekGaugeAlpha n c) y)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hcont_rn.mul tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr_mem
    have hr : r ≠ 0 := hr_mem
    change r ^ n * deriv (dekGaugeAlpha n c) y =
      jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) 1 2 *
        r ^ (nhekWeight 1 - nhekWeight 2)
    rw [jacobianMat4_dekToGaussianNull4 hn1 c]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_one, mkVec4_two, nhekWeight]
    have hexp : (-1 : ℤ) - 0 = -1 := by norm_num
    rw [hexp, zpow_neg_one, pow_succ]
    field_simp [hr]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; rfl
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; simp
  · have h1 : Tendsto (fun r : ℝ => (n : ℝ) * r ^ n * dekGaugeBeta n c y)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_const_nhds.mul hcont_rn).mul tendsto_const_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r _hr_mem
    change (n : ℝ) * r ^ n * dekGaugeBeta n c y =
      jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) 3 1 *
        r ^ (nhekWeight 3 - nhekWeight 1)
    rw [jacobianMat4_dekToGaussianNull4 hn1 c]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_one, mkVec4_two, nhekWeight]
    have hexp : (0 : ℤ) - -1 = 1 := by norm_num
    have hpow : r ^ (n - 1) * r = r ^ n := by
      rw [← pow_succ]; congr 1; omega
    rw [hexp, zpow_one]
    calc
      (n : ℝ) * r ^ n * dekGaugeBeta n c y
        = (n : ℝ) * (r ^ (n - 1) * r) * dekGaugeBeta n c y := by rw [hpow]
      _ = (n : ℝ) * r ^ (n - 1) * dekGaugeBeta n c y * r := by ring
  · have h1 : Tendsto (fun r : ℝ => r ^ n * deriv (dekGaugeBeta n c) y)
        (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hcont_rn.mul tendsto_const_nhds
    refine h1.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; rfl
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun r => ?_)
    dsimp only; rw [jacobianMat4_dekToGaussianNull4 hn1 c]; rfl

lemma tendsto_pullback_dekSingleDiff {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (c v y φ : ℝ) (hy : |y| < 1) :
    let q_single : ℕ → ℝ := fun m => if m = n then c else 0
    let ΔG : Sym2Field4 := fun z =>
      distortedExtremalKerrMetric4 a₀ n q_single z - extremalKerrMetric4 a₀ z
    let u₀ := c * legendreP n y
    let p₀ := c * legendreP (n - 1) y
    let s₀ := c * (y * legendreP (n - 1) y - legendreP (n - 2) y)
    ∀ μ ν : Fin 4,
      Tendsto
        (fun r =>
          pullbackSym2_4 (dekToGaussianNull4 n c) ΔG (mkVec4 v r y φ) μ ν /
            nhekRadialPow n (nhekWeight μ + nhekWeight ν) r)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (dekSingleUnpulledLim a₀ y u₀ p₀ s₀ μ ν)) := by
  dsimp only
  set q_single : ℕ → ℝ := fun m => if m = n then c else 0
  set ΔG : Sym2Field4 := fun z =>
    distortedExtremalKerrMetric4 a₀ n q_single z - extremalKerrMetric4 a₀ z
  set u₀ := c * legendreP n y
  set p₀ := c * legendreP (n - 1) y
  set s₀ := c * (y * legendreP (n - 1) y - legendreP (n - 2) y)
  set α := dekGaugeAlpha n c y
  have hn0 : n ≠ 0 := by omega
  let R : ℝ → ℝ := fun r => r + r ^ (n + 1) * α
  let S : ℝ → ℝ := fun r => 1 + r ^ n * α
  have hS_tend : Tendsto S (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
    have hc : Continuous S := by dsimp [S]; fun_prop
    simpa [S, zero_pow hn0] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hS_ne_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), S r ≠ 0 := hS_tend.eventually_ne one_ne_zero
  have hR_tend_nhds : Tendsto R (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Continuous R := by dsimp [R]; fun_prop
      simpa [R] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, hS_ne_ev] with r hr hSr
      have hReq : R r = r * S r := by dsimp [R, S]; rw [pow_succ]; ring
      rw [hReq]; exact mul_ne_zero hr hSr
  have hΔG_indep : ∀ r : ℝ,
      ΔG (dekToGaussianNull4 n c (mkVec4 v r y φ)) = ΔG (mkVec4 v (R r) y φ) := by
    intro r; ext a b
    simp [ΔG, distortedExtremalKerrMetric4, extremalKerrMetric4, dekToGaussianNull4, R, α]
  intro μ ν
  have hsum : Tendsto
      (fun r => ∑ b : Fin 4, ∑ a : Fin 4,
        (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) a μ *
          r ^ (nhekWeight a - nhekWeight μ)) *
        (ΔG (mkVec4 v (R r) y φ) a b /
          nhekRadialPow n (nhekWeight a + nhekWeight b) (R r)) *
        ((S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b)) *
        (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) b ν *
          r ^ (nhekWeight b - nhekWeight ν)))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (∑ b : Fin 4, ∑ a : Fin 4,
        (if a = μ then (1 : ℝ) else 0) *
        dekSingleUnpulledLim a₀ y u₀ p₀ s₀ a b *
        1 *
        (if b = ν then (1 : ℝ) else 0))) := by
    refine tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun a _ => ?_
    have hJa := tendsto_jacobian_boostWeight_dekToGaussianNull4 hn c v y φ a μ
    have hJb := tendsto_jacobian_boostWeight_dekToGaussianNull4 hn c v y φ b ν
    have hmid := (tendsto_dekSingleUnpulled ha₀ hn c v y φ hy a b).comp hR_tend_nhds
    have hSpow : Tendsto (fun r => (S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b))
        (𝓝[≠] (0 : ℝ)) (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun r => (S r) ^ n) (𝓝[≠] (0 : ℝ)) (𝓝 ((1 : ℝ) ^ n)) := hS_tend.pow n
      have h2 : Tendsto (fun r => (S r) ^ (nhekWeight a + nhekWeight b)) (𝓝[≠] (0 : ℝ))
          (𝓝 ((1 : ℝ) ^ (nhekWeight a + nhekWeight b))) :=
        hS_tend.zpow₀ (nhekWeight a + nhekWeight b) (Or.inl one_ne_zero)
      simpa using h1.mul h2
    exact ((hJa.mul hmid).mul hSpow).mul hJb
  have hval : (∑ b : Fin 4, ∑ a : Fin 4,
      (if a = μ then (1 : ℝ) else 0) * dekSingleUnpulledLim a₀ y u₀ p₀ s₀ a b * 1 *
        (if b = ν then (1 : ℝ) else 0)) =
      dekSingleUnpulledLim a₀ y u₀ p₀ s₀ μ ν := by
    simp
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hS_ne_ev] with r hr_mem hSr
  have hr : r ≠ 0 := hr_mem
  change (∑ b : Fin 4, ∑ a : Fin 4,
      (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) a μ *
        r ^ (nhekWeight a - nhekWeight μ)) *
      (ΔG (mkVec4 v (R r) y φ) a b /
        nhekRadialPow n (nhekWeight a + nhekWeight b) (R r)) *
      ((S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b)) *
      (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) b ν *
        r ^ (nhekWeight b - nhekWeight ν))) =
    pullbackSym2_4 (dekToGaussianNull4 n c) ΔG (mkVec4 v r y φ) μ ν /
      nhekRadialPow n (nhekWeight μ + nhekWeight ν) r
  unfold pullbackSym2_4
  rw [hΔG_indep r]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have hReq : R r = r * S r := by dsimp [R, S]; rw [pow_succ]; ring
  have hrad_R : nhekRadialPow n (nhekWeight a + nhekWeight b) (R r) =
      r ^ n * r ^ (nhekWeight a + nhekWeight b) *
        ((S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b)) := by
    unfold nhekRadialPow
    rw [hReq, mul_pow, mul_zpow]
    ring
  have hr_zpow : r ^ (nhekWeight a - nhekWeight μ) * r ^ (nhekWeight b - nhekWeight ν) =
      r ^ (nhekWeight a + nhekWeight b) / r ^ (nhekWeight μ + nhekWeight ν) := by
    rw [← zpow_add₀ hr, ← zpow_sub₀ hr]
    congr 1; ring
  have hSp_ne : (S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hSr) (zpow_ne_zero _ hSr)
  have hrn_ne : r ^ n ≠ 0 := pow_ne_zero n hr
  have hrw1 : r ^ (nhekWeight a + nhekWeight b) ≠ 0 := zpow_ne_zero _ hr
  have hrw2 : r ^ (nhekWeight μ + nhekWeight ν) ≠ 0 := zpow_ne_zero _ hr
  calc
    (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) a μ *
        r ^ (nhekWeight a - nhekWeight μ)) *
      (ΔG (mkVec4 v (R r) y φ) a b /
        nhekRadialPow n (nhekWeight a + nhekWeight b) (R r)) *
      ((S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b)) *
      (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) b ν *
        r ^ (nhekWeight b - nhekWeight ν))
      = jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) a μ *
          ΔG (mkVec4 v (R r) y φ) a b *
          jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) b ν *
          ((r ^ (nhekWeight a - nhekWeight μ) * r ^ (nhekWeight b - nhekWeight ν)) *
            ((S r) ^ n * (S r) ^ (nhekWeight a + nhekWeight b)) /
            nhekRadialPow n (nhekWeight a + nhekWeight b) (R r)) := by ring
    _ = jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) a μ *
          ΔG (mkVec4 v (R r) y φ) a b *
          jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) b ν /
          nhekRadialPow n (nhekWeight μ + nhekWeight ν) r := by
          rw [hr_zpow, hrad_R]
          unfold nhekRadialPow
          field_simp [hSp_ne, hrn_ne, hrw1, hrw2]

/-! #### 2.3 Pure extremal-Kerr gauge pullback limit `dekKerrGaugeLim` -/

lemma extremalKerrMetric4_simp (a₀ : ℝ) (x : Vec4)
    (hBK : a₀ ^ 2 * (x 2) ^ 2 + (a₀ + x 1) ^ 2 ≠ 0) :
    let r := x 1
    let y := x 2
    let BK := a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
    let f00_red := -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1))
    let f03_red := -a₀ * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) + 4 * a₀ * r ^ 2 + r ^ 3)
    let f33 := -(y ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r + a₀ ^ 2 * r ^ 2 * (y ^ 2 + 7) +
      4 * a₀ * r ^ 3 + r ^ 4)
    extremalKerrMetric4 a₀ x =
      !![r ^ 2 * f00_red / BK, a₀ ^ 2 * (y ^ 2 + 1), 0,               r * f03_red / BK;
         a₀ ^ 2 * (y ^ 2 + 1), 0,                    0,               a₀ * (y ^ 2 - 1);
         0,                    0,                    BK / (1 - y ^ 2), 0;
         r * f03_red / BK,     a₀ * (y ^ 2 - 1),     0,               f33 / BK] := by
  dsimp only
  have hk0 :
      dekUp 2 (fun _ => 0) (x 1) (x 2) = 0 ∧
      dekVp 2 (fun _ => 0) (x 1) (x 2) = 0 ∧
      dekDA3 a₀ 2 (fun _ => 0) (x 1) (x 2) = 0 ∧
      dekDB a₀ 2 (fun _ => 0) (x 1) (x 2) = 0 ∧
      dekDDt a₀ 2 (fun _ => 0) (x 1) (x 2) = 0 ∧
      dekEUs 2 (fun _ => 0) (x 1) (x 2) = 1 ∧
      dekEVs 2 (fun _ => 0) (x 1) (x 2) = 1 ∧
      dekBs a₀ 2 (fun _ => 0) (x 1) (x 2) = a₀ ^ 2 * (x 2) ^ 2 + (a₀ + x 1) ^ 2 ∧
      dekDen a₀ 2 (fun _ => 0) (x 1) (x 2) = a₀ ^ 2 * (x 2) ^ 2 + (a₀ + x 1) ^ 2 ∧
      dekCombCt a₀ 2 (fun _ => 0) (x 1) (x 2) = 0 := by
    simp [dekSh, dekUp, dekVp, dekDA3, dekDB, dekDCt, dekDDt, dekEUs, dekEVs, dekBs, dekDen,
      dekCombCt]
  rcases hk0 with ⟨hUp, hVp, hDA3, hDB, hDDt, hEUs, hEVs, hBs, hDen, hComb⟩
  unfold extremalKerrMetric4 distortedExtremalKerrMetric4
    dekF00 dekF01 dekF03 dekF11 dekF13 dekF33
  dsimp only []
  rw [hUp, hVp, hDA3, hDB, hDDt, hEUs, hEVs, hBs, hDen, hComb]
  have hBK' : (x 2) ^ 2 * a₀ ^ 2 + (a₀ + x 1) ^ 2 ≠ 0 := by
    rw [mul_comm ((x 2) ^ 2)]; exact hBK
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    field_simp [hBK, hBK']
    try ring

set_option maxHeartbeats 800000 in
lemma tendsto_dekKerrGauge {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n)
    (c v y φ : ℝ) (hy : |y| < 1) :
    let α := dekGaugeAlpha n c y
    let dα := deriv (dekGaugeAlpha n c) y
    let β := dekGaugeBeta n c y
    let dβ := deriv (dekGaugeBeta n c) y
    ∀ μ ν : Fin 4,
      Tendsto
        (fun r =>
          (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
            extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν /
            nhekRadialPow n (nhekWeight μ + nhekWeight ν) r)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ μ ν)) := by
  dsimp only
  set α := dekGaugeAlpha n c y
  set dα := deriv (dekGaugeAlpha n c) y
  set β := dekGaugeBeta n c y
  set dβ := deriv (dekGaugeBeta n c) y
  have hlt := abs_lt.mp hy
  have h1my2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hy2p1 : y ^ 2 + 1 ≠ 0 := by positivity
  have ha_ne : a₀ ≠ 0 := ne_of_gt ha₀
  have ha2 : a₀ ^ 2 ≠ 0 := pow_ne_zero 2 ha_ne
  have hn0 : n ≠ 0 := by omega
  have hr0_pow : (0 : ℝ) ^ n = 0 := zero_pow hn0
  let R : ℝ → ℝ := fun r => r + r ^ (n + 1) * α
  let BK : ℝ → ℝ := fun r => a₀ ^ 2 * y ^ 2 + (a₀ + r) ^ 2
  let f00_red : ℝ → ℝ := fun r =>
    -a₀ ^ 2 * (a₀ ^ 2 * (y ^ 4 + 6 * y ^ 2 - 3) + (4 * a₀ * r + r ^ 2) * (y ^ 2 - 1))
  let f03_red : ℝ → ℝ := fun r =>
    -a₀ * (y ^ 2 - 1) * (4 * a₀ ^ 3 + a₀ ^ 2 * r * (y ^ 2 + 7) + 4 * a₀ * r ^ 2 + r ^ 3)
  let f33 : ℝ → ℝ := fun r =>
    -(y ^ 2 - 1) * (4 * a₀ ^ 4 + 8 * a₀ ^ 3 * r + a₀ ^ 2 * r ^ 2 * (y ^ 2 + 7) +
      4 * a₀ * r ^ 3 + r ^ 4)
  have hR0 : R 0 = 0 := by dsimp [R]; simp
  have hBK0 : BK 0 = a₀ ^ 2 * (y ^ 2 + 1) := by dsimp [BK]; ring
  have hBK0_ne : BK 0 ≠ 0 := by rw [hBK0]; exact mul_ne_zero ha2 hy2p1
  have hBK_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), BK r ≠ 0 :=
    nhdsWithin_le_nhds ((by dsimp [BK]; fun_prop : Continuous BK).continuousAt.eventually_ne hBK0_ne)
  have hBKR_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ), BK (R r) ≠ 0 := by
    have hc : Continuous (fun r => BK (R r)) := by dsimp [BK, R]; fun_prop
    have h0 : BK (R 0) ≠ 0 := by rwa [hR0]
    exact nhdsWithin_le_nhds (hc.continuousAt.eventually_ne h0)
  have hpb_ev : ∀ᶠ r in 𝓝[≠] (0 : ℝ),
      let rR := R r
      let j11 := 1 + ((n : ℝ) + 1) * r ^ n * α
      let j12 := r ^ (n + 1) * dα
      let j31 := (n : ℝ) * r ^ (n - 1) * β
      let j32 := r ^ n * dβ
      let g00R := rR ^ 2 * f00_red rR / BK rR
      let g01R := a₀ ^ 2 * (y ^ 2 + 1)
      let g03R := rR * f03_red rR / BK rR
      let g13R := a₀ * (y ^ 2 - 1)
      let g22R := BK rR / (1 - y ^ 2)
      let g33R := f33 rR / BK rR
      pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ) =
      !![g00R - r ^ 2 * f00_red r / BK r,
         j11 * g01R + j31 * g03R - g01R,
         j12 * g01R + j32 * g03R,
         g03R - r * f03_red r / BK r;
         j11 * g01R + j31 * g03R - g01R,
         2 * j11 * j31 * g13R + j31 ^ 2 * g33R,
         (j11 * j32 + j12 * j31) * g13R + j31 * j32 * g33R,
         j11 * g13R + j31 * g33R - g13R;
         j12 * g01R + j32 * g03R,
         (j11 * j32 + j12 * j31) * g13R + j31 * j32 * g33R,
         (g22R - BK r / (1 - y ^ 2)) + 2 * j12 * j32 * g13R + j32 ^ 2 * g33R,
         j12 * g13R + j32 * g33R;
         g03R - r * f03_red r / BK r,
         j11 * g13R + j31 * g33R - g13R,
         j12 * g13R + j32 * g33R,
         g33R - f33 r / BK r] := by
    filter_upwards [hBK_ev, hBKR_ev] with r hBK hBKR
    dsimp only
    unfold pullbackSym2_4
    rw [jacobianMat4_dekToGaussianNull4 (by omega) c (mkVec4 v r y φ)]
    have hK_R : extremalKerrMetric4 a₀ (dekToGaussianNull4 n c (mkVec4 v r y φ)) =
        extremalKerrMetric4 a₀ (mkVec4 0 (R r) y 0) := by
      ext a b; simp [extremalKerrMetric4, distortedExtremalKerrMetric4, dekToGaussianNull4, R, α]
    rw [hK_R, extremalKerrMetric4_simp a₀ (mkVec4 0 (R r) y 0) (by simpa [BK] using hBKR),
      extremalKerrMetric4_simp a₀ (mkVec4 v r y φ) (by simpa [BK] using hBK)]
    ext i j
    revert i j
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mkVec4_one, mkVec4_two, BK, f00_red, f03_red, f33, α, dα, β, dβ] <;>
      ring
  have hk00 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 0 / nhekRadialPow n 2 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 0 0)) := by
    let num00 : ℝ → ℝ := fun r =>
      α * ((2 + r ^ n * α) * f00_red (R r) * BK r +
        r * (-(a₀ ^ 2 * (4 * a₀ + r + R r) * (y ^ 2 - 1))) * BK r -
        f00_red r * r * (2 * a₀ + r + R r))
    let den00 : ℝ → ℝ := fun r => BK (R r) * BK r
    have hnum_c : Continuous num00 := by dsimp [num00, f00_red, BK, R]; fun_prop
    have hden_c : Continuous den00 := by dsimp [den00, BK, R]; fun_prop
    have hden0 : den00 0 ≠ 0 := by dsimp [den00]; rw [hR0]; exact mul_ne_zero hBK0_ne hBK0_ne
    have hq : Tendsto (fun r => num00 r / den00 r) (𝓝[≠] (0 : ℝ)) (𝓝 (num00 0 / den00 0)) :=
      ((hnum_c.continuousAt.div hden_c.continuousAt hden0).tendsto).mono_left nhdsWithin_le_nhds
    have hv : num00 0 / den00 0 = dekKerrGaugeLim a₀ n y α dα β dβ 0 0 := by
      dsimp [num00, den00, dekKerrGaugeLim, f00_red, BK, Matrix.vecHead, Matrix.vecTail]
      rw [hR0, hr0_pow]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBK_ev, hBKR_ev, hpb_ev] with r hr_mem hBK hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change num00 r / den00 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 0 / nhekRadialPow n 2 r
    rw [congr_fun (congr_fun hpb 0) 0, nhekRadialPow_two, pow_add]
    simp only [Matrix.of_apply, Matrix.cons_val_zero]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    rw [div_sub_div _ _ hBKR hBK]
    have hid : (R r) ^ 2 * f00_red (R r) * BK r - BK (R r) * (r ^ 2 * f00_red r) =
        (r ^ n * r ^ 2) * num00 r := by
      dsimp [num00, f00_red, BK, R]; rw [pow_succ]; ring
    rw [hid]; dsimp [den00]; field_simp [hBKR, hBK, hrn, hr2]; rw [pow_add]; ring
  have hR_cont : Continuous R := by dsimp [R]; fun_prop
  have hBK_cont : Continuous BK := by dsimp [BK]; fun_prop
  have hf03_cont : Continuous f03_red := by dsimp [f03_red]; fun_prop
  have hf33_cont : Continuous f33 := by dsimp [f33]; fun_prop
  have hf03_div_c0 : ContinuousAt (fun r => f03_red (R r) / BK (R r)) 0 :=
    ((hf03_cont.comp hR_cont).continuousAt).div ((hBK_cont.comp hR_cont).continuousAt) (by rwa [hR0])
  have hf33_div_c0 : ContinuousAt (fun r => f33 (R r) / BK (R r)) 0 :=
    ((hf33_cont.comp hR_cont).continuousAt).div ((hBK_cont.comp hR_cont).continuousAt) (by rwa [hR0])
  have hpoly1_cont : Continuous (fun r : ℝ => 1 + r ^ n * α) := by fun_prop
  have hk01 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 1 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 0 1)) := by
    let fn01 : ℝ → ℝ := fun r =>
      ((n : ℝ) + 1) * α * (a₀ ^ 2 * (y ^ 2 + 1)) +
        ((n : ℝ) * β * (1 + r ^ n * α)) * (f03_red (R r) / BK (R r))
    have hc01 : ContinuousAt fn01 0 :=
      continuousAt_const.add (((continuous_const.mul hpoly1_cont).continuousAt).mul hf03_div_c0)
    have hv01 : fn01 0 = dekKerrGaugeLim a₀ n y α dα β dβ 0 1 := by
      dsimp [fn01, dekKerrGaugeLim, f03_red, BK, Matrix.vecHead, Matrix.vecTail]
      rw [hR0, hr0_pow]
      field_simp [ha_ne, hy2p1]; ring
    have hq : Tendsto fn01 (𝓝[≠] (0 : ℝ)) (𝓝 (fn01 0)) :=
      hc01.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv01] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn01 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 1 / nhekRadialPow n 0 r
    rw [congr_fun (congr_fun hpb 0) 1, nhekRadialPow_zero]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hReq : R r = r * (1 + r ^ n * α) := by dsimp [R]; rw [pow_succ]; ring
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have hpow : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ]; congr 1; omega
    dsimp [fn01]
    have hrew : (n : ℝ) * r ^ (n - 1) * β * (R r * f03_red (R r) / BK (R r)) =
        r ^ n * (((n : ℝ) * β * (1 + r ^ n * α)) * (f03_red (R r) / BK (R r))) := by
      conv_lhs => enter [2, 1, 1]; rw [hReq]
      calc
        (n : ℝ) * r ^ (n - 1) * β * (r * (1 + r ^ n * α) * f03_red (R r) / BK (R r))
          = (r ^ (n - 1) * r) * ((n : ℝ) * β * (1 + r ^ n * α) * f03_red (R r)) / BK (R r) := by ring
        _ = r ^ n * (((n : ℝ) * β * (1 + r ^ n * α)) * (f03_red (R r) / BK (R r))) := by
            rw [hpow]; ring
    rw [hrew]
    field_simp [hrn, hBKR]; ring
  have hk02 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 2 / nhekRadialPow n 1 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 0 2)) := by
    let fn02 : ℝ → ℝ := fun r =>
      dα * (a₀ ^ 2 * (y ^ 2 + 1)) + (dβ * (1 + r ^ n * α)) * (f03_red (R r) / BK (R r))
    have hc02 : ContinuousAt fn02 0 :=
      continuousAt_const.add (((continuous_const.mul hpoly1_cont).continuousAt).mul hf03_div_c0)
    have hv02 : fn02 0 = dekKerrGaugeLim a₀ n y α dα β dβ 0 2 := by
      dsimp [fn02, dekKerrGaugeLim, f03_red, BK, Matrix.vecHead, Matrix.vecTail]
      rw [hR0, hr0_pow]
      field_simp [ha_ne, hy2p1]; ring
    have hq : Tendsto fn02 (𝓝[≠] (0 : ℝ)) (𝓝 (fn02 0)) :=
      hc02.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv02] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn02 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 2 / nhekRadialPow n 1 r
    rw [congr_fun (congr_fun hpb 0) 2, nhekRadialPow_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hReq : R r = r * (1 + r ^ n * α) := by dsimp [R]; rw [pow_succ]; ring
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    dsimp [fn02]
    have hrew : r ^ n * dβ * (R r * f03_red (R r) / BK (R r)) =
        r ^ (n + 1) * ((dβ * (1 + r ^ n * α)) * (f03_red (R r) / BK (R r))) := by
      conv_lhs => enter [2, 1, 1]; rw [hReq]
      rw [pow_succ]; ring
    rw [hrew, pow_succ]
    field_simp [hrn, hr, hBKR]
  have hk03 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 3 / nhekRadialPow n 1 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 0 3)) := by
    let num03 : ℝ → ℝ := fun r =>
      α * (f03_red (R r) * BK r +
        r * (-a₀ * (y ^ 2 - 1) *
          (a₀ ^ 2 * (y ^ 2 + 7) + 4 * a₀ * (R r + r) + ((R r) ^ 2 + R r * r + r ^ 2))) * BK r -
        r * f03_red r * (2 * a₀ + r + R r))
    let den03 : ℝ → ℝ := fun r => BK (R r) * BK r
    have hnum_c : Continuous num03 := by dsimp [num03, f03_red, BK, R]; fun_prop
    have hden_c : Continuous den03 := by dsimp [den03, BK, R]; fun_prop
    have hden0 : den03 0 ≠ 0 := by dsimp [den03]; rw [hR0]; exact mul_ne_zero hBK0_ne hBK0_ne
    have hq : Tendsto (fun r => num03 r / den03 r) (𝓝[≠] (0 : ℝ)) (𝓝 (num03 0 / den03 0)) :=
      ((hnum_c.continuousAt.div hden_c.continuousAt hden0).tendsto).mono_left nhdsWithin_le_nhds
    have hv03 : num03 0 / den03 0 = dekKerrGaugeLim a₀ n y α dα β dβ 0 3 := by
      dsimp [num03, den03, dekKerrGaugeLim, f03_red, BK, Matrix.vecHead, Matrix.vecTail]
      rw [hR0]
      field_simp [ha_ne, hy2p1]; ring
    rw [hv03] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBK_ev, hBKR_ev, hpb_ev] with r hr_mem hBK hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change num03 r / den03 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 0 3 / nhekRadialPow n 1 r
    rw [congr_fun (congr_fun hpb 0) 3, nhekRadialPow_one, pow_succ]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    rw [div_sub_div _ _ hBKR hBK]
    have hid : R r * f03_red (R r) * BK r - BK (R r) * (r * f03_red r) =
        (r ^ n * r) * num03 r := by
      dsimp [num03, f03_red, BK, R]; rw [pow_succ]; ring
    rw [hid]; dsimp [den03]; field_simp [hBKR, hBK, hrn, hr]; rw [pow_succ]; ring
  have hk11 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 1 / nhekRadialPow n (-2) r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 1 1)) := by
    let p11a : ℝ → ℝ := fun r =>
      2 * (1 + ((n : ℝ) + 1) * r ^ n * α) * (n : ℝ) * β * (a₀ * (y ^ 2 - 1))
    let p11b : ℝ → ℝ := fun r => (n : ℝ) ^ 2 * r ^ (n - 1) * β ^ 2
    let fn11 : ℝ → ℝ := fun r => r * (p11a r + p11b r * (f33 (R r) / BK (R r)))
    have hp11a_c : Continuous p11a := by dsimp [p11a]; fun_prop
    have hp11b_c : Continuous p11b := by dsimp [p11b]; fun_prop
    have hc11 : ContinuousAt fn11 0 :=
      continuousAt_id.mul (hp11a_c.continuousAt.add (hp11b_c.continuousAt.mul hf33_div_c0))
    have hv11 : fn11 0 = dekKerrGaugeLim a₀ n y α dα β dβ 1 1 := by simp [fn11, dekKerrGaugeLim]
    have hq : Tendsto fn11 (𝓝[≠] (0 : ℝ)) (𝓝 (fn11 0)) :=
      hc11.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv11] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn11 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 1 / nhekRadialPow n (-2) r
    rw [congr_fun (congr_fun hpb 1) 1]
    simp only [Matrix.of_apply, Matrix.cons_val_one, nhekRadialPow]
    have hzm2 : r ^ (-2 : ℤ) = (r ^ 2)⁻¹ := zpow_neg r 2
    have hpow1 : r ^ (n - 1) * r ^ 2 = r ^ n * r := by
      calc r ^ (n - 1) * r ^ 2 = (r ^ (n - 1) * r) * r := by ring
        _ = r ^ n * r := by rw [← pow_succ]; congr 2; omega
    have hpow2 : (r ^ (n - 1)) ^ 2 * r ^ 2 = r ^ n * r ^ (n - 1) * r := by
      calc (r ^ (n - 1)) ^ 2 * r ^ 2 = (r ^ (n - 1) * r) * r ^ (n - 1) * r := by ring
        _ = r ^ n * r ^ (n - 1) * r := by rw [← pow_succ]; congr 3; omega
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    rw [hzm2]; dsimp [fn11, p11a, p11b]
    apply sub_eq_zero.mp
    field_simp [hrn, hr2, hBKR]
    linear_combination
      -(2 * a₀ * β * (n : ℝ) * BK (R r) * (y ^ 2 - 1) * (((n : ℝ) + 1) * r ^ n * α + 1)) * hpow1 -
      (β ^ 2 * (n : ℝ) ^ 2 * f33 (R r)) * hpow2
  have hk12 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 2 / nhekRadialPow n (-1) r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 1 2)) := by
    let p12a : ℝ → ℝ := fun r =>
      ((1 + ((n : ℝ) + 1) * r ^ n * α) * dβ + r ^ n * dα * (n : ℝ) * β) * (a₀ * (y ^ 2 - 1))
    let p12b : ℝ → ℝ := fun r => (n : ℝ) * r ^ (n - 1) * β * dβ
    let fn12 : ℝ → ℝ := fun r => r * (p12a r + p12b r * (f33 (R r) / BK (R r)))
    have hp12a_c : Continuous p12a := by dsimp [p12a]; fun_prop
    have hp12b_c : Continuous p12b := by dsimp [p12b]; fun_prop
    have hc12 : ContinuousAt fn12 0 :=
      continuousAt_id.mul (hp12a_c.continuousAt.add (hp12b_c.continuousAt.mul hf33_div_c0))
    have hv12 : fn12 0 = dekKerrGaugeLim a₀ n y α dα β dβ 1 2 := by simp [fn12, dekKerrGaugeLim]
    have hq : Tendsto fn12 (𝓝[≠] (0 : ℝ)) (𝓝 (fn12 0)) :=
      hc12.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv12] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn12 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 2 / nhekRadialPow n (-1) r
    rw [congr_fun (congr_fun hpb 1) 2]
    simp only [Matrix.of_apply, Matrix.cons_val_one, nhekRadialPow, zpow_neg_one]
    have hpow : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ]; congr 1; omega
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    dsimp [fn12, p12a, p12b]
    apply sub_eq_zero.mp
    field_simp [hrn, hr, hBKR]
    rw [pow_succ r n]
    linear_combination -(a₀ * β * dα * (n : ℝ) * r ^ n * r * BK (R r) * (y ^ 2 - 1)) * hpow
  have hk13 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 3 / nhekRadialPow n (-1) r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 1 3)) := by
    let fn13 : ℝ → ℝ := fun r =>
      r * (((n : ℝ) + 1) * α * (a₀ * (y ^ 2 - 1))) + ((n : ℝ) * β) * (f33 (R r) / BK (R r))
    have hc13 : ContinuousAt fn13 0 :=
      (continuousAt_id.mul continuousAt_const).add (continuousAt_const.mul hf33_div_c0)
    have hv13 : fn13 0 = dekKerrGaugeLim a₀ n y α dα β dβ 1 3 := by
      dsimp [fn13, dekKerrGaugeLim, f33, BK]
      rw [hR0]
      field_simp [ha_ne, hy2p1]; ring
    have hq : Tendsto fn13 (𝓝[≠] (0 : ℝ)) (𝓝 (fn13 0)) :=
      hc13.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv13] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn13 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 1 3 / nhekRadialPow n (-1) r
    rw [congr_fun (congr_fun hpb 1) 3]
    simp only [Matrix.of_apply, Matrix.cons_val_one, nhekRadialPow, zpow_neg_one]
    have hpow : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ]; congr 1; omega
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    dsimp [fn13]
    apply sub_eq_zero.mp
    field_simp [hrn, hr, hBKR]
    linear_combination -(β * (n : ℝ) * f33 (R r)) * hpow
  have hk22 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 2 2 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 2 2)) := by
    let p22a : ℝ → ℝ := fun r =>
      r * (α * (2 * a₀ + r + R r) / (1 - y ^ 2) + 2 * r ^ n * dα * dβ * (a₀ * (y ^ 2 - 1)))
    let p22b : ℝ → ℝ := fun r => r ^ n * dβ ^ 2
    let fn22 : ℝ → ℝ := fun r => p22a r + p22b r * (f33 (R r) / BK (R r))
    have hp22a_c : Continuous p22a := by dsimp [p22a, R]; fun_prop
    have hp22b_c : Continuous p22b := by dsimp [p22b]; fun_prop
    have hc22 : ContinuousAt fn22 0 :=
      hp22a_c.continuousAt.add (hp22b_c.continuousAt.mul hf33_div_c0)
    have hv22 : fn22 0 = dekKerrGaugeLim a₀ n y α dα β dβ 2 2 := by
      simp [fn22, p22a, p22b, dekKerrGaugeLim, hr0_pow]
    have hq : Tendsto fn22 (𝓝[≠] (0 : ℝ)) (𝓝 (fn22 0)) :=
      hc22.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv22] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn22 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 2 2 / nhekRadialPow n 0 r
    rw [congr_fun (congr_fun hpb 2) 2, nhekRadialPow_zero]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hRsub : BK (R r) - BK r = r ^ n * r * α * (2 * a₀ + r + R r) := by
      dsimp [BK, R]; rw [pow_succ]; ring
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    dsimp [fn22, p22a, p22b]
    rw [← sub_div, hRsub, pow_succ r n]
    field_simp [hrn, h1my2, hBKR]
  have hk23 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 2 3 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 2 3)) := by
    let fn23 : ℝ → ℝ := fun r =>
      r * (dα * (a₀ * (y ^ 2 - 1))) + dβ * (f33 (R r) / BK (R r))
    have hc23 : ContinuousAt fn23 0 :=
      (continuousAt_id.mul continuousAt_const).add (continuousAt_const.mul hf33_div_c0)
    have hv23 : fn23 0 = dekKerrGaugeLim a₀ n y α dα β dβ 2 3 := by
      dsimp [fn23, dekKerrGaugeLim, f33, BK]
      simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      rw [hR0]
      field_simp [ha_ne, hy2p1]; ring
    have hq : Tendsto fn23 (𝓝[≠] (0 : ℝ)) (𝓝 (fn23 0)) :=
      hc23.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv23] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBKR_ev, hpb_ev] with r hr_mem hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn23 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 2 3 / nhekRadialPow n 0 r
    rw [congr_fun (congr_fun hpb 2) 3, nhekRadialPow_zero]
    simp only [Matrix.of_apply, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    dsimp [fn23]; rw [pow_succ]; field_simp [hrn, hBKR]; ring
  have hk33 : Tendsto
      (fun r => (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 3 3 / nhekRadialPow n 0 r)
      (𝓝[≠] (0 : ℝ)) (𝓝 (dekKerrGaugeLim a₀ n y α dα β dβ 3 3)) := by
    let num33_aux : ℝ → ℝ := fun r =>
      -(y ^ 2 - 1) * (8 * a₀ ^ 3 + a₀ ^ 2 * (R r + r) * (y ^ 2 + 7) +
        4 * a₀ * ((R r) ^ 2 + R r * r + r ^ 2) +
        ((R r) ^ 3 + (R r) ^ 2 * r + R r * r ^ 2 + r ^ 3)) * BK r -
      f33 r * (2 * a₀ + r + R r)
    let den33_aux : ℝ → ℝ := fun r => BK (R r) * BK r
    let fn33 : ℝ → ℝ := fun r => r * α * (num33_aux r / den33_aux r)
    have hnum33_c : Continuous num33_aux := by dsimp [num33_aux, f33, BK, R]; fun_prop
    have hden33_c : Continuous den33_aux := by dsimp [den33_aux, BK, R]; fun_prop
    have hden33_0 : den33_aux 0 ≠ 0 := by dsimp [den33_aux]; rw [hR0]; exact mul_ne_zero hBK0_ne hBK0_ne
    have hc33 : ContinuousAt fn33 0 :=
      (continuousAt_id.mul continuousAt_const).mul
        (hnum33_c.continuousAt.div hden33_c.continuousAt hden33_0)
    have hv33 : fn33 0 = dekKerrGaugeLim a₀ n y α dα β dβ 3 3 := by simp [fn33, dekKerrGaugeLim]
    have hq : Tendsto fn33 (𝓝[≠] (0 : ℝ)) (𝓝 (fn33 0)) :=
      hc33.tendsto.mono_left nhdsWithin_le_nhds
    rw [hv33] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hBK_ev, hBKR_ev, hpb_ev] with r hr_mem hBK hBKR hpb
    have hr : r ≠ 0 := hr_mem
    change fn33 r =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) 3 3 / nhekRadialPow n 0 r
    rw [congr_fun (congr_fun hpb 3) 3, nhekRadialPow_zero]
    simp only [Matrix.of_apply, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    rw [div_sub_div _ _ hBKR hBK]
    have hid : f33 (R r) * BK r - BK (R r) * f33 r =
        r ^ n * (r * α * num33_aux r) := by
      dsimp [num33_aux, f33, BK, R]; rw [pow_succ]; ring
    rw [hid]; dsimp [fn33, den33_aux]; field_simp [hrn, hBKR, hBK]
  have hsymm : ∀ r : ℝ, ∀ a b : Fin 4,
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) a b =
      (pullbackSym2_4 (dekToGaussianNull4 n c) (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) b a := by
    intro r a b
    unfold pullbackSym2_4
    have hK_symm : ∀ w : Vec4, (extremalKerrMetric4 a₀ w).IsSymm := fun w => by
      ext p q; fin_cases p <;> fin_cases q <;> rfl
    have h1 : (jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ *
        extremalKerrMetric4 a₀ (dekToGaussianNull4 n c (mkVec4 v r y φ)) *
        jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ) =
        ((jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ *
          extremalKerrMetric4 a₀ (dekToGaussianNull4 n c (mkVec4 v r y φ)) *
          jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ := by
      simp [Matrix.transpose_mul, (hK_symm _).eq, Matrix.mul_assoc]
    calc
      (((jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ *
          extremalKerrMetric4 a₀ (dekToGaussianNull4 n c (mkVec4 v r y φ)) *
          jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ)) -
        extremalKerrMetric4 a₀ (mkVec4 v r y φ)) a b
        = (((jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ *
            extremalKerrMetric4 a₀ (dekToGaussianNull4 n c (mkVec4 v r y φ)) *
            jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ -
          (extremalKerrMetric4 a₀ (mkVec4 v r y φ))ᵀ) a b := by
            rw [← h1, (hK_symm _).eq]
      _ = (((jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ))ᵀ *
            extremalKerrMetric4 a₀ (dekToGaussianNull4 n c (mkVec4 v r y φ)) *
            jacobianMat4 (dekToGaussianNull4 n c) (mkVec4 v r y φ)) -
          extremalKerrMetric4 a₀ (mkVec4 v r y φ)) b a := rfl
  intro μ ν
  revert μ ν
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_
  · simpa [nhekWeight] using hk00
  · simpa [nhekWeight] using hk01
  · simpa [nhekWeight] using hk02
  · simpa [nhekWeight] using hk03
  · simp_rw [hsymm _ 1 0]; simpa [nhekWeight, dekKerrGaugeLim] using hk01
  · simpa [nhekWeight] using hk11
  · simpa [nhekWeight] using hk12
  · simpa [nhekWeight] using hk13
  · simp_rw [hsymm _ 2 0]; simpa [nhekWeight, dekKerrGaugeLim] using hk02
  · simp_rw [hsymm _ 2 1]; simpa [nhekWeight, dekKerrGaugeLim] using hk12
  · simpa [nhekWeight] using hk22
  · simpa [nhekWeight] using hk23
  · simp_rw [hsymm _ 3 0]; simpa [nhekWeight, dekKerrGaugeLim] using hk03
  · simp_rw [hsymm _ 3 1]; simpa [nhekWeight, dekKerrGaugeLim] using hk13
  · simp_rw [hsymm _ 3 2]; simpa [nhekWeight, dekKerrGaugeLim] using hk23
  · simpa [nhekWeight] using hk33

/-! #### 2.4 Legendre polynomial reductions and exact 16-component eigenmode matching -/

private lemma legendreP_n_sub_two_eq {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    legendreP (n - 2) y =
      ((2 * (n : ℝ) - 1) * y * legendreP (n - 1) y - (n : ℝ) * legendreP n y) /
        ((n : ℝ) - 1) := by
  have hm2 : (n - 2) + 2 = n := by omega
  have hm1 : (n - 2) + 1 = n - 1 := by omega
  have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    simpa using Nat.cast_sub hn
  have hbon := congr_arg (Polynomial.eval y) (legendrePoly_bonnet (n - 2))
  simp only [eval_mul, eval_sub, eval_C, eval_X, hm2, hm1, hcast] at hbon
  unfold legendreP
  have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  field_simp [hn1_ne]
  linarith

private lemma legendreP_n_sub_one_eq {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    legendreP (n - 1) y =
      y * legendreP n y + (1 - y ^ 2) * (legendrePoly n).derivative.eval y / (n : ℝ) := by
  have hm1 : (n - 1) + 1 = n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (show 1 ≤ n by omega)
  have hd := congr_arg (Polynomial.eval y) (one_sub_X_sq_mul_legendrePoly_deriv_succ (n - 1))
  simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, hm1, hcast] at hd
  unfold legendreP
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  field_simp [hn_ne]
  linarith

private lemma legendreP_n_eq_d1_d2 {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    legendreP n y =
      (2 * y * (legendrePoly n).derivative.eval y -
        (1 - y ^ 2) * (nhekEigenP2Poly n).eval y) / ((n : ℝ) * ((n : ℝ) + 1)) := by
  have hode := congr_arg (Polynomial.eval y) (legendrePoly_ode n)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode
  unfold legendreP nhekEigenP2Poly
  have hnn1 : (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  field_simp [hnn1]
  linarith

private lemma legendrePoly_deriv1_eq_d2_d3 {n : ℕ} (hn : 2 ≤ n) (y : ℝ) :
    (legendrePoly n).derivative.eval y =
      (4 * y * (nhekEigenP2Poly n).eval y - (1 - y ^ 2) * (nhekEigenP3Poly n).eval y) /
        (((n : ℝ) - 1) * ((n : ℝ) + 2)) := by
  have hode1 := congr_arg (Polynomial.eval y) (legendrePoly_ode_deriv1 n)
  simp only [eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C, eval_zero] at hode1
  unfold nhekEigenP2Poly nhekEigenP3Poly
  have hden : ((n : ℝ) - 1) * ((n : ℝ) + 2) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  rw [eq_div_iff hden]
  linear_combination hode1

set_option maxHeartbeats 800000 in
lemma dekSingleUnpulledLim_add_dekKerrGaugeLim_eq_nhekSpin2EigenPert4
    (a₀ : ℝ) {n : ℕ} (hn : 2 ≤ n) (c y : ℝ) (hy : |y| < 1) :
    let u₀ := c * legendreP n y
    let p₀ := c * legendreP (n - 1) y
    let s₀ := c * (y * legendreP (n - 1) y - legendreP (n - 2) y)
    let α := dekGaugeAlpha n c y
    let dα := deriv (dekGaugeAlpha n c) y
    let β := dekGaugeBeta n c y
    let dβ := deriv (dekGaugeBeta n c) y
    let c₁ := -2 * c / ((n : ℝ) * ((n : ℝ) - 1))
    dekSingleUnpulledLim a₀ y u₀ p₀ s₀ + dekKerrGaugeLim a₀ n y α dα β dβ =
      nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 0 1 y 0) := by
  dsimp only
  have hlt := abs_lt.mp hy
  have h1my2 : 1 - y ^ 2 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hy2m1 : y ^ 2 - 1 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hy2p1 : y ^ 2 + 1 ≠ 0 := by positivity
  have h1py2 : 1 + y ^ 2 ≠ 0 := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := by linarith
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hnp1 : (n : ℝ) + 1 ≠ 0 := by linarith
  have hnp2 : (n : ℝ) + 2 ≠ 0 := by linarith
  have hdα := (hasDerivAt_dekGaugeAlpha n c y).deriv
  have hdβ := (hasDerivAt_dekGaugeBeta n c y).deriv
  have hp2 := legendreP_n_sub_two_eq hn y
  have hp1 := legendreP_n_sub_one_eq hn y
  have hp0 := legendreP_n_eq_d1_d2 hn y
  have hdp := legendrePoly_deriv1_eq_d2_d3 hn y
  ext i j
  revert i j
  refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.add_apply, dekSingleUnpulledLim, dekKerrGaugeLim,
      nhekSpin2EigenPert4, nhekTransversePert4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, mkVec4_one, mkVec4_two,
      one_pow, one_mul, zero_div, add_zero, zero_add]
  all_goals
    try rw [hdα]
    try rw [hdβ]
    dsimp only [dekGaugeAlpha, dekGaugeBeta, extKerrGyy, extKerrGpp,
      nhekEigenF, nhekEigenHy, nhekEigenHp, nhekEigenQ11, nhekEigenQ12,
      nhekEigenFNumPoly, nhekEigenHyNumPoly, nhekEigenHpNumPoly,
      nhekEigenQ11NumPoly, nhekEigenQ12NumPoly]
    try simp only [eval_add, eval_sub, eval_mul, eval_neg, eval_pow, eval_C, eval_X, eval_one]
    try rw [hp2]
    try rw [hp1]
    try rw [hp0]
    try rw [hdp]
    field_simp [h1my2, hy2m1, hy2p1, h1py2, hn_ne, hnm1, hnp1, hnp2]
    ring

/-- All-16-component Gaussian-null electric spin-2 leading-difference realization for single-multipole deformations:
For every horizon scale `a₀ > 0`, multipole order `n ≥ 2`, and amplitude `c ∈ ℝ`:
1. `dekToGaussianNull4 n c` is globally `C^∞(ℝ⁴)`, fixes `{r = 0}` pointwise, and has identity
   Jacobian (`jacobianMat4 = 1`) at every point of `{r = 0}`.
2. There exists a uniform two-sided collar radius `r_gn > 0` such that on
   `Ω_gn = {x ∈ ℝ⁴ | |x 1| < r_gn ∧ |x 2| < 1}`, `dekToGaussianNull4 n c` has everywhere-nonvanishing
   Jacobian determinant, maps `Ω_gn` into `distortedExtremalKerrDomain4 a₀ n q_single`, and pulls
   back `distortedExtremalKerrMetric4 a₀ n q_single` (`q_single m := if m = n then c else 0`) to a
   `C^∞` 4D Lorentzian pure-vacuum (`SatisfiesEinsteinVacuum4`) spacetime `G_GN` admitting
   `nhekHorizon4` as a degenerate (`κ = 0`) Killing horizon.
3. Across all 16 tensor components `(μ, ν) ∈ Fin 4 × Fin 4` simultaneously, at every horizon
   point `(v, 0, y, φ)` (`|y| < 1`), the boost-homogeneous transverse difference
   `((G_GN(v, r, y, φ) - extremalKerrMetric4 a₀ (v, r, y, φ)) μ ν) / r^{n + w(μ) + w(ν)}` converges
   as `r → 0` (`r ≠ 0`) to the exact `(μ, ν)` coefficient of the 4D NHEK spin-2 vacuum eigenmode
   `nhekSpin2EigenPert4 a₀ n (-2c / (n(n-1))) 0`. -/
theorem distortedExtremalKerr_gaussianNull_all16_spin2_realization
    {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    let q_single : ℕ → ℝ := fun m => if m = n then c else 0
    let Φ := dekToGaussianNull4 n c
    let G_GN := pullbackSym2_4 Φ (distortedExtremalKerrMetric4 a₀ n q_single)
    let c₁ := -2 * c / ((n : ℝ) * ((n : ℝ) - 1))
    ContDiff ℝ (⊤ : ℕ∞) Φ ∧
    (∀ x : Vec4, x 1 = 0 → Φ x = x ∧ jacobianMat4 Φ x = 1) ∧
    (∃ r_gn : ℝ, 0 < r_gn ∧
      (∀ x ∈ {z : Vec4 | |z 1| < r_gn ∧ |z 2| < 1}, (jacobianMat4 Φ x).det ≠ 0) ∧
      MapsTo Φ {z : Vec4 | |z 1| < r_gn ∧ |z 2| < 1}
        (distortedExtremalKerrDomain4 a₀ n q_single) ∧
      SatisfiesEinsteinVacuum4 G_GN {z : Vec4 | |z 1| < r_gn ∧ |z 2| < 1} ∧
      IsDegenerateKillingHorizon4 G_GN horizonGeneratorVec4
        {z : Vec4 | |z 1| < r_gn ∧ |z 2| < 1} nhekHorizon4) ∧
    (∀ (v y φ : ℝ), |y| < 1 → ∀ μ ν : Fin 4,
      Tendsto
        (fun r =>
          (G_GN (mkVec4 v r y φ) - extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν /
            nhekRadialPow n (nhekWeight μ + nhekWeight ν) r)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 0 1 y 0) μ ν))) ∧
    (∀ (v y φ : ℝ), |y| < 1 → ∀ μ ν : Fin 4,
      Tendsto
        (fun r =>
          ((G_GN (mkVec4 v r y φ) - extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν -
            nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 v r y φ) μ ν) /
            nhekRadialPow n (nhekWeight μ + nhekWeight ν) r)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (0 : ℝ))) := by
  dsimp only
  set q_single : ℕ → ℝ := fun m => if m = n then c else 0
  set Φ := dekToGaussianNull4 n c
  set G_GN := pullbackSym2_4 Φ (distortedExtremalKerrMetric4 a₀ n q_single)
  set c₁ := -2 * c / ((n : ℝ) * ((n : ℝ) - 1))
  have hΦ_cd := contDiff_dekToGaussianNull4 n c
  have hΦ_hor : ∀ x : Vec4, x 1 = 0 → Φ x = x ∧ jacobianMat4 Φ x = 1 := fun x hx =>
    ⟨dekToGaussianNull4_at_horizon (by omega) c hx,
     jacobianMat4_dekToGaussianNull4_at_horizon hn c hx⟩
  obtain ⟨r_star, hr_star_pos, hcollar⟩ :=
    exists_twoSidedCollar_distortedExtremalKerrDomain4 ha₀ n q_single
  obtain ⟨Mα, hMα⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (contDiff_dekGaugeAlpha n c).continuous.continuousOn
  let Bα : ℝ := max Mα 0 + 1
  have hBα_pos : 0 < Bα := by dsimp [Bα]; positivity
  let r_gn : ℝ := min (min 1 (r_star / 2)) (1 / (2 * ((n : ℝ) + 1) * Bα))
  have hr_gn_pos : 0 < r_gn :=
    lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  let Ω_gn : Set Vec4 := {z : Vec4 | |z 1| < r_gn ∧ |z 2| < 1}
  have hΩ_open : IsOpen Ω_gn :=
    (isOpen_lt (continuous_abs.comp (coordCLM4 1).continuous) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const)
  have hα_le : ∀ y : ℝ, |y| < 1 → |dekGaugeAlpha n c y| ≤ Bα := by
    intro y hy
    have hmem : y ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt (abs_lt.mp hy).1, le_of_lt (abs_lt.mp hy).2⟩
    have h1 := hMα y hmem
    rw [Real.norm_eq_abs] at h1
    have h2 : Mα ≤ max Mα 0 := le_max_left _ _
    dsimp [Bα]; linarith
  have hrn_bound : ∀ x ∈ Ω_gn, |x 1| ^ n * |dekGaugeAlpha n c (x 2)| < 1 / (2 * ((n : ℝ) + 1)) := by
    intro x ⟨hx1, hx2⟩
    have hr1 : |x 1| < 1 := lt_of_lt_of_le hx1 (le_trans (min_le_left _ _) (min_le_left _ _))
    have hrB : |x 1| < 1 / (2 * ((n : ℝ) + 1) * Bα) := lt_of_lt_of_le hx1 (min_le_right _ _)
    have hpow_le : |x 1| ^ n ≤ |x 1| := by
      have h0 : 0 ≤ |x 1| := abs_nonneg _
      have hn1 : 1 ≤ n := by omega
      calc |x 1| ^ n ≤ |x 1| ^ 1 := pow_le_pow_of_le_one h0 (le_of_lt hr1) hn1
        _ = |x 1| := pow_one _
    have hα := hα_le (x 2) hx2
    have h1 : |x 1| ^ n * |dekGaugeAlpha n c (x 2)| ≤ |x 1| * Bα :=
      mul_le_mul hpow_le hα (abs_nonneg _) (abs_nonneg _)
    have h2 : |x 1| * Bα < (1 / (2 * ((n : ℝ) + 1) * Bα)) * Bα :=
      mul_lt_mul_of_pos_right hrB hBα_pos
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (1 / (2 * ((n : ℝ) + 1) * Bα)) * Bα = 1 / (2 * ((n : ℝ) + 1)) := by
      field_simp [ne_of_gt hBα_pos, hn1_ne]
    linarith
  have hdet_ne : ∀ x ∈ Ω_gn, (jacobianMat4 Φ x).det ≠ 0 := by
    intro x hx
    rw [det_jacobianMat4_dekToGaussianNull4 (by omega) c x]
    have hb := hrn_bound x hx
    have hn1_pos : 0 < (n : ℝ) + 1 := by positivity
    have hprod_abs : |((n : ℝ) + 1) * (x 1) ^ n * dekGaugeAlpha n c (x 2)| < 1 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hn1_pos, abs_pow, mul_assoc]
      have hlt := mul_lt_mul_of_pos_left hb hn1_pos
      have hval : ((n : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) = 1 / 2 := by
        field_simp [ne_of_gt hn1_pos]
      rwa [hval] at hlt
    have hlow := (abs_lt.mp hprod_abs).1
    linarith
  have hmaps : MapsTo Φ Ω_gn (distortedExtremalKerrDomain4 a₀ n q_single) := by
    intro x hx
    apply hcollar
    refine ⟨?_, by simpa [Φ, dekToGaussianNull4] using hx.2⟩
    dsimp [Φ, dekToGaussianNull4]
    have hr_half : |x 1| < r_star / 2 :=
      lt_of_lt_of_le hx.1 (le_trans (min_le_left _ _) (min_le_right _ _))
    have hb := hrn_bound x hx
    have hn1_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hb_half : |x 1| ^ n * |dekGaugeAlpha n c (x 2)| < 1 / 2 := by
      have hle : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact lt_of_lt_of_le hb hle
    have htri : |x 1 + (x 1) ^ (n + 1) * dekGaugeAlpha n c (x 2)| ≤
        |x 1| * (1 + |x 1| ^ n * |dekGaugeAlpha n c (x 2)|) := by
      calc
        |x 1 + (x 1) ^ (n + 1) * dekGaugeAlpha n c (x 2)|
          ≤ |x 1| + |(x 1) ^ (n + 1) * dekGaugeAlpha n c (x 2)| := abs_add_le _ _
        _ = |x 1| * (1 + |x 1| ^ n * |dekGaugeAlpha n c (x 2)|) := by
            rw [abs_mul, abs_pow, pow_succ]; ring
    nlinarith [abs_nonneg (x 1)]
  have hvac_dek := satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ n q_single
  have hG_smooth : ∀ μ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x => G_GN x μ ν) Ω_gn := by
    intro μ ν
    unfold G_GN pullbackSym2_4
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    have hJb : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Φ x b μ) Ω_gn :=
      contDiffOn_pderiv4_top μ hΩ_open
        (((contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) b).comp hΦ_cd).contDiffOn)
    have hJa : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => jacobianMat4 Φ x a ν) Ω_gn :=
      contDiffOn_pderiv4_top ν hΩ_open
        (((contDiff_coord4 (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) a).comp hΦ_cd).contDiffOn)
    have hGba : ContDiffOn ℝ (⊤ : ℕ∞)
        (fun x => distortedExtremalKerrMetric4 a₀ n q_single (Φ x) b a) Ω_gn :=
      (hvac_dek.smooth b a).comp hΦ_cd.contDiffOn hmaps
    exact (hJb.mul hGba).mul hJa
  have hG_lor : IsLorentzianMetric4 G_GN Ω_gn := fun x hx =>
    isLorentzianMatrix4_conj (hvac_dek.lorentzian (Φ x) (hmaps hx))
      (isUnit_iff_ne_zero.mpr (hdet_ne x hx))
  have hvac_GN : SatisfiesEinsteinVacuum4 G_GN Ω_gn :=
    { isOpen_domain := hΩ_open
      smooth := hG_smooth
      lorentzian := hG_lor
      ricci_zero := by
        intro x hx μ ν
        have h2top : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
        have h3top : (3 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.mpr le_top
        rw [ricci4_pullback_on hΩ_open hvac_dek.isOpen_domain hmaps
          (hΦ_cd.contDiffOn.of_le h3top)
          (fun a b => (hvac_dek.smooth a b).of_le h2top)
          (fun z hz => (hvac_dek.lorentzian z hz).isSymm)
          hx
          (isUnit_iff_ne_zero.mpr (hdet_ne x hx))
          (isUnit_iff_ne_zero.mpr (ne_of_lt (hvac_dek.lorentzian (Φ x) (hmaps hx)).det_neg))
          μ ν]
        simp [hvac_dek.ricci_zero (Φ x) (hmaps hx)] }
  have hlim_all16 : ∀ (v y φ : ℝ), |y| < 1 → ∀ μ ν : Fin 4,
      Tendsto
        (fun r =>
          (G_GN (mkVec4 v r y φ) - extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν /
            nhekRadialPow n (nhekWeight μ + nhekWeight ν) r)
        (𝓝[≠] (0 : ℝ))
        (𝓝 (nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 0 1 y 0) μ ν)) := by
    intro v y φ hy μ ν
    let ΔG : Sym2Field4 := fun z =>
      distortedExtremalKerrMetric4 a₀ n q_single z - extremalKerrMetric4 a₀ z
    have hsplit : ∀ r : ℝ,
        (G_GN (mkVec4 v r y φ) - extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν /
          nhekRadialPow n (nhekWeight μ + nhekWeight ν) r =
        pullbackSym2_4 Φ ΔG (mkVec4 v r y φ) μ ν /
          nhekRadialPow n (nhekWeight μ + nhekWeight ν) r +
        (pullbackSym2_4 Φ (extremalKerrMetric4 a₀) (mkVec4 v r y φ) -
          extremalKerrMetric4 a₀ (mkVec4 v r y φ)) μ ν /
          nhekRadialPow n (nhekWeight μ + nhekWeight ν) r := by
      intro r
      rw [← add_div]
      congr 1
      unfold G_GN pullbackSym2_4 ΔG
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : ∀ a : Fin 4,
          (∑ b : Fin 4, jacobianMat4 Φ (mkVec4 v r y φ) b μ *
            distortedExtremalKerrMetric4 a₀ n q_single (Φ (mkVec4 v r y φ)) b a) *
            jacobianMat4 Φ (mkVec4 v r y φ) a ν =
          (∑ b : Fin 4, jacobianMat4 Φ (mkVec4 v r y φ) b μ *
            (distortedExtremalKerrMetric4 a₀ n q_single (Φ (mkVec4 v r y φ)) b a -
              extremalKerrMetric4 a₀ (Φ (mkVec4 v r y φ)) b a)) *
            jacobianMat4 Φ (mkVec4 v r y φ) a ν +
          (∑ b : Fin 4, jacobianMat4 Φ (mkVec4 v r y φ) b μ *
            extremalKerrMetric4 a₀ (Φ (mkVec4 v r y φ)) b a) *
            jacobianMat4 Φ (mkVec4 v r y φ) a ν := by
        intro a
        rw [← add_mul, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      ring
    simp_rw [hsplit]
    have h1 := tendsto_pullback_dekSingleDiff ha₀ hn c v y φ hy μ ν
    have h2 := tendsto_dekKerrGauge ha₀ hn c v y φ hy μ ν
    have hsum := h1.add h2
    have hmatch := congr_fun (congr_fun
      (dekSingleUnpulledLim_add_dekKerrGaugeLim_eq_nhekSpin2EigenPert4 a₀ hn c y hy) μ) ν
    simp only [Matrix.add_apply] at hmatch
    change Tendsto _ _ (𝓝 (nhekSpin2EigenPert4 a₀ n (-2 * c / ((n : ℝ) * ((n : ℝ) - 1))) 0
      (mkVec4 0 1 y 0) μ ν))
    rw [← hmatch]
    exact hsum
  have heig_scale : ∀ (v r y φ : ℝ), r ≠ 0 → ∀ μ ν : Fin 4,
      nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 v r y φ) μ ν /
        nhekRadialPow n (nhekWeight μ + nhekWeight ν) r =
      nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 0 1 y 0) μ ν := by
    intro v r y φ hr μ ν
    have hrn : r ^ n ≠ 0 := pow_ne_zero n hr
    revert μ ν
    refine forall_fin4 ?_ ?_ ?_ ?_ <;> refine forall_fin4 ?_ ?_ ?_ ?_ <;>
      simp only [nhekSpin2EigenPert4, nhekTransversePert4, nhekRadialPow, nhekWeight,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mkVec4_one, mkVec4_two,
        one_pow, one_mul, zero_div, add_zero]
    · rw [pow_add]; norm_num; field_simp [hrn, hr]
    · rw [pow_succ]; norm_num; field_simp [hrn, hr]
    · rw [pow_succ]; norm_num; field_simp [hrn, hr]
    · rw [pow_succ]; norm_num; field_simp [hrn, hr]
    · norm_num; field_simp [hrn]
    · norm_num; field_simp [hrn]
    · rw [pow_succ]; norm_num; field_simp [hrn, hr]
    · norm_num; field_simp [hrn]
    · norm_num; field_simp [hrn]
  have hhor_dek := (isDegenerateKillingHorizon4_distortedExtremalKerr ha₀ n q_single).1
  have hG_hor_eq : ∀ x : Vec4, x 1 = 0 →
      G_GN x = distortedExtremalKerrMetric4 a₀ n q_single x := by
    intro x hx1
    rcases hΦ_hor x hx1 with ⟨hΦx, hJx⟩
    dsimp [G_GN, pullbackSym2_4]
    rw [hJx, hΦx, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hG_00_eq : ∀ z : Vec4,
      G_GN z 0 0 = distortedExtremalKerrMetric4 a₀ n q_single (Φ z) 0 0 := by
    intro z
    dsimp [G_GN]
    rw [pullbackSym2_4_apply, jacobianMat4_dekToGaussianNull4 (by omega) c z]
    simp [Fin.sum_univ_four]
  have hhor_GN : IsDegenerateKillingHorizon4 G_GN horizonGeneratorVec4 Ω_gn nhekHorizon4 :=
    { subset_domain := fun x hx => ⟨by rw [hx.1, abs_zero]; exact hr_gn_pos, hx.2⟩
      nonempty_horizon := ⟨mkVec4 0 0 0 0, by simp [nhekHorizon4]⟩
      embedded_null_hypersurface := by
        refine embedded_null_hypersurface_coord1 ?_ ?_ ?_
        · ext x
          constructor
          · intro hx
            exact ⟨⟨by rw [hx.1, abs_zero]; exact hr_gn_pos, hx.2⟩, hx.1⟩
          · intro ⟨hxΩ, hx1⟩
            exact ⟨hx1, hxΩ.2⟩
        · intro x hx
          exact ne_of_lt (hvac_GN.lorentzian x
            ⟨by rw [hx.1, abs_zero]; exact hr_gn_pos, hx.2⟩).det_neg
        · intro x hx
          rw [hG_hor_eq x hx.1]
          have h00 : distortedExtremalKerrMetric4 a₀ n q_single x 0 0 = 0 := by
            simpa [killingNorm4_horizonGeneratorVec4_eq] using hhor_dek.null_on_horizon x hx
          have h01 : distortedExtremalKerrMetric4 a₀ n q_single x 0 1 ≠ 0 := by
            dsimp only [distortedExtremalKerrMetric4, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            rw [hx.1]
            have hf01 : dekF01 a₀ n q_single 0 (x 2) = (a₀ ^ 2 * (1 + (x 2) ^ 2)) ^ 2 := by
              unfold dekF01; ring
            have hden : dekDen a₀ n q_single 0 (x 2) = a₀ ^ 2 * (1 + (x 2) ^ 2) := by
              unfold dekDen dekEUs dekBs; ring
            rw [hf01, hden]
            exact div_ne_zero (by positivity) (by positivity)
          have h02 : distortedExtremalKerrMetric4 a₀ n q_single x 0 2 = 0 := rfl
          have h03 : distortedExtremalKerrMetric4 a₀ n q_single x 0 3 = 0 := by
            simp only [distortedExtremalKerrMetric4, dekF03, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
            rw [hx.1]; ring
          exact ⟨h00, h01, h02, h03⟩
      killing := by
        intro x hx μ ν
        have hd : DifferentiableAt ℝ (fun z => G_GN z μ ν) x :=
          ((hG_smooth μ ν).contDiffAt (hΩ_open.mem_nhds hx)).differentiableAt (by simp)
        have hp0 : pderiv4 0 (fun z => G_GN z μ ν) x = 0 := by
          refine pderiv4_eq_zero_of_indep hd fun t => ?_
          have h1 : (x + t • basisVec4 0) 1 = x 1 := by simp [basisVec4_apply]
          have h2 : (x + t • basisVec4 0) 2 = x 2 := by simp [basisVec4_apply]
          have hJ_eq : jacobianMat4 Φ (x + t • basisVec4 0) = jacobianMat4 Φ x := by
            rw [jacobianMat4_dekToGaussianNull4 (by omega) c (x + t • basisVec4 0),
              jacobianMat4_dekToGaussianNull4 (by omega) c x, h1, h2]
          have hG_eq : distortedExtremalKerrMetric4 a₀ n q_single (Φ (x + t • basisVec4 0)) =
              distortedExtremalKerrMetric4 a₀ n q_single (Φ x) := by
            dsimp only [distortedExtremalKerrMetric4, Φ, dekToGaussianNull4, mkVec4_one,
              mkVec4_two]
            rw [h1, h2]
          dsimp only [G_GN, pullbackSym2_4]
          rw [hJ_eq, hG_eq]
        unfold lieDerivMetric4 horizonGeneratorVec4
        simp only [Fin.sum_univ_four]
        simp [basisVec4_apply, pderiv4_const, hp0]
      generator_nonvanishing := hhor_dek.generator_nonvanishing
      null_on_horizon := by
        intro x hx
        rw [killingNorm4_horizonGeneratorVec4_eq, hG_hor_eq x hx.1]
        simpa [killingNorm4_horizonGeneratorVec4_eq] using hhor_dek.null_on_horizon x hx
      zero_surface_gravity := by
        intro x hx μ
        have hfn : killingNorm4 horizonGeneratorVec4 G_GN =
            fun z => killingNorm4 horizonGeneratorVec4
              (distortedExtremalKerrMetric4 a₀ n q_single) (Φ z) := by
          ext z
          simp only [killingNorm4_horizonGeneratorVec4_eq, hG_00_eq z]
        have hx_dek : Φ x ∈ distortedExtremalKerrDomain4 a₀ n q_single :=
          hmaps ⟨by rw [hx.1, abs_zero]; exact hr_gn_pos, hx.2⟩
        have hN_diff : DifferentiableAt ℝ
            (killingNorm4 horizonGeneratorVec4 (distortedExtremalKerrMetric4 a₀ n q_single))
            (Φ x) := by
          have heq : killingNorm4 horizonGeneratorVec4
              (distortedExtremalKerrMetric4 a₀ n q_single) =
              fun z => distortedExtremalKerrMetric4 a₀ n q_single z 0 0 :=
            funext (killingNorm4_horizonGeneratorVec4_eq _)
          rw [heq]
          exact ((hvac_dek.smooth 0 0).contDiffAt
            (hvac_dek.isOpen_domain.mem_nhds hx_dek)).differentiableAt (by simp)
        have hΦ_diff : DifferentiableAt ℝ Φ x := hΦ_cd.differentiable (by simp) x
        rw [hfn, pderiv4_comp_vec4 hN_diff hΦ_diff μ]
        rcases hΦ_hor x hx.1 with ⟨hΦx, _⟩
        rw [hΦx]
        simp [hhor_dek.zero_surface_gravity x hx] }
  refine ⟨hΦ_cd, hΦ_hor, ⟨r_gn, hr_gn_pos, hdet_ne, hmaps, hvac_GN, hhor_GN⟩, hlim_all16, ?_⟩
  intro v y φ hy μ ν
  have h1 := (hlim_all16 v y φ hy μ ν).sub_const
    (nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 0 1 y 0) μ ν)
  rw [sub_self] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [sub_div, heig_scale v r y φ hr μ ν]

end TruthMines.BlackHoleUniqueness
