module

public import TruthMines.BlackHoleUniqueness.UnmarkedNonIsometry

/-!
# Smooth (`C^∞`) 4D Stationary Einstein Vacuum Horizons at the Extremal (`κ = 0`) Kerr Frontier

Main entry point for `TruthMines.BlackHoleUniqueness`, establishing four unconditional 4D
differential-geometric theorems on two-chart `C^∞(S²)` smooth (non-analytic) 4D pure-vacuum
(`Ric(g) = 0`, `Λ = 0`) degenerate (`κ = 0`) Killing horizons:

## Main Results

1. **Two-Chart `C^∞(S²)` Non-Axisymmetric `n = 1` Transverse Vacuum & Gauge-Orbit Classification**
   (`extremal_kerr_s2_first_order_classification`, `NHEKSphereCharts.lean`):
   Without assuming axisymmetry (`∂_φ = 0` is derived from two-chart `C^∞(S²)` regularity and
   polar-Laplacian harmonicity) or real-analyticity:
   - An `n = 1` two-chart `C^∞(S²)` transverse perturbation `H : SmoothS2TransversePert4 1` with
     vanishing horizon expansion trace solves `linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) = 0`
     across `S²` if and only if `H = 0`.
   - With constant horizon expansion trace across `S²`, `H` solves `linearizedRicci4 = 0` if and
     only if `H` lies in the 1-dimensional boosted extremal Kerr line
     `ℝ • nhekKerrFirstOrderS2Pert4 a₀`.
   - Every linearized vacuum perturbation `H : SmoothS2TransversePert4 1` equals
     `c • nhekKerrFirstOrderS2Pert4 a₀ + nhekFirstOrderGaugeS2Pert4 a₀ f` for `(c, f) ∈ ℝ × C^∞(S²)`
     if and only if their scalar horizon expansion traces agree on `S²`, and the Kerr scale `c ∈ ℝ`
     is strictly gauge-invariant (`c₁ = c₂`) by the `S²` maximum/minimum principle.

2. **Two-Chart `C^∞(S²)` All-Order (`n ≥ 2`) Spin-2 Classification & Nonlinear Stationary Vacuum
   Collar First-Difference Classification**
   (`extremal_kerr_s2_higher_order_and_nonlinear_collar_classification`, `NHEKSphereCharts.lean`):
   - For every `n ≥ 2`, without assuming axisymmetry, analyticity, or trace-vanishing (`τ_n = 0`
     is forced by the `(r, r)` vacuum equation), a two-chart `C^∞(S²)` transverse perturbation
     `H : SmoothS2TransversePert4 n` solves `linearizedRicci4 = 0` across `S²` if and only if
     `H = nhekSpin2EigenS2Pert4 a₀ n c₁ c₂` for a unique parameter pair `(c₁, c₂) ∈ ℝ²`.
   - For any two nonlinear smooth stationary pure-vacuum `S²` collars
     `G₁, G₂ : SmoothStationaryS2VacuumCollar4 a₀ r₀` sharing Gaussian-null radial normalization
     and agreeing to boost-weighted order `n ≥ 1`, their leading two-chart `C^∞(S²)` difference
     `H_lead` automatically solves `linearizedRicci4 = 0` across `S²`, hence lies uniquely in the
     2D spin-2 family `nhekSpin2EigenS2Pert4 a₀ n` when `n ≥ 2` and in the 1D boosted extremal Kerr
     line when `n = 1` with constant horizon expansion trace.

3. **All-Multipole Two-Chart `C^∞(S²)` Exact Pure-Vacuum Realization, Equatorial-Reflection
   Dichotomy, and Unmarked `C²` Local Non-Isometry Across `S²`**
   (`extremal_kerr_all_multipole_s2_vacuum_and_unmarked_nonisometry`,
   `DistortedExtremalKerrPolarCharts.lean` & `UnmarkedNonIsometry.lean`):
   For every `a₀ > 0`, `N ≥ 2`, and multipole sequence `q : ℕ → ℝ`, both North and South
   stereographic polar metrics `distortedExtremalKerrPolarMetric4 b a₀ N q` define a smooth
   two-sided 4D Lorentzian pure-vacuum (`Ric = 0`) collar across `{z 1 = 0}` covering all of `S²`
   (including both poles `y = ±1`, with `q = 0` explicitly isometric to textbook ingoing
   Eddington–Finkelstein and exterior Boyer–Lindquist extremal Kerr via
   `extremalKerrMetric4_eq_pullback_standardIngoingEF` and
   `boyerLindquistExtremalKerrMetric4_eq_pullback_standardIngoingEF`), nonlinearly realize every
   `n ≥ 2` electric spin-2 eigenmode `(-2c / (n(n - 1)), 0)` across all 16 boost-weighted leading
   differences against ingoing extremal Kerr after a smooth horizon-identity coordinate change
   `dekToGaussianNull4 n c` (`distortedExtremalKerr_gaussianNull_all16_spin2_realization`),
   admit equatorial reflection `(v, r, y, φ) ↦ (v, r, -y, φ)` as an exact global isometry onto
   `parityFlipMultipoles q` (`q'_n = (-1)^n q_n`), and admit **no** unmarked local `C^m`
   (`2 ≤ m ≤ ∞`) diffeomorphism-isometry around any horizon point of `S²` (including both poles)
   whenever `q ≠ q'` (for orientation-preserving maps on a common chart) or whenever `q ≠ q'` and
   `q ≠ parityFlipMultipoles q'` (for arbitrary unoriented maps across any charts `b₁, b₂ : Bool`).

4. **Arbitrary-`C^k` `iteratedFDeriv` Horizon-Jet Indistinguishability & Unmarked Non-Isometry to
   Extremal Kerr Across All of `S²`**
   (`extremal_kerr_ck_jet_indistinguishable_unmarked_nonisometry`, `UnmarkedNonIsometry.lean`):
   For every `k ∈ ℕ`, whenever `q_2 = ⋯ = q_{k+2} = 0` and some `q_n ≠ 0` (`k + 3 ≤ n ≤ N`),
   `distortedExtremalKerrPolarMetric4 b a₀ N q` is smooth `C^∞` pure-vacuum across a two-sided `S²`
   collar of its degenerate (`κ = 0`) Killing horizon `{z 1 = 0}`, matches undistorted extremal
   Kerr in every `j`-th 4D Fréchet derivative `iteratedFDeriv ℝ j` (`0 ≤ j ≤ k`) of all 16 metric
   components at every point of `S²` (including both poles), yet admits no unmarked local `C^m`
   (`2 ≤ m ≤ ∞`) isometry to extremal Kerr around any horizon point of `S²`.
-/

@[expose] public section

noncomputable section

open Filter Finset Set
open scoped Topology

namespace TruthMines.BlackHoleUniqueness

/-- **Headline Theorem 1 — Two-Chart `C^∞(S²)` Non-Axisymmetric `n = 1` Transverse Vacuum and
Radial-Gauge Orbit Classification**:
For every Kerr scale `a₀ > 0`, without assuming axisymmetry or real-analyticity:
1. **Trace-free rigidity (`iff`)**: `H : SmoothS2TransversePert4 1` with vanishing `S²` horizon
   expansion trace solves `linearizedRicci4 = 0` across `S²` iff `H = 0`.
2. **Constant-trace boosted Kerr classification (`iff`)**: `H : SmoothS2TransversePert4 1` with
   constant `S²` horizon expansion trace solves `linearizedRicci4 = 0` across `S²` iff
   `H = (nhekKerrFirstOrderS2Pert4 a₀).smul c` for some `c ∈ ℝ`.
3. **Kerr + residual radial-gauge orbit determination & gauge invariance**: Any `S²`-smooth
   linearized vacuum perturbation `H` equals `c • H_Kerr + ℒ_{X_f} g_NHEK` (`(c, f) ∈ ℝ × C^∞(S²)`)
   iff their `S²` horizon expansion traces agree, and the Kerr scale `c` is uniquely determined
   (`c₁ = c₂`) independently of `f ∈ C^∞(S²)`. -/
theorem extremal_kerr_s2_first_order_classification {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∀ H : SmoothS2TransversePert4 1,
      ((∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
          linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) ∧
        (∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (H.chart b) X Y = 0)) ↔
      H = SmoothS2TransversePert4.zero 1) ∧
    (∀ H : SmoothS2TransversePert4 1,
      ((∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
          linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) ∧
        (∃ τ₀ : ℝ, ∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (H.chart b) X Y = τ₀)) ↔
      (∃ c : ℝ, H = (nhekKerrFirstOrderS2Pert4 a₀).smul c)) ∧
    ((∀ (H : SmoothS2TransversePert4 1),
        (∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
          linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) →
        ∀ (c : ℝ) (f : SmoothS2Func),
          H = ((nhekKerrFirstOrderS2Pert4 a₀).smul c).add (nhekFirstOrderGaugeS2Pert4 a₀ f) ↔
          (∀ (b : Bool) (X Y : ℝ),
            nhekStereoHorizonTrace a₀ (H.chart b) X Y =
              c * (2 / a₀) +
                nhekStereoHorizonTrace a₀ (nhekFirstOrderGaugeStereoPert4 b a₀ f) X Y)) ∧
      (∀ (c₁ c₂ : ℝ) (f₁ f₂ : SmoothS2Func),
        ((nhekKerrFirstOrderS2Pert4 a₀).smul c₁).add (nhekFirstOrderGaugeS2Pert4 a₀ f₁) =
          ((nhekKerrFirstOrderS2Pert4 a₀).smul c₂).add (nhekFirstOrderGaugeS2Pert4 a₀ f₂) →
        c₁ = c₂)) :=
  ⟨nhek_s2_first_order_trace_free_rigidity ha₀,
   nhek_s2_first_order_constant_trace_classification ha₀,
   nhek_s2_first_order_gauge_orbit_classification ha₀⟩

/-- **Headline Theorem 2 — Two-Chart `C^∞(S²)` All-Order (`n ≥ 2`) Spin-2 Classification and
Nonlinear Stationary Vacuum Collar First-Difference Classification**:
For every `a₀ > 0`, without assuming axisymmetry, analyticity, or trace-vanishing:
1. For every `n ≥ 2`, `H : SmoothS2TransversePert4 n` solves `linearizedRicci4 = 0` on both
   stereographic charts of `S²` iff `H = nhekSpin2EigenS2Pert4 a₀ n c₁ c₂` for `(c₁, c₂) ∈ ℝ²`,
   with `(c₁, c₂) = (c₁', c₂')` uniquely determined.
2. For any two nonlinear smooth stationary pure-vacuum `S²` collars
   `G₁, G₂ : SmoothStationaryS2VacuumCollar4 a₀ r₀` (`r₀ > 0`) sharing Gaussian-null radial
   normalization and agreeing up to boost-weighted order `n ≥ 1`, their leading two-chart
   `C^∞(S²)` difference `H_lead` solves `linearizedRicci4 = 0` across `S²`, equals a unique
   2-parameter spin-2 Legendre mode when `n ≥ 2`, and equals a unique boosted extremal Kerr scalar
   multiple when `n = 1` with constant horizon expansion trace. -/
theorem extremal_kerr_s2_higher_order_and_nonlinear_collar_classification {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (∀ {n : ℕ}, 2 ≤ n →
      (∀ H : SmoothS2TransversePert4 n,
        (∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
          linearizedRicci4 (nhekStereoMetric4 b a₀) (H.chart b) z μ ν = 0) ↔
        (∃ c₁ c₂ : ℝ, H = nhekSpin2EigenS2Pert4 a₀ n c₁ c₂)) ∧
      (∀ c₁ c₂ c₁' c₂' : ℝ,
        nhekSpin2EigenS2Pert4 a₀ n c₁ c₂ = nhekSpin2EigenS2Pert4 a₀ n c₁' c₂' ↔
          (c₁ = c₁' ∧ c₂ = c₂'))) ∧
    (∀ {r₀ : ℝ} (hr₀ : 0 < r₀) {n : ℕ} (_hn : 1 ≤ n)
      (G₁ G₂ : SmoothStationaryS2VacuumCollar4 a₀ r₀) (R : Bool → Sym2Field4)
      (hR_cd : ∀ (b : Bool) (μ ν : Fin 4),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun z => R b z μ ν) {z : Vec4 | |z 1| < r₀})
      (hrad : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ → ∀ μ : Fin 4,
        G₁.chart b z 1 μ = G₂.chart b z 1 μ)
      (hdiff : ∀ (b : Bool) (z : Vec4), |z 1| < r₀ → ∀ μ ν : Fin 4,
        G₁.chart b z μ ν - G₂.chart b z μ ν =
          (z 1) ^ (n + nhekBoostExp μ + nhekBoostExp ν) * R b z μ ν),
      let H_lead := collarLeadingDiffS2Pert4 hr₀ n G₁ G₂ R hR_cd hrad hdiff
      (∀ (b : Bool) (z : Vec4) (μ ν : Fin 4),
        linearizedRicci4 (nhekStereoMetric4 b a₀) (H_lead.chart b) z μ ν = 0) ∧
      (2 ≤ n → ∃! p : ℝ × ℝ, H_lead = nhekSpin2EigenS2Pert4 a₀ n p.1 p.2) ∧
      (∀ h1 : n = 1,
        (∃ τ₀ : ℝ, ∀ (b : Bool) (X Y : ℝ), nhekStereoHorizonTrace a₀ (H_lead.chart b) X Y = τ₀) →
        ∃! c : ℝ, h1 ▸ H_lead = (nhekKerrFirstOrderS2Pert4 a₀).smul c)) :=
  ⟨fun {_} hn => ⟨nhek_s2_higher_order_classification ha₀ hn, nhekSpin2EigenS2Pert4_unique ha₀ hn⟩,
   fun {_} hr₀ {_} hn G₁ G₂ R hR_cd hrad hdiff =>
    stationary_vacuum_s2_collar_first_diff_classification ha₀ hr₀ hn G₁ G₂ R hR_cd hrad hdiff⟩

/-- **Headline Theorem 3 — All-Multipole Two-Chart `C^∞(S²)` Pure-Vacuum Realization, Sharp
Equatorial-Reflection Dichotomy, and Unmarked `C²` Local Non-Isometry Across `S²`**:
For every `a₀ > 0`, `N ≥ 2`, and multipole sequence `q : ℕ → ℝ`:
1. **Global `S²` polar vacuum collar & `κ = 0` Killing horizon**: There exists `r_star > 0` such
   that on `{z ∈ ℝ⁴ | |z 1| < r_star}` for both North and South charts `b : Bool` (including both
   poles `(v, 0, 0, 0)`), `distortedExtremalKerrPolarMetric4 b a₀ N q` satisfies
   `SatisfiesEinsteinVacuum4`, admits `{z 1 = 0}` as an `IsDegenerateKillingHorizon4`, pulls back
   `distortedExtremalKerrMetric4 a₀ N q` away from the poles, and glues via `stereoTransition4`.
2. **Single-multipole all-16-component electric spin-2 leading-difference realization**: For every
   `n ≥ 2` and `c ∈ ℝ`, the smooth horizon-identity diffeomorphism `Φ = dekToGaussianNull4 n c`
   (`Φ|_H = id`, `DΦ|_H = I`) pulls back the single-multipole vacuum metric `q_single = c δ_{·, n}`
   to a two-sided pure-vacuum `κ = 0` horizon metric `G_GN` whose boost-weighted leading difference
   against ingoing extremal Kerr matches `nhekSpin2EigenPert4 a₀ n (-2c / (n(n - 1))) 0` on all 16
   components `(μ, ν : Fin 4)`.
3. **Equatorial-reflection twin isometry**: `equatorialReflect4` (`(v, r, y, φ) ↦ (v, r, -y, φ)`,
   `det = -1`) is an exact global `C^∞` isometry between `q` and `parityFlipMultipoles q`
   (`q'_n = (-1)^n q_n`).
4. **Unmarked oriented local `C^m` (`2 ≤ m ≤ ∞`) non-isometry on `S²`**: Whenever `q` and `q'`
   differ on `Icc 2 N`, no unmarked orientation-preserving local `C^m` isometry exists on either
   chart `b : Bool` around any horizon point `z₀` (`z₀ 1 = 0`, including North and South poles).
5. **Unmarked general (unoriented) local `C^m` (`2 ≤ m ≤ ∞`) non-isometry on `S²`**: Whenever
   `q ≠ q'` and `q ≠ parityFlipMultipoles q'` on `Icc 2 N`, no unmarked local `C^m`
   (orientation-preserving or orientation-reversing) isometry exists between charts `b₁, b₂ : Bool`
   around any horizon point `z₀` (`z₀ 1 = 0`, including North and South poles). -/
theorem extremal_kerr_all_multipole_s2_vacuum_and_unmarked_nonisometry
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) (q : ℕ → ℝ) :
    (∃ r_star : ℝ, 0 < r_star ∧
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
          distortedExtremalKerrPolarMetric4 true a₀ N q z)) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ c : ℝ,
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
          (𝓝 (nhekSpin2EigenPert4 a₀ n c₁ 0 (mkVec4 0 1 y 0) μ ν)))) ∧
    IsLocalIsometry4 (⊤ : ℕ∞)
      (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrMetric4 a₀ N (parityFlipMultipoles q))
      (distortedExtremalKerrDomain4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N (parityFlipMultipoles q))
      equatorialReflect4 ∧
    (∀ (b : Bool) {m : ℕ∞}, (2 : ℕ∞) ≤ m →
      ∀ {q' : ℕ → ℝ}, (∃ n ∈ Finset.Icc 2 N, q n ≠ q' n) →
      ∀ {z₀ : Vec4}, z₀ 1 = 0 →
      ∀ {U₁ U₂ : Set Vec4}, z₀ ∈ U₁ →
        U₁ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q →
        U₂ ⊆ distortedExtremalKerrPolarDomain4 b a₀ N q' →
      ∀ ψ : Vec4 → Vec4,
        ¬ IsLocalOrientedIsometry4 m
            (distortedExtremalKerrPolarMetric4 b a₀ N q)
            (distortedExtremalKerrPolarMetric4 b a₀ N q') U₁ U₂ ψ) ∧
    (∀ (b₁ b₂ : Bool) {m : ℕ∞}, (2 : ℕ∞) ≤ m →
      ∀ {q' : ℕ → ℝ},
        (∃ n ∈ Finset.Icc 2 N, q n ≠ q' n) →
        (∃ n ∈ Finset.Icc 2 N, q n ≠ (-1 : ℝ) ^ n * q' n) →
      ∀ {z₀ : Vec4}, z₀ 1 = 0 →
      ∀ {U₁ U₂ : Set Vec4}, z₀ ∈ U₁ →
        U₁ ⊆ distortedExtremalKerrPolarDomain4 b₁ a₀ N q →
        U₂ ⊆ distortedExtremalKerrPolarDomain4 b₂ a₀ N q' →
      ∀ ψ : Vec4 → Vec4,
        ¬ IsLocalIsometry4 m
            (distortedExtremalKerrPolarMetric4 b₁ a₀ N q)
            (distortedExtremalKerrPolarMetric4 b₂ a₀ N q') U₁ U₂ ψ) :=
  ⟨exists_polarCollar_distortedExtremalKerr ha₀ N q,
   fun {_} hn c =>
    let h := distortedExtremalKerr_gaussianNull_all16_spin2_realization ha₀ hn c
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
   isLocalIsometry4_equatorialReflect4_dek ha₀ N q,
   fun b _ hm _ hne _ hz₀ _ _ hz₀_mem hU₁ hU₂ ψ =>
    distortedExtremalKerrPolarMetric4_not_oriented_unmarked_isometric
      b hm ha₀ hN hne hz₀ hz₀_mem hU₁ hU₂ ψ,
   fun b₁ b₂ _ hm _ hne hne_flip _ hz₀ _ _ hz₀_mem hU₁ hU₂ ψ =>
    distortedExtremalKerrPolarMetric4_not_unmarked_isometric
      b₁ b₂ hm ha₀ hN hne hne_flip hz₀ hz₀_mem hU₁ hU₂ ψ⟩

end TruthMines.BlackHoleUniqueness
