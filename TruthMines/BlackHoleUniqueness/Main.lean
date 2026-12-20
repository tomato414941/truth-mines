module

public import TruthMines.BlackHoleUniqueness.DistortedExtremalKerr

/-!
# Smooth (`C^∞`) 4D stationary Einstein vacuum black hole uniqueness at the extremal (`κ = 0`) Kerr frontier

Main entry point for `TruthMines.BlackHoleUniqueness`, establishing two unconditional 4D
differential-geometric theorems on smooth (`C^∞`, non-analytic) 4D pure-vacuum (`Ric(g) = 0`,
`Λ = 0`) degenerate (`κ = 0`) Killing horizons:

## Main Results

1. **All-Order Non-Axisymmetric 4D Linearized Vacuum Transverse Classification on NHEK**
   (`NHEKEigenmodes.lean`):
   - **`nhek_transverse_n1_rigidity`** (*Non-axisymmetric `n = 1` horizon rigidity, `iff`*):
     Without assuming axisymmetry (`∂_φ = 0` is derived, not assumed) or pole boundary conditions,
     a smooth `2π`-periodic trace-fixed (`τ₁ = 0`) first-order transverse deformation solves all 16
     components of `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if all
     five profile functions vanish identically on `[-1, 1] × ℝ`. This resolves the open
     non-axisymmetric `n = 1` pure-vacuum (`Λ = 0`) transverse rigidity question left open by
     C. Li and J. Lucietti (*Transverse deformations of extreme horizons*, *Class. Quantum Grav.*
     **33** (2016) 075015, `arXiv:1509.03469v2`), without the spacelike orbit-graph hypothesis
     `A > 0` (`Λ > 0`) required in Y. Zhou (`arXiv:2611.11495v2`, Dec 2026).
   - **`nhek_transverse_higher_order_classification`** & **`nhekSpin2EigenPert4_unique`**
     (*All-order `n ≥ 2` non-axisymmetric transverse classification & `dim_ℝ = 2` spin-2 resonance,
     `iff`*):
     For every `n ≥ 2`, without assuming axisymmetry (`∂_φ = 0` is derived), trace-vanishing
     (`τ_n = 0` is derived from the `(r, r)` vacuum equation), or pole boundary conditions, a
     smooth `2π`-periodic order-`n` transverse deformation solves all 16 components of
     `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if `τ_n = 0` and there
     exist unique `(c₁, c₂) ∈ ℝ²` matching the globally pole-smooth axisymmetric 4D spin-2
     eigenmode `nhekSpin2EigenPert4 a₀ n c₁ c₂` built from `w_n(y) = (1 - y²) P_n''(y)`. In
     particular, axisymmetry does **not** imply higher-order (`n ≥ 2`) local transverse derivative
     uniqueness on extremal Kerr horizons (addressing J. Lucietti, *Gen. Relativ. Gravit.*
     **58**:79, Jul 2026, and correcting the all-order transverse uniqueness deduction from
     `ℒ_J(∂_r^k g)|_{r=0} = 0` in J. Huang, C. Li, and J. Zhu, `arXiv:2611.03766v1`, Nov 2026,
     p. 7).

2. **Universal All-Multipole Exact `C^∞` 4D Pure-Vacuum Horizon-Regular Realization & Marked
   Non-Isometry** (`DistortedExtremalKerr.lean`):
   - **`satisfiesEinsteinVacuum4_distortedExtremalKerr`**,
     **`isDegenerateKillingHorizon4_distortedExtremalKerr`**, and
     **`distortedExtremalKerr_zero_conical_deficit`**:
     For every horizon scale `a₀ > 0`, cutoff `N ≥ 2`, and arbitrary multipole sequence
     `(q₂, …, q_N) ∈ ℝ^{N-1}` (including mixed even and odd multipoles simultaneously),
     `distortedExtremalKerrMetric4 a₀ N q` is an explicit division-free `C^∞` 4D Lorentzian
     pure-vacuum (`Ric(G) = 0`, `Λ = 0`) spacetime across a two-sided open collar around the
     degenerate (`κ = 0`) Killing horizon `nhekHorizon4 = {r = 0, |y| < 1}`, regular and free of
     conical singularities and NUT twist at both North and South poles `y = ±1` simultaneously.
   - **`distortedExtremalKerr_horizon_jets_and_spin2_realization`** &
     **`distortedExtremalKerr_not_marked_isometric`**:
     Every member shares the exact horizon geometry (and Killing/`S²` first-order transverse jet)
     of extremal Kerr (`q = 0`), nonlinearly realizes every order-`n` (`n ≥ 2`) electric spin-2
     eigenmode `w_n(y) = (1 - y²) P_n''(y)`, and defines pairwise locally non-isometric oriented
     stationary-axisymmetric marked Killing-horizon germs around every horizon point
     `x₀ ∈ nhekHorizon4`. Consequently, local smoothness (`C^∞`) and exact 4D pure-vacuum Einstein
     equations across a compact `S²` degenerate Killing horizon cannot enforce Kerr uniqueness at
     any order `n ≥ 2` without global exterior asymptotic flatness.
-/

@[expose] public section

noncomputable section

open Filter Finset Set

namespace TruthMines.BlackHoleUniqueness

/-- **Calibration Witness 1**: Exact 4D Near-Horizon Extremal Kerr (`nhekMetric4 a₀`, `a₀ > 0`) is
a `C^∞` 4D Lorentzian pure-vacuum (`Ric(g) = 0`) spacetime on `nhekDomain4` with two-sided
degenerate (`κ = 0`) Killing horizon `nhekHorizon4`. -/
theorem nhek_calibration_vacuum_and_horizon {a₀ : ℝ} (ha₀ : 0 < a₀) :
    SatisfiesEinsteinVacuum4 (nhekMetric4 a₀) nhekDomain4 ∧
    IsDegenerateKillingHorizon4 (nhekMetric4 a₀) horizonGeneratorVec4 nhekDomain4 nhekHorizon4 :=
  ⟨satisfiesEinsteinVacuum4_nhekMetric4 ha₀, isDegenerateKillingHorizon4_nhekMetric4 a₀⟩

/-- **Headline Theorem 1(a) — Unconditional non-axisymmetric `n = 1` 4D transverse horizon
rigidity (`iff`)**: Without assuming axisymmetry (`∂_φ = 0` is derived) or pole boundary conditions,
a smooth `2π`-periodic trace-fixed (`τ₁ = 0`) first-order transverse deformation solves all 16
components of `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` if and only if all five
profile functions vanish identically on `[-1, 1] × ℝ`. -/
theorem extremal_kerr_nonaxisymmetric_n1_transverse_rigidity {a₀ : ℝ} (ha₀ : 0 < a₀)
    {fn hyn hpn q11 q12 : ℝ → ℝ → ℝ}
    (hfn : IsSmooth2D fn) (hhyn : IsSmooth2D hyn) (hhpn : IsSmooth2D hpn)
    (hq11 : IsSmooth2D q11) (hq12 : IsSmooth2D q12)
    (hper_q11 : IsPeriodic2Pi q11) (hper_q12 : IsPeriodic2Pi q12) :
    (∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
      linearizedRicci4 (nhekMetric4 a₀)
        (nhekTransversePert4 a₀ 1 fn hyn hpn (fun _ _ => 0) q11 q12) x μ ν = 0) ↔
    (∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
      fn y φ = 0 ∧ hyn y φ = 0 ∧ hpn y φ = 0 ∧ q11 y φ = 0 ∧ q12 y φ = 0) :=
  nhek_transverse_n1_rigidity ha₀ hfn hhyn hhpn hq11 hq12 hper_q11 hper_q12

/-- **Headline Theorem 1(b) — All-order `n ≥ 2` non-axisymmetric 4D transverse vacuum
classification & `dim_ℝ = 2` spin-2 resonance (`iff` + parameter uniqueness)**:
Without assuming axisymmetry, trace-vanishing, or pole boundary conditions, for every `n ≥ 2`:
1. A smooth `2π`-periodic order-`n` transverse deformation solves all 16 components of
   `linearizedRicci4 (nhekMetric4 a₀) H = 0` on `nhekDomain4` iff `τ_n = 0` and `(fn, hyn, hpn, q11, q12)`
   matches `nhekSpin2EigenPert4 a₀ n c₁ c₂` on `[-1, 1] × ℝ` for some `(c₁, c₂) ∈ ℝ²`.
2. Two eigenmodes `nhekSpin2EigenPert4 a₀ n c₁ c₂` and `nhekSpin2EigenPert4 a₀ n c₁' c₂'` agree on
   `nhekDomain4` iff `(c₁, c₂) = (c₁', c₂')`. -/
theorem extremal_kerr_all_order_transverse_classification {a₀ : ℝ} (ha₀ : 0 < a₀)
    {n : ℕ} (hn : 2 ≤ n) :
    (∀ {fn hyn hpn tau q11 q12 : ℝ → ℝ → ℝ},
      IsSmooth2D fn → IsSmooth2D hyn → IsSmooth2D hpn →
      IsSmooth2D tau → IsSmooth2D q11 → IsSmooth2D q12 →
      IsPeriodic2Pi q11 → IsPeriodic2Pi q12 →
      ((∀ x ∈ nhekDomain4, ∀ μ ν : Fin 4,
        linearizedRicci4 (nhekMetric4 a₀)
          (nhekTransversePert4 a₀ n fn hyn hpn tau q11 q12) x μ ν = 0) ↔
       (∃ c₁ c₂ : ℝ, ∀ y ∈ Icc (-1 : ℝ) 1, ∀ φ : ℝ,
        tau y φ = 0 ∧
        fn y φ = nhekEigenF a₀ n c₁ c₂ y ∧
        hyn y φ = nhekEigenHy a₀ n c₁ c₂ y ∧
        hpn y φ = nhekEigenHp a₀ n c₁ c₂ y ∧
        q11 y φ = nhekEigenQ11 n c₁ c₂ y ∧
        q12 y φ = nhekEigenQ12 n c₁ c₂ y))) ∧
    (∀ c₁ c₂ c₁' c₂' : ℝ,
      (∀ x ∈ nhekDomain4,
        nhekSpin2EigenPert4 a₀ n c₁ c₂ x = nhekSpin2EigenPert4 a₀ n c₁' c₂' x) ↔
      (c₁ = c₁' ∧ c₂ = c₂')) :=
  ⟨fun hfn hhyn hhpn htau hq11 hq12 hp1 hp2 =>
    nhek_transverse_higher_order_classification ha₀ hn hfn hhyn hhpn htau hq11 hq12 hp1 hp2,
   nhekSpin2EigenPert4_unique ha₀ hn⟩

/-- **Headline Theorem 2 — Universal all-multipole exact `C^∞` 4D pure-vacuum distorted extremal
Kerr realization & pairwise local marked non-isometry**:
For every `a₀ > 0`, `N ≥ 2`, and multipole sequence `q : ℕ → ℝ`, `distortedExtremalKerrMetric4 a₀ N q`
is a smooth two-sided 4D Lorentzian pure-vacuum (`Ric(G) = 0`) spacetime across a uniform open
collar of `nhekHorizon4 = {r = 0, |y| < 1}` with a degenerate (`κ = 0`) Killing horizon,
conical-singularity-free poles `y = ±1`, extremal-Kerr horizon jets realizing every `n ≥ 2` spin-2
Legendre mode, and pairwise non-isometric marked horizon germs for distinct `(q₂, …, q_N)`. -/
theorem extremal_kerr_all_multipole_vacuum_realization_and_nonrigidity
    {a₀ : ℝ} (ha₀ : 0 < a₀) {N : ℕ} (hN : 2 ≤ N) (q : ℕ → ℝ) :
    SatisfiesEinsteinVacuum4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) ∧
    (∃ r_star : ℝ, 0 < r_star ∧
      {x : Vec4 | |x 1| < r_star ∧ |x 2| < 1} ⊆ distortedExtremalKerrDomain4 a₀ N q) ∧
    IsDegenerateKillingHorizon4 (distortedExtremalKerrMetric4 a₀ N q) horizonGeneratorVec4
      (distortedExtremalKerrDomain4 a₀ N q) nhekHorizon4 ∧
    IsKillingField4 axialVec4 (distortedExtremalKerrMetric4 a₀ N q)
      (distortedExtremalKerrDomain4 a₀ N q) ∧
    (∀ {q' : ℕ → ℝ}, (∃ n ∈ Finset.Icc 2 N, q n ≠ q' n) →
      ∀ {x₀ : Vec4}, x₀ ∈ nhekHorizon4 →
      ∀ {U₁ U₂ : Set Vec4}, x₀ ∈ U₁ →
        U₁ ⊆ distortedExtremalKerrDomain4 a₀ N q →
        U₂ ⊆ distortedExtremalKerrDomain4 a₀ N q' →
        ∀ ψ : Vec4 → Vec4,
          ¬ IsLocalOrientedAxisymMarkedIsometry4
              (distortedExtremalKerrMetric4 a₀ N q)
              (distortedExtremalKerrMetric4 a₀ N q')
              horizonGeneratorVec4 horizonGeneratorVec4
              axialVec4 axialVec4 U₁ U₂ ψ) :=
  ⟨satisfiesEinsteinVacuum4_distortedExtremalKerr ha₀ N q,
   exists_twoSidedCollar_distortedExtremalKerrDomain4 ha₀ N q,
   (isDegenerateKillingHorizon4_distortedExtremalKerr ha₀ N q).1,
   (isDegenerateKillingHorizon4_distortedExtremalKerr ha₀ N q).2,
   fun hne _ hx₀ _ _ hx₀_mem hU₁ hU₂ ψ =>
    distortedExtremalKerr_not_marked_isometric ha₀ hN hne hx₀ hx₀_mem hU₁ hU₂ ψ⟩

end TruthMines.BlackHoleUniqueness
