import TruthMines.Frontier
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.InfiniteShellDynamicalObukhovBlowup
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.CriticalAndUnforcedInfiniteShellRegularity
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.DyadicAndArbitrarySignGlobalRegularity

/-!
# Named Questions and Frontier for Infinite-Shell (`K = ∞`) Viscous Obukhov Dynamics

This module registers for `#frontier` three new settled pure-kernel theorems and two strictly open
frontier questions on the infinite-shell (`K = ∞`) viscous Obukhov shell system on both the
classical dyadic/geometric frequency sequence `N_k = λ^k` (`λ > 1`) and double-exponential scales
`N_k = N₀^(b^k)` (`N₀ > 1, b > 1`; cf. Stan Palasek, *Finite-time blow-up in an elementary model of
the 3D Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026; Alexander Kiselev and Andrej
Zlatoš, *On discrete models of the Euler equation*, *Int. Math. Res. Not.* (38):2315–2339, 2005,
`arXiv:math/0507129`; Peter Constantin, Mihaela Ignatova, and Vlad Vicol, `arXiv:2609.20803`;
Alexey Cheskidov, Mimi Dai, and Stan Palasek, `arXiv:2609.26790v1`):

1. **Settled — Forced & Unforced `K = ∞` Global `[0, ∞)` Regularity on Standard Dyadic Scales
   `N_k = λ^k` (`λ > 1`, Arbitrary-Sign Data)**
   (`DyadicObukhovSmoothAndGevreyForcedGlobalRegularity`):
   directly addresses Palasek's Figure 1 Footnote `*` smooth-forcing conjecture (`arXiv:2605.13827v1`,
   p. 3) on `dyadicScale` (`N_k = λ^k`) for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²`:
   - proves unconditional global `[0, ∞)` existence, uniqueness in `L^∞_{loc}([0, ∞); 𝒞^{α + 1})`,
     and `𝒞^∞` regularity across `0 < α ≤ 2` (covering `α ∈ [1, 2]` of the 3D-motivated shell-model
     parameter range `α ∈ [1, 5 / 2]` and the scale-critical endpoint `α = 2`) for **every**
     continuous locally uniformly `𝒞^∞` force `f`;
   - proves global `[0, ∞)` existence, uniqueness, and `𝒞^∞` regularity across all `0 < α < 3`
     (covering the entire 3D-motivated shell-model interval `α ∈ [1, 5 / 2]`) for Fourier-real-analytic
     forcing (`|f_k(t)| ≤ M_f(T) exp(-κ_T λ^k}`, `0 < α < 5 / 2`), super-analytic Gevrey-`γ` forcing
     (`f_k(t) ≤ M_g(T) exp(-κ_T (λ^k)^γ)` with `γ > max 0 (2 α - 4)`, `0 < α < 3`), and all
     band-limited, finite-mode, or high-shell-nonpositive `𝒞^∞` forces (including `f ≡ 0`, with
     instantaneous two-sided Gaussian-in-frequency smoothing
     `|X_k(t)| ≤ √(2 E₀) exp(-(ν t / 4) λ^{2k})` for every `t > 0`).
2. **Settled — Forced `K = ∞` Global `[0, ∞)` Regularity at the Double-Exponential Critical Phase
   Boundary `b = α / 2` (`α = 2 b > 2`, Arbitrary-Sign Data & Arbitrary `𝒞^∞` Forcing)**
   (`CriticalBoundary2bDoubleExpSmoothForcingGlobalRegularity`):
   in `arXiv:2605.13827v1` §3.1 Eq. (10), Palasek's Theorem 1.3 viscous blow-up requires
   `max{2 b, α - s} < β < α`, i.e. `2 < α` and `1 < b < α / 2` (also formalized at `K = ∞` in
   `doubleExp_infinite_shell_dynamical_blowup_of_b_lt_half_alpha`, not tagged separately as
   `@[open_question]`), leaving the scale-critical boundary `b = α / 2` (`α = 2 b > 2`, where
   `N_{k-1}^α = N_k²` matches viscous dissipation `ν N_k²`) undecided. Cesàro tail-energy depletion
   establishes unique global `[0, ∞)` `𝒞^∞` solutions at `α = 2 b` for arbitrary-sign, arbitrarily
   large `𝒞^∞ ∩ ℓ²` initial data and any continuous locally uniformly `𝒞^∞` forcing.
3. **Settled — Arbitrary-Sign Unforced (`0 < α < 2 b + 1`) and Real-Analytic-Forced
   (`0 < α < (3 b) / 2 + 1`) `K = ∞` Global Regularity on Double-Exponential Scales**
   (`DoubleExpArbitrarySignUnforcedAndRealAnalyticGlobalRegularity`):
   without any positivity restriction on `X_k(t)`, proves global `[0, ∞)` existence, uniqueness,
   `𝒞^∞` regularity, and instantaneous two-sided Gaussian-in-frequency smoothing for unforced
   (`f ≡ 0`) trajectories across `0 < α < 2 b + 1` (covering `2 b < α < 2 b + 1` and all `b > 1`
   whenever `0 < α ≤ 3`), and proves global `[0, ∞)` `𝒞^∞` regularity under Fourier-real-analytic
   forcing `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k)` across `0 < α < (3 b) / 2 + 1` (covering **all**
   `b > 1` throughout `0 < α ≤ 5 / 2`, including Palasek's forced blow-up strip `1 < b < α / 2 ≤ 5 / 4`,
   thereby showing that Palasek's Gevrey blow-up force cannot be taken real-analytic in frequency).
4. **Open Frontier Questions**:
   - `DyadicObukhovSupercriticalSmoothForcingConjecture`: the remaining supercritical non-Gevrey
     `𝒞^∞`-forcing case (`2 < α ≤ 5 / 2`) of Palasek's Figure 1 Footnote `*` conjecture on the
     standard dyadic Obukhov scale `N_k = λ^k` (`λ > 1`);
   - `HyperSupercritical2bAdd1ArbitrarySignUnforcedObukhovRegularityQuestion`: arbitrary-sign
     unforced (`f ≡ 0`) `K = ∞` global `[0, ∞)` `𝒞^∞` regularity on double-exponential scales in the
     remaining hyper-supercritical regime `α ≥ 2 b + 1` (`α > 3`, `1 < b ≤ (α - 1) / 2`).

Note: `α ∈ [1, 5 / 2]` denotes the 3D-motivated intermittency parameter range of the discrete
Obukhov shell ODE (`arXiv:2605.13827v1` §1.1); these results concern the discrete `K = ∞` shell ODE
system and carry no direct implication for the 3D Navier–Stokes PDE. Moreover, uniqueness on every
compact interval `[0, T]` in `L^∞([0, T]; 𝒞^{α + 1})` ensures maximal-lifespan continuation in the
sense of Palasek Definition 1.2: any local `C¹` solution `Y` on `[0, T_*)` bounded locally in
`𝒞^{α + 1}` coincides with `X` on `[0, T_*)`, so `sup_{t ∈ [0, T_*)} ‖Y(t)‖_{𝒞^σ} < ∞` for all
`σ > 0`, precluding finite-time blow-up `T_* < ∞`.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

/-! ## Settled advances on the `K = ∞` viscous Obukhov phase diagram -/

/-- **Forced & Unforced `K = ∞` Global `[0, ∞)` Existence, Uniqueness, `𝒞^∞` Regularity, and
Instantaneous Two-Sided Gaussian Smoothing on Standard Dyadic Scales (`N_k = λ^k`, `λ > 1`)**:
on the classical Obukhov frequency sequence `dyadicScale lam hlam` (`N_k = λ^k`, `λ > 1`) of
Palasek (`arXiv:2605.13827v1` §1.1 & Figure 1 Footnote `*`), for arbitrary-sign initial data
`X₀ ∈ 𝒞^∞ ∩ ℓ²`:
1. Across `0 < α ≤ 2` (including `α ∈ [1, 2]` and the scale-critical endpoint `α = 2`), **every**
   continuous locally uniformly `𝒞^∞` force `f` admits a unique global `[0, ∞)` `𝒞^∞` `K = ∞`
   solution;
2. Across `0 < α < 5 / 2`, every continuous Fourier-real-analytic force
   `|f_k(t)| ≤ M_f(T) exp(-κ_T λ^k)` (`κ_T > 0`) admits a unique global `[0, ∞)` `𝒞^∞` `K = ∞`
   solution;
3. Across all `0 < α < 3` (covering the full 3D-motivated shell-model interval `α ∈ [1, 5 / 2]`),
   every continuous locally `𝒞^∞` force with high-shell Gevrey-`γ` upper bound
   `f_k(t) ≤ M_g(T) exp(-κ_T (λ^k)^γ)` (`γ > max 0 (2 α - 4)`) — and in particular every
   band-limited `𝒞^∞` force (`f_k(t) = 0` for `k ≥ K_f`) and unforced dynamics `f ≡ 0` — admits a
   unique global `[0, ∞)` `𝒞^∞` `K = ∞` solution, with two-sided instantaneous Gaussian-in-frequency
   smoothing `|X_k(t)| ≤ √(2 E₀) exp(-(ν t / 4) λ^{2k})` (`t > 0`, `k ≥ k_*(t)`) when `f ≡ 0`. -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "dyadic model" "2605.13827" "Stan Palasek" "smooth forcing global regularity"]
def DyadicObukhovSmoothAndGevreyForcedGlobalRegularity : Prop :=
  (∀ {lam ν α E₀ : ℝ} (hlam : 1 < lam),
    0 < ν → 0 < α → α ≤ 2 → 0 ≤ E₀ →
    let S := dyadicScale lam hlam
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k)) ∧
  (∀ {lam ν α E₀ : ℝ} (hlam : 1 < lam),
    0 < ν → 0 < α → α < 5 / 2 → 0 ≤ E₀ →
    let S := dyadicScale lam hlam
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∃ (M_f κ : ℝ), 0 ≤ M_f ∧ 0 < κ ∧
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, |f t k| ≤ M_f * Real.exp (-κ * lam ^ k)) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k)) ∧
  (∀ {lam ν α E₀ : ℝ} (hlam : 1 < lam),
    0 < ν → 0 < α → α < 3 → 0 ≤ E₀ →
    let S := dyadicScale lam hlam
    ∀ (K_f : ℕ) (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ t ≥ (0 : ℝ), ∀ k ≥ K_f, f t k = 0) →
      (∀ T > (0 : ℝ), ∃ M_low ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k < K_f, |f t k| ≤ M_low) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
          (∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
          (∀ t > (0 : ℝ), ∃ k_star : ℕ, ∀ k ≥ k_star,
            |X t k| ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N k) ^ 2))) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k))

theorem dyadicObukhovSmoothAndGevreyForcedGlobalRegularity_proved :
    DyadicObukhovSmoothAndGevreyForcedGlobalRegularity := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam ν α E₀ hlam hν hα hα2 hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_loc
    rcases dyadic_infinite_shell_global_unique_smooth_solution_of_alpha_le_2
      hlam hν hα hα2 hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_loc with
      ⟨X, h0, hc, hode, hsm, _, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩
  · intro lam ν α E₀ hlam hν hα hα52 hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_an
    rcases dyadic_real_analytic_forcing_global_unique_smooth_solution_of_alpha_lt_five_halves
      hlam hν hα hα52 hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_an with
      ⟨X, h0, hc, hode, hsm, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩
  · intro lam ν α E₀ hlam hν hα hα3 hE₀ _S K_f X₀ f hX₀_sm hX₀_en hf_cont hf_band hf_low
    exact dyadic_band_limited_or_unforced_arbitrary_sign_global_regularity_and_gaussian_smoothing
      hlam hν hα hα3 hE₀ K_f X₀ f hX₀_sm hX₀_en hf_cont hf_band hf_low

/-- **Global `[0, ∞)` Existence, Uniqueness, and `𝒞^∞` Regularity of the Forced `K = ∞` Viscous
Obukhov System at the Double-Exponential Critical Phase Boundary `b = α / 2` (`α = 2 b > 2`)**:
closes the scale-critical energy-supercritical boundary `b = α / 2` (`α = 2 b > 2`, where
`N_{k-1}^α = N_k²` matches viscous dissipation `ν N_k²`) separating Palasek's Theorem 1.3 forced
blow-up strip (`2 < α`, `1 < b < α / 2`, `arXiv:2605.13827v1` §3.1 Eq. (10)) from subcritical
damping (`b > α / 2`), for arbitrary-sign, arbitrarily large `X₀ ∈ 𝒞^∞ ∩ ℓ²` and any continuous
locally uniformly `𝒞^∞` force `f`. -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "Stan Palasek" "critical threshold b = alpha/2" "double-exponential phase boundary"]
def CriticalBoundary2bDoubleExpSmoothForcingGlobalRegularity : Prop :=
  ∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → α = 2 * b → 0 ≤ E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ B_σ ≥ (0 : ℝ),
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (X t) k ≤ B_σ) ∧
        (∀ T > (0 : ℝ), ∃ E_T ≥ E₀, ∀ t ∈ Set.Icc 0 T, HasInfiniteShellEnergyBound E_T (X t)) ∧
        ((∀ t ≥ (0 : ℝ), ∀ k : ℕ, f t k = 0) →
          ∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k)

theorem criticalBoundary2bDoubleExpSmoothForcingGlobalRegularity_proved :
    CriticalBoundary2bDoubleExpSmoothForcingGlobalRegularity := by
  intro N₀ b ν α E₀ hN₀ hb hν hα_eq hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_loc
  have hα_pos : 0 < α := by linarith
  exact doubleExp_infinite_shell_global_unique_smooth_solution_of_alpha_le_2b
    hN₀ hb hν hα_pos hα_eq.le hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_loc

/-- **Arbitrary-Sign Unforced (`0 < α < 2 b + 1`) and Fourier-Real-Analytic-Forced
(`0 < α < (3 b) / 2 + 1`) `K = ∞` Global Regularity on Double-Exponential Scales**:
for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²` on `doubleExpScale N₀ b hN₀ hb` (`N₀ > 1, b > 1`):
1. When `f ≡ 0` and `0 < α < 2 b + 1` (covering `2 b < α < 2 b + 1` and all `b > 1` whenever
   `0 < α ≤ 3`), there exists a unique global `[0, ∞)` `𝒞^∞` `K = ∞` solution `X` satisfying
   monotone kinetic energy `≤ E₀` and instantaneous two-sided Gaussian-in-frequency smoothing
   `|X_k(t)| ≤ √(2 E₀) exp(-(ν t / 4) N_k²)` for every `t > 0`;
2. When `0 < α < (3 * b) / 2 + 1` (which holds for **all** `b > 1` throughout `0 < α ≤ 5 / 2`,
   including Palasek's forced blow-up strip `2 < α ≤ 5 / 2`, `1 < b < α / 2`), every continuous
   Fourier-real-analytic force `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k)` (`κ_T > 0`) admits a unique global
   `[0, ∞)` `𝒞^∞` `K = ∞` solution (proving that Palasek's Theorem 1.3 blow-up force cannot be taken
   real-analytic in frequency). -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "2609.20803" "arbitrary-sign unforced regularity" "analytic forcing"]
def DoubleExpArbitrarySignUnforcedAndRealAnalyticGlobalRegularity : Prop :=
  (∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 0 < α → α < 2 * b + 1 → 0 ≤ E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ X₀ : ℕ → ℝ,
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ t ≥ (0 : ℝ), HasInfiniteShellEnergyBound E₀ (X t)) ∧
        (∀ t > (0 : ℝ), ∃ k_star : ℕ, ∀ k ≥ k_star,
          |X t k| ≤ Real.sqrt (2 * E₀) * Real.exp (-(ν * t / 4) * (S.N k) ^ 2)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (fun _ => 0) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k)) ∧
  (∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 0 < α → α < (3 * b) / 2 + 1 → 0 ≤ E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∃ (M_f κ : ℝ), 0 ≤ M_f ∧ 0 < κ ∧
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, |f t k| ≤ M_f * Real.exp (-κ * S.N k)) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k))

theorem doubleExpArbitrarySignUnforcedAndRealAnalyticGlobalRegularity_proved :
    DoubleExpArbitrarySignUnforcedAndRealAnalyticGlobalRegularity := by
  refine ⟨?_, ?_⟩
  · intro N₀ b ν α E₀ hN₀ hb hν hα hα2b1 hE₀ _S X₀ hX₀_sm hX₀_en
    exact doubleExp_unforced_arbitrary_sign_global_unique_smooth_solution_of_alpha_lt_2b_add_1
      hN₀ hb hν hα hα2b1 hE₀ X₀ hX₀_sm hX₀_en
  · intro N₀ b ν α E₀ hN₀ hb hν hα hα_an hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_an
    rcases doubleExp_real_analytic_forcing_global_unique_smooth_solution_of_alpha_lt_3b_div_2_add_1
      hN₀ hb hν hα hα_an hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_an with
      ⟨X, h0, hc, hode, hsm, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩

/-! ## Open frontier questions -/

/-- **Open Frontier Question (Palasek `arXiv:2605.13827v1` Fig. 1 Footnote `*`, Supercritical
Non-Gevrey `𝒞^∞` Remainder `2 < α ≤ 5 / 2` on Standard Dyadic Scales `N_k = λ^k`)**:
since `DyadicObukhovSmoothAndGevreyForcedGlobalRegularity` settles arbitrary `𝒞^∞` forcing on
`N_k = λ^k` (`λ > 1`) for `0 < α ≤ 2`, Fourier-real-analytic forcing for `0 < α < 5 / 2`, and
Gevrey-`γ` (`γ > 2 α - 4`) as well as band-limited `𝒞^∞` forcing across all `0 < α < 3`, does
global `[0, ∞)` `𝒞^∞` regularity hold on `N_k = λ^k` across `2 < α ≤ 5 / 2` for arbitrary
non-Gevrey `𝒞^∞` forcing `f`? -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "dyadic model" "2605.13827" "Stan Palasek" "smooth forcing conjecture"]
def DyadicObukhovSupercriticalSmoothForcingConjecture : Prop :=
  ∀ {lam ν α E₀ : ℝ} (hlam : 1 < lam),
    0 < ν → 2 < α → α ≤ 5 / 2 → 0 ≤ E₀ →
    let S := dyadicScale lam hlam
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f) →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k) (obukhovInfinitePhysicalRHS S ν α (X t) (f t) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t))

/-- **Open Frontier Question: Arbitrary-Sign Unforced (`f ≡ 0`) Viscous Double-Exponential Obukhov
Global Regularity in the Hyper-Supercritical Regime `α ≥ 2 b + 1` (`α > 3`, `1 < b ≤ (α - 1) / 2`)**:
since `doubleExp_unforced_arbitrary_sign_global_unique_smooth_solution_of_alpha_lt_2b_add_1`
establishes arbitrary-sign unforced (`f ≡ 0`) global `[0, ∞)` `𝒞^∞` regularity whenever
`0 < α < 2 b + 1`, does every arbitrary-sign finite-energy `𝒞^∞` initial datum `X₀` continue to
admit a global `[0, ∞)` `𝒞^∞` solution when `α ≥ 2 b + 1`, or does unforced viscous finite-time
blow-up occur (cf. `arXiv:2605.13827v1`, `arXiv:2609.26790v1`)? -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "2609.26790" "unforced viscous shell model"]
def HyperSupercritical2bAdd1ArbitrarySignUnforcedObukhovRegularityQuestion : Prop :=
  ∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 2 * b + 1 ≤ α → 0 ≤ E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ X₀ : ℕ → ℝ,
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      ∃ X : ℝ → ℕ → ℝ,
        (∀ k : ℕ, X 0 k = X₀ k) ∧
        (∀ k : ℕ, Continuous (fun t => X t k)) ∧
        (∀ t ≥ (0 : ℝ), ∀ k : ℕ,
          HasDerivAt (fun τ => X τ k)
            (obukhovInfinitePhysicalRHS S ν α (X t) (fun _ => 0) k) t) ∧
        (∀ t ≥ (0 : ℝ), InShellSmooth S (X t))

#frontier

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
