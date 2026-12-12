import TruthMines.Frontier
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.SupercriticalForcedGlobalRegularity

/-!
# Named Questions and Frontier for Energy-Supercritical Forced `K = ∞` Viscous Obukhov Dynamics

This module registers for `#frontier` two settled pure-kernel theorems and one open frontier
conjecture on **energy-supercritical forced** infinite-shell (`K = ∞`) viscous Obukhov shell
dynamics (`arXiv:2605.13827v1` Eq. (2)) with **arbitrary-sign** initial data `X₀ ∈ 𝒞^∞ ∩ ℓ²`
(cf. Stan Palasek, *Finite-time blow-up in an elementary model of the 3D Navier–Stokes equations*,
`arXiv:2605.13827v1`, May 2026; Alexander Kiselev and Andrej Zlatoš, *On discrete models of the
Euler equation*, *Int. Math. Res. Not.* (38):2315–2339, 2005, `arXiv:math/0507129`; Sam Looi `[16]`;
Peter Constantin, Mihaela Ignatova, and Vlad Vicol, `arXiv:2609.20803`; Alexey Cheskidov, Mimi Dai,
and Stan Palasek, `arXiv:2609.26790v1`):

1. **Settled — Energy-Supercritical (`2 < α < 3`) Gevrey, Real-Analytic, and Band-Limited Forced
   `K = ∞` Global `[0, ∞)` Regularity on Standard Dyadic Scales (`N_k = λ^k`, `λ > 1`)**
   (`DyadicSupercriticalGevreyAndAnalyticForcedGlobalRegularity`):
   advances Palasek's Figure 1 Footnote `*` smooth-forcing problem (`arXiv:2605.13827v1`, p. 3) in
   the energy-supercritical regime `2 < α < 3` (where `N_{k-1}^α ≫ N_k^2` exceeds viscous damping
   and Looi `[16]` handled the unforced case `f ≡ 0`):
   - **Super-threshold Gevrey-`γ` forcing (`2 < α < 3`, `2 α - 4 < γ`)**: proves global `[0, ∞)`
     existence, uniqueness in `L^∞_{loc}([0, ∞); 𝒞^{α + 1})`, and `𝒞^∞` regularity for any
     continuous locally `𝒞^∞` force satisfying `f_m(t) ≤ M_g(T) exp(-κ_T (λ^m)^γ)` with
     `2 α - 4 < γ` (`α < 2 + γ / 2`; in particular any `γ > 1` covers all `2 < α ≤ 5 / 2`, and any
     `γ ≥ 2` covers all `2 < α < 3`);
   - **Fourier-real-analytic forcing (`2 < α < 5 / 2`, `γ = 1`)**: proves global `[0, ∞)`
     existence, uniqueness, and `𝒞^∞` regularity under `|f_k(t)| ≤ M_f(T) exp(-κ_T λ^k)`;
   - **Band-limited continuous forcing (`2 < α < 3`)**: proves global `[0, ∞)` existence,
     uniqueness, and `𝒞^∞` regularity for every continuous force with `f_k(t) = 0` for `k ≥ K_f`
     and `|f_k(t)| ≤ M_low(T)` for `k < K_f`, together with unconditional instantaneous high-shell
     two-sided Gaussian-in-frequency decay `|X_k(t)| ≤ √(2 E_t) exp(-(ν t / 4) (λ^k)^2)` for every
     `t > 0` and all `k ≥ k_*(t)`.
2. **Settled — Energy-Supercritical Gevrey and Real-Analytic Forced `K = ∞` Global `[0, ∞)`
   Regularity Inside Palasek's Double-Exponential Forced Blow-Up Strip (`N_k = N₀^(b^k)`,
   `2 b < α`)** (`DoubleExpBlowupStripGevreyAndRealAnalyticForcedGlobalRegularity`):
   strictly inside the supercritical double-exponential strip `2 b < α` (`1 < b < α / 2`, where
   Palasek's Theorem 1.3 constructs `𝒞^∞`-forced finite-time blow-up):
   - **Super-threshold Gevrey-`γ` forcing (`2 b < α < 2 b + 1`, `(2 α - 2) / b - 2 < γ`)**: proves
     unique global `[0, ∞)` `𝒞^∞` solutions under `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k^γ)`;
   - **Fourier-real-analytic forcing (`2 b < α < (3 b) / 2 + 1`, `γ = 1`)**: proves unique global
     `[0, ∞)` `𝒞^∞` solutions under `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k)`, covering the **entire**
     Palasek forced blow-up strip `1 < b < α / 2` whenever `2 < α ≤ 5 / 2` and ruling out
     finite-time `𝒞^{α + 1}` blow-up from `𝒞^∞ ∩ ℓ²` data under any real-analytic force in that
     strip.
3. **Open Frontier Question (`DyadicObukhovSupercriticalSmoothForcingConjecture`)**:
   - The remaining energy-supercritical general `𝒞^∞`-forcing case (`2 < α ≤ 5 / 2`, including
     sub-threshold Gevrey forcing `0 < γ ≤ 2 α - 4` and non-Gevrey `𝒞^∞` forcing) of Palasek's
     Figure 1 Footnote `*` conjecture on `N_k = λ^k` (`λ > 1`).

**Why supercritical forced regularity does not follow from unforced (`f ≡ 0`) regularity**: in the
supercritical regime (`θ = 2 α - 4 > 0` on `λ^m`; `θ = (2 α - 2) / b - 2 > 0` on `N₀^(b^m)`), the
Duhamel exponent across `0 ≤ σ ≤ t ≤ T` is `μ_m(σ) - μ_m(t) ≤ -(ν / 2) N_m^2 (t - σ) + A_m` with
`A_m ≤ C_A N_m^θ → +∞`. When `f ≡ 0`, there is no `∫_0^t` source integral, and on `[δ₀, T]` the
initial datum at `σ = 0` enjoys fixed positive damping `-(ν δ₀ / 2) N_m^2` dominating `C_A N_m^θ`
for `θ < 2`. Under sustained external forcing `f_m(σ)`, forcing injected at `σ → t⁻` has
**vanishing viscous damping time `t - σ → 0⁺`** yet undergoes the full super-exponential cascade
amplification `exp(+A_m) = exp(C_A N_m^θ)`, which only super-threshold Gevrey decay `γ > θ`
absorbs uniformly across `0 ≤ σ ≤ t ≤ T`.

Note: `α ∈ [1, 5 / 2]` denotes the 3D-motivated intermittency parameter range of the discrete
Obukhov shell ODE (`arXiv:2605.13827v1` §1.1); all theorems here concern the discrete `K = ∞` shell
ODE system and carry no direct implication for the 3D Navier–Stokes PDE. Uniqueness on every
compact interval `[0, T]` against any competitor `Y` satisfying a uniform `L^∞([0, T]; 𝒞^{α + 1})`
bound ensures that any local `C¹` solution `Y` on `[0, T_*)` uniformly bounded in `𝒞^{α + 1}` on
every `[0, T] ⊂ [0, T_*)` coincides with `X`, precluding finite-time blow-up in any `𝒞^s`
(`s ≥ α + 1`; cf. Palasek Definition 1.2).
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

/-! ## Settled advances on energy-supercritical forced `K = ∞` viscous Obukhov dynamics -/

/-- **Energy-Supercritical (`2 < α < 3`) Gevrey, Real-Analytic, and Band-Limited Forced `K = ∞`
Global `[0, ∞)` Regularity on Standard Dyadic Scales (`N_k = λ^k`, `λ > 1`, Arbitrary-Sign Data)**:
on the classical Obukhov frequency sequence `dyadicScale lam hlam` (`N_k = λ^k`, `λ > 1`) of
Palasek (`arXiv:2605.13827v1` §1.1 & Figure 1 Footnote `*`), for arbitrary-sign initial data
`X₀ ∈ 𝒞^∞ ∩ ℓ²`:
1. Across `2 < α < 3`, every continuous locally `𝒞^∞` force with high-shell Gevrey-`γ` upper bound
   `f_m(t) ≤ M_g(T) exp(-κ_T (λ^m)^γ)` satisfying **`2 * α - 4 < γ`** (`m ≥ K_f(T)`) admits a
   unique global `[0, ∞)` `𝒞^∞` `K = ∞` solution (uniqueness holding against every `C¹` competitor
   uniformly bounded in `𝒞^{α + 1}` on `[0, T]`);
2. Across `2 < α < 5 / 2`, every continuous Fourier-real-analytic force
   `|f_k(t)| ≤ M_f(T) exp(-κ_T λ^k)` (`κ_T > 0`) admits a unique global `[0, ∞)` `𝒞^∞` `K = ∞`
   solution;
3. Across `2 < α < 3`, every continuous band-limited force (`f_k(t) = 0` for `k ≥ K_f` and
   `|f_k(t)| ≤ M_low(T)` for `k < K_f`) admits a unique global `[0, ∞)` `𝒞^∞` `K = ∞` solution
   satisfying at every `t > 0` a finite kinetic-energy bound `HasInfiniteShellEnergyBound E_t (X t)`
   (`E_t ≥ E₀`) and unconditional high-shell two-sided Gaussian-in-frequency decay
   `|X_k(t)| ≤ √(2 E_t) exp(-(ν t / 4) (λ^k)^2)` for all `k ≥ k_*(t)`. -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "dyadic model" "2605.13827" "Stan Palasek" "supercritical Gevrey forcing"]
def DyadicSupercriticalGevreyAndAnalyticForcedGlobalRegularity : Prop :=
  (∀ {lam ν α E₀ : ℝ} (hlam : 1 < lam),
    0 < ν → 2 < α → α < 3 → 0 ≤ E₀ →
    let S := dyadicScale lam hlam
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∀ σ > (0 : ℝ), ∃ M_f ≥ (0 : ℝ),
        ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, shellBesovTerm S σ (f t) k ≤ M_f) →
      (∀ T > (0 : ℝ), ∃ (K_f : ℕ) (M_g κ γ : ℝ),
        0 ≤ M_g ∧ 0 < κ ∧ 2 * α - 4 < γ ∧
          ∀ t ∈ Set.Icc 0 T, ∀ m ≥ K_f,
            f t m ≤ M_g * Real.exp (-κ * (S.N m) ^ γ)) →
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
    0 < ν → 2 < α → α < 5 / 2 → 0 ≤ E₀ →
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
    0 < ν → 2 < α → α < 3 → 0 ≤ E₀ →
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
        (∀ t > (0 : ℝ), ∃ E_t ≥ E₀,
          HasInfiniteShellEnergyBound E_t (X t) ∧
          ∃ k_star : ℕ, ∀ k ≥ k_star,
            |X t k| ≤ Real.sqrt (2 * E_t) * Real.exp (-(ν * t / 4) * (S.N k) ^ 2)) ∧
        (∀ (T : ℝ) (Y : ℝ → ℕ → ℝ), 0 ≤ T →
          (∀ k : ℕ, Y 0 k = X₀ k) →
          (∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            HasDerivAt (fun τ => Y τ k) (obukhovInfinitePhysicalRHS S ν α (Y t) (f t) k) t) →
          (∃ B_Y ≥ (0 : ℝ), ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ,
            shellBesovTerm S (α + 1) (Y t) k ≤ B_Y) →
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, Y t k = X t k))

theorem dyadicSupercriticalGevreyAndAnalyticForcedGlobalRegularity_proved :
    DyadicSupercriticalGevreyAndAnalyticForcedGlobalRegularity := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam ν α E₀ hlam hν hα2 hα3 hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_loc hf_up
    rcases dyadic_supercritical_gevrey_forced_global_unique_smooth_solution
      hlam hν hα2 hα3 hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_loc hf_up with
      ⟨X, h0, hc, hode, hsm, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩
  · intro lam ν α E₀ hlam hν hα2 hα52 hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_an
    rcases dyadic_supercritical_real_analytic_forced_global_unique_smooth_solution
      hlam hν hα2 hα52 hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_an with
      ⟨X, h0, hc, hode, hsm, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩
  · intro lam ν α E₀ hlam hν hα2 hα3 hE₀ _S K_f X₀ f hX₀_sm hX₀_en hf_cont hf_band hf_low
    exact dyadic_supercritical_band_limited_forced_global_regularity_and_gaussian_smoothing
      hlam hν hα2 hα3 hE₀ K_f X₀ f hX₀_sm hX₀_en hf_cont hf_band hf_low

/-- **Energy-Supercritical Gevrey (`2 * b < α < 2 * b + 1`, `(2 * α - 2) / b - 2 < γ`) and
Fourier-Real-Analytic (`2 * b < α < (3 * b) / 2 + 1`) Forced `K = ∞` Global Regularity Inside
Palasek's Double-Exponential Blow-Up Strip (`N_k = N₀^(b^k)`, `2 * b < α`)**:
strictly inside the supercritical double-exponential strip `2 * b < α` (`1 < b < α / 2`, where
Palasek's Theorem 1.3 constructs `𝒞^∞`-forced finite-time blow-up) on `doubleExpScale N₀ b hN₀ hb`
(`N₀ > 1, b > 1`), for arbitrary-sign `X₀ ∈ 𝒞^∞ ∩ ℓ²`:
1. Whenever `2 * b < α < 2 * b + 1`, every continuous Gevrey-`γ` force
   `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k^γ)` with **`(2 * α - 2) / b - 2 < γ`** admits a unique global
   `[0, ∞)` `𝒞^∞` `K = ∞` solution;
2. Whenever `2 * b < α < (3 * b) / 2 + 1` (which covers the **entire** forced blow-up strip
   `1 < b < α / 2` whenever `2 < α ≤ 5 / 2`), every continuous Fourier-real-analytic force
   `|f_k(t)| ≤ M_f(T) exp(-κ_T N_k)` (`κ_T > 0`) admits a unique global `[0, ∞)` `𝒞^∞` `K = ∞`
   solution, ruling out finite-time `𝒞^{α + 1}` blow-up from `𝒞^∞ ∩ ℓ²` initial data under any
   real-analytic force in that strip. -/
@[open_question, search_keys "Navier-Stokes" "Obukhov shell model" "2605.13827" "2609.20803" "double-exponential blow-up strip" "analytic forcing obstruction"]
def DoubleExpBlowupStripGevreyAndRealAnalyticForcedGlobalRegularity : Prop :=
  (∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 2 * b < α → α < 2 * b + 1 → 0 ≤ E₀ →
    let S := doubleExpScale N₀ b hN₀ hb
    ∀ (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ),
      InShellSmooth S X₀ →
      HasInfiniteShellEnergyBound E₀ X₀ →
      (∀ k : ℕ, Continuous (fun t => f t k)) →
      (∀ T > (0 : ℝ), ∃ (M_f κ γ : ℝ),
        0 ≤ M_f ∧ 0 < κ ∧ (2 * α - 2) / b - 2 < γ ∧
          ∀ t ∈ Set.Icc 0 T, ∀ k : ℕ, |f t k| ≤ M_f * Real.exp (-κ * (S.N k) ^ γ)) →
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
  (∀ {N₀ b ν α E₀ : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b),
    0 < ν → 2 * b < α → α < (3 * b) / 2 + 1 → 0 ≤ E₀ →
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

theorem doubleExpBlowupStripGevreyAndRealAnalyticForcedGlobalRegularity_proved :
    DoubleExpBlowupStripGevreyAndRealAnalyticForcedGlobalRegularity := by
  refine ⟨?_, ?_⟩
  · intro N₀ b ν α E₀ hN₀ hb hν hα_sup hα_lt hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_gev
    rcases doubleExp_supercritical_gevrey_forced_global_unique_smooth_solution
      hN₀ hb hν hα_sup hα_lt hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_gev with
      ⟨X, h0, hc, hode, hsm, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩
  · intro N₀ b ν α E₀ hN₀ hb hν hα_sup hα_an hE₀ _S X₀ f hX₀_sm hX₀_en hf_cont hf_an
    rcases doubleExp_supercritical_real_analytic_forced_global_unique_smooth_solution
      hN₀ hb hν hα_sup hα_an hE₀ X₀ f hX₀_sm hX₀_en hf_cont hf_an with
      ⟨X, h0, hc, hode, hsm, _, _, huniq⟩
    exact ⟨X, h0, hc, hode, hsm, huniq⟩

/-! ## Open frontier question -/

/-- **Open Frontier Question (Palasek `arXiv:2605.13827v1` Fig. 1 Footnote `*`, Energy-Supercritical
General `𝒞^∞`-Forcing Remainder `2 < α ≤ 5 / 2` on Standard Dyadic Scales `N_k = λ^k`)**:
since `DyadicSupercriticalGevreyAndAnalyticForcedGlobalRegularity` establishes global `[0, ∞)` `𝒞^∞`
regularity on `N_k = λ^k` (`λ > 1`) for Fourier-real-analytic forcing across `2 < α < 5 / 2`, for
super-threshold Gevrey-`γ` forcing (`γ > 2 α - 4`) across `2 < α < 3`, and for all band-limited
continuous forces across `2 < α < 3`, does global `[0, ∞)` `𝒞^∞` regularity hold on `N_k = λ^k`
across `2 < α ≤ 5 / 2` for general continuous locally uniformly `𝒞^∞` forcing `f` (including
sub-threshold Gevrey forcing `0 < γ ≤ 2 α - 4` and non-Gevrey `𝒞^∞` forcing)? -/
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

#frontier

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
