import Mathlib.Analysis.Calculus.MeanValue
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.Defs

/-!
# Galerkin `L²` and Weighted Sobolev `H^s` Energy Identities for Viscous Obukhov Dynamics

Pure-kernel Lean 4 theorems establishing the exact differentiated `L²` kinetic-energy and weighted
Sobolev `H^s` shell-energy laws for finite-cutoff Galerkin truncations of the viscous Obukhov shell
system on general strictly increasing frequency scales `ScaleSequence` (`arXiv:2605.13827v1`),
without any sign restriction on the shell modes `X_k(t)` and without assuming any trajectory energy
bound a priori:

1. **Exact Differentiated Galerkin Energy Law & Unconditional A Priori `L²` Energy Bound**
   (`galerkinObukhov_physical_nonlinear_flux_eq_zero`, `galerkinObukhov_shellEnergy_hasDerivAt`,
   `weighted_forcing_dissipation_absorption`, `forced_galerkinObukhov_a_priori_energy_bound`):
   derives the trajectory kinetic-energy bound `e_K(X(t)) ≤ e_K(X(0)) + (T / (ν N₀²)) F_en`
   directly from the Galerkin ODE.
2. **Exact Weighted Sobolev `H^s` Nonlinear Combining Identity**
   (`weighted_sobolev_obukhov_nonlinear_flux_eq`, `galerkinObukhov_shellSobolevEnergy_hasDerivAt`):
   collapses the forward-cascade and high-high-low backflow sums into the single difference sum
   `∑_{m=0}^{K-1} (N_{m+1}^(2 s) - N_m^(2 s)) N_m^α X_m X_{m+1}²`, valid for arbitrary signs of `X`.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open scoped BigOperators

/-! ## Section 1: Exact differentiated Galerkin energy law & a priori `L²` energy bound -/

/-- Exact cancellation of the physical `L²`-scaled nonlinear Obukhov energy flux
`∑_{k=0}^K X_k (N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² 1_{k < K}) = 0`
for all `K ∈ ℕ` and all scale sequences `S`. -/
theorem galerkinObukhov_physical_nonlinear_flux_eq_zero (S : ScaleSequence) (α : ℝ)
    (X : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) = 0 := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
          X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                 (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
        (∑ k ∈ Finset.range (m + 1),
          X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                 (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) -
          X m * ((S.N m) ^ α * (X (m + 1)) ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsame :
          (∑ k ∈ Finset.range m,
            X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                   (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
          (∑ k ∈ Finset.range m,
            X k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
                   (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hkm1 : k < m + 1 := Nat.lt_succ_of_lt hkm
        simp [hkm, hkm1]
      rw [hsame]
      have hlt : m < m + 1 := Nat.lt_succ_self m
      have hnlt : ¬ m < m := Nat.lt_irrefl m
      simp only [hlt, hnlt, ↓reduceIte]
      ring
    rw [hsplit, ih]
    have hnlt1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hnlt1, hne0, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- **Exact Differentiated Energy Balance** for any `C¹` Galerkin solution of the physical
Obukhov shell ODE system (`arXiv:2605.13827v1` §2). -/
theorem galerkinObukhov_shellEnergy_hasDerivAt (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun s => X s k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) :
    HasDerivAt (fun s => shellEnergy K (X s))
      (-ν * shellEnstrophy S K (X t) +
        ∑ k ∈ Finset.range (K + 1), X t k * f t k) t := by
  unfold shellEnergy
  have hsum :
      HasDerivAt (fun s => ∑ k ∈ Finset.range (K + 1), (X s k) ^ 2)
        (∑ k ∈ Finset.range (K + 1), 2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k) t := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun s => (X s k) ^ 2)
          (2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k) t := by
      intro k hk
      convert (hODE k hk).pow 2 using 1
      ring
    exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => by simp)
  convert hsum.const_mul ((1 : ℝ) / 2) using 1
  have hflux := galerkinObukhov_physical_nonlinear_flux_eq_zero S α (X t) K
  unfold shellEnstrophy obukhovPhysicalRHS
  have hexpand :
      ((1 : ℝ) / 2) *
        (∑ k ∈ Finset.range (K + 1),
          2 * X t k *
            (-ν * (S.N k) ^ 2 * X t k +
              (if k = 0 then 0 else (S.N (k - 1)) ^ α * X t (k - 1) * X t k) -
              (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0) + f t k)) =
      -ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) +
        (∑ k ∈ Finset.range (K + 1),
          X t k * ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X t (k - 1) * X t k) -
                   (if k < K then (S.N k) ^ α * (X t (k + 1)) ^ 2 else 0))) +
        (∑ k ∈ Finset.range (K + 1), X t k * f t k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hexpand, hflux, add_zero]

/-- Weighted Young absorption of forcing against half of the weighted enstrophy dissipation:
`∑_{k=0}^K N_k^(2 s) X_k f_k - (ν / 2) ∑_{k=0}^K N_k^(2 s + 2) X_k² ≤ (1 / (ν N₀²)) ℰ_{s,K}(f)`. -/
theorem weighted_forcing_dissipation_absorption (S : ScaleSequence) {ν : ℝ} (hν : 0 < ν)
    (s : ℝ) (K : ℕ) (X f : ℕ → ℝ) :
    (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X k * f k)) -
      (ν / 2) * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X k) ^ 2)) ≤
      (1 / (ν * (S.N 0) ^ 2)) * shellSobolevEnergy S s K f := by
  have hN0 : 0 < S.N 0 := S.pos 0
  have hterm : ∀ k ∈ Finset.range (K + 1),
      (S.N k) ^ (2 * s) * (X k * f k) -
        (ν / 2) * ((S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X k) ^ 2)) ≤
      (S.N k) ^ (2 * s) * ((1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2) := by
    intro k _
    have hNs_nonneg : 0 ≤ (S.N k) ^ (2 * s) := (Real.rpow_pos_of_pos (S.pos k) (2 * s)).le
    have hNk : S.N 0 ≤ S.N k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact le_rfl
      · exact le_of_lt (S.strictMono hk)
    have hNk_pos : 0 < S.N k := S.pos k
    have hsq : 0 ≤ (ν * S.N k * X k - f k / S.N k) ^ 2 / (2 * ν) :=
      div_nonneg (sq_nonneg _) (by positivity)
    have h1 : X k * f k - (ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2) ≤
        (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) := by
      have hexp :
          (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) -
            (X k * f k - (ν / 2) * ((S.N k) ^ 2 * (X k) ^ 2)) =
          (ν * S.N k * X k - f k / S.N k) ^ 2 / (2 * ν) := by
        field_simp [hNk_pos.ne', hν.ne']
        ring
      linarith
    have h2 : (f k) ^ 2 / (2 * ν * (S.N k) ^ 2) ≤ (1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2 := by
      have hden_le : 2 * ν * (S.N 0) ^ 2 ≤ 2 * ν * (S.N k) ^ 2 := by
        have := pow_le_pow_left₀ hN0.le hNk 2
        nlinarith
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left (sq_nonneg (f k)) (by positivity) hden_le
    have hmul := mul_le_mul_of_nonneg_left (le_trans h1 h2) hNs_nonneg
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hrhs :
      (∑ k ∈ Finset.range (K + 1),
        (S.N k) ^ (2 * s) * ((1 / (2 * ν * (S.N 0) ^ 2)) * (f k) ^ 2)) =
      (1 / (ν * (S.N 0) ^ 2)) * shellSobolevEnergy S s K f := by
    unfold shellSobolevEnergy
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  linarith

/-- **Unconditional A Priori Galerkin `L²` Energy Bound Derived Directly From the ODE**:
every `C¹` Galerkin solution `X` on `[0, T]` under forcing `e_K(f(t)) ≤ F_en` satisfies
`e_K(X(t)) ≤ e_K(X(0)) + (T / (ν N₀²)) F_en` for all `t ∈ [0, T]`, with no sign or trajectory
boundedness assumptions. -/
theorem forced_galerkinObukhov_a_priori_energy_bound (S : ScaleSequence) {ν α T F_en : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hF : 0 ≤ F_en) (K : ℕ) (X f : ℝ → ℕ → ℝ)
    (hODE : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) :
    ∀ t ∈ Set.Icc 0 T,
      shellEnergy K (X t) ≤ shellEnergy K (X 0) + (T / (ν * (S.N 0) ^ 2)) * F_en := by
  let R : ℝ := (1 / (ν * (S.N 0) ^ 2)) * F_en
  have hR_nonneg : 0 ≤ R := by
    dsimp [R]; exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _))) hF
  let Ψ : ℝ → ℝ := fun t => shellEnergy K (X t) - R * t
  have hΨ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Ψ d t ∧ d ≤ 0 := by
    intro t ht
    have hEd := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f t (hODE t ht)
    have hlin : HasDerivAt (fun τ => R * τ) R t := by
      simpa using (hasDerivAt_id t).const_mul R
    refine ⟨_, hEd.sub hlin, ?_⟩
    have habs := weighted_forcing_dissipation_absorption S hν 0 K (X t) (f t)
    have hE0_f : shellSobolevEnergy S 0 K (f t) = shellEnergy K (f t) := by
      unfold shellSobolevEnergy shellEnergy
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hsum_xf :
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (X t k * f t k)) =
          ∑ k ∈ Finset.range (K + 1), X t k * f t k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    have hsum_enst :
        (∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (X t k) ^ 2)) =
          shellEnstrophy S K (X t) := by
      unfold shellEnstrophy
      refine Finset.sum_congr rfl fun k _ => ?_
      simp
    rw [hE0_f, hsum_xf, hsum_enst] at habs
    have henst_nn : 0 ≤ shellEnstrophy S K (X t) := by
      unfold shellEnstrophy
      exact Finset.sum_nonneg fun k _ => by positivity
    have hf_le : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f t) ≤ R :=
      mul_le_mul_of_nonneg_left (hf_en t ht)
        (div_nonneg zero_le_one (mul_nonneg hν.le (sq_nonneg _)))
    nlinarith
  have hanti : AntitoneOn Ψ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Ψ (Set.Icc 0 T) := by
      intro t ht; rcases hΨ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Ψ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩; rw [hd.deriv]; exact hd_le
  intro t ht
  have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
  dsimp [Ψ, R] at hle
  have htT : R * t ≤ R * T := mul_le_mul_of_nonneg_left ht.2 hR_nonneg
  dsimp [R] at htT
  have hrew : (1 / (ν * (S.N 0) ^ 2)) * F_en * T = (T / (ν * (S.N 0) ^ 2)) * F_en := by ring
  linarith

/-- Pointwise single-shell bound from the truncated kinetic energy: `|X j| ≤ √(2 e_K(X))`. -/
theorem abs_mode_le_sqrt_two_mul_shellEnergy {K j : ℕ} (hj : j ≤ K) (X : ℕ → ℝ) :
    |X j| ≤ Real.sqrt (2 * shellEnergy K X) := by
  have hj_mem : j ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hle : (X j) ^ 2 ≤ ∑ k ∈ Finset.range (K + 1), (X k) ^ 2 :=
    Finset.single_le_sum (fun k _ => sq_nonneg (X k)) hj_mem
  have h2 : (X j) ^ 2 ≤ 2 * shellEnergy K X := by unfold shellEnergy; linarith
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h2

/-! ## Section 2: Weighted Sobolev `H^s` nonlinear combining identity for signed trajectories -/

/-- **Exact Weighted Sobolev `H^s` Nonlinear Combining Identity**:
across all cutoffs `K ∈ ℕ`, all `s ∈ ℝ`, and all signed vectors `X : ℕ → ℝ`, the forward-cascade
and high-high-low backflow terms combine into a single monomial sum:
`∑_{k=0}^K N_k^(2 s) X_k (N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² 1_{k < K})`
`= ∑_{m=0}^{K-1} ((N_{m+1})^(2 s) - (N_m)^(2 s)) (N_m)^α X_m (X_{m+1})²`. -/
theorem weighted_sobolev_obukhov_nonlinear_flux_eq (S : ScaleSequence) (α s : ℝ)
    (X : ℕ → ℝ) (K : ℕ) :
    (∑ k ∈ Finset.range (K + 1),
      (S.N k) ^ (2 * s) * X k *
        ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
         (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
    ∑ m ∈ Finset.range K,
      ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
        (S.N m) ^ α * X m * (X (m + 1)) ^ 2 := by
  induction K with
  | zero =>
    simp
  | succ m ih =>
    have hsplit :
        (∑ k ∈ Finset.range (m + 1),
          (S.N k) ^ (2 * s) * X k *
            ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
        (∑ k ∈ Finset.range (m + 1),
          (S.N k) ^ (2 * s) * X k *
            ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
             (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) -
          (S.N m) ^ (2 * s) * X m * ((S.N m) ^ α * (X (m + 1)) ^ 2) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsame :
          (∑ k ∈ Finset.range m,
            (S.N k) ^ (2 * s) * X k *
              ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
               (if k < m + 1 then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) =
          (∑ k ∈ Finset.range m,
            (S.N k) ^ (2 * s) * X k *
              ((if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
               (if k < m then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkm : k < m := Finset.mem_range.mp hk
        have hkm1 : k < m + 1 := Nat.lt_succ_of_lt hkm
        simp [hkm, hkm1]
      rw [hsame]
      have hlt : m < m + 1 := Nat.lt_succ_self m
      have hnlt : ¬ m < m := Nat.lt_irrefl m
      simp only [hlt, hnlt, ↓reduceIte]
      ring
    rw [Finset.sum_range_succ (n := m + 1), hsplit, ih, Finset.sum_range_succ]
    have hnlt1 : ¬ m + 1 < m + 1 := Nat.lt_irrefl (m + 1)
    have hne0 : m + 1 ≠ 0 := Nat.succ_ne_zero m
    simp only [hnlt1, hne0, ↓reduceIte, Nat.add_sub_cancel]
    ring

/-- **Exact Differentiated Sobolev `H^s` Shell Energy Identity** for arbitrary signed Galerkin
solutions of the physical Obukhov ODE system. -/
theorem galerkinObukhov_shellSobolevEnergy_hasDerivAt (S : ScaleSequence) (ν α s : ℝ) (K : ℕ)
    (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) :
    HasDerivAt (fun τ => shellSobolevEnergy S s K (X τ))
      (-ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * ((S.N k) ^ 2 * (X t k) ^ 2)) +
        (∑ m ∈ Finset.range K,
          ((S.N (m + 1)) ^ (2 * s) - (S.N m) ^ (2 * s)) *
            (S.N m) ^ α * X t m * (X t (m + 1)) ^ 2) +
        (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X t k * f t k))) t := by
  unfold shellSobolevEnergy
  have hsum :
      HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X τ k) ^ 2)
        (∑ k ∈ Finset.range (K + 1),
          (S.N k) ^ (2 * s) * (2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k)) t := by
    have hterm : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => (S.N k) ^ (2 * s) * (X τ k) ^ 2)
          ((S.N k) ^ (2 * s) * (2 * X t k * obukhovPhysicalRHS S ν α K (X t) (f t) k)) t := by
      intro k hk
      convert ((hODE k hk).pow 2).const_mul ((S.N k) ^ (2 * s)) using 1
      ring
    exact (HasDerivAt.sum hterm).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ => by simp)
  convert hsum.const_mul ((1 : ℝ) / 2) using 1
  rw [← weighted_sobolev_obukhov_nonlinear_flux_eq S α s (X t) K]
  unfold obukhovPhysicalRHS
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
