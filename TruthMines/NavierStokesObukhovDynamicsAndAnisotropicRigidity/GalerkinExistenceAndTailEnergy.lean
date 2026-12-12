import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity.GalerkinEnergyIdentities

/-!
# Tail Kinetic-Energy Balance and Global Galerkin ODE Existence for Viscous Obukhov Dynamics

Pure-kernel Lean 4 infrastructure for finite-cutoff Galerkin truncations of the forced physical
viscous Obukhov shell ODE system on general and double-exponential frequency scales:

1. **Truncated Tail Kinetic Energy & Geometric Inverse-Square Scale Bounds**
   (`shellTailEnergy`, `galerkinObukhov_shellTailEnergy_hasDerivAt`, `doubleExpScale_inv_sq_le_geom`):
   isolates the single inter-shell flux `(S.N (j - 1))^α X_{j-1} X_j²` across any shell index
   `1 ≤ j ≤ K` and establishes explicit geometric inverse-square decay on `doubleExpScale`.
2. **Radially Retracted Picard–Lindelöf Global `C¹` Galerkin Solver on `[0, T]`**
   (`galerkin_physical_obukhov_global_solution_on_Icc`):
   constructs a global two-sided `HasDerivAt` solution of the forced `K`-shell physical Obukhov ODE
   on `[0, T]` for arbitrary-sign initial data and arbitrary continuous forcing via a globally
   Lipschitz radial energy cutoff retracted onto the unconditional a priori `L²` energy ball.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators BoundedContinuousFunction NNReal Topology

/-! ## Section 1: Tail kinetic energy balance and geometric inverse-square bounds -/

/-- Truncated tail kinetic energy `R_j(X) = (1 / 2) ∑_{k=j}^K X_k²`. -/
noncomputable def shellTailEnergy (j K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.Ico j (K + 1), (X k) ^ 2

theorem shellTailEnergy_nonneg (j K : ℕ) (X : ℕ → ℝ) : 0 ≤ shellTailEnergy j K X := by
  unfold shellTailEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)


theorem shellTailEnergy_eq_sub_shellEnergy {j K : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K)
    (X : ℕ → ℝ) :
    shellTailEnergy j K X = shellEnergy K X - shellEnergy (j - 1) X := by
  unfold shellTailEnergy shellEnergy
  have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
  rw [hj_eq]
  have hsplit := Finset.sum_range_add_sum_Ico (fun k => (X k) ^ 2) (Nat.le_succ_of_le hjK)
  linarith

/-- Elementary Bernoulli inequality `1 + k (b - 1) ≤ b^k` for `b > 1`. -/
theorem one_add_nat_mul_sub_le_pow {b : ℝ} (hb : 1 < b) (k : ℕ) :
    1 + (k : ℝ) * (b - 1) ≤ b ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hb_nn : 0 ≤ b := by linarith
    have hstep : 1 + ((m + 1 : ℕ) : ℝ) * (b - 1) ≤ b * (1 + (m : ℝ) * (b - 1)) := by
      push_cast
      have hsq : 0 ≤ (m : ℝ) * (b - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg m) (sq_nonneg _)
      nlinarith
    calc 1 + ((m + 1 : ℕ) : ℝ) * (b - 1)
        ≤ b * (1 + (m : ℝ) * (b - 1)) := hstep
      _ ≤ b * b ^ m := mul_le_mul_of_nonneg_left ih hb_nn
      _ = b ^ (m + 1) := by rw [pow_succ]; ring

/-- Finite geometric partial sum bound `∑_{k=0}^K q^k ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
theorem sum_pow_le_one_div_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hid : (1 - q) * ∑ k ∈ Finset.range (K + 1), q ^ k = 1 - q ^ (K + 1) := by
    induction K with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring
  rw [le_div_iff₀ h1q, mul_comm]
  have hpow_nn : 0 ≤ q ^ (K + 1) := pow_nonneg hq0 (K + 1)
  linarith

/-- Explicit geometric decay ratio `q(N₀, b) = (N₀^(2 (b - 1)))⁻¹ ∈ (0, 1)` on `doubleExpScale`. -/
noncomputable def doubleExpGeomRatio (N₀ b : ℝ) : ℝ :=
  (N₀ ^ (2 * (b - 1)))⁻¹

theorem doubleExpGeomRatio_bounds {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) :
    0 < doubleExpGeomRatio N₀ b ∧ doubleExpGeomRatio N₀ b < 1 := by
  unfold doubleExpGeomRatio
  have hgt : 1 < N₀ ^ (2 * (b - 1)) := Real.one_lt_rpow hN₀ (by linarith)
  exact ⟨inv_pos.mpr (lt_trans zero_lt_one hgt), inv_lt_one_of_one_lt₀ hgt⟩

theorem doubleExpScale_inv_sq_le_geom {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (k : ℕ) :
    (((doubleExpScale N₀ b hN₀ hb).N k) ^ 2)⁻¹ ≤ (doubleExpGeomRatio N₀ b) ^ k := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hbern := one_add_nat_mul_sub_le_pow hb k
  have hexp_le : (2 * (b - 1)) * (k : ℝ) ≤ b ^ k * 2 := by linarith
  have hrpow_le : (N₀ ^ (2 * (b - 1))) ^ k ≤ ((doubleExpScale N₀ b hN₀ hb).N k) ^ 2 := by
    change (N₀ ^ (2 * (b - 1))) ^ k ≤ (N₀ ^ (b ^ k)) ^ 2
    rw [← Real.rpow_natCast (N₀ ^ (2 * (b - 1))) k, ← Real.rpow_natCast (N₀ ^ (b ^ k)) 2,
      ← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₀.le (by push_cast; linarith)
  unfold doubleExpGeomRatio
  rw [inv_pow]
  exact inv_anti₀ (pow_pos (Real.rpow_pos_of_pos hNpos _) k) hrpow_le


/-- Exact differentiated tail kinetic energy balance for any `1 ≤ j ≤ K`: subtracting the `(j - 1)`
prefix energy from the full `K`-Galerkin energy isolates the single boundary flux
`(S.N (j - 1))^α X_{j-1} X_j²`. -/
theorem galerkinObukhov_shellTailEnergy_hasDerivAt (S : ScaleSequence) (ν α : ℝ)
    {j K : ℕ} (hj1 : 1 ≤ j) (hjK : j ≤ K) (X f : ℝ → ℕ → ℝ) (t : ℝ)
    (hODE : ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) :
    HasDerivAt (fun τ => shellTailEnergy j K (X τ))
      (-ν * (∑ k ∈ Finset.Ico j (K + 1), (S.N k) ^ 2 * (X t k) ^ 2) +
        (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 +
        ∑ k ∈ Finset.Ico j (K + 1), X t k * f t k) t := by
  have hdK := galerkinObukhov_shellEnergy_hasDerivAt S ν α K X f t hODE
  let f_mod : ℝ → ℕ → ℝ := fun τ k =>
    f τ k - (if k = j - 1 then (S.N (j - 1)) ^ α * (X τ j) ^ 2 else 0)
  have hODE_jm1 : ∀ k ∈ Finset.range ((j - 1) + 1),
      HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α (j - 1) (X t) (f_mod t) k) t := by
    intro k hk
    have hk_lt_j : k < j := by
      have : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
      rw [this] at hk
      exact Finset.mem_range.mp hk
    have hk_mem_K : k ∈ Finset.range (K + 1) :=
      Finset.mem_range.mpr (lt_of_lt_of_le hk_lt_j (Nat.le_succ_of_le hjK))
    have hRHS_eq : obukhovPhysicalRHS S ν α K (X t) (f t) k =
        obukhovPhysicalRHS S ν α (j - 1) (X t) (f_mod t) k := by
      unfold obukhovPhysicalRHS
      dsimp [f_mod]
      have hk_lt_K : k < K := lt_of_lt_of_le hk_lt_j hjK
      by_cases hkeq : k = j - 1
      · subst hkeq
        have hnlt : ¬ (j - 1 < j - 1) := Nat.lt_irrefl _
        have hsub1 : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
        simp only [hk_lt_K, hnlt, ↓reduceIte, hsub1]
        ring
      · have hk_lt_jm1 : k < j - 1 := by omega
        simp only [hk_lt_K, hk_lt_jm1, hkeq, ↓reduceIte]
        ring
    rw [← hRHS_eq]
    exact hODE k hk_mem_K
  have hd_jm1 := galerkinObukhov_shellEnergy_hasDerivAt S ν α (j - 1) X f_mod t hODE_jm1
  have hfn_eq : (fun τ => shellTailEnergy j K (X τ)) =
      (fun τ => shellEnergy K (X τ) - shellEnergy (j - 1) (X τ)) := by
    funext τ; exact shellTailEnergy_eq_sub_shellEnergy hj1 hjK (X τ)
  rw [hfn_eq]
  convert hdK.sub hd_jm1 using 1
  have hj_eq : (j - 1) + 1 = j := Nat.sub_add_cancel hj1
  unfold shellEnstrophy
  rw [hj_eq]
  have hjK1 : j ≤ K + 1 := by omega
  have hsplit_enst := Finset.sum_range_add_sum_Ico
    (fun k => (S.N k) ^ 2 * (X t k) ^ 2) hjK1
  have hsplit_xf := Finset.sum_range_add_sum_Ico
    (fun k => X t k * f t k) hjK1
  have hf_mod_sum :
      (∑ k ∈ Finset.range j, X t k * f_mod t k) =
        (∑ k ∈ Finset.range j, X t k * f t k) -
          (S.N (j - 1)) ^ α * X t (j - 1) * (X t j) ^ 2 := by
    have hmem : j - 1 ∈ Finset.range j := Finset.mem_range.mpr (by omega)
    have hexpand :
        (∑ k ∈ Finset.range j, X t k * f_mod t k) =
          (∑ k ∈ Finset.range j, X t k * f t k) -
            ∑ k ∈ Finset.range j,
              (if k = j - 1 then X t k * ((S.N (j - 1)) ^ α * (X t j) ^ 2) else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [f_mod]
      split_ifs <;> ring
    rw [hexpand, Finset.sum_ite_eq' (Finset.range j) (j - 1)]
    simp only [hmem, ↓reduceIte]
    ring
  rw [hf_mod_sum, ← hsplit_enst, ← hsplit_xf]
  ring

/-! ## Section 2: Radially retracted Picard–Lindelöf global `C¹` Galerkin solver on `[0, T]` -/

def clampIcc (a b t : ℝ) : ℝ :=
  max a (min b t)

theorem continuous_clampIcc (a b : ℝ) : Continuous (clampIcc a b) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    clampIcc a b t ∈ Set.Icc a b := by
  unfold clampIcc
  exact ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

theorem clampIcc_eq_of_mem {a b t : ℝ} (ht : t ∈ Set.Icc a b) :
    clampIcc a b t = t := by
  unfold clampIcc
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem clampIcc_eq_left_of_le {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) :
    clampIcc a b t = a := by
  unfold clampIcc
  rw [min_eq_right (le_trans ht hab), max_eq_left ht]

/-- Helper embedding `Fin (K + 1) → ℝ` into `ℕ → ℝ` by zero-padding above `K`. -/
def finToShellSeq {K : ℕ} (u : Fin (K + 1) → ℝ) (k : ℕ) : ℝ :=
  if h : k < K + 1 then u ⟨k, h⟩ else 0

theorem abs_finToShellSeq_le_norm {K : ℕ} (u : Fin (K + 1) → ℝ) (k : ℕ) :
    |finToShellSeq u k| ≤ ‖u‖ := by
  unfold finToShellSeq
  split_ifs with h
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm u ⟨k, h⟩
  · simp

theorem abs_finToShellSeq_sub_le {K : ℕ} (u w : Fin (K + 1) → ℝ) (k : ℕ) :
    |finToShellSeq u k - finToShellSeq w k| ≤ ‖u - w‖ := by
  unfold finToShellSeq
  split_ifs with h
  · simpa [Real.norm_eq_abs] using norm_le_pi_norm (u - w) ⟨k, h⟩
  · simp

/-- **Global `[0, T]` Finite-Galerkin `C¹` Solution Existence for Arbitrary-Sign Data & Forcing**:
solves the `K`-Galerkin physical viscous Obukhov ODE on `[0, T]` via `IsPicardLindelof` using the
radial energy retraction `ρ(u) = (E_max + 1) / max (E_max + 1) (e_K(u))`, which preserves exact
convective orthogonality `∑ u_k B_K(ρ u, ρ u)_k = 0` everywhere on `ℝ^{K+1}` and collapses to
`ρ(u(t)) ≡ 1` along the trajectory by the a priori energy law. -/
theorem galerkin_physical_obukhov_global_solution_on_Icc
    (S : ScaleSequence) {ν α E₀ F_en T : ℝ} (hν : 0 < ν) (hE₀ : 0 ≤ E₀)
    (hFen : 0 ≤ F_en) (hT : 0 ≤ T) (K : ℕ) (X₀ : ℕ → ℝ) (f : ℝ → ℕ → ℝ)
    (hf_cont : ∀ k ≤ K, Continuous (fun t => f t k))
    (hE_init : shellEnergy K X₀ ≤ E₀)
    (hf_en : ∀ t ∈ Set.Icc 0 T, shellEnergy K (f t) ≤ F_en) :
    ∃ X : ℝ → ℕ → ℝ,
      (∀ k ≤ K, X 0 k = X₀ k) ∧
      (∀ t : ℝ, ∀ k : ℕ, K < k → X t k = 0) ∧
      (∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => X τ k) (obukhovPhysicalRHS S ν α K (X t) (f t) k) t) := by
  let E_max : ℝ := E₀ + (T / (ν * (S.N 0) ^ 2)) * F_en
  have hEmax_nn : 0 ≤ E_max :=
    add_nonneg hE₀ (mul_nonneg (div_nonneg hT (mul_nonneg hν.le (sq_nonneg _))) hFen)
  let E_cut : ℝ := E_max + 1
  have hEcut_ge1 : 1 ≤ E_cut := by dsimp [E_cut]; linarith
  have hEcut_pos : 0 < E_cut := lt_of_lt_of_le zero_lt_one hEcut_ge1
  let ρ_rad : (Fin (K + 1) → ℝ) → ℝ := fun u =>
    E_cut / max E_cut (shellEnergy K (finToShellSeq u))
  have hρ_bounds : ∀ u : Fin (K + 1) → ℝ, 0 < ρ_rad u ∧ ρ_rad u ≤ 1 := by
    intro u
    dsimp [ρ_rad]
    have hden : E_cut ≤ max E_cut (shellEnergy K (finToShellSeq u)) := le_max_left _ _
    have hden_pos : 0 < max E_cut (shellEnergy K (finToShellSeq u)) :=
      lt_of_lt_of_le hEcut_pos hden
    exact ⟨div_pos hEcut_pos hden_pos, (div_le_one hden_pos).mpr hden⟩
  let vSeq : (Fin (K + 1) → ℝ) → ℕ → ℝ := fun u k => ρ_rad u * finToShellSeq u k
  let R_v : ℝ := Real.sqrt (2 * E_cut)
  have hRv_nn : 0 ≤ R_v := Real.sqrt_nonneg _
  have hvSeq_abs : ∀ (u : Fin (K + 1) → ℝ) (k : ℕ), |vSeq u k| ≤ R_v := by
    intro u k
    by_cases hk : k ≤ K
    · have hu_le := abs_mode_le_sqrt_two_mul_shellEnergy hk (finToShellSeq u)
      have hρu := hρ_bounds u
      have hsq : (vSeq u k) ^ 2 ≤ 2 * E_cut := by
        dsimp [vSeq]
        rw [mul_pow]
        have h1 : (finToShellSeq u k) ^ 2 ≤ 2 * shellEnergy K (finToShellSeq u) := by
          have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
          have hs := Finset.single_le_sum (fun j _ => sq_nonneg (finToShellSeq u j)) hk_mem
          unfold shellEnergy; linarith
        have h2 : ρ_rad u * (2 * shellEnergy K (finToShellSeq u)) ≤ 2 * E_cut := by
          dsimp [ρ_rad]
          have hden : E_cut ≤ max E_cut (shellEnergy K (finToShellSeq u)) := le_max_left _ _
          have hden_pos : 0 < max E_cut (shellEnergy K (finToShellSeq u)) :=
            lt_of_lt_of_le hEcut_pos hden
          have hnum : shellEnergy K (finToShellSeq u) ≤
              max E_cut (shellEnergy K (finToShellSeq u)) := le_max_right _ _
          have hdiv : E_cut / max E_cut (shellEnergy K (finToShellSeq u)) *
              (2 * shellEnergy K (finToShellSeq u)) ≤
              E_cut / max E_cut (shellEnergy K (finToShellSeq u)) *
                (2 * max E_cut (shellEnergy K (finToShellSeq u))) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_pos hEcut_pos hden_pos).le
          have hcancel : E_cut / max E_cut (shellEnergy K (finToShellSeq u)) *
              (2 * max E_cut (shellEnergy K (finToShellSeq u))) = 2 * E_cut := by
            field_simp [hden_pos.ne']
          linarith
        calc (ρ_rad u) ^ 2 * (finToShellSeq u k) ^ 2
            ≤ (ρ_rad u) ^ 2 * (2 * shellEnergy K (finToShellSeq u)) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = ρ_rad u * (ρ_rad u * (2 * shellEnergy K (finToShellSeq u))) := by ring
          _ ≤ 1 * (2 * E_cut) :=
              mul_le_mul hρu.2 h2
                (mul_nonneg hρu.1.le (mul_nonneg two_pos.le (shellEnergy_nonneg _ _)))
                zero_le_one
          _ = 2 * E_cut := one_mul _
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    · have hnot : ¬ k < K + 1 := by omega
      dsimp [vSeq, finToShellSeq]
      simp [hnot, hRv_nn]
  let f_clamp : ℝ → ℕ → ℝ := fun t k => f (clampIcc 0 T t) k
  have hf_clamp_abs : ∀ (t : ℝ) {k : ℕ}, k ≤ K → |f_clamp t k| ≤ Real.sqrt (2 * F_en) := by
    intro t k hk
    dsimp [f_clamp]
    have hmem := clampIcc_mem_Icc hT t
    exact le_trans (abs_mode_le_sqrt_two_mul_shellEnergy hk (f (clampIcc 0 T t)))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hf_en _ hmem) two_pos.le))
  let G : ℝ → (Fin (K + 1) → ℝ) → (Fin (K + 1) → ℝ) := fun t u i =>
    obukhovPhysicalRHS S ν α K (vSeq u) (fun k => ρ_rad u * f_clamp t k) i.1
  let N_max : ℝ := S.N (K + 1)
  have hN_le : ∀ i : Fin (K + 1), (S.N i.1) ^ 2 ≤ N_max ^ 2 := fun i =>
    pow_le_pow_left₀ (S.pos i.1).le (S.strictMono i.2).le 2
  let Nα_max : ℝ := ∑ j ∈ Finset.range (K + 1), (S.N j) ^ α
  have hNα_nn : 0 ≤ Nα_max := Finset.sum_nonneg fun j _ => (Real.rpow_pos_of_pos (S.pos j) α).le
  have hNα_le : ∀ j ≤ K, (S.N j) ^ α ≤ Nα_max := fun j hj =>
    Finset.single_le_sum (fun m _ => (Real.rpow_pos_of_pos (S.pos m) α).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let F_amp : ℝ := Real.sqrt (2 * F_en)
  let L_val : ℝ := ν * N_max ^ 2 * R_v + 2 * Nα_max * R_v ^ 2 + F_amp
  have hL_nn : 0 ≤ L_val := by
    dsimp [L_val, F_amp]
    positivity
  let L_nn : ℝ≥0 := ⟨L_val, hL_nn⟩
  let a_nn : ℝ≥0 := L_nn * ⟨T + 2, by positivity⟩
  let u₀ : Fin (K + 1) → ℝ := fun i => X₀ i.1
  let R_ball : ℝ := ‖u₀‖ + (a_nn : ℝ)
  have hRball_nn : 0 ≤ R_ball := add_nonneg (norm_nonneg _) a_nn.2
  let L_ρ : ℝ := ((K + 1 : ℕ) : ℝ) * R_ball
  have hLρ_nn : 0 ≤ L_ρ := by positivity
  let L_v : ℝ := L_ρ * R_ball + 1
  have hLv_nn : 0 ≤ L_v := by positivity
  let Lip_val : ℝ := ν * N_max ^ 2 * L_v + 4 * Nα_max * R_v * L_v + F_amp * L_ρ
  have hLip_nn : 0 ≤ Lip_val := by
    dsimp [Lip_val, F_amp]
    positivity
  let Lip_nn : ℝ≥0 := ⟨Lip_val, hLip_nn⟩
  -- Lipschitz helper for ρ_rad and vSeq on closedBall u₀ a_nn
  have hball_norm : ∀ u ∈ Metric.closedBall u₀ (a_nn : ℝ), ‖u‖ ≤ R_ball := by
    intro u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    have h1 : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      simpa using norm_add_le u₀ (u - u₀)
    dsimp [R_ball]; linarith
  have hρ_lip : ∀ u ∈ Metric.closedBall u₀ (a_nn : ℝ), ∀ w ∈ Metric.closedBall u₀ (a_nn : ℝ),
      |ρ_rad u - ρ_rad w| ≤ L_ρ * ‖u - w‖ := by
    intro u hu w hw
    have hu_b := hball_norm u hu
    have hw_b := hball_norm w hw
    -- Energy difference bound
    have he_diff : |shellEnergy K (finToShellSeq u) - shellEnergy K (finToShellSeq w)| ≤
        L_ρ * ‖u - w‖ := by
      unfold shellEnergy
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.range (K + 1),
          |(finToShellSeq u k) ^ 2 - (finToShellSeq w k) ^ 2| ≤ (2 * R_ball) * ‖u - w‖ := by
        intro k _
        have hrew : (finToShellSeq u k) ^ 2 - (finToShellSeq w k) ^ 2 =
            (finToShellSeq u k + finToShellSeq w k) * (finToShellSeq u k - finToShellSeq w k) := by ring
        rw [hrew, abs_mul]
        have hsum : |finToShellSeq u k + finToShellSeq w k| ≤ 2 * R_ball := by
          refine le_trans (abs_add_le _ _) ?_
          linarith [le_trans (abs_finToShellSeq_le_norm u k) hu_b,
            le_trans (abs_finToShellSeq_le_norm w k) hw_b]
        exact mul_le_mul hsum (abs_finToShellSeq_sub_le u w k) (abs_nonneg _) (by positivity)
      have hsum_le := le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hterm)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
      dsimp [L_ρ]
      linarith
    -- |E_cut / D_u - E_cut / D_w| ≤ |D_w - D_u| ≤ |e_u - e_w|
    set D_u := max E_cut (shellEnergy K (finToShellSeq u))
    set D_w := max E_cut (shellEnergy K (finToShellSeq w))
    have hDu : E_cut ≤ D_u := le_max_left _ _
    have hDw : E_cut ≤ D_w := le_max_left _ _
    have hDu_pos : 0 < D_u := lt_of_lt_of_le hEcut_pos hDu
    have hDw_pos : 0 < D_w := lt_of_lt_of_le hEcut_pos hDw
    have hmax_lip : |D_w - D_u| ≤
        |shellEnergy K (finToShellSeq u) - shellEnergy K (finToShellSeq w)| := by
      dsimp [D_u, D_w]
      rcases le_total E_cut (shellEnergy K (finToShellSeq u)) with h1 | h1 <;>
        rcases le_total E_cut (shellEnergy K (finToShellSeq w)) with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2, abs_sub_comm]
      · rw [max_eq_right h1, max_eq_left h2, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_right h2, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
    have hquot : |ρ_rad u - ρ_rad w| ≤ |D_w - D_u| := by
      dsimp [ρ_rad]
      have hrew : E_cut / D_u - E_cut / D_w = (E_cut / (D_u * D_w)) * (D_w - D_u) := by
        field_simp [hDu_pos.ne', hDw_pos.ne']
      rw [hrew, abs_mul, abs_of_pos (div_pos hEcut_pos (mul_pos hDu_pos hDw_pos))]
      have hcoef : E_cut / (D_u * D_w) ≤ 1 := by
        rw [div_le_one (mul_pos hDu_pos hDw_pos)]
        calc E_cut = E_cut * 1 := (mul_one E_cut).symm
          _ ≤ D_u * D_w := mul_le_mul hDu (le_trans hEcut_ge1 hDw) zero_le_one hDu_pos.le
      calc (E_cut / (D_u * D_w)) * |D_w - D_u|
          ≤ 1 * |D_w - D_u| := mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)
        _ = |D_w - D_u| := one_mul _
    exact le_trans hquot (le_trans hmax_lip he_diff)
  have hvSeq_lip : ∀ u ∈ Metric.closedBall u₀ (a_nn : ℝ), ∀ w ∈ Metric.closedBall u₀ (a_nn : ℝ),
      ∀ k : ℕ, |vSeq u k - vSeq w k| ≤ L_v * ‖u - w‖ := by
    intro u hu w hw k
    dsimp [vSeq]
    have hrew : ρ_rad u * finToShellSeq u k - ρ_rad w * finToShellSeq w k =
        (ρ_rad u - ρ_rad w) * finToShellSeq u k +
          ρ_rad w * (finToShellSeq u k - finToShellSeq w k) := by ring
    rw [hrew]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_of_pos (hρ_bounds w).1]
    have h1 := mul_le_mul (hρ_lip u hu w hw)
      (le_trans (abs_finToShellSeq_le_norm u k) (hball_norm u hu))
      (abs_nonneg _) (mul_nonneg hLρ_nn (norm_nonneg _))
    have h2 := mul_le_mul (hρ_bounds w).2 (abs_finToShellSeq_sub_le u w k)
      (abs_nonneg _) zero_le_one
    dsimp [L_v]; linarith
  let tmin : ℝ := -1
  let tmax : ℝ := T + 1
  have ht0_mem : (0 : ℝ) ∈ Set.Icc tmin tmax :=
    ⟨by dsimp [tmin]; norm_num, by dsimp [tmax]; linarith⟩
  let t₀ : Set.Icc tmin tmax := ⟨0, ht0_mem⟩
  have hPL : IsPicardLindelof G t₀ u₀ a_nn 0 L_nn Lip_nn := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- LipschitzOnWith Lip_nn (G t) (closedBall u₀ a_nn)
      intro t _
      refine LipschitzOnWith.of_dist_le_mul fun u hu w hw => ?_
      rw [dist_eq_norm, dist_eq_norm]
      refine pi_norm_le_iff_of_nonneg (mul_nonneg hLip_nn (norm_nonneg _)) |>.mpr fun i => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      dsimp [G, obukhovPhysicalRHS]
      have hiK : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have h1 : |(-ν * (S.N i.1) ^ 2 * vSeq u i.1) - (-ν * (S.N i.1) ^ 2 * vSeq w i.1)| ≤
          (ν * N_max ^ 2 * L_v) * ‖u - w‖ := by
        have hrew : (-ν * (S.N i.1) ^ 2 * vSeq u i.1) - (-ν * (S.N i.1) ^ 2 * vSeq w i.1) =
            -(ν * (S.N i.1) ^ 2 * (vSeq u i.1 - vSeq w i.1)) := by ring
        rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
        have hc : ν * (S.N i.1) ^ 2 ≤ ν * N_max ^ 2 :=
          mul_le_mul_of_nonneg_left (hN_le i) hν.le
        calc ν * (S.N i.1) ^ 2 * |vSeq u i.1 - vSeq w i.1|
            ≤ (ν * N_max ^ 2) * (L_v * ‖u - w‖) :=
              mul_le_mul hc (hvSeq_lip u hu w hw i.1) (abs_nonneg _) (by positivity)
          _ = (ν * N_max ^ 2 * L_v) * ‖u - w‖ := by ring
      have h2 :
          |(if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1) -
            (if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq w (i.1 - 1) * vSeq w i.1)| ≤
          (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by
        split_ifs with hi0
        · simp; positivity
        · have him1_le : i.1 - 1 ≤ K := by omega
          have hrew :
              (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1 -
                (S.N (i.1 - 1)) ^ α * vSeq w (i.1 - 1) * vSeq w i.1 =
              (S.N (i.1 - 1)) ^ α *
                ((vSeq u (i.1 - 1) - vSeq w (i.1 - 1)) * vSeq u i.1 +
                  vSeq w (i.1 - 1) * (vSeq u i.1 - vSeq w i.1)) := by ring
          rw [hrew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
          have hinner :
              |(vSeq u (i.1 - 1) - vSeq w (i.1 - 1)) * vSeq u i.1 +
                vSeq w (i.1 - 1) * (vSeq u i.1 - vSeq w i.1)| ≤
              (2 * R_v * L_v) * ‖u - w‖ := by
            refine le_trans (abs_add_le _ _) ?_
            rw [abs_mul (vSeq u (i.1 - 1) - vSeq w (i.1 - 1)), abs_mul (vSeq w (i.1 - 1))]
            have ha := mul_le_mul (hvSeq_lip u hu w hw (i.1 - 1)) (hvSeq_abs u i.1)
              (abs_nonneg _) (mul_nonneg hLv_nn (norm_nonneg _))
            have hb := mul_le_mul (hvSeq_abs w (i.1 - 1)) (hvSeq_lip u hu w hw i.1)
              (abs_nonneg _) hRv_nn
            linarith
          calc (S.N (i.1 - 1)) ^ α *
                  |(vSeq u (i.1 - 1) - vSeq w (i.1 - 1)) * vSeq u i.1 +
                    vSeq w (i.1 - 1) * (vSeq u i.1 - vSeq w i.1)|
              ≤ Nα_max * ((2 * R_v * L_v) * ‖u - w‖) :=
                mul_le_mul (hNα_le (i.1 - 1) him1_le) hinner (abs_nonneg _) hNα_nn
            _ = (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by ring
      have h3 :
          |(if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0) -
            (if i.1 < K then (S.N i.1) ^ α * (vSeq w (i.1 + 1)) ^ 2 else 0)| ≤
          (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by
        split_ifs with hi_lt
        · have hrew :
              (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 - (S.N i.1) ^ α * (vSeq w (i.1 + 1)) ^ 2 =
              (S.N i.1) ^ α * (vSeq u (i.1 + 1) + vSeq w (i.1 + 1)) *
                (vSeq u (i.1 + 1) - vSeq w (i.1 + 1)) := by ring
          rw [hrew, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos i.1) α)]
          have hsum : |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)| ≤ 2 * R_v := by
            refine le_trans (abs_add_le _ _) ?_
            linarith [hvSeq_abs u (i.1 + 1), hvSeq_abs w (i.1 + 1)]
          have hc : (S.N i.1) ^ α * |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)| ≤ 2 * Nα_max * R_v := by
            calc (S.N i.1) ^ α * |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)|
                ≤ Nα_max * (2 * R_v) := mul_le_mul (hNα_le i.1 hiK) hsum (abs_nonneg _) hNα_nn
              _ = 2 * Nα_max * R_v := by ring
          calc (S.N i.1) ^ α * |vSeq u (i.1 + 1) + vSeq w (i.1 + 1)| *
                  |vSeq u (i.1 + 1) - vSeq w (i.1 + 1)|
              ≤ (2 * Nα_max * R_v) * (L_v * ‖u - w‖) :=
                mul_le_mul hc (hvSeq_lip u hu w hw (i.1 + 1)) (abs_nonneg _) (by positivity)
            _ = (2 * Nα_max * R_v * L_v) * ‖u - w‖ := by ring
        · simp; positivity
      have h4 : |ρ_rad u * f_clamp t i.1 - ρ_rad w * f_clamp t i.1| ≤
          (F_amp * L_ρ) * ‖u - w‖ := by
        rw [← sub_mul, abs_mul]
        have hm := mul_le_mul (hρ_lip u hu w hw) (hf_clamp_abs t hiK)
          (abs_nonneg _) (mul_nonneg hLρ_nn (norm_nonneg _))
        dsimp [F_amp]; linarith
      set A1 := -ν * (S.N i.1) ^ 2 * vSeq u i.1
      set A2 := if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1
      set A3 := if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0
      set A4 := ρ_rad u * f_clamp t i.1
      set B1 := -ν * (S.N i.1) ^ 2 * vSeq w i.1
      set B2 := if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq w (i.1 - 1) * vSeq w i.1
      set B3 := if i.1 < K then (S.N i.1) ^ α * (vSeq w (i.1 + 1)) ^ 2 else 0
      set B4 := ρ_rad w * f_clamp t i.1
      have hrew : (A1 + A2 - A3 + A4) - (B1 + B2 - B3 + B4) =
          ((A1 - B1) + (A2 - B2) - (A3 - B3)) + (A4 - B4) := by ring
      rw [hrew]
      have hab1 := abs_add_le ((A1 - B1) + (A2 - B2) - (A3 - B3)) (A4 - B4)
      have hab2 := abs_sub ((A1 - B1) + (A2 - B2)) (A3 - B3)
      have hab3 := abs_add_le (A1 - B1) (A2 - B2)
      change |((A1 - B1) + (A2 - B2) - (A3 - B3)) + (A4 - B4)| ≤ Lip_val * ‖u - w‖
      dsimp [Lip_val]; linarith
    · -- Continuous in t
      intro u _
      refine (continuous_pi fun i => ?_).continuousOn
      dsimp [G, obukhovPhysicalRHS, f_clamp]
      have hfc : Continuous (fun t => f (clampIcc 0 T t) i.1) :=
        (hf_cont i.1 (Nat.lt_succ_iff.mp i.2)).comp (continuous_clampIcc 0 T)
      exact continuous_const.add (continuous_const.mul hfc)
    · -- Bounded by L_nn
      intro t _ u _
      refine pi_norm_le_iff_of_nonneg hL_nn |>.mpr fun i => ?_
      rw [Real.norm_eq_abs]
      dsimp [G, obukhovPhysicalRHS]
      have hiK : i.1 ≤ K := Nat.lt_succ_iff.mp i.2
      have h1 : |-ν * (S.N i.1) ^ 2 * vSeq u i.1| ≤ ν * N_max ^ 2 * R_v := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos hν, abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hN_le i) hν.le)
          (hvSeq_abs u i.1) (abs_nonneg _) (by positivity)
      have h2 : |(if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1)| ≤
          Nα_max * R_v ^ 2 := by
        split_ifs with hi0
        · simp; positivity
        · have him1 : i.1 - 1 ≤ K := by omega
          rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos _) α)]
          have hprod : |vSeq u (i.1 - 1)| * |vSeq u i.1| ≤ R_v ^ 2 := by
            rw [sq]; exact mul_le_mul (hvSeq_abs u (i.1 - 1)) (hvSeq_abs u i.1) (abs_nonneg _) hRv_nn
          calc (S.N (i.1 - 1)) ^ α * |vSeq u (i.1 - 1)| * |vSeq u i.1|
              = (S.N (i.1 - 1)) ^ α * (|vSeq u (i.1 - 1)| * |vSeq u i.1|) := by ring
            _ ≤ Nα_max * R_v ^ 2 := mul_le_mul (hNα_le _ him1) hprod (by positivity) hNα_nn
      have h3 : |(if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0)| ≤
          Nα_max * R_v ^ 2 := by
        split_ifs
        · rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (S.pos i.1) α), abs_pow]
          exact mul_le_mul (hNα_le i.1 hiK)
            (pow_le_pow_left₀ (abs_nonneg _) (hvSeq_abs u (i.1 + 1)) 2) (by positivity) hNα_nn
        · simp; positivity
      have h4 : |ρ_rad u * f_clamp t i.1| ≤ F_amp := by
        rw [abs_mul, abs_of_pos (hρ_bounds u).1]
        calc ρ_rad u * |f_clamp t i.1|
            ≤ 1 * F_amp := mul_le_mul (hρ_bounds u).2 (hf_clamp_abs t hiK) (abs_nonneg _) zero_le_one
          _ = F_amp := one_mul _
      set A1 := -ν * (S.N i.1) ^ 2 * vSeq u i.1
      set A2 := if i.1 = 0 then 0 else (S.N (i.1 - 1)) ^ α * vSeq u (i.1 - 1) * vSeq u i.1
      set A3 := if i.1 < K then (S.N i.1) ^ α * (vSeq u (i.1 + 1)) ^ 2 else 0
      set A4 := ρ_rad u * f_clamp t i.1
      have hab1 := abs_add_le (A1 + A2 - A3) A4
      have hab2 := abs_sub (A1 + A2) A3
      have hab3 := abs_add_le A1 A2
      change |A1 + A2 - A3 + A4| ≤ L_val
      dsimp [L_val]; linarith
    · -- Interval validity
      dsimp [a_nn, L_nn, tmax, tmin, t₀]
      rw [sub_zero, sub_zero, max_eq_left (by linarith)]
      change L_val * (T + 1) ≤ L_val * (T + 2)
      exact mul_le_mul_of_nonneg_left (by linarith) hL_nn
  obtain ⟨u, hu0, hu_deriv⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  let X : ℝ → ℕ → ℝ := fun t k => finToShellSeq (u t) k
  have hX0 : ∀ k ≤ K, X 0 k = X₀ k := by
    intro k hk
    have hk' : k < K + 1 := Nat.lt_succ_of_le hk
    dsimp [X, finToShellSeq]; simp only [hk', ↓reduceDIte]
    exact congr_fun hu0 ⟨k, hk'⟩
  have hX_gt : ∀ t : ℝ, ∀ k : ℕ, K < k → X t k = 0 := by
    intro t k hk
    have hnot : ¬ k < K + 1 := by omega
    dsimp [X, finToShellSeq]; simp [hnot]
  have hX_G_deriv : ∀ t ∈ Set.Icc 0 T, ∀ k ∈ Finset.range (K + 1),
      HasDerivAt (fun τ => X τ k)
        (obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t := by
    intro t ht k hk
    have hk_lt : k < K + 1 := Finset.mem_range.mp hk
    have ht_big : t ∈ Set.Icc tmin tmax :=
      ⟨by dsimp [tmin]; linarith [ht.1], by dsimp [tmax]; linarith [ht.2]⟩
    have hnhds : Set.Icc tmin tmax ∈ 𝓝 t :=
      Icc_mem_nhds (by dsimp [tmin]; linarith [ht.1]) (by dsimp [tmax]; linarith [ht.2])
    have hu_hd : HasDerivAt u (G t (u t)) t := (hu_deriv t ht_big).hasDerivAt hnhds
    have hcoord : HasDerivAt (fun τ => u τ ⟨k, hk_lt⟩) (G t (u t) ⟨k, hk_lt⟩) t :=
      (hasDerivAt_pi.mp hu_hd) ⟨k, hk_lt⟩
    have hfn_eq : (fun τ => X τ k) = (fun τ => u τ ⟨k, hk_lt⟩) := by
      funext τ; dsimp [X, finToShellSeq]; simp [hk_lt]
    rw [hfn_eq]
    have hG_eq : G t (u t) ⟨k, hk_lt⟩ =
        obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k := by
      dsimp [G, f_clamp]
      rw [clampIcc_eq_of_mem ht]
    rwa [← hG_eq]
  -- A priori energy bound along X(t) removes radial retraction ρ_rad(u(t)) ≡ 1 on [0, T]
  let r_en : ℝ := F_en / (ν * (S.N 0) ^ 2)
  let Ψ : ℝ → ℝ := fun t => shellEnergy K (X t) - r_en * t
  have hΨ_deriv : ∀ t ∈ Set.Icc 0 T, ∃ d : ℝ, HasDerivAt Ψ d t ∧ d ≤ 0 := by
    intro t ht
    have hterm_sq : ∀ k ∈ Finset.range (K + 1),
        HasDerivAt (fun τ => (X τ k) ^ 2)
          (2 * X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t := by
      intro k hk
      convert (hX_G_deriv t ht k hk).pow 2 using 1; ring
    have hsum : HasDerivAt (fun τ => ∑ k ∈ Finset.range (K + 1), (X τ k) ^ 2)
        (∑ k ∈ Finset.range (K + 1),
          2 * X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t :=
      (HasDerivAt.sum hterm_sq).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ => by simp)
    have hEd : HasDerivAt (fun τ => shellEnergy K (X τ))
        (∑ k ∈ Finset.range (K + 1),
          X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) t := by
      unfold shellEnergy
      convert hsum.const_mul ((1 : ℝ) / 2) using 1
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; ring
    have hlin : HasDerivAt (fun τ => r_en * τ) r_en t := by
      simpa using (hasDerivAt_id t).const_mul r_en
    refine ⟨_, hEd.sub hlin, ?_⟩
    have hρt := hρ_bounds (u t)
    -- Rewrite X t k = (1 / ρ_rad (u t)) * vSeq (u t) k
    have hX_eq_v : ∀ k : ℕ, X t k = (1 / ρ_rad (u t)) * vSeq (u t) k := by
      intro k; dsimp [X, vSeq]; field_simp [hρt.1.ne']
    have hsum_id :
        (∑ k ∈ Finset.range (K + 1),
          X t k * obukhovPhysicalRHS S ν α K (vSeq (u t)) (fun j => ρ_rad (u t) * f t j) k) =
        -(1 / ρ_rad (u t)) * ν * shellEnstrophy S K (vSeq (u t)) +
          ∑ k ∈ Finset.range (K + 1), vSeq (u t) k * f t k := by
      have hflux := galerkinObukhov_physical_nonlinear_flux_eq_zero S α (vSeq (u t)) K
      unfold obukhovPhysicalRHS shellEnstrophy
      have hstep :
          (∑ k ∈ Finset.range (K + 1),
            X t k *
              (-ν * (S.N k) ^ 2 * vSeq (u t) k +
                (if k = 0 then 0 else (S.N (k - 1)) ^ α * vSeq (u t) (k - 1) * vSeq (u t) k) -
                (if k < K then (S.N k) ^ α * (vSeq (u t) (k + 1)) ^ 2 else 0) +
                ρ_rad (u t) * f t k)) =
          -(1 / ρ_rad (u t)) * ν * (∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (vSeq (u t) k) ^ 2) +
            (1 / ρ_rad (u t)) *
              (∑ k ∈ Finset.range (K + 1),
                vSeq (u t) k *
                  ((if k = 0 then 0 else (S.N (k - 1)) ^ α * vSeq (u t) (k - 1) * vSeq (u t) k) -
                   (if k < K then (S.N k) ^ α * (vSeq (u t) (k + 1)) ^ 2 else 0))) +
            ∑ k ∈ Finset.range (K + 1), vSeq (u t) k * f t k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hX_eq_v k]
        field_simp [hρt.1.ne']
        ring
      rw [hstep, hflux, mul_zero, add_zero]
    rw [hsum_id]
    have hinv_ge1 : 1 ≤ 1 / ρ_rad (u t) := (one_le_div hρt.1).mpr hρt.2
    have henst_nn : 0 ≤ ν * shellEnstrophy S K (vSeq (u t)) :=
      mul_nonneg hν.le (Finset.sum_nonneg fun k _ => by positivity)
    have hdiss_le : -(1 / ρ_rad (u t)) * ν * shellEnstrophy S K (vSeq (u t)) ≤
        -ν * shellEnstrophy S K (vSeq (u t)) := by
      have hm := mul_le_mul_of_nonneg_right hinv_ge1 henst_nn
      linarith
    have habs := weighted_forcing_dissipation_absorption S hν 0 K (vSeq (u t)) (f t)
    have hE0_f : shellSobolevEnergy S 0 K (f t) = shellEnergy K (f t) := by
      unfold shellSobolevEnergy shellEnergy; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_; simp
    have hxf : (∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * (0 : ℝ)) * (vSeq (u t) k * f t k)) =
        ∑ k ∈ Finset.range (K + 1), vSeq (u t) k * f t k :=
      Finset.sum_congr rfl fun k _ => by simp
    have hen : (∑ k ∈ Finset.range (K + 1),
        (S.N k) ^ (2 * (0 : ℝ)) * ((S.N k) ^ 2 * (vSeq (u t) k) ^ 2)) =
        shellEnstrophy S K (vSeq (u t)) :=
      Finset.sum_congr rfl fun k _ => by simp
    rw [hE0_f, hxf, hen] at habs
    have hfen_le : (1 / (ν * (S.N 0) ^ 2)) * shellEnergy K (f t) ≤ r_en := by
      dsimp [r_en]; rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (hf_en t ht) (by positivity)
    have hv_en_nn : 0 ≤ (ν / 2) * shellEnstrophy S K (vSeq (u t)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => by positivity)
    linarith
  have hanti : AntitoneOn Ψ (Set.Icc 0 T) := by
    have hcont : ContinuousOn Ψ (Set.Icc 0 T) := by
      intro t ht; rcases hΨ_deriv t ht with ⟨d, hd, _⟩; exact hd.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ Ψ (interior (Set.Icc 0 T)) := by
      intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, _⟩
      exact hd.differentiableAt.differentiableWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont hdiff ?_
    intro t ht; rcases hΨ_deriv t (interior_subset ht) with ⟨d, hd, hd_le⟩
    rw [hd.deriv]; exact hd_le
  have hE0_eq : shellEnergy K (X 0) = shellEnergy K X₀ := by
    unfold shellEnergy; congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hX0 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
  have hE_traj : ∀ t ∈ Set.Icc 0 T, shellEnergy K (X t) ≤ E_max := by
    intro t ht
    have hle := hanti ⟨le_rfl, hT⟩ ht ht.1
    dsimp [Ψ] at hle
    rw [hE0_eq] at hle
    have hrt : r_en * t ≤ r_en * T :=
      mul_le_mul_of_nonneg_left ht.2 (div_nonneg hFen (mul_nonneg hν.le (sq_nonneg _)))
    have hrT : r_en * T = (T / (ν * (S.N 0) ^ 2)) * F_en := by dsimp [r_en]; ring
    dsimp [E_max]; linarith
  refine ⟨X, hX0, hX_gt, hE_traj, fun t ht k hk => ?_⟩
  have hρ_one : ρ_rad (u t) = 1 := by
    dsimp [ρ_rad]
    have hle : shellEnergy K (finToShellSeq (u t)) ≤ E_cut := by
      change shellEnergy K (X t) ≤ E_cut
      have := hE_traj t ht; dsimp [E_cut]; linarith
    rw [max_eq_left hle, div_self hEcut_pos.ne']
  have hv_eq : vSeq (u t) = X t := by
    funext j; dsimp [vSeq, X]; rw [hρ_one, one_mul]
  have hf_eq : (fun j => ρ_rad (u t) * f t j) = f t := by
    funext j; rw [hρ_one, one_mul]
  have hd := hX_G_deriv t ht k hk
  rwa [hv_eq, hf_eq] at hd

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
