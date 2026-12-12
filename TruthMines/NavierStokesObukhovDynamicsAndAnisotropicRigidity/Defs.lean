import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Foundational Structures for Infinite-Shell and Galerkin Viscous Obukhov Dynamics

Pure-kernel Lean 4 definitions and core algebraic identities for finite-cutoff Galerkin and full
infinite-shell (`K = ∞`) physical `L²`-scaled viscous Obukhov shell systems on general,
dyadic/geometric (`N_k = λ^k`, `N_k = N₀ λ^k`), and double-exponential (`N_k = N₀^(b^k)`)
frequency scales (cf. Stan Palasek, *Finite-time blow-up in an elementary model of the 3D
Navier–Stokes equations*, `arXiv:2605.13827v1`, May 2026; Alexander Kiselev and Andrej Zlatoš,
*On discrete models of the Euler equation*, *Int. Math. Res. Not.* (38):2315–2339, 2005,
`arXiv:math/0507129`): strictly increasing frequency scales `ScaleSequence`, Besov shell spaces
`𝒞^s`, smooth Fréchet shell spaces `𝒞^∞`, truncated and infinite-shell kinetic energies, Sobolev
shell energies `ℰ_{s,K}(X)`, and finite-cutoff and `K = ∞` physical Obukhov ODE vector fields.
-/

set_option autoImplicit false

namespace TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity

open scoped BigOperators

/-! ## Lacunary Obukhov frequency scales, Besov/Sobolev norms, and ODE vector fields -/

/-- Strictly increasing frequency scale sequence `1 ≤ N₀ < N₁ < N₂ < ⋯`
(`arXiv:2605.13827v1`, covering both standard dyadic/geometric scales `N_k = λ^k` with `N₀ = 1`
and super-exponential scales `N_k = N₀^(b^k)` with `N₀ > 1`). -/
structure ScaleSequence where
  N : ℕ → ℝ
  one_le_zero : 1 ≤ N 0
  strictMono : StrictMono N

theorem ScaleSequence.one_le (S : ScaleSequence) (k : ℕ) : 1 ≤ S.N k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact S.one_le_zero
  · exact le_trans S.one_le_zero (S.strictMono hk).le

theorem ScaleSequence.one_lt_of_pos (S : ScaleSequence) {k : ℕ} (hk : 0 < k) : 1 < S.N k :=
  lt_of_le_of_lt S.one_le_zero (S.strictMono hk)

theorem ScaleSequence.pos (S : ScaleSequence) (k : ℕ) : 0 < S.N k :=
  lt_of_lt_of_le zero_lt_one (S.one_le k)

theorem ScaleSequence.le_succ (S : ScaleSequence) (k : ℕ) : S.N k ≤ S.N (k + 1) :=
  le_of_lt (S.strictMono (Nat.lt_succ_self k))

/-- Standard geometric / dyadic frequency sequence `N_k = N₀ λ^k` (`N₀ ≥ 1`, `λ > 1`),
specializing at `N₀ = 1` to the classical Obukhov scale `N_k = λ^k`
(`arXiv:2605.13827v1` §1.1, Eq. (2), and Figure 1). -/
noncomputable def geometricScaleFn (N₀ lam : ℝ) (k : ℕ) : ℝ :=
  N₀ * lam ^ k

theorem geometricScaleFn_one_le {N₀ lam : ℝ} (hN₀ : 1 ≤ N₀) (hlam : 1 < lam) (k : ℕ) :
    1 ≤ geometricScaleFn N₀ lam k := by
  unfold geometricScaleFn
  have hpow : 1 ≤ lam ^ k := one_le_pow₀ hlam.le
  nlinarith

theorem geometricScaleFn_strictMono {N₀ lam : ℝ} (hN₀ : 1 ≤ N₀) (hlam : 1 < lam) :
    StrictMono (geometricScaleFn N₀ lam) := by
  intro j k hjk
  unfold geometricScaleFn
  have hNpos : 0 < N₀ := lt_of_lt_of_le zero_lt_one hN₀
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hlam hjk) hNpos

noncomputable def geometricScale (N₀ lam : ℝ) (hN₀ : 1 ≤ N₀) (hlam : 1 < lam) : ScaleSequence where
  N := geometricScaleFn N₀ lam
  one_le_zero := geometricScaleFn_one_le hN₀ hlam 0
  strictMono := geometricScaleFn_strictMono hN₀ hlam

/-- Classical dyadic/exponential Obukhov frequency sequence `N_k = λ^k` (`λ > 1`,
`arXiv:2605.13827v1` §1.1 & Figure 1). -/
noncomputable def dyadicScale (lam : ℝ) (hlam : 1 < lam) : ScaleSequence where
  N := fun k => lam ^ k
  one_le_zero := by simp
  strictMono := fun _ _ hjk => pow_lt_pow_right₀ hlam hjk

theorem dyadicScale_N_eq {lam : ℝ} (hlam : 1 < lam) (k : ℕ) :
    (dyadicScale lam hlam).N k = lam ^ k := rfl

theorem geometricScale_N_eq {N₀ lam : ℝ} (hN₀ : 1 ≤ N₀) (hlam : 1 < lam) (k : ℕ) :
    (geometricScale N₀ lam hN₀ hlam).N k = N₀ * lam ^ k := rfl

theorem dyadicScale_N_eq_geometricScale_one {lam : ℝ} (hlam : 1 < lam) (k : ℕ) :
    (dyadicScale lam hlam).N k = (geometricScale 1 lam le_rfl hlam).N k := by
  simp [dyadicScale, geometricScale, geometricScaleFn]

/-- Double-exponential frequency sequence `N_k = N₀^(b^k)` (`N₀ > 1`, `b > 1`,
`arXiv:2605.13827v1` Eq. (3)). -/
noncomputable def doubleExpScaleFn (N₀ b : ℝ) (k : ℕ) : ℝ :=
  N₀ ^ (b ^ k)

theorem doubleExpScaleFn_one_lt {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (k : ℕ) :
    1 < doubleExpScaleFn N₀ b k := by
  unfold doubleExpScaleFn
  exact Real.one_lt_rpow hN₀ (pow_pos (lt_trans zero_lt_one hb) k)

theorem doubleExpScaleFn_strictMono {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) :
    StrictMono (doubleExpScaleFn N₀ b) := by
  intro j k hjk
  unfold doubleExpScaleFn
  exact Real.rpow_lt_rpow_of_exponent_lt hN₀ (pow_lt_pow_right₀ hb hjk)

noncomputable def doubleExpScale (N₀ b : ℝ) (hN₀ : 1 < N₀) (hb : 1 < b) : ScaleSequence where
  N := doubleExpScaleFn N₀ b
  one_le_zero := (doubleExpScaleFn_one_lt hN₀ hb 0).le
  strictMono := doubleExpScaleFn_strictMono hN₀ hb

theorem doubleExpScale_prev_rpow_eq {N₀ b : ℝ} (hN₀ : 1 < N₀) (hb : 1 < b) (α : ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    ((doubleExpScale N₀ b hN₀ hb).N (k - 1)) ^ α =
      ((doubleExpScale N₀ b hN₀ hb).N k) ^ (α / b) := by
  have hNpos : 0 < N₀ := lt_trans zero_lt_one hN₀
  have hb0 : b ≠ 0 := (lt_trans zero_lt_one hb).ne'
  change (N₀ ^ (b ^ (k - 1))) ^ α = (N₀ ^ (b ^ k)) ^ (α / b)
  rw [← Real.rpow_mul hNpos.le, ← Real.rpow_mul hNpos.le]
  congr 1
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_rhs => rw [hk_eq, pow_succ]
  field_simp [hb0]

/-- `k`-th shell Besov weight `N_k^s |X_k|` (`arXiv:2605.13827v1` Definition 1.1). -/
noncomputable def shellBesovTerm (S : ScaleSequence) (s : ℝ) (X : ℕ → ℝ) (k : ℕ) : ℝ :=
  (S.N k) ^ s * |X k|

/-- Membership in the Besov shell space `𝒞^s = {X : sup_{k ≥ 0} N_k^s |X_k| < ∞}`. -/
def InShellBesov (S : ScaleSequence) (s : ℝ) (X : ℕ → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, shellBesovTerm S s X k ≤ M

/-- Membership in the smooth Fréchet shell space `𝒞^∞ = ⋂_{s > 0} 𝒞^s`. -/
def InShellSmooth (S : ScaleSequence) (X : ℕ → ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → InShellBesov S s X

/-- Truncated kinetic energy `e_K(X) = (1 / 2) ∑_{k=0}^K X_k²`. -/
noncomputable def shellEnergy (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (X k) ^ 2

theorem shellEnergy_nonneg (K : ℕ) (X : ℕ → ℝ) : 0 ≤ shellEnergy K X := by
  unfold shellEnergy
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- Uniform infinite-shell kinetic energy bound `(1 / 2) ∑_{k=0}^K X_k² ≤ E` across all `K ∈ ℕ`. -/
def HasInfiniteShellEnergyBound (E : ℝ) (X : ℕ → ℝ) : Prop :=
  ∀ K : ℕ, shellEnergy K X ≤ E

/-- Truncated enstrophy dissipation rate `∑_{k=0}^K N_k² X_k²`. -/
noncomputable def shellEnstrophy (S : ScaleSequence) (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (K + 1), (S.N k) ^ 2 * (X k) ^ 2

/-- Truncated Sobolev `H^s` shell energy `ℰ_{s,K}(X) = (1 / 2) ∑_{k=0}^K N_k^(2 s) X_k²`. -/
noncomputable def shellSobolevEnergy (S : ScaleSequence) (s : ℝ) (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  ((1 : ℝ) / 2) * ∑ k ∈ Finset.range (K + 1), (S.N k) ^ (2 * s) * (X k) ^ 2

theorem shellSobolevEnergy_nonneg (S : ScaleSequence) (s : ℝ) (K : ℕ) (X : ℕ → ℝ) :
    0 ≤ shellSobolevEnergy S s K X := by
  unfold shellSobolevEnergy
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_)
  exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) (2 * s)).le (sq_nonneg _)

theorem shellBesovTerm_le_sqrt_two_mul_shellSobolevEnergy (S : ScaleSequence) (s : ℝ)
    {K k : ℕ} (hk : k ≤ K) (X : ℕ → ℝ) :
    shellBesovTerm S s X k ≤ Real.sqrt (2 * shellSobolevEnergy S s K X) := by
  have hk_mem : k ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  have hsingle : (S.N k) ^ (2 * s) * (X k) ^ 2 ≤ 2 * shellSobolevEnergy S s K X := by
    unfold shellSobolevEnergy
    have hsum :
        (S.N k) ^ (2 * s) * (X k) ^ 2 ≤
          ∑ j ∈ Finset.range (K + 1), (S.N j) ^ (2 * s) * (X j) ^ 2 :=
      Finset.single_le_sum
        (fun j _ => mul_nonneg (Real.rpow_pos_of_pos (S.pos j) (2 * s)).le (sq_nonneg _))
        hk_mem
    linarith
  have hsq_eq : (shellBesovTerm S s X k) ^ 2 = (S.N k) ^ (2 * s) * (X k) ^ 2 := by
    unfold shellBesovTerm
    rw [mul_pow, sq_abs, ← Real.rpow_natCast ((S.N k) ^ s) 2, ← Real.rpow_mul (S.pos k).le]
    ring_nf
  have hnn : 0 ≤ shellBesovTerm S s X k := by
    unfold shellBesovTerm
    exact mul_nonneg (Real.rpow_pos_of_pos (S.pos k) s).le (abs_nonneg _)
  rw [← Real.sqrt_sq hnn, hsq_eq]
  exact Real.sqrt_le_sqrt hsingle

/-- Galerkin-truncated physical `L²`-shell Obukhov vector field (`arXiv:2605.13827v1` Eq. (2)). -/
noncomputable def obukhovPhysicalRHS (S : ScaleSequence) (ν α : ℝ) (K : ℕ)
    (X f : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * (S.N k) ^ 2 * X k +
    (if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
    (if k < K then (S.N k) ^ α * (X (k + 1)) ^ 2 else 0) +
    f k

/-- Full infinite-shell (`K = ∞`) physical `L²`-shell Obukhov vector field
`X_k' = -ν N_k² X_k + N_{k-1}^α X_{k-1} X_k 1_{k ≥ 1} - N_k^α X_{k+1}² + f_k`
(`arXiv:2605.13827v1` Eq. (2)). -/
noncomputable def obukhovInfinitePhysicalRHS (S : ScaleSequence) (ν α : ℝ)
    (X f : ℕ → ℝ) (k : ℕ) : ℝ :=
  -ν * (S.N k) ^ 2 * X k +
    (if k = 0 then 0 else (S.N (k - 1)) ^ α * X (k - 1) * X k) -
    (S.N k) ^ α * (X (k + 1)) ^ 2 +
    f k

theorem obukhovPhysicalRHS_eq_infinite_of_lt (S : ScaleSequence) (ν α : ℝ) {K k : ℕ}
    (hk : k < K) (X f : ℕ → ℝ) :
    obukhovPhysicalRHS S ν α K X f k = obukhovInfinitePhysicalRHS S ν α X f k := by
  unfold obukhovPhysicalRHS obukhovInfinitePhysicalRHS
  simp [hk]

end TruthMines.NavierStokesObukhovDynamicsAndAnisotropicRigidity
