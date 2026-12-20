module

public import TruthMines.Core.Geometry.EuclideanPeriodization
public import TruthMines.Core.Geometry.QuaternionRotation

/-!
# Three-Dimensional Lennard-Jones Cluster Energy and Global Ground States

Defines the normalized three-dimensional Lennard-Jones pair potential
`V_LJ(r) = r⁻¹² - 2 r⁻⁶` (attaining its unique global minimum `-1` at the equilibrium pair
distance `r = 1`), the `N`-particle configurational energy
`E_LJ(X) = ∑_{i < j} V_LJ(dist(X_i, X_j))` on `ℝ³`, and the global ground-state predicate
`IsLJGlobalMinimizer`, together with elementary monotonicity, lower-bound, sign, and symmetry
identities.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LennardJonesClusterDiameter

open TruthMines.QuaternionRotation

/-- Three-dimensional Euclidean space `ℝ³` equipped with the `L²` metric. -/
abbrev Space3 : Type := TruthMines.Core.EuclideanPeriodization.Space 3

/-- The normalized Lennard-Jones pair potential `V_LJ(r) = r⁻¹² - 2 r⁻⁶`, parameterized so that
the equilibrium pair distance is `r = 1` with `V_LJ(1) = -1`. -/
noncomputable def ljPairPotential (r : ℝ) : ℝ :=
  r ^ (-12 : ℤ) - 2 * r ^ (-6 : ℤ)

/-- Total pairwise Lennard-Jones potential energy `∑_{i < j} V_LJ(dist(X_i, X_j))` of an
`N`-particle configuration `X : Fin N → ℝ³`. -/
noncomputable def ljEnergy {N : ℕ} (X : Fin N → Space3) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ljPairPotential (dist (X i) (X j))

/-- A collision-free `N`-particle configuration `X : Fin N → ℝ³` is a global Lennard-Jones ground
state (global minimizer) if its particles occupy pairwise distinct positions and `E_LJ(X) ≤ E_LJ(Y)`
for every collision-free `N`-particle configuration `Y`. -/
def IsLJGlobalMinimizer {N : ℕ} (X : Fin N → Space3) : Prop :=
  Function.Injective X ∧ ∀ Y : Fin N → Space3, Function.Injective Y → ljEnergy X ≤ ljEnergy Y

theorem ljPairPotential_eq_inv_pow (r : ℝ) :
    ljPairPotential r = (r ^ 12)⁻¹ - 2 * (r ^ 6)⁻¹ := by
  unfold ljPairPotential
  rw [zpow_neg, zpow_neg]
  norm_cast

theorem ljPairPotential_eq_sq (r : ℝ) :
    ljPairPotential r = ((r ^ 6)⁻¹ - 1) ^ 2 - 1 := by
  rw [ljPairPotential_eq_inv_pow, ← inv_pow, ← inv_pow]
  ring

@[simp] theorem ljPairPotential_one : ljPairPotential 1 = -1 := by
  rw [ljPairPotential_eq_sq]
  norm_num

theorem neg_one_le_ljPairPotential (r : ℝ) : -1 ≤ ljPairPotential r := by
  rw [ljPairPotential_eq_sq]
  linarith [sq_nonneg ((r ^ 6)⁻¹ - 1)]

theorem ljPairPotential_le_zero_of_half_le_pow_six {r : ℝ} (h : (1 / 2 : ℝ) ≤ r ^ 6) :
    ljPairPotential r ≤ 0 := by
  have hr6_pos : (0 : ℝ) < r ^ 6 := by linarith
  rw [ljPairPotential_eq_inv_pow]
  have h12 : (r ^ 12)⁻¹ = (r ^ 6)⁻¹ * (r ^ 6)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [h12]
  have hinv_le : (r ^ 6)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hr6_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hinv_nn : 0 ≤ (r ^ 6)⁻¹ := inv_nonneg.mpr hr6_pos.le
  nlinarith

theorem ljPairPotential_strictMonoOn_Ici_one :
    StrictMonoOn ljPairPotential (Set.Ici (1 : ℝ)) := by
  intro a ha b hb hab
  have ha1 : (1 : ℝ) ≤ a := ha
  have hb1 : (1 : ℝ) ≤ b := hb
  have ha_pos : (0 : ℝ) < a := by linarith
  have hb_pos : (0 : ℝ) < b := by linarith
  have ha6_ge : (1 : ℝ) ≤ a ^ 6 := one_le_pow₀ ha1
  have hb6_gt : a ^ 6 < b ^ 6 := pow_lt_pow_left₀ hab ha_pos.le (by decide)
  have ha6_pos : (0 : ℝ) < a ^ 6 := by positivity
  have hb6_pos : (0 : ℝ) < b ^ 6 := by positivity
  have hinv_lt : (b ^ 6)⁻¹ < (a ^ 6)⁻¹ := inv_strictAnti₀ ha6_pos hb6_gt
  have hinv_le_one : (a ^ 6)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha6_ge
  have hinv_b_pos : (0 : ℝ) < (b ^ 6)⁻¹ := inv_pos.mpr hb6_pos
  rw [ljPairPotential_eq_sq a, ljPairPotential_eq_sq b]
  nlinarith

theorem ljPairPotential_mono_Ici_one {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ljPairPotential a ≤ ljPairPotential b :=
  ljPairPotential_strictMonoOn_Ici_one.monotoneOn ha (ha.trans hab) hab

/-- Symmetric off-diagonal double-sum representation of `2 * E_LJ(X)`. -/
theorem two_mul_ljEnergy_eq_sum_ne {N : ℕ} (X : Fin N → Space3) :
    2 * ljEnergy X =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i), ljPairPotential (dist (X i) (X j)) := by
  unfold ljEnergy
  have hswap :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), ljPairPotential (dist (X i) (X j))) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), ljPairPotential (dist (X i) (X j)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [dist_comm]
  rw [two_mul]
  conv_lhs => arg 2; rw [hswap]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_union]
  · refine Finset.sum_congr ?_ fun j _ => rfl
    ext j
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => h.lt_or_gt.symm⟩
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact lt_asymm h1 h2

/-- Sanity witness confirming `IsLJGlobalMinimizer` is non-vacuous at `N = 2`: two particles at
unit equilibrium separation attain the global minimum energy `-1`. -/
theorem exists_isLJGlobalMinimizer_two :
    ∃ X : Fin 2 → Space3, IsLJGlobalMinimizer X := by
  let X : Fin 2 → Space3 := ![mk3 0 0 0, mk3 1 0 0]
  refine ⟨X, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exfalso
      have h := congrArg (fun v : Space3 => v 0) hij
      simp [X] at h
    · exfalso
      have h := congrArg (fun v : Space3 => v 0) hij
      simp [X] at h
    · rfl
  · intro Y _
    have hX : ljEnergy X = -1 := by
      unfold ljEnergy
      rw [Fin.sum_univ_two]
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero]
      have hd : dist (X 0) (X 1) = 1 := by
        rw [dist_eq_norm]
        have hsq : ‖X 0 - X 1‖ ^ 2 = 1 := by
          rw [norm_sq_eq_three]
          simp [X]
        have hn : 0 ≤ ‖X 0 - X 1‖ := norm_nonneg _
        nlinarith
      rw [hd, ljPairPotential_one]
    have hY : -1 ≤ ljEnergy Y := by
      unfold ljEnergy
      rw [Fin.sum_univ_two]
      have hf0 : Finset.univ.filter ((0 : Fin 2) < ·) = {1} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 2) < ·) = ∅ := by decide
      rw [hf0, hf1, Finset.sum_singleton, Finset.sum_empty, add_zero]
      exact neg_one_le_ljPairPotential _
    linarith

end TruthMines.LennardJonesClusterDiameter
