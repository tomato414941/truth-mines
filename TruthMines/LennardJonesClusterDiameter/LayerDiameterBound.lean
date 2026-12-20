module

public import TruthMines.LennardJonesClusterDiameter.Defs
import TruthMines.LennardJonesClusterDiameter.PoissonMinorant
import TruthMines.LennardJonesClusterDiameter.FccUpperBound

/-!
# Explicit All-`N` Sub-Half Linear Diameter Upper Bound for 3D Lennard-Jones Ground States

Combines the weighted 3D rational-Poisson stability bound (`weighted_lj_lower_bound`) and the
scaled face-centered cubic cluster energy upper bound (`ljEnergy_fccCluster_le`) with a
unit-layer skeleton extraction along the cluster diameter axis to establish an explicit all-`N`
sub-half linear diameter bound for three-dimensional `N`-particle Lennard-Jones global ground
states (`IsLJGlobalMinimizer X`):

* **`lj_globalMinimizer_diam_le`**:
  `Metric.diam (Set.range X) ≤ (497 / 1000 : ℝ) * (N : ℝ) + 18 * (N : ℝ) ^ ((2 : ℝ) / 3) + 326`
  for every `N : ℕ` and every global ground state `X : Fin N → ℝ³`.
* **`lj_globalMinimizer_diam_lt_half`**:
  `Metric.diam (Set.range X) < (N : ℝ) / 2` for every `N ≥ 254237645375` (`= 6335³`) and every
  global ground state `X : Fin N → ℝ³`.

## Proof Outline

1. **Diameter-axis projection & non-empty unit layers**: Project `X` onto the unit vector `u`
   joining a diameter-attaining pair `(X i₀, X i₁)` (`d = dist (X i₀) (X i₁)`). Every particle
   projection lies in `[0, d]`, and for `d > 1` every unit layer `[0, 1]` and `(k, k + 1]`
   (`1 ≤ k < D = ⌈d⌉`) contains at least one particle; otherwise translating the right side by
   `-ε • u` strictly decreases all cross-cut pair distances while keeping them `> 1`, strictly
   lowering `E_LJ(X)`.
2. **1D amortized skeleton & cross-attraction bounds**: Choosing one skeleton particle per unit
   layer (`|S| = D`, `|Sᶜ| = N - D`), an inductive amortized boundary potential with weight
   `73 / 100` bounds the within-skeleton pairwise attraction by `(137 / 100) * D`, while each
   surplus particle in `Sᶜ` has total cross-attraction to `S` at most `411 / 100`.
3. **Weighted 3D Bochner convex combination**: Applying `weighted_lj_lower_bound` with weights
   `w_i = 1 / 5` on `S` and `w_i = 1` on `Sᶜ` cancels all surplus-surplus pair repulsions and
   attractions against the 3D stability constant `2969 / 250`, yielding
   `-(3791 / 250) * N + (41793 / 3125) * D ≤ E_LJ(X)`. Pairing against `ljEnergy_fccCluster_le`
   gives `D ≤ (41525 / 83586) * N + O(N^{2/3})` with `41525 / 83586 ≈ 0.49679 < 497 / 1000 < 1 / 2`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.LennardJonesClusterDiameter

open TruthMines.QuaternionRotation

/-! ## Section 1: Monotone Pair-Attraction Envelope and Telescoping Tail Sum -/

/-- Nonnegative nonincreasing pair-attraction envelope `g(u) = 1` for `u ≤ 1` and
`g(u) = -V_LJ(u) = 2 u⁻⁶ - u⁻¹²` for `u > 1`. -/
private noncomputable def ljAttraction (u : ℝ) : ℝ :=
  if u ≤ 1 then 1 else -ljPairPotential u

private theorem ljAttraction_of_le_one {u : ℝ} (hu : u ≤ 1) : ljAttraction u = 1 := by
  simp [ljAttraction, hu]

private theorem ljAttraction_eq_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    ljAttraction u = 2 * (u ^ 6)⁻¹ - (u ^ 12)⁻¹ := by
  unfold ljAttraction
  by_cases h1 : u ≤ 1
  · have heq : u = 1 := le_antisymm h1 hu
    subst heq
    norm_num
  · simp only [h1, ↓reduceIte, ljPairPotential_eq_inv_pow]
    ring

private theorem ljAttraction_nonneg (u : ℝ) : 0 ≤ ljAttraction u := by
  unfold ljAttraction
  by_cases hu : u ≤ 1
  · simp [hu]
  · simp only [hu, ↓reduceIte, Left.nonneg_neg_iff]
    have hu' : 1 < u := lt_of_not_ge hu
    apply ljPairPotential_le_zero_of_half_le_pow_six
    have h1 : (1 : ℝ) ≤ u ^ 6 := one_le_pow₀ hu'.le
    linarith

private theorem ljAttraction_le_one (u : ℝ) : ljAttraction u ≤ 1 := by
  unfold ljAttraction
  by_cases hu : u ≤ 1
  · simp [hu]
  · simp only [hu, ↓reduceIte]
    linarith [neg_one_le_ljPairPotential u]

private theorem ljAttraction_antitone : Antitone ljAttraction := by
  intro a b hab
  unfold ljAttraction
  by_cases hb : b ≤ 1
  · have ha : a ≤ 1 := hab.trans hb
    simp [ha, hb]
  · by_cases ha : a ≤ 1
    · simp only [ha, hb, ↓reduceIte]
      linarith [neg_one_le_ljPairPotential b]
    · simp only [ha, hb, ↓reduceIte, neg_le_neg_iff]
      exact ljPairPotential_mono_Ici_one (lt_of_not_ge ha).le hab

private theorem neg_ljAttraction_le_ljPairPotential {u r : ℝ} (hur : u ≤ r) :
    -ljAttraction u ≤ ljPairPotential r := by
  have h1 : -ljAttraction r ≤ ljPairPotential r := by
    unfold ljAttraction
    by_cases hr : r ≤ 1
    · simp only [hr, ↓reduceIte]
      exact neg_one_le_ljPairPotential r
    · simp [hr]
  linarith [ljAttraction_antitone hur]

private theorem inv_pow_six_le_telescope {x : ℝ} (hx : 1 ≤ x) :
    ((x + 1) ^ 6)⁻¹ ≤ (1 / 5 : ℝ) * ((x ^ 5)⁻¹ - ((x + 1) ^ 5)⁻¹) := by
  have hx_pos : 0 < x := by linarith
  have hx1_pos : 0 < x + 1 := by linarith
  have hx5_pos : 0 < x ^ 5 := by positivity
  have hx1_5_pos : 0 < (x + 1) ^ 5 := by positivity
  have hx1_6_pos : 0 < (x + 1) ^ 6 := by positivity
  suffices hnn : 0 ≤ (1 / 5 : ℝ) * ((x ^ 5)⁻¹ - ((x + 1) ^ 5)⁻¹) - ((x + 1) ^ 6)⁻¹ by linarith
  have hsub :
      (1 / 5 : ℝ) * ((x ^ 5)⁻¹ - ((x + 1) ^ 5)⁻¹) - ((x + 1) ^ 6)⁻¹ =
        (15 * x ^ 4 + 20 * x ^ 3 + 15 * x ^ 2 + 6 * x + 1) /
          (5 * x ^ 5 * (x + 1) ^ 6) := by
    field_simp [hx5_pos.ne', hx1_5_pos.ne', hx1_6_pos.ne']
    ring
  rw [hsub]
  positivity

private theorem sum_telescope_pow_five_le :
    ∀ M : ℕ,
      (∑ m ∈ Finset.Ico 4 M,
        ((((m - 1 : ℕ) : ℝ) ^ 5)⁻¹ - (((m : ℕ) : ℝ) ^ 5)⁻¹)) ≤ (1 / 243 : ℝ) := by
  have hexact : ∀ k : ℕ,
      (∑ m ∈ Finset.Ico 4 (4 + k),
        ((((m - 1 : ℕ) : ℝ) ^ 5)⁻¹ - (((m : ℕ) : ℝ) ^ 5)⁻¹)) =
        (1 / 243 : ℝ) - ((((3 + k : ℕ) : ℝ) ^ 5)⁻¹) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        rw [show 4 + (k + 1) = (4 + k) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega : 4 ≤ 4 + k), ih]
        have hsub : 4 + k - 1 = 3 + k := by omega
        have hnext : 4 + k = 3 + (k + 1) := by omega
        rw [hsub, hnext]
        ring
  intro M
  by_cases hM : M < 4
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · obtain ⟨k, rfl⟩ : ∃ k, M = 4 + k := ⟨M - 4, by omega⟩
    rw [hexact k]
    have hnn : (0 : ℝ) ≤ ((((3 + k : ℕ) : ℝ) ^ 5)⁻¹) := by positivity
    linarith

private theorem sum_ljAttraction_Ico_two_le (M : ℕ) :
    (∑ m ∈ Finset.Ico 2 M, ljAttraction (m : ℝ)) ≤ 9 / 250 := by
  by_cases hM2 : M ≤ 2
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    norm_num
  · by_cases hM3 : M = 3
    · subst hM3
      have hset : Finset.Ico 2 3 = {2} := by decide
      rw [hset, Finset.sum_singleton, Nat.cast_ofNat,
        ljAttraction_eq_of_one_le (by norm_num)]
      norm_num
    · have hM4 : 4 ≤ M := by omega
      have hsplit :
          Finset.Ico 2 M = ({2, 3} : Finset ℕ) ∪ Finset.Ico 4 M := by
        ext m
        simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        omega
      have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Ico 4 M) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
        simp only [Finset.mem_Ico] at hm2
        omega
      rw [hsplit, Finset.sum_union hdisj, Finset.sum_pair (by decide)]
      have h2 : ljAttraction ((2 : ℕ) : ℝ) = 127 / 4096 := by
        rw [Nat.cast_ofNat, ljAttraction_eq_of_one_le (by norm_num)]
        norm_num
      have h3 : ljAttraction ((3 : ℕ) : ℝ) ≤ 2 / 729 := by
        rw [Nat.cast_ofNat, ljAttraction_eq_of_one_le (by norm_num)]
        norm_num
      have htail :
          (∑ m ∈ Finset.Ico 4 M, ljAttraction (m : ℝ)) ≤
            (2 / 5 : ℝ) * (∑ m ∈ Finset.Ico 4 M,
              ((((m - 1 : ℕ) : ℝ) ^ 5)⁻¹ - (((m : ℕ) : ℝ) ^ 5)⁻¹)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hm4 : 4 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
          have : 1 ≤ m := by omega
          exact_mod_cast this
        rw [ljAttraction_eq_of_one_le hm1]
        have hm_sub : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ m)]
          norm_num
        have hx1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
          have : 1 ≤ m - 1 := by omega
          exact_mod_cast this
        have htele := inv_pow_six_le_telescope hx1
        rw [← hm_sub] at htele
        have h12_nn : (0 : ℝ) ≤ ((m : ℝ) ^ 12)⁻¹ := by positivity
        linarith
      have hsum5 := sum_telescope_pow_five_le M
      linarith

/-! ## Section 2: Piecewise-Monotone Bounds on 1D Cross and Skeleton Potentials -/

private theorem cross_step {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    (ha0 : 0 ≤ a) (hb1 : b ≤ 1)
    (hnum :
      2 * ((1 + a) ^ 6)⁻¹ - ((1 + a) ^ 12)⁻¹ +
        (2 * ((2 - b) ^ 6)⁻¹ - ((2 - b) ^ 12)⁻¹) ≤ 1038 / 1000) :
    ljAttraction (1 + x) + ljAttraction (2 - x) ≤ 1038 / 1000 := by
  have h1 : ljAttraction (1 + x) ≤ ljAttraction (1 + a) :=
    ljAttraction_antitone (by linarith)
  have h2 : ljAttraction (2 - x) ≤ ljAttraction (2 - b) :=
    ljAttraction_antitone (by linarith)
  have e1 : ljAttraction (1 + a) = 2 * ((1 + a) ^ 6)⁻¹ - ((1 + a) ^ 12)⁻¹ :=
    ljAttraction_eq_of_one_le (by linarith)
  have e2 : ljAttraction (2 - b) = 2 * ((2 - b) ^ 6)⁻¹ - ((2 - b) ^ 12)⁻¹ :=
    ljAttraction_eq_of_one_le (by linarith)
  linarith

private theorem cross_pair_attraction_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ljAttraction (1 + x) + ljAttraction (2 - x) ≤ 1038 / 1000 := by
  rcases le_total x (1 / 16) with h1 | h1
  · exact cross_step hx0 h1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total x (1 / 8) with h2 | h2
  · exact cross_step h1 h2 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total x (1 / 4) with h3 | h3
  · exact cross_step h2 h3 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total x (1 / 2) with h4 | h4
  · exact cross_step h3 h4 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total x (3 / 4) with h5 | h5
  · exact cross_step h4 h5 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total x (7 / 8) with h6 | h6
  · exact cross_step h5 h6 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total x (15 / 16) with h7 | h7
  · exact cross_step h6 h7 (by norm_num) (by norm_num) (by norm_num)
  · exact cross_step h7 hx1 (by norm_num) (by norm_num) (by norm_num)

private theorem h_neg_step {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (ha : -1 ≤ a)
    (hnum : 1 + (2 * ((2 + a) ^ 6)⁻¹ - ((2 + a) ^ 12)⁻¹) + (73 / 100 : ℝ) * b ≤ 133 / 100) :
    1 + ljAttraction (2 + z) + (73 / 100 : ℝ) * z ≤ 133 / 100 := by
  have h1 : ljAttraction (2 + z) ≤ ljAttraction (2 + a) :=
    ljAttraction_antitone (by linarith)
  have e1 : ljAttraction (2 + a) = 2 * ((2 + a) ^ 6)⁻¹ - ((2 + a) ^ 12)⁻¹ :=
    ljAttraction_eq_of_one_le (by linarith)
  linarith

private theorem h_pos_step {a b z : ℝ} (haz : a ≤ z) (hzb : z ≤ b) (ha : 0 ≤ a)
    (hnum :
      (1 / 2 : ℝ) + (1 / 2 : ℝ) * (2 * ((1 + a / 2) ^ 6)⁻¹ - ((1 + a / 2) ^ 12)⁻¹) +
        (2 * ((2 + a) ^ 6)⁻¹ - ((2 + a) ^ 12)⁻¹) + (73 / 100 : ℝ) * b ≤ 133 / 100) :
    (1 / 2 : ℝ) + (1 / 2 : ℝ) * ljAttraction (1 + z / 2) + ljAttraction (2 + z) +
      (73 / 100 : ℝ) * z ≤ 133 / 100 := by
  have h1 : ljAttraction (1 + z / 2) ≤ ljAttraction (1 + a / 2) :=
    ljAttraction_antitone (by linarith)
  have h2 : ljAttraction (2 + z) ≤ ljAttraction (2 + a) :=
    ljAttraction_antitone (by linarith)
  have e1 : ljAttraction (1 + a / 2) = 2 * ((1 + a / 2) ^ 6)⁻¹ - ((1 + a / 2) ^ 12)⁻¹ :=
    ljAttraction_eq_of_one_le (by linarith)
  have e2 : ljAttraction (2 + a) = 2 * ((2 + a) ^ 6)⁻¹ - ((2 + a) ^ 12)⁻¹ :=
    ljAttraction_eq_of_one_le (by linarith)
  linarith

private theorem amortized_triple_le {t₀ t₁ t₂ : ℝ}
    (ht₀ : 0 ≤ t₀ ∧ t₀ ≤ 1) (_ht₁ : 0 ≤ t₁ ∧ t₁ ≤ 1) (ht₂ : 0 ≤ t₂ ∧ t₂ ≤ 1) :
    (1 / 2 : ℝ) * ljAttraction (1 + t₁ - t₀) +
      (1 / 2 : ℝ) * ljAttraction (1 + t₂ - t₁) +
      ljAttraction (2 + t₂ - t₀) + (73 / 100 : ℝ) * (t₂ - t₀) ≤ 133 / 100 := by
  set z : ℝ := t₂ - t₀
  have hz_lo : -1 ≤ z := by dsimp [z]; linarith
  have hz_hi : z ≤ 1 := by dsimp [z]; linarith
  have h2z : 2 + t₂ - t₀ = 2 + z := by dsimp [z]; ring
  rw [h2z]
  rcases le_total z 0 with hz0 | hz0
  · have hadj :
        (1 / 2 : ℝ) * ljAttraction (1 + t₁ - t₀) +
          (1 / 2 : ℝ) * ljAttraction (1 + t₂ - t₁) ≤ 1 := by
      linarith [ljAttraction_le_one (1 + t₁ - t₀), ljAttraction_le_one (1 + t₂ - t₁)]
    suffices hneg : 1 + ljAttraction (2 + z) + (73 / 100 : ℝ) * z ≤ 133 / 100 by linarith
    rcases le_total z (-15 / 16) with c1 | c1
    · exact h_neg_step hz_lo c1 (by norm_num) (by norm_num)
    rcases le_total z (-7 / 8) with c2 | c2
    · exact h_neg_step c1 c2 (by norm_num) (by norm_num)
    rcases le_total z (-13 / 16) with c3 | c3
    · exact h_neg_step c2 c3 (by norm_num) (by norm_num)
    rcases le_total z (-3 / 4) with c4 | c4
    · exact h_neg_step c3 c4 (by norm_num) (by norm_num)
    rcases le_total z (-5 / 8) with c5 | c5
    · exact h_neg_step c4 c5 (by norm_num) (by norm_num)
    rcases le_total z (-1 / 2) with c6 | c6
    · exact h_neg_step c5 c6 (by norm_num) (by norm_num)
    rcases le_total z (-1 / 4) with c7 | c7
    · exact h_neg_step c6 c7 (by norm_num) (by norm_num)
    · exact h_neg_step c7 hz0 (by norm_num) (by norm_num)
  · have hadj :
        (1 / 2 : ℝ) * ljAttraction (1 + t₁ - t₀) +
          (1 / 2 : ℝ) * ljAttraction (1 + t₂ - t₁) ≤
          (1 / 2 : ℝ) + (1 / 2 : ℝ) * ljAttraction (1 + z / 2) := by
      rcases le_total (1 + z / 2) (1 + t₁ - t₀) with hhalf | hhalf
      · linarith [ljAttraction_antitone hhalf, ljAttraction_le_one (1 + t₂ - t₁)]
      · have hother : 1 + z / 2 ≤ 1 + t₂ - t₁ := by dsimp [z] at hhalf ⊢; linarith
        linarith [ljAttraction_le_one (1 + t₁ - t₀), ljAttraction_antitone hother]
    suffices hpos :
        (1 / 2 : ℝ) + (1 / 2 : ℝ) * ljAttraction (1 + z / 2) +
          ljAttraction (2 + z) + (73 / 100 : ℝ) * z ≤ 133 / 100 by linarith
    rcases le_total z (1 / 4) with c1 | c1
    · exact h_pos_step hz0 c1 (by norm_num) (by norm_num)
    rcases le_total z (1 / 2) with c2 | c2
    · exact h_pos_step c1 c2 (by norm_num) (by norm_num)
    rcases le_total z (5 / 8) with c3 | c3
    · exact h_pos_step c2 c3 (by norm_num) (by norm_num)
    rcases le_total z (3 / 4) with c4 | c4
    · exact h_pos_step c3 c4 (by norm_num) (by norm_num)
    rcases le_total z (13 / 16) with c5 | c5
    · exact h_pos_step c4 c5 (by norm_num) (by norm_num)
    rcases le_total z (7 / 8) with c6 | c6
    · exact h_pos_step c5 c6 (by norm_num) (by norm_num)
    rcases le_total z (15 / 16) with c7 | c7
    · exact h_pos_step c6 c7 (by norm_num) (by norm_num)
    · exact h_pos_step c7 hz_hi (by norm_num) (by norm_num)

/-! ## Section 3: 1D Skeleton Amortized Sum and Surplus Cross-Attraction Sum -/

private noncomputable def symSkelHalf (D : ℕ) (y : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a ∈ Finset.range D, ∑ b ∈ (Finset.range D).erase a,
    ljAttraction |y a - y b|

private theorem symSkelHalf_succ (D : ℕ) (y : ℕ → ℝ) :
    symSkelHalf (D + 1) y - symSkelHalf D y =
      ∑ a ∈ Finset.range D, ljAttraction |y D - y a| := by
  unfold symSkelHalf
  have hrange : Finset.range (D + 1) = insert D (Finset.range D) := Finset.range_add_one
  have hD_not : D ∉ Finset.range D := by simp
  rw [hrange, Finset.sum_insert hD_not]
  have herase_top : (insert D (Finset.range D)).erase D = Finset.range D :=
    Finset.erase_insert hD_not
  rw [herase_top]
  have hinner :
      (∑ a ∈ Finset.range D, ∑ b ∈ (insert D (Finset.range D)).erase a,
        ljAttraction |y a - y b|) =
      (∑ a ∈ Finset.range D, ljAttraction |y D - y a|) +
        ∑ a ∈ Finset.range D, ∑ b ∈ (Finset.range D).erase a,
          ljAttraction |y a - y b| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_ne : a ≠ D := ne_of_lt (Finset.mem_range.mp ha)
    have herase_a : (insert D (Finset.range D)).erase a =
        insert D ((Finset.range D).erase a) :=
      Finset.erase_insert_of_ne ha_ne.symm
    have hD_not_erase : D ∉ (Finset.range D).erase a := fun h =>
      hD_not (Finset.mem_of_mem_erase h)
    rw [herase_a, Finset.sum_insert hD_not_erase, abs_sub_comm (y a) (y D)]
  rw [hinner]
  ring

private theorem sum_tail_below_le (m : ℕ) (y : ℕ → ℝ)
    (hy : ∀ k < m + 3, (k : ℝ) ≤ y k ∧ y k ≤ (k : ℝ) + 1) :
    (∑ a ∈ Finset.range m, ljAttraction |y (m + 2) - y a|) ≤ 9 / 250 := by
  let idx : ℕ → ℕ := fun a => m + 1 - a
  have hterm : ∀ a ∈ Finset.range m,
      ljAttraction |y (m + 2) - y a| ≤ ljAttraction ((idx a : ℕ) : ℝ) := by
    intro a ha
    have ha_lt : a < m := Finset.mem_range.mp ha
    have htop := (hy (m + 2) (by omega)).1
    have hbot := (hy a (by omega)).2
    have hdiff : ((idx a : ℕ) : ℝ) ≤ y (m + 2) - y a := by
      dsimp only [idx]
      rw [Nat.cast_sub (by omega : a ≤ m + 1)]
      push_cast at htop hbot ⊢
      linarith
    have hpos : 0 ≤ ((idx a : ℕ) : ℝ) := Nat.cast_nonneg _
    have habs : |y (m + 2) - y a| = y (m + 2) - y a := abs_of_nonneg (by linarith)
    rw [habs]
    exact ljAttraction_antitone hdiff
  refine (Finset.sum_le_sum hterm).trans ?_
  have hinj : ∀ a₁ ∈ Finset.range m, ∀ a₂ ∈ Finset.range m, idx a₁ = idx a₂ → a₁ = a₂ := by
    intro a₁ h1 a₂ h2 heq
    have l1 := Finset.mem_range.mp h1
    have l2 := Finset.mem_range.mp h2
    dsimp only [idx] at heq
    omega
  have himg : ((Finset.range m).image idx).sum (fun j : ℕ => ljAttraction (j : ℝ)) =
      ∑ a ∈ Finset.range m, ljAttraction ((idx a : ℕ) : ℝ) := Finset.sum_image hinj
  rw [← himg]
  have hsub : (Finset.range m).image idx ⊆ Finset.Ico 2 (m + 2) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨a, ha, rfl⟩
    have ha_lt := Finset.mem_range.mp ha
    simp only [Finset.mem_Ico, idx]
    omega
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun j _ _ => ljAttraction_nonneg _)).trans (sum_ljAttraction_Ico_two_le (m + 2))

/-- **1D Skeleton Pairwise Attraction Bound**: for `D` points `y_0, ..., y_{D - 1}` with
`y_k ∈ [k, k + 1]`, the symmetric off-diagonal sum of pairwise attractions is at most
`2 * (137 / 100) * D`. -/
private theorem skeleton_sym_attraction_sum_le (D : ℕ) (y : ℕ → ℝ)
    (hy : ∀ k < D, (k : ℝ) ≤ y k ∧ y k ≤ (k : ℝ) + 1) :
    (∑ a ∈ Finset.range D, ∑ b ∈ (Finset.range D).erase a, ljAttraction |y a - y b|) ≤
      2 * (137 / 100 : ℝ) * (D : ℝ) := by
  suffices hhalf : symSkelHalf D y ≤ (137 / 100 : ℝ) * (D : ℝ) by
    unfold symSkelHalf at hhalf
    linarith
  by_cases hD0 : D = 0
  · subst hD0; simp [symSkelHalf]
  by_cases hD1 : D = 1
  · subst hD1
    simp [symSkelHalf]
    norm_num
  have hD2 : 2 ≤ D := by omega
  obtain ⟨M, rfl⟩ : ∃ M, D = M + 2 := ⟨D - 2, by omega⟩
  let t : ℕ → ℝ := fun k => y k - (k : ℝ)
  have ht : ∀ k < M + 2, 0 ≤ t k ∧ t k ≤ 1 := by
    intro k hk
    dsimp only [t]
    have hk' := hy k hk
    constructor <;> linarith
  have hpot : ∀ m : ℕ, m ≤ M →
      symSkelHalf (m + 2) y - (1 / 2 : ℝ) * ljAttraction |y (m + 1) - y m| +
        (73 / 100 : ℝ) * (t (m + 1) + t m) ≤
        (137 / 100 : ℝ) * ((m + 2 : ℕ) : ℝ) - 1 / 2 := by
    intro m hm
    induction m with
    | zero =>
        have hs0 : symSkelHalf 0 y = 0 := by simp [symSkelHalf]
        have hs1 : symSkelHalf 1 y = 0 := by
          have h1 := symSkelHalf_succ 0 y
          simp at h1
          linarith
        have hs2 : symSkelHalf 2 y = ljAttraction |y 1 - y 0| := by
          have h2 := symSkelHalf_succ 1 y
          simp [hs1] at h2
          linarith
        rw [hs2]
        have ht0 := ht 0 (by omega)
        have ht1 := ht 1 (by omega)
        have hg1 := ljAttraction_le_one |y 1 - y 0|
        push_cast
        linarith
    | succ m ih =>
        have ihm := ih (by omega)
        have hstep := symSkelHalf_succ (m + 2) y
        have hsplit_range :
            Finset.range (m + 2) = insert (m + 1) (insert m (Finset.range m)) := by
          rw [Finset.range_add_one, Finset.range_add_one]
        have hnot1 : m + 1 ∉ insert m (Finset.range m) := by
          simp only [Finset.mem_insert, Finset.mem_range]; omega
        have hnot0 : m ∉ Finset.range m := by simp
        rw [hsplit_range, Finset.sum_insert hnot1, Finset.sum_insert hnot0] at hstep
        have ht0 := ht m (by omega)
        have ht1 := ht (m + 1) (by omega)
        have ht2 := ht (m + 2) (by omega)
        have habs01 : |y (m + 1) - y m| = 1 + t (m + 1) - t m := by
          have hd : y (m + 1) - y m = 1 + t (m + 1) - t m := by
            dsimp only [t]; push_cast; ring
          rw [hd, abs_of_nonneg (by linarith)]
        have habs12 : |y (m + 2) - y (m + 1)| = 1 + t (m + 2) - t (m + 1) := by
          have hd : y (m + 2) - y (m + 1) = 1 + t (m + 2) - t (m + 1) := by
            dsimp only [t]; push_cast; ring
          rw [hd, abs_of_nonneg (by linarith)]
        have habs02 : |y (m + 2) - y m| = 2 + t (m + 2) - t m := by
          have hd : y (m + 2) - y m = 2 + t (m + 2) - t m := by
            dsimp only [t]; push_cast; ring
          rw [hd, abs_of_nonneg (by linarith)]
        have htrip := amortized_triple_le ht0 ht1 ht2
        rw [← habs01, ← habs12, ← habs02] at htrip
        have htail : (∑ a ∈ Finset.range m, ljAttraction |y (m + 2) - y a|) ≤ 9 / 250 :=
          sum_tail_below_le m y (fun k hk => hy k (by omega))
        push_cast at ihm ⊢
        linarith
  have hM := hpot M le_rfl
  have htM0 := (ht M (by omega)).1
  have htM1 := (ht (M + 1) (by omega)).1
  have hgM := ljAttraction_le_one |y (M + 1) - y M|
  linarith

/-- **Surplus-to-Skeleton Cross-Attraction Bound**: for `D` points `y_0, ..., y_{D - 1}` with
`y_k ∈ [k, k + 1]` and any point `z ≥ 0`, the total pair attraction from `z` to the skeleton is at
most `411 / 100`. -/
private theorem cross_attraction_sum_le (D : ℕ) (y : ℕ → ℝ)
    (hy : ∀ k < D, (k : ℝ) ≤ y k ∧ y k ≤ (k : ℝ) + 1) {z : ℝ} (hz : 0 ≤ z) :
    (∑ k ∈ Finset.range D, ljAttraction |z - y k|) ≤ 411 / 100 := by
  let k₀ : ℕ := Nat.floor z
  have hk₀_le : (k₀ : ℝ) ≤ z := Nat.floor_le hz
  have hz_lt : z < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one z
  let x : ℝ := z - (k₀ : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx1 : x ≤ 1 := by dsimp [x]; linarith
  let low : ℕ → ℝ := fun k => if k + 3 ≤ k₀ then ljAttraction |z - y k| else 0
  let high : ℕ → ℝ := fun k => if k₀ + 3 ≤ k then ljAttraction |z - y k| else 0
  let pairL : ℕ → ℝ := fun k => if k + 2 = k₀ then ljAttraction |z - y k| else 0
  let pairR : ℕ → ℝ := fun k => if k = k₀ + 2 then ljAttraction |z - y k| else 0
  let mid3 : ℕ → ℝ := fun k =>
    if k + 1 = k₀ ∨ k = k₀ ∨ k = k₀ + 1 then ljAttraction |z - y k| else 0
  have hpt : ∀ k ∈ Finset.range D,
      ljAttraction |z - y k| ≤ low k + pairL k + pairR k + mid3 k + high k := by
    intro k _
    have hg_nn := ljAttraction_nonneg |z - y k|
    dsimp only [low, high, pairL, pairR, mid3]
    split_ifs <;> first | linarith | omega
  have hsum_split :
      (∑ k ∈ Finset.range D, ljAttraction |z - y k|) ≤
        (∑ k ∈ Finset.range D, low k) +
        ((∑ k ∈ Finset.range D, pairL k) + (∑ k ∈ Finset.range D, pairR k)) +
        (∑ k ∈ Finset.range D, mid3 k) +
        (∑ k ∈ Finset.range D, high k) := by
    refine (Finset.sum_le_sum hpt).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith
  have hlow : (∑ k ∈ Finset.range D, low k) ≤ 9 / 250 := by
    dsimp only [low]
    rw [← Finset.sum_filter]
    let idxL : ℕ → ℕ := fun k => k₀ - 1 - k
    have hterm : ∀ k ∈ (Finset.range D).filter (fun k => k + 3 ≤ k₀),
        ljAttraction |z - y k| ≤ ljAttraction ((idxL k : ℕ) : ℝ) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkD, hk3⟩
      have hyk := (hy k (Finset.mem_range.mp hkD)).2
      have hdiff : ((idxL k : ℕ) : ℝ) ≤ z - y k := by
        dsimp only [idxL]
        rw [Nat.cast_sub (by omega : k ≤ k₀ - 1), Nat.cast_sub (by omega : 1 ≤ k₀)]
        push_cast
        linarith
      have hnn : 0 ≤ ((idxL k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_of_nonneg (by linarith)]
      exact ljAttraction_antitone hdiff
    refine (Finset.sum_le_sum hterm).trans ?_
    have hinj : ∀ a₁ ∈ (Finset.range D).filter (fun k => k + 3 ≤ k₀),
        ∀ a₂ ∈ (Finset.range D).filter (fun k => k + 3 ≤ k₀),
        idxL a₁ = idxL a₂ → a₁ = a₂ := by
      intro a₁ h1 a₂ h2 heq
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      dsimp only [idxL] at heq
      omega
    have himgL :
        (((Finset.range D).filter (fun k => k + 3 ≤ k₀)).image idxL).sum
          (fun m : ℕ => ljAttraction (m : ℝ)) =
        ∑ k ∈ (Finset.range D).filter (fun k => k + 3 ≤ k₀),
          ljAttraction ((idxL k : ℕ) : ℝ) := Finset.sum_image hinj
    rw [← himgL]
    have hsub : ((Finset.range D).filter (fun k => k + 3 ≤ k₀)).image idxL ⊆
        Finset.Ico 2 k₀ := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      have hk3 := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_Ico, idxL]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => ljAttraction_nonneg _)).trans (sum_ljAttraction_Ico_two_le k₀)
  have hhigh : (∑ k ∈ Finset.range D, high k) ≤ 9 / 250 := by
    dsimp only [high]
    rw [← Finset.sum_filter]
    let idxH : ℕ → ℕ := fun k => k - k₀ - 1
    have hterm : ∀ k ∈ (Finset.range D).filter (fun k => k₀ + 3 ≤ k),
        ljAttraction |z - y k| ≤ ljAttraction ((idxH k : ℕ) : ℝ) := by
      intro k hk
      rcases Finset.mem_filter.mp hk with ⟨hkD, hk3⟩
      have hyk := (hy k (Finset.mem_range.mp hkD)).1
      have hdiff : ((idxH k : ℕ) : ℝ) ≤ y k - z := by
        dsimp only [idxH]
        rw [Nat.cast_sub (by omega : 1 ≤ k - k₀), Nat.cast_sub (by omega : k₀ ≤ k)]
        push_cast
        linarith
      have hnn : 0 ≤ ((idxH k : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      exact ljAttraction_antitone hdiff
    refine (Finset.sum_le_sum hterm).trans ?_
    have hinj : ∀ a₁ ∈ (Finset.range D).filter (fun k => k₀ + 3 ≤ k),
        ∀ a₂ ∈ (Finset.range D).filter (fun k => k₀ + 3 ≤ k),
        idxH a₁ = idxH a₂ → a₁ = a₂ := by
      intro a₁ h1 a₂ h2 heq
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      dsimp only [idxH] at heq
      omega
    have himgH :
        (((Finset.range D).filter (fun k => k₀ + 3 ≤ k)).image idxH).sum
          (fun m : ℕ => ljAttraction (m : ℝ)) =
        ∑ k ∈ (Finset.range D).filter (fun k => k₀ + 3 ≤ k),
          ljAttraction ((idxH k : ℕ) : ℝ) := Finset.sum_image hinj
    rw [← himgH]
    have hsub : ((Finset.range D).filter (fun k => k₀ + 3 ≤ k)).image idxH ⊆
        Finset.Ico 2 D := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
      rcases Finset.mem_filter.mp hk with ⟨hkD, hk3⟩
      have hk_lt := Finset.mem_range.mp hkD
      simp only [Finset.mem_Ico, idxH]
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun m _ _ => ljAttraction_nonneg _)).trans (sum_ljAttraction_Ico_two_le D)
  have hpairL : (∑ k ∈ Finset.range D, pairL k) ≤ ljAttraction (1 + x) := by
    by_cases hk2 : 2 ≤ k₀
    · have hle : ∀ k ∈ Finset.range D,
          pairL k ≤ if k = k₀ - 2 then ljAttraction (1 + x) else 0 := by
        intro k hk
        dsimp only [pairL]
        by_cases heq : k + 2 = k₀
        · have hk_eq : k = k₀ - 2 := by omega
          have hL1 : (if k + 2 = k₀ then ljAttraction |z - y k| else 0) =
              ljAttraction |z - y k| := by simp [heq]
          have hL2 : (if k = k₀ - 2 then ljAttraction (1 + x) else 0) =
              ljAttraction (1 + x) := by simp [hk_eq]
          rw [hL1, hL2]
          have hyk := (hy k (Finset.mem_range.mp hk)).2
          have hdiff : 1 + x ≤ z - y k := by
            dsimp only [x]
            have hcast : (k₀ : ℝ) = (k : ℝ) + 2 := by exact_mod_cast heq.symm
            linarith
          rw [abs_of_nonneg (by linarith)]
          exact ljAttraction_antitone hdiff
        · have hk_ne : k ≠ k₀ - 2 := by omega
          simp [heq, hk_ne]
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_ite_eq' (Finset.range D) (k₀ - 2)]
      split_ifs <;> linarith [ljAttraction_nonneg (1 + x)]
    · have hzero : ∀ k ∈ Finset.range D, pairL k = 0 := by
        intro k _
        dsimp only [pairL]
        have hne : k + 2 ≠ k₀ := by omega
        simp [hne]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      exact ljAttraction_nonneg _
  have hpairR : (∑ k ∈ Finset.range D, pairR k) ≤ ljAttraction (2 - x) := by
    have hle : ∀ k ∈ Finset.range D,
        pairR k ≤ if k = k₀ + 2 then ljAttraction (2 - x) else 0 := by
      intro k hk
      dsimp only [pairR]
      by_cases heq : k = k₀ + 2
      · have hR1 : (if k = k₀ + 2 then ljAttraction |z - y k| else 0) =
            ljAttraction |z - y k| := by simp [heq]
        have hR2 : (if k = k₀ + 2 then ljAttraction (2 - x) else 0) =
            ljAttraction (2 - x) := by simp [heq]
        rw [hR1, hR2]
        have hyk := (hy k (Finset.mem_range.mp hk)).1
        have hdiff : 2 - x ≤ y k - z := by
          dsimp only [x]
          have hcast : (k : ℝ) = (k₀ : ℝ) + 2 := by exact_mod_cast heq
          linarith
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        exact ljAttraction_antitone hdiff
      · simp [heq]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [Finset.sum_ite_eq' (Finset.range D) (k₀ + 2)]
    split_ifs <;> linarith [ljAttraction_nonneg (2 - x)]
  have hmid3 : (∑ k ∈ Finset.range D, mid3 k) ≤ 3 := by
    dsimp only [mid3]
    rw [← Finset.sum_filter]
    let M3 : Finset ℕ := insert (k₀ - 1) (insert k₀ {k₀ + 1})
    have hsub : (Finset.range D).filter
        (fun k => k + 1 = k₀ ∨ k = k₀ ∨ k = k₀ + 1) ⊆ M3 := by
      intro k hk
      have hc := (Finset.mem_filter.mp hk).2
      simp only [M3, Finset.mem_insert, Finset.mem_singleton]
      omega
    have h1 :
        (∑ k ∈ (Finset.range D).filter (fun k => k + 1 = k₀ ∨ k = k₀ ∨ k = k₀ + 1),
          ljAttraction |z - y k|) ≤
        ∑ _k ∈ (Finset.range D).filter (fun k => k + 1 = k₀ ∨ k = k₀ ∨ k = k₀ + 1),
          (1 : ℝ) :=
      Finset.sum_le_sum fun k _ => ljAttraction_le_one _
    have h2 :
        (∑ _k ∈ (Finset.range D).filter (fun k => k + 1 = k₀ ∨ k = k₀ ∨ k = k₀ + 1),
          (1 : ℝ)) ≤
        ∑ _k ∈ M3, (1 : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by norm_num
    have hcard : M3.card ≤ 3 := by
      dsimp only [M3]
      have c1 := Finset.card_insert_le (k₀ - 1) (insert k₀ {k₀ + 1})
      have c2 := Finset.card_insert_le k₀ {k₀ + 1}
      have c3 : ({k₀ + 1} : Finset ℕ).card = 1 := Finset.card_singleton _
      omega
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
    have hcard_r : (M3.card : ℝ) ≤ 3 := by exact_mod_cast hcard
    linarith
  have hpair_sum := cross_pair_attraction_le hx0 hx1
  linarith

/-! ## Section 4: 3D Diameter-Axis Projection, Non-Empty Unit Layers, and Main Diameter Theorems -/

private noncomputable def dot3 (a b : Space3) : ℝ :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

private theorem dot3_self (a : Space3) : dot3 a a = ‖a‖ ^ 2 := by
  rw [norm_sq_eq_three]; unfold dot3; ring

private theorem norm_sub_sq_dot3 (a b : Space3) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * dot3 a b + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_three, norm_sq_eq_three, norm_sq_eq_three]
  simp [dot3]
  ring

private theorem norm_add_sq_dot3 (a b : Space3) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * dot3 a b + ‖b‖ ^ 2 := by
  rw [norm_sq_eq_three, norm_sq_eq_three, norm_sq_eq_three]
  simp [dot3]
  ring

private theorem dot3_sub_left (a b c : Space3) :
    dot3 (a - b) c = dot3 a c - dot3 b c := by
  simp [dot3]; ring

private theorem dot3_smul_left (s : ℝ) (a b : Space3) :
    dot3 (s • a) b = s * dot3 a b := by
  simp [dot3]; ring

private theorem dot3_smul_right (s : ℝ) (a b : Space3) :
    dot3 a (s • b) = s * dot3 a b := by
  simp [dot3]; ring

private theorem abs_dot3_le (a b : Space3) : |dot3 a b| ≤ ‖a‖ * ‖b‖ := by
  have hid : ‖a‖ ^ 2 * ‖b‖ ^ 2 - (dot3 a b) ^ 2 =
      (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 1 * b 2 - a 2 * b 1) ^ 2 := by
    rw [norm_sq_eq_three, norm_sq_eq_three]
    unfold dot3
    ring
  have hsq : |dot3 a b| ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (a 0 * b 1 - a 1 * b 0),
      sq_nonneg (a 0 * b 2 - a 2 * b 0),
      sq_nonneg (a 1 * b 2 - a 2 * b 1)]
  have hnn : 0 ≤ ‖a‖ * ‖b‖ := mul_nonneg (norm_nonneg a) (norm_nonneg b)
  nlinarith [abs_nonneg (dot3 a b)]

private def inLayer (k : ℕ) (y : ℝ) : Prop :=
  if k = 0 then 0 ≤ y ∧ y ≤ 1 else (k : ℝ) < y ∧ y ≤ (k : ℝ) + 1

private theorem inLayer_bounds {k : ℕ} {y : ℝ} (h : inLayer k y) :
    (k : ℝ) ≤ y ∧ y ≤ (k : ℝ) + 1 := by
  unfold inLayer at h
  by_cases hk : k = 0
  · subst hk; simp at h ⊢; exact h
  · simp only [hk, ↓reduceIte] at h
    exact ⟨h.1.le, h.2⟩

private theorem inLayer_disjoint {k₁ k₂ : ℕ} {y : ℝ}
    (h1 : inLayer k₁ y) (h2 : inLayer k₂ y) : k₁ = k₂ := by
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  have hk2_ne : k₂ ≠ 0 := by omega
  have b1 := (inLayer_bounds h1).2
  unfold inLayer at h2
  simp only [hk2_ne, ↓reduceIte] at h2
  have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by
    have : k₁ + 1 ≤ k₂ := by omega
    exact_mod_cast this
  linarith

/-- **Explicit All-`N` Sub-Half Linear Diameter Upper Bound**: every three-dimensional
`N`-particle Lennard-Jones global ground state `X : Fin N → ℝ³` has Euclidean diameter at most
`(497 / 1000) * N + 18 * N^{2/3} + 326`. -/
theorem lj_globalMinimizer_diam_le {N : ℕ} (X : Fin N → Space3)
    (hX : IsLJGlobalMinimizer X) :
    Metric.diam (Set.range X) ≤
      (497 / 1000 : ℝ) * (N : ℝ) + 18 * (N : ℝ) ^ ((2 : ℝ) / 3) + 326 := by
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hrpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hN_nn _
  by_cases hN0 : N = 0
  · subst hN0
    have hempty : Set.range X = ∅ := by
      ext x
      simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
      intro i
      exact Fin.elim0 i
    rw [hempty, Metric.diam_empty]
    linarith
  have : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN0⟩⟩
  obtain ⟨⟨i₀, i₁⟩, _, hmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin N × Fin N))
      (fun p => dist (X p.1) (X p.2)) Finset.univ_nonempty
  have hdist_le : ∀ i j : Fin N, dist (X i) (X j) ≤ dist (X i₀) (X i₁) := fun i j =>
    hmax (i, j) (Finset.mem_univ _)
  set d : ℝ := dist (X i₀) (X i₁)
  have hdiam_le_d : Metric.diam (Set.range X) ≤ d :=
    Metric.diam_le_of_forall_dist_le dist_nonneg (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      exact hdist_le i j)
  by_cases hd1_le : d ≤ 1
  · linarith
  have hd1 : 1 < d := lt_of_not_ge hd1_le
  have hd_pos : 0 < d := by linarith
  have hd_norm : ‖X i₁ - X i₀‖ = d := by
    dsimp [d]; rw [dist_comm, dist_eq_norm]
  let u : Space3 := d⁻¹ • (X i₁ - X i₀)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), hd_norm,
      inv_mul_cancel₀ hd_pos.ne']
  let proj : Space3 → ℝ := fun x => dot3 (x - X i₀) u
  have hproj_sub : ∀ x y : Space3, proj x - proj y = dot3 (x - y) u := by
    intro x y
    dsimp [proj]
    rw [← dot3_sub_left]
    have hsub : (x - X i₀) - (y - X i₀) = x - y := by abel
    rw [hsub]
  have hproj_lip : ∀ x y : Space3, |proj x - proj y| ≤ dist x y := by
    intro x y
    rw [hproj_sub, dist_eq_norm]
    calc |dot3 (x - y) u| ≤ ‖x - y‖ * ‖u‖ := abs_dot3_le _ _
      _ = ‖x - y‖ := by rw [hu_norm, mul_one]
  have hproj_i₀ : proj (X i₀) = 0 := by
    dsimp [proj]; simp [dot3]
  have hproj_i₁ : proj (X i₁) = d := by
    dsimp [proj, u]
    rw [dot3_smul_right, dot3_self, hd_norm]
    field_simp [hd_pos.ne']
  have hproj_nonneg : ∀ i : Fin N, 0 ≤ proj (X i) := by
    intro i
    have hsub : (X i - X i₀) - (X i₁ - X i₀) = X i - X i₁ := by abel
    have hle : ‖X i - X i₁‖ ^ 2 ≤ d ^ 2 := by
      rw [← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hdist_le i i₁) 2
    rw [← hsub, norm_sub_sq_dot3, hd_norm] at hle
    have hdot : dot3 (X i - X i₀) (X i₁ - X i₀) = d * proj (X i) := by
      dsimp [proj, u]
      rw [dot3_smul_right]
      field_simp [hd_pos.ne']
    have hnn : 0 ≤ ‖X i - X i₀‖ ^ 2 := sq_nonneg _
    nlinarith
  let D : ℕ := Nat.ceil d
  have hD_ge2 : 2 ≤ D := by
    have : 1 < D := (Nat.lt_ceil).mpr (by exact_mod_cast hd1)
    omega
  have hd_le_D : d ≤ (D : ℝ) := Nat.le_ceil d
  have hDm1_lt_d : ((D - 1 : ℕ) : ℝ) < d := (Nat.lt_ceil).mp (by omega : D - 1 < D)
  -- Step 1: Every unit layer `k < D` contains at least one particle of the global minimizer `X`.
  have hLayer_nonempty : ∀ k < D, ∃ i : Fin N, inLayer k (proj (X i)) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact ⟨i₀, by simp [inLayer, hproj_i₀]⟩
    by_cases hk_top : k = D - 1
    · subst hk_top
      refine ⟨i₁, ?_⟩
      have hne0 : D - 1 ≠ 0 := by omega
      unfold inLayer
      simp only [hne0, ↓reduceIte, hproj_i₁]
      refine ⟨hDm1_lt_d, ?_⟩
      rw [Nat.cast_sub (by omega : 1 ≤ D)]
      norm_num
      exact hd_le_D
    · by_contra hEmpty
      have hsplit_i : ∀ i : Fin N, (k : ℝ) + 1 < proj (X i) ∨ proj (X i) ≤ (k : ℝ) := by
        intro i
        have hni : ¬ inLayer k (proj (X i)) := fun h => hEmpty ⟨i, h⟩
        unfold inLayer at hni
        simp only [hk0, ↓reduceIte, not_and_or, not_lt, not_le] at hni
        exact hni.symm
      let isRight : Fin N → Prop := fun i => (k : ℝ) + 1 < proj (X i)
      have : DecidablePred isRight := Classical.decPred _
      have hi₀_left : ¬ isRight i₀ := by
        dsimp [isRight]; rw [hproj_i₀]
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith
      have hi₁_right : isRight i₁ := by
        dsimp [isRight]; rw [hproj_i₁]
        have hk_le : (k : ℝ) + 1 ≤ ((D - 1 : ℕ) : ℝ) := by
          have : k + 1 ≤ D - 1 := by omega
          exact_mod_cast this
        linarith
      have hnot_right_le : ∀ i : Fin N, ¬ isRight i → proj (X i) ≤ (k : ℝ) := by
        intro i hnr
        rcases hsplit_i i with hr | hl
        · exact False.elim (hnr hr)
        · exact hl
      let C_cross : Finset (Fin N × Fin N) :=
        Finset.univ.filter fun p => ¬ isRight p.1 ∧ isRight p.2
      have hmem_i₀₁ : (i₀, i₁) ∈ C_cross := by
        simp [C_cross, hi₀_left, hi₁_right]
      have hC_ne : C_cross.Nonempty := ⟨(i₀, i₁), hmem_i₀₁⟩
      let δ : ℝ := C_cross.inf' hC_ne
        (fun p => proj (X p.2) - proj (X p.1) - 1)
      have hδ_pos : 0 < δ := by
        change 0 < C_cross.inf' hC_ne (fun p => proj (X p.2) - proj (X p.1) - 1)
        rw [Finset.lt_inf'_iff]
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with ⟨hl, hr⟩
        have h1 := hnot_right_le p.1 hl
        dsimp [isRight] at hr
        linarith
      have hδ_le : ∀ a b : Fin N, ¬ isRight a → isRight b →
          1 + δ ≤ proj (X b) - proj (X a) := by
        intro a b ha hb
        have hmem : (a, b) ∈ C_cross := by simp [C_cross, ha, hb]
        have hinf : δ ≤ proj (X b) - proj (X a) - 1 :=
          Finset.inf'_le (fun p : Fin N × Fin N => proj (X p.2) - proj (X p.1) - 1) hmem
        linarith
      let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
      have hε_δ : ε ≤ δ / 2 := min_le_left _ _
      have hε_half : ε ≤ 1 / 2 := min_le_right _ _
      let Y : Fin N → Space3 := fun i => if isRight i then X i - ε • u else X i
      have hcross_dist : ∀ a b : Fin N, ¬ isRight a → isRight b →
          1 < dist (Y a) (Y b) ∧ dist (Y a) (Y b) < dist (X a) (X b) := by
        intro a b ha hb
        have hYa : Y a = X a := by simp [Y, ha]
        have hYb : Y b = X b - ε • u := by simp [Y, hb]
        rw [hYa, hYb]
        have hgap := hδ_le a b ha hb
        have hproj_shift : proj (X b - ε • u) - proj (X a) = proj (X b) - proj (X a) - ε := by
          rw [hproj_sub, hproj_sub]
          have hsub : (X b - ε • u) - X a = (X b - X a) - ε • u := by abel
          rw [hsub, dot3_sub_left, dot3_smul_left, dot3_self, hu_norm]
          ring
        have hgt1 : 1 < dist (X a) (X b - ε • u) := by
          have h1 : 1 < proj (X b - ε • u) - proj (X a) := by linarith
          have h2 : proj (X b - ε • u) - proj (X a) ≤ |proj (X b - ε • u) - proj (X a)| :=
            le_abs_self _
          have h3 := hproj_lip (X b - ε • u) (X a)
          rw [dist_comm]
          linarith
        have hlt_dist : dist (X a) (X b - ε • u) < dist (X a) (X b) := by
          have hsq : dist (X a) (X b - ε • u) ^ 2 < dist (X a) (X b) ^ 2 := by
            rw [dist_comm (X a), dist_comm (X a), dist_eq_norm, dist_eq_norm]
            have hsub : (X b - ε • u) - X a = (X b - X a) - ε • u := by abel
            rw [hsub, norm_sub_sq_dot3, dot3_smul_right, ← hproj_sub,
              norm_smul, Real.norm_of_nonneg hε_pos.le, hu_norm, mul_one]
            nlinarith
          nlinarith [dist_nonneg (x := X a) (y := X b - ε • u),
            dist_nonneg (x := X a) (y := X b)]
        exact ⟨hgt1, hlt_dist⟩
      have hY_inj : Function.Injective Y := by
        intro i j hij
        by_contra hne
        by_cases hi : isRight i <;> by_cases hj : isRight j
        · dsimp [Y] at hij
          simp only [hi, hj, ↓reduceIte] at hij
          have heq : X i = X j := by
            have := congrArg (· + ε • u) hij
            simpa using this
          exact hne (hX.1 heq)
        · have hc := (hcross_dist j i hj hi).1
          rw [hij, dist_self] at hc
          linarith
        · have hc := (hcross_dist i j hi hj).1
          rw [hij, dist_self] at hc
          linarith
        · dsimp [Y] at hij
          simp only [hi, hj, ↓reduceIte] at hij
          exact hne (hX.1 hij)
      have hpair_le : ∀ i j : Fin N,
          ljPairPotential (dist (Y i) (Y j)) ≤ ljPairPotential (dist (X i) (X j)) := by
        intro i j
        by_cases hi : isRight i <;> by_cases hj : isRight j
        · have hd_eq : dist (Y i) (Y j) = dist (X i) (X j) := by
            dsimp [Y]; simp only [hi, hj, ↓reduceIte, dist_eq_norm]
            have hsub : (X i - ε • u) - (X j - ε • u) = X i - X j := by abel
            rw [hsub]
          rw [hd_eq]
        · obtain ⟨h1, hlt⟩ := hcross_dist j i hj hi
          rw [dist_comm (Y j)] at h1
          rw [dist_comm (Y j), dist_comm (X j)] at hlt
          exact (ljPairPotential_strictMonoOn_Ici_one h1.le (h1.trans hlt).le hlt).le
        · obtain ⟨h1, hlt⟩ := hcross_dist i j hi hj
          exact (ljPairPotential_strictMonoOn_Ici_one h1.le (h1.trans hlt).le hlt).le
        · have hd_eq : dist (Y i) (Y j) = dist (X i) (X j) := by
            dsimp [Y]; simp only [hi, hj, ↓reduceIte]
          rw [hd_eq]
      have hi₀_ne_i₁ : i₀ ≠ i₁ := by
        intro heq; subst heq
        simp [d] at hd1
        linarith
      have hpair_strict :
          ∃ i : Fin N, ∃ j ∈ Finset.univ.filter (i < ·),
            ljPairPotential (dist (Y i) (Y j)) < ljPairPotential (dist (X i) (X j)) := by
        rcases lt_or_gt_of_ne hi₀_ne_i₁ with hlt_idx | hgt_idx
        · refine ⟨i₀, i₁, by simp [hlt_idx], ?_⟩
          obtain ⟨h1, hlt⟩ := hcross_dist i₀ i₁ hi₀_left hi₁_right
          exact ljPairPotential_strictMonoOn_Ici_one h1.le (h1.trans hlt).le hlt
        · refine ⟨i₁, i₀, by simp [hgt_idx], ?_⟩
          obtain ⟨h1, hlt⟩ := hcross_dist i₀ i₁ hi₀_left hi₁_right
          rw [dist_comm (Y i₀)] at h1
          rw [dist_comm (Y i₀), dist_comm (X i₀)] at hlt
          exact ljPairPotential_strictMonoOn_Ici_one h1.le (h1.trans hlt).le hlt
      rcases hpair_strict with ⟨i_s, j_s, hj_s, hstrict_s⟩
      have hE_lt : ljEnergy Y < ljEnergy X := by
        unfold ljEnergy
        refine Finset.sum_lt_sum
          (fun i _ => Finset.sum_le_sum fun j _ => hpair_le i j)
          ⟨i_s, Finset.mem_univ _, ?_⟩
        exact Finset.sum_lt_sum (fun j _ => hpair_le i_s j) ⟨j_s, hj_s, hstrict_s⟩
      exact absurd (hX.2 Y hY_inj) (not_le_of_gt hE_lt)
  -- Step 2: Extract `D` injective skeleton indices and apply the weighted 3D stability bound.
  let skel : ℕ → Fin N := fun k =>
    if hk : k < D then Classical.choose (hLayer_nonempty k hk) else i₀
  have hskel_layer : ∀ k < D, inLayer k (proj (X (skel k))) := by
    intro k hk
    dsimp [skel]
    simp only [hk, ↓reduceDIte]
    exact Classical.choose_spec (hLayer_nonempty k hk)
  have hskel_inj : ∀ a ∈ Finset.range D, ∀ b ∈ Finset.range D, skel a = skel b → a = b := by
    intro a ha b hb heq
    have la := hskel_layer a (Finset.mem_range.mp ha)
    have lb := hskel_layer b (Finset.mem_range.mp hb)
    rw [heq] at la
    exact inLayer_disjoint la lb
  let S : Finset (Fin N) := (Finset.range D).image skel
  have hS_card : S.card = D := by
    dsimp [S]
    rw [Finset.card_image_of_injOn hskel_inj, Finset.card_range]
  have hD_le_N : D ≤ N := by
    calc D = S.card := hS_card.symm
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_univ S
      _ = N := Fintype.card_fin N
  have hSc_card : Sᶜ.card = N - D := by
    rw [Finset.card_compl, Fintype.card_fin, hS_card]
  let y : ℕ → ℝ := fun k => proj (X (skel k))
  have hy_bounds : ∀ k < D, (k : ℝ) ≤ y k ∧ y k ≤ (k : ℝ) + 1 := fun k hk =>
    inLayer_bounds (hskel_layer k hk)
  let w : Fin N → ℝ := fun i => if i ∈ S then (1 / 5 : ℝ) else 1
  have hw_nn : ∀ i : Fin N, 0 ≤ w i := by
    intro i; dsimp [w]; split_ifs <;> norm_num
  have hw_sq_sum :
      (∑ i : Fin N, w i ^ 2) = (1 / 25 : ℝ) * (D : ℝ) + ((N : ℝ) - (D : ℝ)) := by
    rw [← Finset.sum_add_sum_compl S]
    have hs1 : (∑ i ∈ S, w i ^ 2) = (1 / 25 : ℝ) * (D : ℝ) := by
      have hcongr : ∀ i ∈ S, w i ^ 2 = (1 / 25 : ℝ) := by
        intro i hi; dsimp [w]; simp only [hi, ↓reduceIte]; norm_num
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hS_card]
      ring
    have hs2 : (∑ i ∈ Sᶜ, w i ^ 2) = (N : ℝ) - (D : ℝ) := by
      have hcongr : ∀ i ∈ Sᶜ, w i ^ 2 = (1 : ℝ) := by
        intro i hi
        have hni : i ∉ S := Finset.mem_compl.mp hi
        dsimp [w]; simp only [hni, ↓reduceIte]; norm_num
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        hSc_card, Nat.cast_sub hD_le_N]
    rw [hs1, hs2]
  let pen : Fin N → Fin N → ℝ := fun i j =>
    if i ∈ S then
      if j ∈ S then (24 / 25 : ℝ) * ljAttraction |proj (X i) - proj (X j)|
      else (4 / 5 : ℝ) * ljAttraction |proj (X i) - proj (X j)|
    else
      if j ∈ S then (4 / 5 : ℝ) * ljAttraction |proj (X i) - proj (X j)|
      else 0
  have hpen_symm : ∀ i j : Fin N, pen i j = pen j i := by
    intro i j
    dsimp [pen]
    rw [abs_sub_comm (proj (X i)) (proj (X j))]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]
  have hpair_decomp : ∀ i j : Fin N,
      w i * w j * ljPairPotential (dist (X i) (X j)) - pen i j ≤
        ljPairPotential (dist (X i) (X j)) := by
    intro i j
    have hv : -ljAttraction |proj (X i) - proj (X j)| ≤
        ljPairPotential (dist (X i) (X j)) :=
      neg_ljAttraction_le_ljPairPotential (hproj_lip (X i) (X j))
    dsimp [w, pen]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi, hj, ↓reduceIte] <;> linarith
  have hE_ge_decomp :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        w i * w j * ljPairPotential (dist (X i) (X j))) -
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), pen i j) ≤ ljEnergy X := by
    unfold ljEnergy
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hpair_decomp i j
  have h2pen :
      2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), pen i j) =
        ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· ≠ i), pen i j := by
    have hswap :
        (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), pen i j) =
          ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (· < i), pen i j := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · exact hpen_symm j i
      · rfl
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
  have hpen_S : ∀ i ∈ S,
      (∑ j ∈ Finset.univ.filter (· ≠ i), pen i j) =
        (24 / 25 : ℝ) * (∑ j ∈ S.erase i, ljAttraction |proj (X i) - proj (X j)|) +
          (4 / 5 : ℝ) * (∑ j ∈ Sᶜ, ljAttraction |proj (X i) - proj (X j)|) := by
    intro i hi
    have hpart : Finset.univ.filter (· ≠ i) = S.erase i ∪ Sᶜ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase, Finset.mem_compl]
      constructor
      · intro hne
        by_cases hj : j ∈ S
        · exact Or.inl ⟨hne, hj⟩
        · exact Or.inr hj
      · rintro (⟨hne, _⟩ | hnj)
        · exact hne
        · intro heq; subst heq; exact hnj hi
    have hdisj : Disjoint (S.erase i) Sᶜ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_compl.mp hj2) (Finset.mem_of_mem_erase hj1)
    rw [hpart, Finset.sum_union hdisj, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      dsimp [pen]; simp [hi, hjS]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjS : j ∉ S := Finset.mem_compl.mp hj
      dsimp [pen]; simp [hi, hjS]
  have hpen_Sc : ∀ i ∈ Sᶜ,
      (∑ j ∈ Finset.univ.filter (· ≠ i), pen i j) =
        (4 / 5 : ℝ) * (∑ j ∈ S, ljAttraction |proj (X i) - proj (X j)|) := by
    intro i hi
    have hni : i ∉ S := Finset.mem_compl.mp hi
    have hpart : Finset.univ.filter (· ≠ i) = S ∪ Sᶜ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_erase, Finset.mem_compl]
      constructor
      · intro hne
        by_cases hj : j ∈ S
        · exact Or.inl hj
        · exact Or.inr ⟨hne, hj⟩
      · rintro (hj | ⟨hne, _⟩)
        · intro heq; subst heq; exact hni hj
        · exact hne
    have hdisj : Disjoint S (Sᶜ.erase i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_compl.mp (Finset.mem_of_mem_erase hj2)) hj1
    rw [hpart, Finset.sum_union hdisj, Finset.mul_sum]
    have hzero : (∑ j ∈ Sᶜ.erase i, pen i j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hnj : j ∉ S := Finset.mem_compl.mp (Finset.mem_of_mem_erase hj)
      dsimp [pen]; simp [hni, hnj]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    dsimp [pen]; simp [hni, hj]
  have hskel_sum_bound :
      (∑ i ∈ S, ∑ j ∈ S.erase i, ljAttraction |proj (X i) - proj (X j)|) ≤
        2 * (137 / 100 : ℝ) * (D : ℝ) := by
    dsimp only [S]
    rw [Finset.sum_image hskel_inj]
    have hinner_eq : ∀ a ∈ Finset.range D,
        (∑ j ∈ ((Finset.range D).image skel).erase (skel a),
          ljAttraction |proj (X (skel a)) - proj (X j)|) =
        ∑ b ∈ (Finset.range D).erase a, ljAttraction |y a - y b| := by
      intro a ha
      have herase_img :
          ((Finset.range D).image skel).erase (skel a) =
            ((Finset.range D).erase a).image skel := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, b, hb, rfl⟩
          exact ⟨b, ⟨fun hab => hne (hab ▸ rfl), hb⟩, rfl⟩
        · rintro ⟨b, ⟨hbne, hb⟩, rfl⟩
          exact ⟨fun heq => hbne (hskel_inj b hb a ha heq), b, hb, rfl⟩
      rw [herase_img, Finset.sum_image fun b₁ h1 b₂ h2 heq =>
        hskel_inj b₁ (Finset.mem_of_mem_erase h1) b₂ (Finset.mem_of_mem_erase h2) heq]
    rw [Finset.sum_congr rfl hinner_eq]
    exact skeleton_sym_attraction_sum_le D y hy_bounds
  have hcross_each : ∀ e ∈ Sᶜ,
      (∑ j ∈ S, ljAttraction |proj (X e) - proj (X j)|) ≤ 411 / 100 := by
    intro e _
    dsimp only [S]
    rw [Finset.sum_image hskel_inj]
    exact cross_attraction_sum_le D y hy_bounds (hproj_nonneg e)
  have hcross_sum_bound :
      (∑ e ∈ Sᶜ, ∑ j ∈ S, ljAttraction |proj (X e) - proj (X j)|) ≤
        (411 / 100 : ℝ) * ((N : ℝ) - (D : ℝ)) := by
    refine (Finset.sum_le_sum hcross_each).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, hSc_card, Nat.cast_sub hD_le_N]
    linarith
  have hcross_comm :
      (∑ i ∈ S, ∑ e ∈ Sᶜ, ljAttraction |proj (X i) - proj (X e)|) =
        ∑ e ∈ Sᶜ, ∑ i ∈ S, ljAttraction |proj (X e) - proj (X i)| := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i _ => ?_
    rw [abs_sub_comm]
  have h2pen_bound :
      2 * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), pen i j) ≤
        (24 / 25 : ℝ) * (2 * (137 / 100 : ℝ) * (D : ℝ)) +
          2 * (4 / 5 : ℝ) * ((411 / 100 : ℝ) * ((N : ℝ) - (D : ℝ))) := by
    rw [h2pen, ← Finset.sum_add_sum_compl S,
      Finset.sum_congr rfl hpen_S, Finset.sum_congr rfl hpen_Sc,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      hcross_comm]
    linarith
  have hw_lb := weighted_lj_lower_bound X hX.1 w hw_nn
  rw [hw_sq_sum] at hw_lb
  have hE_upper :
      ljEnergy X ≤
        -(213 / 25 : ℝ) * (N : ℝ) + 231 * (N : ℝ) ^ ((2 : ℝ) / 3) + 4354 :=
    (hX.2 (fccCluster N) (fccCluster_injective N)).trans (ljEnergy_fccCluster_le N)
  linarith

/-- **Explicit Finite-`N` Sub-Half Linear Diameter Threshold**: for every particle number
`N ≥ 254237645375` (`= 6335³`) and every three-dimensional Lennard-Jones global ground state
`X : Fin N → ℝ³`, `Metric.diam (Set.range X) < N / 2`. -/
theorem lj_globalMinimizer_diam_lt_half {N : ℕ} (hN : 254237645375 ≤ N)
    (X : Fin N → Space3) (hX : IsLJGlobalMinimizer X) :
    Metric.diam (Set.range X) < (N : ℝ) / 2 := by
  have hdiam := lj_globalMinimizer_diam_le X hX
  have hN_ge : (6335 : ℝ) ^ 3 ≤ (N : ℝ) := by
    have hnum : (6335 : ℕ) ^ 3 ≤ N := by norm_num; exact hN
    exact_mod_cast hnum
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hr1 : (6335 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 : ((6335 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
    have h2 : ((6335 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = (6335 : ℝ) := by
      rw [← Real.rpow_natCast (6335 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h2] at h1
  have hr2 : (6335 : ℝ) ^ 2 ≤ (N : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : ((6335 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) hN_ge (by norm_num)
    have h2 : ((6335 : ℝ) ^ 3) ^ ((2 : ℝ) / 3) = (6335 : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast (6335 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    rwa [h2] at h1
  have hprod : (N : ℝ) ^ ((2 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 3) = (N : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    norm_num
  nlinarith

end TruthMines.LennardJonesClusterDiameter
