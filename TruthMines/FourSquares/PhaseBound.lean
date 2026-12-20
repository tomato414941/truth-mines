module

public import TruthMines.FourSquares.Differences
public import Mathlib.Algebra.Order.Chebyshev

/-! The interval cube sum controls correlation with every phase of lower degree. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.FourSquares

open Polynomial

def cost : ℕ → ℕ
  | 0 => 0
  | d + 1 => (2 ^ (d + 1) - 1) + cost d

theorem cost_eq (d : ℕ) : cost d + (d + 2) = 2 ^ (d + 1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [cost, pow_succ _ (d + 1)]
    omega

theorem weighted_base {X : ℕ} {f : ℕ → ℝ} (hf : ∀ i, X < i → f i = 0)
    {P : Polynomial ℝ} (hp : P.natDegree ≤ 0) : ‖weighted X f P‖ ^ 2 = cubes X 1 f := by
  rw [squaring X hf, cube_step, eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
  simp [weighted, cubes, atVertex, wave, diff, Complex.re_sum]

theorem weighted_bound {X d : ℕ} {f : ℕ → ℝ} (hf : ∀ i, X < i → f i = 0)
    {P : Polynomial ℝ} (hp : P.natDegree ≤ d) :
    ‖weighted X f P‖ ^ (2 ^ (d + 1)) ≤
      (#(directions X) : ℝ) ^ cost d * cubes X (d + 1) f := by
  induction d generalizing f P with
  | zero =>
    simpa [cost] using (weighted_base hf hp).le
  | succ d ih =>
    let T (h : ℤ) := weighted X (faces h f) (diff P h)
    have hsum : ‖weighted X f P‖ ^ 2 ≤ ∑ h ∈ directions X, ‖T h‖ := by
      rw [squaring X hf]
      exact sum_le_sum fun h _ ↦ Complex.re_le_norm (T h)
    let k := 2 ^ (d + 1)
    have hj : (∑ h ∈ directions X, ‖T h‖) ^ k ≤
        (#(directions X) : ℝ) ^ (k - 1) * ∑ h ∈ directions X, ‖T h‖ ^ k := by
      have hk : 1 ≤ k := by change 0 < 2 ^ (d + 1); positivity
      simpa only [Nat.sub_add_cancel hk] using
        pow_sum_le_card_mul_sum_pow (s := directions X) (fun h _ ↦ norm_nonneg (T h)) (k-1)
    rw [pow_succ' _ (d + 1), pow_mul]
    refine (pow_le_pow_left₀ (by positivity) hsum k).trans (hj.trans ?_)
    rw [cost, pow_add, mul_assoc, cube_step X (d+1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_sum]
    apply sum_le_sum
    intro h _
    exact ih (f := faces h f) (fun i hi ↦ by simp [faces, hf i hi]) (degree_diff hp h)

theorem dirs_le {X : ℕ} (hx : 0 < X) : (#(directions X) : ℝ) ≤ 3 * X := by
  rw [card_dirs]
  exact_mod_cast (show 2*X+1 ≤ 3*X by omega)

/-- There is a cube threshold independent of the set and of the box length. -/
theorem threshold (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ {A : Finset ℕ} {X : ℕ}, 0 < X →
      cubes X (d+1) (colour A X) ≤ δ * (X : ℝ) ^ (d+2) →
      SmallBias A X d ε ∧ SmallBias (interval X \ A) X d ε := by
  let δ := min ε (ε ^ (2 ^ (d+1)) / 3 ^ cost d)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, min_le_left _ _, ?_⟩
  intro A X hx hc
  have hd' : 3 ^ cost d * δ ≤ ε ^ (2 ^ (d+1)) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have H (P : Polynomial ℝ) (hp : P.natDegree ≤ d) :
      ‖weighted X (colour A X) P‖ ≤ ε * X := by
    have hz (i : ℕ) (hi : X < i) : colour A X i = 0 := by
      simp [colour, interval, hi.not_ge]
    apply le_of_pow_le_pow_left₀ (by positivity : 2 ^ (d+1) ≠ 0) (by positivity)
    calc
      _ ≤ _ := weighted_bound hz hp
      _ ≤ (3 * X : ℝ) ^ cost d * (δ * (X : ℝ) ^ (d+2)) :=
        (mul_le_mul_of_nonneg_left hc (by positivity)).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (dirs_le hx) _)
            (by positivity))
      _ = 3 ^ cost d * δ * (X : ℝ) ^ (2 ^ (d+1)) := by
        rw [mul_pow, mul_mul_mul_comm, ← pow_add, cost_eq]
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right hd' (by positivity)
  have hw (P : Polynomial ℝ) (hp : P.natDegree ≤ d) (c : ℂ) (h : ‖c‖ ≤ 1) :
      ‖c * weighted X (colour A X) P‖ ≤ ε * X := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (H P hp)
  constructor
  · intro P hp
    apply le_trans _ (hw P hp (1/2) (by norm_num))
    unfold weighted
    rw [mul_sum]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun x h ↦ ?_
    by_cases ha : x ∈ A <;> simp [colour, h, ha, wave]
    ring
  · intro P hp
    apply le_trans _ (hw P hp (-1/2) (by norm_num))
    unfold weighted
    rw [mul_sum]
    apply le_of_eq
    congr 1
    refine sum_congr rfl fun x h ↦ ?_
    by_cases ha : x ∈ A <;> simp [colour, h, ha, wave] <;> ring

end TruthMines.FourSquares
