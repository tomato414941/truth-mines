module

public import TruthMines.BinaryRamsey.Rank
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Tactic.GCongr

/-!
# Normalization and the bounded rank case
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


/-- Number of fair bits charged on the way from rank d to rank zero. -/
def fee (d a : ℕ) : ℕ := d.choose 2 + d * a

/-- A reserve for rounding and the requirement that the positions be distinct. -/
def reserve (d a : ℕ) : ℝ := ((d : ℝ) + 1) * ((a : ℝ) + 1) * 2 ^ d

def usable (n : ℝ) (d a : ℕ) : ℝ := max 0 (n - reserve d a)

/-- Let a small summable portion of the coefficient pay for each new rank. -/
noncomputable def coeff (c : ℝ) (d : ℕ) : ℝ := c * ((d : ℝ) + 2) / ((d : ℝ) + 1)

theorem coeff_pos {c : ℝ} (hc : 0 < c) (d : ℕ) : 0 < coeff c d := by
  unfold coeff
  positivity

theorem coeff_bounds {c : ℝ} (hc : 0 ≤ c) (d : ℕ) : c ≤ coeff c d ∧ coeff c d ≤ 2 * c := by
  unfold coeff
  constructor
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hc (Nat.cast_nonneg (α := ℝ) d)]

theorem fee_succ (d a : ℕ) : fee (d+1) a = fee d a + (d+a) := by
  unfold fee
  rw [show (d+1).choose 2 = d.choose 1 + d.choose 2 from Nat.choose_succ_succ _ _,
    Nat.choose_one_right, Nat.add_mul]
  omega

theorem fee_twice (d a : ℕ) : 2 * fee d a + d = d * d + 2 * d * a := by
  induction d with
  | zero => simp [fee]
  | succ d ih =>
    rw [fee_succ]
    nlinarith

theorem reserve_le {d a : ℕ} : ((d+a : ℕ) : ℝ) * 2 ^ d ≤ reserve d a := by
  unfold reserve
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) d)]

theorem reserve_pos (d a : ℕ) : 0 < reserve d a := by
  unfold reserve
  positivity

theorem usable_nonneg (n : ℝ) (d a : ℕ) : 0 ≤ usable n d a := le_max_left _ _

theorem usable_le {n : ℝ} (hn : 0 ≤ n) (d a : ℕ) : usable n d a ≤ n :=
  max_le hn (sub_le_self _ (reserve_pos _ _).le)

variable {ι : Type*} [LinearOrder ι] {M : Matrix ι ι (ZMod 2)} {S : Finset ι}
  {d a : ℕ} {c : ℝ}

def Bound (M : Matrix ι ι (ZMod 2)) (S : Finset ι) (d a : ℕ) (c : ℝ) : Prop :=
  coeff c d ^ (a+1) * usable S.card d a ^ (d+a) ≤
    2 ^ fee d a * (((d+a).factorial : ℝ) * (cliques M 0 S (d+a)).card)

theorem vacuous_bound (h : (S.card : ℝ) ≤ reserve d a) (hk : 0 < d+a) :
    Bound M S d a c := by
  unfold Bound usable
  rw [max_eq_left (sub_nonpos.mpr h), zero_pow hk.ne', mul_zero]
  positivity

theorem large_class [Fintype ι] (M : Matrix ι ι (ZMod 2)) (S : Finset ι)
    (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0) :
    ∃ T ⊆ S, ConstantAbove M 0 T ∧ S.card ≤ 2^d * T.card := by
  classical
  by_cases hs : S.Nonempty
  · let F := fun y => S.filter fun i => M.col i = y
    obtain ⟨b,_,hb⟩ := (S.image M.col).exists_mem_eq_sup (hs.image M.col) (fun y => (F y).card)
    refine ⟨F b, filter_subset _ _, ?_, ?_⟩
    · intro i hi j hj _
      have e := ((mem_filter.mp hj).2 : M.col j = b).trans (mem_filter.mp hi).2.symm
      exact (congrFun e i).trans (hz i (mem_filter.mp hi).1)
    · have hm : Set.MapsTo M.col (↑S) ↑(S.image M.col) := fun _ h => mem_image_of_mem _ h
      rw [card_eq_sum_card_fiberwise hm]
      calc
        _ ≤ ∑ _y ∈ S.image M.col, (F b).card := by
          refine sum_le_sum fun y hy => ?_
          rw [← hb]
          exact le_sup (f := fun y => (F y).card) hy
        _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((col_types M S).trans (Nat.pow_le_pow_right (by decide) hr))
  · exact ⟨∅, empty_subset _, by simp [ConstantAbove], by simp [not_nonempty_iff_eq_empty.mp hs]⟩

theorem base_bound [Fintype ι] (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0)
    (hc : 0 < c) (hc' : 2*c*2^(d*d) ≤ 1) (a : ℕ) :
    Bound M S d a c := by
  obtain ⟨T,ht,hz',hcard⟩ := large_class M S hr hz
  let v := max 0 ((T.card : ℝ) - ((d+a : ℕ) : ℝ))
  have hv : 0 ≤ v := le_max_left _ _
  have he : usable S.card d a ≤ 2^d * v := by
    refine max_le (by positivity) ?_
    have hs : (S.card : ℝ) ≤ 2 ^ d * (T.card : ℝ) := by exact_mod_cast hcard
    have ht' : (T.card : ℝ) - ((d+a : ℕ) : ℝ) ≤ v := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (2 : ℝ)^d by positivity),
      reserve_le (d := d) (a := a)]
  have cp := coeff_pos hc d
  have hb : coeff c d * 2^(d*d) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (coeff_bounds hc.le d).2 (by positivity)).trans hc'
  have hc1 : coeff c d ≤ 1 := by
    exact (le_mul_of_one_le_right cp.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans hb
  have hcoef : coeff c d ^ (a+1) * (2^d) ^ (d+a) ≤ 2 ^ fee d a := by
    rw [← pow_mul, mul_add, pow_add (2 : ℝ), pow_succ' (coeff c d), ← mul_assoc]
    have ha : coeff c d * coeff c d ^ a * 2 ^ (d*d) ≤ 1 := by
      rw [mul_right_comm]
      exact (mul_le_of_le_one_left (by positivity) hb).trans (pow_le_one₀ cp.le hc1)
    calc
      _ ≤ (2 : ℝ) ^ (d*a) := mul_le_of_le_one_left (by positivity) ha
      _ ≤ 2 ^ fee d a := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  unfold Bound
  calc
    _ ≤ coeff c d ^ (a+1) * (2 ^ d * v) ^ (d+a) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (usable_nonneg _ _ _) he _) (by positivity)
    _ = coeff c d ^ (a+1) * (2^d) ^ (d+a) * v^(d+a) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul hcoef (power_of_clique hz' ht (d+a)) (by positivity) (by positivity)

end TruthMines.BinaryRamsey
