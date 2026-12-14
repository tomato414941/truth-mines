module

public import TruthMines.DiagonalRamsey.Perturb

/-!
# The two clique moves and three unrestricted tests

The two exponential costs enter through their sum, allowing different
costs in the two directions of an asymmetric Ramsey problem.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


/-- Bounds for the costs of both clique moves together and the auxiliary tests. -/
structure Prices (p q J K u v : ℝ) : Prop where
  moves : exp (-u + full p J + partialCost q K) + exp (-v + full q K + partialCost p J) ≤
    0.8775
  red : exp (full p J) ≤ 3
  blue : exp (full q K) ≤ 3
  first : exp (full p J + (K * log 1.75 + 0.000001)) ≤ 5.82
  second : exp ((J * log 1.75 + 0.000001) + full q K) ≤ 5.82
  last : exp ((J + K) * log 1.75 + 0.000002) ≤ 4.06

variable {ι : Type} {h h' D J K a b u z : ℝ} {H : ℕ} {X S T U : Finset ι}
    {A : Layer ι h} {B : Layer ι h'} {v : ι}

namespace Winner

variable (o : Winner H X A B)
include o

theorem measure (i : ι) (hi : 0 < rows H X A B i) (hd : 0 ≤ A.d) : 0 < A.mass i :=
  hd.trans_lt (A.mass_gt o.maximal.total (o.active hi))

/-- The responses at an arbitrary pair of nonnegative tilts. -/
theorem test {x y : ℝ} (ha : Ready H h J a A.d) (hb : Ready H h' K b B.d)
    (ga : A.Good H v) (gb : B.Good H v)
    (hx : -0.75 ≤ x) (hx' : x ≤ 1) (hy : -0.75 ≤ y) (hy' : y ≤ 1)
    (hf : A.SupportedOn T (A.tilt v x)) (hg : B.SupportedOn U (B.tilt v y))
    (hj : Joint H S (A.onSet T) (B.onSet U) (value H X A B * D)) :
    ∑ i ∈ S, rows H X A B i * both H (x * A.corr H v i) (y * B.corr H v i) ≤
      D * A.cost (A.tilt v x) ^ H * B.cost (B.tilt v y) ^ H := by
  refine le_trans (le_of_eq ?_) (o.perturb (ga.nonnegative ha hx hx') (gb.nonnegative hb hy hy')
    hf hg hj)
  refine sum_congr rfl fun i _ ↦ ?_
  rcases (o.row_nn i).eq_or_lt with hz | hi
  · simp [← hz]
  have hi' : 0 < rows H X B A i := by rw [rows_swap]; exact hi
  rw [A.gain_tilt o.maximal.total ha.pos (ga.mpos ha) (o.measure i hi ha.ppos.le) (o.active hi),
    B.gain_tilt o.swap.maximal.total hb.pos (gb.mpos hb)
      (o.swap.measure i hi' hb.ppos.le) (o.swap.active hi')]
  rfl

theorem unrestricted {x y r s : ℝ} (ha : Ready H h J a A.d) (hb : Ready H h' K b B.d)
    (ga : A.Good H v) (gb : B.Good H v)
    (hx : -0.75 ≤ x) (hx' : x ≤ 1) (hy : -0.75 ≤ y) (hy' : y ≤ 1)
    (hr : A.cost (A.tilt v x) ^ H ≤ exp r) (hs : B.cost (B.tilt v y) ^ H ≤ exp s)
    (hS : S ⊆ X) :
    ∑ i ∈ S, rows H X A B i * both H (x * A.corr H v i) (y * B.corr H v i) ≤
      exp (r + s) := by
  have hc := o.test (S := X) (D := 1) ha hb ga gb hx hx' hy hy' (A.all _) (B.all _)
    (by rw [mul_one]; exact o.max)
  rw [one_mul] at hc
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (both_nn ..)) hS) (hc.trans ?_)
  rw [exp_add]
  exact mul_le_mul hr hs (pow_nonneg (B.cost_nn o.swap.nn (gb.nonnegative hb hy hy')) _) (exp_pos _).le

theorem single_mean (ha : Ready H h J a A.d) (hb : Ready H h' K b B.d)
    (ga : A.Good H v) (gb : B.Good H v)
    (hl : exp (full A.d J) ≤ 3)
    (hS : S ⊆ X) (hm : 0.9999999999 ≤ ∑ i ∈ S, rows H X A B i) :
    -0.00008 ≤ ∑ i ∈ S, rows H X A B i * A.corr H v i := by
  refine restrict_mean (H := H) (by linarith [ha.large]) o.row_nn o.row_unit hS hm ?_ ?_
  · rw [o.maximal.corr_mean ha.ppos.le (ga.mpos ha)]
    exact (abs_le.mp ga.close).1
  have hc : B.cost (B.tilt v 0) ^ H ≤ exp 0 := by
    rw [show B.tilt v 0 = 1 by ext; simp [Layer.tilt], B.cost_one o.swap.unit, one_pow, exp_zero]
  have he := o.unrestricted ha hb ga gb (by norm_num) le_rfl (by norm_num) (by norm_num)
    (ga.cost_full ha) hc Subset.rfl
  simp only [one_mul, zero_mul, both, response_zero, mul_one, add_zero] at he
  exact he.trans hl

theorem main_test (ha : Ready H h J a A.d) (hb : Ready H h' K b B.d)
    (ga : A.Good H v) (gb : B.Good H v) (hd : 0 ≤ D)
    (ht : A.SupportedOn T (A.tilt v 1))
    (hj : Joint H S (A.onSet T) B (value H X A B * (D * exp (-u)))) :
    ∑ i ∈ S, rows H X A B i * both H (A.corr H v i) (0.4 * B.corr H v i) ≤
      D * exp (-u + full A.d J + partialCost B.d K) := by
  have he := o.test ha hb ga gb (by norm_num) le_rfl (by norm_num) (by norm_num)
    ht (B.all (B.tilt v 0.4)) hj
  simp only [one_mul] at he
  refine he.trans ?_
  rw [exp_add, exp_add, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ga.cost_full ha) (mul_nonneg hd (exp_pos _).le))
    (gb.cost_partial hb)
    (pow_nonneg (B.cost_nn o.swap.nn (gb.nonnegative hb (by norm_num) (by norm_num))) _)
    (by positivity)

theorem move (ha : Ready H h J a A.d) (hb : Ready H h' K b B.d)
    (ga : A.Good H v) (gb : B.Good H v) (hS : S ⊆ X)
    (hj : Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u))) :
    ∑ i ∈ nb A.G S v, rows H X A B i * both H (A.corr H v i) (0.4 * B.corr H v i) ≤
      exp (-u + full A.d J + partialCost B.d K) := by
  have he := o.main_test (S := nb A.G X v) (D := 1) (u := u) ha hb ga gb zero_le_one (A.restrict_nb v)
    (by rw [one_mul]; exact hj)
  rw [one_mul] at he
  refine le_trans (mass_mono (fun i ↦ mul_nonneg (o.row_nn i) (both_nn ..)) ?_) he
  intro i hi
  exact mem_nb.mpr ⟨hS (mem_nb.mp hi).1, (mem_nb.mp hi).2⟩

theorem defeats (ha : Ready H h J a A.d) (hb : Ready H h' K b B.d)
    (hp : Prices A.d B.d J K u z) (hg : B.G = A.Gᶜ)
    (sa : Spread A.ν A.Y a) (sb : Spread B.ν B.Y b)
    (hatom : (A.Y.card : ℝ) ^ ((1 - h) * H) * (B.Y.card : ℝ) ^ ((1 - h') * H) ≤
      value H X A B * (0.00001 * exp (-z)))
    (ra : ∀ v ∈ X, Joint H (nb A.G X v) (A.onSet (nb A.G A.Y v)) B (value H X A B * exp (-u)))
    (rb : ∀ v ∈ X, Joint H (nb B.G X v) (B.onSet (nb B.G B.Y v)) A (value H X A B * exp (-z))) :
    False := by
  have hh : 2 ≤ (H : ℝ) := by linarith [ha.large]
  have h₁ := o.maximal.center ha.ppos.le hh (ha.corrected sa o.nn o.unit)
  have h₂ := o.swap.maximal.center hb.ppos.le hh (hb.corrected sb o.swap.nn o.swap.unit)
  rw [rows_swap H X B A] at h₂
  obtain ⟨S, hS, hm, hs⟩ := good_subset o.row_nn o.row_unit h₁ h₂
  have hm' : 0.9999999999 ≤ ∑ i ∈ S, rows H X B A i := by rw [rows_swap]; exact hm
  have hvb (i : ι) (hi : i ∈ S) : 0 < rows H X B A i := by
    rw [rows_swap]; exact (hs i hi).1
  have hr (i : ι) (hi : i ∈ S) : 0 < A.factor i :=
    zero_lt_one.trans_le (A.factor_ge o.maximal.total ha.ppos.le (o.active (hs i hi).1))
  have ht (i : ι) (hi : i ∈ S) : 0 < B.factor i :=
    zero_lt_one.trans_le (B.factor_ge o.swap.maximal.total hb.ppos.le (o.swap.active (hvb i hi)))
  refine tests_impossible (G := A.G) ha.large (A.kernel o.nn H S) (B.kernel o.swap.nn H S)
    o.row_nn (fun i hi ↦ (hs i hi).1) hm hr ht ?_
  intro v hv
  have ga : A.Good H v :=
    ⟨o.nn, o.unit, (A.mass_gt o.maximal.total (o.active (hs v hv).1)).le, (hs v hv).2.1⟩
  have gb : B.Good H v :=
    ⟨o.swap.nn, o.swap.unit, (B.mass_gt o.swap.maximal.total (o.swap.active (hvb v hv))).le,
      (hs v hv).2.2⟩
  change Tests A.G H S (rows H X A B) v (A.corr H v) (B.corr H v)
  constructor
  · exact o.single_mean ha hb ga gb hp.red hS hm
  · rw [rows_swap]
    exact o.swap.single_mean hb ha gb ga hp.blue hS hm'
  · have hred := o.move ha hb ga gb hS (ra v (hS hv))
    have hblue := o.swap.move hb ha gb ga hS (u := z)
      (by rw [value_swap H X B A]; exact rb v (hS hv))
    rw [rows_swap H X B A, hg] at hblue
    exact (add_le_add hred hblue).trans hp.moves
  · have hj := (singleton_joint (H := H) ha.ppos.le hb.ppos.le
      ha.hpos ha.hlt.le hb.hpos hb.hlt.le v).mono hatom
    have hu := o.swap.main_test (S := {v}) (D := 0.00001) (u := z) hb ha gb ga
      (by norm_num) (B.all _) (by rw [value_swap H X B A]; exact hj.swap)
    rw [sum_singleton, rows_swap H X B A] at hu
    refine hu.trans (mul_le_of_le_one_right (by norm_num) ?_)
    linarith only [hp.moves, exp_pos (-u + full A.d J + partialCost B.d K)]
  · have he := o.unrestricted ha hb ga gb (by norm_num) le_rfl le_rfl (by norm_num)
      (ga.cost_full ha) (gb.cost_negative hb) hS
    simp only [one_mul] at he
    exact he.trans hp.first
  · have he := o.unrestricted ha hb ga gb le_rfl (by norm_num) (by norm_num) le_rfl
      (ga.cost_negative ha) (gb.cost_full hb) hS
    simp only [one_mul] at he
    exact he.trans hp.second
  · have he := o.unrestricted ha hb ga gb le_rfl (by norm_num) le_rfl (by norm_num)
      (ga.cost_negative ha) (gb.cost_negative hb) hS
    refine he.trans (le_trans (le_of_eq ?_) hp.last)
    congr 1
    ring

end Winner

/-- Deleting a proper subset of the columns is an induction step. -/
theorem Winner.spread (o : Winner H X A B) (ha : Ready H h J a A.d)
    {η : ℝ} (he : 2 * a * J = η)
    (cut : ∀ T ⊂ A.Y, Joint H X (A.onSet T) B
      (value H X A B * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η))) : Spread A.ν A.Y a := by
  refine o.maximal.spread ha.hlt (η := η)
    (by rw [mul_assoc, ha.match_pow, he]) ?_
  intro T ht
  have hc : Joint H X (A.onSet T) B (value H X A B * ((T.card : ℝ) ^ η / (A.Y.card : ℝ) ^ η)) := by
    rcases eq_or_ssubset_of_subset ht with h | h
    · subst T
      have hy : 0 < (A.Y.card : ℝ) := by
        obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
          rw [o.unit]; norm_num)
        exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
      rw [div_self (Real.rpow_pos_of_pos hy η).ne', mul_one]
      exact o.max
    exact cut T h
  have hy : 0 < (A.Y.card : ℝ) := by
    obtain ⟨i, hi, _⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j ∈ A.Y, A.ν j) ≠ 0 by
      rw [o.unit]; norm_num)
    exact_mod_cast card_pos.mpr (show A.Y.Nonempty from ⟨i, hi⟩)
  have hc' := o.solo (Layer.cut_nn T) (A.restrict ht) hc
  refine (mul_le_mul_of_nonneg_left hc' (Real.rpow_nonneg (by positivity) η)).trans_eq ?_
  rw [← mul_assoc, mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy η).ne']


end TruthMines.DiagonalRamsey.Twin
