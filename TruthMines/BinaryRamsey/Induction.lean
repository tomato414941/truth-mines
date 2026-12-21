module

public import TruthMines.BinaryRamsey.FrequentBound
public import TruthMines.BinaryRamsey.Peel
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The joint induction on rank and host size
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι : Type*} [LinearOrder ι] {S : Finset ι} {δ c : ℝ} {d m a : ℕ}

theorem initial_segment (hsmall : 4*δ ≤ 1) (henough : 1 ≤ δ * (S.card : ℝ)) :
    ∃ A B : Finset ι, A ∪ B = S ∧ Before A B ∧ B ⊂ S ∧
      δ * S.card ≤ (A.card : ℝ) ∧ (S.card : ℝ) - 2*δ*S.card ≤ B.card := by
  let p := ⌈δ * (S.card : ℝ)⌉₊
  have hp : δ * S.card ≤ (p : ℝ) := Nat.le_ceil _
  have ht : (p : ℝ) < δ * S.card + 1 := Nat.ceil_lt_add_one (by linarith)
  have hl : p ≤ S.card := by
    exact_mod_cast (show (p:ℝ) ≤ S.card by
      linarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) S.card)])
  have hp0 : 1 ≤ p := by exact_mod_cast henough.trans hp
  obtain ⟨A,B,e,hb,hA⟩ := split_at S p hl
  have hh : A.card + B.card = S.card :=
    (card_union_of_disjoint hb.disjoint).symm.trans (congrArg Finset.card e)
  have hh' : (A.card : ℝ) + B.card = S.card := by exact_mod_cast hh
  refine ⟨A,B,e,hb,?_,by rw [hA]; exact hp,?_⟩
  · have hB : B ⊆ S := e ▸ subset_union_right
    exact ⟨hB,fun h' => by have := card_le_card h'; omega⟩
  · rw [hA] at hh'
    linarith

variable [Fintype ι] {M : Matrix ι ι (ZMod 2)}

theorem diffuse_bound (hr : M.rank ≤ d+1) (hz : ∀ i ∈ S, M i i = 0)
    (h : Large (d+1) m) (hc : 0 < c) (hn : reserve (d+1) a ≤ S.card)
    (hrow : ((popular M.row S (threshold (d+1) m S.card)).card : ℝ) ≤ slack m ^ 3 * S.card)
    (hcol : ((popular M.col S (threshold (d+1) m S.card)).card : ℝ) ≤ slack m ^ 3 * S.card)
    (lower : ∀ (N : Matrix ι ι (ZMod 2)) (T : Finset ι), N.rank ≤ d →
      (∀ i ∈ T, N i i = 0) → Bound N T d a c)
    (smaller : ∀ T ⊂ S, Bound M T (d+1) a c) :
    Bound M S (d+1) a c := by
  have hδ := slack_pos m
  have hδ' := h.slack_quarter
  have hn0 := lt_of_lt_of_le (reserve_pos _ _) hn
  obtain ⟨A,B,e,hb,hB,hlo,hhi⟩ := initial_segment hδ' (h.enough hn)
  obtain ⟨hth,hcap⟩ := threshold_cap (m := m) hn0.le hr
  have hu : 0 ≤ threshold (d+1) m S.card := by unfold threshold; positivity
  have ha : A ⊆ S := e ▸ subset_union_left
  obtain ⟨Q,hQ,hq,he⟩ := pivots M hn0 rfl hδ (by linarith) hu hth hcap hrow hcol
    ha hB.1 hlo hhi
  refine assemble hc e hb hQ (smaller B hB)
    (pivot_sum hδ.le hδ' hc h.slack_small hq (fun i hi => (he i hi).2) ?_)
  intro i hi
  obtain ⟨j,hj⟩ := (he i hi).1
  obtain ⟨N,hrN,heq⟩ := eliminate hj
  have hsub (x : ι) (hx : x ∈ follow M B i) := mem_follow.mp hx
  have hc' : cliques N 0 (follow M B i) (d+a) = cliques M 0 (follow M B i) (d+a) :=
    cliques_congr (fun x _ y hy => heq y (hsub y hy).2 x)
  have hz' (x : ι) (hx : x ∈ follow M B i) : N x x = 0 :=
    (heq x (hsub x hx).2 x).trans (hz x (hB.1 (hsub x hx).1))
  have hl := lower N _ (by omega) hz'
  unfold Bound at hl ⊢
  rw [hc'] at hl
  exact hl

/-- A single choice of the coefficient works for every rank and gap. -/
theorem joint_bound (hc : 0 < c) (hsmall : 2*c*2^((2^24)*(2^24) : ℕ) ≤ 1)
    (a d : ℕ) (M : Matrix ι ι (ZMod 2)) (S : Finset ι)
    (hr : M.rank ≤ d) (hz : ∀ i ∈ S, M i i = 0) : Bound M S d a c := by
  have hbase (b : ℕ) (hb : b ≤ 2^24) : 2*c*2^(b*b) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.mul_le_mul hb hb)) (by positivity)).trans hsmall
  have htwo : 2*c ≤ 1 := by simpa using hbase 0 (by simp)
  induction d generalizing M S with
  | zero => exact base_bound hr hz hc (hbase 0 (by simp)) a
  | succ d ih =>
    rcases le_total (d+1) (2^24) with hd | hd
    · exact base_bound hr hz hc (hbase _ hd) a
    obtain ⟨m,hm⟩ := exists_large hd
    induction S using Finset.strongInductionOn with
    | _ S isub =>
      rcases le_total (S.card : ℝ) (reserve (d+1) a) with hn | hn
      · exact vacuous_bound hn (by omega)
      rcases le_total (slack m ^ 3 * S.card)
          ((popular M.col S (threshold (d+1) m S.card)).card : ℝ) with hcol | hcol
      · exact frequent_bound hr hz hm hc htwo hn hcol
      rcases le_total (slack m ^ 3 * S.card)
          ((popular M.row S (threshold (d+1) m S.card)).card : ℝ) with hrow | hrow
      · exact frequent_rows hr hz hm hc htwo hn hrow
      exact diffuse_bound hr hz hm hc hn hrow hcol ih
        (fun T hT => isub T hT (fun i hi => hz i (hT.1 hi)))

end TruthMines.BinaryRamsey
