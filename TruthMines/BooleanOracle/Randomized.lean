-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Finite

/-!
# A finite lower bound against probabilistic queries

Pair the two possible first bits of the erased row. On each random tape the
reference has one fixed transcript, even when the algorithm is adaptive. The
average over tapes controls all row choices in aggregate.
-/

@[expose] public section

namespace TruthMines.BooleanOracle
open Finset
open scoped BigOperators
noncomputable section

variable {K I U Ω : Type} [Fintype K] [Fintype I] [Fintype Ω] [Nonempty Ω]

def accepts (f : Ω → (U → Bool) → Bool) (u : U → Bool) : ℝ :=
  𝔼 a, yes (f a u)

def Fails (p : ℝ) (b : Bool) : Prop := 1/3 < |p - yes b|

omit [Fintype K] in
lemma pair_separation {p : Bool × K → ℝ}
    (h : ¬ ∃ i : Bool × K, Fails (p i) i.1) (k : K) :
    1/3 ≤ p (true,k) - p (false,k) := by
  have hh (b : Bool) : |p (b,k) - yes b| ≤ 1/3 :=
    le_of_not_gt (fun hb ↦ h ⟨(b,k), hb⟩)
  have hn := (abs_le.mp (hh false)).2
  have hy := (abs_le.mp (hh true)).1
  rw [yes_false] at hn
  rw [yes_true] at hy
  linarith

lemma large_gap {p : Bool × K → ℝ} {z : ℝ}
    (h : ∑ i, |p i - z| < (Fintype.card K : ℝ) / 3) :
    ∃ i : Bool × K, Fails (p i) i.1 := by
  by_contra he
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib] at h
  apply not_le_of_gt h
  calc
    _ = ∑ _k : K, (1/3 : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      linarith [pair_separation he k, le_abs_self (p (true,k) - z),
        neg_le_abs (p (false,k) - z)]

lemma large_gap_sq {p : Bool × K → ℝ} {z : ℝ}
    (h : ∑ i, (p i - z)^2 < (Fintype.card K : ℝ) / 18) :
    ∃ i : Bool × K, Fails (p i) i.1 := by
  by_contra he
  rw [Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib] at h
  apply not_le_of_gt h
  calc
    _ = ∑ _k : K, (1/18 : ℝ) := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply sum_le_sum
      intro k _
      nlinarith [pair_separation he k, sq_nonneg (p (true,k) + p (false,k) - 2*z),
        sq_nonneg (p (true,k) - p (false,k) - 1/3)]

theorem Close.accepts_mass {B : ℝ} {b : U → Bool} {v : I → U → Bool}
    {M : ℕ} {f : Ω → (U → Bool) → Bool} (h : Close b v B) (hb : 0 ≤ B)
    (hf : ∀ a, FullQuery M (f a)) :
    ∑ i, |accepts f (v i) - accepts f b| ≤ M * B := by
  have he (a c : Bool) : |yes a - yes c| = miss c a := by
    cases a <;> cases c <;> norm_num [miss]
  calc
    _ ≤ ∑ i, 𝔼 a, miss (f a b) (f a (v i)) := by
      apply sum_le_sum
      intro i _
      unfold accepts
      rw [← expect_sub_distrib]
      simpa only [he] using abs_expect_le (univ : Finset Ω)
        (fun a ↦ yes (f a (v i)) - yes (f a b))
    _ = 𝔼 a, ∑ i, miss (f a b) (f a (v i)) := by rw [expect_sum_comm]
    _ ≤ _ := by
      have hm := expect_le_expect (s := univ) (fun a _ ↦ (hf a b).mass v hb h)
      simpa only [Fintype.expect_const] using hm

variable {H W Q : Type} [DecidableEq K] [Fintype H] [DecidableEq H]
  [Fintype W] [DecidableEq W] [Nonempty W] [Fintype Q]
  {J d T R M : ℕ} {r : H → ℕ}
  {C : Checks (Bool × K) H W Q} {G : Headers (Bool × K) H W Q}

/-- Whatever the outer algorithm, there is a legal assignment on which the
algorithm fails to decide the first bit with bounded error. -/
theorem randomized_lower (hu : Short T C G) (hg : Stratified r (compose C G))
    (hj : ∀ h, r h < J) (ht : 1 ≤ T) (hr : T+1 ≤ R)
    (hw : 1 / (Fintype.card W : ℝ) ≤ 1 / R) (hd : 0 < d)
    (hp : Fits J d T R r C (compose C G))
    {f : Ω → (Addr (Bool × K) H W ⊕ Q → Bool) → Bool}
    (hf : ∀ a, FullQuery M (f a))
    (hbig : 3 * M * limit d T R (layers d T R J) < Fintype.card K) :
    ∃ i : Bool × K, ∃ v : Bits (Bool × K) H W,
      Legal (compose C G) v i ∧ Fails (accepts f (augment C v)) i.1 := by
  obtain ⟨b,v,hl,hc⟩ := finite_coding hu hg hj ht hr hw hd hp
  have hm := hc.accepts_mass (by positivity) hf
  have hk : (M : ℝ) * limit d T R (layers d T R J) < (Fintype.card K : ℝ)/3 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    rw [mul_comm _ (3:ℝ), ← mul_assoc]
    exact_mod_cast hbig
  obtain ⟨i,hi⟩ := large_gap (hm.trans_lt hk)
  exact ⟨i, v i, hl i, hi⟩

end
end TruthMines.BooleanOracle
