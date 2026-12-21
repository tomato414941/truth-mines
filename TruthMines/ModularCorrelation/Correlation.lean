module

public import TruthMines.ModularCorrelation.Defs
public import Mathlib.Tactic.Linarith

/-!
# Testing two finite random variables by functions of norm at most one
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularCorrelation

open Finset

variable {X A B : Type} [Fintype X] [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]

def joint (U : X → A) (V : X → B) (a : A) (b : B) : ℕ :=
  ∑ x, if V x = b then if U x = a then 1 else 0 else 0

lemma group_pairs {R : Type} [Semiring R] (U : X → A) (V : X → B) (t : A → B → R) :
    ∑ a, ∑ b, (joint U V a b : R) * t a b = ∑ x, t (U x) (V x) := by
  let g (a : A) (b : B) (x : X) : R := if V x = b then if U x = a then t a b else 0 else 0
  calc
    _ = ∑ a, ∑ b, ∑ x, g a b x := by
      simp only [joint,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_mul,ite_mul,
        zero_mul, one_mul, g]
    _ = ∑ a, ∑ x, ∑ b, g a b x := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by rw [sum_comm]; simp [g]

lemma sum_counts (U : X → A) (V : X → B) :
    ∑ a, ∑ b, (joint U V a b : ℝ) = Fintype.card X := by
  simpa using group_pairs U V (fun _ _ => (1:ℝ))

lemma sum_guesses (U : X → A) (V : X → B) (g : A → B) :
    ∑ a, (joint U V a (g a) : ℝ) =
      ((univ.filter fun x => g (U x) = V x).card : ℝ) := by
  simpa [mul_ite] using group_pairs U V (fun a b => if g a = b then (1:ℝ) else 0)

omit [Fintype A] in
lemma row_max (U : X → A) (V : X → B) (f : A → ℂ) (u : B → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hu : ∀ b, ‖u b‖ ≤ 1) (hz : ∑ b, u b = 0)
    (a : A) (t : B) (h : ∀ b, joint U V a b ≤ joint U V a t) :
    ‖∑ b, (joint U V a b : ℂ) * (f a * u b)‖ ≤
      (Fintype.card B : ℝ) * joint U V a t - ∑ b, (joint U V a b : ℝ) := by
  let c := joint U V a t
  have he : ∑ b, (joint U V a b : ℂ) * (f a * u b) =
      ∑ b, ((joint U V a b : ℂ) - c) * (f a * u b) := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hz,mul_zero,sub_zero]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  have hn (b : B) : ‖((joint U V a b : ℂ) - c) * (f a * u b)‖ ≤
      (c : ℝ) - joint U V a b := by
    have hc : ‖(joint U V a b : ℂ) - c‖ = (c:ℝ) - joint U V a b := by
      rw [norm_sub_rev,← Nat.cast_sub (h b),Complex.norm_natCast,Nat.cast_sub (h b)]
    rw [norm_mul]
    refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_) hc.le
    rw [norm_mul]
    exact le_trans (mul_le_of_le_one_right (norm_nonneg _) (hu _)) (hf _)
  refine (sum_le_sum (fun b _ => hn b)).trans ?_
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]

lemma correlation_of_prediction [Nonempty B] (U : X → A) (V : X → B) (f : A → ℂ) (u : B → ℂ)
    (hf : ∀ a, ‖f a‖ ≤ 1) (hu : ∀ b, ‖u b‖ ≤ 1) (hz : ∑ b, u b = 0)
    (ε : ℝ) (hp : ∀ g : A → B, (Fintype.card B : ℝ) *
      (univ.filter fun x => g (U x) = V x).card ≤ Fintype.card X * (1 + ε)) :
    ‖∑ x, f (U x) * u (V x)‖ ≤ Fintype.card X * ε := by
  have he (a : A) : ∃ t, ∀ b, joint U V a b ≤ joint U V a t := by
    obtain ⟨t,_,ht⟩ := exists_max_image univ (joint U V a) univ_nonempty
    exact ⟨t,fun b => ht b (mem_univ _)⟩
  choose g hg using he
  rw [← group_pairs U V (fun a b => f a * u b)]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (fun a _ => row_max U V f u hf hu hz a (g a) (hg a))).trans ?_)
  rw [sum_sub_distrib,← mul_sum,sum_counts,sum_guesses]
  linarith [hp g]


end TruthMines.ModularCorrelation
