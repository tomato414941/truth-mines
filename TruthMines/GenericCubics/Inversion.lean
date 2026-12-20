module

public import TruthMines.GenericCubics.SampleMass

/-! Exact inversion at any represented level. The diameter estimate controls all aliases. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (wave wave_apply wave_norm ortho)

variable {Q : Form} {X M L : ℕ} {n : ℤ} {ε : ℝ} {f : W → ℤ → ℂ}

def weighted (Q : Form) (X : ℕ) (f : W → ℤ → ℂ) (n : ℤ) :=
  ∑ p ∈ block W X with Q.eval p = n, weight f p

lemma distinct_levels (p : Period X (M*X^2) L) (hm : Q.lip < M)
    {x y : Vec W} (hx : x ∈ block W X) (hy : y ∈ block W X) :
    (↑(Q.eval x):ZMod L) = ↑(Q.eval y) ↔ Q.eval x = Q.eval y := by
  refine ⟨fun h ↦ ?_,fun h ↦ by rw [h]⟩
  have hh : L ∣ (Q.eval x - Q.eval y).natAbs := by
    rw [← Int.natCast_dvd,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  by_contra hn
  have hd := (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn)) hh).trans
    (Q.diameter p.x hx hy)
  rw [p.eq,show 4096*(M*X^2)*X = 4096*M*X^3 by ring] at hd
  exact hm.not_ge ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4096)).trans
    (Nat.le_of_mul_le_mul_right hd (pow_pos p.x _)))

lemma inversion [NeZero L] (p : Period X (M*X^2) L) (hm : Q.lip < M)
    {y : Vec W} (hy : y ∈ block W X) (f : W → ℤ → ℂ) :
    (L:ℂ) * weighted Q X f (Q.eval y) =
      ∑ k : ZMod L, wave k (-Q.eval y) * sample Q k X f := by
  simp only [weighted,sample,sum_filter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  have he : ∑ k : ZMod L, wave k (-Q.eval y) * wave k (Q.eval x) =
      if Q.eval x = Q.eval y then (L:ℂ) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul,wave_apply]
    rw [ortho]
    simp only [Int.cast_add,Int.cast_neg,neg_add_eq_zero,
      eq_comm (a := (↑(Q.eval y):ZMod L)),distinct_levels p hm hx hy]
  simp_rw [mul_left_comm _ (weight f x),← mul_sum,he]
  split <;> ring

lemma weighted_bound [NeZero L] (p : Period X (M*X^2) L) (hm : Q.lip < M)
    (he : 0 ≤ ε) (hs : ∑ k : ZMod L, ‖sample Q k X f‖ ≤ ε * (X:ℝ)^28) (n : ℤ) :
    ‖weighted Q X f n‖ ≤ ε * (X:ℝ)^25 := by
  by_cases hn : ∃ y ∈ block W X, Q.eval y = n
  · obtain ⟨y,hy,rfl⟩ := hn
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by exact_mod_cast p.l)
    rw [← Complex.norm_natCast L,← norm_mul,inversion p hm hy,Complex.norm_natCast]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,wave_norm,one_mul]
    apply hs.trans
    calc
      _ = (X:ℝ)^3 * (ε * (X:ℝ)^25) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast p.large) (by positivity)
  have hz : (block W X).filter (fun x ↦ Q.eval x = n) = ∅ :=
    filter_eq_empty_iff.mpr (fun x hx he ↦ hn ⟨x,hx,he⟩)
  rw [weighted,hz,sum_empty,norm_zero]
  positivity

/-- Cancellation on progressions in just one coordinate suffices. -/
theorem one_cancellation (hQ : Q.Generic) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {X : ℕ}, 0 < X → ∀ {f : W → ℤ → ℂ}, Inputs X f →
      (∃ i, Cancels X (f i) δ) → ∀ n : ℤ, ‖weighted Q X f n‖ ≤ ε * (X:ℝ)^25 := by
  let M := Q.lip + 1
  obtain ⟨δ,hδ,hh⟩ := sample_mass hQ (show 0 < M by unfold M; positivity) he
  refine ⟨δ,hδ,?_⟩
  intro X hx f hf hi n
  let L := 4096*(M*X^2)*X
  have p : Period X (M*X^2) L := ⟨hx,by unfold M; positivity,rfl⟩
  let : NeZero L := ⟨p.l.ne'⟩
  exact weighted_bound p (Nat.lt_succ_self Q.lip) he.le (hh p hf hi) n

end TruthMines.GenericCubics
