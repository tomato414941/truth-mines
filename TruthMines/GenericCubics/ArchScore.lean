module

public import TruthMines.GenericCubics.ModScore
public import TruthMines.GenericCubics.Packing

/-! Small-denominator control from the real size constraint outside a short box of shifts. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {L X M q r s U H C N b D : ℕ} {k : ZMod L} {Q : Form} {h : Vec I}

def archCost (Q : Form) (C : ℕ) := ((2*C+1:ℕ) : ℝ)^9 + (arch Q C:ℝ)^14

lemma archCost_nn (Q : Form) (C : ℕ) : 0 ≤ archCost Q C := by unfold archCost; positivity

lemma scaled_arch (hU : 0 < U) {c : ℝ} (hd : (D:ℝ) ≤ c^2) (he : N ≤ D * U^b) :
    (N:ℝ) ≤ (c / (U:ℝ)^9)^2 * (U:ℝ)^(b+18) := by
  calc
    _ ≤ (D:ℝ) * (U:ℝ)^b := by exact_mod_cast he
    _ ≤ c^2 * (U:ℝ)^b := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by rw [pow_add]; field_simp

lemma Full.arch_score [NeZero L] (hQ : Full Q C) (a : Approx k M X (s^10) q r)
    (p : Period X (M*X^2) L) (hs : 0 < s) (hu : s^10 ≤ X)
    (hq : q ≤ s^11) (hd : 8*M*s^30 ≤ (residual k q r).natAbs)
    (hB : (8*Q.op+1)*X*(s^10)^2 ≤ X^2)
    (hh : X ≤ s^9 * height h) (hh' : height h ≤ X) :
    score k (Q.mixed h) X (M*X^2) ≤ factor * (archCost Q C / (↑(s^10):ℝ)^9) := by
  have hn : h ≠ 0 := by
    intro he
    rw [height_zero.mpr he,mul_zero] at hh
    exact p.x.not_ge hh
  have hv := pow_pos hs 10
  have hc := archCost_nn Q C
  apply score_bound p hv hu (by positivity)
  · apply scaled_arch (D := (2*C+1)^18) (b := 0) hv
    · unfold archCost
      push_cast
      rw [show 18 = 9*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _
    rw [pow_zero,mul_one]
    apply hQ.small_direct hn
    intro u hu
    apply le_of_mul_le_mul_left _ (pow_pos hs 9)
    exact (a.small_output p hs hq hd hB hu (Q.upper_at hh' u)).trans hh
  · apply scaled_arch (D := arch Q C ^ 28) (b := 10) hv
    · unfold archCost
      rw [Nat.cast_pow,show 28 = 14*2 by decide,pow_mul]
      exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left (by positivity)) _
    apply hQ.small_transpose hn hv _ (fun _ hw ↦ mem_cube.mp (mem_filter.mp hw).1)
    intro w hw
    apply le_of_mul_le_mul_left _ (pow_pos hs 9)
    exact (a.small_output p hs hq hd hB hw (Q.upper_t_at hh' w)).trans hh

end TruthMines.GenericCubics
