module

public import TruthMines.GenericCubics.NoWrap
public import TruthMines.GenericCubics.Transfer

/-! From the modular short-box estimates to a bound for one nonzero shift. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open Matrix

variable {L X M q r U H C g N b : ℕ} {k : ZMod L} {Q : Form} {h : Vec I}

def modCost (C : ℕ) := (8:ℝ)^14 * (C:ℝ)^9

def price (C U g q : ℕ) : ℝ :=
  modCost C * (1 / (U:ℝ)^9 + (g:ℝ)^9 / (q:ℝ)^9)

lemma price_nn (C U g q : ℕ) : 0 ≤ price C U g q := by unfold price modCost; positivity

lemma scaled_price (hq : 0 < q) (hu : 0 < U)
    (he : N*q^18 ≤ 8^28 * C^18 * U^b * (max q (U*g))^18) :
    (N:ℝ) ≤ (price C U g q)^2 * (U:ℝ)^(b+18) := by
  have hh : (N:ℝ) * (q:ℝ)^18 ≤
      8^28 * (C:ℝ)^18 * (U:ℝ)^b * (↑(max q (U*g)) : ℝ)^18 := by exact_mod_cast he
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (q:ℝ)^18 by positivity)
  have hm : (↑(max q (U*g)) : ℝ)^9 ≤ (q:ℝ)^9 + ((U:ℝ)*g)^9 := by
    rcases le_total (U*g) q with h|h
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (by positivity)
    · rw [max_eq_right h,Nat.cast_mul]; exact le_add_of_nonneg_left (by positivity)
  apply hh.trans
  calc
    _ = 8^28 * (C:ℝ)^18 * (U:ℝ)^b * ((↑(max q (U*g)) : ℝ)^9)^2 := by rw [← pow_mul]
    _ ≤ 8^28 * (C:ℝ)^18 * (U:ℝ)^b * ((q:ℝ)^9 + ((U:ℝ)*g)^9)^2 := by gcongr
    _ = _ := by
      unfold price modCost
      rw [pow_add]
      field_simp

lemma Form.upper_at (Q : Form) (hh : height h ≤ H) (u : Vec J) :
    height (Q.mixed h *ᵥ u) ≤ Q.op * H * height u :=
  (Q.upper _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))

lemma Form.upper_t_at (Q : Form) (hh : height h ≤ H) (w : Vec W) :
    height ((Q.mixed h)ᵀ *ᵥ w) ≤ Q.op * H * height w :=
  (Q.upper_transpose _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hh))

lemma Full.mod_score [NeZero L] (hQ : Full Q C) (a : Approx k M X U q r)
    (p : Period X (M*X^2) L) (hu : 0 < U) (hu' : U ≤ X)
    (hB : (8*Q.op+1)*H*U^2 ≤ X^2) (hh : h ≠ 0) (hh' : height h ≤ H) :
    score k (Q.mixed h) X (M*X^2) ≤ factor * price C U (content h) q := by
  apply score_bound p hu hu' (price_nn _ _ _ _)
  · apply scaled_price (b := 0) a.pos hu
    apply (hQ.mod_direct a.pos hu hh _ (fun x hx ↦ mem_cube.mp (mem_filter.mp hx).1)
      (fun x hx ↦ (a.split p hB hx (Q.upper_at hh' x)).1)).trans
    rw [pow_zero,mul_one]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  · apply scaled_price (b := 10) a.pos hu
    exact hQ.mod_transpose a.pos hu hh _ (fun x hx ↦ mem_cube.mp (mem_filter.mp hx).1)
      (fun x hx ↦ (a.split p hB hx (Q.upper_t_at hh' x)).1)

end TruthMines.GenericCubics
