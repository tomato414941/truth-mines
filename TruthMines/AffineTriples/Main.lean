module

public import TruthMines.AffineTriples.SharpTriple
public import TruthMines.AffineTriples.Construction

/-! # The eventual exact answer to Green's problem 24 -/

@[expose] public section

open Finset
open scoped Classical

namespace TruthMines.AffineTriples

/-- The diagonal contributes exactly the linear term in the finite extremal count.
Both signs of a nonzero step count, for arbitrary finite subsets of the integers. -/
theorem bounded_remainder :
    ∃ C : ℕ, ∀ n : ℕ, n ^ 2 ≤ 3 * (extremal n + n) ∧
      3 * (extremal n + n) ≤ n ^ 2 + C := by
  refine ⟨2 * 10^56,fun n => ⟨extremal_lower n,?_⟩⟩
  obtain ⟨X,hx,h⟩ := attain n
  have H := (estimates X).1.1
  rw [defect,hits_copies,wt,hx,← h,ceiling] at H
  exact_mod_cast (show 3*((extremal n:ℝ)+n) ≤ (n:ℝ)^2+2*10^56 by linarith only [H])

/-- Eventual exact maximum, including the rounding term at multiples of three. -/
theorem eventual_exact (n : ℕ) (hn : 10^84 ≤ n) :
    extremal n + n = n^2 / 3 + 1 := by
  apply le_antisymm _ (exact_lower n (by omega))
  obtain ⟨X,hx,h⟩ := attain n
  have hw : (10:ℝ)^84 ≤ wt X := by rw [wt,hx]; exact_mod_cast hn
  have H := sharp_defect X hw
  rw [defect,hits_copies,wt,hx,← h] at H
  have hh : 3*(extremal n+n) ≤ n^2+3 := by
    exact_mod_cast (show 3*((extremal n:ℝ)+n) ≤ (n:ℝ)^2+3 by linarith only [H])
  omega

/-- The eventual formula fails at seven, by the known seven-point example. -/
theorem seven_exception : 7^2/3 + 1 < extremal 7 + 7 := by
  let A : Finset ℤ := {0,3,6,8,9,12,18}
  have hw : A.card = 7 := by decide
  have hc : copies A = 11 := by decide
  have hl : 11 ≤ extremal 7 := le_csSup (copies_bounded 7) ⟨A,hw,hc.symm⟩
  omega

end TruthMines.AffineTriples
