module

public import TruthMines.MixedCut.Combine
public import TruthMines.Core.Complexity.ACC.Majority

/-!
# Terms whose ternary part is a circuit of the standard model

Razborov's approximation of a circuit, in the form proved in
`TruthMines.Core.Complexity.ACC`, gives one polynomial over the
three-element field. The pair bound then applies as for formulas.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MixedCut

open Finset

open Core.Complexity.ACC (Circuit exists_agreeing_set)

open scoped BigOperators Classical

variable {n k r h s b l : ℕ} {ω : ℂ}

theorem bits_injective : Function.Injective (bits : Point n → Fin n → Bool) := by
  intro x y hxy
  ext i
  have h := congrFun hxy i
  simpa [bits] using h

theorem eval_bits (x : Point n) (q : Poly n 3) :
    MvPolynomial.eval (fun i => Core.ProbabilisticPolynomials.bit (ZMod 3) (bits x i)) q =
      value q x := by
  have h : (fun i => Core.ProbabilisticPolynomials.bit (ZMod 3) (bits x i)) =
      fun i => if i ∈ x then (1 : ZMod 3) else 0 := by
    funext i
    simp [Core.ProbabilisticPolynomials.bit, bits]
  rw [value, h]

/-- The ternary value that is zero exactly where the circuit outputs true. -/
def reject (C : Circuit 3 n) (x : Point n) : ZMod 3 :=
  if C.eval (bits x) = true then 0 else 1

theorem reject_eq_zero (C : Circuit 3 n) (x : Point n) :
    reject C x = 0 ↔ C.eval (bits x) = true := by
  unfold reject
  cases C.eval (bits x) <;> simp

/-- One polynomial of degree at most (2l)^depth vanishes exactly where the
circuit outputs true, outside a fraction andOrCount/2^l of the inputs. -/
theorem circuit_approximate (C : Circuit 3 n) (hl : 1 ≤ l) :
    ∃ R : Poly n 3, R.totalDegree ≤ (2*l)^C.depth ∧
      (univ.filter fun x : Point n => value R x ≠ reject C x).card * 2^l ≤
        C.andOrCount * 2^n := by
  obtain ⟨σ, S, hS, hcard⟩ :=
    exists_agreeing_set (C.approx l) C.eval _ (C.approx_computes l)
  let q : Poly n 3 := (C.approx l).poly σ
  have hq : q.totalDegree ≤ (2*l)^C.depth :=
    ((C.approx l).totalDegree_le_degree σ).trans (C.approx_degree_le hl)
  refine ⟨1 - q, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    rw [MvPolynomial.totalDegree_one]
    exact max_le (Nat.zero_le _) hq
  · let B := univ.filter fun x : Point n => value (1 - q) x ≠ reject C x
    have hmap : ∀ x ∈ B, bits x ∈ Sᶜ := by
      intro x hx
      rw [mem_compl]
      intro hxS
      have he := hS _ hxS
      rw [eval_bits] at he
      have hv : value (1 - q) x = 1 - value q x := by simp [value]
      apply (mem_filter.mp hx).2
      rw [hv, he, reject]
      cases C.eval (bits x) <;> simp [Core.ProbabilisticPolynomials.bit]
    have hle : B.card ≤ Sᶜ.card :=
      card_le_card_of_injOn bits hmap (bits_injective.injOn)
    have hcompl : (Sᶜ.card : ℝ) ≤ C.andOrCount / 2^l * 2^n := by
      rw [card_compl, Nat.cast_sub (card_le_univ _)]
      have hc : (Fintype.card (Fin n → Bool) : ℝ) = 2^n := by simp
      rw [hc]
      linarith
    have hB : (B.card : ℝ) ≤ C.andOrCount / 2^l * 2^n :=
      (Nat.cast_le (α := ℝ) |>.mpr hle).trans hcompl
    have h2 : (0:ℝ) < 2^l := by positivity
    have hreal : (B.card : ℝ) * 2^l ≤ (C.andOrCount : ℝ) * 2^n := by
      have h3 := mul_le_mul_of_nonneg_right hB h2.le
      have h4 : (C.andOrCount : ℝ) / 2^l * 2^n * 2^l = C.andOrCount * 2^n := by
        field_simp
      rwa [h4] at h3
    exact_mod_cast hreal

theorem circuit_pairs (hc : TernaryBound) (hw : Fifth ω) (hl : 1 ≤ l)
    (hs : s * 2^(2*b+2) ≤ 2^l) (hp : Regime n r ((2*l)^h) b)
    {E : Point n → Prop} [DecidablePred E] (he : CircuitTerm n h s r E) (u : ℕ) :
    ‖pairs ω u E‖ ≤ 1/2^(2*b) := by
  obtain ⟨k, P, C, hP, hh, hcount, he⟩ := he
  obtain ⟨R, hR, hbad⟩ := circuit_approximate C hl
  have hR' : R.totalDegree ≤ (2*l)^h :=
    hR.trans (Nat.pow_le_pow_right (by omega) hh)
  have hbad' := hbad.trans (Nat.mul_le_mul_right _ hcount)
  refine approx_pairs hc hw (by positivity) hs hp hP hR' hbad' ?_ u
  intro x
  rw [he x, reject_eq_zero]


end TruthMines.MixedCut
