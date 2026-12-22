module

public import TruthMines.Core.Complexity.ArithmeticCircuit.SignedDigitAddition.Target
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Two stages on a whole word, with the high digit retained

The least significant position is 0. The outgoing transfer from
position i is read only at position i+1, not fed back into the choice
of any other transfer. At the two ends there is zero incoming transfer
and zero final interim digit. Keeping the high place gives the exact
untruncated integer sum, including negative sums.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition

variable {n : ℕ}

/-- Exact signed numerical interpretation, least significant digit first. -/
def value (r : ℤ) (p : Fin n → ℤ) : ℤ := ∑ i : Fin n, r^i.val*p i

def interimAt (r : ℤ) (t : ℤ → ℤ) (p : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  Fin.lastCases (motive := fun _ => ℤ) 0 (fun j => p j-r*t (p j)) i

def incomingAt (t : ℤ → ℤ) (p : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  Fin.cases (motive := fun _ => ℤ) 0 (fun j => t (p j)) i

def output (r : ℤ) (t : ℤ → ℤ) (p : Fin n → ℤ) (i : Fin (n+1)) : ℤ :=
  interimAt r t p i + incomingAt t p i

/-- Cancellation of each transfer is against the next radix weight,
not against a digit of the same weight. -/
theorem output_value (r : ℤ) (t : ℤ → ℤ) (p : Fin n → ℤ) :
    value r (output r t p) = value r p := by
  simp only [value,output,mul_add,Finset.sum_add_distrib]
  have a :
      (∑ i : Fin (n+1), r^i.val * interimAt r t p i) =
        ∑ j : Fin n, r^j.val*(p j-r*t (p j)) := by
    rw [Fin.sum_univ_castSucc]
    simp [interimAt]
  have b :
      (∑ i : Fin (n+1), r^i.val * incomingAt t p i) =
        ∑ j : Fin n, r^(j.val+1)*t (p j) := by
    rw [Fin.sum_univ_succ]
    simp [incomingAt]
  rw [a,b,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem output_in_range {r a b l u : ℤ} {t : ℤ→ℤ}
    (h : TwoStage r a b l u t) (p : Fin n → ℤ)
    (hp : ∀ i, -2*a≤p i ∧ p i≤2*b) (i : Fin (n+1)) :
    output r t p i ∈ Set.Icc (-a) b := by
  obtain ⟨hl,hla,hu,hub,h⟩ := h
  have carry (j : Fin (n+1)) : -l≤incomingAt t p j ∧ incomingAt t p j≤u := by
    induction j using Fin.cases with
    | zero => exact ⟨by simpa [incomingAt] using (show -l≤0 by omega),by simpa [incomingAt] using hu⟩
    | succ k =>
      simpa [incomingAt] using
        (show -l≤t (p k) ∧ t (p k)≤u from
          ⟨(h (p k) (hp k).1 (hp k).2).1,(h (p k) (hp k).1 (hp k).2).2.1⟩)
  induction i using Fin.lastCases with
  | last =>
    have hc := carry (Fin.last n)
    change -a≤output r t p (Fin.last n) ∧ output r t p (Fin.last n)≤b
    simp only [output,interimAt,Fin.lastCases_last,zero_add]
    omega
  | cast j =>
    have hc := carry j.castSucc
    simpa [output,interimAt] using (h (p j) (hp j).1 (hp j).2).2.2 _ hc.1 hc.2

/-- Produce actual bounded digits from the two originally supplied words. -/
def addWords {r a b l u : ℤ} {t : ℤ→ℤ} (h : TwoStage r a b l u t)
    (x y : Fin n → Digit a b) (i : Fin (n+1)) : Digit a b :=
  ⟨output r t (fun j => (x j).val+(y j).val) i,
    output_in_range h _ (fun j => by
      have hx := (x j).property
      have hy := (y j).property
      change -a≤(x j).val ∧ (x j).val≤b at hx
      change -a≤(y j).val ∧ (y j).val≤b at hy
      omega) i⟩

theorem addWords_value {r a b l u : ℤ} {t : ℤ→ℤ} (h : TwoStage r a b l u t)
    (x y : Fin n → Digit a b) :
    value r (fun i => (addWords h x y i).val) =
      value r (fun i => (x i).val) + value r (fun i => (y i).val) := by
  change value r (output r t (fun j => (x j).val+(y j).val)) = _
  rw [output_value]
  simp only [value,mul_add,Finset.sum_add_distrib]

end TruthMines.Core.Complexity.DivisionFree.SignedDigitAddition
