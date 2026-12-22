module

public import TruthMines.ModularCorrelation.Prediction
public import TruthMines.ModularCorrelation.Correlation

/-!
# Exponential correlation decay for modular functions

The statements hold for every finite field and every period nonzero in it.
This module is the base case of `TruthMines.MixedCut` and claims no new
result. For a fixed period the decay also follows from the XOR theorem for
versatile functions of Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola.
The README gives the reduction.
-/

@[expose] public section

namespace TruthMines.ModularCorrelation

open Finset

variable {n m d : ℕ} {K : Type} [Field K] [Fintype K] [NeZero m]

/-- An arbitrary table of a single polynomial cannot predict the residue
with more than exponentially small advantage over a uniform guess. -/
theorem residue_prediction (hm : 2 ≤ m) (hunit : (m : K) ≠ 0) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d) (g : K → ZMod m) :
    (m : ℝ) * hits P g ≤
      2^n * (1 + decay n m ((Fintype.card K - 1) * d)) := by
  let D := (Fintype.card K - 1)*d
  let L := width m D
  let k := n / L
  let r := n % L
  have he : k * L + r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n L
  let e : Layout k L r n := Fintype.equivOfCardEq (by simpa using he)
  rw [hits_sum e he,Nat.cast_sum,mul_sum]
  refine le_trans (sum_le_sum (fun B _ => hits_slice_bound hm hunit hd P hP g e B)) ?_
  rw [sum_const,card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat, ← mul_assoc, ← pow_add]
  change (2:ℝ)^(r + k * L) * (1 + (m-1 : ℝ) * (31/32)^k) ≤ _
  rw [Nat.add_comm r,he]
  exact le_rfl

/-- Any bounded table of one polynomial against any bounded function of
the Hamming residue with zero sum, for instance a nontrivial character. -/
theorem modular_correlation (hm : 2 ≤ m) (hunit : (m : K) ≠ 0) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d)
    (f : K → ℂ) (u : ZMod m → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (hu : ∀ a, ‖u a‖ ≤ 1) (hz : ∑ a, u a = 0) :
    ‖phaseSum P f u‖ ≤
      2^n * decay n m ((Fintype.card K - 1) * d) := by
  classical
  have h := correlation_of_prediction (value P) (fun s => (s.card : ZMod m))
    f u hf hu hz (decay n m ((Fintype.card K - 1) * d)) (by
      intro g
      rw [ZMod.card,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
      exact residue_prediction hm hunit hd P hP g)
  rw [Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h

end TruthMines.ModularCorrelation
