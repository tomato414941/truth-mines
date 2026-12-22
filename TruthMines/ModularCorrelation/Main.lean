module

public import TruthMines.ModularCorrelation.Prediction
public import TruthMines.ModularCorrelation.Correlation

/-!
# Exponential correlation decay for modular functions

The statements hold for every finite field and every period nonzero in it.
The cases not covered by earlier work are those of odd characteristic with
a character of odd order at least three. The README lists the earlier work.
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

/-- This includes a nontrivial character of the Hamming residue tested
against the sign of any binary polynomial. -/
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

/-- A nontrivial character of the Hamming residue against any bounded
table of one polynomial over a finite field. Any root `ω ≠ 1` of
`ω ^ m = 1` is allowed, primitive or not. -/
theorem weight_character (hm : 2 ≤ m) (hunit : (m : K) ≠ 0) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) K) (hP : P.totalDegree ≤ d)
    (f : K → ℂ) (hf : ∀ a, ‖f a‖ ≤ 1)
    (ω : ℂ) (hw : ω ^ m = 1) (hne : ω ≠ 1) :
    ‖∑ s : Finset (Fin n), f (value P s) * ω ^ s.card‖ ≤
      2^n * decay n m ((Fintype.card K - 1) * d) := by
  let u (a : ZMod m) := ω^a.val
  have hp (a : ℕ) : u a = ω^a := by
    unfold u
    rw [ZMod.val_natCast]
    calc
      _ = ω^(a % m + m*(a/m)) := by rw [pow_add,pow_mul,hw,one_pow,mul_one]
      _ = _ := by rw [Nat.mod_add_div]
  have hn : ‖ω‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne m)).mp
    rw [← norm_pow,hw,norm_one]
  have hz : ∑ a, u a = 0 := by
    have he : (∑ a, u a) * ω = ∑ a, u a := by
      rw [sum_mul]
      apply Fintype.sum_equiv (Equiv.addRight (1 : ZMod m))
      intro a
      change ω^a.val * ω = u (a+1)
      simpa only [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,pow_succ] using
        (hp (a.val+1)).symm
    exact (mul_eq_zero.mp (show (∑ a, u a) * (ω-1) = 0 by
      rw [mul_sub,he,mul_one,sub_self])).resolve_right (sub_ne_zero.mpr hne)
  have h := modular_correlation hm hunit hd P hP f u hf
    (fun a => by simp [u,norm_pow,hn]) hz
  simpa only [phaseSum,hp] using h

/-- The classical exponential sum for coprime periods: an additive
character of a polynomial over a prime field against a nontrivial
character of the weight. The block length is 2(16m(p-1)d)^2. -/
theorem prime_field_sum {p : ℕ} [Fact p.Prime] (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (hd : 1 ≤ d)
    (P : MvPolynomial (Fin n) (ZMod p)) (hP : P.totalDegree ≤ d)
    (ζ ω : ℂ) (hζ : ζ ^ p = 1) (hw : ω ^ m = 1) (hne : ω ≠ 1) :
    ‖∑ s : Finset (Fin n), ζ ^ (value P s).val * ω ^ s.card‖ ≤
      2^n * ((m-1 : ℝ) * (31/32) ^ (n / (2*(16*m*((p-1)*d))^2))) := by
  have hunit : (m : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact hpm
  have hn : ‖ζ‖ = 1 := by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).mp
    rw [← norm_pow,hζ,norm_one]
  have h := weight_character hm hunit hd P hP (fun a => ζ^a.val)
    (fun a => by simp [norm_pow,hn]) ω hw hne
  simpa only [decay,width,ZMod.card] using h


end TruthMines.ModularCorrelation
