module

public import TruthMines.BinaryRamsey.Diffuse
public import TruthMines.BinaryRamsey.Payment
public import TruthMines.BinaryRamsey.Parameters
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Paying for the initial segment in the diffuse case
-/

@[expose] public section

namespace TruthMines.BinaryRamsey

open Finset


variable {ι : Type*} [LinearOrder ι] {M : Matrix ι ι (ZMod 2)}
    {S A B Q : Finset ι} {d m a : ℕ} {δ c : ℝ}

/-- Converting every lower-rank estimate into a uniform contribution. -/
theorem one_pivot {T : Finset ι}
    (hδ : 0 ≤ δ) (hδ' : 4*δ ≤ 1) (hc : 0 < c)
    (hs : 4 * (((d+1 : ℕ) : ℝ)+1)^3 * δ ≤ 1)
    (he : (1 - 4*δ) * S.card ≤ 2 * (T.card : ℝ))
    (ht : Bound M T d a c) :
    coeff c d ^ (a+1) * ((1-4*δ)*usable S.card (d+1) a)^(d+a) ≤
      2 ^ fee (d+1) a * (((d+a).factorial : ℝ) * (cliques M 0 T (d+a)).card) := by
  have h0 := mul_nonneg (sub_nonneg.mpr hδ') (usable_nonneg (S.card : ℝ) (d+1) a)
  have h1 := usable_step (a := a) hδ hs he
  calc
    _ ≤ coeff c d ^ (a+1) * (2*usable T.card d a)^(d+a) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 _) (pow_nonneg (coeff_pos hc d).le _)
    _ = 2^(d+a) * (coeff c d ^ (a+1) * usable T.card d a ^ (d+a)) := by
      rw [mul_pow]; ring
    _ ≤ 2^(d+a) * (2 ^ fee d a * (((d+a).factorial : ℝ) * (cliques M 0 T (d+a)).card)) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [fee_succ, pow_add]; ring

/-- Count just the single-pivot branches, reducing the loss in the coefficient once. -/
theorem pivot_sum (hδ : 0 ≤ δ) (hδ' : 4*δ ≤ 1) (hc : 0 < c)
    (hs : 4 * (((d+1 : ℕ) : ℝ)+1)^3 * δ ≤ 1)
    (hq : (1-3*δ) * (A.card : ℝ) ≤ Q.card)
    (he : ∀ i ∈ Q, (1 - 4*δ) * S.card ≤ 2 * ((follow M B i).card : ℝ))
    (ht : ∀ i ∈ Q, Bound M (follow M B i) d a c) :
    coeff c (d+1) ^ (a+1) * (A.card : ℝ) * usable S.card (d+1) a ^ (d+a) ≤
      2 ^ fee (d+1) a * ((d+a).factorial : ℝ) *
        (∑ i ∈ Q, ((cliques M 0 (follow M B i) (d+a)).card : ℝ)) := by
  let y := usable S.card (d+1) a
  have hy : 0 ≤ y := usable_nonneg _ _ _
  have h0 := coeff_pos hc d
  have h1 := sub_nonneg.mpr hδ'
  calc
    _ ≤ ((1-3*δ) * coeff c d ^ (a+1) * (1-4*δ)^(d+a)) * (A.card : ℝ) * y^(d+a) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (coeff_payment hc hδ hδ' hs a)
        (by positivity)) (by positivity)
    _ = (1-3*δ) * (A.card : ℝ) * (coeff c d ^ (a+1) * ((1-4*δ)*y)^(d+a)) := by rw [mul_pow]; ring
    _ ≤ (Q.card : ℝ) * (coeff c d ^ (a+1) * ((1-4*δ)*y)^(d+a)) :=
      mul_le_mul_of_nonneg_right hq (by positivity)
    _ = ∑ _i ∈ Q, coeff c d ^ (a+1) * ((1-4*δ)*y)^(d+a) := by
      rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact one_pivot hδ hδ' hc hs (he i hi) (ht i hi)

/-- The entire suffix and the one-pivot branches together suffice. -/
theorem assemble (hc : 0 < c) (ha : A ∪ B = S) (hb : Before A B) (hQ : Q ⊆ A)
    (h0 : Bound M B (d+1) a c)
    (h1 : coeff c (d+1) ^ (a+1) * (A.card : ℝ) * usable S.card (d+1) a ^ (d+a) ≤
      2 ^ fee (d+1) a * ((d+a).factorial : ℝ) *
        (∑ i ∈ Q, ((cliques M 0 (follow M B i) (d+a)).card : ℝ))) :
    Bound M S (d+1) a c := by
  have hAs : A ⊆ S := ha ▸ subset_union_left
  have hBs : B ⊆ S := ha ▸ subset_union_right
  have he : (S.card : ℝ) = (A.card : ℝ) + B.card := by
    rw [← ha, card_union_of_disjoint hb.disjoint, Nat.cast_add]
  have hcnt := peel_count (hQ.trans hAs) hBs (hb.mono hQ (Subset.refl _)) M (d+a)
  let x := usable S.card (d+1) a
  let y := usable B.card (d+1) a
  let p := (A.card : ℝ)
  let k := d+a
  let w := coeff c (d+1) ^ (a+1)
  let z := (2 : ℝ) ^ fee (d+1) a
  let b : ℝ := (cliques M 0 B (k+1)).card
  let t : ℝ := ∑ i ∈ Q, ((cliques M 0 (follow M B i) k).card : ℝ)
  have hcnt' : b + t ≤ ((cliques M 0 S (k+1)).card : ℝ) := by
    unfold b t k
    exact_mod_cast hcnt
  have hw : 0 ≤ w := pow_nonneg (coeff_pos hc _).le _
  have hz : 0 ≤ z := by unfold z; positivity
  have hl : x^(k+1) ≤ y^(k+1) + (k+1:ℝ)*p*x^k :=
    usable_loss (by positivity) he (d+1) a k
  unfold Bound at h0 ⊢
  rw [show d+1+a = k+1 by unfold k; omega] at h0 ⊢
  change w * y^(k+1) ≤ z * (((k+1).factorial : ℝ) * b) at h0
  change w * p * x^k ≤ z * (k.factorial : ℝ) * t at h1
  calc
    w * x^(k+1) ≤ w * (y^(k+1) + (k+1:ℝ)*p*x^k) :=
      mul_le_mul_of_nonneg_left hl hw
    _ = w * y^(k+1) + (k+1:ℝ)*(w*p*x^k) := by ring
    _ ≤ z * (((k+1).factorial : ℝ) * b) + (k+1:ℝ)*(z * (k.factorial : ℝ)*t) :=
      add_le_add h0 (mul_le_mul_of_nonneg_left h1 (by positivity))
    _ = z * (((k+1).factorial : ℝ) * (b + t)) := by rw [Nat.factorial_succ]; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcnt' (by positivity)) hz

end TruthMines.BinaryRamsey
