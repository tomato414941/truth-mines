module

public import TruthMines.ModularSwitch.Functional
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# The functional on symmetric functions, at frequencies that run through every residue
-/

@[expose] public section

noncomputable section

namespace TruthMines.ModularSwitch

open Finset Polynomial

variable {K : Type} [Field K] {m N e : ℕ} [NeZero m] {ζ : K}

omit [NeZero m] in
/-- Pairing a sum of monomials with a function of the exponent. -/
theorem pair_sum {ι : Type} (s : Finset ι) (w : ι → K) (d : ι → ℕ)
    (hd : ∀ j ∈ s, d j ≤ N) (φ : ℕ → K) :
    ∑ k ∈ range (N+1), (∑ j ∈ s, C (w j) * X^(d j)).coeff k * φ k =
      ∑ j ∈ s, w j * φ (d j) := by
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  rw [sum_eq_single (d j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact absurd (mem_range.mpr (Nat.lt_succ_of_le (hd j hj))) hnot

omit [NeZero m] in
theorem expand_prod (a : Fin N → K) :
    ∏ i, (1 + C (a i) * X) = ∑ x : Point N, C (∏ i ∈ x, a i) * X^x.card := by
  rw [prod_one_add, powerset_univ]
  exact sum_congr rfl fun x _ => by rw [prod_mul_distrib, prod_const, map_prod]

/-- The product over all residues is the cyclotomic identity in reversed form. -/
theorem roots_prod (h : IsPrimitiveRoot ζ m) :
    ∏ w : ZMod m, (1 - C (charVal ζ w) * X) = (1 - X^m : K[X]) := by
  classical
  have hpos := NeZero.pos m
  have hC : IsPrimitiveRoot (C ζ : K[X]) m := h.map_of_injective C_injective
  have hinj : Function.Injective (fun w : ZMod m => (C (charVal ζ w) : K[X])) := by
    intro u v huv
    exact ZMod.val_injective m (h.pow_inj u.val_lt v.val_lt (C_injective huv))
  have hset : (univ : Finset (ZMod m)).image (fun w => (C (charVal ζ w) : K[X])) =
      nthRootsFinset m (1 : K[X]) := by
    apply eq_of_subset_of_card_le
    · intro μ hμ
      obtain ⟨w, -, rfl⟩ := mem_image.mp hμ
      rw [mem_nthRootsFinset hpos, ← C_pow, char_period h, C_1]
    · rw [hC.card_nthRootsFinset, card_image_of_injective _ hinj, card_univ, ZMod.card]
  have hx := hC.pow_sub_pow_eq_prod_sub_mul (1 : K[X]) X hpos
  rw [one_pow] at hx
  rw [hx, ← hset, prod_image (fun u _ v _ huv => hinj huv)]

/-- In each block of m coordinates the frequency runs once through all
residues, starting at a value chosen for the block. -/
def cyc (τ : Fin e → ZMod m) : Freq (e*m) m := fun k =>
  τ (finProdFinEquiv.symm k).1 + ZMod.finEquiv m (finProdFinEquiv.symm k).2

theorem cyc_prod (h : IsPrimitiveRoot ζ m) (τ : Fin e → ZMod m) :
    ∏ k : Fin (e*m), (1 + C (-charVal ζ (-cyc τ k)) * X) = (1 - X^m : K[X])^e := by
  rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
  simp only [cyc, Equiv.symm_apply_apply]
  have hb (b : Fin e) :
      ∏ i : Fin m, (1 + C (-charVal ζ (-(τ b + ZMod.finEquiv m i))) * X) =
        (1 - X^m : K[X]) := by
    rw [← roots_prod h]
    let E : Fin m ≃ ZMod m :=
      (ZMod.finEquiv m).toEquiv.trans ((Equiv.addLeft (τ b)).trans (Equiv.neg _))
    rw [← Equiv.prod_comp E]
    apply prod_congr rfl
    intro i _
    change 1 + C (-charVal ζ (-(τ b + ZMod.finEquiv m i))) * X =
      1 - C (charVal ζ (-(τ b + ZMod.finEquiv m i))) * X
    rw [map_neg, neg_mul, sub_eq_add_neg]
  simp only [hb, prod_const, card_univ, Fintype.card_fin]

/-- On a function of the weight, the functional at a cycling frequency
is the e-th difference with step m. -/
theorem functional_cyclic (h : IsPrimitiveRoot ζ m) (τ : Fin e → ZMod m) (φ : ℕ → K) :
    functional ζ (cyc τ) (fun x : Point (e*m) => φ x.card) =
      ∑ i ∈ range (e+1), (-1)^i * (e.choose i : K) * φ (m*i) := by
  have hexp : (1 - X^m : K[X])^e =
      ∑ i ∈ range (e+1), C ((-1)^i * (e.choose i : K)) * X^(m*i) := by
    rw [sub_eq_neg_add, add_pow]
    apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, neg_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one,
      map_natCast]
    ring
  have h1 := pair_sum (N := e*m) (univ : Finset (Point (e*m)))
    (fun x => ∏ i ∈ x, -charVal ζ (-cyc τ i)) (fun x => x.card)
    (fun x _ => card_finset_fin_le x) φ
  have h2 := pair_sum (N := e*m) (range (e+1)) (fun i => (-1)^i * (e.choose i : K))
    (fun i => m*i) (fun i hi =>
      (Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp (mem_range.mp hi))).trans_eq
        (Nat.mul_comm m e)) φ
  rw [← expand_prod, cyc_prod h, hexp] at h1
  exact h1.symm.trans h2

/-- If the e-th difference with step m of a function of the weight does
not vanish, then its character list is exponentially long in e. -/
theorem cyclic_lower (h : IsPrimitiveRoot ζ m) {S : Finset (Freq (e*m) m)} {φ : ℕ → K}
    (hs : InList (wave ζ) S (fun x : Point (e*m) => φ x.card))
    (hne : ∑ i ∈ range (e+1), (-1)^i * (e.choose i : K) * φ (m*i) ≠ 0) :
    m^e ≤ S.card * (m-1)^e := by
  classical
  let π : Freq (e*m) m → Freq e m := fun u b =>
    u (finProdFinEquiv (b, (ZMod.finEquiv m).symm 0))
  refine (cover_bound (S := S.image π) ?_).trans (Nat.mul_le_mul_right _ card_image_le)
  intro τ
  by_contra! hn
  apply hne
  rw [← functional_cyclic h τ φ]
  apply functional_zero hs
  intro u hu
  obtain ⟨b, hb⟩ := hn (π u) (mem_image_of_mem π hu)
  refine functional_wave h u (cyc τ)
    (i := finProdFinEquiv (b, (ZMod.finEquiv m).symm 0)) ?_
  simp only [cyc, Equiv.symm_apply_apply, RingEquiv.apply_symm_apply, add_zero]
  exact hb


end TruthMines.ModularSwitch
