import TruthMines.AndrewsCurtisConjecture.FoxPeakLengthTimesAC3ProductBounds

/-!
# Rank-2 `autSwap` Fox-Determinant Duality and Closed-Form Fox Expansion of `T(a + 1, b; 3, 1)`

Establishes:
1. **Universal Rank-2 `autSwap` Fox-Determinant & Coordinate Newton-Polygon Duality**
   (`foxDetAb_applyAut_autSwap`, `l1Norm_foxDetAb_applyAut_autSwap`,
   `newtonSpan_zero_foxDetAb_applyAut_autSwap`, `newtonSpan_one_foxDetAb_applyAut_autSwap`,
   `not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne`).
2. **Exact Five-Segment Closed Form of `foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)`**
   (`tbsDetExpr`, `foxDetAb_twistedBSTower_succ_nat_eq`) for all `a b : ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Universal Rank-2 `autSwap` Duality on `foxDetAb` and `newtonSpan` -/

/-- Involutive coordinate-swap automorphism `(x, y) ↦ (y, x)` on `AbGroup 2`. -/
def swapAbGroup2 : AbGroup 2 →* AbGroup 2 where
  toFun m := abPt (abCoord 1 m) (abCoord 0 m)
  map_one' := abPt_zero_zero
  map_mul' g x := by
    rw [abCoord_mul, abCoord_mul, ← abPt_mul]

lemma swapAbGroup2_involutive : Function.Involutive swapAbGroup2 := by
  intro m
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> rfl

lemma swapAbGroup2_injective : Function.Injective swapAbGroup2 :=
  swapAbGroup2_involutive.injective

@[simp] lemma abCoord_zero_swapAbGroup2 (m : AbGroup 2) :
    abCoord 0 (swapAbGroup2 m) = abCoord 1 m := rfl

@[simp] lemma abCoord_one_swapAbGroup2 (m : AbGroup 2) :
    abCoord 1 (swapAbGroup2 m) = abCoord 0 m := rfl

/-- Induced involutive ring homomorphism on `AbGroupRing 2 = ℤ[ℤ²]`. -/
def swapAbRing2 : AbGroupRing 2 →+* AbGroupRing 2 :=
  (MonoidAlgebra.mapDomainAlgHom ℤ ℤ swapAbGroup2).toRingHom

lemma abHom_autSwap (w : FreeGroup (Fin 2)) :
    abHom 2 (autSwap w) = swapAbGroup2 (abHom 2 w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    fin_cases i
    · change abHom 2 (autSwap genX) = swapAbGroup2 (abHom 2 genX)
      rw [autSwap_genX, abHom_two_genY, abHom_two_genX]; rfl
    · change abHom 2 (autSwap genY) = swapAbGroup2 (abHom 2 genY)
      rw [autSwap_genY, abHom_two_genX, abHom_two_genY]; rfl
  | inv_of i ih => simp [map_inv, ih]
  | mul u v ih₁ ih₂ => simp [map_mul, ih₁, ih₂]

lemma abOf_autSwap (w : FreeGroup (Fin 2)) :
    abOf (autSwap w) = swapAbRing2 (abOf w) := by
  simp [swapAbRing2, abOf_eq_single, abHom_autSwap]

lemma foxDerivAb_autSwap (w : FreeGroup (Fin 2)) :
    foxDerivAb 0 (autSwap w) = swapAbRing2 (foxDerivAb 1 w) ∧
    foxDerivAb 1 (autSwap w) = swapAbRing2 (foxDerivAb 0 w) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i =>
    fin_cases i
    · change foxDerivAb 0 (autSwap genX) = swapAbRing2 (foxDerivAb 1 genX) ∧
        foxDerivAb 1 (autSwap genX) = swapAbRing2 (foxDerivAb 0 genX)
      rw [autSwap_genX]
      change foxDerivAb 0 (FreeGroup.of 1) = swapAbRing2 (foxDerivAb 1 (FreeGroup.of 0)) ∧
        foxDerivAb 1 (FreeGroup.of 1) = swapAbRing2 (foxDerivAb 0 (FreeGroup.of 0))
      simp
    · change foxDerivAb 0 (autSwap genY) = swapAbRing2 (foxDerivAb 1 genY) ∧
        foxDerivAb 1 (autSwap genY) = swapAbRing2 (foxDerivAb 0 genY)
      rw [autSwap_genY]
      change foxDerivAb 0 (FreeGroup.of 0) = swapAbRing2 (foxDerivAb 1 (FreeGroup.of 1)) ∧
        foxDerivAb 1 (FreeGroup.of 0) = swapAbRing2 (foxDerivAb 0 (FreeGroup.of 1))
      simp
  | inv_of i ih =>
    rw [map_inv, foxDerivAb_inv, foxDerivAb_inv, foxDerivAb_inv, foxDerivAb_inv,
      ih.1, ih.2, ← map_inv, abOf_autSwap]
    fin_cases i <;> simp
  | mul u v ih₁ ih₂ =>
    rw [map_mul, foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      ih₁.1, ih₁.2, ih₂.1, ih₂.2, abOf_autSwap]
    simp

/-- Swapping generators in rank `2` negates and swaps the coordinates of `foxDetAb P`. -/
theorem foxDetAb_applyAut_autSwap (P : BalancedPresentation 2) :
    foxDetAb (applyAut autSwap P) = -swapAbRing2 (foxDetAb P) := by
  rw [foxDetAb_two, foxDetAb_two]
  dsimp only [applyAut, Function.comp_apply]
  rw [(foxDerivAb_autSwap (P 0)).1, (foxDerivAb_autSwap (P 0)).2,
    (foxDerivAb_autSwap (P 1)).1, (foxDerivAb_autSwap (P 1)).2,
    map_sub, map_mul, map_mul]
  ring

theorem l1Norm_foxDetAb_applyAut_autSwap (P : BalancedPresentation 2) :
    l1Norm (foxDetAb (applyAut autSwap P)) = l1Norm (foxDetAb P) := by
  rw [foxDetAb_applyAut_autSwap, l1Norm_neg]
  exact l1Norm_mapDomain_of_injective swapAbGroup2 swapAbGroup2_injective (foxDetAb P)

private lemma support_neg_swapAbRing2 (f : AbGroupRing 2) :
    (-swapAbRing2 f).coeff.support = f.coeff.support.image swapAbGroup2 := by
  classical
  have hNeg : (-swapAbRing2 f).coeff.support = (swapAbRing2 f).coeff.support := by
    ext x; simp [Finsupp.mem_support_iff]
  rw [hNeg]
  change (Finsupp.mapDomain swapAbGroup2 f.coeff).support = f.coeff.support.image swapAbGroup2
  rw [Finsupp.mapDomain_support_of_injective swapAbGroup2_injective]

theorem newtonSpan_zero_foxDetAb_applyAut_autSwap (P : BalancedPresentation 2) :
    newtonSpan 0 (foxDetAb (applyAut autSwap P)) = newtonSpan 1 (foxDetAb P) := by
  classical
  rw [foxDetAb_applyAut_autSwap]
  have hImg :
      (-swapAbRing2 (foxDetAb P)).coeff.support.image (abCoord 0) =
        (foxDetAb P).coeff.support.image (abCoord 1) := by
    rw [support_neg_swapAbRing2, Finset.image_image]
    rfl
  rw [newtonSpan_of_support_image 0 _ hImg, newtonSpan_of_support_image 1 _ rfl]

theorem newtonSpan_one_foxDetAb_applyAut_autSwap (P : BalancedPresentation 2) :
    newtonSpan 1 (foxDetAb (applyAut autSwap P)) = newtonSpan 0 (foxDetAb P) := by
  classical
  rw [foxDetAb_applyAut_autSwap]
  have hImg :
      (-swapAbRing2 (foxDetAb P)).coeff.support.image (abCoord 1) =
        (foxDetAb P).coeff.support.image (abCoord 0) := by
    rw [support_neg_swapAbRing2, Finset.image_image]
    rfl
  rw [newtonSpan_of_support_image 1 _ hImg, newtonSpan_of_support_image 0 _ rfl]

/-- **Universal Chiral Stabilized-Nielsen `autSwap` Separation Criterion**:
For every rank-2 presentation `P` with `newtonSpan 0 (foxDetAb P) ≠ newtonSpan 1 (foxDetAb P)` and
every stabilization count `s : ℕ`, `stabilizeIter s P` and `stabilizeIter s (applyAut autSwap P)`
are inequivalent under all two-sided Nielsen moves. -/
theorem not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne
    {P : BalancedPresentation 2}
    (hNe : newtonSpan 0 (foxDetAb P) ≠ newtonSpan 1 (foxDetAb P)) (s : ℕ) :
    ¬ TwoSidedNielsenEquiv (stabilizeIter s P) (stabilizeIter s (applyAut autSwap P)) := by
  intro hEqv
  have hSpan := newtonSpan_foxDetAb_twoSidedNielsenEquiv (castIter s (0 : Fin 2)) hEqv
  rw [newtonSpan_stabilizeIter, newtonSpan_stabilizeIter,
    newtonSpan_zero_foxDetAb_applyAut_autSwap] at hSpan
  exact hNe hSpan

/-! ### Section 2: Closed-Form Fox Determinant of `twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1` -/

private lemma abHom_genX_nat (k : ℕ) : abHom 2 (genX ^ k) = abPt k 0 := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genX, abPt_mul]; push_cast; rfl

private lemma abHom_genY_nat (k : ℕ) : abHom 2 (genY ^ k) = abPt 0 k := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih => rw [pow_succ, map_mul, ih, abHom_two_genY, abPt_mul]; push_cast; rfl

private lemma abHom_genX_inv_nat (k : ℕ) : abHom 2 ((genX ^ k)⁻¹) = abPt (-(k : ℤ)) 0 := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih =>
    have hInv : (genX ^ (m + 1))⁻¹ = (genX ^ m)⁻¹ * genX⁻¹ := by group
    rw [hInv, map_mul, ih, abHom_two_genX_inv, abPt_mul]
    push_cast
    have ha : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [ha]

private lemma abHom_genY_inv_nat (k : ℕ) : abHom 2 ((genY ^ k)⁻¹) = abPt 0 (-(k : ℤ)) := by
  induction k with
  | zero => simp [abPt_zero_zero]
  | succ m ih =>
    have hInv : (genY ^ (m + 1))⁻¹ = (genY ^ m)⁻¹ * genY⁻¹ := by group
    rw [hInv, map_mul, ih, abHom_two_genY_inv, abPt_mul]
    push_cast
    have hb : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [hb]

private lemma foxDerivAb_genX_nat (k : ℕ) :
    foxDerivAb 0 (genX ^ k) = ∑ i ∈ Finset.range k, MonoidAlgebra.single (abPt i 0) 1 ∧
    foxDerivAb 1 (genX ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, add_zero, abOf_eq_single, abHom_genX_nat,
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genY_nat (k : ℕ) :
    foxDerivAb 0 (genY ^ k) = 0 ∧
    foxDerivAb 1 (genY ^ k) = ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 j) 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2]
    have h0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    have h1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [h0, h1, mul_zero, add_zero, mul_one, abOf_eq_single, abHom_genY_nat,
      Finset.sum_range_succ]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genX_inv_nat (k : ℕ) :
    foxDerivAb 0 ((genX ^ k)⁻¹) =
      - ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt (-((j : ℤ) + 1)) 0) 1 ∧
    foxDerivAb 1 ((genX ^ k)⁻¹) = 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hInv : (genX ^ (m + 1))⁻¹ = (genX ^ m)⁻¹ * genX⁻¹ := by group
    rw [hInv, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2, foxDerivAb_inv, foxDerivAb_inv]
    have h0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    have h1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [h0, h1, mul_one, mul_zero, neg_zero, mul_zero, add_zero,
      abOf_eq_single, abOf_eq_single, abHom_genX_inv_nat, abHom_two_genX_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have ha : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    have hz : (0 : ℤ) + 0 = 0 := rfl
    rw [ha, hz]
    exact ⟨rfl, rfl⟩

private lemma foxDerivAb_genY_inv_nat (k : ℕ) :
    foxDerivAb 0 ((genY ^ k)⁻¹) = 0 ∧
    foxDerivAb 1 ((genY ^ k)⁻¹) =
      - ∑ j ∈ Finset.range k, MonoidAlgebra.single (abPt 0 (-((j : ℤ) + 1))) 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hInv : (genY ^ (m + 1))⁻¹ = (genY ^ m)⁻¹ * genY⁻¹ := by group
    rw [hInv, foxDerivAb_mul, foxDerivAb_mul, ih.1, ih.2, foxDerivAb_inv, foxDerivAb_inv]
    have h0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    have h1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [h0, h1, mul_zero, neg_zero, mul_zero, add_zero, mul_one,
      abOf_eq_single, abOf_eq_single, abHom_genY_inv_nat, abHom_two_genY_inv,
      Finset.sum_range_succ, neg_add, mul_neg, MonoidAlgebra.single_mul_single, abPt_mul]
    have hb : -(m : ℤ) + -1 = -((m : ℤ) + 1) := by omega
    rw [zero_add, hb]
    exact ⟨rfl, rfl⟩

private lemma sum_x_mul_one_sub_x (s y₀ : ℤ) (N : ℕ) :
    (∑ i ∈ Finset.range N, MonoidAlgebra.single (abPt (s + i) y₀) (1 : ℤ)) *
      (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) =
    MonoidAlgebra.single (abPt s y₀) 1 - MonoidAlgebra.single (abPt (s + N) y₀) 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, add_mul, ih, mul_sub,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul]
    have h1 : s + (k : ℤ) + 0 = s + k := by omega
    have h2 : s + (k : ℤ) + 1 = s + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    have hy : y₀ + 0 = y₀ := by omega
    rw [h1, h2, hy]; norm_num

private lemma one_sub_y_mul_sum_y (x₀ t : ℤ) (M : ℕ) :
    (MonoidAlgebra.single (abPt x₀ 0) (1 : ℤ) - MonoidAlgebra.single (abPt x₀ 1) 1) *
      (∑ k ∈ Finset.range M, MonoidAlgebra.single (abPt 0 (t + k)) 1) =
    MonoidAlgebra.single (abPt x₀ t) 1 - MonoidAlgebra.single (abPt x₀ (t + M)) 1 := by
  induction M with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul]
    have hx : x₀ + 0 = x₀ := by omega
    have h1 : 0 + (t + (k : ℤ)) = t + k := by omega
    have h2 : 1 + (t + (k : ℤ)) = t + ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hx, h1, h2]; norm_num

/-- Explicit 5-segment closed form of `foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)`. -/
def tbsDetExpr (a b : ℕ) : AbGroupRing 2 :=
  (∑ j ∈ Finset.range (b + 1), MonoidAlgebra.single (abPt 0 j) 1) +
  (∑ i ∈ Finset.range (a + 3), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1) -
  (∑ j ∈ Finset.range (b + 2), MonoidAlgebra.single (abPt 3 ((j : ℤ) + 1)) 1) -
  (∑ i ∈ Finset.range (a + 2), MonoidAlgebra.single (abPt ((i : ℤ) + 4) 1) 1) -
  MonoidAlgebra.single (abPt 4 2) 1

theorem foxDetAb_twistedBSTower_succ_nat_eq (a b : ℕ) :
    foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1) = tbsDetExpr a b := by
  have hR0 :
      (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1) 0 =
        genX ^ (a + 4) * genY * (genX ^ (a + 1))⁻¹ * genY := by
    dsimp only [twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
    have h1 : (a : ℤ) + 1 + 3 = ((a + 4 : ℕ) : ℤ) := by push_cast; omega
    have h2 : (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, h2, zpow_natCast, zpow_natCast]
  have hR1 :
      (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1) 1 =
        genY ^ (b + 1) * genX * (genY ^ b)⁻¹ * genX := by
    dsimp only [twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h1 : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, zpow_natCast, zpow_natCast]
  have hD00 :
      foxDerivAb 0 (genX ^ (a + 4) * genY * (genX ^ (a + 1))⁻¹ * genY) =
        (∑ i ∈ Finset.range (a + 4), MonoidAlgebra.single (abPt (0 + (i : ℤ)) 0) 1) -
          (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (3 + (i : ℤ)) 1) 1) := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genX_nat (a + 4)).1, (foxDerivAb_genX_inv_nat (a + 1)).1]
    have hy0 : foxDerivAb 0 (genY : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 0 1
    rw [hy0, mul_zero, add_zero, mul_zero, add_zero, mul_neg,
      abOf_mul, abOf_eq_single, abOf_eq_single, abHom_genX_nat, abHom_two_genY,
      MonoidAlgebra.single_mul_single, abPt_mul, mul_one, Finset.mul_sum]
    have hRefl :
        (∑ x ∈ Finset.range (a + 1),
          MonoidAlgebra.single (abPt (((a + 4 : ℕ) : ℤ) + 0) (0 + 1)) (1 : ℤ) *
            MonoidAlgebra.single (abPt (-((x : ℤ) + 1)) 0) 1) =
          ∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (3 + (i : ℤ)) 1) 1 := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiLt : i < a + 1 := Finset.mem_range.mp hi
      rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
      have hx : ((a + 4 : ℕ) : ℤ) + 0 + -(((a + 1 - 1 - i : ℕ) : ℤ) + 1) = 3 + (i : ℤ) := by
        push_cast; omega
      have hy : (0 : ℤ) + 1 + 0 = 1 := rfl
      rw [hx, hy]
    rw [hRefl, sub_eq_add_neg]
    simp only [zero_add]
  have hD01 :
      foxDerivAb 1 (genX ^ (a + 4) * genY * (genX ^ (a + 1))⁻¹ * genY) =
        MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) 1 + MonoidAlgebra.single (abPt 3 1) 1 := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genX_nat (a + 4)).2, (foxDerivAb_genX_inv_nat (a + 1)).2]
    have hy1 : foxDerivAb 1 (genY : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 1 1
    rw [hy1, zero_add, mul_one, mul_zero, add_zero, mul_one,
      abOf_mul, abOf_mul, abOf_eq_single, abOf_eq_single, abOf_eq_single,
      abHom_genX_nat, abHom_two_genY, abHom_genX_inv_nat,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul]
    have ha4 : ((a + 4 : ℕ) : ℤ) = (a : ℤ) + 4 := by push_cast; omega
    have h3 : (a : ℤ) + 4 + 0 + -(((a + 1 : ℕ) : ℤ)) = 3 := by push_cast; omega
    have hy : (0 : ℤ) + 1 + 0 = 1 := rfl
    rw [ha4, h3, hy]; norm_num
  have hD10 :
      foxDerivAb 0 (genY ^ (b + 1) * genX * (genY ^ b)⁻¹ * genX) =
        MonoidAlgebra.single (abPt 0 ((b : ℤ) + 1)) 1 + MonoidAlgebra.single (abPt 1 1) 1 := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genY_nat (b + 1)).1, (foxDerivAb_genY_inv_nat b).1]
    have hx0 : foxDerivAb 0 (genX : FreeGroup (Fin 2)) = 1 := foxDerivAb_of 0 0
    rw [hx0, zero_add, mul_one, mul_zero, add_zero, mul_one,
      abOf_mul, abOf_mul, abOf_eq_single, abOf_eq_single, abOf_eq_single,
      abHom_genY_nat, abHom_two_genX, abHom_genY_inv_nat,
      MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
      abPt_mul, abPt_mul]
    have hb1 : ((b + 1 : ℕ) : ℤ) = (b : ℤ) + 1 := by push_cast; rfl
    have h1 : (b : ℤ) + 1 + 0 + -(b : ℤ) = 1 := by omega
    have hx : (0 : ℤ) + 1 + 0 = 1 := rfl
    rw [hb1, h1, hx]; norm_num
  have hD11 :
      foxDerivAb 1 (genY ^ (b + 1) * genX * (genY ^ b)⁻¹ * genX) =
        MonoidAlgebra.single (abPt 0 0) 1 +
          (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) *
            (∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1) := by
    rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul,
      (foxDerivAb_genY_nat (b + 1)).2, (foxDerivAb_genY_inv_nat b).2]
    have hx1 : foxDerivAb 1 (genX : FreeGroup (Fin 2)) = 0 := foxDerivAb_of 1 0
    rw [hx1, mul_zero, add_zero, mul_zero, add_zero, mul_neg,
      abOf_mul, abOf_eq_single, abOf_eq_single, abHom_genY_nat, abHom_two_genX,
      MonoidAlgebra.single_mul_single, abPt_mul, mul_one, Finset.mul_sum]
    have hFirst :
        (∑ j ∈ Finset.range (b + 1), MonoidAlgebra.single (abPt 0 j) (1 : ℤ)) =
          MonoidAlgebra.single (abPt 0 0) 1 +
            ∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1 := by
      rw [Finset.sum_range_succ', add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ((k + 1 : ℕ) : ℤ) = 1 + (k : ℤ) := by push_cast; omega
      rw [hk]
    have hRefl :
        (∑ x ∈ Finset.range b,
          MonoidAlgebra.single (abPt (0 + 1) (((b + 1 : ℕ) : ℤ) + 0)) (1 : ℤ) *
            MonoidAlgebra.single (abPt 0 (-((x : ℤ) + 1))) 1) =
          MonoidAlgebra.single (abPt 1 0) 1 *
            (∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1) := by
      rw [← Finset.sum_range_reflect, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkLt : k < b := Finset.mem_range.mp hk
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, abPt_mul, abPt_mul]
      have hx : (0 : ℤ) + 1 + 0 = 1 + 0 := rfl
      have hy : ((b + 1 : ℕ) : ℤ) + 0 + -(((b - 1 - k : ℕ) : ℤ) + 1) = 0 + (1 + (k : ℤ)) := by
        push_cast; omega
      rw [hx, hy]
    rw [hFirst, hRefl, sub_mul]
    have hOneMul :
        MonoidAlgebra.single (abPt 0 0) (1 : ℤ) *
          (∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1) =
        ∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1 := by
      rw [abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]
    rw [hOneMul]; abel
  rw [foxDetAb_two, hR0, hR1, hD00, hD01, hD10, hD11]
  let Ty : AbGroupRing 2 := ∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1
  change ((∑ i ∈ Finset.range (a + 4), MonoidAlgebra.single (abPt (0 + (i : ℤ)) 0) 1) -
      (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (3 + (i : ℤ)) 1) 1)) *
      (MonoidAlgebra.single (abPt 0 0) 1 +
        (MonoidAlgebra.single (abPt 0 0) 1 - MonoidAlgebra.single (abPt 1 0) 1) * Ty) -
    (MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) 1 + MonoidAlgebra.single (abPt 3 1) 1) *
      (MonoidAlgebra.single (abPt 0 ((b : ℤ) + 1)) 1 + MonoidAlgebra.single (abPt 1 1) 1) = _
  have hMulOne : ∀ u : AbGroupRing 2, u * MonoidAlgebra.single (abPt 0 0) 1 = u := fun u => by
    rw [abPt_zero_zero, ← MonoidAlgebra.one_def, mul_one]
  rw [mul_add, hMulOne, sub_mul, ← mul_assoc, ← mul_assoc,
    sum_x_mul_one_sub_x 0 0 (a + 4), sum_x_mul_one_sub_x 3 1 (a + 1)]
  have ha4 : (0 : ℤ) + ((a + 4 : ℕ) : ℤ) = (a : ℤ) + 4 := by push_cast; omega
  have ha31 : (3 : ℤ) + ((a + 1 : ℕ) : ℤ) = (a : ℤ) + 4 := by push_cast; omega
  rw [ha4, ha31]
  have hBracket :
      (MonoidAlgebra.single (abPt 0 0) (1 : ℤ) - MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) 1) * Ty -
        (MonoidAlgebra.single (abPt 3 1) 1 - MonoidAlgebra.single (abPt ((a : ℤ) + 4) 1) 1) * Ty =
      Ty - MonoidAlgebra.single (abPt 3 1) 1 * Ty -
        (MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) 1 -
          MonoidAlgebra.single (abPt ((a : ℤ) + 4) 1) 1) * Ty := by
    have hOneL : MonoidAlgebra.single (abPt 0 0) (1 : ℤ) * Ty = Ty := by
      rw [abPt_zero_zero, ← MonoidAlgebra.one_def, one_mul]
    calc
      (MonoidAlgebra.single (abPt 0 0) (1 : ℤ) - MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) 1) * Ty -
          (MonoidAlgebra.single (abPt 3 1) 1 - MonoidAlgebra.single (abPt ((a : ℤ) + 4) 1) 1) * Ty
        = MonoidAlgebra.single (abPt 0 0) (1 : ℤ) * Ty -
            MonoidAlgebra.single (abPt 3 1) 1 * Ty -
            (MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) 1 -
              MonoidAlgebra.single (abPt ((a : ℤ) + 4) 1) 1) * Ty := by ring
      _ = _ := by rw [hOneL]
  rw [hBracket]
  dsimp only [Ty]
  rw [one_sub_y_mul_sum_y ((a : ℤ) + 4) 1 b]
  have hb1 : (1 : ℤ) + (b : ℤ) = (b : ℤ) + 1 := by omega
  rw [hb1]
  have h2x2 :
      (MonoidAlgebra.single (abPt ((a : ℤ) + 4) 0) (1 : ℤ) + MonoidAlgebra.single (abPt 3 1) 1) *
        (MonoidAlgebra.single (abPt 0 ((b : ℤ) + 1)) 1 + MonoidAlgebra.single (abPt 1 1) 1) =
      MonoidAlgebra.single (abPt ((a : ℤ) + 4) ((b : ℤ) + 1)) 1 +
        MonoidAlgebra.single (abPt ((a : ℤ) + 5) 1) 1 +
        MonoidAlgebra.single (abPt 3 ((b : ℤ) + 2)) 1 +
        MonoidAlgebra.single (abPt 4 2) 1 := by
    simp only [add_mul, mul_add, MonoidAlgebra.single_mul_single, abPt_mul]
    have c1 : (a : ℤ) + 4 + 0 = (a : ℤ) + 4 := by omega
    have c2 : (0 : ℤ) + ((b : ℤ) + 1) = (b : ℤ) + 1 := by omega
    have c3 : (a : ℤ) + 4 + 1 = (a : ℤ) + 5 := by omega
    have c4 : (0 : ℤ) + 1 = 1 := rfl
    have c5 : (3 : ℤ) + 0 = 3 := rfl
    have c6 : (1 : ℤ) + ((b : ℤ) + 1) = (b : ℤ) + 2 := by omega
    have c7 : (3 : ℤ) + 1 = 4 := rfl
    have c8 : (1 : ℤ) + 1 = 2 := rfl
    rw [c1, c2, c3, c4, c5, c6, c7, c8]; norm_num; abel
  rw [h2x2]
  -- Group the 5 segments of `tbsDetExpr a b`:
  have hSeg1 :
      MonoidAlgebra.single (abPt 0 0) (1 : ℤ) +
        (∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1) =
      ∑ j ∈ Finset.range (b + 1), MonoidAlgebra.single (abPt 0 j) 1 := by
    rw [Finset.sum_range_succ', add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : 1 + (k : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [hk]
  have hSeg2 :
      (∑ i ∈ Finset.range (a + 4), MonoidAlgebra.single (abPt (0 + (i : ℤ)) 0) (1 : ℤ)) =
        MonoidAlgebra.single (abPt 0 0) 1 +
          ∑ i ∈ Finset.range (a + 3), MonoidAlgebra.single (abPt ((i : ℤ) + 1) 0) 1 := by
    rw [Finset.sum_range_succ', add_comm]
    simp only [zero_add, Nat.cast_zero]
    congr 1
  have hSeg3 :
      MonoidAlgebra.single (abPt 3 1) (1 : ℤ) +
        MonoidAlgebra.single (abPt 3 1) 1 *
          (∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 0 (1 + (k : ℤ))) 1) +
        MonoidAlgebra.single (abPt 3 ((b : ℤ) + 2)) 1 =
      ∑ j ∈ Finset.range (b + 2), MonoidAlgebra.single (abPt 3 ((j : ℤ) + 1)) 1 := by
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ']
    rw [Finset.mul_sum]
    simp only [Nat.cast_zero, zero_add]
    have hMid :
        (∑ x ∈ Finset.range b,
          MonoidAlgebra.single (abPt 3 1) (1 : ℤ) *
            MonoidAlgebra.single (abPt 0 (1 + (x : ℤ))) 1) =
        ∑ k ∈ Finset.range b, MonoidAlgebra.single (abPt 3 (((k + 1 : ℕ) : ℤ) + 1)) 1 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MonoidAlgebra.single_mul_single, abPt_mul, mul_one]
      have hx : (3 : ℤ) + 0 = 3 := rfl
      have hy : (1 : ℤ) + (1 + (k : ℤ)) = ((k + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
      rw [hx, hy]
    have hTop : ((b + 1 : ℕ) : ℤ) + 1 = (b : ℤ) + 2 := by push_cast; omega
    rw [hMid, hTop]; abel
  have hSeg4 :
      (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (3 + (i : ℤ)) 1) (1 : ℤ)) +
        MonoidAlgebra.single (abPt ((a : ℤ) + 4) 1) 1 +
        MonoidAlgebra.single (abPt ((a : ℤ) + 5) 1) 1 =
      MonoidAlgebra.single (abPt 3 1) 1 +
        ∑ i ∈ Finset.range (a + 2), MonoidAlgebra.single (abPt ((i : ℤ) + 4) 1) 1 := by
    rw [Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Nat.cast_zero, add_zero]
    have hMid :
        (∑ k ∈ Finset.range a, MonoidAlgebra.single (abPt (3 + ((k + 1 : ℕ) : ℤ)) 1) (1 : ℤ)) =
        ∑ i ∈ Finset.range a, MonoidAlgebra.single (abPt ((i : ℤ) + 4) 1) 1 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : 3 + ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 4 := by push_cast; omega
      rw [hi]
    have hTop : ((a + 1 : ℕ) : ℤ) + 4 = (a : ℤ) + 5 := by push_cast; omega
    rw [hMid, hTop]; abel
  dsimp only [tbsDetExpr]
  rw [hSeg2, ← hSeg1, ← hSeg3]
  -- Express `∑_{range(a+2)} (i+4, 1)` via `hSeg4`:
  have hSeg4' :
      (∑ i ∈ Finset.range (a + 2), MonoidAlgebra.single (abPt ((i : ℤ) + 4) 1) (1 : ℤ)) =
      (∑ i ∈ Finset.range (a + 1), MonoidAlgebra.single (abPt (3 + (i : ℤ)) 1) 1) +
        MonoidAlgebra.single (abPt ((a : ℤ) + 4) 1) 1 +
        MonoidAlgebra.single (abPt ((a : ℤ) + 5) 1) 1 -
        MonoidAlgebra.single (abPt 3 1) 1 := by
    rw [hSeg4]; abel
  rw [hSeg4']
  abel

end
end TruthMines.AndrewsCurtisConjecture
