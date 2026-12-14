import TruthMines.AndrewsCurtisConjecture.FoxTwistedBSTowerFormula

/-!
# Parametric Fox-Jacobian Law, Chiral Stabilized-Nielsen Separation, and `AC3` Product Bounds on `T(a, b; 3, 1)`

Evaluates the exact support, `L¹` norm (`2a + 2b + 9`), and coordinate Newton-polygon spans
`(a + 5, b + 2)` of `tbsDetExpr a b = foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)` across
all `a b : ℕ`, deriving two-parameter stabilized two-sided Nielsen `autSwap` separation, rank-2
`peak × AC3-count` product lower bounds, the `b = 0` `ACTrivial` unwinding contrast, and the
`13 → 9` reflection-conjugate Fox drop on `X2 = T(1, 2; 3, 1)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 3: Disjoint-Support `L¹` Norm `2a + 2b + 9` and Newton Spans `(a + 5, b + 2)` -/

private lemma coeff_sum_single_ones (S : Finset (AbGroup 2)) (x : AbGroup 2) :
    (∑ m ∈ S, MonoidAlgebra.single m (1 : ℤ)).coeff x = if x ∈ S then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert m s hm ih =>
    rw [Finset.sum_insert hm]
    change (MonoidAlgebra.single m (1 : ℤ)).coeff x + (∑ k ∈ s, MonoidAlgebra.single k (1 : ℤ)).coeff x = _
    rw [ih, MonoidAlgebra.coeff_single]
    by_cases hxm : x = m
    · subst hxm; simp [hm]
    · simp [hxm]

private lemma support_and_l1Norm_of_disjoint_pm_ones {P_set N_set : Finset (AbGroup 2)}
    (hDisj : Disjoint P_set N_set) :
    let f : AbGroupRing 2 :=
      (∑ m ∈ P_set, MonoidAlgebra.single m (1 : ℤ)) -
        (∑ m ∈ N_set, MonoidAlgebra.single m (1 : ℤ))
    f.coeff.support = P_set ∪ N_set ∧ l1Norm f = P_set.card + N_set.card := by
  classical
  intro f
  have hCoeff : ∀ x : AbGroup 2,
      f.coeff x = if x ∈ P_set then 1 else if x ∈ N_set then -1 else 0 := by
    intro x
    change (∑ m ∈ P_set, MonoidAlgebra.single m (1 : ℤ)).coeff x -
      (∑ m ∈ N_set, MonoidAlgebra.single m (1 : ℤ)).coeff x = _
    rw [coeff_sum_single_ones, coeff_sum_single_ones]
    by_cases hxP : x ∈ P_set
    · have hxN : x ∉ N_set := Finset.disjoint_left.mp hDisj hxP
      simp [hxP, hxN]
    · by_cases hxN : x ∈ N_set <;> simp [hxP, hxN]
  have hSupp : f.coeff.support = P_set ∪ N_set := by
    ext x
    rw [Finsupp.mem_support_iff, hCoeff x, Finset.mem_union]
    by_cases hxP : x ∈ P_set
    · simp [hxP]
    · by_cases hxN : x ∈ N_set <;> simp [hxP, hxN]
  refine ⟨hSupp, ?_⟩
  unfold l1Norm
  rw [hSupp]
  have hAllOne : ∀ x ∈ P_set ∪ N_set, (f.coeff x).natAbs = 1 := by
    intro x hx
    rw [hCoeff x]
    rcases Finset.mem_union.mp hx with hxP | hxN
    · simp [hxP]
    · by_cases hxP : x ∈ P_set <;> simp [hxP, hxN]
  rw [Finset.sum_congr rfl hAllOne, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_union_of_disjoint hDisj]

private def tbsF1 : ℕ → AbGroup 2 := fun j => abPt 0 j
private def tbsF2 : ℕ → AbGroup 2 := fun i => abPt ((i : ℤ) + 1) 0
private def tbsF3 : ℕ → AbGroup 2 := fun j => abPt 3 ((j : ℤ) + 1)
private def tbsF4 : ℕ → AbGroup 2 := fun i => abPt ((i : ℤ) + 4) 1

private lemma tbsF1_inj : Function.Injective tbsF1 :=
  fun _ _ h => Int.ofNat.inj (abPt_inj h).2

private lemma tbsF2_inj : Function.Injective tbsF2 :=
  fun _ _ h => by have := (abPt_inj h).1; omega

private lemma tbsF3_inj : Function.Injective tbsF3 :=
  fun _ _ h => by have := (abPt_inj h).2; omega

private lemma tbsF4_inj : Function.Injective tbsF4 :=
  fun _ _ h => by have := (abPt_inj h).1; omega

private def tbsS1 (b : ℕ) : Finset (AbGroup 2) := (Finset.range (b + 1)).image tbsF1
private def tbsS2 (a : ℕ) : Finset (AbGroup 2) := (Finset.range (a + 3)).image tbsF2
private def tbsS3 (b : ℕ) : Finset (AbGroup 2) := (Finset.range (b + 2)).image tbsF3
private def tbsS4 (a : ℕ) : Finset (AbGroup 2) := (Finset.range (a + 2)).image tbsF4
private def tbsS5 : Finset (AbGroup 2) := {abPt 4 2}

private lemma tbsDetExpr_eq_disjoint_pm (a b : ℕ) :
    Disjoint (tbsS1 b ∪ tbsS2 a) (tbsS3 b ∪ (tbsS4 a ∪ tbsS5)) ∧
    (tbsS1 b ∪ tbsS2 a).card = b + 1 + (a + 3) ∧
    (tbsS3 b ∪ (tbsS4 a ∪ tbsS5)).card = b + 2 + (a + 2 + 1) ∧
    tbsDetExpr a b =
      (∑ m ∈ tbsS1 b ∪ tbsS2 a, MonoidAlgebra.single m (1 : ℤ)) -
        (∑ m ∈ tbsS3 b ∪ (tbsS4 a ∪ tbsS5), MonoidAlgebra.single m (1 : ℤ)) := by
  classical
  have hD12 : Disjoint (tbsS1 b) (tbsS2 a) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [tbsS1, tbsS2, tbsF1, tbsF2, Finset.mem_image] at hm1 hm2
    rcases hm1 with ⟨j, _, rfl⟩
    rcases hm2 with ⟨i, _, hEq⟩
    have := (abPt_inj hEq).1; omega
  have hD45 : Disjoint (tbsS4 a) tbsS5 := by
    rw [Finset.disjoint_left]
    intro m hm4 hm5
    simp only [tbsS4, tbsS5, tbsF4, Finset.mem_image, Finset.mem_singleton] at hm4 hm5
    rcases hm4 with ⟨i, _, rfl⟩
    have := (abPt_inj hm5).2; omega
  have hD3_45 : Disjoint (tbsS3 b) (tbsS4 a ∪ tbsS5) := by
    rw [Finset.disjoint_left]
    intro m hm3 hm45
    simp only [tbsS3, tbsS4, tbsS5, tbsF3, tbsF4, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton] at hm3 hm45
    rcases hm3 with ⟨j, _, rfl⟩
    rcases hm45 with ⟨i, _, hEq⟩ | hEq
    · have := (abPt_inj hEq).1; omega
    · have := (abPt_inj hEq).1; omega
  have hDPN : Disjoint (tbsS1 b ∪ tbsS2 a) (tbsS3 b ∪ (tbsS4 a ∪ tbsS5)) := by
    rw [Finset.disjoint_left]
    intro m hmP hmN
    have hP0 : abCoord 0 m = 0 ∨ abCoord 1 m = 0 := by
      simp only [tbsS1, tbsS2, tbsF1, tbsF2, Finset.mem_union, Finset.mem_image] at hmP
      rcases hmP with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hN1 : 3 ≤ abCoord 0 m ∧ 1 ≤ abCoord 1 m := by
      simp only [tbsS3, tbsS4, tbsS5, tbsF3, tbsF4, Finset.mem_union, Finset.mem_image,
        Finset.mem_singleton] at hmN
      rcases hmN with ⟨j, _, rfl⟩ | ⟨i, _, rfl⟩ | rfl
      · simp
      · simp; omega
      · simp
    omega
  refine ⟨hDPN, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hD12]
    dsimp only [tbsS1, tbsS2]
    rw [Finset.card_image_of_injective _ tbsF1_inj,
      Finset.card_image_of_injective _ tbsF2_inj]
    simp
  · rw [Finset.card_union_of_disjoint hD3_45, Finset.card_union_of_disjoint hD45]
    dsimp only [tbsS3, tbsS4, tbsS5]
    rw [Finset.card_image_of_injective _ tbsF3_inj,
      Finset.card_image_of_injective _ tbsF4_inj]
    simp
  · rw [Finset.sum_union hD12, Finset.sum_union hD3_45, Finset.sum_union hD45]
    dsimp only [tbsS1, tbsS2, tbsS3, tbsS4, tbsS5]
    rw [Finset.sum_image fun _ _ _ _ h => tbsF1_inj h,
      Finset.sum_image fun _ _ _ _ h => tbsF2_inj h,
      Finset.sum_image fun _ _ _ _ h => tbsF3_inj h,
      Finset.sum_image fun _ _ _ _ h => tbsF4_inj h,
      Finset.sum_singleton]
    dsimp only [tbsF1, tbsF2, tbsF3, tbsF4, tbsDetExpr]
    abel

/-- **Exact Two-Parameter Fox Determinant `L¹` Norm on `T(a + 1, b; 3, 1)`**:
For all natural numbers `a b : ℕ`,
`l1Norm (foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)) = 2 * a + 2 * b + 9`. -/
theorem l1Norm_foxDetAb_twistedBSTower_succ_nat (a b : ℕ) :
    l1Norm (foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)) = 2 * a + 2 * b + 9 := by
  rw [foxDetAb_twistedBSTower_succ_nat_eq]
  rcases tbsDetExpr_eq_disjoint_pm a b with ⟨hDisj, hCardP, hCardN, hEq⟩
  rw [hEq, (support_and_l1Norm_of_disjoint_pm_ones hDisj).2, hCardP, hCardN]
  omega

/-- **Exact Coordinate Newton-Polygon Spans `(a + 5, b + 2)` on `T(a + 1, b; 3, 1)`**:
For all `a b : ℕ`, `newtonSpan 0 = a + 5` and `newtonSpan 1 = b + 2`. -/
theorem newtonSpan_foxDetAb_twistedBSTower_succ_nat (a b : ℕ) :
    newtonSpan 0 (foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)) = a + 5 ∧
    newtonSpan 1 (foxDetAb (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1)) = b + 2 := by
  classical
  rw [foxDetAb_twistedBSTower_succ_nat_eq]
  rcases tbsDetExpr_eq_disjoint_pm a b with ⟨hDisj, _, _, hEq⟩
  let U : Finset (AbGroup 2) := (tbsS1 b ∪ tbsS2 a) ∪ (tbsS3 b ∪ (tbsS4 a ∪ tbsS5))
  have hSupp : (tbsDetExpr a b).coeff.support = U := by
    rw [hEq]; exact (support_and_l1Norm_of_disjoint_pm_ones hDisj).1
  have hMem00 : abPt 0 0 ∈ U := by
    refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    simp only [tbsS1, tbsF1, Finset.mem_image, Finset.mem_range]
    exact ⟨0, Nat.zero_lt_succ b, rfl⟩
  have hMemMaxX : abPt ((a : ℤ) + 5) 1 ∈ U := by
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
    simp only [tbsS4, tbsF4, Finset.mem_image, Finset.mem_range]
    refine ⟨a + 1, by omega, ?_⟩
    have h1 : ((a + 1 : ℕ) : ℤ) + 4 = (a : ℤ) + 5 := by push_cast; omega
    rw [h1]
  have hMemMaxY : abPt 3 ((b : ℤ) + 2) ∈ U := by
    refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
    simp only [tbsS3, tbsF3, Finset.mem_image, Finset.mem_range]
    refine ⟨b + 1, by omega, ?_⟩
    have h1 : ((b + 1 : ℕ) : ℤ) + 1 = (b : ℤ) + 2 := by push_cast; omega
    rw [h1]
  have hBounds : ∀ m ∈ U,
      0 ≤ abCoord 0 m ∧ abCoord 0 m ≤ (a : ℤ) + 5 ∧
      0 ≤ abCoord 1 m ∧ abCoord 1 m ≤ (b : ℤ) + 2 := by
    intro m hm
    simp only [U, tbsS1, tbsS2, tbsS3, tbsS4, tbsS5, tbsF1, tbsF2, tbsF3, tbsF4,
      Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton] at hm
    rcases hm with (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩) | (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩ | rfl)
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
    · simp; omega
  constructor
  · let SX : Finset ℤ := U.image (abCoord 0)
    have hImgX : (tbsDetExpr a b).coeff.support.image (abCoord 0) = SX := by rw [hSupp]
    rw [newtonSpan_of_support_image 0 _ hImgX]
    have hNonX : SX.Nonempty := ⟨0, Finset.mem_image.mpr ⟨abPt 0 0, hMem00, rfl⟩⟩
    rw [dite_eq_left hNonX]
    have hMaxX : SX.max' hNonX = (a : ℤ) + 5 := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun z hz => ?_
        rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        exact (hBounds m hm).2.1
      · exact Finset.le_max' SX ((a : ℤ) + 5)
          (Finset.mem_image.mpr ⟨abPt ((a : ℤ) + 5) 1, hMemMaxX, rfl⟩)
    have hMinX : SX.min' hNonX = 0 := by
      apply le_antisymm
      · exact Finset.min'_le SX 0 (Finset.mem_image.mpr ⟨abPt 0 0, hMem00, rfl⟩)
      · refine Finset.le_min' _ _ _ fun z hz => ?_
        rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        exact (hBounds m hm).1
    rw [hMaxX, hMinX]; omega
  · let SY : Finset ℤ := U.image (abCoord 1)
    have hImgY : (tbsDetExpr a b).coeff.support.image (abCoord 1) = SY := by rw [hSupp]
    rw [newtonSpan_of_support_image 1 _ hImgY]
    have hNonY : SY.Nonempty := ⟨0, Finset.mem_image.mpr ⟨abPt 0 0, hMem00, rfl⟩⟩
    rw [dite_eq_left hNonY]
    have hMaxY : SY.max' hNonY = (b : ℤ) + 2 := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun z hz => ?_
        rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        exact (hBounds m hm).2.2.2
      · exact Finset.le_max' SY ((b : ℤ) + 2)
          (Finset.mem_image.mpr ⟨abPt 3 ((b : ℤ) + 2), hMemMaxY, rfl⟩)
    have hMinY : SY.min' hNonY = 0 := by
      apply le_antisymm
      · exact Finset.min'_le SY 0 (Finset.mem_image.mpr ⟨abPt 0 0, hMem00, rfl⟩)
      · refine Finset.le_min' _ _ _ fun z hz => ?_
        rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
        exact (hBounds m hm).2.2.1
    rw [hMaxY, hMinY]; omega

/-! ### Section 4: Positive-Quadrant `T(a + 1, b + 1; 3, 1)` & `b = 0` Unwinding Theorems -/

/-- Exact `L¹` norm `= 2a + 2b + 11` and Newton spans `(a + 5, b + 3)` vs. `(b + 3, a + 5)` across
the positive unimodular quadrant `T(a + 1, b + 1; 3, 1)` (`X2` at `(0, 1)`, `T(2, 1; 3, 1)` at `(1, 0)`). -/
theorem fox_invariants_twistedBSTower_pos (a b : ℕ) :
    l1Norm (foxDetAb (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1)) = 2 * a + 2 * b + 11 ∧
    newtonSpan 0 (foxDetAb (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1)) = a + 5 ∧
    newtonSpan 1 (foxDetAb (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1)) = b + 3 ∧
    newtonSpan 0 (foxDetAb (applyAut autSwap
      (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1))) = b + 3 ∧
    newtonSpan 1 (foxDetAb (applyAut autSwap
      (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1))) = a + 5 := by
  have hb : (b : ℤ) + 1 = ((b + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hb]
  have hL1 := l1Norm_foxDetAb_twistedBSTower_succ_nat a (b + 1)
  rcases newtonSpan_foxDetAb_twistedBSTower_succ_nat a (b + 1) with ⟨hS0, hS1⟩
  refine ⟨by omega, hS0, by omega, ?_, ?_⟩
  · rw [newtonSpan_zero_foxDetAb_applyAut_autSwap]; omega
  · rw [newtonSpan_one_foxDetAb_applyAut_autSwap, hS0]

/-- **Stabilized Two-Sided Nielsen Non-Trivializability Across `T(a + 1, b; 3, 1)`**:
For all `a b s : ℕ` and `φ ∈ Aut(F_{2 + s})`, `stabilizeIter s (twistedBSTower (a + 1) b 3 1)` is
not two-sided Nielsen-equivalent to `applyAut φ (trivialPresentation (2 + s))`. -/
theorem not_twoSidedNielsenEquiv_stabilizeIter_twistedBSTower_succ_nat (a b s : ℕ)
    (φ : MulAut (FreeGroup (Fin (2 + s)))) :
    ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (twistedBSTower ((a : ℤ) + 1) (b : ℤ) 3 1))
        (applyAut φ (trivialPresentation (2 + s))) := by
  refine not_twoSidedNielsenEquiv_stabilizeIter_applyAut_trivialPresentation ?_ s φ
  rw [l1Norm_foxDetAb_twistedBSTower_succ_nat]
  omega

/-- **Chiral Stabilized Two-Sided Nielsen `autSwap` Separation Across `T(a + 1, b + 1; 3, 1)`**:
Whenever `a + 2 ≠ b` (covering `X2 = T(1, 2; 3, 1)` at `(0, 1)`, `T(2, 1; 3, 1)` at `(1, 0)`, and
every diagonal presentation `T(m + 1, m + 1; 3, 1)` at `a = b = m`), `T(a + 1, b + 1; 3, 1)` and
`applyAut autSwap (T(a + 1, b + 1; 3, 1))` remain strictly separated under all two-sided Nielsen
moves after arbitrary `s`-fold stabilization (`∀ s : ℕ`). -/
theorem not_twoSidedNielsenEquiv_stabilizeIter_autSwap_twistedBSTower_pos {a b : ℕ}
    (hNe : a + 2 ≠ b) (s : ℕ) :
    ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1))
        (stabilizeIter s (applyAut autSwap
          (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1))) := by
  rcases fox_invariants_twistedBSTower_pos a b with ⟨_, hS0, hS1, _, _⟩
  refine not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne ?_ s
  rw [hS0, hS1]; omega

/-- **Two-Parameter `AC3` Work & `Peak × AC3-Count` Product Lower Bounds on `T(a + 1, b + 1; 3, 1)`**:
Every rank-2 `ACPath` from `T(a + 1, b + 1; 3, 1)` to `applyAut φ (trivialPresentation 2)`
(`∀ φ ∈ Aut(F₂)`) satisfies `a + b + 5 ≤ ac3FoxWork path` and
`a + b + 5 ≤ maxPassiveRelLen path * numAC3Steps path` (`≥ 6` at `X2` and `T(2, 1; 3, 1)`). -/
theorem peak_mul_ac3Steps_ge_twistedBSTower_pos (a b : ℕ)
    (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (twistedBSTower ((a : ℤ) + 1) ((b : ℤ) + 1) 3 1)
      (applyAut φ (trivialPresentation 2))) :
    a + b + 5 ≤ ac3FoxWork path ∧
    a + b + 5 ≤ maxPassiveRelLen path * numAC3Steps path ∧
    a + b + 5 ≤ maxPathTotalLen path * numAC3Steps path ∧
    1 ≤ numAC3Steps path := by
  have hL1 := (fox_invariants_twistedBSTower_pos a b).1
  have hW := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  have hP := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  have hT := l1Norm_foxDetAb_le_one_add_two_mul_maxPathTotalLen_mul_numAC3Steps φ path
  rw [hL1] at hW hP hT
  refine ⟨by omega, by omega, by omega, ?_⟩
  by_contra hz
  have h0 : numAC3Steps path = 0 := by omega
  rw [h0, Nat.mul_zero] at hP; omega

/-- **`AC3` Unwinding Contrast on the Rank-2 `ACTrivial` Slice `T(a + 1, 0; 3, 1)`**:
Every `T(a + 1, 0; 3, 1)` (`∀ a : ℕ`) is **explicitly `ACTrivial` in rank 2**, yet has linearly
diverging Fox-Jacobian norm `2a + 9`, is never trivializable and always chirally separated from its
`autSwap` image (`(a + 5, 2)` vs. `(2, a + 5)`) under `s`-stabilized two-sided Nielsen moves, and
forces every rank-2 trivialization path to expend `peak × AC3-count ≥ a + 4`. -/
theorem twistedBSTower_zero_right_acTrivial_yet_unbounded_ac3_work (a : ℕ) :
    ACTrivial (twistedBSTower ((a : ℤ) + 1) 0 3 1) ∧
    l1Norm (foxDetAb (twistedBSTower ((a : ℤ) + 1) 0 3 1)) = 2 * a + 9 ∧
    (∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))),
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (twistedBSTower ((a : ℤ) + 1) 0 3 1))
          (applyAut φ (trivialPresentation (2 + s)))) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv
          (stabilizeIter s (twistedBSTower ((a : ℤ) + 1) 0 3 1))
          (stabilizeIter s (applyAut autSwap (twistedBSTower ((a : ℤ) + 1) 0 3 1)))) ∧
    (∀ (φ : MulAut (FreeGroup (Fin 2)))
       (path : ACPath (twistedBSTower ((a : ℤ) + 1) 0 3 1) (applyAut φ (trivialPresentation 2))),
      a + 4 ≤ maxPassiveRelLen path * numAC3Steps path) := by
  have hZ : ((0 : ℕ) : ℤ) = 0 := rfl
  refine ⟨acTrivial_twistedBSTower_zero_right ((a : ℤ) + 1), ?_, ?_, ?_, ?_⟩
  · simpa [hZ] using l1Norm_foxDetAb_twistedBSTower_succ_nat a 0
  · intro s φ
    simpa [hZ] using not_twoSidedNielsenEquiv_stabilizeIter_twistedBSTower_succ_nat a 0 s φ
  · intro s
    rcases newtonSpan_foxDetAb_twistedBSTower_succ_nat a 0 with ⟨hS0, hS1⟩
    rw [hZ] at hS0 hS1
    refine not_twoSidedNielsenEquiv_stabilizeIter_autSwap_of_newtonSpan_ne ?_ s
    rw [hS0, hS1]; omega
  · intro φ path
    have hP := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
    have hL1 := l1Norm_foxDetAb_twistedBSTower_succ_nat a 0
    rw [hZ] at hL1
    rw [hL1] at hP
    omega

/-! ### Section 5: Reflection-Conjugate `L¹` Drop (`13 → 9`) Preserving Chiral `(5, 4)` Span on `X2` -/

private def x2ReflLeftW0 : WordTwo := [letXi, letY, letX, letX, letX, letX, letY]
private def x2ReflLeftW1 : WordTwo := [letY, letY, letY, letX, letYi, letYi, letX]

private lemma eval_x2ReflLeftW0 : evalWord x2ReflLeftW0 = (twistedBSTower (-4) 2 3 1) 0 := by
  change (genX⁻¹ * (genY * (genX * (genX * (genX * (genX * (genY * 1))))))) = _
  dsimp only [twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
  have h1 : (-4 : ℤ) + 3 = -1 := rfl
  have h2 : (genX ^ (-4 : ℤ))⁻¹ = genX ^ (4 : ℕ) := by group
  rw [h1, zpow_neg_one, h2]; simp [pow_succ, mul_assoc]

private lemma eval_x2ReflLeftW1 : evalWord x2ReflLeftW1 = (twistedBSTower (-4) 2 3 1) 1 := by
  change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc]

/-- **`AC3` Reflection-Conjugate `L¹` Drop (`13 → 9`) on `X2 = T(1, 2; 3, 1)`**:
The left parameter reflection `T(-4, 2; 3, 1)` is `ACEquiv` to `X2 = T(1, 2; 3, 1)` via slot-0
cyclic `AC3` conjugation (`acEquiv_twistedBSTower_reflect_left`), dropping `l1Norm (foxDetAb)` from
`13` to `9` (so `X2` and `T(-4, 2; 3, 1)` are separated under `s`-stabilized `TwoSidedNielsenEquiv`
for all `s : ℕ`), while preserving the chiral `(5, 4)` Newton-polygon span (`≠ (4, 5)` on
`autSwap X2`) and still forcing `peak × AC3-count ≥ 4` from `T(-4, 2; 3, 1)` to any basis. -/
theorem chiral_reflection_fox_drop_length14CensusX2 :
    ACEquiv (twistedBSTower (-4) 2 3 1) length14CensusX2 ∧
    l1Norm (foxDetAb (twistedBSTower (-4) 2 3 1)) = 9 ∧
    newtonSpan 0 (foxDetAb (twistedBSTower (-4) 2 3 1)) = 5 ∧
    newtonSpan 1 (foxDetAb (twistedBSTower (-4) 2 3 1)) = 4 ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s (twistedBSTower (-4) 2 3 1))
          (stabilizeIter s length14CensusX2)) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s (twistedBSTower (-4) 2 3 1))
          (stabilizeIter s (applyAut autSwap length14CensusX2))) ∧
    (∀ (φ : MulAut (FreeGroup (Fin 2)))
       (path : ACPath (twistedBSTower (-4) 2 3 1) (applyAut φ (trivialPresentation 2))),
      4 ≤ maxPassiveRelLen path * numAC3Steps path) := by
  have hL1 : l1Norm (foxDetAb (twistedBSTower (-4) 2 3 1)) = 9 := by
    rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2ReflLeftW0 eval_x2ReflLeftW1,
      l1Norm_toAb2_of_isCanonical (by decide)]
    decide
  have hS0 : newtonSpan 0 (foxDetAb (twistedBSTower (-4) 2 3 1)) = 5 := by
    rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2ReflLeftW0 eval_x2ReflLeftW1]
    exact (newtonSpan_zero_toAb2_of_isCanonical (by decide)).trans (by decide)
  have hS1 : newtonSpan 1 (foxDetAb (twistedBSTower (-4) 2 3 1)) = 4 := by
    rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2ReflLeftW0 eval_x2ReflLeftW1]
    exact (newtonSpan_one_toAb2_of_isCanonical (by decide)).trans (by decide)
  refine ⟨?_, hL1, hS0, hS1, ?_, ?_, ?_⟩
  · simpa [length14CensusX2] using acEquiv_twistedBSTower_reflect_left 1 2 3 1
  · intro s hEqv
    have hN := l1Norm_foxDetAb_twoSidedNielsenEquiv hEqv
    rw [l1Norm_foxDetAb_stabilizeIter, l1Norm_foxDetAb_stabilizeIter,
      hL1, l1Norm_foxDetAb_length14CensusX2] at hN
    omega
  · intro s hEqv
    have hSp := newtonSpan_foxDetAb_twoSidedNielsenEquiv (castIter s (0 : Fin 2)) hEqv
    rw [newtonSpan_stabilizeIter, newtonSpan_stabilizeIter,
      hS0, newtonSpan_foxDetAb_length14CensusX2_autSwap.1] at hSp
    omega
  · intro φ path
    have hP := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
    rw [hL1] at hP; omega

end
end TruthMines.AndrewsCurtisConjecture
