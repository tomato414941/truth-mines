import TruthMines.AndrewsCurtisConjecture.FoxLaurentEvaluatorTwo

/-!
# Chiral Fox-Newton Separation on `X2 = T(1, 2; 3, 1)` and Rank-2 `AC3` Work Bounds on the Length-14 Frontier

Applies `FoxLaurentEvaluatorTwo` to establish:

1. **Exact Fox Determinant `L¹` Norms and Newton-Polygon Spans on `X2` and Length-14 Frontier**:
   - `l1Norm_foxDetAb_length14CensusX2`: `l1Norm (foxDetAb X2) = 13`, with Newton-polygon span
     `(5, 4)` on `{X2, autInvertX X2}` vs. `(4, 5)` on `{autSwap X2, (autInvertX * autSwap) X2}`.
   - `l1Norm_foxDetAb_length14_frontier`: `l1Norm = 7` on `14_1 = millerSchuppP2 2`, `l1Norm = 9`
     on `14_2 = solitarBurnsMacedonska 2 2`, and `l1Norm = 13` on `X1 = length14CensusX1`.
2. **Stabilized Chiral Two-Sided Nielsen Separation vs. 1-Stabilized `AC3` Collapse on `X2`
   (`chiral_stabilized_nielsen_separation_vs_ac3_collapse_length14CensusX2`)**:
   For **every** stabilization count `s : ℕ`, `stabilizeIter s X2` is strictly separated under all
   two-sided Nielsen moves (`TwoSidedNielsenEquiv`) from `stabilizeIter s (applyAut autSwap X2)`,
   `stabilizeIter s (applyAut (autInvertX * autSwap) X2)`, and every basis
   `applyAut φ (trivialPresentation (2 + s))`, whereas allowing `AC3` conjugations collapses `X2`
   and `applyAut ψ X2` (`∀ ψ ∈ Aut(F₂)`) after a single stabilization (`s = 1`).
3. **Rank-2 `AC3` Conjugation-Work Lower Bounds (`ac3FoxWork_ge_six_length14CensusX2`,
   `ac3FoxWork_length14_frontier`)**:
   Every rank-2 `ACPath` to `applyAut φ (trivialPresentation 2)` (`∀ φ ∈ Aut(F₂)`) must expend
   passive-relator `AC3` Fox-derivative work `≥ 6` on `X2` and `X1`, `≥ 4` on `14_2`, and `≥ 3` on `14_1`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

private abbrev lx : LetterTwo := letX
private abbrev lX : LetterTwo := letXi
private abbrev ly : LetterTwo := letY
private abbrev lY : LetterTwo := letYi

private def x2W0 : WordTwo := [lx,lx,lx,lx,ly,lX,ly]
private def x2W1 : WordTwo := [ly,ly,ly,lx,lY,lY,lx]
private def x2InvXW0 : WordTwo := [lX,lX,lX,lX,ly,lx,ly]
private def x2InvXW1 : WordTwo := [ly,ly,ly,lX,lY,lY,lX]
private def x2SwapW0 : WordTwo := [ly,ly,ly,ly,lx,lY,lx]
private def x2SwapW1 : WordTwo := [lx,lx,lx,ly,lX,lX,ly]
private def x2InvXSwapW0 : WordTwo := [ly,ly,ly,ly,lX,lY,lX]
private def x2InvXSwapW1 : WordTwo := [lX,lX,lX,ly,lx,lx,ly]
private def p2TwoW0 : WordTwo := [lX,ly,ly,lx,lY,lY,lY]
private def p2TwoW1 : WordTwo := [lX,lX,lX,lY,lx,lx,lY]
private def sbm22W0 : WordTwo := [lX,ly,ly,lx,lY,lY,lY]
private def sbm22W1 : WordTwo := [lY,lx,lx,ly,lX,lX,lX]
private def x1W0 : WordTwo := [lx,lx,lx,lx,ly,ly,ly]
private def x1W1 : WordTwo := [lx,ly,lx,ly,ly,lx,lY]

private lemma eval_x2W0 : evalWord x2W0 = length14CensusX2 0 := by
  change (genX * (genX * (genX * (genX * (genY * (genX⁻¹ * (genY * 1))))))) = length14CensusX2 0
  dsimp only [length14CensusX2, twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc]

private lemma eval_x2W1 : evalWord x2W1 = length14CensusX2 1 := by
  change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = length14CensusX2 1
  dsimp only [length14CensusX2, twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc]

private lemma eval_x2InvXW0 : evalWord x2InvXW0 = (applyAut autInvertX length14CensusX2) 0 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
    Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma eval_x2InvXW1 : evalWord x2InvXW1 = (applyAut autInvertX length14CensusX2) 1 := by
  change (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma eval_x2SwapW0 : evalWord x2SwapW0 = (applyAut autSwap length14CensusX2) 0 := by
  change (genY * (genY * (genY * (genY * (genX * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
    Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma eval_x2SwapW1 : evalWord x2SwapW1 = (applyAut autSwap length14CensusX2) 1 := by
  change (genX * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma eval_x2InvXSwapW0 :
    evalWord x2InvXSwapW0 = (applyAut (autInvertX * autSwap) length14CensusX2) 0 := by
  change (genY * (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower,
    twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

private lemma eval_x2InvXSwapW1 :
    evalWord x2InvXSwapW1 = (applyAut (autInvertX * autSwap) length14CensusX2) 1 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genX * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower,
    twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

private lemma eval_p2TwoW0 : evalWord p2TwoW0 = (millerSchuppP2 2) 0 := by
  change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
  dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc]

private lemma eval_p2TwoW1 : evalWord p2TwoW1 = (millerSchuppP2 2) 1 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genY⁻¹ * 1))))))) = _
  dsimp only [millerSchuppP2, millerSchupp, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma eval_sbm22W0 : evalWord sbm22W0 = (solitarBurnsMacedonska 2 2) 0 := by
  change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
  dsimp only [solitarBurnsMacedonska, baumslagSolitarRelator, Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc]

private lemma eval_sbm22W1 : evalWord sbm22W1 = (solitarBurnsMacedonska 2 2) 1 := by
  change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [solitarBurnsMacedonska, baumslagSolitarRelatorY, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc]

private lemma eval_x1W0 : evalWord x1W0 = length14CensusX1 0 := by
  change (genX * (genX * (genX * (genX * (genY * (genY * (genY * 1))))))) = _
  dsimp only [length14CensusX1, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma eval_x1W1 : evalWord x1W1 = length14CensusX1 1 := by
  change (genX * (genY * (genX * (genY * (genY * (genX * (genY⁻¹ * 1))))))) = _
  dsimp only [length14CensusX1, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

theorem l1Norm_foxDetAb_length14CensusX2 :
    l1Norm (foxDetAb length14CensusX2) = 13 := by
  rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2W0 eval_x2W1,
    l1Norm_toAb2_of_isCanonical (by decide)]
  decide

theorem l1Norm_foxDetAb_length14CensusX2_cosets :
    l1Norm (foxDetAb (applyAut autInvertX length14CensusX2)) = 13 ∧
    l1Norm (foxDetAb (applyAut autSwap length14CensusX2)) = 13 ∧
    l1Norm (foxDetAb (applyAut (autInvertX * autSwap) length14CensusX2)) = 13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2InvXW0 eval_x2InvXW1,
      l1Norm_toAb2_of_isCanonical (by decide)]; decide
  · rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2SwapW0 eval_x2SwapW1,
      l1Norm_toAb2_of_isCanonical (by decide)]; decide
  · rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2InvXSwapW0 eval_x2InvXSwapW1,
      l1Norm_toAb2_of_isCanonical (by decide)]; decide

theorem l1Norm_foxDetAb_length14_frontier :
    l1Norm (foxDetAb (millerSchuppP2 2)) = 7 ∧
    l1Norm (foxDetAb (solitarBurnsMacedonska 2 2)) = 9 ∧
    l1Norm (foxDetAb length14CensusX1) = 13 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_p2TwoW0 eval_p2TwoW1,
      l1Norm_toAb2_of_isCanonical (by decide)]; decide
  · rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_sbm22W0 eval_sbm22W1,
      l1Norm_toAb2_of_isCanonical (by decide)]; decide
  · rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x1W0 eval_x1W1,
      l1Norm_toAb2_of_isCanonical (by decide)]; decide

theorem newtonSpan_foxDetAb_length14CensusX2 :
    newtonSpan 0 (foxDetAb length14CensusX2) = 5 ∧
    newtonSpan 1 (foxDetAb length14CensusX2) = 4 := by
  rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2W0 eval_x2W1]
  exact ⟨(newtonSpan_zero_toAb2_of_isCanonical (by decide)).trans (by decide),
    (newtonSpan_one_toAb2_of_isCanonical (by decide)).trans (by decide)⟩

theorem newtonSpan_foxDetAb_length14CensusX2_autInvertX :
    newtonSpan 0 (foxDetAb (applyAut autInvertX length14CensusX2)) = 5 ∧
    newtonSpan 1 (foxDetAb (applyAut autInvertX length14CensusX2)) = 4 := by
  rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2InvXW0 eval_x2InvXW1]
  exact ⟨(newtonSpan_zero_toAb2_of_isCanonical (by decide)).trans (by decide),
    (newtonSpan_one_toAb2_of_isCanonical (by decide)).trans (by decide)⟩

theorem newtonSpan_foxDetAb_length14CensusX2_autSwap :
    newtonSpan 0 (foxDetAb (applyAut autSwap length14CensusX2)) = 4 ∧
    newtonSpan 1 (foxDetAb (applyAut autSwap length14CensusX2)) = 5 := by
  rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2SwapW0 eval_x2SwapW1]
  exact ⟨(newtonSpan_zero_toAb2_of_isCanonical (by decide)).trans (by decide),
    (newtonSpan_one_toAb2_of_isCanonical (by decide)).trans (by decide)⟩

theorem newtonSpan_foxDetAb_length14CensusX2_autInvertX_autSwap :
    newtonSpan 0 (foxDetAb (applyAut (autInvertX * autSwap) length14CensusX2)) = 4 ∧
    newtonSpan 1 (foxDetAb (applyAut (autInvertX * autSwap) length14CensusX2)) = 5 := by
  rw [foxDetAb_eq_toAb2_evalFoxDet2 eval_x2InvXSwapW0 eval_x2InvXSwapW1]
  exact ⟨(newtonSpan_zero_toAb2_of_isCanonical (by decide)).trans (by decide),
    (newtonSpan_one_toAb2_of_isCanonical (by decide)).trans (by decide)⟩

/-- **Chiral Stabilized Two-Sided Nielsen Separation vs. 1-Stabilized `AC3` Collapse on `X2`**:
For **every** stabilization count `s : ℕ`, `stabilizeIter s length14CensusX2` cannot reach any
basis `applyAut φ (trivialPresentation (2 + s))`, `stabilizeIter s (applyAut autSwap X2)`, or
`stabilizeIter s (applyAut (autInvertX * autSwap) X2)` via arbitrary two-sided Nielsen moves
(`TwoSidedNielsenEquiv`), whereas allowing `AC3` conjugations collapses `X2` and `applyAut ψ X2`
for all `ψ ∈ Aut(F₂)` after a single stabilization (`s = 1`). -/
theorem chiral_stabilized_nielsen_separation_vs_ac3_collapse_length14CensusX2 :
    (∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))),
      ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
          (applyAut φ (trivialPresentation (2 + s)))) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
          (stabilizeIter s (applyAut autSwap length14CensusX2))) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
          (stabilizeIter s (applyAut (autInvertX * autSwap) length14CensusX2))) ∧
    (∀ ψ : MulAut (FreeGroup (Fin 2)),
      ACEquiv (stabilizePresentation (applyAut ψ length14CensusX2))
        (stabilizePresentation length14CensusX2)) := by
  refine ⟨?_, ?_, ?_, fun ψ => acEquiv_stabilizePresentation_applyAut_length14CensusX2 ψ⟩
  · intro s φ
    refine not_twoSidedNielsenEquiv_stabilizeIter_applyAut_trivialPresentation ?_ s φ
    rw [l1Norm_foxDetAb_length14CensusX2]; decide
  · intro s hEqv
    have hSpan := newtonSpan_foxDetAb_twoSidedNielsenEquiv (castIter s (0 : Fin 2)) hEqv
    rw [newtonSpan_stabilizeIter, newtonSpan_stabilizeIter,
      newtonSpan_foxDetAb_length14CensusX2.1,
      newtonSpan_foxDetAb_length14CensusX2_autSwap.1] at hSpan
    omega
  · intro s hEqv
    have hSpan := newtonSpan_foxDetAb_twoSidedNielsenEquiv (castIter s (0 : Fin 2)) hEqv
    rw [newtonSpan_stabilizeIter, newtonSpan_stabilizeIter,
      newtonSpan_foxDetAb_length14CensusX2.1,
      newtonSpan_foxDetAb_length14CensusX2_autInvertX_autSwap.1] at hSpan
    omega

/-- **Quantitative Rank-2 `AC3` Conjugation-Work Lower Bound on `X2 = T(1, 2; 3, 1)`**:
Every rank-2 `ACPath` from `length14CensusX2` to `applyAut φ (trivialPresentation 2)`
(`∀ φ : MulAut (FreeGroup (Fin 2))`) satisfies `6 ≤ ac3FoxWork path`. -/
theorem ac3FoxWork_ge_six_length14CensusX2 (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath length14CensusX2 (applyAut φ (trivialPresentation 2))) :
    6 ≤ ac3FoxWork path := by
  have h := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  rw [l1Norm_foxDetAb_length14CensusX2] at h
  omega

/-- **Quantitative Rank-2 `AC3` Conjugation-Work Lower Bounds Across `14_1`, `14_2`, and `X1`**. -/
theorem ac3FoxWork_length14_frontier (φ : MulAut (FreeGroup (Fin 2))) :
    (∀ path : ACPath (millerSchuppP2 2) (applyAut φ (trivialPresentation 2)),
      3 ≤ ac3FoxWork path) ∧
    (∀ path : ACPath (solitarBurnsMacedonska 2 2) (applyAut φ (trivialPresentation 2)),
      4 ≤ ac3FoxWork path) ∧
    (∀ path : ACPath length14CensusX1 (applyAut φ (trivialPresentation 2)),
      6 ≤ ac3FoxWork path) := by
  rcases l1Norm_foxDetAb_length14_frontier with ⟨h1, h2, h3⟩
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · have h := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ p; omega
  · have h := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ p; omega
  · have h := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ p; omega

end TruthMines.AndrewsCurtisConjecture
