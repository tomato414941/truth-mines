import TruthMines.AndrewsCurtisConjecture.FoxMonomialOrbitDistance

/-!
# Full Four-Coset `X2` Separation and Symmetric-Span Chiral Obstructions on `X1`, `14_2`, and `14_1`

Applies the signed-monomial orbit Fox metric (`FoxMonomialOrbitDistance`) to resolve two structural
blind spots of scalar `L¹` norms and coordinate Newton-polygon spans:

1. **Complete Pairwise Separation & `AC3` Work Matrix Across All Four `B₂ / (B₂ ∩ D₆)` Cosets of
   `X2 = T(1, 2; 3, 1)` (`full_four_coset_stabilized_nielsen_and_ac3_matrix_length14CensusX2`)**:
   Although all four cosets `{X2, autInvertX X2, autSwap X2, (autInvertX * autSwap) X2}` share
   `l1Norm = 13`, `{X2, autInvertX X2}` share Newton span `(5, 4)`, and
   `{autSwap X2, (autInvertX * autSwap) X2}` share Newton span `(4, 5)`, their pairwise monomial-orbit
   distances are `16, 12, 18, 18, 12, 14 > 0`. Consequently:
   - **All 6 coset pairs** remain pairwise inequivalent under `TwoSidedNielsenEquiv` after
     **arbitrary** `s`-fold stabilization (`∀ s : ℕ`), whereas 1-stabilized `ACEquiv` collapses all
     four into a single class;
   - Every rank-2 `ACPath` between distinct coset representatives must expend quantitative
     `peak × AC3-count` work (`≥ 8` on `X2 → autInvertX X2`, `≥ 6` on `X2 → autSwap X2`,
     `≥ 9` on `X2 → (autInvertX * autSwap) X2` and `autInvertX X2 → autSwap X2`,
     `≥ 6` on `autInvertX X2 → (autInvertX * autSwap) X2`, and
     `≥ 7` on `autSwap X2 → (autInvertX * autSwap) X2`).

2. **Symmetric-Span Chiral Obstructions on `X1`, `14_2 = SBM(2, 2)`, and `14_1 = P₂(2)`**:
   - `X1 = length14CensusX1` has **symmetric** `(5, 5)` Newton-polygon span and is rank-2 `ACEquiv`
     to `applyAut autSwap X1` (at exact minimal cyclic peak `18`), yet `d_mon(X1, autSwap X1) = 12`
     separates `X1` from `autSwap X1` under `s`-stabilized `TwoSidedNielsenEquiv` for all `s : ℕ`
     and forces `maxPassiveRelLen path * numAC3Steps path ≥ 6` along every rank-2 `ACPath X1 (autSwap X1)`.
   - `14_2 = solitarBurnsMacedonska 2 2` has **symmetric** `(3, 3)` Newton-polygon span and is
     rank-2 `ACEquiv` to `applyAut autInvertY (SBM(2, 2))` (at exact minimal cyclic peak `21`), yet
     `d_mon = 10` separates them under `s`-stabilized `TwoSidedNielsenEquiv` for all `s : ℕ` and
     forces `maxPassiveRelLen path * numAC3Steps path ≥ 5`.
   - `14_1 = millerSchuppP2 2` is rank-2 `ACEquiv` to `applyAut autSwap (P₂(2))`, yet `d_mon = 8`
     forces `maxPassiveRelLen path * numAC3Steps path ≥ 4` along every rank-2 `ACPath`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

private abbrev lx : LetterTwo := letX
private abbrev lX : LetterTwo := letXi
private abbrev ly : LetterTwo := letY
private abbrev lY : LetterTwo := letYi

private def wX2_0 : WordTwo := [lx,lx,lx,lx,ly,lX,ly]
private def wX2_1 : WordTwo := [ly,ly,ly,lx,lY,lY,lx]
private def wX2iX_0 : WordTwo := [lX,lX,lX,lX,ly,lx,ly]
private def wX2iX_1 : WordTwo := [ly,ly,ly,lX,lY,lY,lX]
private def wX2Sw_0 : WordTwo := [ly,ly,ly,ly,lx,lY,lx]
private def wX2Sw_1 : WordTwo := [lx,lx,lx,ly,lX,lX,ly]
private def wX2iXSw_0 : WordTwo := [ly,ly,ly,ly,lX,lY,lX]
private def wX2iXSw_1 : WordTwo := [lX,lX,lX,ly,lx,lx,ly]

private def wX1_0 : WordTwo := [lx,lx,lx,lx,ly,ly,ly]
private def wX1_1 : WordTwo := [lx,ly,lx,ly,ly,lx,lY]
private def wX1Sw_0 : WordTwo := [ly,ly,ly,ly,lx,lx,lx]
private def wX1Sw_1 : WordTwo := [ly,lx,ly,lx,lx,ly,lX]

private def wSBM_0 : WordTwo := [lX,ly,ly,lx,lY,lY,lY]
private def wSBM_1 : WordTwo := [lY,lx,lx,ly,lX,lX,lX]
private def wSBMiY_0 : WordTwo := [lX,lY,lY,lx,ly,ly,ly]
private def wSBMiY_1 : WordTwo := [ly,lx,lx,lY,lX,lX,lX]

private def wP2_0 : WordTwo := [lX,ly,ly,lx,lY,lY,lY]
private def wP2_1 : WordTwo := [lX,lX,lX,lY,lx,lx,lY]
private def wP2Sw_0 : WordTwo := [lY,lx,lx,ly,lX,lX,lX]
private def wP2Sw_1 : WordTwo := [lY,lY,lY,lX,ly,ly,lX]

private lemma ew_X2_0 : evalWord wX2_0 = length14CensusX2 0 := by
  change (genX * (genX * (genX * (genX * (genY * (genX⁻¹ * (genY * 1))))))) = _
  dsimp only [length14CensusX2, twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc]

private lemma ew_X2_1 : evalWord wX2_1 = length14CensusX2 1 := by
  change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [length14CensusX2, twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc]

private lemma ew_X2iX_0 : evalWord wX2iX_0 = (applyAut autInvertX length14CensusX2) 0 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
    Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma ew_X2iX_1 : evalWord wX2iX_1 = (applyAut autInvertX length14CensusX2) 1 := by
  change (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma ew_X2Sw_0 : evalWord wX2Sw_0 = (applyAut autSwap length14CensusX2) 0 := by
  change (genY * (genY * (genY * (genY * (genX * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
    Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_X2Sw_1 : evalWord wX2Sw_1 = (applyAut autSwap length14CensusX2) 1 := by
  change (genX * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_X2iXSw_0 :
    evalWord wX2iXSw_0 = (applyAut (autInvertX * autSwap) length14CensusX2) 0 := by
  change (genY * (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower,
    twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

private lemma ew_X2iXSw_1 :
    evalWord wX2iXSw_1 = (applyAut (autInvertX * autSwap) length14CensusX2) 1 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genX * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower,
    twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

private lemma ew_X1_0 : evalWord wX1_0 = length14CensusX1 0 := by
  change (genX * (genX * (genX * (genX * (genY * (genY * (genY * 1))))))) = _
  dsimp only [length14CensusX1, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma ew_X1_1 : evalWord wX1_1 = length14CensusX1 1 := by
  change (genX * (genY * (genX * (genY * (genY * (genX * (genY⁻¹ * 1))))))) = _
  dsimp only [length14CensusX1, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma ew_X1Sw_0 : evalWord wX1Sw_0 = (applyAut autSwap length14CensusX1) 0 := by
  change (genY * (genY * (genY * (genY * (genX * (genX * (genX * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX1, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_X1Sw_1 : evalWord wX1Sw_1 = (applyAut autSwap length14CensusX1) 1 := by
  change (genY * (genX * (genY * (genX * (genX * (genY * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX1, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_SBM_0 : evalWord wSBM_0 = (solitarBurnsMacedonska 2 2) 0 := by
  change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
  dsimp only [solitarBurnsMacedonska, baumslagSolitarRelator, Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc]

private lemma ew_SBM_1 : evalWord wSBM_1 = (solitarBurnsMacedonska 2 2) 1 := by
  change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [solitarBurnsMacedonska, baumslagSolitarRelatorY, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc]

private lemma ew_SBMiY_0 :
    evalWord wSBMiY_0 = (applyAut autInvertY (solitarBurnsMacedonska 2 2)) 0 := by
  change (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX * (genY * (genY * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, solitarBurnsMacedonska, baumslagSolitarRelator,
    Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc, autInvertY_genX, autInvertY_genY]

private lemma ew_SBMiY_1 :
    evalWord wSBMiY_1 = (applyAut autInvertY (solitarBurnsMacedonska 2 2)) 1 := by
  change (genY * (genX * (genX * (genY⁻¹ * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, solitarBurnsMacedonska, baumslagSolitarRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc, autInvertY_genX, autInvertY_genY]

private lemma ew_P2_0 : evalWord wP2_0 = (millerSchuppP2 2) 0 := by
  change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
  dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc]

private lemma ew_P2_1 : evalWord wP2_1 = (millerSchuppP2 2) 1 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genY⁻¹ * 1))))))) = _
  dsimp only [millerSchuppP2, millerSchupp, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma ew_P2Sw_0 : evalWord wP2Sw_0 = (applyAut autSwap (millerSchuppP2 2)) 0 := by
  change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator,
    Matrix.cons_val_zero]
  have h23 : (2 : ℤ) + 1 = 3 := rfl
  rw [h23]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_P2Sw_1 : evalWord wP2Sw_1 = (applyAut autSwap (millerSchuppP2 2)) 1 := by
  change (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY * (genY * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

/-- **Complete Six-Pair `s`-Stabilized Two-Sided Nielsen Separation & Pairwise `Peak × AC3` Matrix
Across All Four `B₂ / (B₂ ∩ D₆)` Cosets of `X2 = T(1, 2; 3, 1)` vs. 1-Stabilized `AC3` Collapse**. -/
theorem full_four_coset_stabilized_nielsen_and_ac3_matrix_length14CensusX2 :
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
        (stabilizeIter s (applyAut autInvertX length14CensusX2))) ∧
     (∀ path : ACPath length14CensusX2 (applyAut autInvertX length14CensusX2),
        8 ≤ ac3FoxWork path ∧ 8 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
        (stabilizeIter s (applyAut autSwap length14CensusX2))) ∧
     (∀ path : ACPath length14CensusX2 (applyAut autSwap length14CensusX2),
        6 ≤ ac3FoxWork path ∧ 6 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
        (stabilizeIter s (applyAut (autInvertX * autSwap) length14CensusX2))) ∧
     (∀ path : ACPath length14CensusX2 (applyAut (autInvertX * autSwap) length14CensusX2),
        9 ≤ ac3FoxWork path ∧ 9 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (applyAut autInvertX length14CensusX2))
        (stabilizeIter s (applyAut autSwap length14CensusX2))) ∧
     (∀ path : ACPath (applyAut autInvertX length14CensusX2) (applyAut autSwap length14CensusX2),
        9 ≤ ac3FoxWork path ∧ 9 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (applyAut autInvertX length14CensusX2))
        (stabilizeIter s (applyAut (autInvertX * autSwap) length14CensusX2))) ∧
     (∀ path : ACPath (applyAut autInvertX length14CensusX2)
        (applyAut (autInvertX * autSwap) length14CensusX2),
        6 ≤ ac3FoxWork path ∧ 6 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    ((∀ s : ℕ, ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (applyAut autSwap length14CensusX2))
        (stabilizeIter s (applyAut (autInvertX * autSwap) length14CensusX2))) ∧
     (∀ path : ACPath (applyAut autSwap length14CensusX2)
        (applyAut (autInvertX * autSwap) length14CensusX2),
        7 ≤ ac3FoxWork path ∧ 7 ≤ maxPassiveRelLen path * numAC3Steps path ∧
        1 ≤ numAC3Steps path)) ∧
    (∀ ψ : MulAut (FreeGroup (Fin 2)),
      ACEquiv (stabilizePresentation (applyAut ψ length14CensusX2))
        (stabilizePresentation length14CensusX2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun ψ => acEquiv_stabilizePresentation_applyAut_length14CensusX2 ψ⟩
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 8) (by decide)
      ew_X2_0 ew_X2_1 ew_X2iX_0 ew_X2iX_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 6) (by decide)
      ew_X2_0 ew_X2_1 ew_X2Sw_0 ew_X2Sw_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 9) (by decide)
      ew_X2_0 ew_X2_1 ew_X2iXSw_0 ew_X2iXSw_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 9) (by decide)
      ew_X2iX_0 ew_X2iX_1 ew_X2Sw_0 ew_X2Sw_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 6) (by decide)
      ew_X2iX_0 ew_X2iX_1 ew_X2iXSw_0 ew_X2iXSw_1 (by decide +kernel)
  · exact pairwise_obstruction_of_checkMonomialDistGe (K := 7) (by decide)
      ew_X2Sw_0 ew_X2Sw_1 ew_X2iXSw_0 ew_X2iXSw_1 (by decide +kernel)

/-- **Symmetric-Span `(5, 5)` Chiral Obstruction & `AC3` Work Lower Bound (`≥ 6`) on `X1 ↔ autSwap X1`**:
`X1 = length14CensusX1` has symmetric coordinate Newton-polygon spans `(5, 5)` and is rank-2
`ACEquiv` to `applyAut autSwap X1`, yet `d_mon(X1, autSwap X1) = 12` separates them under
`s`-stabilized `TwoSidedNielsenEquiv` for all `s : ℕ` and forces `peak × AC3-count ≥ 6`. -/
theorem symmetric_span_chiral_obstruction_length14CensusX1 :
    newtonSpan 0 (foxDetAb length14CensusX1) = 5 ∧
    newtonSpan 1 (foxDetAb length14CensusX1) = 5 ∧
    ACEquiv (applyAut autSwap length14CensusX1) length14CensusX1 ∧
    (∀ s : ℕ, ¬ TwoSidedNielsenEquiv
        (stabilizeIter s length14CensusX1)
        (stabilizeIter s (applyAut autSwap length14CensusX1))) ∧
    (∀ path : ACPath length14CensusX1 (applyAut autSwap length14CensusX1),
      6 ≤ ac3FoxWork path ∧ 6 ≤ maxPassiveRelLen path * numAC3Steps path ∧
      1 ≤ numAC3Steps path) := by
  have hDet : foxDetAb length14CensusX1 = toAb2 (evalFoxDet2 wX1_0 wX1_1) :=
    foxDetAb_eq_toAb2_evalFoxDet2 ew_X1_0 ew_X1_1
  have hS0 : newtonSpan 0 (foxDetAb length14CensusX1) = 5 := by
    rw [hDet]; exact (newtonSpan_zero_toAb2_of_isCanonical (by decide)).trans (by decide)
  have hS1 : newtonSpan 1 (foxDetAb length14CensusX1) = 5 := by
    rw [hDet]; exact (newtonSpan_one_toAb2_of_isCanonical (by decide)).trans (by decide)
  rcases pairwise_obstruction_of_checkMonomialDistGe (K := 6) (by decide)
      ew_X1_0 ew_X1_1 ew_X1Sw_0 ew_X1Sw_1 (by decide +kernel) with ⟨hNiel, hWork⟩
  exact ⟨hS0, hS1, acEquiv_autF2_length14CensusX1 autSwap, hNiel, hWork⟩

/-- **Symmetric-Span `(3, 3)` Chiral Obstruction & `AC3` Work Lower Bound (`≥ 5`) on
`14_2 = SBM(2, 2) ↔ autInvertY (SBM(2, 2))`**. -/
theorem symmetric_span_chiral_obstruction_solitarBurnsMacedonska_two :
    newtonSpan 0 (foxDetAb (solitarBurnsMacedonska 2 2)) = 3 ∧
    newtonSpan 1 (foxDetAb (solitarBurnsMacedonska 2 2)) = 3 ∧
    ACEquiv (applyAut autInvertY (solitarBurnsMacedonska 2 2)) (solitarBurnsMacedonska 2 2) ∧
    (∀ s : ℕ, ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (solitarBurnsMacedonska 2 2))
        (stabilizeIter s (applyAut autInvertY (solitarBurnsMacedonska 2 2)))) ∧
    (∀ path : ACPath (solitarBurnsMacedonska 2 2)
        (applyAut autInvertY (solitarBurnsMacedonska 2 2)),
      5 ≤ ac3FoxWork path ∧ 5 ≤ maxPassiveRelLen path * numAC3Steps path ∧
      1 ≤ numAC3Steps path) := by
  have h2 : (2 : ℤ) = ((1 : ℕ) : ℤ) + 1 := rfl
  rcases newtonSpan_foxDetAb_solitarBurnsMacedonska_pos 1 1 with ⟨hS0, hS1⟩
  rw [← h2] at hS0 hS1
  rcases pairwise_obstruction_of_checkMonomialDistGe (K := 5) (by decide)
      ew_SBM_0 ew_SBM_1 ew_SBMiY_0 ew_SBMiY_1 (by decide +kernel) with ⟨hNiel, hWork⟩
  exact ⟨hS0, hS1, acEquiv_autF2_solitarBurnsMacedonska_two 2 autInvertY, hNiel, hWork⟩

/-- **Pairwise `AC3` Work Lower Bound (`≥ 4`) on `14_1 = P₂(2) ↔ autSwap (P₂(2))`**. -/
theorem pairwise_ac3_obstruction_millerSchuppP2_two :
    ACEquiv (applyAut autSwap (millerSchuppP2 2)) (millerSchuppP2 2) ∧
    (∀ s : ℕ, ¬ TwoSidedNielsenEquiv
        (stabilizeIter s (millerSchuppP2 2))
        (stabilizeIter s (applyAut autSwap (millerSchuppP2 2)))) ∧
    (∀ path : ACPath (millerSchuppP2 2) (applyAut autSwap (millerSchuppP2 2)),
      4 ≤ ac3FoxWork path ∧ 4 ≤ maxPassiveRelLen path * numAC3Steps path ∧
      1 ≤ numAC3Steps path) := by
  rcases pairwise_obstruction_of_checkMonomialDistGe (K := 4) (by decide)
      ew_P2_0 ew_P2_1 ew_P2Sw_0 ew_P2Sw_1 (by decide +kernel) with ⟨hNiel, hWork⟩
  exact ⟨acEquiv_autF2_millerSchuppP2_two autSwap, hNiel, hWork⟩

end TruthMines.AndrewsCurtisConjecture
