import TruthMines.AndrewsCurtisConjecture.ChiralValleyTwistedBSX2E6

/-!
# Rank-2 Chiral Cyclic Valley (`cap = 22`, `1,244` States) vs. 1-Stabilized Collapse on `X2`

Completes octant `E7` and assembles the full `1,244`-state `cap = 22` closed cyclic valley on
`X2 = length14CensusX2 = twistedBSTower 1 2 3 1`, separating `X2` at cyclic total-length cap `22`
in `FreeGroup (Fin 2)` from `trivialPresentation 2` and from **all three** other signed-permutation
coset representatives `applyAut autInvertX X2`, `applyAut autSwap X2`, and
`applyAut (autInvertX * autSwap) X2` of `B₂ / (B₂ ∩ D₆)` (while unbounded rank-2 equivalence among
these 4 coset representatives remains open), contrasted directly with unconditional 1-stabilized
equivalence across all `φ : MulAut (FreeGroup (Fin 2))` in `FreeGroup (Fin 3)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

private abbrev lx : LetterTwo := letX
private abbrev lX : LetterTwo := letXi
private abbrev ly : LetterTwo := letY
private abbrev lY : LetterTwo := letYi

private lemma pair_ext2 {P Q : BalancedPresentation 2}
    (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  funext i; fin_cases i
  · exact h0
  · exact h1

private lemma eval_lx_triv0 : evalWord [lx] = trivialPresentation 2 0 := by
  change genX * 1 = FreeGroup.of 0
  rw [mul_one]; rfl

private lemma eval_ly_triv1 : evalWord [ly] = trivialPresentation 2 1 := by
  change genY * 1 = FreeGroup.of 1
  rw [mul_one]; rfl

lemma x2Cap22E7_ok :
    checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22E7 = true :=
  checkTreeAll_fast_to_std 22 x2Cap22BST x2Cap22E7 (by decide +kernel)

lemma x2Cap22Q0_ok :
    checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22Q0 = true := by
  conv_lhs => arg 2; unfold x2Cap22Q0
  exact checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
    x2Cap22E0_ok x2Cap22E1_ok

lemma x2Cap22Q1_ok :
    checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22Q1 = true := by
  conv_lhs => arg 2; unfold x2Cap22Q1
  exact checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
    x2Cap22E2_ok x2Cap22E3_ok

lemma x2Cap22Q2_ok :
    checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22Q2 = true := by
  conv_lhs => arg 2; unfold x2Cap22Q2
  exact checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
    x2Cap22E4_ok x2Cap22E5_ok

lemma x2Cap22Q3_ok :
    checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22Q3 = true := by
  conv_lhs => arg 2; unfold x2Cap22Q3
  exact checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
    x2Cap22E6_ok x2Cap22E7_ok

lemma x2Cap22_closed : checkClosedCyclicValley 22 x2Cap22BST = true := by
  change checkTreeAll (checkValleyNode 22 x2Cap22BST) x2Cap22BST = true
  conv_lhs => arg 2; unfold x2Cap22BST
  exact checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
    (checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
      x2Cap22Q0_ok x2Cap22Q1_ok)
    (checkTreeAll_node (checkValleyNodeFast_eq 22 x2Cap22BST _ ▸ by decide +kernel)
      x2Cap22Q2_ok x2Cap22Q3_ok)

private def x2Pair : WordPair := ([lx,lx,lx,lx,ly,lX,ly], [ly,ly,ly,lx,lY,lY,lx])
private def x2InvXPair : WordPair := ([lX,lX,lX,lX,ly,lx,ly], [ly,ly,ly,lX,lY,lY,lX])
private def x2SwapPair : WordPair := ([ly,ly,ly,ly,lx,lY,lx], [lx,lx,lx,ly,lX,lX,ly])
private def x2InvXSwapPair : WordPair := ([ly,ly,ly,ly,lX,lY,lX], [lX,lX,lX,ly,lx,lx,ly])

private lemma evalPair_x2Pair : evalPair x2Pair = length14CensusX2 := by
  refine pair_ext2 ?_ ?_
  · change (genX * (genX * (genX * (genX * (genY * (genX⁻¹ * (genY * 1))))))) = (length14CensusX2) 0
    dsimp only [length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_zero]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    rw [h13, zpow_one]
    simp [pow_succ, mul_assoc]
  · change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = (length14CensusX2) 1
    dsimp only [length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]
    simp [pow_succ, mul_assoc]

private lemma evalPair_x2InvXPair : evalPair x2InvXPair = applyAut autInvertX length14CensusX2 := by
  refine pair_ext2 ?_ ?_
  · change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genY * 1))))))) = (applyAut autInvertX length14CensusX2) 0
    dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_zero]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    rw [h13, zpow_one]
    simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]
  · change (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = (applyAut autInvertX length14CensusX2) 1
    dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]
    simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma evalPair_x2SwapPair : evalPair x2SwapPair = applyAut autSwap length14CensusX2 := by
  refine pair_ext2 ?_ ?_
  · change (genY * (genY * (genY * (genY * (genX * (genY⁻¹ * (genX * 1))))))) = (applyAut autSwap length14CensusX2) 0
    dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_zero]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    rw [h13, zpow_one]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]
  · change (genX * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genY * 1))))))) = (applyAut autSwap length14CensusX2) 1
    dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma evalPair_x2InvXSwapPair : evalPair x2InvXSwapPair = applyAut (autInvertX * autSwap) length14CensusX2 := by
  refine pair_ext2 ?_ ?_
  · change (genY * (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = (applyAut (autInvertX * autSwap) length14CensusX2) 0
    dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_zero]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    rw [h13, zpow_one]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]
  · change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genX * (genY * 1))))))) = (applyAut (autInvertX * autSwap) length14CensusX2) 1
    dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower, twistedBSRelator, twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

/-- **Singleton First-Step `+3` Cyclic Cliff (`cap = 16`) on `X2 = T(1, 2; 3, 1)`**. -/
theorem not_acEquivBoundedCyclic_16_length14CensusX2_autSwap :
    ¬ ACEquivBoundedCyclic 16 length14CensusX2 (applyAut autSwap length14CensusX2) :=
  not_acEquivBoundedCyclic_of_valleyCert x2Cap16_closed
    (congrFun evalPair_x2Pair 0) (congrFun evalPair_x2Pair 1) (by decide +kernel)
    (congrFun evalPair_x2SwapPair 0) (congrFun evalPair_x2SwapPair 1) (by decide +kernel)

/-- **`1,244`-State Closed Chiral Cyclic Valley (`cap = 22`, `+9` Peak Barrier `≥ 23`) on `X2`
Across All Four `B₂ / (B₂ ∩ D₆)` Length-14 Cosets vs. Universal 1-Stabilized Collapse**. -/
theorem rankTwo_chiral_valley_vs_stabilized_collapse_length14CensusX2 :
    ¬ ACEquivBoundedCyclic 22 length14CensusX2 (trivialPresentation 2) ∧
    ¬ ACEquivBoundedCyclic 22 length14CensusX2 (applyAut autInvertX length14CensusX2) ∧
    ¬ ACEquivBoundedCyclic 22 length14CensusX2 (applyAut autSwap length14CensusX2) ∧
    ¬ ACEquivBoundedCyclic 22 length14CensusX2 (applyAut (autInvertX * autSwap) length14CensusX2) ∧
    (∀ φ : MulAut (FreeGroup (Fin 2)),
      ACEquiv (stabilizePresentation (applyAut φ length14CensusX2))
        (stabilizePresentation length14CensusX2)) := by
  refine ⟨?_, ?_, ?_, ?_, fun φ => acEquiv_stabilizePresentation_applyAut_length14CensusX2 φ⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert (q0 := [lx]) (q1 := [ly]) x2Cap22_closed
      (congrFun evalPair_x2Pair 0) (congrFun evalPair_x2Pair 1) (by decide +kernel)
      eval_lx_triv0 eval_ly_triv1 (by decide +kernel)
  · exact not_acEquivBoundedCyclic_of_valleyCert x2Cap22_closed
      (congrFun evalPair_x2Pair 0) (congrFun evalPair_x2Pair 1) (by decide +kernel)
      (congrFun evalPair_x2InvXPair 0) (congrFun evalPair_x2InvXPair 1) (by decide +kernel)
  · exact not_acEquivBoundedCyclic_of_valleyCert x2Cap22_closed
      (congrFun evalPair_x2Pair 0) (congrFun evalPair_x2Pair 1) (by decide +kernel)
      (congrFun evalPair_x2SwapPair 0) (congrFun evalPair_x2SwapPair 1) (by decide +kernel)
  · exact not_acEquivBoundedCyclic_of_valleyCert x2Cap22_closed
      (congrFun evalPair_x2Pair 0) (congrFun evalPair_x2Pair 1) (by decide +kernel)
      (congrFun evalPair_x2InvXSwapPair 0) (congrFun evalPair_x2InvXSwapPair 1) (by decide +kernel)

end TruthMines.AndrewsCurtisConjecture
