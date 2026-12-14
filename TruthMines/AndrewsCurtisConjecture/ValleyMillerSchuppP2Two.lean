import TruthMines.AndrewsCurtisConjecture.ValleyMillerSchuppP2TwoHalf1

/-!
# Closed Cyclic Andrews–Curtis Valley (`cap = 20`, `521` States) on `14_1 = millerSchuppP2 2`

Completes quadrants `Q2` and `Q3` of the `521`-state `cap = 20` closed cyclic valley on
`14_1 = millerSchuppP2 2`, establishing cyclic (and raw reduced) total-length peak `≥ 21` toward
both `trivialPresentation 2` and `applyAut autSwap (millerSchuppP2 2)`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

private abbrev lx : LetterTwo := letX
private abbrev lX : LetterTwo := letXi
private abbrev ly : LetterTwo := letY
private abbrev lY : LetterTwo := letYi
private abbrev vL : ValleyBST := ValleyBST.leaf
private abbrev vN : ValleyBST → ℕ → WordPair → ValleyBST → ValleyBST := ValleyBST.node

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

lemma p2Cap20Q2_ok :
    checkTreeAll (checkValleyNode 20 p2Cap20BST) p2Cap20Q2 = true := by decide +kernel

lemma p2Cap20Q3_ok :
    checkTreeAll (checkValleyNode 20 p2Cap20BST) p2Cap20Q3 = true := by decide +kernel

lemma p2Cap20_closed : checkClosedCyclicValley 20 p2Cap20BST = true := by
  change checkTreeAll (checkValleyNode 20 p2Cap20BST) p2Cap20BST = true
  conv_lhs => arg 2; unfold p2Cap20BST
  exact checkTreeAll_node (by decide +kernel)
    (checkTreeAll_node (by decide +kernel) p2Cap20Q0_ok p2Cap20Q1_ok)
    (checkTreeAll_node (by decide +kernel) p2Cap20Q2_ok p2Cap20Q3_ok)

private def p2TwoPair : WordPair := ([lX,ly,ly,lx,lY,lY,lY], [lX,lX,lX,lY,lx,lx,lY])
private def p2TwoSwapPair : WordPair := ([lY,lx,lx,ly,lX,lX,lX], [lY,lY,lY,lX,ly,ly,lX])

private lemma evalPair_p2TwoPair : evalPair p2TwoPair = millerSchuppP2 2 := by
  refine pair_ext2 ?_ ?_
  · change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = (millerSchuppP2 2) 0
    dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc]
  · change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genY⁻¹ * 1))))))) = (millerSchuppP2 2) 1
    dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]

private lemma evalPair_p2TwoSwapPair : evalPair p2TwoSwapPair = applyAut autSwap (millerSchuppP2 2) := by
  refine pair_ext2 ?_ ?_
  · change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = (applyAut autSwap (millerSchuppP2 2)) 0
    dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]
  · change (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY * (genY * (genX⁻¹ * 1))))))) = (applyAut autSwap (millerSchuppP2 2)) 1
    dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

/-- **Cyclic & Raw Peak Lower Bound (`≥ 21`) on `14_1 = millerSchuppP2 2`**. -/
theorem not_acEquivBoundedCyclic_20_millerSchuppP2_two :
    ¬ ACEquivBoundedCyclic 20 (millerSchuppP2 2) (trivialPresentation 2) ∧
    ¬ ACEquivBoundedCyclic 20 (millerSchuppP2 2) (applyAut autSwap (millerSchuppP2 2)) := by
  refine ⟨?_, ?_⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert (q0 := [lx]) (q1 := [ly]) p2Cap20_closed
      (congrFun evalPair_p2TwoPair 0) (congrFun evalPair_p2TwoPair 1) (by decide +kernel)
      eval_lx_triv0 eval_ly_triv1 (by decide +kernel)
  · exact not_acEquivBoundedCyclic_of_valleyCert p2Cap20_closed
      (congrFun evalPair_p2TwoPair 0) (congrFun evalPair_p2TwoPair 1) (by decide +kernel)
      (congrFun evalPair_p2TwoSwapPair 0) (congrFun evalPair_p2TwoSwapPair 1) (by decide +kernel)

end TruthMines.AndrewsCurtisConjecture
