import TruthMines.AndrewsCurtisConjecture.ValleyAkbulutKirbyThreeQ2

/-!
# Closed Cyclic Andrews–Curtis Valleys (`cap = 14` & `cap = 17`, `1,000` States) on `AK(3)` (`13_1`)

Completes quadrant `Q3` of the `1,000`-state `cap = 17` closed cyclic valley on `AK(3) = akbulutKirby 3`,
proving that every unrestricted rank-2 `ACEquiv` trivialization of `AK(3)` must reach cyclic (and
raw reduced) total length `≥ 18`.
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

lemma ak3Cap17Q3_ok :
    checkTreeAll (checkValleyNode 17 ak3Cap17BST) ak3Cap17Q3 = true := by decide +kernel

lemma ak3Cap17_closed : checkClosedCyclicValley 17 ak3Cap17BST = true := by
  change checkTreeAll (checkValleyNode 17 ak3Cap17BST) ak3Cap17BST = true
  conv_lhs => arg 2; unfold ak3Cap17BST
  exact checkTreeAll_node (by decide +kernel)
    (checkTreeAll_node (by decide +kernel) ak3Cap17Q0_ok ak3Cap17Q1_ok)
    (checkTreeAll_node (by decide +kernel) ak3Cap17Q2_ok ak3Cap17Q3_ok)

private def ak3Pair : WordPair := ([lx,lx,lx,lY,lY,lY,lY], [lx,ly,lx,lY,lX,lY])

private lemma evalPair_ak3Pair : evalPair ak3Pair = akbulutKirby 3 := by
  refine pair_ext2 ?_ ?_
  · change (genX * (genX * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = (akbulutKirby 3) 0
    dsimp only [akbulutKirby, Matrix.cons_val_zero]
    have h34 : (3 : ℤ) + 1 = 4 := rfl
    rw [h34]
    simp [pow_succ, mul_assoc]
  · change (genX * (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * 1)))))) = (akbulutKirby 3) 1
    dsimp only [akbulutKirby, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [mul_assoc]

/-- **Singleton First-Step `+2` Cyclic Cliff (`cap = 14`) on `AK(3)` (`13_1`)**. -/
theorem not_acEquivBoundedCyclic_14_akbulutKirby_three_trivial :
    ¬ ACEquivBoundedCyclic 14 (akbulutKirby 3) (trivialPresentation 2) :=
  not_acEquivBoundedCyclic_of_valleyCert (q0 := [lx]) (q1 := [ly]) ak3Cap14_closed
    (congrFun evalPair_ak3Pair 0) (congrFun evalPair_ak3Pair 1) (by decide +kernel)
    eval_lx_triv0 eval_ly_triv1 (by decide +kernel)

/-- **`1,000`-State Closed Cyclic Valley Barrier (`cap = 17`, Peak `≥ 18`) on `AK(3)` (`13_1`)**. -/
theorem not_acEquivBoundedCyclic_17_akbulutKirby_three :
    ¬ ACEquivBoundedCyclic 17 (akbulutKirby 3) (trivialPresentation 2) ∧
    ¬ ACEquivBoundedRaw 17 (akbulutKirby 3) (trivialPresentation 2) := by
  have hCyc : ¬ ACEquivBoundedCyclic 17 (akbulutKirby 3) (trivialPresentation 2) :=
    not_acEquivBoundedCyclic_of_valleyCert (q0 := [lx]) (q1 := [ly]) ak3Cap17_closed
      (congrFun evalPair_ak3Pair 0) (congrFun evalPair_ak3Pair 1) (by decide +kernel)
      eval_lx_triv0 eval_ly_triv1 (by decide +kernel)
  exact ⟨hCyc, not_acEquivBoundedRaw_of_not_boundedCyclic hCyc⟩


end TruthMines.AndrewsCurtisConjecture
