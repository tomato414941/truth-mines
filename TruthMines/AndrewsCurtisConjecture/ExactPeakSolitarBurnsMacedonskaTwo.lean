import TruthMines.AndrewsCurtisConjecture.ExactPeakSBMTwoQ2

/-!
# Exact Minimal Cyclic Peak (`= 21`) on `14_2 = solitarBurnsMacedonska 2 2`

Completes quadrant `Q3` of the `945`-state `cap = 20` closed cyclic valley and replays the
`168`-move `cap = 21` path in `FreeGroup (Fin 2)`, proving that the minimal cyclic total-length
peak required for orientation reversal
`solitarBurnsMacedonska 2 2 ↔ applyAut autInvertY (solitarBurnsMacedonska 2 2)` is **exactly `21`**
(`+7` above initial length `14`), and that every trivialization path requires cyclic peak `≥ 21`.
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

lemma sbm22Cap20Q3_ok :
    checkTreeAll (checkValleyNode 20 sbm22Cap20BST) sbm22Cap20Q3 = true := by decide +kernel

lemma sbm22Cap20_closed : checkClosedCyclicValley 20 sbm22Cap20BST = true := by
  change checkTreeAll (checkValleyNode 20 sbm22Cap20BST) sbm22Cap20BST = true
  conv_lhs => arg 2; unfold sbm22Cap20BST
  exact checkTreeAll_node (by decide +kernel)
    (checkTreeAll_node (by decide +kernel) sbm22Cap20Q0_ok sbm22Cap20Q1_ok)
    (checkTreeAll_node (by decide +kernel) sbm22Cap20Q2_ok sbm22Cap20Q3_ok)

private def sbm22Pair : WordPair := ([lX,ly,ly,lx,lY,lY,lY], [lY,lx,lx,ly,lX,lX,lX])
private def sbm22InvYPair : WordPair := ([lX,lY,lY,lx,ly,ly,ly], [ly,lx,lx,lY,lX,lX,lX])

private lemma evalPair_sbm22Pair : evalPair sbm22Pair = solitarBurnsMacedonska 2 2 := by
  refine pair_ext2 ?_ ?_
  · change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = (solitarBurnsMacedonska 2 2) 0
    dsimp only [solitarBurnsMacedonska, baumslagSolitarRelator, baumslagSolitarRelatorY, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc]
  · change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = (solitarBurnsMacedonska 2 2) 1
    dsimp only [solitarBurnsMacedonska, baumslagSolitarRelator, baumslagSolitarRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc]

private lemma evalPair_sbm22InvYPair : evalPair sbm22InvYPair = applyAut autInvertY (solitarBurnsMacedonska 2 2) := by
  refine pair_ext2 ?_ ?_
  · change (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX * (genY * (genY * (genY * 1))))))) = (applyAut autInvertY (solitarBurnsMacedonska 2 2)) 0
    dsimp only [applyAut, Function.comp_apply, solitarBurnsMacedonska, baumslagSolitarRelator, baumslagSolitarRelatorY, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc, autInvertY_genX, autInvertY_genY]
  · change (genY * (genX * (genX * (genY⁻¹ * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = (applyAut autInvertY (solitarBurnsMacedonska 2 2)) 1
    dsimp only [applyAut, Function.comp_apply, solitarBurnsMacedonska, baumslagSolitarRelator, baumslagSolitarRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc, autInvertY_genX, autInvertY_genY]

private def sbm22ToInvYSegs21 : List (List AtomicMove × WordPair) :=
  [
    ([.invSecond, .invFirst, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .mulSecondByFirst, .invFirst, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .mulSecondByFirst, .conjSecondGen lX, .invSecond], ([ly,ly,lx,lY,lY,lY,lX],[ly,ly,ly,lX,ly,lX,lY,lx,lY,lY,lY,lx,ly,lX])),
    ([.conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen ly, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .invSecond, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx], ([ly,ly,lx,lY,lY,lY,lX],[ly,lx,lY,lx,lY,lY,lY,lx,ly,ly,lX,ly,lX])),
    ([.conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen ly, .conjSecondGen ly, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .invFirst, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY, .invFirst, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx], ([ly,lX,lY,lx,ly,lx,lY,lY,lX,ly,lX],[ly,lX,ly,lx,lY,lx,lY,lx,lY,lX])),
    ([.conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .conjSecondGen lX, .conjSecondGen lY, .mulFirstBySecond, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lY, .invFirst, .conjFirstGen lX, .invSecond, .conjSecondGen ly], ([lY,lx,lY,lx,ly,lX,lY,lX,ly,lx,lx],[lX,ly,lX,ly,lx,lY,lx,lY,lx,lY])),
    ([.conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .mulFirstBySecond, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly], ([lx,lY,lx,lY,lY,lX,ly,lx,lx],[lx,ly,lX,ly,lX,ly,lX,lY,lx,lY])),
    ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjFirstGen ly, .conjFirstGen lx, .mulSecondByFirst, .conjSecondGen lX, .conjSecondGen lY], ([ly,lx,lx,ly,lX,lY,lx,lY,lx,lY,lX],[lX,ly,lX,ly,lX,lY,lx,lx,lx,ly,lX,lY,lx,lY,lx])),
    ([.conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjFirstGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen ly], ([lx,lx,ly,ly,lX,lY,lx,lY,lx,lY],[lX,lX,lX,ly,lx,lx,lY])),
    ([.conjSecondGen lx, .conjSecondGen lx, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lY], ([lX,lY,lx,lx,lx,lY,lY,lX,ly,ly],[ly,lx,lx,lY,lX,lX,lX])),
    ([.conjFirstGen lx, .conjFirstGen ly, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .invFirst, .conjFirstGen lY], ([lX,lY,lY,lx,ly,ly,ly],[ly,lx,lx,lY,lX,lX,lX]))
  ]

private lemma sbm22ToInvY_segs21_ok :
    checkAtomicCyclicSegments 21 sbm22Pair sbm22ToInvYSegs21 sbm22InvYPair = true := by decide +kernel

/-- **Exact Minimal Cyclic-Peak Theorem (`= 21`) for Orientation Reversal on `14_2 = SBM(2, 2)`**. -/
theorem exact_minimal_cyclicPeak_solitarBurnsMacedonska_two_autInvertY :
    ¬ ACEquivBoundedCyclic 20 (solitarBurnsMacedonska 2 2)
        (applyAut autInvertY (solitarBurnsMacedonska 2 2)) ∧
    ACEquivBoundedCyclic 21 (solitarBurnsMacedonska 2 2)
        (applyAut autInvertY (solitarBurnsMacedonska 2 2)) := by
  refine ⟨?_, ?_⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert sbm22Cap20_closed
      (congrFun evalPair_sbm22Pair 0) (congrFun evalPair_sbm22Pair 1) (by decide +kernel)
      (congrFun evalPair_sbm22InvYPair 0) (congrFun evalPair_sbm22InvYPair 1) (by decide +kernel)
  · have h := acEquivBoundedCyclic_of_checkAtomicCyclicSegments 21 _ _ _ sbm22ToInvY_segs21_ok
    rwa [evalPair_sbm22Pair, evalPair_sbm22InvYPair] at h

theorem not_acEquivBoundedCyclic_20_solitarBurnsMacedonska_two_trivial :
    ¬ ACEquivBoundedCyclic 20 (solitarBurnsMacedonska 2 2) (trivialPresentation 2) :=
  not_acEquivBoundedCyclic_of_valleyCert (q0 := [lx]) (q1 := [ly]) sbm22Cap20_closed
    (congrFun evalPair_sbm22Pair 0) (congrFun evalPair_sbm22Pair 1) (by decide +kernel)
    eval_lx_triv0 eval_ly_triv1 (by decide +kernel)

end TruthMines.AndrewsCurtisConjecture
