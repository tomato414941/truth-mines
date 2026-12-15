import TruthMines.AndrewsCurtisConjecture.ExactPeakLength14X1
import TruthMines.AndrewsCurtisConjecture.ValleyMillerSchuppP2Two

/-!
# Endpoint-Matched Cyclic & Raw Peak Bounds on `14_1 = millerSchuppP2 2` and `hybridTower 2 n` Equivalence

Aligns lower and upper cyclic/raw peak bounds on **identical presentation endpoints** for
`14_1 = millerSchuppP2 2` in `FreeGroup (Fin 2)` and formalizes the `AC1`+`AC3` cyclic-peak-preserving
equivalence `millerSchuppP2 n ~_{AC} hybridTower 2 n` (`∀ n : ℤ`):

- `exact_minimal_cyclicPeak_millerSchuppP2_two_autSwapInvertBoth`:
  Exact minimal cyclic total-length peak `= 21` (`¬ ACEquivBoundedCyclic 20` ∧ `ACEquivBoundedCyclic 21`,
  with `93`-move `ACEquivBoundedRaw 31`) on identical endpoints
  `millerSchuppP2 2 ↔ applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)`.
- `matched_cyclicPeak_bounds_millerSchuppP2_two_autInvertY` and
  `matched_cyclicPeak_bounds_millerSchuppP2_two_autSwap`:
  Matched-endpoint cyclic peak sandwich `21 ≤ min_cyc_peak ≤ 23` (`¬ ACEquivBoundedCyclic 20` ∧
  `ACEquivBoundedCyclic 23`, with `ACEquivBoundedRaw 33` in `209` and `511` atomic moves) on identical
  endpoints `millerSchuppP2 2 ↔ applyAut autInvertY (millerSchuppP2 2)` and
  `millerSchuppP2 2 ↔ applyAut autSwap (millerSchuppP2 2)` (distinct from the `137`-move
  `ACEquivBoundedRaw 27` path `acEquivBoundedRaw_p2Raw_swap` on `p2RawPair ↔ p2RawAutSwapInvPair`).
- `millerSchuppP2_acEquiv_hybridTower`, `cycTotalLen_updateRelator_inv`,
  `cycTotalLen_updateRelator_conj`, `acEquivBoundedCyclic_millerSchuppP2_hybridTower`,
  `acEquivBoundedCyclic_hybridTower_two_iff`:
  Proves `millerSchuppP2 n ~_{AC} hybridTower 2 n` (`∀ n : ℤ`) via slot-1 inversion (`AC1`) and three
  `x`-conjugations (`AC3`), proving exact `cycTotalLen` preservation at every step and equivalence
  `ACEquivBoundedCyclic cap (hybridTower 2 2) Q ↔ ACEquivBoundedCyclic cap (millerSchuppP2 2) Q`
  for all `cap ≥ 14`.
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

/-! ### Section 1: Soundness of `checkAtomicSegments` for `ACEquivBoundedRaw` -/

private lemma pushLetter_length_le (a : LetterTwo) (w : WordTwo) :
    (pushLetter a w).length ≤ w.length + 1 := by
  cases w with
  | nil => simp [pushLetter]
  | cons b rest =>
    dsimp only [pushLetter]
    cases isInverseLetter a b with
    | false => exact le_rfl
    | true => simp; omega

private lemma acStep_applyAtomicMove' (p : WordPair) (m : AtomicMove) :
    ACStep (evalPair p) (evalPair (applyAtomicMove p m)) := by
  cases m with
  | invFirst =>
    have hs := ACStep.invert (evalPair p) 0
    have hEq : updateRelator (evalPair p) 0 (evalPair p 0)⁻¹ =
        evalPair (applyAtomicMove p .invFirst) := by
      funext i; fin_cases i
      · simp [evalPair, applyAtomicMove, evalWord_invWord]
      · rfl
    rwa [hEq] at hs
  | invSecond =>
    have hs := ACStep.invert (evalPair p) 1
    have hEq : updateRelator (evalPair p) 1 (evalPair p 1)⁻¹ =
        evalPair (applyAtomicMove p .invSecond) := by
      funext i; fin_cases i
      · rfl
      · simp [evalPair, applyAtomicMove, evalWord_invWord]
    rwa [hEq] at hs
  | conjFirstGen g =>
    rcases g with ⟨gb, sb⟩
    have hs := ACStep.conjGen (evalPair p) 0 (genIdx gb) sb
    have hEq :
        updateRelator (evalPair p) 0
          (signedGen (genIdx gb) sb * evalPair p 0 * (signedGen (genIdx gb) sb)⁻¹) =
        evalPair (applyAtomicMove p (.conjFirstGen (gb, sb))) := by
      funext i; fin_cases i
      · change signedGen (genIdx gb) sb * evalWord p.1 * (signedGen (genIdx gb) sb)⁻¹ =
          evalWord (wordReduce ((gb, sb) :: (p.1 ++ [(gb, !sb)])))
        rw [evalWord_wordReduce, evalWord, evalWord_append, evalWord, evalWord, mul_one,
          signedGen_inv, mul_assoc]
      · rfl
    rwa [hEq] at hs
  | conjSecondGen g =>
    rcases g with ⟨gb, sb⟩
    have hs := ACStep.conjGen (evalPair p) 1 (genIdx gb) sb
    have hEq :
        updateRelator (evalPair p) 1
          (signedGen (genIdx gb) sb * evalPair p 1 * (signedGen (genIdx gb) sb)⁻¹) =
        evalPair (applyAtomicMove p (.conjSecondGen (gb, sb))) := by
      funext i; fin_cases i
      · rfl
      · change signedGen (genIdx gb) sb * evalWord p.2 * (signedGen (genIdx gb) sb)⁻¹ =
          evalWord (wordReduce ((gb, sb) :: (p.2 ++ [(gb, !sb)])))
        rw [evalWord_wordReduce, evalWord, evalWord_append, evalWord, evalWord, mul_one,
          signedGen_inv, mul_assoc]
    rwa [hEq] at hs
  | mulFirstBySecond =>
    have hs := ACStep.mulRight (evalPair p) 0 1 (by decide)
    have hEq : updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) =
        evalPair (applyAtomicMove p .mulFirstBySecond) := by
      funext i; fin_cases i
      · change evalWord p.1 * evalWord p.2 = evalWord (wordReduce (p.1 ++ p.2))
        rw [evalWord_wordReduce, evalWord_append]
      · rfl
    rwa [hEq] at hs
  | mulSecondByFirst =>
    have hs := ACStep.mulRight (evalPair p) 1 0 (by decide)
    have hEq : updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) =
        evalPair (applyAtomicMove p .mulSecondByFirst) := by
      funext i; fin_cases i
      · rfl
      · change evalWord p.2 * evalWord p.1 = evalWord (wordReduce (p.2 ++ p.1))
        rw [evalWord_wordReduce, evalWord_append]
    rwa [hEq] at hs

private lemma wordReduce_length_le : ∀ (L : WordTwo), (wordReduce L).length ≤ L.length
  | [] => le_rfl
  | a :: tl => (pushLetter_length_le a (wordReduce tl)).trans (Nat.add_le_add_right (wordReduce_length_le tl) 1)

lemma rawTotalLen_two (P : BalancedPresentation 2) :
    rawTotalLen P = (P 0).toWord.length + (P 1).toWord.length := by
  simp [rawTotalLen, Fin.sum_univ_two]

lemma withinCaps_rawTotalLen_sound {maxRel maxTot : ℕ} {p : WordPair}
    (h : withinCaps maxRel maxTot p = true) :
    rawTotalLen (evalPair p) ≤ maxTot := by
  unfold withinCaps at h
  rcases Bool.and_eq_true_iff.mp h with ⟨_, hTot⟩
  have hLe : p.1.length + p.2.length ≤ maxTot := Nat.le_of_ble_eq_true hTot
  rw [rawTotalLen_two]
  have h1 : (evalPair p 0).toWord.length ≤ p.1.length := by
    change (evalWord p.1).toWord.length ≤ p.1.length
    rw [← List.length_map (f := toLetTwo), toWord_evalWord_map]
    exact wordReduce_length_le p.1
  have h2 : (evalPair p 1).toWord.length ≤ p.2.length := by
    change (evalWord p.2).toWord.length ≤ p.2.length
    rw [← List.length_map (f := toLetTwo), toWord_evalWord_map]
    exact wordReduce_length_le p.2
  omega

lemma acEquivBoundedRaw_trans {r : ℕ} {cap : ℕ} {P Q R : BalancedPresentation r}
    (h1 : ACEquivBoundedRaw cap P Q) (h2 : ACEquivBoundedRaw cap Q R) :
    ACEquivBoundedRaw cap P R := by
  induction h1 with
  | refl _ _ => exact h2
  | step hP hs _ ih => exact ACEquivBoundedRaw.step hP hs (ih h2)

lemma acEquivBoundedRaw_of_replayAtomicBounded {maxRel maxTot : ℕ} :
    ∀ {init out : WordPair} {moves : List AtomicMove},
      replayAtomicBounded maxRel maxTot init moves = some out →
      ACEquivBoundedRaw maxTot (evalPair init) (evalPair out)
  | init, out, [], h => by
    dsimp only [replayAtomicBounded] at h
    cases hCap : withinCaps maxRel maxTot init with
    | false => rw [hCap] at h; cases h
    | true =>
      rw [hCap] at h; cases h
      exact ACEquivBoundedRaw.refl _ (withinCaps_rawTotalLen_sound hCap)
  | init, out, m :: ms, h => by
    dsimp only [replayAtomicBounded] at h
    cases hCap : withinCaps maxRel maxTot init with
    | false => rw [hCap] at h; cases h
    | true =>
      rw [hCap] at h
      exact ACEquivBoundedRaw.step (withinCaps_rawTotalLen_sound hCap)
        (acStep_applyAtomicMove' init m)
        (acEquivBoundedRaw_of_replayAtomicBounded h)

theorem acEquivBoundedRaw_of_checkAtomicSegments {maxRel maxTot : ℕ} {init target : WordPair}
    {segs : List (List AtomicMove × WordPair)}
    (h : checkAtomicSegments maxRel maxTot init segs target = true) :
    ACEquivBoundedRaw maxTot (evalPair init) (evalPair target) := by
  induction segs generalizing init with
  | nil =>
    dsimp only [checkAtomicSegments] at h
    rcases Bool.and_eq_true_iff.mp h with ⟨hCap, hEq⟩
    rw [beqPair_eq_true hEq] at hCap ⊢
    exact ACEquivBoundedRaw.refl _ (withinCaps_rawTotalLen_sound hCap)
  | cons hd tl ih =>
    rcases hd with ⟨chunk, mid⟩
    dsimp only [checkAtomicSegments] at h
    cases hRep : replayAtomicBounded maxRel maxTot init chunk with
    | none => rw [hRep] at h; cases h
    | some got =>
      rw [hRep] at h; dsimp only at h
      cases hMid : beqPair got mid with
      | false => rw [hMid] at h; cases h
      | true =>
        rw [hMid] at h
        have hGot : got = mid := beqPair_eq_true hMid
        subst hGot
        exact acEquivBoundedRaw_trans
          (acEquivBoundedRaw_of_replayAtomicBounded hRep) (ih h)

/-- Formal `ACEquivBoundedRaw 27` statement of the 137-move raw-peak-27 certificate on its exact
conjugate-inverted endpoints `evalPair p2RawPair` and `evalPair p2RawAutSwapInvPair`. -/
theorem acEquivBoundedRaw_p2Raw_swap :
    ACEquivBoundedRaw 27 (evalPair p2RawPair) (evalPair p2RawAutSwapInvPair) :=
  acEquivBoundedRaw_of_checkAtomicSegments checkAtomicSegments_p2Raw_caps

/-! ### Section 2: Matched-Endpoint Exact Cyclic Peak (`= 21`) and `autInvertY` / `autSwap` Bounds (`≤ 23`) -/

private def p2TwoPair : WordPair := ([lX,ly,ly,lx,lY,lY,lY], [lX,lX,lX,lY,lx,lx,lY])
private def p2TwoPsiPair : WordPair := ([ly,lX,lX,lY,lx,lx,lx], [ly,ly,ly,lx,lY,lY,lx])
private def p2TwoInvertYPair : WordPair := ([lX,lY,lY,lx,ly,ly,ly], [lX,lX,lX,ly,lx,lx,ly])
private def p2TwoSwapPair : WordPair := ([lY,lx,lx,ly,lX,lX,lX], [lY,lY,lY,lX,ly,ly,lX])

private lemma evalPair_p2TwoPair : evalPair p2TwoPair = millerSchuppP2 2 := by
  refine pair_ext2 ?_ ?_
  · change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = (millerSchuppP2 2) 0
    dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]; simp [pow_succ, mul_assoc]
  · change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genY⁻¹ * 1))))))) = (millerSchuppP2 2) 1
    dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]

private lemma evalPair_p2TwoPsiPair :
    evalPair p2TwoPsiPair = applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2) := by
  refine pair_ext2 ?_ ?_
  · change (genY * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genX * 1))))))) =
      (applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)) 0
    dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, millerSchuppP2, millerSchupp,
      baumslagSolitarRelator, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]
    simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY, autSwap_genX, autSwap_genY]
  · change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) =
      (applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)) 1
    dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, millerSchuppP2, millerSchupp,
      baumslagSolitarRelator, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY, autSwap_genX, autSwap_genY]

private lemma evalPair_p2TwoInvertYPair :
    evalPair p2TwoInvertYPair = applyAut autInvertY (millerSchuppP2 2) := by
  refine pair_ext2 ?_ ?_
  · change (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX * (genY * (genY * (genY * 1))))))) =
      (applyAut autInvertY (millerSchuppP2 2)) 0
    dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator,
      Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]; simp [pow_succ, mul_assoc, autInvertY_genX, autInvertY_genY]
  · change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genX * (genY * 1))))))) =
      (applyAut autInvertY (millerSchuppP2 2)) 1
    dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc, autInvertY_genX, autInvertY_genY]

private lemma evalPair_p2TwoSwapPair :
    evalPair p2TwoSwapPair = applyAut autSwap (millerSchuppP2 2) := by
  refine pair_ext2 ?_ ?_
  · change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) =
      (applyAut autSwap (millerSchuppP2 2)) 0
    dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator,
      Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]
  · change (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY * (genY * (genX⁻¹ * 1))))))) =
      (applyAut autSwap (millerSchuppP2 2)) 1
    dsimp only [applyAut, Function.comp_apply, millerSchuppP2, millerSchupp, baumslagSolitarRelator,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private def p2ToPsiSegs21 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen lY, .mulFirstBySecond, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjSecondGen ly, .mulSecondByFirst, .conjSecondGen lY, .invSecond, .mulFirstBySecond, .conjFirstGen lx, .mulFirstBySecond, .conjFirstGen lx, .mulFirstBySecond, .conjFirstGen lx, .invFirst], ([ly,ly,lx,lY,lx,lY,lx,ly,lX,lY,lY,lX,ly], [ly,ly,ly,lX,lY,lY,lx])),
  ([.conjFirstGen ly, .conjFirstGen lX, .mulFirstBySecond, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lY, .invFirst, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjSecondGen lx, .conjSecondGen lY, .mulSecondByFirst, .conjFirstGen lx, .conjFirstGen lY, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx], ([lX,lY,lx,lY,lx,lY,lX,ly,lX,ly], [lx,ly,ly,lX,lY,lX,ly,lX,lY,lx,lY])),
  ([.conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .mulSecondByFirst, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .mulSecondByFirst, .conjFirstGen ly, .conjFirstGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX], ([lX,ly,lX,lY,lx,lY,lx,lY,lX,ly], [ly,lX,lY,lX,ly,lX,lX,lX,lY,lx,lY,lx,lY])),
  ([.conjSecondGen lY, .conjSecondGen lx, .invSecond, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .mulSecondByFirst, .conjFirstGen lx, .conjFirstGen lY, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .mulFirstBySecond, .conjFirstGen lX, .conjSecondGen lX, .conjSecondGen ly], ([lX,lX,lY,lx,lx,lx,ly], [ly,lX,lY,lx,lY,lx,ly,lX,ly,lx,lx])),
  ([.mulSecondByFirst, .conjSecondGen ly, .mulSecondByFirst, .invFirst, .conjFirstGen ly, .conjSecondGen ly, .conjSecondGen lx, .mulSecondByFirst, .conjSecondGen lY, .mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lX], ([ly,lX,lX,lY,lx,lx,lx], [ly,ly,ly,lx,lY,lY,lx]))
]

private def p2ToInvertYSegs23 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen lx, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen ly, .mulSecondByFirst, .conjSecondGen lY, .conjSecondGen lx, .mulSecondByFirst, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst], ([ly,ly,lx,lY,lY,lY,lX], [lX,ly,lx,lY,lx,lY,lX,ly,lX,lY,lY])),
  ([.conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY], ([lX,ly,lX,lY,lY,lx,lY,lX,lY,lx,ly], [lx,ly,lX,ly,ly,ly,lx,lY,lx])),
  ([.mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .conjSecondGen lY, .conjSecondGen lx], ([lx,lY,lX,lX,lX,ly,lx], [lx,lY,lX,lY,lx,ly,lx,ly,lX,ly])),
  ([.conjSecondGen ly, .mulSecondByFirst, .invFirst, .conjSecondGen lY, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .invFirst], ([lY,lX,ly,lX,lX,lY,lX,lY,lx,lx,lY], [lY,lX,ly,lX,lX,lX,lY,lx,lx,lY,lx])),
  ([.conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx], ([lY,lx,lx,lY,lx,ly,lX,ly,lX,lY,lX,ly,lX], [ly,lx,lY,lY,lX,ly,lX,lY,lx])),
  ([.conjFirstGen ly, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lX, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .invSecond, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lX], ([lx,lY,lx,ly,lX,ly,lX,ly,lX,lY], [lY,lX,ly,lx,lY,lx,lx,lY,lX,ly,lX,lY,lx])),
  ([.conjSecondGen ly, .conjFirstGen lX, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lX, .conjSecondGen ly, .conjSecondGen lX, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjSecondGen lX, .mulSecondByFirst, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx], ([lx,ly,lX,ly,lX,ly,lX,lY,lx,lY], [lX,lX,ly,lx,lx,ly,lX])),
  ([.conjFirstGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen ly, .conjFirstGen lX, .mulFirstBySecond, .conjSecondGen lx, .conjSecondGen lY, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjSecondGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjSecondGen lx], ([ly,ly,lx,lY,lY,lY,lX], [lx,lx,ly,lX,lX,lX,ly])),
  ([.conjSecondGen ly, .conjSecondGen lX, .conjFirstGen lX, .conjSecondGen lX, .conjSecondGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lY, .invFirst], ([lX,lY,lY,lx,ly,ly,ly], [lX,lX,lX,ly,lx,lx,ly]))
]

private def p2ToSwapSegs23 : List (List AtomicMove × WordPair) := [
  ([.conjSecondGen lx, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen ly, .mulSecondByFirst, .conjSecondGen lY, .conjSecondGen lx, .mulSecondByFirst, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst], ([ly,ly,lx,lY,lY,lY,lX], [lX,ly,lx,lY,lx,lY,lX,ly,lX,lY,lY])),
  ([.conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY], ([lX,ly,lX,lY,lY,lx,lY,lX,lY,lx,ly], [lx,ly,lX,ly,ly,ly,lx,lY,lx])),
  ([.mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .conjSecondGen lY, .conjSecondGen lx], ([lx,lY,lX,lX,lX,ly,lx], [lx,lY,lX,lY,lx,ly,lx,ly,lX,ly])),
  ([.conjSecondGen ly, .mulSecondByFirst, .invFirst, .conjSecondGen lY, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen ly, .invSecond, .mulFirstBySecond, .invSecond, .invFirst], ([lY,lX,ly,lX,lX,lY,lX,lY,lx,lx,lY], [lY,lX,ly,lX,lX,lX,lY,lx,lx,lY,lx])),
  ([.conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lx], ([lY,lx,lx,lY,lx,ly,lX,ly,lX,lY,lX,ly,lX], [ly,lx,lY,lY,lX,ly,lX,lY,lx])),
  ([.conjFirstGen ly, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lX, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen lY, .invSecond, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen ly, .conjSecondGen lX], ([lx,lY,lx,ly,lX,ly,lX,ly,lX,lY], [lY,lX,ly,lx,lY,lx,lx,lY,lX,ly,lX,lY,lx])),
  ([.conjSecondGen ly, .conjFirstGen lX, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lX, .conjSecondGen ly, .conjSecondGen lX, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lx, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lx, .conjSecondGen lX, .mulSecondByFirst, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx], ([lx,ly,lX,ly,lX,ly,lX,lY,lx,lY], [lX,lX,ly,lx,lx,ly,lX])),
  ([.conjFirstGen lY, .conjSecondGen lx, .mulFirstBySecond, .conjFirstGen ly, .conjFirstGen lX, .mulFirstBySecond, .conjSecondGen lx, .conjSecondGen lY, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjSecondGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjSecondGen lx], ([ly,ly,lx,lY,lY,lY,lX], [lx,lx,ly,lX,lX,lX,ly])),
  ([.conjSecondGen ly, .conjSecondGen lX, .conjFirstGen lX, .conjSecondGen lX, .conjSecondGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjFirstGen lY, .invFirst, .conjSecondGen ly, .mulFirstBySecond, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen lX, .invSecond, .conjSecondGen lY, .mulSecondByFirst, .conjSecondGen ly, .invSecond, .mulFirstBySecond, .conjFirstGen lx, .mulFirstBySecond], ([lX,lX,ly,lx,lY,lY,lx,ly,lX,lY,lX,ly,ly,lx], [lY,lY,lY,lX,ly,ly,lx])),
  ([.conjFirstGen lx, .mulFirstBySecond, .conjFirstGen lx, .invFirst, .conjFirstGen lY, .conjFirstGen lX, .mulFirstBySecond, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .invFirst, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .conjSecondGen lx, .conjSecondGen ly, .mulSecondByFirst, .conjFirstGen lx, .conjFirstGen ly, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen ly], ([lX,ly,lx,ly,lx,ly,lX,lY,lX,lY], [ly,lx,lY,lY,lX,ly,lX,lY,lX,ly,lx])),
  ([.conjSecondGen lx, .conjSecondGen ly, .mulSecondByFirst, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen ly, .mulSecondByFirst, .conjFirstGen lY, .conjFirstGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .invSecond, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly], ([lX,lY,lX,ly,lx,ly,lx,ly,lX,lY], [ly,lx,lY,lY,lX,lY,lx,lx,lx])),
  ([.mulSecondByFirst, .conjFirstGen lx, .conjFirstGen ly, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen ly, .mulFirstBySecond, .conjFirstGen lX, .conjSecondGen lX, .conjSecondGen lY, .mulSecondByFirst, .conjSecondGen lY, .mulSecondByFirst, .invFirst, .conjFirstGen lY, .conjSecondGen lY, .conjSecondGen lx, .mulSecondByFirst, .conjSecondGen ly, .mulSecondByFirst, .invFirst], ([lY,lX,lX,ly,lx,lx,lx], [ly,lx,lY,lY,lY,lx,ly])),
  ([.conjSecondGen lY, .conjSecondGen lX, .conjSecondGen ly, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lx, .conjSecondGen lx, .conjSecondGen lx, .conjSecondGen lY, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lX, .mulSecondByFirst, .conjSecondGen lx, .conjSecondGen ly, .mulSecondByFirst, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen lX, .conjFirstGen lX, .conjFirstGen ly, .invFirst], ([ly,lX,lX,lX,lY,lx,lx], [lY,lX,ly,lx,ly,lx,lY,lx,lx,lY])),
  ([.mulSecondByFirst, .invFirst, .conjSecondGen lx, .conjSecondGen lx, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lx, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lX], ([ly,lX,lY,lX,lY,lx,lx,ly,lx,lY,lx], [ly,lX,lY,lX,lX,lX,ly,lx,ly])),
  ([.conjFirstGen lY, .conjFirstGen lx, .mulSecondByFirst, .invFirst, .conjSecondGen lX, .conjSecondGen ly, .conjSecondGen lx, .conjSecondGen lY, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .invSecond, .mulFirstBySecond, .invSecond], ([ly,lx,lY,lY,lY,lX,ly], [lY,lx,ly,lX,ly,lX,lY,lX,ly,lx])),
  ([.conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .mulSecondByFirst, .invFirst, .conjSecondGen lx, .mulFirstBySecond, .invSecond, .conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .conjFirstGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lY, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lX, .invSecond, .mulFirstBySecond], ([lX,lY,lY,lX,ly,lX,ly,ly,lx,ly,lX], [lY,lX,lY,lY,lX,ly,ly,ly,lx,ly,lX])),
  ([.invSecond, .invFirst, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lX, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lX, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen ly, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjFirstGen lX, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly], ([lX,lY,lx,ly,ly,lx,ly,lX,lY,lX,lY,lx,lY], [lX,ly,lx,lx,lY,lX,lY,lx,ly])),
  ([.conjFirstGen lx, .conjFirstGen ly, .conjFirstGen lX, .conjFirstGen lY, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen lY, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lx, .conjSecondGen ly, .conjSecondGen lx, .invSecond, .invFirst, .mulSecondByFirst, .invFirst], ([ly,lx,ly,lX,lY,lX,lY,lX,lY,lx], [lx,ly,lx,lY,lX,ly,lx,ly,ly,lx,lY,lX,lY])),
  ([.conjSecondGen lX, .conjSecondGen lY, .conjSecondGen lX, .conjFirstGen lY, .conjFirstGen lX, .invFirst, .mulSecondByFirst, .invFirst, .invSecond, .conjFirstGen lY, .conjSecondGen lX, .conjSecondGen lY, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen ly, .invFirst, .mulSecondByFirst, .invFirst, .conjFirstGen lY, .conjFirstGen lx, .conjFirstGen ly, .conjSecondGen lY, .mulSecondByFirst, .conjFirstGen lY], ([lY,lX,lY,lX,lY,lx,ly,lx,ly,lX], [lY,lY,lX,ly,ly,lX,lY])),
  ([.conjFirstGen lX, .conjFirstGen ly, .conjFirstGen lx, .conjSecondGen ly, .mulFirstBySecond, .conjFirstGen lX, .conjFirstGen lY, .mulFirstBySecond, .conjSecondGen ly, .conjSecondGen lx, .conjFirstGen lx, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .conjFirstGen lx, .invSecond, .mulFirstBySecond, .invSecond, .conjFirstGen ly, .conjFirstGen lx, .conjFirstGen lY, .conjSecondGen lY, .invSecond, .mulFirstBySecond], ([lX,lX,ly,lx,lx,lx,lY], [lY,lx,ly,ly,ly,lx,lY])),
  ([.invSecond, .conjSecondGen ly, .conjSecondGen lX, .conjSecondGen lY, .conjFirstGen lY, .conjSecondGen lY, .conjSecondGen lY, .conjFirstGen lx, .conjFirstGen lx, .conjFirstGen lx, .invFirst], ([lY,lx,lx,ly,lX,lX,lX], [lY,lY,lY,lX,ly,ly,lX]))
]

private lemma p2ToPsi_cyc21_ok :
    checkAtomicCyclicSegments 21 p2TwoPair p2ToPsiSegs21 p2TwoPsiPair = true := by decide +kernel

private lemma p2ToPsi_raw31_ok :
    checkAtomicSegments 21 31 p2TwoPair p2ToPsiSegs21 p2TwoPsiPair = true := by decide +kernel

private lemma p2ToInvertY_cyc23_ok :
    checkAtomicCyclicSegments 23 p2TwoPair p2ToInvertYSegs23 p2TwoInvertYPair = true := by
  decide +kernel

private lemma p2ToInvertY_raw33_ok :
    checkAtomicSegments 21 33 p2TwoPair p2ToInvertYSegs23 p2TwoInvertYPair = true := by
  decide +kernel

private lemma p2ToSwap_cyc23_ok :
    checkAtomicCyclicSegments 23 p2TwoPair p2ToSwapSegs23 p2TwoSwapPair = true := by decide +kernel

private lemma p2ToSwap_raw33_ok :
    checkAtomicSegments 21 33 p2TwoPair p2ToSwapSegs23 p2TwoSwapPair = true := by decide +kernel

/-- **Exact Minimal Cyclic-Peak Theorem (`= 21`) on Identical Endpoints for
`14_1 = millerSchuppP2 2 ↔ applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)`**
(`93` atomic moves, `max_single = 21`, `max_cyc = 21`, `max_raw = 31`). -/
theorem exact_minimal_cyclicPeak_millerSchuppP2_two_autSwapInvertBoth :
    ¬ ACEquivBoundedCyclic 20 (millerSchuppP2 2)
        (applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)) ∧
    ACEquivBoundedCyclic 21 (millerSchuppP2 2)
        (applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)) ∧
    ACEquivBoundedRaw 31 (millerSchuppP2 2)
        (applyAut (autInvertX * autSwap * autInvertX) (millerSchuppP2 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert p2Cap20_closed
      (congrFun evalPair_p2TwoPair 0) (congrFun evalPair_p2TwoPair 1) (by decide +kernel)
      (congrFun evalPair_p2TwoPsiPair 0) (congrFun evalPair_p2TwoPsiPair 1) (by decide +kernel)
  · have h := acEquivBoundedCyclic_of_checkAtomicCyclicSegments 21 _ _ _ p2ToPsi_cyc21_ok
    rwa [evalPair_p2TwoPair, evalPair_p2TwoPsiPair] at h
  · have h := acEquivBoundedRaw_of_checkAtomicSegments p2ToPsi_raw31_ok
    rwa [evalPair_p2TwoPair, evalPair_p2TwoPsiPair] at h

/-- **Matched-Endpoint Cyclic & Raw Peak Bounds (`21 ≤ min_cyc_peak ≤ 23`, `raw_peak ≤ 33`) on
`14_1 = millerSchuppP2 2 ↔ applyAut autInvertY (millerSchuppP2 2)`** (`209` atomic moves). -/
theorem matched_cyclicPeak_bounds_millerSchuppP2_two_autInvertY :
    ¬ ACEquivBoundedCyclic 20 (millerSchuppP2 2)
        (applyAut autInvertY (millerSchuppP2 2)) ∧
    ACEquivBoundedCyclic 23 (millerSchuppP2 2)
        (applyAut autInvertY (millerSchuppP2 2)) ∧
    ACEquivBoundedRaw 33 (millerSchuppP2 2)
        (applyAut autInvertY (millerSchuppP2 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact not_acEquivBoundedCyclic_of_valleyCert p2Cap20_closed
      (congrFun evalPair_p2TwoPair 0) (congrFun evalPair_p2TwoPair 1) (by decide +kernel)
      (congrFun evalPair_p2TwoInvertYPair 0) (congrFun evalPair_p2TwoInvertYPair 1)
      (by decide +kernel)
  · have h := acEquivBoundedCyclic_of_checkAtomicCyclicSegments 23 _ _ _ p2ToInvertY_cyc23_ok
    rwa [evalPair_p2TwoPair, evalPair_p2TwoInvertYPair] at h
  · have h := acEquivBoundedRaw_of_checkAtomicSegments p2ToInvertY_raw33_ok
    rwa [evalPair_p2TwoPair, evalPair_p2TwoInvertYPair] at h

/-- **Matched-Endpoint Cyclic & Raw Peak Bounds (`21 ≤ min_cyc_peak ≤ 23`, `raw_peak ≤ 33`) on
`14_1 = millerSchuppP2 2 ↔ applyAut autSwap (millerSchuppP2 2)`** (`511` atomic moves). -/
theorem matched_cyclicPeak_bounds_millerSchuppP2_two_autSwap :
    ¬ ACEquivBoundedCyclic 20 (millerSchuppP2 2)
        (applyAut autSwap (millerSchuppP2 2)) ∧
    ACEquivBoundedCyclic 23 (millerSchuppP2 2)
        (applyAut autSwap (millerSchuppP2 2)) ∧
    ACEquivBoundedRaw 33 (millerSchuppP2 2)
        (applyAut autSwap (millerSchuppP2 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (not_acEquivBoundedCyclic_20_millerSchuppP2_two).2
  · have h := acEquivBoundedCyclic_of_checkAtomicCyclicSegments 23 _ _ _ p2ToSwap_cyc23_ok
    rwa [evalPair_p2TwoPair, evalPair_p2TwoSwapPair] at h
  · have h := acEquivBoundedRaw_of_checkAtomicSegments p2ToSwap_raw33_ok
    rwa [evalPair_p2TwoPair, evalPair_p2TwoSwapPair] at h

/-! ### Section 3: `millerSchuppP2 n ~_{AC} hybridTower 2 n` and `AC1`+`AC3` Cyclic-Peak Invariance -/

/-- `millerSchuppP2 n` equals `millerSchuppGenP2 2 n` (`∀ n : ℤ`), whereas `hybridTower 2 n`
replaces slot `1` by its `x³`-conjugated inverse `x³ * y * x⁻² * y`. -/
lemma millerSchuppP2_eq_millerSchuppGenP2_two (n : ℤ) :
    millerSchuppP2 n = millerSchuppGenP2 2 n := by
  refine pair_ext2 rfl ?_
  change genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹) =
    genX⁻¹ * ((genX ^ (2 : ℤ))⁻¹ * genY⁻¹ * genX ^ (2 : ℤ) * genY⁻¹)
  group

/-- For every integer `n : ℤ`, `millerSchuppP2 n` is Andrews–Curtis equivalent (`~_{AC}`, not
syntactically equal) to `hybridTower 2 n`. -/
theorem millerSchuppP2_acEquiv_hybridTower (n : ℤ) :
    ACEquiv (millerSchuppP2 n) (hybridTower 2 n) := by
  rw [millerSchuppP2_eq_millerSchuppGenP2_two]
  exact millerSchuppGenP2_acEquiv_hybridTower 2 n

/-- Relator inversion (`AC1`) preserves `cycTotalLen` identically in every rank `r`. -/
theorem cycTotalLen_updateRelator_inv {r : ℕ} (P : BalancedPresentation r) (i : Fin r) :
    cycTotalLen (updateRelator P i (P i)⁻¹) = cycTotalLen P := by
  unfold cycTotalLen
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    rw [updateRelator_same, cycCore_toWord_inv, FreeGroup.invRev_length]
  · rw [updateRelator_other _ _ hji]

/-- Arbitrary free-group conjugation (`AC3`) preserves `cycTotalLen` identically in every rank `r`. -/
theorem cycTotalLen_updateRelator_conj {r : ℕ} (P : BalancedPresentation r) (i : Fin r)
    (z : FreeGroup (Fin r)) :
    cycTotalLen (updateRelator P i (z * P i * z⁻¹)) = cycTotalLen P := by
  unfold cycTotalLen
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · subst hji
    rw [updateRelator_same]
    exact (isCyclicRot_length (isCyclicRot_cycCore_conj z (P j))).symm
  · rw [updateRelator_other _ _ hji]

/-- `millerSchuppP2 n` and `hybridTower 2 n` have identical cyclic total length for all `n : ℤ`. -/
theorem cycTotalLen_millerSchuppP2_eq_hybridTower (n : ℤ) :
    cycTotalLen (millerSchuppP2 n) = cycTotalLen (hybridTower 2 n) := by
  let P0 := millerSchuppP2 n
  let P1 := updateRelator P0 1 (P0 1)⁻¹
  let P2 := updateRelator P1 1 ((genX ^ 3) * P1 1 * (genX ^ 3)⁻¹)
  have hEq : P2 = hybridTower 2 n := by
    refine pair_ext2 rfl ?_
    change genX ^ 3 * (genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹))⁻¹ * (genX ^ 3)⁻¹ =
      twistedBSRelator 2 1
    dsimp only [twistedBSRelator]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]; group
  rw [← hEq]
  dsimp only [P2, P1]
  rw [cycTotalLen_updateRelator_conj, cycTotalLen_updateRelator_inv]

/-- Bidirectional `cap`-bounded cyclic equivalence between `millerSchuppP2 n` and `hybridTower 2 n`
whenever `cycTotalLen (millerSchuppP2 n) ≤ cap` (`1` `AC1` move + `3` single-letter `AC3` moves,
keeping `cycTotalLen` constant at every intermediate step). -/
theorem acEquivBoundedCyclic_millerSchuppP2_hybridTower {n : ℤ} {cap : ℕ}
    (hCap : cycTotalLen (millerSchuppP2 n) ≤ cap) :
    ACEquivBoundedCyclic cap (millerSchuppP2 n) (hybridTower 2 n) ∧
    ACEquivBoundedCyclic cap (hybridTower 2 n) (millerSchuppP2 n) := by
  let P0 := millerSchuppP2 n
  let P1 := updateRelator P0 1 (P0 1)⁻¹
  let P2 := updateRelator P1 1 (signedGen 0 true * P1 1 * (signedGen 0 true)⁻¹)
  let P3 := updateRelator P2 1 (signedGen 0 true * P2 1 * (signedGen 0 true)⁻¹)
  let P4 := updateRelator P3 1 (signedGen 0 true * P3 1 * (signedGen 0 true)⁻¹)
  have hC0 : cycTotalLen P0 ≤ cap := hCap
  have hC1 : cycTotalLen P1 ≤ cap := by dsimp [P1]; rwa [cycTotalLen_updateRelator_inv]
  have hC2 : cycTotalLen P2 ≤ cap := by dsimp [P2]; rwa [cycTotalLen_updateRelator_conj]
  have hC3 : cycTotalLen P3 ≤ cap := by dsimp [P3]; rwa [cycTotalLen_updateRelator_conj]
  have hC4 : cycTotalLen P4 ≤ cap := by dsimp [P4]; rwa [cycTotalLen_updateRelator_conj]
  have hP4 : P4 = hybridTower 2 n := by
    refine pair_ext2 rfl ?_
    change genX * (genX * (genX * (genX⁻¹ * (genX⁻¹ ^ 2 * genY⁻¹ * genX ^ 2 * genY⁻¹))⁻¹ *
      genX⁻¹) * genX⁻¹) * genX⁻¹ = twistedBSRelator 2 1
    dsimp only [twistedBSRelator]
    have h21 : (2 : ℤ) + 1 = ((3 : ℕ) : ℤ) := rfl
    have h2n : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
    rw [h21, zpow_natCast, h2n, zpow_natCast]
    simp only [pow_succ, pow_zero, one_mul]
    group
  have hFwd : ACEquivBoundedCyclic cap P0 (hybridTower 2 n) := by
    rw [← hP4]
    exact ACEquivBoundedCyclic.step hC0 (ACStep.invert P0 1)
      (ACEquivBoundedCyclic.step hC1 (ACStep.conjGen P1 1 0 true)
        (ACEquivBoundedCyclic.step hC2 (ACStep.conjGen P2 1 0 true)
          (ACEquivBoundedCyclic.step hC3 (ACStep.conjGen P3 1 0 true)
            (ACEquivBoundedCyclic.refl P4 hC4))))
  have hRev3 : updateRelator P4 1 (signedGen 0 false * P4 1 * (signedGen 0 false)⁻¹) = P3 := by
    refine pair_ext2 rfl ?_
    change genX⁻¹ * (genX * P3 1 * genX⁻¹) * (genX⁻¹)⁻¹ = P3 1
    group
  have hRev2 : updateRelator P3 1 (signedGen 0 false * P3 1 * (signedGen 0 false)⁻¹) = P2 := by
    refine pair_ext2 rfl ?_
    change genX⁻¹ * (genX * P2 1 * genX⁻¹) * (genX⁻¹)⁻¹ = P2 1
    group
  have hRev1 : updateRelator P2 1 (signedGen 0 false * P2 1 * (signedGen 0 false)⁻¹) = P1 := by
    refine pair_ext2 rfl ?_
    change genX⁻¹ * (genX * P1 1 * genX⁻¹) * (genX⁻¹)⁻¹ = P1 1
    group
  have hRev0 : updateRelator P1 1 (P1 1)⁻¹ = P0 := by
    refine pair_ext2 rfl ?_
    change ((P0 1)⁻¹)⁻¹ = P0 1
    exact inv_inv (P0 1)
  have hBwd : ACEquivBoundedCyclic cap (hybridTower 2 n) P0 := by
    rw [← hP4]
    have s4 : ACStep P4 P3 := by rw [← hRev3]; exact ACStep.conjGen P4 1 0 false
    have s3 : ACStep P3 P2 := by rw [← hRev2]; exact ACStep.conjGen P3 1 0 false
    have s2 : ACStep P2 P1 := by rw [← hRev1]; exact ACStep.conjGen P2 1 0 false
    have s1 : ACStep P1 P0 := by rw [← hRev0]; exact ACStep.invert P1 1
    exact ACEquivBoundedCyclic.step hC4 s4
      (ACEquivBoundedCyclic.step hC3 s3
        (ACEquivBoundedCyclic.step hC2 s2
          (ACEquivBoundedCyclic.step hC1 s1
            (ACEquivBoundedCyclic.refl P0 hC0))))
  exact ⟨hFwd, hBwd⟩

/-- Zero-overhead cyclic-peak transfer at `n = 2`: for every `cap ≥ 14` and target `Q`,
`ACEquivBoundedCyclic cap (hybridTower 2 2) Q ↔ ACEquivBoundedCyclic cap (millerSchuppP2 2) Q`. -/
theorem acEquivBoundedCyclic_hybridTower_two_iff {cap : ℕ} (hCap : 14 ≤ cap)
    (Q : BalancedPresentation 2) :
    ACEquivBoundedCyclic cap (hybridTower 2 2) Q ↔
    ACEquivBoundedCyclic cap (millerSchuppP2 2) Q := by
  have hLen14 : cycTotalLen (millerSchuppP2 2) ≤ cap := by
    rw [← evalPair_p2TwoPair]
    have h14 : withinCyclicCap 14 p2TwoPair = true := by decide +kernel
    exact (withinCyclicCap_sound h14).trans hCap
  rcases acEquivBoundedCyclic_millerSchuppP2_hybridTower hLen14 with ⟨hPH, hHP⟩
  exact ⟨fun h => acEquivBoundedCyclic_trans hPH h, fun h => acEquivBoundedCyclic_trans hHP h⟩

end TruthMines.AndrewsCurtisConjecture
