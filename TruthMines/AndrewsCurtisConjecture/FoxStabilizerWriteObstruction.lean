import TruthMines.AndrewsCurtisConjecture.FoxTwistedBSTowerParametricBounds

/-!
# Stabilizer-Slot Write Obstruction and Arbitrary-Rank Retraction of Read-Only Catalyst Derivations

Proves that in any rank `r : ℕ`, using a newly adjoined stabilizer generator `x_{r+1}` purely as a
"read-only catalyst" — freely inverting or conjugating slot `Fin.last r` in `FreeGroup (Fin (r + 1))`
and freely multiplying slot `Fin.last r` into the original slots `0, …, r - 1` via `AC2`, while
performing `0` `AC2` writes *onto* slot `Fin.last r` (`numStabilizerWrites path = 0`) — cannot
escape rank-`r` Andrews–Curtis dynamics:

1. **`retractACPath` & `numAC3Steps_retractACPath_le`**:
   Every rank-`(r + 1)` `ACPath A B` with `retractStabilize r (A (Fin.last r)) = 1` and
   `numStabilizerWrites path = 0` retracts constructively to an unstabilized rank-`r`
   `ACPath (retractPresentation A) (retractPresentation B)` with
   `numAC3Steps (retractACPath ...) ≤ numAC3Steps path`.
2. **`acEquiv_retract_of_numStabilizerWrites_eq_zero` & `pos_numStabilizerWrites_of_not_acTrivial`**:
   Consequently, if `¬ ACTrivial P` (for instance on the icosahedral `A₅` lattice
   `T(5k + 1, 3m + 1; 3, 1)`), every rank-`(r + 1)` `ACPath` trivializing `stabilizePresentation P`
   must perform `1 ≤ numStabilizerWrites path` active `AC2` writes onto the stabilizer slot.
3. **`exists_retracted_fox_product_bound_of_numStabilizerWrites_eq_zero`**:
   Any stabilizer-passive (`numStabilizerWrites path = 0`) rank-3 `ACPath` from
   `stabilizePresentation P` to `trivialPresentation 3` inherits the full rank-2
   `peak × AC3-count` product lower bound via its retracted rank-2 derivation.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-- Projection of a rank-`(r + 1)` presentation to rank `r` by applying `retractStabilize r`
(`x_{r+1} ↦ 1`) to the first `r` slots. -/
def retractPresentation {r : ℕ} (Q : BalancedPresentation (r + 1)) : BalancedPresentation r :=
  fun i => retractStabilize r (Q i.castSucc)

@[simp] lemma retractPresentation_stabilizePresentation {r : ℕ} (P : BalancedPresentation r) :
    retractPresentation (stabilizePresentation P) = P := by
  funext i
  dsimp only [retractPresentation, stabilizePresentation]
  rw [Fin.snoc_castSucc, retractStabilize_apply_embed]

@[simp] lemma retractPresentation_trivialPresentation (r : ℕ) :
    retractPresentation (trivialPresentation (r + 1)) = trivialPresentation r := by
  funext i
  dsimp only [retractPresentation, trivialPresentation, retractStabilize]
  simp

@[simp] lemma retractStabilize_stabilizePresentation_last {r : ℕ} (P : BalancedPresentation r) :
    retractStabilize r (stabilizePresentation P (Fin.last r)) = 1 := by
  dsimp only [stabilizePresentation]
  rw [Fin.snoc_last, retractStabilize_last]

/-- Every type-valued `ACPath P Q` witnesses `ACEquiv P Q`. -/
lemma acEquiv_of_acPath {r : ℕ} {P Q : BalancedPresentation r} (path : ACPath P Q) :
    ACEquiv P Q := by
  induction path with
  | refl _ => exact .refl _
  | invert i _ ih => exact .step (.invert _ i) ih
  | mulRight i j hij _ ih => exact .step (.mulRight _ i j hij) ih
  | conjGen i k sgn _ ih => exact .step (.conjGen _ i k sgn) ih

/-- Number of `AC2` multiplications (`mulRight i j`) whose target slot `i` is the stabilizer slot
`Fin.last r`. -/
def numStabilizerWrites {r : ℕ} : {A B : BalancedPresentation (r + 1)} → ACPath A B → ℕ
  | _, _, .refl _ => 0
  | _, _, .invert _ rest => numStabilizerWrites rest
  | _, _, .conjGen _ _ _ rest => numStabilizerWrites rest
  | _, _, .mulRight i _ _ rest =>
    (if i = Fin.last r then 1 else 0) + numStabilizerWrites rest

/-- Transport left endpoint of an `ACPath` along presentation equality. -/
def acPathCastLeft {r : ℕ} {P P' Q : BalancedPresentation r} (h : P = P') (p : ACPath P' Q) :
    ACPath P Q :=
  h ▸ p

/-- Transport right endpoint of an `ACPath` along presentation equality. -/
def acPathCastRight {r : ℕ} {P Q Q' : BalancedPresentation r} (h : Q = Q') (p : ACPath P Q) :
    ACPath P Q' :=
  h ▸ p

@[simp] lemma numAC3Steps_acPathCastLeft {r : ℕ} {P P' Q : BalancedPresentation r}
    (h : P = P') (p : ACPath P' Q) :
    numAC3Steps (acPathCastLeft h p) = numAC3Steps p := by
  subst h; rfl

@[simp] lemma numAC3Steps_acPathCastRight {r : ℕ} {P Q Q' : BalancedPresentation r}
    (h : Q = Q') (p : ACPath P Q) :
    numAC3Steps (acPathCastRight h p) = numAC3Steps p := by
  subst h; rfl

@[simp] lemma maxPassiveRelLen_acPathCastRight {P Q Q' : BalancedPresentation 2}
    (h : Q = Q') (p : ACPath P Q) :
    maxPassiveRelLen (acPathCastRight h p) = maxPassiveRelLen p := by
  subst h; rfl

private lemma castSucc_ne_last {r : ℕ} (i : Fin r) : i.castSucc ≠ Fin.last r := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_last, Fin.val_castSucc] at hv
  have := i.isLt; omega

private lemma retractStabilize_signedGen_last {r : ℕ} (sgn : Bool) :
    retractStabilize r (signedGen (Fin.last r) sgn) = 1 := by
  cases sgn <;> simp [signedGen]

private lemma retractStabilize_signedGen_castSucc {r : ℕ} (k₀ : Fin r) (sgn : Bool) :
    retractStabilize r (signedGen k₀.castSucc sgn) = signedGen k₀ sgn := by
  cases sgn <;> simp [signedGen, retractStabilize]

/-- Constructive retraction of any stabilizer-passive (`numStabilizerWrites path = 0`) rank-`(r + 1)`
`ACPath` to an unstabilized rank-`r` `ACPath`. -/
def retractACPath {r : ℕ} :
    {A B : BalancedPresentation (r + 1)} →
    (path : ACPath A B) →
    retractStabilize r (A (Fin.last r)) = 1 →
    numStabilizerWrites path = 0 →
    ACPath (retractPresentation A) (retractPresentation B)
  | _, _, .refl _, _, _ => .refl _
  | A, _, .invert i rest, hLast, hZero =>
    if hi : i = Fin.last r then
      let hLast' :
          retractStabilize r (updateRelator A i (A i)⁻¹ (Fin.last r)) = 1 := by
        rw [hi, updateRelator_same, map_inv, hLast, inv_one]
      let hEq :
          retractPresentation A = retractPresentation (updateRelator A i (A i)⁻¹) := by
        funext l
        dsimp only [retractPresentation]
        rw [hi, updateRelator_other _ _ (castSucc_ne_last l)]
      acPathCastLeft hEq (retractACPath rest hLast' hZero)
    else
      let i₀ : Fin r := i.castPred hi
      let hLast' :
          retractStabilize r (updateRelator A i (A i)⁻¹ (Fin.last r)) = 1 := by
        rw [updateRelator_other _ _ (Ne.symm hi), hLast]
      let hEq :
          updateRelator (retractPresentation A) i₀ ((retractPresentation A i₀)⁻¹) =
            retractPresentation (updateRelator A i (A i)⁻¹) := by
        have hi₀ : i₀.castSucc = i := Fin.castSucc_castPred i hi
        funext l
        by_cases hli : l = i₀
        · subst hli
          rw [updateRelator_same]
          dsimp only [retractPresentation]
          rw [hi₀, updateRelator_same, map_inv]
        · rw [updateRelator_other _ _ hli]
          dsimp only [retractPresentation]
          have hne : l.castSucc ≠ i := by
            rw [← hi₀]; exact fun h => hli (Fin.castSucc_inj.mp h)
          rw [updateRelator_other _ _ hne]
      .invert i₀ (acPathCastLeft hEq (retractACPath rest hLast' hZero))
  | A, _, .mulRight i j hij rest, hLast, hZero =>
    let hi : i ≠ Fin.last r := by
      dsimp only [numStabilizerWrites] at hZero
      intro h; simp [h] at hZero
    let hZeroRest : numStabilizerWrites rest = 0 := by
      dsimp only [numStabilizerWrites] at hZero
      simpa [hi] using hZero
    let i₀ : Fin r := i.castPred hi
    let hLast' :
        retractStabilize r (updateRelator A i (A i * A j) (Fin.last r)) = 1 := by
      rw [updateRelator_other _ _ (Ne.symm hi), hLast]
    if hj : j = Fin.last r then
      let hEq :
          retractPresentation A = retractPresentation (updateRelator A i (A i * A j)) := by
        have hi₀ : i₀.castSucc = i := Fin.castSucc_castPred i hi
        funext l
        by_cases hli : l = i₀
        · subst hli
          dsimp only [retractPresentation]
          rw [hi₀, hj, updateRelator_same, map_mul, hLast, mul_one]
        · dsimp only [retractPresentation]
          have hne : l.castSucc ≠ i := by
            rw [← hi₀]; exact fun h => hli (Fin.castSucc_inj.mp h)
          rw [updateRelator_other _ _ hne]
      acPathCastLeft hEq (retractACPath rest hLast' hZeroRest)
    else
      let j₀ : Fin r := j.castPred hj
      let hij₀ : i₀ ≠ j₀ := by
        intro h
        have hc := congrArg Fin.castSucc h
        rw [Fin.castSucc_castPred i hi, Fin.castSucc_castPred j hj] at hc
        exact hij hc
      let hEq :
          updateRelator (retractPresentation A) i₀
            (retractPresentation A i₀ * retractPresentation A j₀) =
          retractPresentation (updateRelator A i (A i * A j)) := by
        have hi₀ : i₀.castSucc = i := Fin.castSucc_castPred i hi
        have hj₀ : j₀.castSucc = j := Fin.castSucc_castPred j hj
        funext l
        by_cases hli : l = i₀
        · subst hli
          rw [updateRelator_same]
          dsimp only [retractPresentation]
          rw [hi₀, hj₀, updateRelator_same, map_mul]
        · rw [updateRelator_other _ _ hli]
          dsimp only [retractPresentation]
          have hne : l.castSucc ≠ i := by
            rw [← hi₀]; exact fun h => hli (Fin.castSucc_inj.mp h)
          rw [updateRelator_other _ _ hne]
      .mulRight i₀ j₀ hij₀ (acPathCastLeft hEq (retractACPath rest hLast' hZeroRest))
  | A, _, .conjGen i k sgn rest, hLast, hZero =>
    if hi : i = Fin.last r then
      let hLast' :
          retractStabilize r
            (updateRelator A i (signedGen k sgn * A i * (signedGen k sgn)⁻¹) (Fin.last r)) = 1 := by
        rw [hi, updateRelator_same, map_mul, map_mul, map_inv, hLast, mul_one, mul_inv_cancel]
      let hEq :
          retractPresentation A =
            retractPresentation
              (updateRelator A i (signedGen k sgn * A i * (signedGen k sgn)⁻¹)) := by
        funext l
        dsimp only [retractPresentation]
        rw [hi, updateRelator_other _ _ (castSucc_ne_last l)]
      acPathCastLeft hEq (retractACPath rest hLast' hZero)
    else
      let i₀ : Fin r := i.castPred hi
      let hLast' :
          retractStabilize r
            (updateRelator A i (signedGen k sgn * A i * (signedGen k sgn)⁻¹) (Fin.last r)) = 1 := by
        rw [updateRelator_other _ _ (Ne.symm hi), hLast]
      if hk : k = Fin.last r then
        let hEq :
            retractPresentation A =
              retractPresentation
                (updateRelator A i (signedGen k sgn * A i * (signedGen k sgn)⁻¹)) := by
          have hi₀ : i₀.castSucc = i := Fin.castSucc_castPred i hi
          funext l
          by_cases hli : l = i₀
          · subst hli
            dsimp only [retractPresentation]
            rw [hi₀, hk, updateRelator_same, map_mul, map_mul, map_inv,
              retractStabilize_signedGen_last, one_mul, inv_one, mul_one]
          · dsimp only [retractPresentation]
            have hne : l.castSucc ≠ i := by
              rw [← hi₀]; exact fun h => hli (Fin.castSucc_inj.mp h)
            rw [updateRelator_other _ _ hne]
        acPathCastLeft hEq (retractACPath rest hLast' hZero)
      else
        let k₀ : Fin r := k.castPred hk
        let hEq :
            updateRelator (retractPresentation A) i₀
              (signedGen k₀ sgn * retractPresentation A i₀ * (signedGen k₀ sgn)⁻¹) =
            retractPresentation
              (updateRelator A i (signedGen k sgn * A i * (signedGen k sgn)⁻¹)) := by
          have hi₀ : i₀.castSucc = i := Fin.castSucc_castPred i hi
          have hk₀ : k₀.castSucc = k := Fin.castSucc_castPred k hk
          funext l
          by_cases hli : l = i₀
          · subst hli
            rw [updateRelator_same]
            dsimp only [retractPresentation]
            rw [hi₀, ← hk₀, updateRelator_same, map_mul, map_mul, map_inv,
              retractStabilize_signedGen_castSucc]
          · rw [updateRelator_other _ _ hli]
            dsimp only [retractPresentation]
            have hne : l.castSucc ≠ i := by
              rw [← hi₀]; exact fun h => hli (Fin.castSucc_inj.mp h)
            rw [updateRelator_other _ _ hne]
        .conjGen i₀ k₀ sgn (acPathCastLeft hEq (retractACPath rest hLast' hZero))

theorem numAC3Steps_retractACPath_le {r : ℕ} {A B : BalancedPresentation (r + 1)}
    (path : ACPath A B)
    (hLast : retractStabilize r (A (Fin.last r)) = 1)
    (hZero : numStabilizerWrites path = 0) :
    numAC3Steps (retractACPath path hLast hZero) ≤ numAC3Steps path := by
  induction path with
  | refl _ => rfl
  | @invert A _ i rest ih =>
    unfold retractACPath
    split_ifs with hi
    · simp only [numAC3Steps_acPathCastLeft, numAC3Steps]
      exact ih _ _
    · simp only [numAC3Steps, numAC3Steps_acPathCastLeft]
      exact ih _ _
  | @mulRight A _ i j hij rest ih =>
    unfold retractACPath
    dsimp only
    split_ifs with hj
    · simp only [numAC3Steps_acPathCastLeft, numAC3Steps]
      exact ih _ _
    · simp only [numAC3Steps, numAC3Steps_acPathCastLeft]
      exact ih _ _
  | @conjGen A _ i k sgn rest ih =>
    unfold retractACPath
    by_cases hi : i = Fin.last r
    · simp only [hi, ↓reduceDIte, numAC3Steps_acPathCastLeft, numAC3Steps]
      exact le_trans (ih _ _) (Nat.le_add_left _ 1)
    · by_cases hk : k = Fin.last r
      · simp only [hi, hk, ↓reduceDIte, numAC3Steps_acPathCastLeft, numAC3Steps]
        exact le_trans (ih _ _) (Nat.le_add_left _ 1)
      · simp only [hi, hk, ↓reduceDIte, numAC3Steps, numAC3Steps_acPathCastLeft]
        exact Nat.add_le_add_left (ih _ _) 1

/-- **Arbitrary-Rank Stabilizer-Passive Retraction Theorem**:
Every rank-`(r + 1)` `ACPath` starting from `stabilizePresentation P` with `0` `AC2` writes onto
`Fin.last r` yields `ACEquiv P (retractPresentation Q)` in rank `r`. -/
theorem acEquiv_retract_of_numStabilizerWrites_eq_zero {r : ℕ}
    {P : BalancedPresentation r} {Q : BalancedPresentation (r + 1)}
    (path : ACPath (stabilizePresentation P) Q)
    (hZero : numStabilizerWrites path = 0) :
    ACEquiv P (retractPresentation Q) := by
  have p₀ := retractACPath path (retractStabilize_stabilizePresentation_last P) hZero
  rw [retractPresentation_stabilizePresentation] at p₀
  exact acEquiv_of_acPath p₀

/-- If `¬ ACTrivial P`, every rank-`(r + 1)` `ACPath` from `stabilizePresentation P` to
`trivialPresentation (r + 1)` must perform at least `1` active `AC2` write onto `Fin.last r`. -/
theorem pos_numStabilizerWrites_of_not_acTrivial {r : ℕ} {P : BalancedPresentation r}
    (hNot : ¬ ACTrivial P)
    (path : ACPath (stabilizePresentation P) (trivialPresentation (r + 1))) :
    1 ≤ numStabilizerWrites path := by
  by_contra hZero
  have hz : numStabilizerWrites path = 0 := by omega
  have hEqv := acEquiv_retract_of_numStabilizerWrites_eq_zero path hz
  rw [retractPresentation_trivialPresentation] at hEqv
  exact hNot hEqv

/-- Any stabilizer-passive (`numStabilizerWrites path = 0`) 1-stabilized `ACPath` from
`stabilizePresentation P` to `trivialPresentation 3` inherits the full rank-2 `Fox L¹ ≤ 1 + 2 *
(maxPassiveRelLen * numAC3Steps)` product lower bound via its rank-2 retraction. -/
theorem exists_retracted_fox_product_bound_of_numStabilizerWrites_eq_zero
    {P : BalancedPresentation 2}
    (path : ACPath (stabilizePresentation P) (trivialPresentation 3))
    (hZero : numStabilizerWrites path = 0) :
    ∃ p₂ : ACPath P (trivialPresentation 2),
      numAC3Steps p₂ ≤ numAC3Steps path ∧
      l1Norm (foxDetAb P) ≤ 1 + 2 * (maxPassiveRelLen p₂ * numAC3Steps path) := by
  let pRaw := retractACPath path (retractStabilize_stabilizePresentation_last P) hZero
  let p₂ : ACPath P (trivialPresentation 2) :=
    acPathCastRight (retractPresentation_trivialPresentation 2)
      (acPathCastLeft (retractPresentation_stabilizePresentation P).symm pRaw)
  have hSteps : numAC3Steps p₂ ≤ numAC3Steps path := by
    dsimp only [p₂]
    rw [numAC3Steps_acPathCastRight, numAC3Steps_acPathCastLeft]
    exact numAC3Steps_retractACPath_le path _ hZero
  refine ⟨p₂, hSteps, ?_⟩
  let p₂' : ACPath P (applyAut (1 : MulAut (FreeGroup (Fin 2))) (trivialPresentation 2)) :=
    acPathCastRight (applyAut_one (trivialPresentation 2)).symm p₂
  have hBound := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps 1 p₂'
  dsimp only [p₂'] at hBound
  rw [maxPassiveRelLen_acPathCastRight, numAC3Steps_acPathCastRight] at hBound
  have hMul : maxPassiveRelLen p₂ * numAC3Steps p₂ ≤ maxPassiveRelLen p₂ * numAC3Steps path :=
    Nat.mul_le_mul_left _ hSteps
  omega

end TruthMines.AndrewsCurtisConjecture
