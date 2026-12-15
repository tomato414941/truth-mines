import TruthMines.AndrewsCurtisConjecture.FoxNonAbelianChiralAndDerivedObstructions

/-!
# Infinite Metabelian-Blind `ACTrivial` Tower `secondDerivedTower m` and Exact Parametric Non-Abelian Fox Determinant Laws (`3m + 1`, `4m + 1`)

Constructs the infinite one-parameter family of balanced rank-2 presentations
`secondDerivedTower (m : ℤ) := ![x · [[x, y], [x⁻¹, y⁻¹]]^m, y]` and establishes a sharp separation
between abelianized Fox calculus and finite-quotient non-abelian Fox calculus across **all** `m ∈ ℤ`:

1. **Unconditional Rank-2 `ACTrivial` (`acTrivial_secondDerivedTower`)**:
   - Proves via `killGenY : F₂ →* F₂` (`x ↦ x, y ↦ 1`) that `![u * w, y] ~_{AC} ![u * killGenY w, y]`
     for all `u, w ∈ F₂`, yielding `ACEquiv (secondDerivedTower m) (trivialPresentation 2)` for
     **every** integer `m : ℤ`.

2. **Total Abelianized Fox Blindness Across All `m ∈ ℤ`
   (`foxJacobianAb_secondDerivedTower`, `foxDetAb_secondDerivedTower`)**:
   - For **every** `m : ℤ`, `foxJacobianAb (secondDerivedTower m) = 1` (`I₂`),
     `foxDetAb (secondDerivedTower m) = 1`, `l1Norm = 1`, and `(newtonSpan 0, newtonSpan 1) = (0, 0)`.
   - Thus every abelianized Fox invariant (including signed monomial-orbit distance) fails to
     distinguish `secondDerivedTower m₁` from `secondDerivedTower m₂` or from `trivialPresentation 2`.

3. **Exact Closed-Form Parametric Non-Abelian Fox Determinants (`3m + 1` and `4m + 1`) & Complete
   Pairwise `s`-Stabilized Two-Sided Nielsen Separation Across `ℤ`**:
   - Because `S₃` and `A₄` are metabelian (`[[G, G], [G, G]] = {1}`), `c2Word = [[x, y], [x⁻¹, y⁻¹]]`
     lies in `ker repS3 ∩ ker repA4`, while its non-abelian Fox derivatives `permMat px * Φ_ρ(∂_x c2Word)`
     are non-zero **rank-1** integer matrices of trace `3` (on `S₃`) and `4` (on `A₄`).
   - Consequently, for **every integer `m : ℤ`**:
     `foxRepDet repS3 (secondDerivedTower m) = 3 * m + 1` and
     `foxRepDet repA4 (secondDerivedTower m) = 4 * m + 1`.
   - Since `|3 * m₁ + 1| = |3 * m₂ + 1| ↔ m₁ = m₂` over **all** `m₁, m₂ ∈ ℤ`, the `s`-stabilized
     presentations `{stabilizeIter s (secondDerivedTower m) | m : ℤ}` form an infinite family of
     pairwise `TwoSidedNielsenEquiv`-inequivalent classes inside a single rank-2 `ACTrivial` and
     `foxJacobianAb = I₂` fiber for **every** `s : ℕ`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: The Infinite Metabelian-Blind `ACTrivial` Tower `secondDerivedTower m` -/

/-- The basic nontrivial double commutator `[[x, y], [x⁻¹, y⁻¹]] ∈ [[F₂, F₂], [F₂, F₂]]`. -/
def c2Word : FreeGroup (Fin 2) :=
  commFG (commFG genX genY) (commFG genX⁻¹ genY⁻¹)

/-- Parametric metabelian-blind balanced rank-2 tower `![x · c2Word^m, y]` (`m : ℤ`). -/
def secondDerivedTower (m : ℤ) : BalancedPresentation 2 :=
  ![genX * c2Word ^ m, genY]

lemma secondDerivedTower_one_eq :
    secondDerivedTower 1 = secondDerivedBlindPresentation := by
  funext i
  fin_cases i <;> simp [secondDerivedTower, secondDerivedBlindPresentation, c2Word]

/-- Homomorphism `F₂ →* F₂` killing `genY` (`x ↦ x, y ↦ 1`). -/
noncomputable def killGenY : FreeGroup (Fin 2) →* FreeGroup (Fin 2) :=
  liftTwo genX 1

private lemma acEquiv_mul_killGenY :
    ∀ (w u : FreeGroup (Fin 2)), ACEquiv ![u * w, genY] ![u * killGenY w, genY] := by
  intro w
  induction w using FreeGroup.induction_on with
  | one =>
    intro u; simp; exact .refl _
  | of i =>
    intro u
    fin_cases i
    · change ACEquiv ![u * genX, genY] ![u * killGenY genX, genY]
      dsimp only [killGenY]; rw [liftTwo_genX]; exact .refl _
    · change ACEquiv ![u * genY, genY] ![u * killGenY genY, genY]
      dsimp only [killGenY]; rw [liftTwo_genY, mul_one]
      have hStep := acEquiv_mulRightInv ![u * genY, genY] (i := 0) (j := 1) (by decide)
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hStep
      have hUpd : updateRelator ![u * genY, genY] 0 ((u * genY) * genY⁻¹) = ![u, genY] := by
        funext k; fin_cases k <;> simp [updateRelator]
      rw [hUpd] at hStep
      exact hStep
  | inv_of i _ =>
    intro u
    fin_cases i
    · change ACEquiv ![u * genX⁻¹, genY] ![u * killGenY genX⁻¹, genY]
      rw [map_inv]; dsimp only [killGenY]; rw [liftTwo_genX]; exact .refl _
    · change ACEquiv ![u * genY⁻¹, genY] ![u * killGenY genY⁻¹, genY]
      rw [map_inv]; dsimp only [killGenY]; rw [liftTwo_genY, inv_one, mul_one]
      have hStep : ACEquiv ![u * genY⁻¹, genY]
          (updateRelator ![u * genY⁻¹, genY] 0 ((u * genY⁻¹) * genY)) :=
        .single (.mulRight _ 0 1 (by decide))
      have hUpd : updateRelator ![u * genY⁻¹, genY] 0 ((u * genY⁻¹) * genY) = ![u, genY] := by
        funext k; fin_cases k <;> simp [updateRelator]
      rw [hUpd] at hStep
      exact hStep
  | mul w₁ w₂ ih₁ ih₂ =>
    intro u
    rw [map_mul, ← mul_assoc u w₁ w₂]
    refine (ih₂ (u * w₁)).trans ?_
    let k₂ := killGenY w₂
    have hConj1 : ACEquiv ![u * w₁ * k₂, genY] ![k₂ * u * w₁, genY] := by
      have h := acEquiv_conjWord ![u * w₁ * k₂, genY] 0 k₂
      dsimp only [Matrix.cons_val_zero] at h
      have hEq : updateRelator ![u * w₁ * k₂, genY] 0 (k₂ * (u * w₁ * k₂) * k₂⁻¹) =
          ![k₂ * u * w₁, genY] := by
        funext r; fin_cases r
        · simp only [Fin.zero_eta, updateRelator_same, Matrix.cons_val_zero]; group
        · simp [updateRelator]
      rwa [hEq] at h
    have hConj2 : ACEquiv ![k₂ * u * killGenY w₁, genY] ![u * (killGenY w₁ * k₂), genY] := by
      have h := acEquiv_conjWord ![k₂ * u * killGenY w₁, genY] 0 k₂⁻¹
      dsimp only [Matrix.cons_val_zero] at h
      have hEq : updateRelator ![k₂ * u * killGenY w₁, genY] 0
          (k₂⁻¹ * (k₂ * u * killGenY w₁) * (k₂⁻¹)⁻¹) = ![u * (killGenY w₁ * k₂), genY] := by
        funext r; fin_cases r
        · simp only [Fin.zero_eta, updateRelator_same, Matrix.cons_val_zero]; group
        · simp [updateRelator]
      rwa [hEq] at h
    exact hConj1.trans ((ih₁ (k₂ * u)).trans hConj2)

/-- **Unconditional Rank-2 `ACTrivial` of `secondDerivedTower m` for Every Integer `m : ℤ`**. -/
theorem acTrivial_secondDerivedTower (m : ℤ) :
    ACTrivial (secondDerivedTower m) := by
  have hKillC2 : killGenY c2Word = 1 := by
    dsimp only [c2Word, commFG, killGenY]
    simp only [map_mul, map_inv, liftTwo_genX, liftTwo_genY]
    group
  have hStep := acEquiv_mul_killGenY (c2Word ^ m) genX
  rw [map_zpow, hKillC2, one_zpow, mul_one] at hStep
  have hTriv : (![genX, genY] : BalancedPresentation 2) = trivialPresentation 2 := by
    funext i; fin_cases i <;> rfl
  rw [hTriv] at hStep
  exact hStep

/-! ### Section 2: Total Abelianized Fox Blindness Across All `m : ℤ` -/

lemma foxDerivAb_zpow_of_zero {r : ℕ} (j : Fin r) {w : FreeGroup (Fin r)}
    (hDer : foxDerivAb j w = 0) (m : ℤ) :
    foxDerivAb j (w ^ m) = 0 := by
  have hNat : ∀ n : ℕ, foxDerivAb j (w ^ n) = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, foxDerivAb_mul, ih, hDer, mul_zero, add_zero]
  cases m with
  | ofNat n =>
    change foxDerivAb j (w ^ n) = 0
    exact hNat n
  | negSucc n =>
    rw [zpow_negSucc, foxDerivAb_inv, hNat (n + 1), mul_zero, neg_zero]

theorem foxJacobianAb_secondDerivedTower (m : ℤ) :
    foxJacobianAb (secondDerivedTower m) = 1 := by
  have hDer : ∀ j : Fin 2, foxDerivAb j (c2Word ^ m) = 0 := fun j =>
    foxDerivAb_zpow_of_zero j
      (foxDerivAb_commFG_of_abOf_eq_one j (abOf_commFG _ _) (abOf_commFG _ _)) m
  refine Matrix.ext fun i j => ?_
  change foxDerivAb j (secondDerivedTower m i) = (1 : Matrix (Fin 2) (Fin 2) _) i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, secondDerivedTower, Matrix.cons_val_zero, foxDerivAb_mul,
      hDer, mul_zero, add_zero]
    simp [genX, foxDerivAb_of]
  · simp only [Fin.zero_eta, Fin.mk_one, secondDerivedTower, Matrix.cons_val_zero, foxDerivAb_mul,
      hDer, mul_zero, add_zero]
    simp [genX, foxDerivAb_of]
  · simp [Fin.zero_eta, Fin.mk_one, secondDerivedTower, genY, foxDerivAb_of]
  · simp [Fin.mk_one, secondDerivedTower, genY, foxDerivAb_of]

theorem foxDetAb_secondDerivedTower (m : ℤ) :
    foxDetAb (secondDerivedTower m) = 1 := by
  unfold foxDetAb
  rw [foxJacobianAb_secondDerivedTower, Matrix.det_one]

/-! ### Section 3: Closed-Form Parametric Non-Abelian Fox Determinants (`3m + 1`, `4m + 1`) -/

/-- General non-abelian representation power rule on `ker ρ`: whenever `ρ w = 1`,
`Φ_ρ(∂_j (w^m)) = m · Φ_ρ(∂_j w)` for every integer `m : ℤ`. -/
theorem foxRepRingHom_foxDeriv_zpow_of_eq_one {r d : ℕ}
    (ρ : FreeGroup (Fin r) →* Equiv.Perm (Fin d)) (j : Fin r)
    {w : FreeGroup (Fin r)} (hw : ρ w = 1) (m : ℤ) :
    foxRepRingHom ρ (foxDeriv j (w ^ m)) =
      (m : Matrix (Fin d) (Fin d) ℤ) * foxRepRingHom ρ (foxDeriv j w) := by
  let D := foxRepRingHom ρ (foxDeriv j w)
  have hNat : ∀ n : ℕ, foxRepRingHom ρ (foxDeriv j (w ^ n)) =
      (n : Matrix (Fin d) (Fin d) ℤ) * D := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, foxDeriv_mul, map_add, map_mul, foxRepRingHom_fgOf, map_pow, hw, one_pow,
        permMat_one, one_mul, ih]
      push_cast
      rw [add_one_mul]
  cases m with
  | ofNat n =>
    simpa using hNat n
  | negSucc n =>
    rw [zpow_negSucc, foxDeriv_inv, map_neg, map_mul, foxRepRingHom_fgOf, map_inv, map_pow, hw,
      one_pow, inv_one, permMat_one, one_mul, hNat (n + 1)]
    push_cast
    rw [neg_mul]

private def wc2 : WordTwo :=
  [letX, letY, letXi, letYi, letXi, letYi, letX, letY, letY, letX, letYi, letXi,
   letYi, letXi, letY, letX]

private lemma ew_wc2 : evalWord wc2 = c2Word := by
  change (genX * (genY * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genY *
    (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY * (genX * 1)))))))))))))))) = _
  dsimp only [c2Word, commFG]
  group

private def n3Mat : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2, -4, 2; -1, 2, -1; -1, 2, -1]

private def n4Mat : Matrix (Fin 4) (Fin 4) ℤ :=
  !![2, -2, 2, -2; -2, 2, -2, 2; 0, 0, 0, 0; 0, 0, 0, 0]

private def checkMatEq {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ) : Bool :=
  (List.finRange d).all fun i => (List.finRange d).all fun j => decide (A i j = B i j)

private lemma mat_eq_of_checkMatEq {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ}
    (h : checkMatEq A B = true) : A = B := by
  refine Matrix.ext fun i j => ?_
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp hi j (List.mem_finRange j))

private def splitTwoIdx (d : ℕ) : Fin d ⊕ Fin d ≃ Fin 2 × Fin d where
  toFun
    | Sum.inl a => (0, a)
    | Sum.inr a => (1, a)
  invFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  left_inv
    | Sum.inl a => rfl
    | Sum.inr a => rfl
  right_inv := fun ⟨i, a⟩ => by fin_cases i <;> rfl

private lemma foxRepDet_secondDerivedTower_eq_topLeft {d : ℕ}
    (ρ : FreeGroup (Fin 2) →* Equiv.Perm (Fin d)) (m : ℤ) :
    foxRepDet ρ (secondDerivedTower m) =
      (foxRepRingHom ρ (foxDeriv 0 (secondDerivedTower m 0))).det := by
  unfold foxRepDet
  rw [← Matrix.det_reindex_self (splitTwoIdx d).symm (foxRepMatrix ρ (secondDerivedTower m))]
  let A := foxRepRingHom ρ (foxDeriv 0 (secondDerivedTower m 0))
  let B := foxRepRingHom ρ (foxDeriv 1 (secondDerivedTower m 0))
  have hBlock :
      Matrix.reindex (splitTwoIdx d).symm (splitTwoIdx d).symm
          (foxRepMatrix ρ (secondDerivedTower m)) =
        Matrix.fromBlocks A B 0 1 := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | a <;> rcases y with b | b
    · rfl
    · rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      change foxRepRingHom ρ (foxDeriv 0 genY) a b = 0
      simp [genY, foxDeriv_of]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₂₂]
      change foxRepRingHom ρ (foxDeriv 1 genY) a b = (1 : Matrix (Fin d) (Fin d) ℤ) a b
      simp [genY, foxDeriv_of]
  rw [hBlock, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- **Exact Closed-Form `S₃` Non-Abelian Fox Determinant Law on `secondDerivedTower m`**:
`foxRepDet repS3 (secondDerivedTower m) = 3 * m + 1` for **every integer `m : ℤ`**. -/
theorem foxRepDet_repS3_secondDerivedTower (m : ℤ) :
    foxRepDet repS3 (secondDerivedTower m) = 3 * m + 1 := by
  rw [foxRepDet_secondDerivedTower_eq_topLeft]
  have hc2 : repS3 c2Word = 1 := by
    rw [← ew_wc2, permRepTwo_evalWord]
    exact perm_eq_one_of_checkPermIsOne (by decide +kernel)
  have hN3 : permMat pxS3 * foxRepRingHom repS3 (foxDeriv 0 c2Word) = n3Mat := by
    rw [← ew_wc2, foxRepRingHom_foxDeriv_evalWord]
    exact mat_eq_of_checkMatEq (by decide +kernel)
  dsimp only [secondDerivedTower, Matrix.cons_val_zero]
  rw [foxDeriv_mul, map_add, map_mul, foxRepRingHom_fgOf,
    foxRepRingHom_foxDeriv_zpow_of_eq_one repS3 0 hc2 m]
  have hGenX : foxRepRingHom repS3 (foxDeriv 0 genX) = 1 := by
    simp [genX, foxDeriv_of]
  have hPx : repS3 genX = pxS3 := by simp [genX]
  have hComm : permMat pxS3 * ((m : Matrix (Fin 3) (Fin 3) ℤ) *
      foxRepRingHom repS3 (foxDeriv 0 c2Word)) =
      (m : Matrix (Fin 3) (Fin 3) ℤ) * (permMat pxS3 * foxRepRingHom repS3 (foxDeriv 0 c2Word)) := by
    have hC : permMat pxS3 * (m : Matrix (Fin 3) (Fin 3) ℤ) =
        (m : Matrix (Fin 3) (Fin 3) ℤ) * permMat pxS3 := by
      refine Matrix.ext fun a b => ?_
      simp [Matrix.mul_apply, Matrix.intCast_apply, mul_comm]
    rw [← mul_assoc, hC, mul_assoc]
  rw [hGenX, hPx, hComm, hN3]
  have hM3 : (1 + (m : Matrix (Fin 3) (Fin 3) ℤ) * n3Mat) =
      !![1 + 2 * m, -4 * m, 2 * m; -m, 1 + 2 * m, -m; -m, 2 * m, 1 - m] := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;>
      · simp [n3Mat, Matrix.mul_apply, Matrix.intCast_apply]
        try ring
  rw [hM3, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private def splitFourIdx : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inl 1
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- **Exact Closed-Form `A₄` Non-Abelian Fox Determinant Law on `secondDerivedTower m`**:
`foxRepDet repA4 (secondDerivedTower m) = 4 * m + 1` for **every integer `m : ℤ`**. -/
theorem foxRepDet_repA4_secondDerivedTower (m : ℤ) :
    foxRepDet repA4 (secondDerivedTower m) = 4 * m + 1 := by
  rw [foxRepDet_secondDerivedTower_eq_topLeft]
  have hc2 : repA4 c2Word = 1 := by
    rw [← ew_wc2, permRepTwo_evalWord]
    exact perm_eq_one_of_checkPermIsOne (by decide +kernel)
  have hN4 : permMat pxA4 * foxRepRingHom repA4 (foxDeriv 0 c2Word) = n4Mat := by
    rw [← ew_wc2, foxRepRingHom_foxDeriv_evalWord]
    exact mat_eq_of_checkMatEq (by decide +kernel)
  dsimp only [secondDerivedTower, Matrix.cons_val_zero]
  rw [foxDeriv_mul, map_add, map_mul, foxRepRingHom_fgOf,
    foxRepRingHom_foxDeriv_zpow_of_eq_one repA4 0 hc2 m]
  have hGenX : foxRepRingHom repA4 (foxDeriv 0 genX) = 1 := by
    simp [genX, foxDeriv_of]
  have hPx : repA4 genX = pxA4 := by simp [genX]
  have hComm : permMat pxA4 * ((m : Matrix (Fin 4) (Fin 4) ℤ) *
      foxRepRingHom repA4 (foxDeriv 0 c2Word)) =
      (m : Matrix (Fin 4) (Fin 4) ℤ) * (permMat pxA4 * foxRepRingHom repA4 (foxDeriv 0 c2Word)) := by
    have hC : permMat pxA4 * (m : Matrix (Fin 4) (Fin 4) ℤ) =
        (m : Matrix (Fin 4) (Fin 4) ℤ) * permMat pxA4 := by
      refine Matrix.ext fun a b => ?_
      simp [Matrix.mul_apply, Matrix.intCast_apply, mul_comm]
    rw [← mul_assoc, hC, mul_assoc]
  rw [hGenX, hPx, hComm, hN4]
  rw [← Matrix.det_reindex_self splitFourIdx.symm (1 + (m : Matrix (Fin 4) (Fin 4) ℤ) * n4Mat)]
  let TL : Matrix (Fin 2) (Fin 2) ℤ := !![1 + 2 * m, -2 * m; -2 * m, 1 + 2 * m]
  let TR : Matrix (Fin 2) (Fin 2) ℤ := !![2 * m, -2 * m; -2 * m, 2 * m]
  have hBlk : Matrix.reindex splitFourIdx.symm splitFourIdx.symm
      (1 + (m : Matrix (Fin 4) (Fin 4) ℤ) * n4Mat) =
      Matrix.fromBlocks TL TR 0 1 := by
    refine Matrix.ext fun x y => ?_
    rcases x with i | i <;> rcases y with j | j <;>
      fin_cases i <;> fin_cases j <;>
      · simp [n4Mat, TL, TR, splitFourIdx, Matrix.mul_apply, Matrix.intCast_apply]
        try ring
  rw [hBlk, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, Matrix.det_fin_two]
  dsimp only [TL]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **Complete Pairwise `s`-Stabilized Two-Sided Nielsen Separation Across All `m₁ ≠ m₂ ∈ ℤ`
Inside the Single Rank-2 `ACTrivial` and `foxJacobianAb = I₂` Fiber**:
For all integers `m₁ ≠ m₂` and every stabilization depth `s : ℕ`:
1. Both `secondDerivedTower m₁` and `secondDerivedTower m₂` are `ACTrivial` in rank 2 with
   `foxJacobianAb = 1` and `foxDetAb = 1`;
2. Yet `stabilizeIter s (secondDerivedTower m₁)` and `stabilizeIter s (secondDerivedTower m₂)` are
   **never** `TwoSidedNielsenEquiv`, so every `ACPath` between them in rank `2 + s` requires
   `1 ≤ numAC3Steps path`! -/
theorem infinite_metabelian_blind_fiber_pairwise_nielsen_separated :
    (∀ m : ℤ, ACTrivial (secondDerivedTower m) ∧
      foxJacobianAb (secondDerivedTower m) = 1 ∧
      foxDetAb (secondDerivedTower m) = 1 ∧
      foxRepDet repS3 (secondDerivedTower m) = 3 * m + 1 ∧
      foxRepDet repA4 (secondDerivedTower m) = 4 * m + 1) ∧
    (∀ {m₁ m₂ : ℤ}, m₁ ≠ m₂ → ∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s (secondDerivedTower m₁))
          (stabilizeIter s (secondDerivedTower m₂))) ∧
    (∀ {m₁ m₂ : ℤ}, m₁ ≠ m₂ → ∀ (s : ℕ)
      (path : ACPath (stabilizeIter s (secondDerivedTower m₁))
          (stabilizeIter s (secondDerivedTower m₂))),
      1 ≤ numAC3Steps path) := by
  have hSep : ∀ {m₁ m₂ : ℤ}, m₁ ≠ m₂ → ∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s (secondDerivedTower m₁))
          (stabilizeIter s (secondDerivedTower m₂)) := by
    intro m₁ m₂ hNe s hN
    have hEq := natAbs_foxRepDet_twoSidedNielsenEquiv (extendPermRepIter s repS3) hN
    rw [foxRepDet_stabilizeIter, foxRepDet_stabilizeIter,
      foxRepDet_repS3_secondDerivedTower, foxRepDet_repS3_secondDerivedTower] at hEq
    have hSq : (3 * m₁ + 1) = (3 * m₂ + 1) ∨ (3 * m₁ + 1) = -(3 * m₂ + 1) :=
      Int.natAbs_eq_natAbs_iff.mp hEq
    omega
  exact ⟨fun m => ⟨acTrivial_secondDerivedTower m, foxJacobianAb_secondDerivedTower m,
      foxDetAb_secondDerivedTower m, foxRepDet_repS3_secondDerivedTower m,
      foxRepDet_repA4_secondDerivedTower m⟩,
    hSep, fun hNe s path => one_le_numAC3Steps_of_not_twoSidedNielsenEquiv (hSep hNe s) path⟩

end TruthMines.AndrewsCurtisConjecture
