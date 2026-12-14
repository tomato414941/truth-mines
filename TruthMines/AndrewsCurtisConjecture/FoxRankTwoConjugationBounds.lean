import TruthMines.AndrewsCurtisConjecture.FoxStabilizedNielsenInvariance

/-!
# Quantitative Rank-2 `AC3` Conjugation-Work Bounds and Coordinate Newton-Polygon Span Invariance

Establishes two complementary Fox-Jacobian invariants separating rank-2 Andrews–Curtis moves and
two-sided stabilized Nielsen moves:

1. **Quantitative Rank-2 `AC3` Conjugation-Work Inequality
   (`l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork`)**:
   In `FreeGroup (Fin 2)`, `AC1` inversions and `AC2` multiplications change `l1Norm (foxDetAb P)`
   by `0`, while a single-generator `AC3` conjugation `conjGen i k sgn` changes `l1Norm (foxDetAb P)`
   by at most `2 * l1Norm (foxDerivAb (otherFin2 k) (P (otherFin2 i)))`. Consequently, every
   rank-2 `ACPath P (applyAut φ (trivialPresentation 2))` must accumulate passive-relator `AC3`
   Fox-derivative work `ac3FoxWork path` satisfying `l1Norm (foxDetAb P) ≤ 1 + 2 * ac3FoxWork path`.
2. **Coordinate Newton-Polygon Span Invariance Under Stabilized Two-Sided Nielsen Moves
   (`newtonSpan_stabilizeIter`, `newtonSpan_foxDetAb_twoSidedNielsenEquiv`)**:
   For each generator axis `c : Fin r`, the Newton-polygon width `newtonSpan c (foxDetAb P)` is
   invariant under all `TwoSidedNielsenEquiv` moves (`invert`, `mulRight`, `mulLeft`, `permSlots`)
   and under `s`-fold stabilization `stabilizeIter s`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-- Complement index `0 ↔ 1` in `Fin 2`. -/
def otherFin2 : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

/-- Explicit `2 × 2` formula for `foxDetAb P` in `FreeGroup (Fin 2)`. -/
lemma foxDetAb_two (P : BalancedPresentation 2) :
    foxDetAb P =
      foxDerivAb 0 (P 0) * foxDerivAb 1 (P 1) -
        foxDerivAb 1 (P 0) * foxDerivAb 0 (P 1) := by
  unfold foxDetAb
  rw [Matrix.det_fin_two]
  rfl

lemma l1Norm_one_sub_abOf_mul_le {r : ℕ} (u : FreeGroup (Fin r)) (h : AbGroupRing r) :
    l1Norm ((1 - abOf u) * h) ≤ 2 * l1Norm h := by
  rw [sub_mul, one_mul]
  calc
    l1Norm (h - abOf u * h) ≤ l1Norm h + l1Norm (abOf u * h) := l1Norm_sub_le h (abOf u * h)
    _ = l1Norm h + l1Norm h := by
      rw [abOf_eq_single, l1Norm_single_unit_mul (abHom r u) (ε := 1) rfl h]
    _ = 2 * l1Norm h := by omega

lemma foxDerivAb_signedGen {r : ℕ} (j k : Fin r) (sgn : Bool) :
    foxDerivAb j (signedGen k sgn) =
      if k = j then
        (if sgn then (1 : AbGroupRing r) else -abOf (FreeGroup.of k)⁻¹)
      else 0 := by
  cases sgn
  · change foxDerivAb j (FreeGroup.of k)⁻¹ = if k = j then -abOf (FreeGroup.of k)⁻¹ else 0
    rw [foxDerivAb_inv, foxDerivAb_of]
    by_cases hkj : k = j
    · subst hkj; simp [-abOf_eq_single]
    · simp [hkj]
  · simp [signedGen, foxDerivAb_of]

lemma l1Norm_foxDerivAb_signedGen_mul_eq {r : ℕ} (k : Fin r) (sgn : Bool) (h : AbGroupRing r) :
    l1Norm (foxDerivAb k (signedGen k sgn) * h) = l1Norm h := by
  rw [foxDerivAb_signedGen]
  simp only [↓reduceIte]
  cases sgn
  · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, l1Norm_neg]
    rw [abOf_eq_single]
    exact l1Norm_single_unit_mul (abHom r (FreeGroup.of k)⁻¹) (ε := 1) rfl h
  · simp

/-- Exact rank-2 `AC3` step bound on `l1Norm (foxDetAb P)`: conjugating slot `i` by `signedGen k sgn`
changes `l1Norm (foxDetAb P)` by at most `2 * l1Norm (foxDerivAb (otherFin2 k) (P (otherFin2 i)))`. -/
theorem l1Norm_foxDetAb_conjGen_two_le (P : BalancedPresentation 2)
    (i k : Fin 2) (sgn : Bool) :
    l1Norm (foxDetAb P) ≤
      l1Norm (foxDetAb (updateRelator P i
        (signedGen k sgn * P i * (signedGen k sgn)⁻¹))) +
      2 * l1Norm (foxDerivAb (otherFin2 k) (P (otherFin2 i))) := by
  fin_cases i <;> fin_cases k
  · -- i = 0, k = 0
    dsimp only [otherFin2]
    let g := signedGen (0 : Fin 2) sgn
    let Q := updateRelator P 0 (g * P 0 * g⁻¹)
    have hDet :
        abOf g * foxDetAb P =
          foxDetAb Q - (1 - abOf (P 0)) * (foxDerivAb 0 g * foxDerivAb 1 (P 1)) := by
      have hQ0 : Q 0 = g * P 0 * g⁻¹ := updateRelator_same P 0 _
      have hQ1 : Q 1 = P 1 := updateRelator_other P _ (by decide)
      have hDg1 : foxDerivAb 1 g = 0 := by
        dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 0), foxDerivAb_conj 1 g (P 0), hDg1]
      ring
    have hNormLHS : l1Norm (abOf g * foxDetAb P) = l1Norm (foxDetAb P) := by
      rw [abOf_eq_single]; exact l1Norm_single_unit_mul _ (ε := 1) rfl _
    rw [← hNormLHS, hDet]
    calc
      l1Norm (foxDetAb Q - (1 - abOf (P 0)) * (foxDerivAb 0 g * foxDerivAb 1 (P 1)))
        ≤ l1Norm (foxDetAb Q) +
            l1Norm ((1 - abOf (P 0)) * (foxDerivAb 0 g * foxDerivAb 1 (P 1))) :=
          l1Norm_sub_le _ _
      _ ≤ l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 0 g * foxDerivAb 1 (P 1)) :=
          Nat.add_le_add_left (l1Norm_one_sub_abOf_mul_le _ _) _
      _ = l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 1 (P 1)) := by
          dsimp only [g]
          rw [l1Norm_foxDerivAb_signedGen_mul_eq (0 : Fin 2) sgn]
  · -- i = 0, k = 1
    dsimp only [otherFin2]
    let g := signedGen (1 : Fin 2) sgn
    let Q := updateRelator P 0 (g * P 0 * g⁻¹)
    have hDet :
        abOf g * foxDetAb P =
          foxDetAb Q + (1 - abOf (P 0)) * (foxDerivAb 1 g * foxDerivAb 0 (P 1)) := by
      have hQ0 : Q 0 = g * P 0 * g⁻¹ := updateRelator_same P 0 _
      have hQ1 : Q 1 = P 1 := updateRelator_other P _ (by decide)
      have hDg0 : foxDerivAb 0 g = 0 := by
        dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 0), foxDerivAb_conj 1 g (P 0), hDg0]
      ring
    have hNormLHS : l1Norm (abOf g * foxDetAb P) = l1Norm (foxDetAb P) := by
      rw [abOf_eq_single]; exact l1Norm_single_unit_mul _ (ε := 1) rfl _
    rw [← hNormLHS, hDet]
    calc
      l1Norm (foxDetAb Q + (1 - abOf (P 0)) * (foxDerivAb 1 g * foxDerivAb 0 (P 1)))
        ≤ l1Norm (foxDetAb Q) +
            l1Norm ((1 - abOf (P 0)) * (foxDerivAb 1 g * foxDerivAb 0 (P 1))) :=
          l1Norm_add_le _ _
      _ ≤ l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 1 g * foxDerivAb 0 (P 1)) :=
          Nat.add_le_add_left (l1Norm_one_sub_abOf_mul_le _ _) _
      _ = l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 0 (P 1)) := by
          dsimp only [g]
          rw [l1Norm_foxDerivAb_signedGen_mul_eq (1 : Fin 2) sgn]
  · -- i = 1, k = 0
    dsimp only [otherFin2]
    let g := signedGen (0 : Fin 2) sgn
    let Q := updateRelator P 1 (g * P 1 * g⁻¹)
    have hDet :
        abOf g * foxDetAb P =
          foxDetAb Q + (1 - abOf (P 1)) * (foxDerivAb 0 g * foxDerivAb 1 (P 0)) := by
      have hQ1 : Q 1 = g * P 1 * g⁻¹ := updateRelator_same P 1 _
      have hQ0 : Q 0 = P 0 := updateRelator_other P _ (by decide)
      have hDg1 : foxDerivAb 1 g = 0 := by
        dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 1), foxDerivAb_conj 1 g (P 1), hDg1]
      ring
    have hNormLHS : l1Norm (abOf g * foxDetAb P) = l1Norm (foxDetAb P) := by
      rw [abOf_eq_single]; exact l1Norm_single_unit_mul _ (ε := 1) rfl _
    rw [← hNormLHS, hDet]
    calc
      l1Norm (foxDetAb Q + (1 - abOf (P 1)) * (foxDerivAb 0 g * foxDerivAb 1 (P 0)))
        ≤ l1Norm (foxDetAb Q) +
            l1Norm ((1 - abOf (P 1)) * (foxDerivAb 0 g * foxDerivAb 1 (P 0))) :=
          l1Norm_add_le _ _
      _ ≤ l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 0 g * foxDerivAb 1 (P 0)) :=
          Nat.add_le_add_left (l1Norm_one_sub_abOf_mul_le _ _) _
      _ = l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 1 (P 0)) := by
          dsimp only [g]
          rw [l1Norm_foxDerivAb_signedGen_mul_eq (0 : Fin 2) sgn]
  · -- i = 1, k = 1
    dsimp only [otherFin2]
    let g := signedGen (1 : Fin 2) sgn
    let Q := updateRelator P 1 (g * P 1 * g⁻¹)
    have hDet :
        abOf g * foxDetAb P =
          foxDetAb Q - (1 - abOf (P 1)) * (foxDerivAb 1 g * foxDerivAb 0 (P 0)) := by
      have hQ1 : Q 1 = g * P 1 * g⁻¹ := updateRelator_same P 1 _
      have hQ0 : Q 0 = P 0 := updateRelator_other P _ (by decide)
      have hDg0 : foxDerivAb 0 g = 0 := by
        dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 1), foxDerivAb_conj 1 g (P 1), hDg0]
      ring
    have hNormLHS : l1Norm (abOf g * foxDetAb P) = l1Norm (foxDetAb P) := by
      rw [abOf_eq_single]; exact l1Norm_single_unit_mul _ (ε := 1) rfl _
    rw [← hNormLHS, hDet]
    calc
      l1Norm (foxDetAb Q - (1 - abOf (P 1)) * (foxDerivAb 1 g * foxDerivAb 0 (P 0)))
        ≤ l1Norm (foxDetAb Q) +
            l1Norm ((1 - abOf (P 1)) * (foxDerivAb 1 g * foxDerivAb 0 (P 0))) :=
          l1Norm_sub_le _ _
      _ ≤ l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 1 g * foxDerivAb 0 (P 0)) :=
          Nat.add_le_add_left (l1Norm_one_sub_abOf_mul_le _ _) _
      _ = l1Norm (foxDetAb Q) + 2 * l1Norm (foxDerivAb 0 (P 0)) := by
          dsimp only [g]
          rw [l1Norm_foxDerivAb_signedGen_mul_eq (1 : Fin 2) sgn]

/-- Type-valued path of elementary rank-`r` Andrews–Curtis steps (`ACStep`), allowing quantitative
accounting of `AC3` conjugation work along arbitrary derivations. -/
inductive ACPath {r : ℕ} : BalancedPresentation r → BalancedPresentation r → Type
  | refl (P : BalancedPresentation r) : ACPath P P
  | invert {P Q : BalancedPresentation r} (i : Fin r)
      (rest : ACPath (updateRelator P i (P i)⁻¹) Q) : ACPath P Q
  | mulRight {P Q : BalancedPresentation r} (i j : Fin r) (hij : i ≠ j)
      (rest : ACPath (updateRelator P i (P i * P j)) Q) : ACPath P Q
  | conjGen {P Q : BalancedPresentation r} (i k : Fin r) (sgn : Bool)
      (rest : ACPath (updateRelator P i
        (signedGen k sgn * P i * (signedGen k sgn)⁻¹)) Q) : ACPath P Q

/-- Every `ACEquiv P Q` witnesses a non-empty `ACPath P Q`. -/
lemma nonempty_acPath_of_acEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquiv P Q) : Nonempty (ACPath P Q) := by
  induction h with
  | refl _ => exact ⟨.refl _⟩
  | step hs _ ih =>
    rcases ih with ⟨rest⟩
    cases hs with
    | invert i => exact ⟨.invert i rest⟩
    | mulRight i j hij => exact ⟨.mulRight i j hij rest⟩
    | conjGen i k sgn => exact ⟨.conjGen i k sgn rest⟩

/-- Cumulative passive-relator Fox-derivative work across all `AC3` conjugation steps of a rank-2
`ACPath`: `AC1` and `AC2` contribute `0`, while `conjGen i k sgn` contributes
`l1Norm (foxDerivAb (otherFin2 k) (P (otherFin2 i)))`. -/
def ac3FoxWork : {P Q : BalancedPresentation 2} → ACPath P Q → ℕ
  | _, _, .refl _ => 0
  | _, _, .invert _ rest => ac3FoxWork rest
  | _, _, .mulRight _ _ _ rest => ac3FoxWork rest
  | P, _, .conjGen i k _ rest =>
    l1Norm (foxDerivAb (otherFin2 k) (P (otherFin2 i))) + ac3FoxWork rest

theorem l1Norm_foxDetAb_le_of_acPath {P Q : BalancedPresentation 2} (path : ACPath P Q) :
    l1Norm (foxDetAb P) ≤ l1Norm (foxDetAb Q) + 2 * ac3FoxWork path := by
  induction path with
  | refl _ => simp [ac3FoxWork]
  | @invert A B i _ ih =>
    have hInv := l1Norm_foxDetAb_twoSidedNielsenEquiv
      (.step (.invert A i) (.refl _))
    rw [hInv]
    simpa [ac3FoxWork] using ih
  | @mulRight A B i j hij _ ih =>
    have hMul := l1Norm_foxDetAb_twoSidedNielsenEquiv
      (.step (.mulRight A i j hij) (.refl _))
    rw [hMul]
    simpa [ac3FoxWork] using ih
  | @conjGen A B i k sgn _ ih =>
    have hStep := l1Norm_foxDetAb_conjGen_two_le A i k sgn
    dsimp only [ac3FoxWork]
    omega

/-- **Master Rank-2 `AC3` Conjugation-Work Lower Bound Theorem**:
Along **every** rank-2 `ACPath` from `P` to `applyAut φ (trivialPresentation 2)` (`∀ φ ∈ Aut(F₂)`),
`l1Norm (foxDetAb P) ≤ 1 + 2 * ac3FoxWork path`. -/
theorem l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork {P : BalancedPresentation 2}
    (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath P (applyAut φ (trivialPresentation 2))) :
    l1Norm (foxDetAb P) ≤ 1 + 2 * ac3FoxWork path := by
  have h := l1Norm_foxDetAb_le_of_acPath path
  rwa [l1Norm_foxDetAb_applyAut_trivialPresentation φ] at h

/-! ### Coordinate Newton-Polygon Span Invariance Under Stabilized Two-Sided Nielsen Moves -/

/-- Projection of `m : AbGroup r` onto its `c`-th integer exponent. -/
def abCoord {r : ℕ} (c : Fin r) (m : AbGroup r) : ℤ :=
  (Multiplicative.toAdd m : Fin r → ℤ) c

@[simp] lemma abCoord_mul {r : ℕ} (c : Fin r) (g x : AbGroup r) :
    abCoord c (g * x) = abCoord c g + abCoord c x := rfl

/-- Coordinate `c` Newton-polygon span `max_{m ∈ supp(f)} m_c - min_{m ∈ supp(f)} m_c` (or `0` if empty). -/
def newtonSpan {r : ℕ} (c : Fin r) (f : AbGroupRing r) : ℕ :=
  let coords : Finset ℤ := f.coeff.support.image (abCoord c)
  if h : coords.Nonempty then
    Int.toNat (coords.max' h - coords.min' h)
  else 0

lemma newtonSpan_of_support_image {r : ℕ} (c : Fin r) (f : AbGroupRing r)
    {S : Finset ℤ} (hEq : f.coeff.support.image (abCoord c) = S) :
    newtonSpan c f =
      if h : S.Nonempty then Int.toNat (S.max' h - S.min' h) else 0 := by
  unfold newtonSpan
  dsimp only
  subst hEq
  rfl

lemma newtonSpan_single_unit_mul {r : ℕ} (c : Fin r) (g : AbGroup r) {ε : ℤ}
    (hε : ε.natAbs = 1) (f : AbGroupRing r) :
    newtonSpan c (MonoidAlgebra.single g ε * f) = newtonSpan c f := by
  classical
  have hεNe : ε ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hSupp :
      (MonoidAlgebra.single g ε * f).coeff.support =
        f.coeff.support.image fun x => g * x := by
    ext y
    simp only [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro hy
      refine ⟨g⁻¹ * y, ?_, mul_inv_cancel_left g y⟩
      intro hZero; apply hy
      rw [coeff_single_mul_group, hZero, mul_zero]
    · rintro ⟨x, hx, rfl⟩
      rw [coeff_single_mul_group, inv_mul_cancel_left]
      exact mul_ne_zero hεNe hx
  let S : Finset ℤ := f.coeff.support.image (abCoord c)
  let shift : ℤ → ℤ := fun z => abCoord c g + z
  have hImgEq :
      (MonoidAlgebra.single g ε * f).coeff.support.image (abCoord c) =
        S.image shift := by
    rw [hSupp, Finset.image_image]
    dsimp only [S, shift]
    rw [Finset.image_image]
    rfl
  rw [newtonSpan_of_support_image c _ hImgEq, newtonSpan_of_support_image c f rfl]
  by_cases hS : S.Nonempty
  · have hS' : (S.image shift).Nonempty := hS.image shift
    rw [dite_eq_left hS', dite_eq_left hS]
    have hMax : (S.image shift).max' hS' = abCoord c g + S.max' hS := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        dsimp only [shift]
        have := Finset.le_max' S z hz
        omega
      · refine Finset.le_max' _ _ (Finset.mem_image_of_mem shift (Finset.max'_mem S hS))
    have hMin : (S.image shift).min' hS' = abCoord c g + S.min' hS := by
      apply le_antisymm
      · refine Finset.min'_le _ _ (Finset.mem_image_of_mem shift (Finset.min'_mem S hS))
      · refine Finset.le_min' _ _ _ fun y hy => ?_
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        dsimp only [shift]
        have := Finset.min'_le S z hz
        omega
    rw [hMax, hMin]
    dsimp only [S]; congr 1; omega
  · have hS' : ¬ (S.image shift).Nonempty := fun h => hS (Finset.Nonempty.of_image h)
    rw [dite_eq_right hS', dite_eq_right hS]

/-- **Two-Sided Nielsen Invariance of Coordinate Newton-Polygon Spans**:
`TwoSidedNielsenEquiv P Q → newtonSpan c (foxDetAb P) = newtonSpan c (foxDetAb Q)`. -/
theorem newtonSpan_foxDetAb_twoSidedNielsenEquiv {r : ℕ} (c : Fin r)
    {P Q : BalancedPresentation r} (h : TwoSidedNielsenEquiv P Q) :
    newtonSpan c (foxDetAb P) = newtonSpan c (foxDetAb Q) := by
  induction h with
  | refl _ => rfl
  | step hs _ ih =>
    obtain ⟨m, ε, hε, hDet⟩ := foxDetAb_twoSidedNielsenStep hs
    rw [← ih, hDet, newtonSpan_single_unit_mul c m hε]

/-- Embed coordinate `c : Fin r` into `Fin (r + s)` under `s`-fold stabilization. -/
def castIter : {r : ℕ} → (s : ℕ) → Fin r → Fin (r + s)
  | _, 0, c => c
  | _, s + 1, c => (castIter s c).castSucc

lemma newtonSpan_stabilizePresentation {r : ℕ} (c : Fin r) (P : BalancedPresentation r) :
    newtonSpan c.castSucc (foxDetAb (stabilizePresentation P)) =
      newtonSpan c (foxDetAb P) := by
  classical
  have hImg :
      (foxDetAb (stabilizePresentation P)).coeff.support.image (abCoord c.castSucc) =
        (foxDetAb P).coeff.support.image (abCoord c) := by
    rw [foxDetAb_stabilizePresentation]
    change (Finsupp.mapDomain (embedAbGroup r) (foxDetAb P).coeff).support.image
        (abCoord c.castSucc) = _
    rw [Finsupp.mapDomain_support_of_injective (embedAbGroup_injective r), Finset.image_image]
    have hFn : (abCoord c.castSucc ∘ embedAbGroup r) = abCoord c := by
      funext m; simp [abCoord, embedAbGroup]
    rw [hFn]
  rw [newtonSpan_of_support_image c.castSucc _ hImg, newtonSpan_of_support_image c _ rfl]

theorem newtonSpan_stabilizeIter {r : ℕ} (s : ℕ) (c : Fin r) (P : BalancedPresentation r) :
    newtonSpan (castIter s c) (foxDetAb (stabilizeIter s P)) =
      newtonSpan c (foxDetAb P) := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change newtonSpan (castIter k c).castSucc
      (foxDetAb (stabilizePresentation (stabilizeIter k P))) = _
    rw [newtonSpan_stabilizePresentation, ih]

end
end TruthMines.AndrewsCurtisConjecture
