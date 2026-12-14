import TruthMines.AndrewsCurtisConjecture.FoxFullCosetAndSymmetryObstructions

/-!
# Augmentation Determinant Invariance, Crowell–Fox Remainder Identities, and Unimodular `T(a, b; c, d)` Filtering

Bridges arbitrary-rank Fox free-differential calculus (`FoxFreeDifferentialCalculus`,
`FoxAbelianJacobian`, `FoxStabilizedNielsenInvariance`) with classical homology determinants and
Crowell–Fox ideal identities:

1. **Arbitrary-Rank Abelianized Fox Fundamental Identity & Rank-2 Crowell–Fox Remainder Laws**:
   - `ab_fox_fundamental_identity`: For every `r : ℕ` and `w : FreeGroup (Fin r)`,
     `∑ j : Fin r, foxDerivAb j w * (abOf (FreeGroup.of j) - 1) = abOf w - 1`.
   - `crowell_fox_genX_sub_one_mul_foxDetAb` & `crowell_fox_genY_sub_one_mul_foxDetAb`:
     For every balanced rank-2 presentation `P : BalancedPresentation 2`,
     `(abOf genX - 1) * foxDetAb P = (abOf (P 0) - 1) * foxDerivAb 1 (P 1) - (abOf (P 1) - 1) * foxDerivAb 1 (P 0)`
     and
     `(abOf genY - 1) * foxDetAb P = (abOf (P 1) - 1) * foxDerivAb 0 (P 0) - (abOf (P 0) - 1) * foxDerivAb 0 (P 1)`.

2. **Arbitrary-Rank `s`-Stabilized Full `ACEquiv` Invariance of `|(augHom r (foxDetAb P))|`**:
   - Under the augmentation ring homomorphism `augHom r : AbGroupRing r →+* ℤ` (`t_j ↦ 1`), the
     rank-`r` `AC3` conjugation defect `(1 - abOf (P i)) * foxDerivAb k g` vanishes identically.
   - Consequently, `(augHom r (foxDetAb P)).natAbs` is invariant under **all three** Andrews–Curtis
     moves (`AC1`, `AC2`, and `AC3`, i.e. full `ACEquiv`) and under arbitrary `s`-fold generator
     stabilization (`natAbs_augHom_foxDetAb_acEquiv`, `natAbs_augHom_foxDetAb_stabilizeIter`),
     satisfying `(augHom r f).natAbs ≤ l1Norm f` (`natAbs_augHom_le_l1Norm`) and equaling `1` on
     every free-group basis `applyAut φ (trivialPresentation r)`.

3. **Exact Augmentation Determinant Law `c * d - 4` and Complete Non-Unimodular `s`-Stabilized
   Obstruction Across the Four-Parameter Twisted Baumslag–Solitar Family `T(a, b; c, d)`**:
   - `augHom_foxDetAb_twistedBSTower`: For **all** integers `a b c d : ℤ`,
     `augHom 2 (foxDetAb (twistedBSTower a b c d)) = c * d - 4` (independent of `a` and `b`).
   - `not_acEquiv_stabilizeIter_twistedBSTower_of_det_ne_one`: Whenever `(c * d - 4).natAbs ≠ 1`
     (i.e. `c * d ∉ {3, 5}`), `twistedBSTower a b c d` is never `s`-stabilized `ACEquiv` to
     `applyAut φ (trivialPresentation (2 + s))` for any `s : ℕ`, algebraically isolating the
     unimodular sub-towers `c * d = 3` (containing `(c, d) = (3, 1)`, hence `X2 = T(1, 2; 3, 1)`
     and `X1 ~_{AC} T(2, 1; 3, 1)`) and `c * d = 5`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Abelianized Fox Fundamental Identity & Rank-2 Crowell–Fox Remainder Laws -/

/-- **Arbitrary-Rank Abelianized Fox Fundamental Identity**:
Projecting Fox's non-abelian Fundamental Identity (`fox_fundamental_identity`) to `ℤ[ℤ^r]` yields
`∑ j : Fin r, foxDerivAb j w * (abOf (FreeGroup.of j) - 1) = abOf w - 1`. -/
theorem ab_fox_fundamental_identity {r : ℕ} (w : FreeGroup (Fin r)) :
    (∑ j : Fin r, foxDerivAb j w * (abOf (FreeGroup.of j) - 1)) = abOf w - 1 := by
  have h := congrArg (abRingHom r) (fox_fundamental_identity w)
  simp only [map_sum, map_mul, map_sub, map_one, abRingHom_fgOf] at h
  exact h

private lemma crowell_fox_ring_x {R : Type} [CommRing R]
    (x1 y1 d00 d10 d01 d11 e0 e1 : R)
    (h0 : d00 * x1 + d10 * y1 = e0)
    (h1 : d01 * x1 + d11 * y1 = e1) :
    x1 * (d00 * d11 - d10 * d01) = e0 * d11 - e1 * d10 := by
  calc
    x1 * (d00 * d11 - d10 * d01)
      = (d00 * x1) * d11 - d10 * (d01 * x1) := by ring
    _ = (e0 - d10 * y1) * d11 - d10 * (e1 - d11 * y1) := by
        rw [← h0, ← h1]; ring
    _ = e0 * d11 - e1 * d10 := by ring

private lemma crowell_fox_ring_y {R : Type} [CommRing R]
    (x1 y1 d00 d10 d01 d11 e0 e1 : R)
    (h0 : d00 * x1 + d10 * y1 = e0)
    (h1 : d01 * x1 + d11 * y1 = e1) :
    y1 * (d00 * d11 - d10 * d01) = e1 * d00 - e0 * d01 := by
  calc
    y1 * (d00 * d11 - d10 * d01)
      = d00 * (d11 * y1) - (d10 * y1) * d01 := by ring
    _ = d00 * (e1 - d01 * x1) - (e0 - d00 * x1) * d01 := by
        rw [← h0, ← h1]; ring
    _ = e1 * d00 - e0 * d01 := by ring

/-- **Crowell–Fox First-Coordinate Remainder Identity (`(x - 1) · det J_ab(P)`)**:
For every balanced rank-2 presentation `P`, multiplying `foxDetAb P` by `abOf genX - 1` eliminates
all `x`-partial derivatives and expresses `(x - 1) det J_ab(P)` solely via `abOf (P i) - 1` and
`y`-partial derivatives. -/
theorem crowell_fox_genX_sub_one_mul_foxDetAb (P : BalancedPresentation 2) :
    (abOf genX - 1) * foxDetAb P =
      (abOf (P 0) - 1) * foxDerivAb 1 (P 1) - (abOf (P 1) - 1) * foxDerivAb 1 (P 0) := by
  have h0 := ab_fox_fundamental_identity (P 0)
  have h1 := ab_fox_fundamental_identity (P 1)
  rw [Fin.sum_univ_two] at h0 h1
  rw [foxDetAb_two]
  exact crowell_fox_ring_x
    (abOf (FreeGroup.of (0 : Fin 2)) - 1)
    (abOf (FreeGroup.of (1 : Fin 2)) - 1)
    (foxDerivAb 0 (P 0)) (foxDerivAb 1 (P 0))
    (foxDerivAb 0 (P 1)) (foxDerivAb 1 (P 1))
    (abOf (P 0) - 1) (abOf (P 1) - 1) h0 h1

/-- **Crowell–Fox Second-Coordinate Remainder Identity (`(y - 1) · det J_ab(P)`)**:
For every balanced rank-2 presentation `P`, multiplying `foxDetAb P` by `abOf genY - 1` eliminates
all `y`-partial derivatives and expresses `(y - 1) det J_ab(P)` solely via `abOf (P i) - 1` and
`x`-partial derivatives. -/
theorem crowell_fox_genY_sub_one_mul_foxDetAb (P : BalancedPresentation 2) :
    (abOf genY - 1) * foxDetAb P =
      (abOf (P 1) - 1) * foxDerivAb 0 (P 0) - (abOf (P 0) - 1) * foxDerivAb 0 (P 1) := by
  have h0 := ab_fox_fundamental_identity (P 0)
  have h1 := ab_fox_fundamental_identity (P 1)
  rw [Fin.sum_univ_two] at h0 h1
  rw [foxDetAb_two]
  exact crowell_fox_ring_y
    (abOf (FreeGroup.of (0 : Fin 2)) - 1)
    (abOf (FreeGroup.of (1 : Fin 2)) - 1)
    (foxDerivAb 0 (P 0)) (foxDerivAb 1 (P 0))
    (foxDerivAb 0 (P 1)) (foxDerivAb 1 (P 1))
    (abOf (P 0) - 1) (abOf (P 1) - 1) h0 h1

/-! ### Section 2: Augmentation Homomorphism & Full `s`-Stabilized `ACEquiv` Invariance -/

/-- The augmentation ring homomorphism `ε : MonoidAlgebra ℤ G →+* ℤ` sending every group element
`g ∈ G` to `1 : ℤ`. -/
def augHomGroup {G : Type*} [Monoid G] : MonoidAlgebra ℤ G →+* ℤ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℤ) (1 : G →* ℤ) (fun _ _ => Commute.all _ _)

/-- Rank-`r` abelianized group-ring augmentation `augHom r : AbGroupRing r →+* ℤ`. -/
abbrev augHom (r : ℕ) : AbGroupRing r →+* ℤ := augHomGroup

@[simp]
lemma augHomGroup_single {G : Type*} [Monoid G] (g : G) (c : ℤ) :
    augHomGroup (MonoidAlgebra.single g c) = c := by
  exact (MonoidAlgebra.liftNCRingHom_single (RingHom.id ℤ) (1 : G →* ℤ) (fun _ _ => Commute.all _ _) g c).trans (mul_one c)

@[simp]
lemma augHom_abOf {r : ℕ} (w : FreeGroup (Fin r)) :
    augHom r (abOf w) = 1 := by
  rw [abOf_eq_single, augHomGroup_single]

/-- Triangle inequality bounding `|(augHomGroup f)|` by `l1Norm f`. -/
theorem natAbs_augHomGroup_le_l1Norm {G : Type*} [Monoid G] (f : MonoidAlgebra ℤ G) :
    (augHomGroup f).natAbs ≤ l1Norm f := by
  classical
  have hEq : augHomGroup f = ∑ g ∈ f.coeff.support, f.coeff g := by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
    change augHomGroup (∑ g ∈ f.coeff.support, MonoidAlgebra.single g (f.coeff g)) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun g _ => augHomGroup_single g (f.coeff g)
  rw [hEq]
  unfold l1Norm
  induction f.coeff.support using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

lemma augHom_mapDomain {r s : ℕ} (ϕ : AbGroup r →* AbGroup s) (f : AbGroupRing r) :
    augHom s (MonoidAlgebra.mapDomainAlgHom ℤ ℤ ϕ f) = augHom r f := by
  classical
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f]
  change augHom s ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ ϕ)
      (∑ g ∈ f.coeff.support, MonoidAlgebra.single g (f.coeff g))) =
    augHom r (∑ g ∈ f.coeff.support, MonoidAlgebra.single g (f.coeff g))
  simp only [map_sum, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain_single,
    augHomGroup_single]

/-- Under an elementary Andrews–Curtis step (`AC1`, `AC2`, **or `AC3`**) in arbitrary rank `r`,
`augHom r (foxDetAb Q)` changes at most by a sign `±1`. -/
lemma natAbs_augHom_foxDetAb_acStep {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACStep P Q) :
    (augHom r (foxDetAb P)).natAbs = (augHom r (foxDetAb Q)).natAbs := by
  cases h with
  | invert i =>
    obtain ⟨m, ε, hε, hDet⟩ := foxDetAb_twoSidedNielsenStep (TwoSidedNielsenStep.invert P i)
    rw [hDet, map_mul, augHomGroup_single, Int.natAbs_mul, hε, one_mul]
  | mulRight i j hij =>
    obtain ⟨m, ε, hε, hDet⟩ :=
      foxDetAb_twoSidedNielsenStep (TwoSidedNielsenStep.mulRight P i j hij)
    rw [hDet, map_mul, augHomGroup_single, Int.natAbs_mul, hε, one_mul]
  | conjGen i k sgn =>
    let g := signedGen k sgn
    have hMat :
        (augHom r).mapMatrix
          (foxJacobianAb (updateRelator P i (g * P i * g⁻¹))) =
        (augHom r).mapMatrix (foxJacobianAb P) := by
      ext a b
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply]
      by_cases ha : a = i
      · subst ha
        dsimp only [foxJacobianAb]
        rw [updateRelator_same, foxDerivAb_conj, map_add, map_mul, map_mul, map_sub,
          map_one, augHom_abOf, augHom_abOf, sub_self, zero_mul, add_zero, one_mul]
      · dsimp only [foxJacobianAb]
        rw [updateRelator_other P _ ha]
    have hDetEq :
        augHom r (foxDetAb (updateRelator P i (g * P i * g⁻¹))) = augHom r (foxDetAb P) := by
      unfold foxDetAb
      rw [RingHom.map_det, RingHom.map_det, hMat]
    rw [hDetEq]

/-- **Arbitrary-Rank Full `ACEquiv` Invariance of `|(augHom r (foxDetAb P))|`**:
Unlike `l1Norm (foxDetAb P)` (which can shift under `AC3` conjugations), the integer determinant
magnitude `(augHom r (foxDetAb P)).natAbs` is strictly preserved by **all** `ACEquiv` derivations
in every rank `r : ℕ`. -/
lemma natAbs_augHom_foxDetAb_acPath {r : ℕ} {P Q : BalancedPresentation r}
    (path : ACPath P Q) :
    (augHom r (foxDetAb P)).natAbs = (augHom r (foxDetAb Q)).natAbs := by
  induction path with
  | refl _ => rfl
  | @invert A _ i _ ih => exact (natAbs_augHom_foxDetAb_acStep (.invert A i)).trans ih
  | @mulRight A _ i j hij _ ih => exact (natAbs_augHom_foxDetAb_acStep (.mulRight A i j hij)).trans ih
  | @conjGen A _ i k sgn _ ih => exact (natAbs_augHom_foxDetAb_acStep (.conjGen A i k sgn)).trans ih

theorem natAbs_augHom_foxDetAb_acEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (h : ACEquiv P Q) :
    (augHom r (foxDetAb P)).natAbs = (augHom r (foxDetAb Q)).natAbs := by
  obtain ⟨path⟩ := nonempty_acPath_of_acEquiv h
  exact natAbs_augHom_foxDetAb_acPath path

/-- `|(augHom r (foxDetAb P))|` is invariant under arbitrary `s`-fold generator stabilization. -/
theorem natAbs_augHom_foxDetAb_stabilizeIter {r : ℕ} (s : ℕ) (P : BalancedPresentation r) :
    (augHom (r + s) (foxDetAb (stabilizeIter s P))).natAbs =
      (augHom r (foxDetAb P)).natAbs := by
  induction s with
  | zero => rfl
  | succ k ih =>
    change (augHom (r + k + 1) (foxDetAb (stabilizePresentation (stabilizeIter k P)))).natAbs = _
    rw [foxDetAb_stabilizePresentation, augHom_mapDomain]
    exact ih

/-- On every free-group basis `applyAut φ (trivialPresentation r)`,
`(augHom r (foxDetAb (applyAut φ (trivialPresentation r)))).natAbs = 1`. -/
theorem natAbs_augHom_foxDetAb_applyAut_trivialPresentation {r : ℕ}
    (φ : MulAut (FreeGroup (Fin r))) :
    (augHom r (foxDetAb (applyAut φ (trivialPresentation r)))).natAbs = 1 := by
  obtain ⟨v, hv⟩ := exists_mul_eq_one_foxDetAb_applyAut_trivialPresentation φ
  obtain ⟨m, ε, hε, hEq⟩ := exists_single_of_mul_eq_one hv
  rw [hEq, augHomGroup_single]
  exact hε

/-- **Universal Arbitrary-Rank `s`-Stabilized `ACEquiv` Obstruction from Augmentation Determinant**:
If `(augHom r (foxDetAb P)).natAbs ≠ 1`, then `stabilizeIter s P` is **never** `ACEquiv` to
`applyAut φ (trivialPresentation (r + s))` for any `s : ℕ` and any `φ ∈ Aut(F_{r+s})`. -/
theorem not_acEquiv_stabilizeIter_of_natAbs_augHom_foxDetAb_ne_one
    {r : ℕ} {P : BalancedPresentation r}
    (hNe : (augHom r (foxDetAb P)).natAbs ≠ 1)
    (s : ℕ) (φ : MulAut (FreeGroup (Fin (r + s)))) :
    ¬ ACEquiv (stabilizeIter s P) (applyAut φ (trivialPresentation (r + s))) := by
  intro hEqv
  have hInv := natAbs_augHom_foxDetAb_acEquiv hEqv
  rw [natAbs_augHom_foxDetAb_stabilizeIter,
    natAbs_augHom_foxDetAb_applyAut_trivialPresentation] at hInv
  exact hNe hInv

/-! ### Section 3: Exact Augmentation Determinant `c * d - 4` on Four-Parameter `T(a, b; c, d)` -/

private lemma augHom_foxDerivAb_zpow_gen (j k : Fin 2) (m : ℤ) :
    augHom 2 (foxDerivAb j ((FreeGroup.of k) ^ m)) = if k = j then m else 0 := by
  have hNat : ∀ n : ℕ,
      augHom 2 (foxDerivAb j ((FreeGroup.of k) ^ n)) = if k = j then (n : ℤ) else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, foxDerivAb_mul, map_add, map_mul, augHom_abOf, one_mul, ih, foxDerivAb_of]
      by_cases hkj : k = j
      · simp [hkj]
      · simp [hkj]
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hNat n
  | negSucc n =>
    rw [zpow_negSucc, foxDerivAb_inv, map_neg, map_mul, augHom_abOf, one_mul, hNat (n + 1)]
    by_cases hkj : k = j
    · simp [hkj, Int.negSucc_eq]
    · simp [hkj]

/-- **Exact Closed-Form Augmentation Determinant `c * d - 4` on `twistedBSTower a b c d`**:
For **all** integers `a b c d : ℤ`, `augHom 2 (foxDetAb (twistedBSTower a b c d)) = c * d - 4`
(completely independent of the translation exponents `a` and `b`). -/
theorem augHom_foxDetAb_twistedBSTower (a b c d : ℤ) :
    augHom 2 (foxDetAb (twistedBSTower a b c d)) = c * d - 4 := by
  rw [foxDetAb_two, map_sub, map_mul, map_mul]
  dsimp only [twistedBSTower, twistedBSRelator, twistedBSRelatorY,
    Matrix.cons_val_zero, Matrix.cons_val_one, genX, genY]
  have hInvZpow : ∀ (k : Fin 2) (m : ℤ), ((FreeGroup.of k) ^ m)⁻¹ = (FreeGroup.of k) ^ (-m) :=
    fun k m => (zpow_neg (FreeGroup.of k) m).symm
  rw [hInvZpow 0 a, hInvZpow 1 b]
  simp only [foxDerivAb_mul, map_add, map_mul, augHom_abOf, one_mul,
    augHom_foxDerivAb_zpow_gen, foxDerivAb_of]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, map_one, map_zero]
  ring

/-- **Complete Four-Parameter `s`-Stabilized `ACEquiv` Non-Unimodular Obstruction on
`T(a, b; c, d)`**:
For all `a b c d : ℤ`, whenever `(c * d - 4).natAbs ≠ 1` (`c * d ∉ {3, 5}`), `twistedBSTower a b c d`
is never `s`-stabilized `ACEquiv` to `applyAut φ (trivialPresentation (2 + s))` for any `s : ℕ` and
`φ ∈ Aut(F_{2+s})`. -/
theorem not_acEquiv_stabilizeIter_twistedBSTower_of_det_ne_one
    {c d : ℤ} (hDet : (c * d - 4).natAbs ≠ 1)
    (a b : ℤ) (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))) :
    ¬ ACEquiv (stabilizeIter s (twistedBSTower a b c d))
        (applyAut φ (trivialPresentation (2 + s))) := by
  refine not_acEquiv_stabilizeIter_of_natAbs_augHom_foxDetAb_ne_one ?_ s φ
  rw [augHom_foxDetAb_twistedBSTower]
  exact hDet

end
end TruthMines.AndrewsCurtisConjecture
