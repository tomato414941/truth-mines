import TruthMines.AndrewsCurtisConjecture.FoxMillerSchuppP2ParametricBounds

/-!
# Monomial-Orbit Fox Metric, `s`-Stabilized Nielsen Projection, and Pairwise `AC3` Work Bounds

Strengthens scalar `L¹`-norm and coordinate Newton-polygon span bounds to the full signed-monomial
orbit metric on `AbGroupRing 2 = ℤ[ℤ²]`:
`d_mon(f, g) = min_{m ∈ ℤ², ε ∈ {±1}} l1Norm (f - single m ε * g)`.

1. **Arbitrary-Rank `s`-Stabilized Two-Sided Nielsen Monomial-Orbit Projection
   (`exists_monomial_eq_of_twoSidedNielsenEquiv_stabilizeIter`)**:
   If `TwoSidedNielsenEquiv (stabilizeIter s P) (stabilizeIter s Q)` holds in `BalancedPresentation (r + s)`
   for *any* `s : ℕ`, retracting `AbGroup (r + s) →* AbGroup r` yields `m : AbGroup r` and `ε = ±1`
   with `foxDetAb P = MonoidAlgebra.single m ε * foxDetAb Q` directly in rank `r`.
2. **Exact Pairwise Rank-2 `ACPath` Monomial-Orbit Inequality
   (`exists_monomial_l1Norm_sub_le_two_mul_ac3FoxWork`)**:
   Along *every* rank-2 `ACPath P Q` (even between two presentations of identical `L¹` norm and
   identical Newton-polygon spans!), there exist `m : AbGroup 2` and `ε = ±1` such that
   `l1Norm (foxDetAb P - MonoidAlgebra.single m ε * foxDetAb Q) ≤ 2 * ac3FoxWork path`
   (`≤ 2 * (maxPassiveRelLen path * numAC3Steps path)`).
3. **Verified Computable `Laurent2` Monomial-Orbit Lower-Bound Checker
   (`l1Norm_sub_single_ge_of_checkMonomialDistGe`)**:
   Certifies `D ≤ l1Norm (foxDetAb P - MonoidAlgebra.single m ε * foxDetAb Q)` uniformly over all
   `(m, ε) ∈ ℤ² × {±1}` by checking `laurentL1 p + laurentL1 q ≥ D` (for disjoint-support shifts)
   and all `|p| · |q| · 2` support-aligning `(s, ε)` differences.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Arbitrary-Rank `s`-Stabilized Two-Sided Nielsen Monomial-Orbit Projection -/

/-- Canonical retraction `ℤ^{r+1} →* ℤ^r` dropping the last coordinate `Fin.last r`. -/
def retractAbGroup (r : ℕ) : AbGroup (r + 1) →* AbGroup r where
  toFun v := Multiplicative.ofAdd (fun i : Fin r => Multiplicative.toAdd v i.castSucc)
  map_one' := rfl
  map_mul' _ _ := rfl

lemma retractAbGroup_comp_embedAbGroup (r : ℕ) :
    (retractAbGroup r).comp (embedAbGroup r) = MonoidHom.id (AbGroup r) := by
  refine MonoidHom.ext fun m => ?_
  apply Multiplicative.toAdd.injective
  funext i
  change Multiplicative.toAdd (embedAbGroup r m) i.castSucc = Multiplicative.toAdd m i
  simp [embedAbGroup]

lemma mapDomain_retractAbGroup_foxDetAb_stabilize {r : ℕ} (P : BalancedPresentation r) :
    MonoidAlgebra.mapDomainAlgHom ℤ ℤ (retractAbGroup r)
      (foxDetAb (stabilizePresentation P)) = foxDetAb P := by
  rw [foxDetAb_stabilizePresentation]
  change ((MonoidAlgebra.mapDomainAlgHom ℤ ℤ (retractAbGroup r)).comp
    (MonoidAlgebra.mapDomainAlgHom ℤ ℤ (embedAbGroup r))) (foxDetAb P) = foxDetAb P
  rw [← MonoidAlgebra.mapDomainAlgHom_comp, retractAbGroup_comp_embedAbGroup,
    MonoidAlgebra.mapDomainAlgHom_id]
  rfl

private lemma int_eq_one_or_neg_one_of_natAbs_eq_one {ε : ℤ} (h : ε.natAbs = 1) :
    ε = 1 ∨ ε = -1 := by
  omega

private lemma int_mul_self_of_natAbs_eq_one {ε : ℤ} (h : ε.natAbs = 1) :
    ε * ε = 1 := by
  rcases int_eq_one_or_neg_one_of_natAbs_eq_one h with rfl | rfl <;> rfl

lemma exists_monomial_eq_of_twoSidedNielsenEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (h : TwoSidedNielsenEquiv P Q) :
    ∃ (m : AbGroup r) (ε : ℤ), ε.natAbs = 1 ∧
      foxDetAb P = MonoidAlgebra.single m ε * foxDetAb Q := by
  induction h with
  | refl _ =>
    refine ⟨1, 1, rfl, ?_⟩
    rw [← MonoidAlgebra.one_def, one_mul]
  | @step A B C hs _ ih =>
    obtain ⟨m₁, ε₁, hε₁, hStep⟩ := foxDetAb_twoSidedNielsenStep hs
    obtain ⟨m₂, ε₂, hε₂, hRest⟩ := ih
    refine ⟨m₁⁻¹ * m₂, ε₁ * ε₂, ?_, ?_⟩
    · rw [Int.natAbs_mul, hε₁, hε₂]
    · have hInv :
          MonoidAlgebra.single m₁⁻¹ ε₁ * MonoidAlgebra.single m₁ ε₁ = (1 : AbGroupRing r) := by
        rw [MonoidAlgebra.single_mul_single, inv_mul_cancel,
          int_mul_self_of_natAbs_eq_one hε₁, ← MonoidAlgebra.one_def]
      calc
        foxDetAb A = (MonoidAlgebra.single m₁⁻¹ ε₁ * MonoidAlgebra.single m₁ ε₁) * foxDetAb A := by
          rw [hInv, one_mul]
        _ = MonoidAlgebra.single m₁⁻¹ ε₁ * (MonoidAlgebra.single m₁ ε₁ * foxDetAb A) := by
          rw [mul_assoc]
        _ = MonoidAlgebra.single m₁⁻¹ ε₁ * (MonoidAlgebra.single m₂ ε₂ * foxDetAb C) := by
          rw [← hStep, hRest]
        _ = MonoidAlgebra.single (m₁⁻¹ * m₂) (ε₁ * ε₂) * foxDetAb C := by
          rw [← mul_assoc, MonoidAlgebra.single_mul_single]

/-- **`s`-Stabilized Two-Sided Nielsen Monomial-Orbit Projection Theorem**:
If `TwoSidedNielsenEquiv (stabilizeIter s P) (stabilizeIter s Q)` holds for *any* stabilization
count `s : ℕ`, then `foxDetAb P = MonoidAlgebra.single m ε * foxDetAb Q` already holds in rank `r`
for some `m : AbGroup r` and `ε = ±1`. -/
theorem exists_monomial_eq_of_twoSidedNielsenEquiv_stabilizeIter {r : ℕ} (s : ℕ)
    {P Q : BalancedPresentation r}
    (h : TwoSidedNielsenEquiv (stabilizeIter s P) (stabilizeIter s Q)) :
    ∃ (m : AbGroup r) (ε : ℤ), ε.natAbs = 1 ∧
      foxDetAb P = MonoidAlgebra.single m ε * foxDetAb Q := by
  obtain ⟨M, ε, hε, hEq⟩ := exists_monomial_eq_of_twoSidedNielsenEquiv h
  clear h
  induction s with
  | zero => exact ⟨M, ε, hε, hEq⟩
  | succ k ih =>
    let ϕ := MonoidAlgebra.mapDomainAlgHom ℤ ℤ (retractAbGroup (r + k))
    have hMap := congrArg ϕ hEq
    change ϕ (foxDetAb (stabilizePresentation (stabilizeIter k P))) =
      ϕ (MonoidAlgebra.single M ε * foxDetAb (stabilizePresentation (stabilizeIter k Q))) at hMap
    rw [mapDomain_retractAbGroup_foxDetAb_stabilize, map_mul,
      mapDomain_retractAbGroup_foxDetAb_stabilize] at hMap
    have hSingle :
        ϕ (MonoidAlgebra.single M ε) =
          MonoidAlgebra.single (retractAbGroup (r + k) M) ε := by
      simp [ϕ]
    rw [hSingle] at hMap
    exact ih (retractAbGroup (r + k) M) hMap

/-! ### Section 2: Pairwise Rank-2 `ACPath` Monomial-Orbit Inequality -/

lemma l1Norm_foxDetAb_conjGen_sub_le (P : BalancedPresentation 2)
    (i k : Fin 2) (sgn : Bool) :
    let g := signedGen k sgn
    let Q := updateRelator P i (g * P i * g⁻¹)
    l1Norm (foxDetAb P - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb Q) ≤
      2 * l1Norm (foxDerivAb (otherFin2 k) (P (otherFin2 i))) := by
  intro g Q
  have hShift :
      l1Norm (MonoidAlgebra.single (abHom 2 g) 1 *
        (foxDetAb P - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb Q)) =
      l1Norm (foxDetAb P - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb Q) :=
    l1Norm_single_unit_mul (abHom 2 g) (ε := 1) rfl _
  have hAlg :
      MonoidAlgebra.single (abHom 2 g) (1 : ℤ) *
        (foxDetAb P - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb Q) =
      abOf g * foxDetAb P - foxDetAb Q := by
    rw [mul_sub, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one,
      ← MonoidAlgebra.one_def, one_mul, abOf_eq_single]
  rw [← hShift, hAlg]
  fin_cases i <;> fin_cases k
  · dsimp only [otherFin2]
    have hQ0 : Q 0 = g * P 0 * g⁻¹ := updateRelator_same P 0 _
    have hQ1 : Q 1 = P 1 := updateRelator_other P _ (by decide)
    have hDg1 : foxDerivAb 1 g = 0 := by
      dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
    have hDiff :
        abOf g * foxDetAb P - foxDetAb Q =
          -((1 - abOf (P 0)) * (foxDerivAb 0 g * foxDerivAb 1 (P 1))) := by
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 0), foxDerivAb_conj 1 g (P 0), hDg1]
      ring
    rw [hDiff, l1Norm_neg]
    exact le_trans (l1Norm_one_sub_abOf_mul_le _ _)
      (by change 2 * l1Norm (foxDerivAb (0 : Fin 2) (signedGen (0 : Fin 2) sgn) * _) ≤ _; rw [l1Norm_foxDerivAb_signedGen_mul_eq])
  · dsimp only [otherFin2]
    have hQ0 : Q 0 = g * P 0 * g⁻¹ := updateRelator_same P 0 _
    have hQ1 : Q 1 = P 1 := updateRelator_other P _ (by decide)
    have hDg0 : foxDerivAb 0 g = 0 := by
      dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
    have hDiff :
        abOf g * foxDetAb P - foxDetAb Q =
          (1 - abOf (P 0)) * (foxDerivAb 1 g * foxDerivAb 0 (P 1)) := by
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 0), foxDerivAb_conj 1 g (P 0), hDg0]
      ring
    rw [hDiff]
    exact le_trans (l1Norm_one_sub_abOf_mul_le _ _)
      (by change 2 * l1Norm (foxDerivAb (1 : Fin 2) (signedGen (1 : Fin 2) sgn) * _) ≤ _; rw [l1Norm_foxDerivAb_signedGen_mul_eq])
  · dsimp only [otherFin2]
    have hQ1 : Q 1 = g * P 1 * g⁻¹ := updateRelator_same P 1 _
    have hQ0 : Q 0 = P 0 := updateRelator_other P _ (by decide)
    have hDg1 : foxDerivAb 1 g = 0 := by
      dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
    have hDiff :
        abOf g * foxDetAb P - foxDetAb Q =
          (1 - abOf (P 1)) * (foxDerivAb 0 g * foxDerivAb 1 (P 0)) := by
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 1), foxDerivAb_conj 1 g (P 1), hDg1]
      ring
    rw [hDiff]
    exact le_trans (l1Norm_one_sub_abOf_mul_le _ _)
      (by change 2 * l1Norm (foxDerivAb (0 : Fin 2) (signedGen (0 : Fin 2) sgn) * _) ≤ _; rw [l1Norm_foxDerivAb_signedGen_mul_eq])
  · dsimp only [otherFin2]
    have hQ1 : Q 1 = g * P 1 * g⁻¹ := updateRelator_same P 1 _
    have hQ0 : Q 0 = P 0 := updateRelator_other P _ (by decide)
    have hDg0 : foxDerivAb 0 g = 0 := by
      dsimp only [g]; rw [foxDerivAb_signedGen, ite_eq_right (by decide)]
    have hDiff :
        abOf g * foxDetAb P - foxDetAb Q =
          -((1 - abOf (P 1)) * (foxDerivAb 1 g * foxDerivAb 0 (P 0))) := by
      rw [foxDetAb_two P, foxDetAb_two Q, hQ0, hQ1,
        foxDerivAb_conj 0 g (P 1), foxDerivAb_conj 1 g (P 1), hDg0]
      ring
    rw [hDiff, l1Norm_neg]
    exact le_trans (l1Norm_one_sub_abOf_mul_le _ _)
      (by change 2 * l1Norm (foxDerivAb (1 : Fin 2) (signedGen (1 : Fin 2) sgn) * _) ≤ _; rw [l1Norm_foxDerivAb_signedGen_mul_eq])

/-- **Master Pairwise Rank-2 `ACPath` Monomial-Orbit Inequality**:
Along *every* rank-2 `ACPath P Q`, there exist `m : AbGroup 2` and `ε = ±1` such that
`l1Norm (foxDetAb P - MonoidAlgebra.single m ε * foxDetAb Q) ≤ 2 * ac3FoxWork path`. -/
theorem exists_monomial_l1Norm_sub_le_two_mul_ac3FoxWork {P Q : BalancedPresentation 2}
    (path : ACPath P Q) :
    ∃ (m : AbGroup 2) (ε : ℤ), ε.natAbs = 1 ∧
      l1Norm (foxDetAb P - MonoidAlgebra.single m ε * foxDetAb Q) ≤ 2 * ac3FoxWork path := by
  induction path with
  | refl A =>
    refine ⟨1, 1, rfl, ?_⟩
    rw [← MonoidAlgebra.one_def, one_mul, sub_self, l1Norm_zero]
    simp [ac3FoxWork]
  | @invert A B i _ ih =>
    obtain ⟨m₁, ε₁, hε₁, hStep⟩ :=
      foxDetAb_twoSidedNielsenStep (.invert A i)
    obtain ⟨m₂, ε₂, hε₂, hRest⟩ := ih
    refine ⟨m₁⁻¹ * m₂, ε₁ * ε₂, by rw [Int.natAbs_mul, hε₁, hε₂], ?_⟩
    have hEq :
        foxDetAb A - MonoidAlgebra.single (m₁⁻¹ * m₂) (ε₁ * ε₂) * foxDetAb B =
          MonoidAlgebra.single m₁⁻¹ ε₁ *
            (foxDetAb (updateRelator A i (A i)⁻¹) - MonoidAlgebra.single m₂ ε₂ * foxDetAb B) := by
      rw [mul_sub, ← mul_assoc, MonoidAlgebra.single_mul_single, hStep, ← mul_assoc,
        MonoidAlgebra.single_mul_single, inv_mul_cancel,
        int_mul_self_of_natAbs_eq_one hε₁, ← MonoidAlgebra.one_def, one_mul]
    rw [hEq, l1Norm_single_unit_mul m₁⁻¹ hε₁]
    simpa [ac3FoxWork] using hRest
  | @mulRight A B i j hij _ ih =>
    obtain ⟨m₁, ε₁, hε₁, hStep⟩ :=
      foxDetAb_twoSidedNielsenStep (.mulRight A i j hij)
    obtain ⟨m₂, ε₂, hε₂, hRest⟩ := ih
    refine ⟨m₁⁻¹ * m₂, ε₁ * ε₂, by rw [Int.natAbs_mul, hε₁, hε₂], ?_⟩
    have hEq :
        foxDetAb A - MonoidAlgebra.single (m₁⁻¹ * m₂) (ε₁ * ε₂) * foxDetAb B =
          MonoidAlgebra.single m₁⁻¹ ε₁ *
            (foxDetAb (updateRelator A i (A i * A j)) -
              MonoidAlgebra.single m₂ ε₂ * foxDetAb B) := by
      rw [mul_sub, ← mul_assoc, MonoidAlgebra.single_mul_single, hStep, ← mul_assoc,
        MonoidAlgebra.single_mul_single, inv_mul_cancel,
        int_mul_self_of_natAbs_eq_one hε₁, ← MonoidAlgebra.one_def, one_mul]
    rw [hEq, l1Norm_single_unit_mul m₁⁻¹ hε₁]
    simpa [ac3FoxWork] using hRest
  | @conjGen A B i k sgn _ ih =>
    let g := signedGen k sgn
    let A' := updateRelator A i (g * A i * g⁻¹)
    obtain ⟨m₂, ε₂, hε₂, hRest⟩ := ih
    refine ⟨(abHom 2 g)⁻¹ * m₂, ε₂, hε₂, ?_⟩
    have hSplit :
        foxDetAb A - MonoidAlgebra.single ((abHom 2 g)⁻¹ * m₂) ε₂ * foxDetAb B =
          (foxDetAb A - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb A') +
          MonoidAlgebra.single (abHom 2 g)⁻¹ 1 *
            (foxDetAb A' - MonoidAlgebra.single m₂ ε₂ * foxDetAb B) := by
      have hMulS :
          MonoidAlgebra.single (abHom 2 g)⁻¹ (1 : ℤ) * MonoidAlgebra.single m₂ ε₂ =
            MonoidAlgebra.single ((abHom 2 g)⁻¹ * m₂) ε₂ := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [mul_sub, ← mul_assoc, hMulS]
      abel
    rw [hSplit]
    have h1 := l1Norm_foxDetAb_conjGen_sub_le A i k sgn
    have h2 :
        l1Norm (MonoidAlgebra.single (abHom 2 g)⁻¹ 1 *
          (foxDetAb A' - MonoidAlgebra.single m₂ ε₂ * foxDetAb B)) =
        l1Norm (foxDetAb A' - MonoidAlgebra.single m₂ ε₂ * foxDetAb B) :=
      l1Norm_single_unit_mul _ (ε := 1) rfl _
    calc
      l1Norm ((foxDetAb A - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb A') +
          MonoidAlgebra.single (abHom 2 g)⁻¹ 1 *
            (foxDetAb A' - MonoidAlgebra.single m₂ ε₂ * foxDetAb B))
        ≤ l1Norm (foxDetAb A - MonoidAlgebra.single (abHom 2 g)⁻¹ 1 * foxDetAb A') +
            l1Norm (MonoidAlgebra.single (abHom 2 g)⁻¹ 1 *
              (foxDetAb A' - MonoidAlgebra.single m₂ ε₂ * foxDetAb B)) := l1Norm_add_le _ _
      _ ≤ 2 * l1Norm (foxDerivAb (otherFin2 k) (A (otherFin2 i))) + 2 * ac3FoxWork _ := by
          rw [h2]; exact Nat.add_le_add h1 hRest
      _ = 2 * ac3FoxWork (.conjGen i k sgn _) := by
          dsimp only [ac3FoxWork]; omega

/-! ### Section 3: Verified Computable `Laurent2` Monomial-Orbit Distance Verifier -/

end

/-- Linear `O(|q|)` monomial shift-and-scale on `Laurent2` (preserving sorted order). -/
def laurentMapShift (dx dy ε : ℤ) : Laurent2 → Laurent2
  | [] => []
  | (m, c) :: tl => ((dx + m.1, dy + m.2), ε * c) :: laurentMapShift dx dy ε tl

/-- Linear `O(|p| + |r|)` sorted merge-addition on `Laurent2`. -/
def laurentMergeAdd : Laurent2 → Laurent2 → Laurent2
  | [], r => r
  | p, [] => p
  | (m₁, c₁) :: p', (m₂, c₂) :: r' =>
    if lexLt2 m₁ m₂ then
      (m₁, c₁) :: laurentMergeAdd p' ((m₂, c₂) :: r')
    else if m₁ = m₂ then
      if c₁ + c₂ = 0 then laurentMergeAdd p' r'
      else (m₁, c₁ + c₂) :: laurentMergeAdd p' r'
    else
      (m₂, c₂) :: laurentMergeAdd ((m₁, c₁) :: p') r'
termination_by p r => p.length + r.length

/-- Deduplicated sorted insertion of a 2D shift `(dx, dy)`. -/
def insertShift2 (s : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [s]
  | h :: tl =>
    if lexLt2 s h then s :: h :: tl
    else if s = h then h :: tl
    else h :: insertShift2 s tl

/-- All distinct candidate support-overlap shifts `(a.1.1 - b.1.1, a.1.2 - b.1.2)` for `a ∈ p, b ∈ q`. -/
def candidateShifts2 (p q : Laurent2) : List (ℤ × ℤ) :=
  p.foldl (fun acc a =>
    q.foldl (fun acc2 b => insertShift2 (a.1.1 - b.1.1, a.1.2 - b.1.2) acc2) acc) []

/-- Fast `O(|p| + |q|)` check of `D ≤ l1Norm (toAb2 p - single (abPt dx dy) ε * toAb2 q)`. -/
def checkShiftSign (D : ℕ) (p q : Laurent2) (dx dy ε : ℤ) : Bool :=
  let diff := laurentMergeAdd p (laurentMapShift dx dy (-ε) q)
  isCanonicalLaurent diff && decide (D ≤ laurentL1 diff)

/-- Fast deduplicated decision procedure certifying `D ≤ l1Norm (toAb2 p - single m ε * toAb2 q)`
for all `m : AbGroup 2` and `ε = ±1`. -/
def checkMonomialDistGe (D : ℕ) (p q : Laurent2) : Bool :=
  isCanonicalLaurent p && isCanonicalLaurent q &&
  decide (D ≤ laurentL1 p + laurentL1 q) &&
  (candidateShifts2 p q).all fun s =>
    checkShiftSign D p q s.1 s.2 1 && checkShiftSign D p q s.1 s.2 (-1)

noncomputable section

private lemma toAb2_mapShift (dx dy ε : ℤ) :
    ∀ q : Laurent2,
      toAb2 (laurentMapShift dx dy ε q) = MonoidAlgebra.single (abPt dx dy) ε * toAb2 q
  | [] => by simp [laurentMapShift, toAb2]
  | (m, c) :: tl => by
    dsimp only [laurentMapShift, toAb2]
    rw [toAb2_mapShift dx dy ε tl, mul_add, MonoidAlgebra.single_mul_single, abPt_mul]

private lemma toAb2_mergeAdd :
    ∀ p r : Laurent2, toAb2 (laurentMergeAdd p r) = toAb2 p + toAb2 r
  | [], r => by simp [laurentMergeAdd, toAb2]
  | (m, c) :: p', [] => by simp [laurentMergeAdd, toAb2]
  | (m₁, c₁) :: p', (m₂, c₂) :: r' => by
    rw [laurentMergeAdd]
    by_cases hLt : lexLt2 m₁ m₂ = true
    · simp only [hLt, ↓reduceIte, toAb2]
      rw [toAb2_mergeAdd p' ((m₂, c₂) :: r')]
      dsimp only [toAb2]; abel
    · simp only [hLt, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : m₁ = m₂
      · subst hEq
        simp only [↓reduceIte]
        by_cases hZero : c₁ + c₂ = 0
        · simp only [hZero, ↓reduceIte]
          rw [toAb2_mergeAdd p' r']
          dsimp only [toAb2]
          have hCancel :
              MonoidAlgebra.single (abPt m₁.1 m₁.2) c₁ +
                MonoidAlgebra.single (abPt m₁.1 m₁.2) c₂ = 0 := by
            rw [← MonoidAlgebra.single_add, hZero, MonoidAlgebra.single_zero]
          have hAb : ∀ {G : Type} [AddCommGroup G] (a b x y : G),
              a + b = 0 → x + y = (a + x) + (b + y) := by
            intros _ _ a b x y h; calc x + y = (a + b) + (x + y) := by rw [h, zero_add]
              _ = (a + x) + (b + y) := by abel
          exact hAb _ _ _ _ hCancel
        · simp only [hZero, ↓reduceIte, toAb2]
          rw [toAb2_mergeAdd p' r', MonoidAlgebra.single_add]
          have hAb : ∀ {G : Type} [AddCommGroup G] (a b x y : G),
              (a + b) + (x + y) = (a + x) + (b + y) := by intros; abel
          exact hAb _ _ _ _
      · simp only [hEq, ↓reduceIte, toAb2]
        rw [toAb2_mergeAdd ((m₁, c₁) :: p') r']
        dsimp only [toAb2]
        have hAb : ∀ {G : Type} [AddCommGroup G] (b a x y : G),
            b + ((a + x) + y) = (a + x) + (b + y) := by intros; abel
        exact hAb _ _ _ _
termination_by p r => p.length + r.length

private lemma mem_insertShift2 (s x : ℤ × ℤ) :
    ∀ l : List (ℤ × ℤ), x ∈ insertShift2 s l ↔ x = s ∨ x ∈ l
  | [] => by simp [insertShift2]
  | h :: tl => by
    dsimp only [insertShift2]
    by_cases hLt : lexLt2 s h = true
    · simp [hLt]
    · simp only [hLt, Bool.false_eq_true, ↓reduceIte]
      by_cases hEq : s = h
      · subst hEq; simp
      · simp only [hEq, ↓reduceIte, List.mem_cons, mem_insertShift2 s x tl]
        tauto

private lemma mem_foldl_insertShift2_inner (a : (ℤ × ℤ) × ℤ) :
    ∀ (q : Laurent2) (acc : List (ℤ × ℤ)) (x : ℤ × ℤ),
      x ∈ q.foldl (fun acc2 b => insertShift2 (a.1.1 - b.1.1, a.1.2 - b.1.2) acc2) acc ↔
        x ∈ acc ∨ ∃ b ∈ q, x = (a.1.1 - b.1.1, a.1.2 - b.1.2)
  | [], acc, x => by simp
  | b :: q', acc, x => by
    dsimp only [List.foldl]
    rw [mem_foldl_insertShift2_inner a q' _ x, mem_insertShift2]
    simp only [List.mem_cons]
    constructor
    · rintro ((rfl | hAcc) | ⟨b₁, hb₁, rfl⟩)
      · exact Or.inr ⟨b, Or.inl rfl, rfl⟩
      · exact Or.inl hAcc
      · exact Or.inr ⟨b₁, Or.inr hb₁, rfl⟩
    · rintro (hAcc | ⟨b₁, rfl | hb₁, rfl⟩)
      · exact Or.inl (Or.inr hAcc)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr ⟨b₁, hb₁, rfl⟩

private lemma mem_candidateShifts2 {p q : Laurent2} {a b : (ℤ × ℤ) × ℤ}
    (ha : a ∈ p) (hb : b ∈ q) :
    (a.1.1 - b.1.1, a.1.2 - b.1.2) ∈ candidateShifts2 p q := by
  unfold candidateShifts2
  have hOuter : ∀ (l : Laurent2) (acc : List (ℤ × ℤ)) (x : ℤ × ℤ),
      (x ∈ acc ∨ ∃ a' ∈ l, ∃ b' ∈ q, x = (a'.1.1 - b'.1.1, a'.1.2 - b'.1.2)) →
      x ∈ l.foldl (fun acc1 a1 =>
        q.foldl (fun acc2 b1 => insertShift2 (a1.1.1 - b1.1.1, a1.1.2 - b1.1.2) acc2) acc1) acc := by
    intro l
    induction l with
    | nil =>
      intro acc x hx
      rcases hx with hAcc | ⟨_, hNil, _⟩
      · exact hAcc
      · nomatch hNil
    | cons hd tl ih =>
      intro acc x hx
      dsimp only [List.foldl]
      refine ih _ x ?_
      rw [mem_foldl_insertShift2_inner]
      rcases hx with hAcc | ⟨a', ha', b', hb', hEq⟩
      · exact Or.inl (Or.inl hAcc)
      · rcases List.mem_cons.mp ha' with rfl | hTl
        · exact Or.inl (Or.inr ⟨b', hb', hEq⟩)
        · exact Or.inr ⟨a', hTl, b', hb', hEq⟩
  exact hOuter p [] _ (Or.inr ⟨a, ha, b, hb, rfl⟩)

private lemma mem_of_coeff_toAb2_ne_zero {y : AbGroup 2} :
    ∀ (l : Laurent2), (toAb2 l).coeff y ≠ 0 → ∃ a ∈ l, abPt a.1.1 a.1.2 = y
  | [], h => absurd rfl h
  | (u, c) :: tl, h => by
    change (MonoidAlgebra.single (abPt u.1 u.2) c).coeff y + (toAb2 tl).coeff y ≠ 0 at h
    by_cases hu : abPt u.1 u.2 = y
    · exact ⟨(u, c), List.mem_cons_self .., hu⟩
    · have h0 : (MonoidAlgebra.single (abPt u.1 u.2) c).coeff y = 0 := by
        simp [MonoidAlgebra.coeff_single, hu]
      rw [h0, zero_add] at h
      rcases mem_of_coeff_toAb2_ne_zero tl h with ⟨a, ha, hEq⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hEq⟩

private lemma abPt_coords (m : AbGroup 2) : abPt (abCoord 0 m) (abCoord 1 m) = m := by
  apply Multiplicative.toAdd.injective
  funext i; fin_cases i <;> rfl

lemma l1Norm_sub_eq_add_of_disjoint_support {G : Type*}
    (f h : MonoidAlgebra ℤ G) (hDisj : Disjoint f.coeff.support h.coeff.support) :
    l1Norm (f - h) = l1Norm f + l1Norm h := by
  classical
  have hSupp : (f - h).coeff.support = f.coeff.support ∪ h.coeff.support := by
    ext x
    simp only [Finsupp.mem_support_iff, Finset.mem_union]
    change f.coeff x - h.coeff x ≠ 0 ↔ f.coeff x ≠ 0 ∨ h.coeff x ≠ 0
    by_cases hfx : f.coeff x = 0
    · simp [hfx]
    · have hhx : h.coeff x = 0 := by
        by_contra hh
        exact Finset.disjoint_left.mp hDisj
          (Finsupp.mem_support_iff.mpr hfx) (Finsupp.mem_support_iff.mpr hh)
      simp [hfx, hhx]
  unfold l1Norm
  rw [hSupp, Finset.sum_union hDisj]
  congr 1
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hhx : h.coeff x = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hDisj hx)
    change (f.coeff x - h.coeff x).natAbs = (f.coeff x).natAbs
    rw [hhx, sub_zero]
  · refine Finset.sum_congr rfl fun x hx => ?_
    have hfx : f.coeff x = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hDisj hx)
    change (f.coeff x - h.coeff x).natAbs = (h.coeff x).natAbs
    rw [hfx, zero_sub, Int.natAbs_neg]

private lemma checkShiftSign_sound {D : ℕ} {p q : Laurent2} {dx dy ε : ℤ}
    (h : checkShiftSign D p q dx dy ε = true) :
    D ≤ l1Norm (toAb2 p - MonoidAlgebra.single (abPt dx dy) ε * toAb2 q) := by
  unfold checkShiftSign at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hCan, hLe⟩
  have hNegSingle :
      MonoidAlgebra.single (abPt dx dy) (-ε) = -MonoidAlgebra.single (abPt dx dy) ε := by
    apply MonoidAlgebra.ext; ext x; simp [MonoidAlgebra.coeff_single]
  have hEq :
      toAb2 (laurentMergeAdd p (laurentMapShift dx dy (-ε) q)) =
        toAb2 p - MonoidAlgebra.single (abPt dx dy) ε * toAb2 q := by
    rw [toAb2_mergeAdd, toAb2_mapShift, hNegSingle, neg_mul, ← sub_eq_add_neg]
  rw [← hEq, l1Norm_toAb2_of_isCanonical hCan]
  exact hLe

theorem l1Norm_sub_single_ge_of_checkMonomialDistGe {D : ℕ} {p q : Laurent2}
    (hCheck : checkMonomialDistGe D p q = true)
    (m : AbGroup 2) {ε : ℤ} (hε : ε.natAbs = 1) :
    D ≤ l1Norm (toAb2 p - MonoidAlgebra.single m ε * toAb2 q) := by
  classical
  unfold checkMonomialDistGe at hCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hCheck
  rcases hCheck with ⟨⟨⟨hCanP, hCanQ⟩, hSumLe⟩, hAll⟩
  by_cases hDisj :
      Disjoint (toAb2 p).coeff.support (MonoidAlgebra.single m ε * toAb2 q).coeff.support
  · rw [l1Norm_sub_eq_add_of_disjoint_support _ _ hDisj,
      l1Norm_single_unit_mul m hε,
      l1Norm_toAb2_of_isCanonical hCanP,
      l1Norm_toAb2_of_isCanonical hCanQ]
    exact hSumLe
  · rw [Finset.not_disjoint_iff] at hDisj
    rcases hDisj with ⟨y, hyP, hyQ⟩
    rcases mem_of_coeff_toAb2_ne_zero p (Finsupp.mem_support_iff.mp hyP) with ⟨a, ha, rfl⟩
    have hyQ' : (toAb2 q).coeff (m⁻¹ * abPt a.1.1 a.1.2) ≠ 0 := by
      rw [Finsupp.mem_support_iff] at hyQ
      intro hZ; apply hyQ
      rw [coeff_single_mul_group, hZ, mul_zero]
    rcases mem_of_coeff_toAb2_ne_zero q hyQ' with ⟨b, hb, hEqB⟩
    have hmEq : abPt (a.1.1 - b.1.1) (a.1.2 - b.1.2) = m := by
      have hMul : m * abPt b.1.1 b.1.2 = abPt a.1.1 a.1.2 := by
        rw [hEqB, mul_inv_cancel_left]
      rw [← abPt_coords m, abPt_mul] at hMul
      rcases abPt_inj hMul with ⟨hx, hy⟩
      have hx' : a.1.1 - b.1.1 = abCoord 0 m := by omega
      have hy' : a.1.2 - b.1.2 = abCoord 1 m := by omega
      rw [hx', hy', abPt_coords]
    have hMemS := mem_candidateShifts2 ha hb
    rcases hAll (a.1.1 - b.1.1, a.1.2 - b.1.2) hMemS with ⟨hPos, hNeg⟩
    rw [← hmEq]
    rcases int_eq_one_or_neg_one_of_natAbs_eq_one hε with rfl | rfl
    · exact checkShiftSign_sound hPos
    · exact checkShiftSign_sound hNeg

/-- High-level pairwise obstruction & `AC3` work bridge from `checkMonomialDistGe`:
if `checkMonomialDistGe (2 * K) (evalFoxDet2 wP0 wP1) (evalFoxDet2 wQ0 wQ1) = true` (`K ≥ 1`), then
`P` and `Q` are strictly separated under `TwoSidedNielsenEquiv` after **arbitrary** `s`-fold
stabilization (`∀ s : ℕ`), AND every rank-2 `ACPath P Q` must satisfy `K ≤ ac3FoxWork path` and
`K ≤ maxPassiveRelLen path * numAC3Steps path`. -/
theorem pairwise_obstruction_of_checkMonomialDistGe
    {P Q : BalancedPresentation 2} {wP0 wP1 wQ0 wQ1 : WordTwo} {K : ℕ}
    (hKP : 1 ≤ K)
    (hwP0 : evalWord wP0 = P 0) (hwP1 : evalWord wP1 = P 1)
    (hwQ0 : evalWord wQ0 = Q 0) (hwQ1 : evalWord wQ1 = Q 1)
    (hCheck : checkMonomialDistGe (2 * K) (evalFoxDet2 wP0 wP1) (evalFoxDet2 wQ0 wQ1) = true) :
    (∀ s : ℕ, ¬ TwoSidedNielsenEquiv (stabilizeIter s P) (stabilizeIter s Q)) ∧
    (∀ path : ACPath P Q,
      K ≤ ac3FoxWork path ∧
      K ≤ maxPassiveRelLen path * numAC3Steps path ∧
      1 ≤ numAC3Steps path) := by
  have hDetP : foxDetAb P = toAb2 (evalFoxDet2 wP0 wP1) :=
    foxDetAb_eq_toAb2_evalFoxDet2 hwP0 hwP1
  have hDetQ : foxDetAb Q = toAb2 (evalFoxDet2 wQ0 wQ1) :=
    foxDetAb_eq_toAb2_evalFoxDet2 hwQ0 hwQ1
  refine ⟨fun s hEqv => ?_, fun path => ?_⟩
  · obtain ⟨m, ε, hε, hMon⟩ := exists_monomial_eq_of_twoSidedNielsenEquiv_stabilizeIter s hEqv
    have hGe := l1Norm_sub_single_ge_of_checkMonomialDistGe hCheck m hε
    rw [← hDetP, ← hDetQ, hMon, sub_self, l1Norm_zero] at hGe
    omega
  · obtain ⟨m, ε, hε, hLe⟩ := exists_monomial_l1Norm_sub_le_two_mul_ac3FoxWork path
    have hGe := l1Norm_sub_single_ge_of_checkMonomialDistGe hCheck m hε
    rw [← hDetP, ← hDetQ] at hGe
    have hWork : K ≤ ac3FoxWork path := by omega
    have hProd : ac3FoxWork path ≤ maxPassiveRelLen path * numAC3Steps path :=
      ac3FoxWork_le_maxPassiveRelLen_mul_numAC3Steps path
    refine ⟨hWork, by omega, ?_⟩
    by_contra hz
    have h0 : numAC3Steps path = 0 := by omega
    rw [h0, Nat.mul_zero] at hProd
    omega

end
end TruthMines.AndrewsCurtisConjecture
