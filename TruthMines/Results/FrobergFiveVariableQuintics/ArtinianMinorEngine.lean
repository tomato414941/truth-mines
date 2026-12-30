module

public import TruthMines.Results.FrobergFiveVariableQuintics.GradedBounds
public import TruthMines.Core.Algebra.ArtinianMinorEngine.ProjectedMinor
public import TruthMines.Core.Verification.ColumnMinorSoundness
public import TruthMines.Results.FrobergFiveVariableQuintics.QuinticEncoding

/-!
# Artinian Monomial Quotient Engine, `GF(2)` Minor Soundness, and Zariski Openness

This module bridges the `GF(2)` binary-search-tree certificate checker
(`QuinticEncoding.lean`) with the graded Hilbert-function framework on `MvPolynomial (Fin 5) K`
(`GradedBounds.lean`):

1. **Monomial Complete-Intersection & High-Count Regimes (`0 ≤ r ≤ 5` and `r ≥ 126`)**:
   Proves over every field `K` that `(X_0^5, ..., X_{r-1}^5)` attains `frobergPredictedHilbert 5 5 r`
   for `0 ≤ r ≤ 5`, and spanning all `126` quintic monomials attains `frobergPredictedHilbert 5 5 r`
   for all `r ≥ 126`.
2. **Soundness of `verifyMinorCert` (`quotientHilbertFunc_le_of_verifyMinorCert`)**:
   Proves that `verifyMinorCert s j m forms bTree bst cTree = true` certifies an `m × m` integer
   Macaulay submatrix `N_ℤ` with `B · N_{ZMod 2} = 1`, hence odd integer determinant `det N_ℤ`,
   forcing `det N_K ≠ 0` over every field `K` with `CharZero K ∨ ringChar K = 2` and bounding
   `hilbert (artinianWitnessForms K forms s) j ≤ |A_j| - m`.
3. **One-Example-to-Principal-Zariski-Open Theorem (`zariski_open_froberg_of_witness`)**:
   Extracts nonsingular maximal minors via Schur-complement induction (`Matrix.det_fromBlocks₁₁`)
   to construct a nonzero universal determinant-product polynomial
   `P ∈ MvPolynomial (Fin r × QuinticMonomial) K` (`P ≠ 0`) on whose principal Zariski-open locus
   `{c | eval c P ≠ 0}` the Hilbert function equals `frobergPredictedHilbert 5 5 r` in all degrees.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.FrobergFiveVariableQuintics

open TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators Matrix

/-! ## Section 1: `Mon5` Exponent Conversion and `RowBST` / `ColTree` Verification Soundness -/

noncomputable abbrev mon5ToFinsupp (m : Mon5) : Fin 5 →₀ ℕ := TruthMines.Core.Verification.ExponentTuple.toFinsupp 4 m

theorem isHomogDeg_iff (j : ℕ) (m : Mon5) :
    isHomogDeg j m = true ↔ (mon5ToFinsupp m).degree = j :=
  TruthMines.Core.Verification.ExponentTuple.isHomogDeg_iff 4 j m

theorem isArtinianDeg_iff (j : ℕ) (m : Mon5) :
    isArtinianDeg j m = true ↔
      (mon5ToFinsupp m).degree = j ∧ ∀ k : Fin 5, mon5ToFinsupp m k < 5 :=
  TruthMines.Core.Verification.ExponentTuple.isArtinianDeg_iff 4 5 j m

/-! ### Lexicographic `cmpMon5` Properties and `RowBST` Lookup Soundness -/

private theorem nat_compare_self (x : ℕ) : compare x x = .eq :=
  Nat.compare_eq_eq.mpr rfl

theorem cmpMon5_eq_eq (a b : Mon5) : cmpMon5 a b = .eq ↔ a = b := by
  unfold cmpMon5
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  by_cases h0 : a0 = b0
  · subst h0; rw [nat_compare_self]
    by_cases h1 : a1 = b1
    · subst h1; rw [nat_compare_self]
      by_cases h2 : a2 = b2
      · subst h2; rw [nat_compare_self]
        by_cases h3 : a3 = b3
        · subst h3; rw [nat_compare_self]
          simp
        · rcases lt_or_gt_of_ne h3 with hlt | hgt
          · simp [Nat.compare_eq_lt.mpr hlt, h3]
          · simp [Nat.compare_eq_gt.mpr hgt, h3]
      · rcases lt_or_gt_of_ne h2 with hlt | hgt
        · simp [Nat.compare_eq_lt.mpr hlt, h2]
        · simp [Nat.compare_eq_gt.mpr hgt, h2]
    · rcases lt_or_gt_of_ne h1 with hlt | hgt
      · simp [Nat.compare_eq_lt.mpr hlt, h1]
      · simp [Nat.compare_eq_gt.mpr hgt, h1]
  · rcases lt_or_gt_of_ne h0 with hlt | hgt
    · simp [Nat.compare_eq_lt.mpr hlt, h0]
    · simp [Nat.compare_eq_gt.mpr hgt, h0]

/-- Strict lexicographic `<` predicate matching `cmpMon5 a b = .lt`. -/
def mon5Lt (a b : Mon5) : Prop :=
  a.1 < b.1 ∨
  (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨
    (a.2.1 = b.2.1 ∧ (a.2.2.1 < b.2.2.1 ∨
      (a.2.2.1 = b.2.2.1 ∧ (a.2.2.2.1 < b.2.2.2.1 ∨
        (a.2.2.2.1 = b.2.2.2.1 ∧ a.2.2.2.2 < b.2.2.2.2)))))))

theorem cmpMon5_eq_lt_iff (a b : Mon5) : cmpMon5 a b = .lt ↔ mon5Lt a b := by
  unfold cmpMon5 mon5Lt
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  rcases lt_trichotomy a0 b0 with h0 | rfl | h0
  · simp [Nat.compare_eq_lt.mpr h0, h0]
  · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
    rcases lt_trichotomy a1 b1 with h1 | rfl | h1
    · simp [Nat.compare_eq_lt.mpr h1, h1]
    · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
      rcases lt_trichotomy a2 b2 with h2 | rfl | h2
      · simp [Nat.compare_eq_lt.mpr h2, h2]
      · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
        rcases lt_trichotomy a3 b3 with h3 | rfl | h3
        · simp [Nat.compare_eq_lt.mpr h3, h3]
        · rw [nat_compare_self]; simp [Nat.compare_eq_lt]
        · simp [Nat.compare_eq_gt.mpr h3, asymm h3, ne_of_gt h3]
      · simp [Nat.compare_eq_gt.mpr h2, asymm h2, ne_of_gt h2]
    · simp [Nat.compare_eq_gt.mpr h1, asymm h1, ne_of_gt h1]
  · simp [Nat.compare_eq_gt.mpr h0, asymm h0, ne_of_gt h0]

theorem cmpMon5_eq_gt_iff (a b : Mon5) : cmpMon5 a b = .gt ↔ mon5Lt b a := by
  unfold cmpMon5 mon5Lt
  rcases a with ⟨a0, a1, a2, a3, a4⟩
  rcases b with ⟨b0, b1, b2, b3, b4⟩
  rcases lt_trichotomy a0 b0 with h0 | rfl | h0
  · simp [Nat.compare_eq_lt.mpr h0, asymm h0, ne_of_gt h0]
  · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
    rcases lt_trichotomy a1 b1 with h1 | rfl | h1
    · simp [Nat.compare_eq_lt.mpr h1, asymm h1, ne_of_gt h1]
    · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
      rcases lt_trichotomy a2 b2 with h2 | rfl | h2
      · simp [Nat.compare_eq_lt.mpr h2, asymm h2, ne_of_gt h2]
      · rw [nat_compare_self]; simp only [lt_irrefl, false_or, true_and]
        rcases lt_trichotomy a3 b3 with h3 | rfl | h3
        · simp [Nat.compare_eq_lt.mpr h3, asymm h3, ne_of_gt h3]
        · rw [nat_compare_self]; simp [Nat.compare_eq_gt]
        · simp [Nat.compare_eq_gt.mpr h3, h3]
      · simp [Nat.compare_eq_gt.mpr h2, h2]
    · simp [Nat.compare_eq_gt.mpr h1, h1]
  · simp [Nat.compare_eq_gt.mpr h0, h0]

theorem mon5Lt_trans {a b c : Mon5} (hab : mon5Lt a b) (hbc : mon5Lt b c) : mon5Lt a c := by
  unfold mon5Lt at hab hbc ⊢
  omega

abbrev optUpperOk := TruthMines.Core.Verification.ColumnMinorChecker.optUpperOk mon5Lt
abbrev optLowerOk := TruthMines.Core.Verification.ColumnMinorChecker.optLowerOk mon5Lt

theorem RowBST.validRange_spec (t : RowBST) (j lo hi : ℕ) (upper lower : Option Mon5)
    (hv : t.validRange j lo hi upper lower = true) :
    lo ≤ hi ∧
    (∀ i, lo ≤ i → i < hi →
      isArtinianDeg j (t.atIdx i) = true ∧
      optUpperOk (t.atIdx i) upper ∧ optLowerOk (t.atIdx i) lower ∧
      t.find? (t.atIdx i) = some i) ∧
    (∀ k idx, t.find? k = some idx → lo ≤ idx ∧ idx < hi ∧ t.atIdx idx = k) :=
  TruthMines.Core.Verification.ColumnMinorChecker.RowBST.validRange_spec cmpMon5 id
    (isArtinianDeg j) mon5Lt cmpMon5_eq_eq cmpMon5_eq_lt_iff cmpMon5_eq_gt_iff
    mon5Lt_trans (0, 0, 0, 0, 0) t lo hi upper lower hv

theorem verifyColTree_spec (s jSub : ℕ) (forms : BTree (List Mon5))
    (bTree : BTree ℕ) (bst : RowBST) (cTree : ColTree)
    (colIdx endIdx endPow2 : ℕ)
    (hv : verifyColTree s jSub forms bTree bst colIdx (2 ^ colIdx) cTree =
      some (endIdx, endPow2)) :
    endIdx = colIdx + cTree.toList.length ∧ endPow2 = 2 ^ endIdx ∧
    ∀ (p : ℕ) (hp : p < cTree.toList.length),
      let pair := cTree.toList[p]'hp
      pair.1 < s ∧ isHomogDeg jSub pair.2 = true ∧
      xorFormTerms bTree bst pair.2 (forms.getD [] pair.1) 0 = 2 ^ (colIdx + p) := by
  refine TruthMines.Core.Verification.ColumnMinorChecker.verifyColTree_spec (fun f u => f < s && isHomogDeg jSub u)
    (fun f u => xorFormTerms bTree bst u (forms.getD [] f) 0) id
    (fun f u pow => f < s ∧ isHomogDeg jSub u = true ∧
      xorFormTerms bTree bst u (forms.getD [] f) 0 = pow)
    ?_ cTree colIdx endIdx endPow2 hv
  intro f u pow hv hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1, hv.2, hx⟩

/-! ## Section 2: Partial Artinian Projections, `0 ≤ r ≤ 5` Attainment, and `r ≥ 126` Span -/

noncomputable section

private def checkArtinianPosUpTo20 : Bool :=
  (List.range 21).all fun j => decide (0 < frobergUntruncatedCoeff 5 5 5 j)

private theorem checkArtinianPosUpTo20_ok : checkArtinianPosUpTo20 = true := by decide

theorem card_partialArtinianExponents5_eq_predicted {r : ℕ} (hr : r ≤ 5) (j : ℕ) :
    (partialArtinianExponents 5 5 r j).card = frobergPredictedHilbert 5 5 r j := by
  by_cases hr4 : r ≤ 4
  · have hpos : ∀ m : ℕ, 0 < frobergUntruncatedCoeff 5 5 r m := by
      intro m
      rw [← card_partialArtinianExponents_eq_froberg 5 5 (by decide) (by decide) hr m]
      have hmem : Finsupp.single (4 : Fin 5) m ∈ partialArtinianExponents 5 5 r m := by
        rw [mem_partialArtinianExponents 5 5]
        refine ⟨by simp, fun k hk => ?_⟩
        have hne : (4 : Fin 5) ≠ k := fun h => by
          have : 4 = k.1 := congrArg Fin.val h
          omega
        simp [hne]
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    unfold frobergPredictedHilbert
    have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 r m := fun m _ => hpos m
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ← card_partialArtinianExponents_eq_froberg 5 5 (by decide) (by decide) hr j]
    simp
  · have hr5 : r = 5 := by omega
    subst hr5
    by_cases hj20 : j ≤ 20
    · have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 5 m := by
        intro m hm
        have hmem : m ∈ List.range 21 := List.mem_range.mpr (by omega)
        exact of_decide_eq_true ((List.all_eq_true.mp checkArtinianPosUpTo20_ok) m hmem)
      unfold frobergPredictedHilbert
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall),
        ← card_partialArtinianExponents_eq_froberg 5 5 (by decide) (by decide) (le_refl 5) j]
      simp
    · have hempty : partialArtinianExponents 5 5 5 j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [mem_partialArtinianExponents 5 5, Finsupp.degree_eq_sum] at hd
        have hle20 : ∑ k : Fin 5, d k ≤ ∑ _k : Fin 5, 4 :=
          Finset.sum_le_sum fun k _ => by have hk := hd.2 k k.isLt; omega
        simp at hle20
        omega
      have hc21 : frobergUntruncatedCoeff 5 5 5 21 ≤ 0 := by decide
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 5 m) := fun hall => by
        have := hall 21 (by omega)
        omega
      rw [hempty, Finset.card_empty]
      unfold frobergPredictedHilbert
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- **Complete-Intersection Attainment (`0 ≤ r ≤ 5`)**: over any field `K` of arbitrary
characteristic, `(X_0^5, ..., X_{r-1}^5)` attains `frobergPredictedHilbert 5 5 r` in every degree. -/
theorem exists_quintic_witness_of_le_5 (K : Type*) [Field K] {r : ℕ} (hr : r ≤ 5) :
    ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 5 5 r j :=
  ⟨purePowerForms 5 5 K r hr, purePowerForms_isHomogeneous 5 5 K r hr, fun j => by
    rw [hilbert_purePowerForms 5 5 (by decide) K hr j, card_partialArtinianExponents5_eq_predicted hr j]⟩

/-- **High-Count Full-Span Attainment (`r ≥ 126`)**: over any field `K` of arbitrary
characteristic, enumerating all `126` quintic monomials (padded with `0`) attains
`frobergPredictedHilbert 5 5 r` in every degree. -/
theorem exists_quintic_witness_of_ge_126 (K : Type*) [Field K] {r : ℕ} (hr : 126 ≤ r) :
    ∃ F : Fin r → MvPolynomial (Fin 5) K,
      (∀ i, (F i).IsHomogeneous 5) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 5 5 r j := by
  have hcard : Fintype.card {d : Fin 5 →₀ ℕ | d.degree = 5} = 126 := by
    rw [card_degSet5]
    decide
  let e := (Fintype.equivFin {d : Fin 5 →₀ ℕ | d.degree = 5}).symm
  let F : Fin r → MvPolynomial (Fin 5) K := fun i =>
    if h : i.1 < Fintype.card {d : Fin 5 →₀ ℕ | d.degree = 5} then
      MvPolynomial.monomial (e ⟨i.1, h⟩).1 1
    else 0
  have hF : ∀ i, (F i).IsHomogeneous 5 := by
    intro i
    dsimp only [F]
    split_ifs with h
    · exact MvPolynomial.isHomogeneous_monomial 1 (e ⟨i.1, h⟩).2
    · exact MvPolynomial.isHomogeneous_zero (σ := Fin 5) (R := K) 5
  have hq5 : hilbert F 5 = 0 := by
    suffices htop : part F 5 = ⊤ by
      have hsum := quotientHilbertFunc_add_finrank F 5
      rw [htop, finrank_top, finrank_homogSpace] at hsum
      omega
    rw [Submodule.eq_top_iff']
    intro p
    rw [mem_part]
    have hp_hom : (p : MvPolynomial (Fin 5) K).IsHomogeneous 5 := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
    refine Ideal.sum_mem _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    let idx := e.symm ⟨d, hd.2⟩
    have hlt_r : idx.1 < r := by omega
    have hF_idx : F ⟨idx.1, hlt_r⟩ = MvPolynomial.monomial d 1 := by
      simp only [F, idx.isLt, ↓reduceDIte]
      have he : e ⟨idx.1, idx.isLt⟩ = ⟨d, hd.2⟩ := e.apply_symm_apply ⟨d, hd.2⟩
      rw [he]
    have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin 5) K).coeff d) =
        MvPolynomial.C ((p : MvPolynomial (Fin 5) K).coeff d) * F ⟨idx.1, hlt_r⟩ := by
      rw [hF_idx, MvPolynomial.C_mul_monomial, mul_one]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨idx.1, hlt_r⟩, rfl⟩)
  refine ⟨F, hF, fun j => ?_⟩
  by_cases hj5 : j < 5
  · rw [quotientHilbertFunc_of_lt_five F hF hj5, frobergPredictedHilbert_of_lt_five r hj5]
  · have hj5' : 5 ≤ j := Nat.not_lt.mp hj5
    rw [hilbert_eq_zero_of_ge (by decide) F hq5 hj5']
    have hc5 : frobergUntruncatedCoeff 5 5 r 5 = 126 - (r : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : 5 / 5 = 1 := rfl
      have hc9 : Nat.choose 9 4 = 126 := by decide
      rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right, hc9]
      ring
    have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 r m) := fun hall => by
      have := hall 5 hj5'
      omega
    unfold frobergPredictedHilbert
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-! ## Section 3: Soundness of `verifyMinorCert` over Characteristic `0` and Characteristic `2` -/

abbrev formOfMonList (K : Type*) [CommSemiring K] (ts : List Mon5) :
    MvPolynomial (Fin 5) K := formOfTerms (n := 4) (fun t : Mon5 => t) K ts

theorem formOfMonList_isHomogeneous (K : Type*) [CommSemiring K] {j : ℕ} {ts : List Mon5}
    (hts : ts.all (isHomogDeg j) = true) :
    (formOfMonList K ts).IsHomogeneous j :=
  formOfTerms_isHomogeneous (n := 4) (fun t : Mon5 => t) K (isHomogDeg j) (fun _ h => h) hts

theorem coeff_monomial_mul_formOfMonList (K : Type*) [CommRing K] (u r : Mon5)
    (ts : List Mon5) :
    (MvPolynomial.monomial (mon5ToFinsupp u) (1 : K) * formOfMonList K ts).coeff
        (mon5ToFinsupp r) =
      (((ts.filter fun t => decide (addMon5 u t = r)).length : ℕ) : K) :=
  coeff_monomial_mul_formOfTerms (n := 4) (fun t : Mon5 => t) K u r ts

abbrev artinianWitnessForms (K : Type*) [Field K] (forms : BTree (List Mon5)) (s : ℕ) :
    Fin (5 + s) → MvPolynomial (Fin 5) K := artinianForms (fun t : Mon5 => t) 5 K forms s

theorem artinianWitnessForms_isHomogeneous (K : Type*) [Field K]
    (forms : BTree (List Mon5)) (s : ℕ)
    (hforms : forms.all (fun ts => ts.all (isHomogDeg 5)) = true) :
    ∀ i, (artinianWitnessForms K forms s i).IsHomogeneous 5 :=
  artinianForms_isHomogeneous (n := 4) (fun t : Mon5 => t) 5 K forms s
    (isHomogDeg 5) (fun _ h => h) hforms

theorem artinianWitnessForms_castLE (K : Type*) [Field K]
    (forms : BTree (List Mon5)) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    (fun i : Fin (5 + s₀) =>
      artinianWitnessForms K forms s (Fin.castLE (Nat.add_le_add_left hs 5) i)) =
      artinianWitnessForms K forms s₀ :=
  artinianForms_castLE (n := 4) (fun t : Mon5 => t) 5 K forms hs

private theorem xorFormTerms_zmod2_sum {m : ℕ} (bTree : BTree ℕ) (bst : RowBST)
    (j : ℕ) (hbst : bst.validRange j 0 m none none = true)
    (i : Fin m) (u : Mon5) (ts : List Mon5) (acc : ℕ) :
    (if (xorFormTerms bTree bst u ts acc).testBit i.1 then (1 : ZMod 2) else 0) =
      (if acc.testBit i.1 then (1 : ZMod 2) else 0) +
      ∑ r : Fin m,
        (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
          (((ts.filter fun t => decide (addMon5 u t = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
  obtain ⟨_, ha, hf⟩ := RowBST.validRange_spec bst j 0 m none none hbst
  refine TruthMines.Core.Verification.ColumnMinorChecker.xorTerms_zmod2_sum bTree
    (fun t => bst.find? (addMon5 u t))
    (fun t r => decide (addMon5 u t = bst.atIdx r.1)) i ts acc ?_ ?_
  · intro t ht idx h
    exact (hf _ _ h).2.1
  · intro t ht r
    rw [decide_eq_true_eq]
    constructor
    · intro h
      exact (hf _ _ h).2.2.symm
    · intro h
      rw [h]
      exact (ha r.1 (Nat.zero_le _) r.2).2.2.2

/-- **Soundness of `verifyMinorCert`**: over any field `K` of characteristic `0` or `2`, a
certified `m × m` minor bounds `hilbert (artinianWitnessForms K forms s) j` above by
`(partialArtinianExponents 5 5 5 j).card - m`. -/
theorem quotientHilbertFunc_le_of_verifyMinorCert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s j m : ℕ} {forms : BTree (List Mon5)}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true) :
    hilbert (artinianWitnessForms K forms s) j ≤
      (partialArtinianExponents 5 5 5 j).card - m := by
  change ((5 ≤ j && forms.all (fun ts => ts.all (isHomogDeg 5))) && bst.validRange j 0 m none none &&
    (match verifyColTree s (j - 5) forms bTree bst 0 1 cTree with
    | none => false
    | some (endIdx, _) => endIdx == m)) = true at hcert
  cases hvc : verifyColTree s (j - 5) forms bTree bst 0 1 cTree with
  | none =>
    rw [hvc] at hcert
    simp at hcert
  | some res =>
    rw [hvc] at hcert
    rcases res with ⟨endIdx, endPow2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨hj5, hforms⟩, hbst⟩, hend_eq⟩
    subst endIdx
    obtain ⟨_, hbst_at, _⟩ := RowBST.validRange_spec bst j 0 m none none hbst
    obtain ⟨hlen, _, hcol_spec⟩ := verifyColTree_spec s (j - 5) forms bTree bst cTree 0
      m endPow2 hvc
    simp only [zero_add] at hlen hcol_spec
    let cols := cTree.toList
    have hcols_len : cols.length = m := hlen.symm
    let colPair : Fin m → ℕ × Mon5 := fun p => cols[p.1]'(by omega)
    let N_Z : Matrix (Fin m) (Fin m) ℤ := fun r p =>
      (((forms.getD [] (colPair p).1).filter
        (fun t => decide (addMon5 (colPair p).2 t = bst.atIdx r.1))).length : ℤ)
    let B_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) := fun i r =>
      if (bTree.getD 0 r.1).testBit i.1 then 1 else 0
    let N_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) :=
      (Int.castRingHom (ZMod 2)).mapMatrix N_Z
    have hBN : B_mod2 * N_mod2 = 1 := by
      ext i p
      rw [Matrix.mul_apply, Matrix.one_apply]
      obtain ⟨_, _, hxor_p⟩ := hcol_spec p.1 (by omega)
      have hsum_z2 := xorFormTerms_zmod2_sum bTree bst j hbst i (colPair p).2
        (forms.getD [] (colPair p).1) 0
      simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum_z2
      have hcast_eq :
          (∑ r : Fin m, B_mod2 i r * N_mod2 r p) =
          ∑ r : Fin m,
            (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
              ((((forms.getD [] (colPair p).1).filter
                fun t => decide (addMon5 (colPair p).2 t = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        change B_mod2 i r * (Int.castRingHom (ZMod 2)) (N_Z r p) = _
        dsimp only [B_mod2, N_Z]
        simp
      rw [hcast_eq, ← hsum_z2, hxor_p, Nat.testBit_two_pow]
      by_cases hip : i = p
      · subst hip; simp
      · have hne : p.1 ≠ i.1 := fun h => hip (Fin.ext h.symm)
        simp [hip, hne]
    let N_K : Matrix (Fin m) (Fin m) K := (Int.castRingHom K).mapMatrix N_Z
    have hdet_K : N_K.det ≠ 0 := det_cast_ne_zero_of_mod2_left_inverse hchar N_Z B_mod2 hBN
    let F := artinianWitnessForms K forms s
    let rowExp : Fin m → ↥(partialArtinianExponents 5 5 5 j) := fun r =>
      ⟨mon5ToFinsupp (bst.atIdx r.1), by
        rw [mem_partialArtinianExponents 5 5]
        have ha := (isArtinianDeg_iff j (bst.atIdx r.1)).mp
          (hbst_at r.1 (Nat.zero_le _) r.2).1
        exact ⟨ha.1, fun k _ => ha.2 k⟩⟩
    let vSub : Fin m → Piece 5 K j := fun p =>
      ⟨MvPolynomial.monomial (mon5ToFinsupp (colPair p).2) (1 : K) *
        formOfMonList K (forms.getD [] (colPair p).1), by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        obtain ⟨_, hdeg_u, _⟩ := hcol_spec p.1 (by omega)
        have hu : (MvPolynomial.monomial (mon5ToFinsupp (colPair p).2) (1 : K)).IsHomogeneous (j - 5) :=
          MvPolynomial.isHomogeneous_monomial 1 ((isHomogDeg_iff (j - 5) _).mp hdeg_u)
        have hf : (formOfMonList K (forms.getD [] (colPair p).1)).IsHomogeneous 5 :=
          formOfMonList_isHomogeneous K
            (BTree.all_getD (fun ts => ts.all (isHomogDeg 5)) [] rfl forms hforms _)
        simpa [show (j - 5) + 5 = j by omega] using hu.mul hf⟩
    have hvSub_mem : ∀ p : Fin m, vSub p ∈ part F j := by
      intro p
      rw [mem_part]
      obtain ⟨hfp_lt, _, _⟩ := hcol_spec p.1 (by omega)
      have hcp_lt : (colPair p).1 < s := hfp_lt
      let idxF : Fin (5 + s) := ⟨5 + (colPair p).1, by omega⟩
      have hF_eq : F idxF = formOfMonList K (forms.getD [] (colPair p).1) := by
        unfold F artinianWitnessForms artinianForms
        have hnot : ¬ (5 + (colPair p).1) < 5 := by omega
        simp [idxF, hnot]
      change MvPolynomial.monomial (mon5ToFinsupp (colPair p).2) (1 : K) *
        formOfMonList K (forms.getD [] (colPair p).1) ∈ Ideal.span (Set.range F)
      rw [← hF_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨idxF, rfl⟩)
    have hker_sub : LinearMap.ker (partialArtinianProj 5 5 K 5 j) ≤ part F j := by
      rw [ker_partialArtinianProj_eq 5 5 K (le_refl 5) j]
      intro q hq
      rw [mem_part] at hq ⊢
      refine Ideal.span_mono ?_ hq
      rintro _ ⟨i, rfl⟩
      refine ⟨⟨i.1, by omega⟩, ?_⟩
      simp [F, artinianWitnessForms, artinianForms, i.isLt, purePowerForms]
    apply hilbert_le_of_projected_minor (by decide) F hker_sub rowExp vSub hvSub_mem N_K hdet_K
    intro r p
    have hcoeff := coeff_monomial_mul_formOfMonList K (colPair p).2 (bst.atIdx r.1)
      (forms.getD [] (colPair p).1)
    change (((((forms.getD [] (colPair p).1).filter
      fun t => decide (addMon5 (colPair p).2 t = bst.atIdx r.1)).length : ℤ) : K)) =
      (vSub p : MvPolynomial (Fin 5) K).coeff (mon5ToFinsupp (bst.atIdx r.1))
    rw [Int.cast_natCast, ← hcoeff]

/-! ## Section 4: Schur-Complement Minor Extraction and Principal Zariski Openness -/

theorem quinticTupleOfCoeffs_isHomogeneous {R : Type*} [CommSemiring R] {r : ℕ}
    (c : Fin r × QuinticMonomial → R) :
    ∀ i, (quinticTupleOfCoeffs c i).IsHomogeneous 5 :=
  fun _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
    MvPolynomial.isHomogeneous_monomial _ ((mem_quinticExpFinset m.1).mp m.2)

/-- Extracts the `Fin r × QuinticMonomial` coefficient vector of any `r`-tuple of polynomials. -/
def coeffsOfQuinticTuple {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) R) : Fin r × QuinticMonomial → R :=
  fun p => (F p.1).coeff p.2.1

theorem quinticTupleOfCoeffs_coeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 5) R) (hF : ∀ i, (F i).IsHomogeneous 5) :
    quinticTupleOfCoeffs (coeffsOfQuinticTuple F) = F := by
  funext i
  ext d
  simp only [quinticTupleOfCoeffs, coeffsOfQuinticTuple, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = 5
  · have hd_mem : d ∈ quinticExpFinset := (mem_quinticExpFinset d).mpr hd
    let m₀ : ↥quinticExpFinset := ⟨d, hd_mem⟩
    have hite : ∀ m ∈ quinticExpFinset.attach,
        (if m.1 = d then (F i).coeff m.1 else 0) =
          if m = m₀ then (F i).coeff d else 0 := by
      intro m _
      by_cases hm : m = m₀
      · subst hm; simp [m₀]
      · have hne : m.1 ≠ d := fun h => hm (Subtype.ext h)
        simp [hm, hne]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ m₀]
    have hmem : m₀ ∈ quinticExpFinset.attach := Finset.mem_attach _ m₀
    exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
  · rw [(hF i).coeff_eq_zero hd]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm5 : m.1.degree = 5 := (mem_quinticExpFinset m.1).mp m.2
    have hne : m.1 ≠ d := fun h => hd (h ▸ hm5)
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

/-- Explicit Macaulay matrix entry over `R` in degree `j ≥ 5`, indexed by `homogExponents5`. -/
def macaulayEntry {R : Type*} [CommRing R] {r : ℕ}
    (c : Fin r × QuinticMonomial → R) (j : ℕ)
    (d : ↥(homogExponents5 j)) (col : Fin r × ↥(homogExponents5 (j - 5))) : R :=
  ∑ m ∈ quinticExpFinset.attach,
    if col.2.1 + m.1 = d.1 then c (col.1, ⟨m.1, (mem_quinticExpFinset m.1).mp m.2⟩) else 0

/-- Universal Macaulay matrix with entries in `MvPolynomial (Fin r × QuinticMonomial) K`. -/
def univMacaulayMatrix (K : Type*) [Field K] (r j : ℕ) :
    Matrix ↥(homogExponents5 j) (Fin r × ↥(homogExponents5 (j - 5)))
      (MvPolynomial (Fin r × QuinticMonomial) K) :=
  Matrix.of (macaulayEntry (fun v => MvPolynomial.X v) j)

theorem macaulayEntry_eq_coeff {K : Type*} [Field K] {r : ℕ}
    (c : Fin r × QuinticMonomial → K) (j : ℕ)
    (d : ↥(homogExponents5 j))
    (col : Fin r × ↥(homogExponents5 (j - 5))) :
    macaulayEntry c j d col =
      (MvPolynomial.monomial col.2.1 (1 : K) * quinticTupleOfCoeffs c col.1).coeff d.1 := by
  simp only [macaulayEntry, quinticTupleOfCoeffs, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

theorem finrank_ideal_eq_span_macaulayCols {K : Type*} [Field K] {r : ℕ}
    (c : Fin r × QuinticMonomial → K) (j : ℕ) (hj : 5 ≤ j) :
    Module.finrank K (part (quinticTupleOfCoeffs c) j) =
      Module.finrank K
        (Submodule.span K
          (Set.range fun col : Fin r × ↥(homogExponents5 (j - 5)) =>
            fun d : ↥(homogExponents5 j) => macaulayEntry c j d col)) := by
  let F := quinticTupleOfCoeffs c
  have hF := quinticTupleOfCoeffs_isHomogeneous c
  refine finrank_eq_span_of_macaulayMap hj F hF homogExponents5 mem_homogExponents5
    _ (macaulayMap F hF j hj) (part_eq_range_macaulayMap F hF j hj)
    (mem_part F j) (fun _ => rfl) (macaulayEntry c j) ?_
  exact macaulayEntry_eq_coeff c j

/-- **One-Example-to-Principal-Zariski-Open Theorem (`r ≥ 6`)**: from any single witness `r`-tuple
`F₀` attaining `frobergPredictedHilbert 5 5 r`, constructs a nonzero universal polynomial
`P ∈ MvPolynomial (Fin r × QuinticMonomial) K` (`P ≠ 0`) whose principal Zariski-open locus
`{c | eval c P ≠ 0}` contains `coeffsOfQuinticTuple F₀` and attains `frobergPredictedHilbert 5 5 r`
in **every** degree `j : ℕ`. -/
theorem zariski_open_froberg_of_witness {K : Type*} [Field K] {r : ℕ} (hr : 6 ≤ r)
    (F₀ : Fin r → MvPolynomial (Fin 5) K) (hF₀ : ∀ i, (F₀ i).IsHomogeneous 5)
    (hwit : ∀ j : ℕ, hilbert F₀ j = frobergPredictedHilbert 5 5 r j) :
    ∃ P : MvPolynomial (Fin r × QuinticMonomial) K,
      P ≠ 0 ∧
      MvPolynomial.eval (coeffsOfQuinticTuple F₀) P ≠ 0 ∧
      ∀ c : Fin r × QuinticMonomial → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ,
          hilbert (quinticTupleOfCoeffs c) j =
            frobergPredictedHilbert 5 5 r j := by
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : Fin r × QuinticMonomial → K, coeffsOfQuinticTuple F₀ = c₀ :=
    ⟨_, rfl⟩
  rw [hc₀_def]
  have hc₀_eq : quinticTupleOfCoeffs c₀ = F₀ := by
    rw [← hc₀_def]
    exact quinticTupleOfCoeffs_coeffs F₀ hF₀
  have hdeg_poly : ∀ j : ℕ, 5 ≤ j →
      ∃ Δ : MvPolynomial (Fin r × QuinticMonomial) K,
        MvPolynomial.eval c₀ Δ ≠ 0 ∧
        ∀ c : Fin r × QuinticMonomial → K,
          MvPolynomial.eval c Δ ≠ 0 →
          hilbert (quinticTupleOfCoeffs c) j ≤
            frobergPredictedHilbert 5 5 r j := by
    intro j hj5
    obtain ⟨k, hk_def⟩ :
        ∃ k : ℕ, Module.finrank K (part (quinticTupleOfCoeffs c₀) j) = k :=
      ⟨_, rfl⟩
    have hk_sum : frobergPredictedHilbert 5 5 r j + k = Nat.choose (j + 4) 4 := by
      have hq := quotientHilbertFunc_add_finrank (quinticTupleOfCoeffs c₀) j
      rwa [hk_def, hc₀_eq, hwit j] at hq
    obtain ⟨Δ, hΔ, hbound⟩ := exists_minor_of_specialization
      (univMacaulayMatrix K r j) (fun c => macaulayEntry c j) (by
        intro c x y
        simp only [univMacaulayMatrix, Matrix.of_apply, macaulayEntry, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · exact MvPolynomial.eval_X _
        · exact map_zero _) c₀ k
      ((finrank_ideal_eq_span_macaulayCols c₀ j hj5).symm.trans hk_def)
    refine ⟨Δ, hΔ, fun c hc_ne => ?_⟩
    have hk_le : k ≤ Module.finrank K (part (quinticTupleOfCoeffs c) j) := by
      rw [finrank_ideal_eq_span_macaulayCols c j hj5]
      exact hbound c hc_ne
    have hqc := quotientHilbertFunc_add_finrank (quinticTupleOfCoeffs c) j
    omega
  choose Δ hΔ₀ hΔ_ub using fun j : {j : ℕ // j ∈ Finset.Icc 5 13} =>
    hdeg_poly j.1 (Finset.mem_Icc.mp j.2).1
  let P : MvPolynomial (Fin r × QuinticMonomial) K :=
    ∏ j : {j : ℕ // j ∈ Finset.Icc 5 13}, Δ j
  have heval₀ : MvPolynomial.eval c₀ P ≠ 0 := by
    dsimp only [P]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hΔ₀ j
  have hP_ne : P ≠ 0 := fun h0 => heval₀ (by simp [h0])
  refine ⟨P, hP_ne, heval₀, fun c hc_ne => ?_⟩
  have hall_ne : ∀ j : {j : ℕ // j ∈ Finset.Icc 5 13}, MvPolynomial.eval c (Δ j) ≠ 0 := by
    dsimp only [P] at hc_ne
    rw [map_prod, Finset.prod_ne_zero_iff] at hc_ne
    exact fun j => hc_ne j (Finset.mem_univ j)
  have hub_13 : ∀ j : ℕ, 5 ≤ j → j ≤ 13 →
      hilbert (quinticTupleOfCoeffs c) j ≤ frobergPredictedHilbert 5 5 r j :=
    fun j hj5 hj13 => hΔ_ub ⟨j, Finset.mem_Icc.mpr ⟨hj5, hj13⟩⟩ c
      (hall_ne ⟨j, Finset.mem_Icc.mpr ⟨hj5, hj13⟩⟩)
  have hex_nonpos : ∃ m ≤ 13, frobergUntruncatedCoeff 5 5 r m ≤ 0 := by
    have hz13 := frobergPredictedHilbert_five_eq_zero_of_ge_13 hr (le_refl 13)
    unfold frobergPredictedHilbert at hz13
    by_contra hno
    have hall_pos : ∀ m ≤ 13, 0 < frobergUntruncatedCoeff 5 5 r m := by
      intro m hm
      by_contra hnp
      exact hno ⟨m, hm, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall_pos)] at hz13
    have h13 := hall_pos 13 (le_refl 13)
    omega
  rcases hex_nonpos with ⟨m₀, hm₀_le, hm₀_np⟩
  have hm₀_ge5 : 5 ≤ m₀ := by
    by_contra hlt5
    have hlt5' : m₀ < 5 := Nat.not_le.mp hlt5
    have hpos : (0 : ℤ) < (Nat.choose (m₀ + 4) 4 : ℤ) :=
      Int.natCast_pos.mpr (Nat.choose_pos (by omega))
    have hc_lt5 : frobergUntruncatedCoeff 5 5 r m₀ = (Nat.choose (m₀ + 4) 4 : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : m₀ / 5 = 0 := Nat.div_eq_of_lt hlt5'
      rw [hdiv]
      simp
    omega
  have hfp_m₀ : frobergPredictedHilbert 5 5 r m₀ = 0 := by
    unfold frobergPredictedHilbert
    have hnot : ¬ (∀ m ≤ m₀, 0 < frobergUntruncatedCoeff 5 5 r m) := fun h => by
      have := h m₀ (le_refl m₀)
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hq_m₀ : hilbert (quinticTupleOfCoeffs c) m₀ = 0 := by
    have := hub_13 m₀ hm₀_ge5 hm₀_le
    omega
  by_cases hm₀_eq5 : m₀ = 5
  · subst hm₀_eq5
    intro j
    by_cases hj5 : j < 5
    · rw [quotientHilbertFunc_of_lt_five _ (quinticTupleOfCoeffs_isHomogeneous c) hj5,
        frobergPredictedHilbert_of_lt_five r hj5]
    · have hj5' : 5 ≤ j := Nat.not_lt.mp hj5
      rw [hilbert_eq_zero_of_ge (by decide) _ hq_m₀ hj5']
      unfold frobergPredictedHilbert
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 5 5 r m) := fun h => by
        have := h 5 hj5'
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  · have hq_sub : m₀ - 1 + 1 = m₀ := by omega
    refine quotientHilbertFunc_eq_froberg_of_upper_bounds hr
      (quinticTupleOfCoeffs c) (quinticTupleOfCoeffs_isHomogeneous c)
      (q := m₀ - 1) (by rwa [hq_sub]) (by rwa [hq_sub]) ?_
    intro j hj5 hjq
    exact hub_13 j hj5 (by omega)

end

end TruthMines.FrobergFiveVariableQuintics
