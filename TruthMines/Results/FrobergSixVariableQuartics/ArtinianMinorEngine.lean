module

public import TruthMines.Results.FrobergSixVariableQuartics.GradedBounds
public import TruthMines.Core.Algebra.ArtinianMinorEngine.ProjectedMinor
public import TruthMines.Core.Verification.ColumnMinorSoundness
public import TruthMines.Results.FrobergSixVariableQuartics.QuarticEncoding

/-!
# Artinian Monomial Quotient Engine, 24-Bit Packed `GF(2)` Minor Soundness, and Zariski Openness

This module bridges the 24-bit packed `GF(2)` binary-search-tree certificate checker
(`QuarticEncoding.lean`) with the graded Hilbert-function framework on `MvPolynomial (Fin 6) K`
(`GradedBounds.lean`):

1. **Monomial Complete-Intersection & High-Count Regimes (`0 ≤ r ≤ 6` and `r ≥ 126`)**:
   Proves over every field `K` that `(X_0^4, ..., X_{r-1}^4)` attains `frobergPredictedHilbert 6 4 r`
   for `0 ≤ r ≤ 6`, and spanning all `126` quartic monomials attains `frobergPredictedHilbert 6 4 r`
   for all `r ≥ 126`.
2. **Soundness of `verifyMinorCert` (`quotientHilbertFunc_le_of_verifyMinorCert`)**:
   Proves carry-free base-`16` injectivity of `packMon6` on degree-`≤ 15` tuples and shows that
   `verifyMinorCert s j m forms bTree bst cTree = true` certifies an `m × m` integer Macaulay
   submatrix `N_ℤ` with `B · N_{ZMod 2} = 1`, hence odd integer determinant `det N_ℤ`, forcing
   `det N_K ≠ 0` over every field `K` with `CharZero K ∨ ringChar K = 2` and bounding
   `hilbert (artinianWitnessForms K forms s) j ≤ |A_j| - m`.
3. **One-Example-to-Principal-Zariski-Open Theorem (`zariski_open_froberg_of_witness`)**:
   Extracts nonsingular maximal minors via Schur-complement induction (`Matrix.det_fromBlocks₁₁`)
   to construct a nonzero universal determinant-product polynomial
   `P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) on whose principal Zariski-open locus
   `{c | eval c P ≠ 0}` the Hilbert function equals `frobergPredictedHilbert 6 4 r` in all degrees.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.FrobergSixVariableQuartics

open TruthMines.Core.Algebra.ArtinianMinorEngine

open MvPolynomial Module
open scoped BigOperators Matrix

/-! ## Section 1: `Mon6` Packing Injectivity and `RowBST` / `ColTree` Verification Soundness -/

noncomputable abbrev mon6ToFinsupp (m : Mon6) : Fin 6 →₀ ℕ := TruthMines.Core.Verification.ExponentTuple.toFinsupp 5 m

theorem isHomogDeg_iff (j : ℕ) (m : Mon6) :
    isHomogDeg j m = true ↔ (mon6ToFinsupp m).degree = j :=
  TruthMines.Core.Verification.ExponentTuple.isHomogDeg_iff 5 j m

theorem isArtinianDeg_iff (j : ℕ) (m : Mon6) :
    isArtinianDeg j m = true ↔
      (mon6ToFinsupp m).degree = j ∧ ∀ k : Fin 6, mon6ToFinsupp m k < 4 :=
  TruthMines.Core.Verification.ExponentTuple.isArtinianDeg_iff 5 4 j m

/-! ### Base-`16` `packMon6` Additivity, Bounded Injectivity, and `RowBST` Soundness -/

theorem packMon6_add (a b : Mon6) : packMon6 (addMon6 a b) = packMon6 a + packMon6 b := by
  unfold packMon6 addMon6
  simp only [TruthMines.Core.Verification.ExponentTuple.add]
  ring

/-- Every coordinate of `m` is `< 16` (carry-free base-`16` domain). -/
def mon6Bounded16 (m : Mon6) : Prop :=
  m.1 < 16 ∧ m.2.1 < 16 ∧ m.2.2.1 < 16 ∧ m.2.2.2.1 < 16 ∧ m.2.2.2.2.1 < 16 ∧ m.2.2.2.2.2 < 16

theorem packMon6_injective {a b : Mon6} (ha : mon6Bounded16 a) (hb : mon6Bounded16 b)
    (h : packMon6 a = packMon6 b) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5⟩
  unfold mon6Bounded16 at ha hb
  unfold packMon6 at h
  dsimp only at ha hb h
  have h5 : a5 = b5 := by omega
  have h4 : a4 = b4 := by omega
  have h3 : a3 = b3 := by omega
  have h2 : a2 = b2 := by omega
  have h1 : a1 = b1 := by omega
  have h0 : a0 = b0 := by omega
  subst h0 h1 h2 h3 h4 h5
  rfl

theorem mon6Bounded16_of_isArtinianDeg {j : ℕ} {m : Mon6} (h : isArtinianDeg j m = true) :
    mon6Bounded16 m := by
  rcases m with ⟨m0, m1, m2, m3, m4, m5⟩
  unfold isArtinianDeg at h
  simp only [TruthMines.Core.Verification.ExponentTuple.isArtinianDeg, TruthMines.Core.Verification.ExponentTuple.allBelow, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold mon6Bounded16
  dsimp only at h ⊢
  omega

theorem mon6Bounded16_addMon6_of_homog {jSub : ℕ} {u t : Mon6}
    (hj : jSub + 4 ≤ 15) (hu : isHomogDeg jSub u = true) (ht : isHomogDeg 4 t = true) :
    mon6Bounded16 (addMon6 u t) := by
  rcases u with ⟨u0, u1, u2, u3, u4, u5⟩
  rcases t with ⟨t0, t1, t2, t3, t4, t5⟩
  unfold isHomogDeg at hu ht
  simp only [TruthMines.Core.Verification.ExponentTuple.isHomogDeg, TruthMines.Core.Verification.ExponentTuple.degree, beq_iff_eq] at hu ht
  unfold mon6Bounded16 addMon6
  simp only [TruthMines.Core.Verification.ExponentTuple.add]
  omega

abbrev optUpperNatOk := TruthMines.Core.Verification.ColumnMinorChecker.optUpperOk (fun a b : Nat => a < b)
abbrev optLowerNatOk := TruthMines.Core.Verification.ColumnMinorChecker.optLowerOk (fun a b : Nat => a < b)

theorem RowBST.validRange_spec (t : RowBST) (j lo hi : ℕ) (upper lower : Option ℕ)
    (hv : t.validRange j lo hi upper lower = true) :
    lo ≤ hi ∧
    (∀ i, lo ≤ i → i < hi →
      isArtinianDeg j (t.atIdx i) = true ∧
      optUpperNatOk (packMon6 (t.atIdx i)) upper ∧
      optLowerNatOk (packMon6 (t.atIdx i)) lower ∧
      t.find? (packMon6 (t.atIdx i)) = some i) ∧
    (∀ k idx, t.find? k = some idx → lo ≤ idx ∧ idx < hi ∧ packMon6 (t.atIdx idx) = k) := by
  obtain ⟨hle, ha, hf⟩ := TruthMines.Core.Verification.ColumnMinorChecker.RowBST.validRange_spec
    compare Prod.snd (fun p : Mon6 × Nat => p.2 == packMon6 p.1 && isArtinianDeg j p.1)
    (fun x y : Nat => x < y) (fun _ _ => Nat.compare_eq_eq)
    (fun _ _ => Nat.compare_eq_lt) (fun _ _ => Nat.compare_eq_gt)
    Nat.lt_trans ((0, 0, 0, 0, 0, 0), 0) t lo hi upper lower hv
  let raw : ℕ → Mon6 × Nat := fun i =>
    TruthMines.Core.Verification.ColumnMinorChecker.RowBST.atIdx ((0, 0, 0, 0, 0, 0), 0) t i
  have hkey (i : ℕ) (hl : lo ≤ i) (hh : i < hi) :
      (raw i).2 = packMon6 (t.atIdx i) ∧ isArtinianDeg j (t.atIdx i) = true := by
    have hk := (ha i hl hh).1
    change ((raw i).2 == packMon6 (raw i).1 && isArtinianDeg j (raw i).1) = true at hk
    simpa only [Bool.and_eq_true, beq_iff_eq] using hk
  refine ⟨hle, ?_, ?_⟩
  · intro i hl hh
    obtain ⟨hk, hdeg⟩ := hkey i hl hh
    obtain ⟨_, hu, hd, hfind⟩ := ha i hl hh
    change optUpperNatOk (raw i).2 upper at hu
    change optLowerNatOk (raw i).2 lower at hd
    change t.find? (raw i).2 = some i at hfind
    rw [hk] at hu hd hfind
    exact ⟨hdeg, hu, hd, hfind⟩
  · intro k idx h
    obtain ⟨hl, hh, hk⟩ := hf k idx h
    change (raw idx).2 = k at hk
    exact ⟨hl, hh, (hkey idx hl hh).1.symm.trans hk⟩

theorem verifyColTree_spec (s jSub : ℕ) (forms : BTree (List (Mon6 × ℕ)))
    (bTree : BTree ℕ) (bst : RowBST) (cTree : ColTree)
    (colIdx endIdx endPow2 : ℕ)
    (hv : verifyColTree s jSub forms bTree bst colIdx (2 ^ colIdx) cTree =
      some (endIdx, endPow2)) :
    endIdx = colIdx + cTree.toList.length ∧ endPow2 = 2 ^ endIdx ∧
    ∀ (p : ℕ) (hp : p < cTree.toList.length),
      let pair := cTree.toList[p]'hp
      pair.1 < s ∧ isHomogDeg jSub pair.2 = true ∧
      xorFormTerms bTree bst (packMon6 pair.2) (forms.getD [] pair.1) 0 = 2 ^ (colIdx + p) := by
  refine TruthMines.Core.Verification.ColumnMinorChecker.verifyColTree_spec (fun f (p : Mon6 × ℕ) => f < s && p.2 == packMon6 p.1 && isHomogDeg jSub p.1)
    (fun f (p : Mon6 × ℕ) => xorFormTerms bTree bst p.2 (forms.getD [] f) 0) Prod.fst
    (fun f u pow => f < s ∧ isHomogDeg jSub u = true ∧
      xorFormTerms bTree bst (packMon6 u) (forms.getD [] f) 0 = pow)
    ?_ cTree colIdx endIdx endPow2 hv
  intro f p pow hv hx
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨⟨hflt, hk⟩, hdeg⟩
  rw [hk] at hx
  exact ⟨hflt, hdeg, hx⟩

/-! ## Section 2: Partial Artinian Projections, `0 ≤ r ≤ 6` Attainment, and `r ≥ 126` Span -/

noncomputable section

private def checkArtinianPosUpTo18 : Bool :=
  (List.range 19).all fun j => decide (0 < frobergUntruncatedCoeff 6 4 6 j)

private theorem checkArtinianPosUpTo18_ok : checkArtinianPosUpTo18 = true := by decide

theorem card_partialArtinianExponents6_eq_predicted {r : ℕ} (hr : r ≤ 6) (j : ℕ) :
    (partialArtinianExponents 6 4 r j).card = frobergPredictedHilbert 6 4 r j := by
  by_cases hr5 : r ≤ 5
  · have hpos : ∀ m : ℕ, 0 < frobergUntruncatedCoeff 6 4 r m := by
      intro m
      rw [← card_partialArtinianExponents_eq_froberg 6 4 (by decide) (by decide) hr m]
      have hmem : Finsupp.single (5 : Fin 6) m ∈ partialArtinianExponents 6 4 r m := by
        rw [mem_partialArtinianExponents 6 4]
        refine ⟨by simp, fun k hk => ?_⟩
        have hne : (5 : Fin 6) ≠ k := fun h => by
          have : 5 = k.1 := congrArg Fin.val h
          omega
        simp [hne]
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    unfold frobergPredictedHilbert
    have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m := fun m _ => hpos m
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ← card_partialArtinianExponents_eq_froberg 6 4 (by decide) (by decide) hr j]
    simp
  · have hr6 : r = 6 := by omega
    subst hr6
    by_cases hj18 : j ≤ 18
    · have hall : ∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 6 m := by
        intro m hm
        have hmem : m ∈ List.range 19 := List.mem_range.mpr (by omega)
        exact of_decide_eq_true ((List.all_eq_true.mp checkArtinianPosUpTo18_ok) m hmem)
      unfold frobergPredictedHilbert
      rw [ite_eq_left_of_eq_true _ _ (eq_true hall),
        ← card_partialArtinianExponents_eq_froberg 6 4 (by decide) (by decide) (le_refl 6) j]
      simp
    · have hempty : partialArtinianExponents 6 4 6 j = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro d hd
        rw [mem_partialArtinianExponents 6 4, Finsupp.degree_eq_sum] at hd
        have hle18 : ∑ k : Fin 6, d k ≤ ∑ _k : Fin 6, 3 :=
          Finset.sum_le_sum fun k _ => by have hk := hd.2 k k.isLt; omega
        simp at hle18
        omega
      have hc19 : frobergUntruncatedCoeff 6 4 6 19 ≤ 0 := by decide
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 6 m) := fun hall => by
        have := hall 19 (by omega)
        omega
      rw [hempty, Finset.card_empty]
      unfold frobergPredictedHilbert
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-- **Complete-Intersection Attainment (`0 ≤ r ≤ 6`)**: over any field `K` of arbitrary
characteristic, `(X_0^4, ..., X_{r-1}^4)` attains `frobergPredictedHilbert 6 4 r` in every degree. -/
theorem exists_quartic_witness_of_le_6 (K : Type*) [Field K] {r : ℕ} (hr : r ≤ 6) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 6 4 r j :=
  ⟨purePowerForms 6 4 K r hr, purePowerForms_isHomogeneous 6 4 K r hr, fun j => by
    rw [hilbert_purePowerForms 6 4 (by decide) K hr j, card_partialArtinianExponents6_eq_predicted hr j]⟩

/-- **High-Count Full-Span Attainment (`r ≥ 126`)**: over any field `K` of arbitrary
characteristic, enumerating all `126` quartic monomials (padded with `0`) attains
`frobergPredictedHilbert 6 4 r` in every degree. -/
theorem exists_quartic_witness_of_ge_126 (K : Type*) [Field K] {r : ℕ} (hr : 126 ≤ r) :
    ∃ F : Fin r → MvPolynomial (Fin 6) K,
      (∀ i, (F i).IsHomogeneous 4) ∧
      ∀ j : ℕ, hilbert F j = frobergPredictedHilbert 6 4 r j := by
  have hcard : Fintype.card {d : Fin 6 →₀ ℕ | d.degree = 4} = 126 := by
    rw [card_degSet6]
    decide
  let e := (Fintype.equivFin {d : Fin 6 →₀ ℕ | d.degree = 4}).symm
  let F : Fin r → MvPolynomial (Fin 6) K := fun i =>
    if h : i.1 < Fintype.card {d : Fin 6 →₀ ℕ | d.degree = 4} then
      MvPolynomial.monomial (e ⟨i.1, h⟩).1 1
    else 0
  have hF : ∀ i, (F i).IsHomogeneous 4 := by
    intro i
    dsimp only [F]
    split_ifs with h
    · exact MvPolynomial.isHomogeneous_monomial 1 (e ⟨i.1, h⟩).2
    · exact MvPolynomial.isHomogeneous_zero (σ := Fin 6) (R := K) 4
  have hq4 : hilbert F 4 = 0 := by
    suffices htop : part F 4 = ⊤ by
      have hsum := quotientHilbertFunc_add_finrank F 4
      rw [htop, finrank_top, finrank_homogSpace] at hsum
      omega
    rw [Submodule.eq_top_iff']
    intro p
    rw [mem_part]
    have hp_hom : (p : MvPolynomial (Fin 6) K).IsHomogeneous 4 := p.2
    rw [← MvPolynomial.homogeneousComponent_eq_self hp_hom, MvPolynomial.homogeneousComponent_apply]
    refine Ideal.sum_mem _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    let idx := e.symm ⟨d, hd.2⟩
    have hlt_r : idx.1 < r := by omega
    have hF_idx : F ⟨idx.1, hlt_r⟩ = MvPolynomial.monomial d 1 := by
      simp only [F, idx.isLt, ↓reduceDIte]
      have he : e ⟨idx.1, idx.isLt⟩ = ⟨d, hd.2⟩ := e.apply_symm_apply ⟨d, hd.2⟩
      rw [he]
    have hfac : MvPolynomial.monomial d ((p : MvPolynomial (Fin 6) K).coeff d) =
        MvPolynomial.C ((p : MvPolynomial (Fin 6) K).coeff d) * F ⟨idx.1, hlt_r⟩ := by
      rw [hF_idx, MvPolynomial.C_mul_monomial, mul_one]
    rw [hfac]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨idx.1, hlt_r⟩, rfl⟩)
  refine ⟨F, hF, fun j => ?_⟩
  by_cases hj4 : j < 4
  · rw [quotientHilbertFunc_of_lt_four F hF hj4, frobergPredictedHilbert_of_lt_four r hj4]
  · have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
    rw [hilbert_eq_zero_of_ge (by decide) F hq4 hj4']
    have hc4 : frobergUntruncatedCoeff 6 4 r 4 = 126 - (r : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : 4 / 4 = 1 := rfl
      have hc9 : Nat.choose 9 5 = 126 := by decide
      rw [hdiv, Finset.sum_range_succ, Finset.sum_range_one]
      simp [Nat.choose_one_right, hc9]
      ring
    have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m) := fun hall => by
      have := hall 4 hj4'
      omega
    unfold frobergPredictedHilbert
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]

/-! ## Section 3: Soundness of 24-Bit Packed `verifyMinorCert` over Characteristic `0` and `2` -/

abbrev formOfMonList (K : Type*) [CommSemiring K] (ts : List (Mon6 × ℕ)) :
    MvPolynomial (Fin 6) K := formOfTerms (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) K ts

theorem formOfMonList_isHomogeneous (K : Type*) [CommSemiring K] {ts : List (Mon6 × ℕ)}
    (hts : ts.all (fun p : Mon6 × ℕ => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) = true) :
    (formOfMonList K ts).IsHomogeneous 4 :=
  formOfTerms_isHomogeneous (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) K (fun p : Mon6 × ℕ => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1) hts

theorem coeff_monomial_mul_formOfMonList (K : Type*) [CommRing K] (u r : Mon6)
    (ts : List (Mon6 × ℕ)) :
    (MvPolynomial.monomial (mon6ToFinsupp u) (1 : K) * formOfMonList K ts).coeff
        (mon6ToFinsupp r) =
      (((ts.filter fun t => decide (addMon6 u t.1 = r)).length : ℕ) : K) :=
  coeff_monomial_mul_formOfTerms (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) K u r ts

abbrev artinianWitnessForms (K : Type*) [Field K] (forms : BTree (List (Mon6 × ℕ))) (s : ℕ) :
    Fin (6 + s) → MvPolynomial (Fin 6) K := artinianForms (Prod.fst : Mon6 × ℕ → Mon6) 4 K forms s

theorem artinianWitnessForms_isHomogeneous (K : Type*) [Field K]
    (forms : BTree (List (Mon6 × ℕ))) (s : ℕ)
    (hforms : validQuarticForms forms = true) :
    ∀ i, (artinianWitnessForms K forms s i).IsHomogeneous 4 :=
  artinianForms_isHomogeneous (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) 4 K forms s
    (fun p : Mon6 × ℕ => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) (fun _ h => by simp only [Bool.and_eq_true] at h; exact h.1) hforms

theorem artinianWitnessForms_castLE (K : Type*) [Field K]
    (forms : BTree (List (Mon6 × ℕ))) {s₀ s : ℕ} (hs : s₀ ≤ s) :
    (fun i : Fin (6 + s₀) =>
      artinianWitnessForms K forms s (Fin.castLE (Nat.add_le_add_left hs 6) i)) =
      artinianWitnessForms K forms s₀ :=
  artinianForms_castLE (n := 5) (Prod.fst : Mon6 × ℕ → Mon6) 4 K forms hs

private theorem xorFormTerms_zmod2_sum {m : ℕ} (bTree : BTree ℕ) (bst : RowBST)
    (j : ℕ) (hj4 : 4 ≤ j) (hj15 : j ≤ 15)
    (hbst : bst.validRange j 0 m none none = true)
    (i : Fin m) (u : Mon6) (hu : isHomogDeg (j - 4) u = true)
    (ts : List (Mon6 × ℕ))
    (hts : ts.all (fun p => isHomogDeg 4 p.1 && p.2 == packMon6 p.1) = true)
    (acc : ℕ) :
    (if (xorFormTerms bTree bst (packMon6 u) ts acc).testBit i.1 then (1 : ZMod 2) else 0) =
      (if acc.testBit i.1 then (1 : ZMod 2) else 0) +
      ∑ r : Fin m,
        (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
          (((ts.filter fun p => decide (addMon6 u p.1 = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
  obtain ⟨_, ha, hf⟩ := RowBST.validRange_spec bst j 0 m none none hbst
  refine TruthMines.Core.Verification.ColumnMinorChecker.xorTerms_zmod2_sum bTree
    (fun t => bst.find? (packMon6 u + t.2))
    (fun t r => decide (addMon6 u t.1 = bst.atIdx r.1)) i ts acc ?_ ?_
  · intro t ht idx h
    exact (hf _ _ h).2.1
  · intro t ht r
    have hp := (List.all_eq_true.mp hts) t ht
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    have hkey : packMon6 u + t.2 = packMon6 (addMon6 u t.1) := by rw [hp.2, packMon6_add]
    rw [hkey, decide_eq_true_eq]
    constructor
    · intro h
      have hat := (hf _ _ h).2.2
      exact (packMon6_injective
        (mon6Bounded16_of_isArtinianDeg (ha r.1 (Nat.zero_le _) r.2).1)
        (mon6Bounded16_addMon6_of_homog (by omega) hu hp.1) hat).symm
    · intro h
      rw [h]
      exact (ha r.1 (Nat.zero_le _) r.2).2.2.2

/-- **Soundness of `verifyMinorCert`**: over any field `K` of characteristic `0` or `2`, a
certified `m × m` minor on pre-validated `forms` bounds
`hilbert (artinianWitnessForms K forms s) j` above by
`(partialArtinianExponents 6 4 6 j).card - m`. -/
theorem quotientHilbertFunc_le_of_verifyMinorCert {K : Type*} [Field K]
    (hchar : CharZero K ∨ ringChar K = 2)
    {s j m : ℕ} {forms : BTree (List (Mon6 × ℕ))}
    {bTree : BTree ℕ} {bst : RowBST} {cTree : ColTree}
    (hforms : validQuarticForms forms = true)
    (hcert : verifyMinorCert s j m forms bTree bst cTree = true) :
    hilbert (artinianWitnessForms K forms s) j ≤
      (partialArtinianExponents 6 4 6 j).card - m := by
  change ((4 ≤ j && j ≤ 15) && bst.validRange j 0 m none none &&
    (match verifyColTree s (j - 4) forms bTree bst 0 1 cTree with
    | none => false
    | some (endIdx, _) => endIdx == m)) = true at hcert
  cases hvc : verifyColTree s (j - 4) forms bTree bst 0 1 cTree with
  | none =>
    rw [hvc] at hcert
    simp at hcert
  | some res =>
    rw [hvc] at hcert
    rcases res with ⟨endIdx, endPow2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨⟨⟨hj4, hj15⟩, hbst⟩, hend_eq⟩
    subst endIdx
    obtain ⟨_, hbst_at, _⟩ := RowBST.validRange_spec bst j 0 m none none hbst
    obtain ⟨hlen, _, hcol_spec⟩ := verifyColTree_spec s (j - 4) forms bTree bst cTree 0
      m endPow2 hvc
    simp only [zero_add] at hlen hcol_spec
    let cols := cTree.toList
    have hcols_len : cols.length = m := hlen.symm
    let colPair : Fin m → ℕ × Mon6 := fun p => cols[p.1]'(by omega)
    let N_Z : Matrix (Fin m) (Fin m) ℤ := fun r p =>
      (((forms.getD [] (colPair p).1).filter
        (fun t => decide (addMon6 (colPair p).2 t.1 = bst.atIdx r.1))).length : ℤ)
    let B_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) := fun i r =>
      if (bTree.getD 0 r.1).testBit i.1 then 1 else 0
    let N_mod2 : Matrix (Fin m) (Fin m) (ZMod 2) :=
      (Int.castRingHom (ZMod 2)).mapMatrix N_Z
    have hBN : B_mod2 * N_mod2 = 1 := by
      ext i p
      rw [Matrix.mul_apply, Matrix.one_apply]
      obtain ⟨_, hdeg_u, hxor_p⟩ := hcol_spec p.1 (by omega)
      have hts_p := BTree.all_getD _ [] rfl forms hforms (colPair p).1
      have hsum_z2 := xorFormTerms_zmod2_sum bTree bst j hj4 hj15 hbst i (colPair p).2 hdeg_u
        (forms.getD [] (colPair p).1) hts_p 0
      simp only [Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte, zero_add] at hsum_z2
      have hcast_eq :
          (∑ r : Fin m, B_mod2 i r * N_mod2 r p) =
          ∑ r : Fin m,
            (if (bTree.getD 0 r.1).testBit i.1 then (1 : ZMod 2) else 0) *
              ((((forms.getD [] (colPair p).1).filter
                fun t => decide (addMon6 (colPair p).2 t.1 = bst.atIdx r.1)).length : ℕ) : ZMod 2) := by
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
    let rowExp : Fin m → ↥(partialArtinianExponents 6 4 6 j) := fun r =>
      ⟨mon6ToFinsupp (bst.atIdx r.1), by
        rw [mem_partialArtinianExponents 6 4]
        have ha := (isArtinianDeg_iff j (bst.atIdx r.1)).mp
          (hbst_at r.1 (Nat.zero_le _) r.2).1
        exact ⟨ha.1, fun k _ => ha.2 k⟩⟩
    let vSub : Fin m → Piece 6 K j := fun p =>
      ⟨MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K) *
        formOfMonList K (forms.getD [] (colPair p).1), by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        obtain ⟨_, hdeg_u, _⟩ := hcol_spec p.1 (by omega)
        have hu : (MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K)).IsHomogeneous (j - 4) :=
          MvPolynomial.isHomogeneous_monomial 1 ((isHomogDeg_iff (j - 4) _).mp hdeg_u)
        have hf : (formOfMonList K (forms.getD [] (colPair p).1)).IsHomogeneous 4 :=
          formOfMonList_isHomogeneous K (BTree.all_getD _ [] rfl forms hforms _)
        simpa [show (j - 4) + 4 = j by omega] using hu.mul hf⟩
    have hvSub_mem : ∀ p : Fin m, vSub p ∈ part F j := by
      intro p
      rw [mem_part]
      obtain ⟨hfp_lt, _, _⟩ := hcol_spec p.1 (by omega)
      have hcp_lt : (colPair p).1 < s := hfp_lt
      let idxF : Fin (6 + s) := ⟨6 + (colPair p).1, by omega⟩
      have hF_eq : F idxF = formOfMonList K (forms.getD [] (colPair p).1) := by
        unfold F artinianWitnessForms artinianForms
        have hnot : ¬ (6 + (colPair p).1) < 6 := by omega
        simp [idxF, hnot]
      change MvPolynomial.monomial (mon6ToFinsupp (colPair p).2) (1 : K) *
        formOfMonList K (forms.getD [] (colPair p).1) ∈ Ideal.span (Set.range F)
      rw [← hF_eq]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨idxF, rfl⟩)
    have hker_sub : LinearMap.ker (partialArtinianProj 6 4 K 6 j) ≤ part F j := by
      rw [ker_partialArtinianProj_eq 6 4 K (le_refl 6) j]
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
      fun t => decide (addMon6 (colPair p).2 t.1 = bst.atIdx r.1)).length : ℤ) : K)) =
      (vSub p : MvPolynomial (Fin 6) K).coeff (mon6ToFinsupp (bst.atIdx r.1))
    rw [Int.cast_natCast, ← hcoeff]

/-! ## Section 4: Schur-Complement Minor Extraction and Principal Zariski Openness -/


theorem quarticTupleOfCoeffs_isHomogeneous {R : Type*} [CommSemiring R] {r : ℕ}
    (c : Fin r × QuarticMonomial → R) :
    ∀ i, (quarticTupleOfCoeffs c i).IsHomogeneous 4 :=
  fun _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
    MvPolynomial.isHomogeneous_monomial _ ((mem_quarticExpFinset m.1).mp m.2)

/-- Extracts the `Fin r × QuarticMonomial` coefficient vector of any `r`-tuple of polynomials. -/
def coeffsOfQuarticTuple {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) R) : Fin r × QuarticMonomial → R :=
  fun p => (F p.1).coeff p.2.1

theorem quarticTupleOfCoeffs_coeffs {R : Type*} [CommSemiring R] {r : ℕ}
    (F : Fin r → MvPolynomial (Fin 6) R) (hF : ∀ i, (F i).IsHomogeneous 4) :
    quarticTupleOfCoeffs (coeffsOfQuarticTuple F) = F := by
  funext i
  ext d
  simp only [quarticTupleOfCoeffs, coeffsOfQuarticTuple, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial]
  by_cases hd : d.degree = 4
  · have hd_mem : d ∈ quarticExpFinset := (mem_quarticExpFinset d).mpr hd
    let m₀ : ↥quarticExpFinset := ⟨d, hd_mem⟩
    have hite : ∀ m ∈ quarticExpFinset.attach,
        (if m.1 = d then (F i).coeff m.1 else 0) =
          if m = m₀ then (F i).coeff d else 0 := by
      intro m _
      by_cases hm : m = m₀
      · subst hm; simp [m₀]
      · have hne : m.1 ≠ d := fun h => hm (Subtype.ext h)
        simp [hm, hne]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq' _ m₀]
    have hmem : m₀ ∈ quarticExpFinset.attach := Finset.mem_attach _ m₀
    exact ite_eq_left_of_eq_true _ _ (eq_true hmem)
  · rw [(hF i).coeff_eq_zero hd]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hm4 : m.1.degree = 4 := (mem_quarticExpFinset m.1).mp m.2
    have hne : m.1 ≠ d := fun h => hd (h ▸ hm4)
    exact ite_eq_right_of_eq_false _ _ (eq_false hne)

/-- Explicit Macaulay matrix entry over `R` in degree `j ≥ 4`, indexed by `homogExponents6`. -/
def macaulayEntry {R : Type*} [CommRing R] {r : ℕ}
    (c : Fin r × QuarticMonomial → R) (j : ℕ)
    (d : ↥(homogExponents6 j)) (col : Fin r × ↥(homogExponents6 (j - 4))) : R :=
  ∑ m ∈ quarticExpFinset.attach,
    if col.2.1 + m.1 = d.1 then c (col.1, ⟨m.1, (mem_quarticExpFinset m.1).mp m.2⟩) else 0

/-- Universal Macaulay matrix with entries in `MvPolynomial (Fin r × QuarticMonomial) K`. -/
def univMacaulayMatrix (K : Type*) [Field K] (r j : ℕ) :
    Matrix ↥(homogExponents6 j) (Fin r × ↥(homogExponents6 (j - 4)))
      (MvPolynomial (Fin r × QuarticMonomial) K) :=
  Matrix.of (macaulayEntry (fun v => MvPolynomial.X v) j)

theorem macaulayEntry_eq_coeff {K : Type*} [Field K] {r : ℕ}
    (c : Fin r × QuarticMonomial → K) (j : ℕ)
    (d : ↥(homogExponents6 j))
    (col : Fin r × ↥(homogExponents6 (j - 4))) :
    macaulayEntry c j d col =
      (MvPolynomial.monomial col.2.1 (1 : K) * quarticTupleOfCoeffs c col.1).coeff d.1 := by
  simp only [macaulayEntry, quarticTupleOfCoeffs, Finset.mul_sum, MvPolynomial.coeff_sum,
    MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial]

theorem finrank_ideal_eq_span_macaulayCols {K : Type*} [Field K] {r : ℕ}
    (c : Fin r × QuarticMonomial → K) (j : ℕ) (hj : 4 ≤ j) :
    Module.finrank K (part (quarticTupleOfCoeffs c) j) =
      Module.finrank K
        (Submodule.span K
          (Set.range fun col : Fin r × ↥(homogExponents6 (j - 4)) =>
            fun d : ↥(homogExponents6 j) => macaulayEntry c j d col)) := by
  let F := quarticTupleOfCoeffs c
  have hF := quarticTupleOfCoeffs_isHomogeneous c
  refine finrank_eq_span_of_macaulayMap hj F hF homogExponents6 mem_homogExponents6
    _ (macaulayMap F hF j hj) (part_eq_range_macaulayMap F hF j hj)
    (mem_part F j) (fun _ => rfl) (macaulayEntry c j) ?_
  exact macaulayEntry_eq_coeff c j

/-- **One-Example-to-Principal-Zariski-Open Theorem (`r ≥ 7`)**: from any single witness `r`-tuple
`F₀` attaining `frobergPredictedHilbert 6 4 r`, constructs a nonzero universal polynomial
`P ∈ MvPolynomial (Fin r × QuarticMonomial) K` (`P ≠ 0`) whose principal Zariski-open locus
`{c | eval c P ≠ 0}` contains `coeffsOfQuarticTuple F₀` and attains `frobergPredictedHilbert 6 4 r`
in **every** degree `j : ℕ`. -/
theorem zariski_open_froberg_of_witness {K : Type*} [Field K] {r : ℕ} (hr : 7 ≤ r)
    (F₀ : Fin r → MvPolynomial (Fin 6) K) (hF₀ : ∀ i, (F₀ i).IsHomogeneous 4)
    (hwit : ∀ j : ℕ, hilbert F₀ j = frobergPredictedHilbert 6 4 r j) :
    ∃ P : MvPolynomial (Fin r × QuarticMonomial) K,
      P ≠ 0 ∧
      MvPolynomial.eval (coeffsOfQuarticTuple F₀) P ≠ 0 ∧
      ∀ c : Fin r × QuarticMonomial → K,
        MvPolynomial.eval c P ≠ 0 →
        ∀ j : ℕ,
          hilbert (quarticTupleOfCoeffs c) j =
            frobergPredictedHilbert 6 4 r j := by
  obtain ⟨c₀, hc₀_def⟩ : ∃ c₀ : Fin r × QuarticMonomial → K, coeffsOfQuarticTuple F₀ = c₀ :=
    ⟨_, rfl⟩
  rw [hc₀_def]
  have hc₀_eq : quarticTupleOfCoeffs c₀ = F₀ := by
    rw [← hc₀_def]
    exact quarticTupleOfCoeffs_coeffs F₀ hF₀
  have hdeg_poly : ∀ j : ℕ, 4 ≤ j →
      ∃ Δ : MvPolynomial (Fin r × QuarticMonomial) K,
        MvPolynomial.eval c₀ Δ ≠ 0 ∧
        ∀ c : Fin r × QuarticMonomial → K,
          MvPolynomial.eval c Δ ≠ 0 →
          hilbert (quarticTupleOfCoeffs c) j ≤
            frobergPredictedHilbert 6 4 r j := by
    intro j hj4
    obtain ⟨k, hk_def⟩ :
        ∃ k : ℕ, Module.finrank K (part (quarticTupleOfCoeffs c₀) j) = k :=
      ⟨_, rfl⟩
    have hk_sum : frobergPredictedHilbert 6 4 r j + k = Nat.choose (j + 5) 5 := by
      have hq := quotientHilbertFunc_add_finrank (quarticTupleOfCoeffs c₀) j
      rwa [hk_def, hc₀_eq, hwit j] at hq
    obtain ⟨Δ, hΔ, hbound⟩ := exists_minor_of_specialization
      (univMacaulayMatrix K r j) (fun c => macaulayEntry c j) (by
        intro c x y
        simp only [univMacaulayMatrix, Matrix.of_apply, macaulayEntry, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs
        · exact MvPolynomial.eval_X _
        · exact map_zero _) c₀ k
      ((finrank_ideal_eq_span_macaulayCols c₀ j hj4).symm.trans hk_def)
    refine ⟨Δ, hΔ, fun c hc_ne => ?_⟩
    have hk_le : k ≤ Module.finrank K (part (quarticTupleOfCoeffs c) j) := by
      rw [finrank_ideal_eq_span_macaulayCols c j hj4]
      exact hbound c hc_ne
    have hqc := quotientHilbertFunc_add_finrank (quarticTupleOfCoeffs c) j
    omega
  choose Δ hΔ₀ hΔ_ub using fun j : {j : ℕ // j ∈ Finset.Icc 4 11} =>
    hdeg_poly j.1 (Finset.mem_Icc.mp j.2).1
  let P : MvPolynomial (Fin r × QuarticMonomial) K :=
    ∏ j : {j : ℕ // j ∈ Finset.Icc 4 11}, Δ j
  have heval₀ : MvPolynomial.eval c₀ P ≠ 0 := by
    dsimp only [P]
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hΔ₀ j
  have hP_ne : P ≠ 0 := fun h0 => heval₀ (by simp [h0])
  refine ⟨P, hP_ne, heval₀, fun c hc_ne => ?_⟩
  have hall_ne : ∀ j : {j : ℕ // j ∈ Finset.Icc 4 11}, MvPolynomial.eval c (Δ j) ≠ 0 := by
    dsimp only [P] at hc_ne
    rw [map_prod, Finset.prod_ne_zero_iff] at hc_ne
    exact fun j => hc_ne j (Finset.mem_univ j)
  have hub_11 : ∀ j : ℕ, 4 ≤ j → j ≤ 11 →
      hilbert (quarticTupleOfCoeffs c) j ≤ frobergPredictedHilbert 6 4 r j :=
    fun j hj4 hj11 => hΔ_ub ⟨j, Finset.mem_Icc.mpr ⟨hj4, hj11⟩⟩ c
      (hall_ne ⟨j, Finset.mem_Icc.mpr ⟨hj4, hj11⟩⟩)
  have hex_nonpos : ∃ m ≤ 11, frobergUntruncatedCoeff 6 4 r m ≤ 0 := by
    have hz11 := frobergPredictedHilbert_six_quartic_eq_zero_of_ge_11 hr (le_refl 11)
    unfold frobergPredictedHilbert at hz11
    by_contra hno
    have hall_pos : ∀ m ≤ 11, 0 < frobergUntruncatedCoeff 6 4 r m := by
      intro m hm
      by_contra hnp
      exact hno ⟨m, hm, by omega⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hall_pos)] at hz11
    have h11 := hall_pos 11 (le_refl 11)
    omega
  rcases hex_nonpos with ⟨m₀, hm₀_le, hm₀_np⟩
  have hm₀_ge4 : 4 ≤ m₀ := by
    by_contra hlt4
    have hlt4' : m₀ < 4 := Nat.not_le.mp hlt4
    have hpos : (0 : ℤ) < (Nat.choose (m₀ + 5) 5 : ℤ) :=
      Int.natCast_pos.mpr (Nat.choose_pos (by omega))
    have hc_lt4 : frobergUntruncatedCoeff 6 4 r m₀ = (Nat.choose (m₀ + 5) 5 : ℤ) := by
      unfold frobergUntruncatedCoeff
      have hdiv : m₀ / 4 = 0 := Nat.div_eq_of_lt hlt4'
      rw [hdiv]
      simp
    omega
  have hfp_m₀ : frobergPredictedHilbert 6 4 r m₀ = 0 := by
    unfold frobergPredictedHilbert
    have hnot : ¬ (∀ m ≤ m₀, 0 < frobergUntruncatedCoeff 6 4 r m) := fun h => by
      have := h m₀ (le_refl m₀)
      omega
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  have hq_m₀ : hilbert (quarticTupleOfCoeffs c) m₀ = 0 := by
    have := hub_11 m₀ hm₀_ge4 hm₀_le
    omega
  by_cases hm₀_eq4 : m₀ = 4
  · subst hm₀_eq4
    intro j
    by_cases hj4 : j < 4
    · rw [quotientHilbertFunc_of_lt_four _ (quarticTupleOfCoeffs_isHomogeneous c) hj4,
        frobergPredictedHilbert_of_lt_four r hj4]
    · have hj4' : 4 ≤ j := Nat.not_lt.mp hj4
      rw [hilbert_eq_zero_of_ge (by decide) _ hq_m₀ hj4']
      unfold frobergPredictedHilbert
      have hnot : ¬ (∀ m ≤ j, 0 < frobergUntruncatedCoeff 6 4 r m) := fun h => by
        have := h 4 hj4'
        omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  · have hq_sub : m₀ - 1 + 1 = m₀ := by omega
    refine quotientHilbertFunc_eq_froberg_of_upper_bounds hr
      (quarticTupleOfCoeffs c) (quarticTupleOfCoeffs_isHomogeneous c)
      (q := m₀ - 1) (by rwa [hq_sub]) (by rwa [hq_sub]) ?_
    intro j hj4 hjq
    exact hub_11 j hj4 (by omega)

end

end TruthMines.Results.FrobergSixVariableQuartics
