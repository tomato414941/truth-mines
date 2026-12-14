import TruthMines.AndrewsCurtisConjecture.FoxAkbulutKirbyParametricBounds

/-!
# Fox-Derivative Word-Length Bounds and Peak-Length × `AC3`-Step-Count Product Obstructions

Connects the algebraic passive-relator Fox-conjugation work `ac3FoxWork` to combinatorial word
lengths and `AC3` relator-conjugation move counts along arbitrary rank-2 Andrews–Curtis derivations:

1. **Group-Ring `L¹` Submultiplicativity & Fox-Derivative Word-Length Inequalities**:
   - `l1Norm_mul_le`: `l1Norm (f₁ * f₂) ≤ l1Norm f₁ * l1Norm f₂` on `MonoidAlgebra ℤ G` (`[Group G]`).
   - `l1Norm_foxDerivAb_le_countGen`, `l1Norm_foxDerivAb_le_wordLength`:
     `l1Norm (foxDerivAb j w) ≤ w.toWord.countP (fun p => decide (p.1 = j)) ≤ w.toWord.length`.
   - `l1Norm_foxDerivAb_zero_add_one_le_wordLength`, `l1Norm_foxDetAb_two_le_mul_wordLength`:
     In rank `2`, `l1Norm (foxDerivAb 0 w) + l1Norm (foxDerivAb 1 w) ≤ w.toWord.length` and
     `l1Norm (foxDetAb P) ≤ (P 0).toWord.length * (P 1).toWord.length`.

2. **Zero-`AC3` Rigidity and Peak-Length × `AC3`-Move-Count Product Lower Bounds**:
   - `l1Norm_foxDetAb_eq_of_numAC3Steps_eq_zero`: Any rank-2 `ACPath` with `numAC3Steps path = 0`
     preserves `l1Norm (foxDetAb P)` identically.
   - `ac3FoxWork_le_maxPassiveRelLen_mul_numAC3Steps`,
     `l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps`,
     `l1Norm_foxDetAb_le_one_add_two_mul_maxPathTotalLen_mul_numAC3Steps`:
     Every rank-2 `ACPath P (applyAut φ (trivialPresentation 2))` (`∀ φ ∈ Aut(F₂)`) satisfies
     `l1Norm (foxDetAb P) ≤ 1 + 2 * (maxPassiveRelLen path * numAC3Steps path)`, forcing concrete
     product lower bounds `≥ 6` on `X2` and `X1`, `≥ 4` on `14_2`, `≥ 3` on `14_1`, and
     unbounded linear divergence `≥ n + 1` across `AK(n + 1)` (`≥ 3` on `AK(3)`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

noncomputable section

/-! ### Section 1: Group-Ring `L¹` Submultiplicativity -/

lemma l1Norm_finset_sum_le {G ι : Type*} (s : Finset ι) (h : ι → MonoidAlgebra ℤ G) :
    l1Norm (∑ i ∈ s, h i) ≤ ∑ i ∈ s, l1Norm (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (l1Norm_add_le (h a) (∑ i ∈ s, h i)) (Nat.add_le_add_left ih _)

lemma l1Norm_single_mul {G : Type*} [Group G] (g : G) (c : ℤ) (f : MonoidAlgebra ℤ G) :
    l1Norm (MonoidAlgebra.single g c * f) = c.natAbs * l1Norm f := by
  classical
  by_cases hc : c = 0
  · subst hc; simp
  · unfold l1Norm
    have hSupp :
        (MonoidAlgebra.single g c * f).coeff.support =
          f.coeff.support.map ⟨fun x => g * x, mul_right_injective g⟩ := by
      ext y
      simp only [Finsupp.mem_support_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro hy
        refine ⟨g⁻¹ * y, ?_, mul_inv_cancel_left g y⟩
        intro hZero; apply hy
        rw [coeff_single_mul_group, hZero, mul_zero]
      · rintro ⟨x, hx, rfl⟩
        rw [coeff_single_mul_group, inv_mul_cancel_left]
        exact mul_ne_zero hc hx
    rw [hSupp, Finset.sum_map, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [coeff_single_mul_group, inv_mul_cancel_left, Int.natAbs_mul]

/-- Submultiplicativity of the `L¹` norm on `MonoidAlgebra ℤ G` for any group `G`. -/
theorem l1Norm_mul_le {G : Type*} [Group G] (f₁ f₂ : MonoidAlgebra ℤ G) :
    l1Norm (f₁ * f₂) ≤ l1Norm f₁ * l1Norm f₂ := by
  classical
  have hDecomp :
      f₁ = ∑ m ∈ f₁.coeff.support, MonoidAlgebra.single m (f₁.coeff m) := by
    simpa [Finsupp.sum] using (MonoidAlgebra.sum_coeff_single f₁).symm
  conv_lhs => rw [hDecomp]
  rw [Finset.sum_mul]
  calc
    l1Norm (∑ m ∈ f₁.coeff.support, MonoidAlgebra.single m (f₁.coeff m) * f₂)
      ≤ ∑ m ∈ f₁.coeff.support, l1Norm (MonoidAlgebra.single m (f₁.coeff m) * f₂) :=
        l1Norm_finset_sum_le _ _
    _ = ∑ m ∈ f₁.coeff.support, (f₁.coeff m).natAbs * l1Norm f₂ := by
        refine Finset.sum_congr rfl fun m _ => l1Norm_single_mul m (f₁.coeff m) f₂
    _ = l1Norm f₁ * l1Norm f₂ := by
        rw [← Finset.sum_mul]; rfl

/-! ### Section 2: Generator-Count & Word-Length Upper Bounds on Abelianized Fox Derivatives -/

lemma l1Norm_foxDerivAb_mul_le {r : ℕ} (j : Fin r) (u v : FreeGroup (Fin r)) :
    l1Norm (foxDerivAb j (u * v)) ≤ l1Norm (foxDerivAb j u) + l1Norm (foxDerivAb j v) := by
  rw [foxDerivAb_mul]
  calc
    l1Norm (foxDerivAb j u + abOf u * foxDerivAb j v)
      ≤ l1Norm (foxDerivAb j u) + l1Norm (abOf u * foxDerivAb j v) := l1Norm_add_le _ _
    _ = l1Norm (foxDerivAb j u) + l1Norm (foxDerivAb j v) := by
        rw [abOf_eq_single, l1Norm_single_unit_mul (abHom r u) (ε := 1) rfl]

lemma l1Norm_foxDerivAb_signedGen_eq {r : ℕ} (j k : Fin r) (sgn : Bool) :
    l1Norm (foxDerivAb j (signedGen k sgn)) = if k = j then 1 else 0 := by
  rw [foxDerivAb_signedGen]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte]
    cases sgn
    · simp only [Bool.false_eq_true, ↓reduceIte, l1Norm_neg, abOf_eq_single, l1Norm_single]
      rfl
    · simp
  · simp [hkj]

private lemma mk_singleton_eq_signedGen {r : ℕ} (p : Fin r × Bool) :
    FreeGroup.mk [p] = signedGen p.1 p.2 := by
  rcases p with ⟨k, sgn⟩
  cases sgn <;> rfl

lemma l1Norm_foxDerivAb_mk_le_countP {r : ℕ} (j : Fin r) :
    ∀ L : List (Fin r × Bool),
      l1Norm (foxDerivAb j (FreeGroup.mk L)) ≤ L.countP (fun p => decide (p.1 = j))
  | [] => by
    have hOne : FreeGroup.mk ([] : List (Fin r × Bool)) = 1 := FreeGroup.one_eq_mk.symm
    rw [hOne, foxDerivAb_one, l1Norm_zero]
    exact Nat.zero_le _
  | p :: rest => by
    have hCons : FreeGroup.mk (p :: rest) = signedGen p.1 p.2 * FreeGroup.mk rest := by
      rw [← mk_singleton_eq_signedGen p, FreeGroup.mul_mk, List.singleton_append]
    rw [hCons, List.countP_cons]
    calc
      l1Norm (foxDerivAb j (signedGen p.1 p.2 * FreeGroup.mk rest))
        ≤ l1Norm (foxDerivAb j (signedGen p.1 p.2)) +
            l1Norm (foxDerivAb j (FreeGroup.mk rest)) :=
          l1Norm_foxDerivAb_mul_le j _ _
      _ ≤ (if p.1 = j then 1 else 0) + rest.countP (fun q => decide (q.1 = j)) := by
          rw [l1Norm_foxDerivAb_signedGen_eq]
          exact Nat.add_le_add_left (l1Norm_foxDerivAb_mk_le_countP j rest) _
      _ = rest.countP (fun q => decide (q.1 = j)) +
            (if decide (p.1 = j) then 1 else 0) := by
          by_cases h : p.1 = j <;> simp [h, Nat.add_comm]

/-- Number of occurrences of generator `j` (positive or inverted) in the reduced word of `w`. -/
def countGenInWord {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) : ℕ :=
  w.toWord.countP (fun p => decide (p.1 = j))

/-- Reduced word length `|w|` of `w ∈ FreeGroup (Fin r)`. -/
def reducedWordLen {r : ℕ} (w : FreeGroup (Fin r)) : ℕ :=
  w.toWord.length

theorem l1Norm_foxDerivAb_le_countGen {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) :
    l1Norm (foxDerivAb j w) ≤ countGenInWord j w := by
  unfold countGenInWord
  simpa only [FreeGroup.mk_toWord] using l1Norm_foxDerivAb_mk_le_countP j w.toWord

theorem countGenInWord_le_reducedWordLen {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) :
    countGenInWord j w ≤ reducedWordLen w :=
  List.countP_le_length

theorem l1Norm_foxDerivAb_le_wordLength {r : ℕ} (j : Fin r) (w : FreeGroup (Fin r)) :
    l1Norm (foxDerivAb j w) ≤ reducedWordLen w :=
  le_trans (l1Norm_foxDerivAb_le_countGen j w) (countGenInWord_le_reducedWordLen j w)

private lemma countP_zero_add_one_fin2 :
    ∀ L : List (Fin 2 × Bool),
      L.countP (fun p => decide (p.1 = 0)) + L.countP (fun p => decide (p.1 = 1)) = L.length
  | [] => rfl
  | ⟨i, b⟩ :: rest => by
    have ih := countP_zero_add_one_fin2 rest
    fin_cases i <;> simp <;> omega

/-- In rank `2`, the sum of the two abelianized Fox partial derivative `L¹` norms of `w` is at most
the reduced word length `|w|`. -/
theorem l1Norm_foxDerivAb_zero_add_one_le_wordLength (w : FreeGroup (Fin 2)) :
    l1Norm (foxDerivAb 0 w) + l1Norm (foxDerivAb 1 w) ≤ reducedWordLen w := by
  calc
    l1Norm (foxDerivAb 0 w) + l1Norm (foxDerivAb 1 w)
      ≤ countGenInWord 0 w + countGenInWord 1 w :=
        Nat.add_le_add (l1Norm_foxDerivAb_le_countGen 0 w) (l1Norm_foxDerivAb_le_countGen 1 w)
    _ = reducedWordLen w := countP_zero_add_one_fin2 w.toWord

/-- **Crowell–Fox Product Upper Bound on Rank-2 Abelianized Fox Determinants**:
For every `P : BalancedPresentation 2`, `l1Norm (foxDetAb P) ≤ |P 0| * |P 1|`. -/
theorem l1Norm_foxDetAb_two_le_mul_wordLength (P : BalancedPresentation 2) :
    l1Norm (foxDetAb P) ≤ reducedWordLen (P 0) * reducedWordLen (P 1) := by
  rw [foxDetAb_two]
  have h0 := l1Norm_foxDerivAb_zero_add_one_le_wordLength (P 0)
  have h1 := l1Norm_foxDerivAb_zero_add_one_le_wordLength (P 1)
  calc
    l1Norm (foxDerivAb 0 (P 0) * foxDerivAb 1 (P 1) -
        foxDerivAb 1 (P 0) * foxDerivAb 0 (P 1))
      ≤ l1Norm (foxDerivAb 0 (P 0) * foxDerivAb 1 (P 1)) +
          l1Norm (foxDerivAb 1 (P 0) * foxDerivAb 0 (P 1)) := l1Norm_sub_le _ _
    _ ≤ l1Norm (foxDerivAb 0 (P 0)) * l1Norm (foxDerivAb 1 (P 1)) +
          l1Norm (foxDerivAb 1 (P 0)) * l1Norm (foxDerivAb 0 (P 1)) :=
        Nat.add_le_add (l1Norm_mul_le _ _) (l1Norm_mul_le _ _)
    _ ≤ (l1Norm (foxDerivAb 0 (P 0)) + l1Norm (foxDerivAb 1 (P 0))) *
          (l1Norm (foxDerivAb 0 (P 1)) + l1Norm (foxDerivAb 1 (P 1))) := by
        nlinarith
    _ ≤ reducedWordLen (P 0) * reducedWordLen (P 1) := Nat.mul_le_mul h0 h1

/-! ### Section 3: Zero-`AC3` Rigidity and Peak-Length × `AC3`-Step-Count Product Lower Bounds -/

/-- Total reduced presentation length `|P 0| + |P 1|` of a rank-2 presentation. -/
def totalReducedLen (P : BalancedPresentation 2) : ℕ :=
  reducedWordLen (P 0) + reducedWordLen (P 1)

/-- Number of elementary `AC3` relator-conjugation steps (`conjGen`) along an `ACPath`. -/
def numAC3Steps {r : ℕ} : {P Q : BalancedPresentation r} → ACPath P Q → ℕ
  | _, _, .refl _ => 0
  | _, _, .invert _ rest => numAC3Steps rest
  | _, _, .mulRight _ _ _ rest => numAC3Steps rest
  | _, _, .conjGen _ _ _ rest => 1 + numAC3Steps rest

/-- Maximum reduced word length of the passive relator `A (otherFin2 i)` across all `AC3` steps
along a rank-2 `ACPath`. -/
def maxPassiveRelLen : {P Q : BalancedPresentation 2} → ACPath P Q → ℕ
  | _, _, .refl _ => 0
  | _, _, .invert _ rest => maxPassiveRelLen rest
  | _, _, .mulRight _ _ _ rest => maxPassiveRelLen rest
  | A, _, .conjGen i _ _ rest =>
    max (reducedWordLen (A (otherFin2 i))) (maxPassiveRelLen rest)

/-- Maximum total reduced presentation length `|A 0| + |A 1|` across all states visited along a
rank-2 `ACPath`. -/
def maxPathTotalLen : {P Q : BalancedPresentation 2} → ACPath P Q → ℕ
  | A, _, .refl _ => totalReducedLen A
  | A, _, .invert _ rest => max (totalReducedLen A) (maxPathTotalLen rest)
  | A, _, .mulRight _ _ _ rest => max (totalReducedLen A) (maxPathTotalLen rest)
  | A, _, .conjGen _ _ _ rest => max (totalReducedLen A) (maxPathTotalLen rest)

/-- **Zero-`AC3` Rigidity**: Any rank-2 `ACPath` with `numAC3Steps path = 0` preserves
`l1Norm (foxDetAb P)` identically. -/
theorem l1Norm_foxDetAb_eq_of_numAC3Steps_eq_zero {P Q : BalancedPresentation 2}
    (path : ACPath P Q) (hZero : numAC3Steps path = 0) :
    l1Norm (foxDetAb P) = l1Norm (foxDetAb Q) := by
  induction path with
  | refl _ => rfl
  | @invert A B i rest ih =>
    have hInv := l1Norm_foxDetAb_twoSidedNielsenEquiv (.step (.invert A i) (.refl _))
    dsimp only [numAC3Steps] at hZero
    rw [hInv, ih hZero]
  | @mulRight A B i j hij rest ih =>
    have hMul := l1Norm_foxDetAb_twoSidedNielsenEquiv (.step (.mulRight A i j hij) (.refl _))
    dsimp only [numAC3Steps] at hZero
    rw [hMul, ih hZero]
  | conjGen _ _ _ _ =>
    dsimp only [numAC3Steps] at hZero
    omega

theorem ac3FoxWork_le_maxPassiveRelLen_mul_numAC3Steps {P Q : BalancedPresentation 2}
    (path : ACPath P Q) :
    ac3FoxWork path ≤ maxPassiveRelLen path * numAC3Steps path := by
  induction path with
  | refl _ => simp [ac3FoxWork, maxPassiveRelLen, numAC3Steps]
  | invert _ _ ih => simpa [ac3FoxWork, maxPassiveRelLen, numAC3Steps] using ih
  | mulRight _ _ _ _ ih => simpa [ac3FoxWork, maxPassiveRelLen, numAC3Steps] using ih
  | @conjGen A B i k sgn rest ih =>
    dsimp only [ac3FoxWork, maxPassiveRelLen, numAC3Steps]
    have hStep :
        l1Norm (foxDerivAb (otherFin2 k) (A (otherFin2 i))) ≤
          max (reducedWordLen (A (otherFin2 i))) (maxPassiveRelLen rest) :=
      le_trans (l1Norm_foxDerivAb_le_wordLength _ _) (le_max_left _ _)
    have hRest :
        ac3FoxWork rest ≤
          max (reducedWordLen (A (otherFin2 i))) (maxPassiveRelLen rest) * numAC3Steps rest :=
      le_trans ih (Nat.mul_le_mul_right _ (le_max_right _ _))
    nlinarith

theorem maxPassiveRelLen_le_maxPathTotalLen {P Q : BalancedPresentation 2}
    (path : ACPath P Q) :
    maxPassiveRelLen path ≤ maxPathTotalLen path := by
  induction path with
  | refl _ => simp [maxPassiveRelLen]
  | invert _ _ ih =>
    dsimp only [maxPassiveRelLen, maxPathTotalLen]
    exact le_trans ih (le_max_right _ _)
  | mulRight _ _ _ _ ih =>
    dsimp only [maxPassiveRelLen, maxPathTotalLen]
    exact le_trans ih (le_max_right _ _)
  | @conjGen A B i _ _ rest ih =>
    dsimp only [maxPassiveRelLen, maxPathTotalLen]
    refine max_le ?_ (le_trans ih (le_max_right _ _))
    refine le_trans ?_ (le_max_left _ _)
    unfold totalReducedLen
    fin_cases i <;> dsimp only [otherFin2] <;> omega

/-- **Master Peak-Length × `AC3`-Step-Count Product Bound (Passive-Relator Form)**:
Along **every** rank-2 `ACPath P (applyAut φ (trivialPresentation 2))` (`∀ φ ∈ Aut(F₂)`),
`l1Norm (foxDetAb P) ≤ 1 + 2 * (maxPassiveRelLen path * numAC3Steps path)`. -/
theorem l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps
    {P : BalancedPresentation 2} (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath P (applyAut φ (trivialPresentation 2))) :
    l1Norm (foxDetAb P) ≤ 1 + 2 * (maxPassiveRelLen path * numAC3Steps path) := by
  have h1 := l1Norm_foxDetAb_le_one_add_two_mul_ac3FoxWork φ path
  have h2 := ac3FoxWork_le_maxPassiveRelLen_mul_numAC3Steps path
  omega

/-- **Master Peak-Length × `AC3`-Step-Count Product Bound (Total-Peak Form)**:
Along **every** rank-2 `ACPath P (applyAut φ (trivialPresentation 2))` (`∀ φ ∈ Aut(F₂)`),
`l1Norm (foxDetAb P) ≤ 1 + 2 * (maxPathTotalLen path * numAC3Steps path)`. -/
theorem l1Norm_foxDetAb_le_one_add_two_mul_maxPathTotalLen_mul_numAC3Steps
    {P : BalancedPresentation 2} (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath P (applyAut φ (trivialPresentation 2))) :
    l1Norm (foxDetAb P) ≤ 1 + 2 * (maxPathTotalLen path * numAC3Steps path) := by
  have h1 := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  have h2 := Nat.mul_le_mul_right (numAC3Steps path) (maxPassiveRelLen_le_maxPathTotalLen path)
  omega

/-- Concrete `peak × AC3-count` product lower bound `≥ 6` (and `numAC3Steps ≥ 1`) on
`X2 = T(1, 2; 3, 1)`. -/
theorem peak_mul_ac3Steps_ge_six_length14CensusX2 (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath length14CensusX2 (applyAut φ (trivialPresentation 2))) :
    6 ≤ maxPassiveRelLen path * numAC3Steps path ∧
    6 ≤ maxPathTotalLen path * numAC3Steps path ∧
    1 ≤ numAC3Steps path := by
  have h1 := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  have h2 := l1Norm_foxDetAb_le_one_add_two_mul_maxPathTotalLen_mul_numAC3Steps φ path
  rw [l1Norm_foxDetAb_length14CensusX2] at h1 h2
  refine ⟨by omega, by omega, ?_⟩
  by_contra hZero
  have hz : numAC3Steps path = 0 := by omega
  rw [hz, Nat.mul_zero] at h1
  omega

/-- Unbounded `peak × AC3-count` product lower bound `≥ n + 1` across the entire Akbulut–Kirby
series `AK(n + 1)` (`≥ 3` at `AK(3)`). -/
theorem peak_mul_ac3Steps_ge_akbulutKirby_succ (n : ℕ) (φ : MulAut (FreeGroup (Fin 2)))
    (path : ACPath (akbulutKirby ((n : ℤ) + 1)) (applyAut φ (trivialPresentation 2))) :
    n + 1 ≤ maxPassiveRelLen path * numAC3Steps path ∧
    n + 1 ≤ maxPathTotalLen path * numAC3Steps path ∧
    1 ≤ numAC3Steps path := by
  have h1 := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ path
  have h2 := l1Norm_foxDetAb_le_one_add_two_mul_maxPathTotalLen_mul_numAC3Steps φ path
  rw [l1Norm_foxDetAb_akbulutKirby_succ] at h1 h2
  refine ⟨by omega, by omega, ?_⟩
  by_contra hZero
  have hz : numAC3Steps path = 0 := by omega
  rw [hz, Nat.mul_zero] at h1
  omega

/-- Concrete `peak × AC3-count` product lower bounds `≥ 3, 4, 6` across `14_1 = millerSchuppP2 2`,
`14_2 = solitarBurnsMacedonska 2 2`, and `X1 = length14CensusX1`. -/
theorem peak_mul_ac3Steps_length14_frontier (φ : MulAut (FreeGroup (Fin 2))) :
    (∀ path : ACPath (millerSchuppP2 2) (applyAut φ (trivialPresentation 2)),
      3 ≤ maxPassiveRelLen path * numAC3Steps path ∧ 1 ≤ numAC3Steps path) ∧
    (∀ path : ACPath (solitarBurnsMacedonska 2 2) (applyAut φ (trivialPresentation 2)),
      4 ≤ maxPassiveRelLen path * numAC3Steps path ∧ 1 ≤ numAC3Steps path) ∧
    (∀ path : ACPath length14CensusX1 (applyAut φ (trivialPresentation 2)),
      6 ≤ maxPassiveRelLen path * numAC3Steps path ∧ 1 ≤ numAC3Steps path) := by
  rcases l1Norm_foxDetAb_length14_frontier with ⟨h1, h2, h3⟩
  refine ⟨fun p => ?_, fun p => ?_, fun p => ?_⟩
  · have hp := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ p
    refine ⟨by omega, ?_⟩
    by_contra hz; have h0 : numAC3Steps p = 0 := by omega
    rw [h0, Nat.mul_zero] at hp; omega
  · have hp := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ p
    refine ⟨by omega, ?_⟩
    by_contra hz; have h0 : numAC3Steps p = 0 := by omega
    rw [h0, Nat.mul_zero] at hp; omega
  · have hp := l1Norm_foxDetAb_le_one_add_two_mul_maxPassiveRelLen_mul_numAC3Steps φ p
    refine ⟨by omega, ?_⟩
    by_contra hz; have h0 : numAC3Steps p = 0 := by omega
    rw [h0, Nat.mul_zero] at hp; omega

end
end TruthMines.AndrewsCurtisConjecture
