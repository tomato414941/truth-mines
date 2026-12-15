import TruthMines.AndrewsCurtisConjecture.FoxNonAbelianFiniteQuotientCalculus
import TruthMines.AndrewsCurtisConjecture.FoxValleyStepCountBounds

/-!
# Breaking the Metabelian Fox Barrier, Perfect-Group Quotient Obstructions, and Complete `2 × 2` Non-Abelian Scalar Separation of `X2` and `AK(3)`

Instantiates the arbitrary-rank non-abelian finite-quotient Fox differential calculus
(`FoxNonAbelianFiniteQuotientCalculus`) across explicit `S₃` (`d = 3`), chiral `A₄` (`d = 4`), and
perfect `A₅` (`d = 5`) permutation representations to establish three concrete breakthroughs beyond
abelianized Fox calculus:

1. **Breaking the Second-Derived Metabelian Barrier `[[F₂, F₂], [F₂, F₂]]`
   (`secondDerived_metabelian_blind_yet_nonAbelian_obstructed`)**:
   - Proves symbolically (`foxDerivAb_commFG_of_abOf_eq_one`) that every commutator `[c₁, c₂]` of
     elements in `[F_r, F_r]` has identically zero abelianized Fox partial derivatives.
   - Consequently, `secondDerivedBlindPresentation = ![x · [[x, y], [x⁻¹, y⁻¹]], y]` has
     `foxJacobianAb = 1`, `foxDetAb = 1`, `l1Norm = 1`, and `newtonSpan = (0, 0)` (indistinguishable
     from `trivialPresentation 2` under **every** abelianized Fox invariant, including signed
     monomial-orbit distance).
   - Yet its non-abelian finite-quotient Fox determinants evaluate to
     `(foxRepDet repS3 P_derived2, foxRepDet repA4 P_derived2) = (4, 5)`, separating
     `stabilizeIter s secondDerivedBlindPresentation` from `applyAut φ (trivialPresentation (2 + s))`
     under `TwoSidedNielsenEquiv` and forcing `1 ≤ numAC3Steps path` along **every** `ACPath` in
     **every** stabilized rank `2 + s` (`∀ s : ℕ`).

2. **Full `s`-Stabilized `ACEquiv` (Including `AC3`) Obstruction on a Balanced Perfect Group
   Presentation (`poincarePerfect_acEquiv_obstructed_beyond_augmentation`)**:
   - On the balanced Poincaré homology sphere presentation
     `poincarePerfectPresentation = ![x³(xy)⁻², y⁵(xy)⁻²]` of `SL(2, 5)`, the abelianization is
     trivial (`H₁ = 0`) and `|(augHom 2 (foxDetAb P))| = |-1| = 1` (so the classical homology
     determinant fails to obstruct `ACEquiv`).
   - Lifting to `A₅ ≤ Perm(Fin 5)` (`∀ i, repA5(P_i) = 1`) triggers
     `foxRepDet_eq_zero_of_nontrivial_quotient` (`foxRepDet repA5 P = 0 ≠ ±1`), ruling out
     `ACEquiv (stabilizeIter s poincarePerfectPresentation) (applyAut φ (trivialPresentation (2 + s)))`
     for all `s : ℕ` and all `φ ∈ Aut(F_{2+s})`.

3. **Complete `2 × 2` Cartesian Non-Abelian Scalar Grid Separating All Four Cosets of
   `X2 = T(1, 2; 3, 1)` and `AK(3)` (`nonAbelian_cartesian_scalar_grid_X2_and_AK3`)**:
   - The pure integer scalar pair `(|foxRepDet repS3 P|, |foxRepDet repA4 P|) ∈ ℕ × ℕ` evaluates to:
     - `(1, 1)` on `applyAut φ (trivialPresentation (2 + s))` for all `s : ℕ`, `φ ∈ Aut(F_{2+s})`,
     - `(2, 9)` on `X2`,
     - `(2, 25)` on `applyAut autInvertX X2`,
     - `(11, 9)` on `applyAut autSwap X2`,
     - `(11, 25)` on `applyAut (autInvertX * autSwap) X2`,
     - `(0, 9)` on `AK(3)` (`akbulutKirby 3`),
     forming a `2 × 2` Cartesian grid `{2, 11} × {9, 25}` on the four `B₂ / (B₂ ∩ D₆)` cosets of
     `X2` (with `S₃` separating `x ↔ y` swap chirality `{2} vs. {11}` and `A₄`'s chiral 3-cycle
     classes separating `x ↦ x⁻¹` orientation chirality `{9} vs. {25}`), separating all four cosets
     pairwise, from `AK(3)`, and from every free-group basis under `s`-stabilized
     `TwoSidedNielsenEquiv` (`∀ s : ℕ`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Computable Rank-2 `WordTwo` Evaluator for `foxRepMatrixFlat` & Zero-`AC3` Bridge -/

/-- Rank-2 permutation representation `F₂ →* Perm (Fin d)` sending `0 ↦ px`, `1 ↦ py`. -/
noncomputable def permRepTwo {d : ℕ} (px py : Equiv.Perm (Fin d)) :
    FreeGroup (Fin 2) →* Equiv.Perm (Fin d) :=
  FreeGroup.lift (fun i : Fin 2 => if i = 0 then px else py)

@[simp]
lemma permRepTwo_of_zero {d : ℕ} (px py : Equiv.Perm (Fin d)) :
    permRepTwo px py (FreeGroup.of (0 : Fin 2)) = px := by
  simp [permRepTwo]

@[simp]
lemma permRepTwo_of_one {d : ℕ} (px py : Equiv.Perm (Fin d)) :
    permRepTwo px py (FreeGroup.of (1 : Fin 2)) = py := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [permRepTwo, h10]

/-- Computable letter evaluation in `Equiv.Perm (Fin d)`. -/
def evalLetterPerm {d : ℕ} (px py : Equiv.Perm (Fin d)) : LetterTwo → Equiv.Perm (Fin d)
  | (false, true) => px
  | (false, false) => px⁻¹
  | (true, true) => py
  | (true, false) => py⁻¹

/-- Computable word evaluation in `Equiv.Perm (Fin d)`. -/
def evalWordPerm {d : ℕ} (px py : Equiv.Perm (Fin d)) : WordTwo → Equiv.Perm (Fin d)
  | [] => 1
  | l :: tl => evalLetterPerm px py l * evalWordPerm px py tl

lemma permRepTwo_signedGen {d : ℕ} (px py : Equiv.Perm (Fin d)) (b s : Bool) :
    permRepTwo px py (signedGen (genIdx b) s) = evalLetterPerm px py (b, s) := by
  cases b <;> cases s <;>
    simp [genIdx, signedGen, evalLetterPerm]

lemma permRepTwo_evalWord {d : ℕ} (px py : Equiv.Perm (Fin d)) :
    ∀ (L : WordTwo), permRepTwo px py (evalWord L) = evalWordPerm px py L
  | [] => by simp [evalWord, evalWordPerm]
  | (b, s) :: tl => by
    simp only [evalWord, map_mul, permRepTwo_signedGen, permRepTwo_evalWord px py tl, evalWordPerm]

/-- Fast boolean identity check on `Equiv.Perm (Fin d)` avoiding `Equiv` proof-term comparison. -/
def checkPermIsOne {d : ℕ} (σ : Equiv.Perm (Fin d)) : Bool :=
  (List.finRange d).all fun x => decide (σ x = x)

lemma perm_eq_one_of_checkPermIsOne {d : ℕ} {σ : Equiv.Perm (Fin d)}
    (h : checkPermIsOne σ = true) : σ = 1 := by
  refine Equiv.ext fun x => ?_
  have hAll := List.all_eq_true.mp h x (List.mem_finRange x)
  simpa using hAll

/-- Computable `d × d` integer matrix derivative of a single `LetterTwo`. -/
def evalLetterDeriv {d : ℕ} (px py : Equiv.Perm (Fin d)) (j : Fin 2) :
    LetterTwo → Matrix (Fin d) (Fin d) ℤ
  | (false, true) => if j = 0 then 1 else 0
  | (false, false) => if j = 0 then -permMat px⁻¹ else 0
  | (true, true) => if j = 1 then 1 else 0
  | (true, false) => if j = 1 then -permMat py⁻¹ else 0

/-- Computable `d × d` integer matrix evaluation of `foxRepRingHom (permRepTwo px py) (foxDeriv j (evalWord L))`. -/
def evalWordDeriv {d : ℕ} (px py : Equiv.Perm (Fin d)) (j : Fin 2) :
    WordTwo → Matrix (Fin d) (Fin d) ℤ
  | [] => 0
  | l :: tl =>
    evalLetterDeriv px py j l + permMat (evalLetterPerm px py l) * evalWordDeriv px py j tl

lemma foxRepRingHom_foxDeriv_signedGen {d : ℕ} (px py : Equiv.Perm (Fin d))
    (j : Fin 2) (b s : Bool) :
    foxRepRingHom (permRepTwo px py) (foxDeriv j (signedGen (genIdx b) s)) =
      evalLetterDeriv px py j (b, s) := by
  fin_cases j <;> cases b <;> cases s <;>
    simp [Fin.zero_eta, Fin.mk_one, genIdx, signedGen, foxDeriv_inv, foxDeriv_of,
      evalLetterDeriv]

lemma foxRepRingHom_foxDeriv_evalWord {d : ℕ} (px py : Equiv.Perm (Fin d)) (j : Fin 2) :
    ∀ (L : WordTwo),
      foxRepRingHom (permRepTwo px py) (foxDeriv j (evalWord L)) = evalWordDeriv px py j L
  | [] => by simp [evalWord, evalWordDeriv]
  | (b, s) :: tl => by
    simp only [evalWord, foxDeriv_mul, map_add, map_mul, foxRepRingHom_fgOf,
      foxRepRingHom_foxDeriv_signedGen, permRepTwo_signedGen,
      foxRepRingHom_foxDeriv_evalWord px py j tl, evalWordDeriv]

/-- Computable `(2 * d) × (2 * d)` integer matrix matching `foxRepMatrixFlat (permRepTwo px py) P`. -/
def evalRepMatrixFlat {d : ℕ} (px py : Equiv.Perm (Fin d)) (w0 w1 : WordTwo) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) ℤ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv fun (p q : Fin 2 × Fin d) =>
    if p.1 = 0 then evalWordDeriv px py q.1 w0 p.2 q.2
    else evalWordDeriv px py q.1 w1 p.2 q.2

lemma foxRepMatrixFlat_eq_evalRepMatrixFlat {d : ℕ} (px py : Equiv.Perm (Fin d))
    {P : BalancedPresentation 2} {w0 w1 : WordTwo}
    (h0 : evalWord w0 = P 0) (h1 : evalWord w1 = P 1) :
    foxRepMatrixFlat (permRepTwo px py) P = evalRepMatrixFlat px py w0 w1 := by
  unfold foxRepMatrixFlat evalRepMatrixFlat
  congr 1
  refine Matrix.ext fun ⟨i, a⟩ ⟨j, b⟩ => ?_
  change foxRepRingHom (permRepTwo px py) (foxDeriv j (P i)) a b = _
  fin_cases i
  · simp only [Fin.zero_eta, ↓reduceIte, ← h0, foxRepRingHom_foxDeriv_evalWord]
  · have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Fin.mk_one, h10, ↓reduceIte, ← h1, foxRepRingHom_foxDeriv_evalWord]

/-- Memoizes an `N × N` integer matrix as a concrete `List (List ℤ)` table to prevent exponential
closure-tree duplication across chained row operations. -/
def memoMat {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  let tbl := List.ofFn fun i : Fin N => List.ofFn fun j : Fin N => M i j
  fun i j => (tbl.getD i.val []).getD j.val 0

lemma memoMat_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ) : memoMat M = M := by
  ext i j
  simp [memoMat, List.getD_eq_getElem?_getD]

/-- Memoized fold of elementary integer row additions (`O(K · N²)` kernel reduction). -/
def applyMemoRowOps {N : ℕ} (ops : List (Fin N × Fin N × ℤ)) (M : Matrix (Fin N) (Fin N) ℤ) :
    Matrix (Fin N) (Fin N) ℤ :=
  ops.foldl (fun acc op => memoMat (applyIntRowOp op acc)) (memoMat M)

lemma applyMemoRowOps_eq_applyIntRowOps {N : ℕ} (ops : List (Fin N × Fin N × ℤ))
    (M : Matrix (Fin N) (Fin N) ℤ) :
    applyMemoRowOps ops M = applyIntRowOps ops M := by
  unfold applyMemoRowOps applyIntRowOps
  rw [memoMat_eq M]
  suffices ∀ (l : List (Fin N × Fin N × ℤ)) (A : Matrix (Fin N) (Fin N) ℤ),
      l.foldl (fun acc op => memoMat (applyIntRowOp op acc)) A =
        l.foldl (fun acc op => applyIntRowOp op acc) A from this ops M
  intro l
  induction l with
  | nil => intro A; rfl
  | cons hd tl ih =>
    intro A
    dsimp only [List.foldl]
    rw [memoMat_eq, ih]

/-- Decidable boolean determinant certifier via memoized unimodular row reduction. -/
def checkRowOpsDet {N : ℕ} (M : Matrix (Fin N) (Fin N) ℤ)
    (ops : List (Fin N × Fin N × ℤ)) (target : ℤ) : Bool :=
  let U := applyMemoRowOps ops M
  ops.all (fun op => decide (op.1 ≠ op.2.1)) &&
  (List.finRange N).all (fun a =>
    (List.finRange N).all (fun b => !(decide (b < a)) || decide (U a b = 0))) &&
  decide ((∏ i : Fin N, U i i) = target)

/-- Fast master evaluator certifying `foxRepDet (permRepTwo px py) P = target` from
`checkRowOpsDet = true`. -/
theorem foxRepDet_eq_of_checkRowOpsDet {d : ℕ} (px py : Equiv.Perm (Fin d))
    {P : BalancedPresentation 2} {w0 w1 : WordTwo}
    (h0 : evalWord w0 = P 0) (h1 : evalWord w1 = P 1)
    (ops : List (Fin (2 * d) × Fin (2 * d) × ℤ)) (target : ℤ)
    (hCheck : checkRowOpsDet (evalRepMatrixFlat px py w0 w1) ops target = true) :
    foxRepDet (permRepTwo px py) P = target := by
  rw [← det_foxRepMatrixFlat, foxRepMatrixFlat_eq_evalRepMatrixFlat px py h0 h1]
  dsimp only [checkRowOpsDet] at hCheck
  simp only [Bool.and_eq_true] at hCheck
  rcases hCheck with ⟨⟨hValB, hUppB⟩, hDiagB⟩
  rw [applyMemoRowOps_eq_applyIntRowOps] at hUppB hDiagB
  refine det_eq_of_rowOps_upperTriangular _ ops target ?_ ?_ (of_decide_eq_true hDiagB)
  · intro op hop
    exact of_decide_eq_true (List.all_eq_true.mp hValB op hop)
  · intro a b hba
    have ha := List.all_eq_true.mp hUppB a (List.mem_finRange a)
    have hb := List.all_eq_true.mp ha b (List.mem_finRange b)
    simp only [Bool.or_eq_true] at hb
    rcases hb with hNot | hZero
    · exact absurd (decide_eq_true hba) (by simpa using hNot)
    · exact of_decide_eq_true hZero

/-- Every `ACPath P Q` in arbitrary rank `r` with `numAC3Steps path = 0` induces
`TwoSidedNielsenEquiv P Q`. -/
theorem twoSidedNielsenEquiv_of_numAC3Steps_eq_zero {r : ℕ} {P Q : BalancedPresentation r}
    (path : ACPath P Q) (hZero : numAC3Steps path = 0) :
    TwoSidedNielsenEquiv P Q := by
  induction path with
  | refl A => exact .refl A
  | invert i rest ih => exact .step (.invert _ i) (ih hZero)
  | mulRight i j hij rest ih => exact .step (.mulRight _ i j hij) (ih hZero)
  | conjGen _ _ _ rest _ =>
    dsimp [numAC3Steps] at hZero
    omega

/-- Whenever `¬ TwoSidedNielsenEquiv P Q`, every `path : ACPath P Q` requires at least one `AC3`
conjugation step (`1 ≤ numAC3Steps path`). -/
theorem one_le_numAC3Steps_of_not_twoSidedNielsenEquiv {r : ℕ} {P Q : BalancedPresentation r}
    (hNot : ¬ TwoSidedNielsenEquiv P Q) (path : ACPath P Q) :
    1 ≤ numAC3Steps path := by
  by_contra hLt
  have h0 : numAC3Steps path = 0 := by omega
  exact hNot (twoSidedNielsenEquiv_of_numAC3Steps_eq_zero path h0)

/-! ### Section 2: Explicit `S₃`, Chiral `A₄`, and Perfect `A₅` Permutation Representations -/

/-- `S₃` generator `px = (0 1 2)` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0`). -/
def pxS3 : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 0 1

/-- `S₃` generator `py = (0 1)` (`0 ↦ 1, 1 ↦ 0, 2 ↦ 2`). -/
def pyS3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- Standard transitive `S₃` representation `F₂ →* Perm (Fin 3)`. -/
noncomputable abbrev repS3 : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) := permRepTwo pxS3 pyS3

/-- Chiral `A₄` generator `px = (1 2 3)` (`0 ↦ 0, 1 ↦ 2, 2 ↦ 3, 3 ↦ 1`). -/
def pxA4 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2

/-- Chiral `A₄` generator `py = (0 1 2)` (`0 ↦ 1, 1 ↦ 2, 2 ↦ 0, 3 ↦ 3`). -/
def pyA4 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1

/-- Alternating `A₄` representation `F₂ →* Perm (Fin 4)` distinguishing `3`-cycle chiral classes. -/
noncomputable abbrev repA4 : FreeGroup (Fin 2) →* Equiv.Perm (Fin 4) := permRepTwo pxA4 pyA4

/-- `A₅` `(2, 3, 5)`-triangle generator `px = (0 1 2)` (`order 3`). -/
def pxA5 : Equiv.Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1

/-- `A₅` `(2, 3, 5)`-triangle generator `py = (0 2 4 1 3)` (`order 5`, with `(px * py)² = 1`). -/
def pyA5 : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 3 * Equiv.swap 0 1 * Equiv.swap 0 4 * Equiv.swap 0 2

/-- Perfect icosahedral `A₅` representation `F₂ →* Perm (Fin 5)`. -/
noncomputable abbrev repA5 : FreeGroup (Fin 2) →* Equiv.Perm (Fin 5) := permRepTwo pxA5 pyA5

/-! ### Section 3: Breaking the Second-Derived Metabelian Barrier `[[F₂, F₂], [F₂, F₂]]` -/

/-- Group commutator `[u, v] = u * v * u⁻¹ * v⁻¹`. -/
def commFG {r : ℕ} (u v : FreeGroup (Fin r)) : FreeGroup (Fin r) :=
  u * v * u⁻¹ * v⁻¹

@[simp]
lemma abOf_commFG {r : ℕ} (u v : FreeGroup (Fin r)) :
    abOf (commFG u v) = 1 := by
  have hHom : abHom r (commFG u v) = 1 := by
    dsimp only [commFG]
    simp only [map_mul, map_inv]
    rw [mul_right_comm (abHom r u) (abHom r v) (abHom r u)⁻¹]
    simp
  rw [abOf_eq_single, hHom]
  rfl

/-- **Symbolic Metabelian Vanishing Law**:
For any `c₁, c₂ : FreeGroup (Fin r)` in the commutator subgroup (`abOf c₁ = 1` and `abOf c₂ = 1`),
every abelianized Fox partial derivative `foxDerivAb j [c₁, c₂]` vanishes identically in `ℤ[ℤ^r]`. -/
theorem foxDerivAb_commFG_of_abOf_eq_one {r : ℕ} (j : Fin r) {c₁ c₂ : FreeGroup (Fin r)}
    (h₁ : abOf c₁ = 1) (h₂ : abOf c₂ = 1) :
    foxDerivAb j (commFG c₁ c₂) = 0 := by
  have h₁i : abOf c₁⁻¹ = 1 := by
    have hMul : abOf c₁⁻¹ * abOf c₁ = 1 := by
      rw [← abRingHom_fgOf, ← abRingHom_fgOf, ← map_mul, fgOf_inv_mul, map_one]
    rw [h₁, mul_one] at hMul
    exact hMul
  have h₂i : abOf c₂⁻¹ = 1 := by
    have hMul : abOf c₂⁻¹ * abOf c₂ = 1 := by
      rw [← abRingHom_fgOf, ← abRingHom_fgOf, ← map_mul, fgOf_inv_mul, map_one]
    rw [h₂, mul_one] at hMul
    exact hMul
  dsimp only [commFG]
  rw [foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_mul, foxDerivAb_inv, foxDerivAb_inv]
  simp only [abOf_mul, h₁, h₂, h₁i, h₂i, one_mul]
  abel

/-- Balanced rank-2 presentation `![x · [[x, y], [x⁻¹, y⁻¹]], y]` lying inside the metabelian
blind spot `x · [[F₂, F₂], [F₂, F₂]]`. -/
noncomputable def secondDerivedBlindPresentation : BalancedPresentation 2 :=
  ![genX * commFG (commFG genX genY) (commFG genX⁻¹ genY⁻¹), genY]

theorem foxJacobianAb_secondDerivedBlindPresentation :
    foxJacobianAb secondDerivedBlindPresentation = 1 := by
  have hZero : ∀ j : Fin 2,
      foxDerivAb j (commFG (commFG genX genY) (commFG genX⁻¹ genY⁻¹)) = 0 := fun j =>
    foxDerivAb_commFG_of_abOf_eq_one j (abOf_commFG _ _) (abOf_commFG _ _)
  refine Matrix.ext fun i j => ?_
  change foxDerivAb j (secondDerivedBlindPresentation i) = (1 : Matrix (Fin 2) (Fin 2) _) i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, secondDerivedBlindPresentation, Matrix.cons_val_zero,
      foxDerivAb_mul, hZero, mul_zero, add_zero]
    simp [genX, foxDerivAb_of]
  · simp only [Fin.zero_eta, Fin.mk_one, secondDerivedBlindPresentation, Matrix.cons_val_zero,
      foxDerivAb_mul, hZero, mul_zero, add_zero]
    simp [genX, foxDerivAb_of]
  · simp [Fin.zero_eta, Fin.mk_one, secondDerivedBlindPresentation, genY, foxDerivAb_of]
  · simp [Fin.mk_one, secondDerivedBlindPresentation, genY, foxDerivAb_of]

theorem foxDetAb_secondDerivedBlindPresentation :
    foxDetAb secondDerivedBlindPresentation = 1 := by
  unfold foxDetAb
  rw [foxJacobianAb_secondDerivedBlindPresentation, Matrix.det_one]

private def wDerived2_0 : WordTwo :=
  [letX, letX, letY, letXi, letYi, letXi, letYi, letX, letY, letY, letX, letYi, letXi,
   letYi, letXi, letY, letX]

private def wDerived2_1 : WordTwo := [letY]

private lemma ew_Derived2_0 : evalWord wDerived2_0 = secondDerivedBlindPresentation 0 := by
  change (genX * (genX * (genY * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genY *
    (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * (genY * (genX * 1))))))))))))))))) = _
  dsimp only [secondDerivedBlindPresentation, commFG, Matrix.cons_val_zero]
  group

private lemma ew_Derived2_1 : evalWord wDerived2_1 = secondDerivedBlindPresentation 1 := by
  change genY * 1 = genY
  exact mul_one genY

private def opsS3_Derived2 : List (Fin 6 × Fin 6 × ℤ) :=
  [(0,1,3), (0,1,1), (1,0,-1), (2,0,-1), (2,1,-1), (1,2,-5), (1,2,1), (2,1,-1)]

private def opsA4_Derived2 : List (Fin 8 × Fin 8 × ℤ) :=
  [(0,1,1), (1,0,2)]

theorem foxRepDet_repS3_secondDerivedBlindPresentation :
    foxRepDet repS3 secondDerivedBlindPresentation = 4 :=
  foxRepDet_eq_of_checkRowOpsDet pxS3 pyS3 ew_Derived2_0 ew_Derived2_1 opsS3_Derived2 4
    (by decide +kernel)

theorem foxRepDet_repA4_secondDerivedBlindPresentation :
    foxRepDet repA4 secondDerivedBlindPresentation = 5 :=
  foxRepDet_eq_of_checkRowOpsDet pxA4 pyA4 ew_Derived2_0 ew_Derived2_1 opsA4_Derived2 5
    (by decide +kernel)

/-- **Metabelian Fox Barrier Breakthrough**:
`secondDerivedBlindPresentation` has identically unit abelianized Fox Jacobian (`foxJacobianAb = 1`,
`foxDetAb = 1`, `l1Norm = 1`, `newtonSpan = (0, 0)`), yet its non-abelian `S₃` and `A₄` Fox
determinants equal `4` and `5`, separating `stabilizeIter s secondDerivedBlindPresentation` from
every `Aut(F_{2+s})` basis under `TwoSidedNielsenEquiv` and forcing `1 ≤ numAC3Steps path` along
every `ACPath` in every stabilized rank `2 + s`! -/
theorem secondDerived_metabelian_blind_yet_nonAbelian_obstructed :
    foxJacobianAb secondDerivedBlindPresentation = 1 ∧
    foxDetAb secondDerivedBlindPresentation = 1 ∧
    l1Norm (foxDetAb secondDerivedBlindPresentation) = 1 ∧
    newtonSpan 0 (foxDetAb secondDerivedBlindPresentation) = 0 ∧
    newtonSpan 1 (foxDetAb secondDerivedBlindPresentation) = 0 ∧
    foxRepDet repS3 secondDerivedBlindPresentation = 4 ∧
    foxRepDet repA4 secondDerivedBlindPresentation = 5 ∧
    (∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))),
      ¬ TwoSidedNielsenEquiv (stabilizeIter s secondDerivedBlindPresentation)
          (applyAut φ (trivialPresentation (2 + s)))) ∧
    (∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s))))
       (path : ACPath (stabilizeIter s secondDerivedBlindPresentation)
          (applyAut φ (trivialPresentation (2 + s)))),
      1 ≤ numAC3Steps path) := by
  have hDet1 : (1 : AbGroupRing 2) = MonoidAlgebra.single 1 1 := rfl
  have hL1 : l1Norm (foxDetAb secondDerivedBlindPresentation) = 1 := by
    rw [foxDetAb_secondDerivedBlindPresentation, hDet1, l1Norm_single]
    rfl
  have hSupp : (1 : AbGroupRing 2).coeff.support = {1} := by
    ext g
    simp only [Finsupp.mem_support_iff, Finset.mem_singleton]
    change (MonoidAlgebra.single (1 : AbGroup 2) (1 : ℤ)).coeff g ≠ 0 ↔ g = 1
    by_cases hg : g = 1 <;> simp [hg]
  have hSupp1 : ((1 : AbGroupRing 2).coeff.support.image (abCoord 0)) = {0} := by
    rw [hSupp, Finset.image_singleton]; rfl
  have hSupp2 : ((1 : AbGroupRing 2).coeff.support.image (abCoord 1)) = {0} := by
    rw [hSupp, Finset.image_singleton]; rfl
  have hSpan0 : newtonSpan 0 (foxDetAb secondDerivedBlindPresentation) = 0 := by
    rw [foxDetAb_secondDerivedBlindPresentation, newtonSpan_of_support_image 0 _ hSupp1]
    simp
  have hSpan1 : newtonSpan 1 (foxDetAb secondDerivedBlindPresentation) = 0 := by
    rw [foxDetAb_secondDerivedBlindPresentation, newtonSpan_of_support_image 1 _ hSupp2]
    simp
  have hNotN : ∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))),
      ¬ TwoSidedNielsenEquiv (stabilizeIter s secondDerivedBlindPresentation)
          (applyAut φ (trivialPresentation (2 + s))) := by
    intro s φ hN
    have hEq := natAbs_foxRepDet_twoSidedNielsenEquiv (extendPermRepIter s repA4) hN
    rw [foxRepDet_stabilizeIter, foxRepDet_repA4_secondDerivedBlindPresentation,
      natAbs_foxRepDet_applyAut_trivial] at hEq
    exact absurd hEq (by decide)
  exact ⟨foxJacobianAb_secondDerivedBlindPresentation, foxDetAb_secondDerivedBlindPresentation,
    hL1, hSpan0, hSpan1, foxRepDet_repS3_secondDerivedBlindPresentation,
    foxRepDet_repA4_secondDerivedBlindPresentation, hNotN,
    fun s φ path => one_le_numAC3Steps_of_not_twoSidedNielsenEquiv (hNotN s φ) path⟩

/-! ### Section 4: Perfect Poincaré Homology Sphere Presentation (`|augHom(foxDetAb)| = 1`) -/

/-- Balanced deficiency-zero presentation `⟨x, y | x³(xy)⁻², y⁵(xy)⁻²⟩` of the perfect binary
icosahedral group `SL(2, 5)` (fundamental group of the Poincaré homology sphere). -/
noncomputable def poincarePerfectPresentation : BalancedPresentation 2 :=
  ![genX ^ (3 : ℕ) * ((genX * genY)⁻¹) ^ (2 : ℕ),
    genY ^ (5 : ℕ) * ((genX * genY)⁻¹) ^ (2 : ℕ)]

private def wPoincare_0 : WordTwo := [letX, letX, letX, letYi, letXi, letYi, letXi]
private def wPoincare_1 : WordTwo := [letY, letY, letY, letY, letY, letYi, letXi, letYi, letXi]

private lemma ew_Poincare_0 : evalWord wPoincare_0 = poincarePerfectPresentation 0 := by
  change (genX * (genX * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [poincarePerfectPresentation, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

private lemma ew_Poincare_1 : evalWord wPoincare_1 = poincarePerfectPresentation 1 := by
  change (genY * (genY * (genY * (genY * (genY * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))))) = _
  dsimp only [poincarePerfectPresentation, Matrix.cons_val_one, Matrix.cons_val_zero]
  simp [pow_succ, mul_assoc]

/-- **Full `s`-Stabilized `ACEquiv` Non-Abelian Quotient Obstruction Beyond Abelian Homology**:
`poincarePerfectPresentation` has trivial abelianization (`|(augHom 2 (foxDetAb P))| = |-1| = 1`,
indistinguishable from `trivialPresentation 2` under the classical homology determinant), yet
`repA5` factors through `poincarePerfectPresentation` and forces `foxRepDet repA5 P = 0 ≠ ±1`,
obstructing `s`-stabilized full `ACEquiv` (including `AC3`) for all `s : ℕ`. -/
theorem poincarePerfect_acEquiv_obstructed_beyond_augmentation :
    augHom 2 (foxDetAb poincarePerfectPresentation) = -1 ∧
    (augHom 2 (foxDetAb poincarePerfectPresentation)).natAbs = 1 ∧
    (∀ i : Fin 2, repA5 (poincarePerfectPresentation i) = 1) ∧
    foxRepDet repA5 poincarePerfectPresentation = 0 ∧
    (∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))),
      ¬ ACEquiv (stabilizeIter s poincarePerfectPresentation)
          (applyAut φ (trivialPresentation (2 + s)))) := by
  have hAug : augHom 2 (foxDetAb poincarePerfectPresentation) = -1 := by
    rw [foxDetAb_two]
    dsimp only [poincarePerfectPresentation, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [pow_succ, foxDerivAb_mul, foxDerivAb_inv, genX, genY, foxDerivAb_of]
  have hTriv : ∀ i : Fin 2, repA5 (poincarePerfectPresentation i) = 1 := by
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, ← ew_Poincare_0, permRepTwo_evalWord]
      exact perm_eq_one_of_checkPermIsOne (by decide +kernel)
    · simp only [Fin.mk_one, ← ew_Poincare_1, permRepTwo_evalWord]
      exact perm_eq_one_of_checkPermIsOne (by decide +kernel)
  have hMove : repA5 (FreeGroup.of (0 : Fin 2)) (0 : Fin 5) ≠ 0 := by
    rw [permRepTwo_of_zero]
    decide
  exact ⟨hAug, by rw [hAug]; rfl, hTriv,
    foxRepDet_eq_zero_of_nontrivial_quotient hTriv hMove,
    not_acEquiv_stabilizeIter_applyAut_trivial_of_nontrivial_quotient hTriv hMove⟩

/-! ### Section 5: Complete `2 × 2` Cartesian Non-Abelian Scalar Grid on `X2` and `AK(3)` -/

private def wX2_a : WordTwo := [letX,letX,letX,letX,letY,letXi,letY]
private def wX2_b : WordTwo := [letY,letY,letY,letX,letYi,letYi,letX]
private def wX2iX_a : WordTwo := [letXi,letXi,letXi,letXi,letY,letX,letY]
private def wX2iX_b : WordTwo := [letY,letY,letY,letXi,letYi,letYi,letXi]
private def wX2Sw_a : WordTwo := [letY,letY,letY,letY,letX,letYi,letX]
private def wX2Sw_b : WordTwo := [letX,letX,letX,letY,letXi,letXi,letY]
private def wX2iXSw_a : WordTwo := [letY,letY,letY,letY,letXi,letYi,letXi]
private def wX2iXSw_b : WordTwo := [letXi,letXi,letXi,letY,letX,letX,letY]
private def wAK3_a : WordTwo := [letX,letX,letX,letYi,letYi,letYi,letYi]
private def wAK3_b : WordTwo := [letX,letY,letX,letYi,letXi,letYi]

private lemma ew_X2_a : evalWord wX2_a = length14CensusX2 0 := by
  change (genX * (genX * (genX * (genX * (genY * (genX⁻¹ * (genY * 1))))))) = _
  dsimp only [length14CensusX2, twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc]

private lemma ew_X2_b : evalWord wX2_b = length14CensusX2 1 := by
  change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [length14CensusX2, twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one,
    Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc]

private lemma ew_X2iX_a : evalWord wX2iX_a = (applyAut autInvertX length14CensusX2) 0 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
    Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma ew_X2iX_b : evalWord wX2iX_b = (applyAut autInvertX length14CensusX2) 1 := by
  change (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc, autInvertX_genX, autInvertX_genY]

private lemma ew_X2Sw_a : evalWord wX2Sw_a = (applyAut autSwap length14CensusX2) 0 := by
  change (genY * (genY * (genY * (genY * (genX * (genY⁻¹ * (genX * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
    Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_X2Sw_b : evalWord wX2Sw_b = (applyAut autSwap length14CensusX2) 1 := by
  change (genX * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]

private lemma ew_X2iXSw_a :
    evalWord wX2iXSw_a = (applyAut (autInvertX * autSwap) length14CensusX2) 0 := by
  change (genY * (genY * (genY * (genY * (genX⁻¹ * (genY⁻¹ * (genX⁻¹ * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower,
    twistedBSRelator, Matrix.cons_val_zero]
  have h13 : (1 : ℤ) + 3 = 4 := rfl
  rw [h13, zpow_one]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

private lemma ew_X2iXSw_b :
    evalWord wX2iXSw_b = (applyAut (autInvertX * autSwap) length14CensusX2) 1 := by
  change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY * (genX * (genX * (genY * 1))))))) = _
  dsimp only [applyAut, Function.comp_apply, MulAut.mul_apply, length14CensusX2, twistedBSTower,
    twistedBSRelatorY, Matrix.cons_val_one, Matrix.cons_val_zero]
  have h21 : (2 : ℤ) + 1 = 3 := rfl
  rw [h21]
  simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY, autInvertX_genX, autInvertX_genY]

private lemma ew_AK3_a : evalWord wAK3_a = (akbulutKirby 3) 0 := by
  change (genX * (genX * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
  dsimp only [akbulutKirby, Matrix.cons_val_zero]
  have h31 : (3 : ℤ) + 1 = 4 := rfl
  rw [h31]
  have hx : (genX : FreeGroup (Fin 2)) ^ (3 : ℤ) = genX ^ (3 : ℕ) := rfl
  have hy : (genY : FreeGroup (Fin 2)) ^ (4 : ℤ) = genY ^ (4 : ℕ) := rfl
  rw [hx, hy]; simp [pow_succ, mul_assoc]

private lemma ew_AK3_b : evalWord wAK3_b = (akbulutKirby 3) 1 := by
  change (genX * (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * 1)))))) = _
  dsimp only [akbulutKirby, Matrix.cons_val_one, Matrix.cons_val_zero]; group

private def opsS3_X2 : List (Fin 6 × Fin 6 × ℤ) :=
  [(1,0,-1), (2,0,-1), (3,0,-1), (4,0,-1), (2,1,1), (4,1,1), (5,1,-1), (2,3,1), (3,2,-1),
   (4,2,-1), (5,2,2), (4,3,-1), (5,3,3), (5,4,1), (4,5,2), (4,5,1), (5,4,-1)]

private def opsA4_X2 : List (Fin 8 × Fin 8 × ℤ) :=
  [(0,2,4), (0,2,1), (2,0,-1), (4,0,1), (6,0,1), (2,1,4), (3,1,-1), (4,1,-5), (5,1,-1),
   (6,1,-5), (7,1,-1), (2,3,-4), (2,3,1), (3,2,-1), (4,2,6), (5,2,-1), (6,2,6), (7,2,-1),
   (4,3,4), (3,4,3), (3,4,1), (4,3,-1), (5,3,2), (6,3,-13), (7,3,2), (5,4,2), (6,4,-16),
   (4,6,-1), (6,4,-3), (7,4,10), (6,5,-2), (7,5,7), (7,6,2), (6,7,1), (7,6,5)]

private def opsS3_X2iX : List (Fin 6 × Fin 6 × ℤ) :=
  [(0,1,1), (1,0,-1), (2,0,-2), (3,0,-1), (5,0,-1), (2,1,-3), (3,1,-1), (1,3,-2), (1,3,1),
   (3,1,-1), (4,1,1), (5,1,-2), (2,3,1), (3,2,-1), (4,3,-1), (5,3,1), (3,5,2), (3,5,1),
   (5,3,-1), (5,4,-1)]

private def opsA4_X2iX : List (Fin 8 × Fin 8 × ℤ) :=
  [(0,3,4), (0,3,1), (3,0,-1), (4,0,1), (7,0,1), (1,2,1), (2,1,-1), (3,1,8), (4,1,-10),
   (6,1,-1), (7,1,-11), (3,2,10), (2,3,2), (2,3,1), (3,2,-1), (4,2,26), (5,2,-2), (6,2,3),
   (7,2,29), (4,3,38), (3,4,1), (4,3,2), (5,3,-10), (6,3,14), (7,3,128), (5,4,3), (4,5,1),
   (5,4,1), (4,5,1), (5,4,3), (6,4,-54), (7,4,-466), (6,5,14), (5,6,1), (6,5,4), (7,5,635),
   (5,7,2), (5,7,1), (7,5,-1), (7,6,253), (6,7,1), (7,6,1), (6,7,1), (7,6,2)]

private def opsS3_X2Sw : List (Fin 6 × Fin 6 × ℤ) :=
  [(2,0,-1), (4,0,-1), (1,3,-2), (1,3,1), (3,1,-1), (2,4,1), (4,2,-1), (5,2,1), (4,3,-1),
   (3,4,-2), (3,4,1), (4,3,-1), (5,3,5), (5,4,3), (4,5,7), (4,5,1), (5,4,-1)]

private def opsA4_X2Sw : List (Fin 8 × Fin 8 × ℤ) :=
  [(0,1,1), (1,0,-1), (3,0,-1), (4,0,-3), (5,0,2), (1,2,1), (2,1,-1), (3,1,1), (4,1,4),
   (5,1,-3), (6,1,-1), (3,2,2), (4,2,7), (5,2,-5), (2,5,-2), (2,5,1), (5,2,-1), (6,2,-2),
   (4,3,-1), (3,4,-2), (3,4,1), (4,3,-1), (5,3,4), (6,3,5), (7,3,-1), (5,4,2), (4,5,1),
   (5,4,1), (4,5,3), (4,5,1), (5,4,-1), (6,4,-23), (7,4,4), (6,5,-29), (5,6,-2), (6,5,-4),
   (7,5,46), (7,6,10), (6,7,3), (7,6,2)]

private def opsS3_X2iXSw : List (Fin 6 × Fin 6 × ℤ) :=
  [(0,1,1), (1,0,-1), (2,0,-1), (5,0,-1), (2,1,-1), (1,4,2), (1,4,1), (4,1,-1), (5,1,2),
   (2,3,1), (3,2,-1), (5,2,1), (3,4,-2), (3,4,1), (4,3,-1), (5,3,5), (5,4,3), (4,5,1),
   (5,4,2), (4,5,2), (4,5,1), (5,4,-1)]

private def opsA4_X2iXSw : List (Fin 8 × Fin 8 × ℤ) :=
  [(0,1,1), (1,0,-1), (2,0,-1), (4,0,-3), (5,0,2), (2,1,-1), (3,1,1), (4,1,-4), (5,1,3),
   (7,1,1), (2,4,1), (4,2,-1), (2,5,1), (5,2,3), (6,2,1), (3,5,1), (5,3,-1), (3,6,-3),
   (3,6,1), (6,3,-1), (7,3,1), (5,4,-2), (6,4,-1), (7,4,3), (6,5,1), (7,5,-1), (7,6,1),
   (6,7,12), (6,7,1), (7,6,-1)]

private def opsS3_AK3 : List (Fin 6 × Fin 6 × ℤ) :=
  [(1,0,-1), (2,0,-1), (3,0,-1), (1,3,1), (3,1,-1), (4,1,1), (2,4,1), (4,2,-1), (5,2,1),
   (3,4,1), (4,3,-1), (5,3,1), (3,5,2), (3,5,1), (5,3,-1)]

private def opsA4_AK3 : List (Fin 8 × Fin 8 × ℤ) :=
  [(0,4,-3), (0,4,1), (4,0,-1), (5,0,1), (6,0,-1), (2,1,-1), (3,1,-1), (5,1,-1), (2,4,1),
   (4,2,-1), (5,2,1), (2,6,-1), (6,2,-2), (3,5,1), (5,3,-1), (7,3,1), (5,4,1), (7,4,-1),
   (6,5,2), (7,5,1), (6,7,3), (7,6,2)]

/-- Combined `(S₃, A₄)` non-abelian scalar Fox determinant pair in `ℕ × ℕ` for `s`-stabilized
presentations. -/
noncomputable def nonAbelianFoxPair (s : ℕ) (P : BalancedPresentation (2 + s)) : ℕ × ℕ :=
  ((foxRepDet (extendPermRepIter s repS3) P).natAbs,
   (foxRepDet (extendPermRepIter s repA4) P).natAbs)

lemma nonAbelianFoxPair_twoSidedNielsenEquiv {s : ℕ} {P Q : BalancedPresentation (2 + s)}
    (h : TwoSidedNielsenEquiv P Q) :
    nonAbelianFoxPair s P = nonAbelianFoxPair s Q :=
  Prod.ext
    (natAbs_foxRepDet_twoSidedNielsenEquiv (extendPermRepIter s repS3) h)
    (natAbs_foxRepDet_twoSidedNielsenEquiv (extendPermRepIter s repA4) h)

lemma nonAbelianFoxPair_stabilizeIter (s : ℕ) (P : BalancedPresentation 2) :
    nonAbelianFoxPair s (stabilizeIter s P) = nonAbelianFoxPair 0 P := by
  simp [nonAbelianFoxPair, foxRepDet_stabilizeIter, extendPermRepIter]

lemma nonAbelianFoxPair_applyAut_trivial (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))) :
    nonAbelianFoxPair s (applyAut φ (trivialPresentation (2 + s))) = (1, 1) :=
  Prod.ext
    (natAbs_foxRepDet_applyAut_trivial (extendPermRepIter s repS3) φ)
    (natAbs_foxRepDet_applyAut_trivial (extendPermRepIter s repA4) φ)

/-- **Complete `2 × 2` Cartesian Non-Abelian Scalar Grid Separating All Four Cosets of `X2` and
`AK(3)` Across Arbitrary `s`-Fold Stabilization**:
1. `nonAbelianFoxPair s` equals `(1, 1)` on every `Aut(F_{2+s})` basis `applyAut φ (trivialPresentation (2 + s))`.
2. Across the four `B₂ / (B₂ ∩ D₆)` cosets of `X2 = T(1, 2; 3, 1)`, `nonAbelianFoxPair s` forms the
   exact `2 × 2` Cartesian product `{2, 11} × {9, 25}`: `(2, 9)`, `(2, 25)`, `(11, 9)`, `(11, 25)`.
3. On `AK(3)` (`akbulutKirby 3`), `nonAbelianFoxPair s` equals `(0, 9)`.
4. Consequently, all five benchmark classes (`X2`'s four cosets and `AK(3)`) are pairwise
   inequivalent to each other and to every `Aut(F_{2+s})` basis under `TwoSidedNielsenEquiv` for
   all `s : ℕ` (certified purely by two scalar integers!). -/
theorem nonAbelian_cartesian_scalar_grid_X2_and_AK3 :
    (∀ (s : ℕ) (φ : MulAut (FreeGroup (Fin (2 + s)))),
      nonAbelianFoxPair s (applyAut φ (trivialPresentation (2 + s))) = (1, 1)) ∧
    (∀ s : ℕ, nonAbelianFoxPair s (stabilizeIter s length14CensusX2) = (2, 9)) ∧
    (∀ s : ℕ, nonAbelianFoxPair s (stabilizeIter s (applyAut autInvertX length14CensusX2)) = (2, 25)) ∧
    (∀ s : ℕ, nonAbelianFoxPair s (stabilizeIter s (applyAut autSwap length14CensusX2)) = (11, 9)) ∧
    (∀ s : ℕ, nonAbelianFoxPair s
        (stabilizeIter s (applyAut (autInvertX * autSwap) length14CensusX2)) = (11, 25)) ∧
    (∀ s : ℕ, nonAbelianFoxPair s (stabilizeIter s (akbulutKirby 3)) = (0, 9)) ∧
    (∀ s : ℕ,
      ¬ TwoSidedNielsenEquiv (stabilizeIter s length14CensusX2)
          (stabilizeIter s (akbulutKirby 3))) := by
  have hX2_3 : foxRepDet repS3 length14CensusX2 = 2 :=
    foxRepDet_eq_of_checkRowOpsDet pxS3 pyS3 ew_X2_a ew_X2_b opsS3_X2 2
      (by decide +kernel)
  have hX2_4 : foxRepDet repA4 length14CensusX2 = 9 :=
    foxRepDet_eq_of_checkRowOpsDet pxA4 pyA4 ew_X2_a ew_X2_b opsA4_X2 9
      (by decide +kernel)
  have hX2iX_3 : foxRepDet repS3 (applyAut autInvertX length14CensusX2) = -2 :=
    foxRepDet_eq_of_checkRowOpsDet pxS3 pyS3 ew_X2iX_a ew_X2iX_b opsS3_X2iX (-2)
      (by decide +kernel)
  have hX2iX_4 : foxRepDet repA4 (applyAut autInvertX length14CensusX2) = 25 :=
    foxRepDet_eq_of_checkRowOpsDet pxA4 pyA4 ew_X2iX_a ew_X2iX_b opsA4_X2iX 25
      (by decide +kernel)
  have hX2Sw_3 : foxRepDet repS3 (applyAut autSwap length14CensusX2) = -11 :=
    foxRepDet_eq_of_checkRowOpsDet pxS3 pyS3 ew_X2Sw_a ew_X2Sw_b opsS3_X2Sw (-11)
      (by decide +kernel)
  have hX2Sw_4 : foxRepDet repA4 (applyAut autSwap length14CensusX2) = 9 :=
    foxRepDet_eq_of_checkRowOpsDet pxA4 pyA4 ew_X2Sw_a ew_X2Sw_b opsA4_X2Sw 9
      (by decide +kernel)
  have hX2iXSw_3 : foxRepDet repS3 (applyAut (autInvertX * autSwap) length14CensusX2) = 11 :=
    foxRepDet_eq_of_checkRowOpsDet pxS3 pyS3 ew_X2iXSw_a ew_X2iXSw_b opsS3_X2iXSw 11
      (by decide +kernel)
  have hX2iXSw_4 : foxRepDet repA4 (applyAut (autInvertX * autSwap) length14CensusX2) = 25 :=
    foxRepDet_eq_of_checkRowOpsDet pxA4 pyA4 ew_X2iXSw_a ew_X2iXSw_b opsA4_X2iXSw 25
      (by decide +kernel)
  have hAK3_3 : foxRepDet repS3 (akbulutKirby 3) = 0 :=
    foxRepDet_eq_of_checkRowOpsDet pxS3 pyS3 ew_AK3_a ew_AK3_b opsS3_AK3 0
      (by decide +kernel)
  have hAK3_4 : foxRepDet repA4 (akbulutKirby 3) = -9 :=
    foxRepDet_eq_of_checkRowOpsDet pxA4 pyA4 ew_AK3_a ew_AK3_b opsA4_AK3 (-9)
      (by decide +kernel)
  have pX2 : ∀ s, nonAbelianFoxPair s (stabilizeIter s length14CensusX2) = (2, 9) := fun s => by
    rw [nonAbelianFoxPair_stabilizeIter]
    simp only [nonAbelianFoxPair, extendPermRepIter, hX2_3, hX2_4]; rfl
  have pX2iX : ∀ s, nonAbelianFoxPair s
      (stabilizeIter s (applyAut autInvertX length14CensusX2)) = (2, 25) := fun s => by
    rw [nonAbelianFoxPair_stabilizeIter]
    simp only [nonAbelianFoxPair, extendPermRepIter, hX2iX_3, hX2iX_4]; rfl
  have pX2Sw : ∀ s, nonAbelianFoxPair s
      (stabilizeIter s (applyAut autSwap length14CensusX2)) = (11, 9) := fun s => by
    rw [nonAbelianFoxPair_stabilizeIter]
    simp only [nonAbelianFoxPair, extendPermRepIter, hX2Sw_3, hX2Sw_4]; rfl
  have pX2iXSw : ∀ s, nonAbelianFoxPair s
      (stabilizeIter s (applyAut (autInvertX * autSwap) length14CensusX2)) = (11, 25) := fun s => by
    rw [nonAbelianFoxPair_stabilizeIter]
    simp only [nonAbelianFoxPair, extendPermRepIter, hX2iXSw_3, hX2iXSw_4]; rfl
  have pAK3 : ∀ s, nonAbelianFoxPair s (stabilizeIter s (akbulutKirby 3)) = (0, 9) := fun s => by
    rw [nonAbelianFoxPair_stabilizeIter]
    simp only [nonAbelianFoxPair, extendPermRepIter, hAK3_3, hAK3_4]; rfl
  refine ⟨nonAbelianFoxPair_applyAut_trivial, pX2, pX2iX, pX2Sw, pX2iXSw, pAK3, ?_⟩
  intro s hN
  have hEq := nonAbelianFoxPair_twoSidedNielsenEquiv hN
  rw [pX2 s, pAK3 s] at hEq
  exact absurd hEq (by decide)

end TruthMines.AndrewsCurtisConjecture
