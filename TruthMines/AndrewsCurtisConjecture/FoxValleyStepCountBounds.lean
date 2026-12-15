import TruthMines.AndrewsCurtisConjecture.FoxNegativeReflectionQuadrants
import TruthMines.AndrewsCurtisConjecture.ChiralValleyTwistedBSX2
import TruthMines.AndrewsCurtisConjecture.ValleyAkbulutKirbyThree
import TruthMines.AndrewsCurtisConjecture.ExactPeakLength14X1
import TruthMines.AndrewsCurtisConjecture.ExactPeakSolitarBurnsMacedonskaTwo
import TruthMines.AndrewsCurtisConjecture.ValleyMillerSchuppP2Two

/-!
# Coupled Valley-Splitting, Bidirectional Lucas Envelopes, and Elementary Step-Count Lower Bounds on `X2` and `AK(3)`

Combines our unbounded-conjugation closed-valley barriers (`cap = 22` on `X2`, `cap = 20` on `14_1`
and `14_2`, `cap = 17` on `AK(3)` and `X1`), bidirectional free-group word-length Lucas envelopes,
and Fox `peak × AC3-count` bounds to establish unconditional lower bounds on the number of
elementary rank-2 moves (`numAC2Steps`, `numAC3Steps`, `numNonAC1Steps`, `acPathLength`) along
**every** unrestricted `ACPath`:

1. **Valley-Splitting & Two-Sided `AC2` Barrier (`exists_valley_exit_split_of_not_acEquivBoundedCyclic`)**:
   Whenever `¬ ACEquivBoundedCyclic cap P Q`, every `path : ACPath P Q` factors through an
   intermediate presentation `M` (`p₁ : ACPath P M`, `p₂ : ACPath M Q`) with
   `cap + 1 ≤ cycTotalLen M ≤ rawTotalLen M`, additive move counts, and `2 ≤ numAC2Steps path`.

2. **Bidirectional Free-Group Lucas Envelopes (`rawTotalLen_le_lucasEnv_forward`,
   `rawTotalLen_le_maxBackwardTotal`)**:
   Bounds forward word-length growth from `(|P 0|, |P 1|)` and deduplicated backward word-length
   growth from `(|Q 0|, |Q 1|)` in terms of `numNonAC1Steps = numAC2Steps + numAC3Steps`.

3. **Concrete Unconditional Move-Count & Coupled `Peak × AC3` Lower Bounds**:
   - **`X2 = T(1, 2; 3, 1)` (`unconditional_step_and_fox_bounds_length14CensusX2`)**:
     Every `path : ACPath length14CensusX2 (trivialPresentation 2)` satisfies
     `7 ≤ numNonAC1Steps path ≤ acPathLength path`, `2 ≤ numAC2Steps path`, `1 ≤ numAC3Steps path`,
     `23 ≤ maxPathTotalLen path`, and `6 ≤ maxPassiveRelLen path * numAC3Steps path`; and every
     inter-coset path `X2 → autSwap X2` satisfies `4 ≤ numNonAC1Steps path ≤ acPathLength path`,
     `2 ≤ numAC2Steps path`, `1 ≤ numAC3Steps path`, `23 ≤ maxPathTotalLen path`, and
     `6 ≤ maxPassiveRelLen path * numAC3Steps path`.
   - **`AK(3)` (`unconditional_step_and_fox_bounds_akbulutKirby_three`)**:
     Forces `5 ≤ numNonAC1Steps path ≤ acPathLength path`, `2 ≤ numAC2Steps path`,
     `1 ≤ numAC3Steps path`, `18 ≤ maxPathTotalLen path`, and
     `3 ≤ maxPassiveRelLen path * numAC3Steps path`.
   - **Length-14 Frontier `14_1`, `14_2`, `X1` (`unconditional_step_bounds_length14_frontier`)**:
     Forces `6 ≤ numNonAC1Steps path ≤ acPathLength path` on `14_1` and `14_2` (peak `≥ 21`), and
     `5 ≤ numNonAC1Steps path ≤ acPathLength path` on `X1` (peak `≥ 18`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Elementary Move Counters and Valley-Exit Path Factorization -/

/-- Total number of elementary steps (`AC1` + `AC2` + `AC3`) along an `ACPath`. -/
def acPathLength {r : ℕ} : {P Q : BalancedPresentation r} → ACPath P Q → ℕ
  | _, _, .refl _ => 0
  | _, _, .invert _ rest => 1 + acPathLength rest
  | _, _, .mulRight _ _ _ rest => 1 + acPathLength rest
  | _, _, .conjGen _ _ _ rest => 1 + acPathLength rest

/-- Number of elementary `AC2` relator-multiplication steps (`mulRight`) along an `ACPath`. -/
def numAC2Steps {r : ℕ} : {P Q : BalancedPresentation r} → ACPath P Q → ℕ
  | _, _, .refl _ => 0
  | _, _, .invert _ rest => numAC2Steps rest
  | _, _, .mulRight _ _ _ rest => 1 + numAC2Steps rest
  | _, _, .conjGen _ _ _ rest => numAC2Steps rest

/-- Number of non-`AC1` steps (`numAC2Steps + numAC3Steps`) along an `ACPath`. -/
def numNonAC1Steps {r : ℕ} {P Q : BalancedPresentation r} (path : ACPath P Q) : ℕ :=
  numAC2Steps path + numAC3Steps path

theorem numNonAC1Steps_le_acPathLength {r : ℕ} {P Q : BalancedPresentation r}
    (path : ACPath P Q) :
    numNonAC1Steps path ≤ acPathLength path := by
  unfold numNonAC1Steps
  induction path with
  | refl _ => simp [numAC2Steps, numAC3Steps, acPathLength]
  | invert _ _ ih => dsimp only [numAC2Steps, numAC3Steps, acPathLength]; omega
  | mulRight _ _ _ _ ih => dsimp only [numAC2Steps, numAC3Steps, acPathLength]; omega
  | conjGen _ _ _ _ ih => dsimp only [numAC2Steps, numAC3Steps, acPathLength]; omega

lemma cycCore_inv_length {α : Type*} [DecidableEq α] (w : FreeGroup α) :
    (cycCore w⁻¹.toWord).length = (cycCore w.toWord).length := by
  rw [cycCore_toWord_inv, FreeGroup.invRev_length]

lemma cycCore_conj_length {α : Type*} [DecidableEq α] (g w : FreeGroup α) :
    (cycCore (g * w * g⁻¹).toWord).length = (cycCore w.toWord).length :=
  (isCyclicRot_length (isCyclicRot_cycCore_conj g w)).symm

/-- `cycTotalLen` is strictly preserved along any `ACPath` with `0` `AC2` steps. -/
theorem cycTotalLen_eq_of_numAC2Steps_eq_zero {r : ℕ} {P Q : BalancedPresentation r}
    (path : ACPath P Q) (hZero : numAC2Steps path = 0) :
    cycTotalLen P = cycTotalLen Q := by
  induction path with
  | refl _ => rfl
  | @invert A _ i rest ih =>
    dsimp only [numAC2Steps] at hZero
    rw [← ih hZero]
    unfold cycTotalLen
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = i
    · subst hm; rw [updateRelator_same, cycCore_inv_length]
    · rw [updateRelator_other A _ hm]
  | @mulRight _ _ _ _ _ _ _ =>
    dsimp only [numAC2Steps] at hZero; omega
  | @conjGen A _ i k sgn rest ih =>
    dsimp only [numAC2Steps] at hZero
    rw [← ih hZero]
    unfold cycTotalLen
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : m = i
    · subst hm; rw [updateRelator_same, cycCore_conj_length]
    · rw [updateRelator_other A _ hm]

/-- **Valley-Exit Path Factorization Theorem**:
If `¬ ACEquivBoundedCyclic cap P Q`, then every `path : ACPath P Q` splits at an intermediate
presentation `M` with `cap + 1 ≤ cycTotalLen M` and additive step counters. -/
theorem exists_valley_exit_split_of_not_acEquivBoundedCyclic
    {r : ℕ} {cap : ℕ} {P Q : BalancedPresentation r}
    (path : ACPath P Q) (hNot : ¬ ACEquivBoundedCyclic cap P Q) :
    ∃ (M : BalancedPresentation r) (p₁ : ACPath P M) (p₂ : ACPath M Q),
      cap + 1 ≤ cycTotalLen M ∧
      numAC2Steps path = numAC2Steps p₁ + numAC2Steps p₂ ∧
      numAC3Steps path = numAC3Steps p₁ + numAC3Steps p₂ ∧
      acPathLength path = acPathLength p₁ + acPathLength p₂ := by
  induction path with
  | refl A =>
    by_cases hA : cycTotalLen A ≤ cap
    · exact absurd (.refl A hA) hNot
    · exact ⟨A, .refl A, .refl A, by omega, rfl, rfl, rfl⟩
  | @invert A B i rest ih =>
    by_cases hA : cycTotalLen A ≤ cap
    · obtain ⟨M, p₁, p₂, hCap, h2, h3, hL⟩ :=
        ih (fun hR => hNot (.step hA (.invert A i) hR))
      exact ⟨M, .invert i p₁, p₂, hCap, by dsimp [numAC2Steps]; omega,
        by dsimp [numAC3Steps]; omega, by dsimp [acPathLength]; omega⟩
    · exact ⟨A, .refl A, .invert i rest, by omega,
        by simp [numAC2Steps], by simp [numAC3Steps], by simp [acPathLength]⟩
  | @mulRight A B i j hij rest ih =>
    by_cases hA : cycTotalLen A ≤ cap
    · obtain ⟨M, p₁, p₂, hCap, h2, h3, hL⟩ :=
        ih (fun hR => hNot (.step hA (.mulRight A i j hij) hR))
      exact ⟨M, .mulRight i j hij p₁, p₂, hCap, by dsimp [numAC2Steps]; omega,
        by dsimp [numAC3Steps]; omega, by dsimp [acPathLength]; omega⟩
    · exact ⟨A, .refl A, .mulRight i j hij rest, by omega,
        by simp [numAC2Steps], by simp [numAC3Steps], by simp [acPathLength]⟩
  | @conjGen A B i k sgn rest ih =>
    let g := signedGen k sgn
    by_cases hA : cycTotalLen A ≤ cap
    · obtain ⟨M, p₁, p₂, hCap, h2, h3, hL⟩ :=
        ih (fun hR => hNot (.step hA (.conjGen A i k sgn) hR))
      exact ⟨M, .conjGen i k sgn p₁, p₂, hCap, by dsimp [numAC2Steps]; omega,
        by dsimp [numAC3Steps]; omega, by dsimp [acPathLength]; omega⟩
    · exact ⟨A, .refl A, .conjGen i k sgn rest, by omega,
        by simp [numAC2Steps], by simp [numAC3Steps], by simp [acPathLength]⟩

/-! ### Section 2: Bidirectional Free-Group Word-Length Lucas Envelopes -/

private lemma toWord_inv_length {r : ℕ} (w : FreeGroup (Fin r)) :
    w⁻¹.toWord.length = w.toWord.length := by
  rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]

private lemma toWord_mul_length_le {r : ℕ} (u v : FreeGroup (Fin r)) :
    (u * v).toWord.length ≤ u.toWord.length + v.toWord.length := by
  rw [toWord_mul_length]; omega

private lemma toWord_signedGen_length {r : ℕ} (k : Fin r) (sgn : Bool) :
    (signedGen k sgn).toWord.length = 1 := by
  have hRed : FreeGroup.IsReduced [(k, sgn)] := isReduced_singleton (k, sgn)
  have hEq : signedGen k sgn = FreeGroup.mk [(k, sgn)] := by
    simpa using signedGen_eq_mk_singleton (k, sgn)
  rw [hEq, toWord_mk_of_isReduced hRed]; rfl

private lemma toWord_conj_signedGen_length_le {r : ℕ} (k : Fin r) (sgn : Bool)
    (w : FreeGroup (Fin r)) :
    (signedGen k sgn * w * (signedGen k sgn)⁻¹).toWord.length ≤ w.toWord.length + 2 := by
  calc
    (signedGen k sgn * w * (signedGen k sgn)⁻¹).toWord.length
      ≤ (signedGen k sgn * w).toWord.length + (signedGen k sgn)⁻¹.toWord.length :=
        toWord_mul_length_le _ _
    _ ≤ (signedGen k sgn).toWord.length + w.toWord.length + (signedGen k sgn).toWord.length := by
        rw [toWord_inv_length]
        exact Nat.add_le_add_right (toWord_mul_length_le _ _) _
    _ = w.toWord.length + 2 := by rw [toWord_signedGen_length]; omega

/-- Computable forward Lucas word-length envelope after `k` non-`AC1` steps from `(a, b)`. -/
def lucasEnv : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => a + b
  | k + 1, a, b =>
    max (max (lucasEnv k (a + b) b) (lucasEnv k a (a + b)))
        (max (lucasEnv k (a + 2) b) (lucasEnv k a (b + 2)))

lemma lucasEnv_mono : ∀ (k : ℕ) {a₁ a₂ b₁ b₂ : ℕ},
    a₁ ≤ a₂ → b₁ ≤ b₂ → lucasEnv k a₁ b₁ ≤ lucasEnv k a₂ b₂
  | 0, _, _, _, _, ha, hb => Nat.add_le_add ha hb
  | k + 1, _, _, _, _, ha, hb => by
    dsimp only [lucasEnv]
    exact max_le_max
      (max_le_max
        (lucasEnv_mono k (Nat.add_le_add ha hb) hb)
        (lucasEnv_mono k ha (Nat.add_le_add ha hb)))
      (max_le_max
        (lucasEnv_mono k (Nat.add_le_add_right ha 2) hb)
        (lucasEnv_mono k ha (Nat.add_le_add_right hb 2)))

/-- Forward word-length envelope: `rawTotalLen Q ≤ lucasEnv (numNonAC1Steps path) |P 0| |P 1|`. -/
theorem rawTotalLen_le_lucasEnv_forward {P Q : BalancedPresentation 2}
    (path : ACPath P Q) :
    rawTotalLen Q ≤ lucasEnv (numNonAC1Steps path) (P 0).toWord.length (P 1).toWord.length := by
  induction path with
  | refl A =>
    simp [rawTotalLen, Fin.sum_univ_two, numNonAC1Steps, numAC2Steps, numAC3Steps, lucasEnv]
  | @invert A B i rest ih =>
    have hEq : numNonAC1Steps (.invert i rest) = numNonAC1Steps rest := rfl
    rw [hEq]
    refine ih.trans ?_
    fin_cases i
    · simp only [Fin.zero_eta]
      have h1 : updateRelator A 0 (A 0)⁻¹ 1 = A 1 := updateRelator_other A _ (by decide)
      rw [updateRelator_same, toWord_inv_length, h1]
    · simp only [Fin.mk_one]
      have h0 : updateRelator A 1 (A 1)⁻¹ 0 = A 0 := updateRelator_other A _ (by decide)
      rw [h0, updateRelator_same, toWord_inv_length]
  | @mulRight A B i j hij rest ih =>
    have hStep : numNonAC1Steps (.mulRight i j hij rest) = numNonAC1Steps rest + 1 := by
      dsimp [numNonAC1Steps, numAC2Steps, numAC3Steps]; omega
    rw [hStep]
    refine ih.trans ?_
    dsimp only [lucasEnv]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one]
      have h1 : updateRelator A 0 (A 0 * A 1) 1 = A 1 := updateRelator_other A _ (by decide)
      rw [updateRelator_same, h1]
      exact (lucasEnv_mono _ (toWord_mul_length_le _ _) le_rfl).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · simp only [Fin.zero_eta, Fin.mk_one]
      have h0 : updateRelator A 1 (A 1 * A 0) 0 = A 0 := updateRelator_other A _ (by decide)
      rw [h0, updateRelator_same]
      have hLen : (A 1 * A 0).toWord.length ≤ (A 0).toWord.length + (A 1).toWord.length := by
        have h := toWord_mul_length_le (A 1) (A 0); omega
      exact (lucasEnv_mono _ le_rfl hLen).trans
        ((le_max_right _ _).trans (le_max_left _ _))
    · exact absurd rfl hij
  | @conjGen A B i k sgn rest ih =>
    have hStep : numNonAC1Steps (.conjGen i k sgn rest) = numNonAC1Steps rest + 1 := by
      dsimp [numNonAC1Steps, numAC2Steps, numAC3Steps]; omega
    rw [hStep]
    refine ih.trans ?_
    dsimp only [lucasEnv]
    fin_cases i
    · simp only [Fin.zero_eta]
      have h1 : updateRelator A 0 (signedGen k sgn * A 0 * (signedGen k sgn)⁻¹) 1 = A 1 :=
        updateRelator_other A _ (by decide)
      rw [updateRelator_same, h1]
      exact (lucasEnv_mono _ (toWord_conj_signedGen_length_le k sgn (A 0)) le_rfl).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [Fin.mk_one]
      have h0 : updateRelator A 1 (signedGen k sgn * A 1 * (signedGen k sgn)⁻¹) 0 = A 0 :=
        updateRelator_other A _ (by decide)
      rw [h0, updateRelator_same]
      exact (lucasEnv_mono _ le_rfl (toWord_conj_signedGen_length_le k sgn (A 1))).trans
        ((le_max_right _ _).trans (le_max_right _ _))

/-- Pareto-pruned insertion of `(u, v)` into a list of pairs (discarding pairs dominated entrywise). -/
def insertDomPair (p : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [p]
  | q :: tl =>
    if p.1 ≤ q.1 && p.2 ≤ q.2 then q :: tl
    else if q.1 ≤ p.1 && q.2 ≤ p.2 then insertDomPair p tl
    else q :: insertDomPair p tl

/-- Compact Pareto-pruned backward length envelope after `k` reverse non-`AC1` steps from `(a₀, b₀)`. -/
def backwardPairs : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, a₀, b₀ => [(a₀, b₀)]
  | k + 1, a₀, b₀ =>
    (backwardPairs k a₀ b₀).foldl (fun acc p =>
      insertDomPair (p.1 + p.2, p.2)
        (insertDomPair (p.1, p.1 + p.2)
          (insertDomPair (p.1 + 2, p.2)
            (insertDomPair (p.1, p.2 + 2) acc)))) []

/-- Maximum pair sum `u + v` across a list of candidate pairs. -/
def maxPairSum : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (u, v) :: tl => max (u + v) (maxPairSum tl)

private lemma exists_dom_insertDomPair (p : ℕ × ℕ) :
    ∀ (l : List (ℕ × ℕ)),
      (∃ r ∈ insertDomPair p l, p.1 ≤ r.1 ∧ p.2 ≤ r.2) ∧
      (∀ x ∈ l, ∃ r ∈ insertDomPair p l, x.1 ≤ r.1 ∧ x.2 ≤ r.2)
  | [] => ⟨⟨p, List.mem_singleton.mpr rfl, le_rfl, le_rfl⟩, fun _ hx => nomatch hx⟩
  | q :: tl => by
    dsimp only [insertDomPair]
    by_cases h1 : (p.1 ≤ q.1 && p.2 ≤ q.2) = true
    · simp only [h1, ↓reduceIte]
      have h1' : p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by simpa using h1
      exact ⟨⟨q, List.mem_cons_self .., h1'.1, h1'.2⟩, fun x hx => ⟨x, hx, le_rfl, le_rfl⟩⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      rcases exists_dom_insertDomPair p tl with ⟨⟨rp, hrp, hp1, hp2⟩, hTl⟩
      by_cases h2 : (q.1 ≤ p.1 && q.2 ≤ p.2) = true
      · simp only [h2, ↓reduceIte]
        have h2' : q.1 ≤ p.1 ∧ q.2 ≤ p.2 := by simpa using h2
        refine ⟨⟨rp, hrp, hp1, hp2⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxTl
        · exact ⟨rp, hrp, h2'.1.trans hp1, h2'.2.trans hp2⟩
        · exact hTl x hxTl
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨⟨rp, List.mem_cons_of_mem _ hrp, hp1, hp2⟩, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hxTl
        · exact ⟨x, List.mem_cons_self .., le_rfl, le_rfl⟩
        · obtain ⟨rx, hrx, hx1, hx2⟩ := hTl x hxTl
          exact ⟨rx, List.mem_cons_of_mem _ hrx, hx1, hx2⟩

private lemma exists_dom_backwardStep {p : ℕ × ℕ} {k a₀ b₀ : ℕ}
    (hp : p ∈ backwardPairs k a₀ b₀) (c : ℕ × ℕ)
    (hc : c = (p.1 + p.2, p.2) ∨ c = (p.1, p.1 + p.2) ∨ c = (p.1 + 2, p.2) ∨ c = (p.1, p.2 + 2)) :
    ∃ r ∈ backwardPairs (k + 1) a₀ b₀, c.1 ≤ r.1 ∧ c.2 ≤ r.2 := by
  dsimp only [backwardPairs]
  let stepFn := fun (acc : List (ℕ × ℕ)) (x : ℕ × ℕ) =>
    insertDomPair (x.1 + x.2, x.2)
      (insertDomPair (x.1, x.1 + x.2)
        (insertDomPair (x.1 + 2, x.2)
          (insertDomPair (x.1, x.2 + 2) acc)))
  have hStepPres : ∀ (acc : List (ℕ × ℕ)) (x y : ℕ × ℕ), y ∈ acc →
      ∃ r ∈ stepFn acc x, y.1 ≤ r.1 ∧ y.2 ≤ r.2 := by
    intro acc x y hy
    rcases (exists_dom_insertDomPair (x.1, x.2 + 2) acc).2 y hy with ⟨r1, hr1, h1a, h1b⟩
    rcases (exists_dom_insertDomPair (x.1 + 2, x.2) _).2 r1 hr1 with ⟨r2, hr2, h2a, h2b⟩
    rcases (exists_dom_insertDomPair (x.1, x.1 + x.2) _).2 r2 hr2 with ⟨r3, hr3, h3a, h3b⟩
    rcases (exists_dom_insertDomPair (x.1 + x.2, x.2) _).2 r3 hr3 with ⟨r4, hr4, h4a, h4b⟩
    exact ⟨r4, hr4, by omega, by omega⟩
  have hStepSelf : ∀ (acc : List (ℕ × ℕ)),
      ∃ r ∈ stepFn acc p, c.1 ≤ r.1 ∧ c.2 ≤ r.2 := by
    intro acc
    rcases hc with rfl | rfl | rfl | rfl
    · exact (exists_dom_insertDomPair (p.1 + p.2, p.2) _).1
    · rcases (exists_dom_insertDomPair (p.1, p.1 + p.2) _).1 with ⟨r1, hr1, h1a, h1b⟩
      rcases (exists_dom_insertDomPair (p.1 + p.2, p.2) _).2 r1 hr1 with ⟨r2, hr2, h2a, h2b⟩
      exact ⟨r2, hr2, by omega, by omega⟩
    · rcases (exists_dom_insertDomPair (p.1 + 2, p.2) _).1 with ⟨r1, hr1, h1a, h1b⟩
      rcases (exists_dom_insertDomPair (p.1, p.1 + p.2) _).2 r1 hr1 with ⟨r2, hr2, h2a, h2b⟩
      rcases (exists_dom_insertDomPair (p.1 + p.2, p.2) _).2 r2 hr2 with ⟨r3, hr3, h3a, h3b⟩
      exact ⟨r3, hr3, by omega, by omega⟩
    · rcases (exists_dom_insertDomPair (p.1, p.2 + 2) acc).1 with ⟨r1, hr1, h1a, h1b⟩
      rcases (exists_dom_insertDomPair (p.1 + 2, p.2) _).2 r1 hr1 with ⟨r2, hr2, h2a, h2b⟩
      rcases (exists_dom_insertDomPair (p.1, p.1 + p.2) _).2 r2 hr2 with ⟨r3, hr3, h3a, h3b⟩
      rcases (exists_dom_insertDomPair (p.1 + p.2, p.2) _).2 r3 hr3 with ⟨r4, hr4, h4a, h4b⟩
      exact ⟨r4, hr4, by omega, by omega⟩
  have hFold : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
      ((∃ y ∈ acc, c.1 ≤ y.1 ∧ c.2 ≤ y.2) ∨ p ∈ l) →
      ∃ r ∈ l.foldl stepFn acc, c.1 ≤ r.1 ∧ c.2 ≤ r.2 := by
    intro l
    induction l with
    | nil =>
      intro acc h
      rcases h with hAcc | hNil
      · exact hAcc
      · nomatch hNil
    | cons hd tl ih =>
      intro acc h
      dsimp only [List.foldl]
      refine ih (stepFn acc hd) ?_
      rcases h with ⟨y, hy, hy1, hy2⟩ | hMem
      · obtain ⟨r, hr, hr1, hr2⟩ := hStepPres acc hd y hy
        exact Or.inl ⟨r, hr, by omega, by omega⟩
      · rcases List.mem_cons.mp hMem with rfl | hTl
        · exact Or.inl (hStepSelf acc)
        · exact Or.inr hTl
  exact hFold (backwardPairs k a₀ b₀) [] (Or.inr hp)

private lemma le_maxPairSum_of_mem {u v : ℕ} :
    ∀ {l : List (ℕ × ℕ)}, (u, v) ∈ l → u + v ≤ maxPairSum l
  | [], h => nomatch h
  | (a, b) :: tl, h => by
    dsimp only [maxPairSum]
    rcases List.mem_cons.mp h with hEq | hTl
    · cases hEq; exact le_max_left _ _
    · exact (le_maxPairSum_of_mem hTl).trans (le_max_right _ _)

private lemma exists_backwardPair_of_acPath {P Q : BalancedPresentation 2}
    {aQ bQ : ℕ} (hQ0 : (Q 0).toWord.length ≤ aQ) (hQ1 : (Q 1).toWord.length ≤ bQ)
    (path : ACPath P Q) :
    ∃ p ∈ backwardPairs (numNonAC1Steps path) aQ bQ,
      (P 0).toWord.length ≤ p.1 ∧ (P 1).toWord.length ≤ p.2 := by
  induction path with
  | refl B =>
    exact ⟨(aQ, bQ), List.mem_singleton.mpr rfl, hQ0, hQ1⟩
  | @invert A B i rest ih =>
    obtain ⟨p, hpMem, hp0, hp1⟩ := ih hQ0 hQ1
    refine ⟨p, hpMem, ?_, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta] at hp0; rw [updateRelator_same, toWord_inv_length] at hp0; exact hp0
      · simp only [Fin.mk_one] at hp0
        have h0 : updateRelator A 1 (A 1)⁻¹ 0 = A 0 := updateRelator_other A _ (by decide)
        rw [h0] at hp0; exact hp0
    · fin_cases i
      · simp only [Fin.zero_eta] at hp1
        have h1 : updateRelator A 0 (A 0)⁻¹ 1 = A 1 := updateRelator_other A _ (by decide)
        rw [h1] at hp1; exact hp1
      · simp only [Fin.mk_one] at hp1; rw [updateRelator_same, toWord_inv_length] at hp1; exact hp1
  | @mulRight A B i j hij rest ih =>
    obtain ⟨p, hpMem, hp0, hp1⟩ := ih hQ0 hQ1
    have hStep : numNonAC1Steps (.mulRight i j hij rest) = numNonAC1Steps rest + 1 := by
      dsimp [numNonAC1Steps, numAC2Steps, numAC3Steps]; omega
    rw [hStep]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [Fin.zero_eta, Fin.mk_one] at hp0 hp1
      have h1 : updateRelator A 0 (A 0 * A 1) 1 = A 1 := updateRelator_other A _ (by decide)
      rw [updateRelator_same] at hp0; rw [h1] at hp1
      have hA0 : A 0 = (A 0 * A 1) * (A 1)⁻¹ := by group
      have hLen0 : (A 0).toWord.length ≤ p.1 + p.2 := by
        calc (A 0).toWord.length = ((A 0 * A 1) * (A 1)⁻¹).toWord.length := by rw [← hA0]
          _ ≤ (A 0 * A 1).toWord.length + (A 1)⁻¹.toWord.length := toWord_mul_length_le _ _
          _ = (A 0 * A 1).toWord.length + (A 1).toWord.length := by rw [toWord_inv_length]
          _ ≤ p.1 + p.2 := Nat.add_le_add hp0 hp1
      obtain ⟨r, hr, hr1, hr2⟩ := exists_dom_backwardStep hpMem (p.1 + p.2, p.2) (Or.inl rfl)
      exact ⟨r, hr, hLen0.trans hr1, hp1.trans hr2⟩
    · simp only [Fin.zero_eta, Fin.mk_one] at hp0 hp1
      have h0 : updateRelator A 1 (A 1 * A 0) 0 = A 0 := updateRelator_other A _ (by decide)
      rw [h0] at hp0; rw [updateRelator_same] at hp1
      have hA1 : A 1 = (A 1 * A 0) * (A 0)⁻¹ := by group
      have hLen1 : (A 1).toWord.length ≤ p.1 + p.2 := by
        calc (A 1).toWord.length = ((A 1 * A 0) * (A 0)⁻¹).toWord.length := by rw [← hA1]
          _ ≤ (A 1 * A 0).toWord.length + (A 0)⁻¹.toWord.length := toWord_mul_length_le _ _
          _ = (A 1 * A 0).toWord.length + (A 0).toWord.length := by rw [toWord_inv_length]
          _ ≤ p.2 + p.1 := Nat.add_le_add hp1 hp0
          _ = p.1 + p.2 := Nat.add_comm _ _
      obtain ⟨r, hr, hr1, hr2⟩ := exists_dom_backwardStep hpMem (p.1, p.1 + p.2) (Or.inr (Or.inl rfl))
      exact ⟨r, hr, hp0.trans hr1, hLen1.trans hr2⟩
    · exact absurd rfl hij
  | @conjGen A B i k sgn rest ih =>
    obtain ⟨p, hpMem, hp0, hp1⟩ := ih hQ0 hQ1
    have hStep : numNonAC1Steps (.conjGen i k sgn rest) = numNonAC1Steps rest + 1 := by
      dsimp [numNonAC1Steps, numAC2Steps, numAC3Steps]; omega
    rw [hStep]
    let g := signedGen k sgn
    fin_cases i
    · simp only [Fin.zero_eta] at hp0 hp1
      have h1 : updateRelator A 0 (g * A 0 * g⁻¹) 1 = A 1 := updateRelator_other A _ (by decide)
      rw [updateRelator_same] at hp0; rw [h1] at hp1
      have hA0 : A 0 = signedGen k (!sgn) * (g * A 0 * g⁻¹) * (signedGen k (!sgn))⁻¹ := by
        dsimp only [g]; rw [← signedGen_inv]; group
      have hLen0 : (A 0).toWord.length ≤ p.1 + 2 := by
        calc (A 0).toWord.length
            = (signedGen k (!sgn) * (g * A 0 * g⁻¹) * (signedGen k (!sgn))⁻¹).toWord.length := by
                rw [← hA0]
          _ ≤ (g * A 0 * g⁻¹).toWord.length + 2 := toWord_conj_signedGen_length_le _ _ _
          _ ≤ p.1 + 2 := Nat.add_le_add_right hp0 2
      obtain ⟨r, hr, hr1, hr2⟩ := exists_dom_backwardStep hpMem (p.1 + 2, p.2)
        (Or.inr (Or.inr (Or.inl rfl)))
      exact ⟨r, hr, hLen0.trans hr1, hp1.trans hr2⟩
    · simp only [Fin.mk_one] at hp0 hp1
      have h0 : updateRelator A 1 (g * A 1 * g⁻¹) 0 = A 0 := updateRelator_other A _ (by decide)
      rw [h0] at hp0; rw [updateRelator_same] at hp1
      have hA1 : A 1 = signedGen k (!sgn) * (g * A 1 * g⁻¹) * (signedGen k (!sgn))⁻¹ := by
        dsimp only [g]; rw [← signedGen_inv]; group
      have hLen1 : (A 1).toWord.length ≤ p.2 + 2 := by
        calc (A 1).toWord.length
            = (signedGen k (!sgn) * (g * A 1 * g⁻¹) * (signedGen k (!sgn))⁻¹).toWord.length := by
                rw [← hA1]
          _ ≤ (g * A 1 * g⁻¹).toWord.length + 2 := toWord_conj_signedGen_length_le _ _ _
          _ ≤ p.2 + 2 := Nat.add_le_add_right hp1 2
      obtain ⟨r, hr, hr1, hr2⟩ := exists_dom_backwardStep hpMem (p.1, p.2 + 2)
        (Or.inr (Or.inr (Or.inr rfl)))
      exact ⟨r, hr, hp0.trans hr1, hLen1.trans hr2⟩

/-- Backward word-length envelope under upper bounds `|Q 0| ≤ aQ`, `|Q 1| ≤ bQ`. -/
theorem rawTotalLen_le_maxBackwardTotal {P Q : BalancedPresentation 2}
    {aQ bQ : ℕ} (hQ0 : (Q 0).toWord.length ≤ aQ) (hQ1 : (Q 1).toWord.length ≤ bQ)
    (path : ACPath P Q) :
    rawTotalLen P ≤ maxPairSum (backwardPairs (numNonAC1Steps path) aQ bQ) := by
  obtain ⟨p, hpMem, hp0, hp1⟩ := exists_backwardPair_of_acPath hQ0 hQ1 path
  have hSum : rawTotalLen P ≤ p.1 + p.2 := by
    simp only [rawTotalLen, Fin.sum_univ_two]; omega
  exact hSum.trans (le_maxPairSum_of_mem hpMem)

/-! ### Section 3: Concrete Unconditional Step-Count Lower Bounds on `X2`, `AK(3)`, `14_1`, `14_2`, `X1` -/

private lemma totalReducedLen_eq_rawTotalLen (A : BalancedPresentation 2) :
    totalReducedLen A = rawTotalLen A := by
  simp [totalReducedLen, reducedWordLen, rawTotalLen, Fin.sum_univ_two]

lemma acEquivBoundedRaw_of_maxPathTotalLen_le {cap : ℕ} {P Q : BalancedPresentation 2}
    (path : ACPath P Q) (hLe : maxPathTotalLen path ≤ cap) :
    ACEquivBoundedRaw cap P Q := by
  induction path with
  | refl A =>
    dsimp only [maxPathTotalLen] at hLe
    rw [totalReducedLen_eq_rawTotalLen] at hLe
    exact .refl A hLe
  | @invert A _ i rest ih =>
    dsimp only [maxPathTotalLen] at hLe
    rw [totalReducedLen_eq_rawTotalLen] at hLe
    exact .step (le_of_max_le_left hLe) (.invert A i) (ih (le_of_max_le_right hLe))
  | @mulRight A _ i j hij rest ih =>
    dsimp only [maxPathTotalLen] at hLe
    rw [totalReducedLen_eq_rawTotalLen] at hLe
    exact .step (le_of_max_le_left hLe) (.mulRight A i j hij) (ih (le_of_max_le_right hLe))
  | @conjGen A _ i k sgn rest ih =>
    dsimp only [maxPathTotalLen] at hLe
    rw [totalReducedLen_eq_rawTotalLen] at hLe
    exact .step (le_of_max_le_left hLe) (.conjGen A i k sgn) (ih (le_of_max_le_right hLe))

/-- General master step-count extractor from a closed cyclic valley `¬ ACEquivBoundedCyclic cap P Q`. -/
theorem step_bounds_of_closed_valley
    {cap aP bP aQ bQ k₁ k₂ : ℕ} {P Q : BalancedPresentation 2}
    (hNot : ¬ ACEquivBoundedCyclic cap P Q)
    (hLP0 : (P 0).toWord.length ≤ aP) (hLP1 : (P 1).toWord.length ≤ bP)
    (hLQ0 : (Q 0).toWord.length ≤ aQ) (hLQ1 : (Q 1).toWord.length ≤ bQ)
    (hP_in : aP + bP ≤ cap) (hQ_in : aQ + bQ ≤ cap)
    (hFwd : ∀ s < k₁, lucasEnv s aP bP ≤ cap)
    (hBwd : ∀ s < k₂, maxPairSum (backwardPairs s aQ bQ) ≤ cap)
    (path : ACPath P Q) :
    k₁ + k₂ ≤ numNonAC1Steps path ∧
    k₁ + k₂ ≤ acPathLength path ∧
    2 ≤ numAC2Steps path ∧
    cap + 1 ≤ maxPathTotalLen path := by
  obtain ⟨M, p₁, p₂, hCycM, hAC2, _, _⟩ :=
    exists_valley_exit_split_of_not_acEquivBoundedCyclic path hNot
  have hRawM : cap + 1 ≤ rawTotalLen M := hCycM.trans (cycTotalLen_le_rawTotalLen M)
  have hk₁ : k₁ ≤ numNonAC1Steps p₁ := by
    by_contra hLt
    have hLe := (rawTotalLen_le_lucasEnv_forward p₁).trans
      (lucasEnv_mono _ hLP0 hLP1)
    have hCap := hLe.trans (hFwd _ (Nat.lt_of_not_le hLt))
    omega
  have hk₂ : k₂ ≤ numNonAC1Steps p₂ := by
    by_contra hLt
    have hLe := rawTotalLen_le_maxBackwardTotal hLQ0 hLQ1 p₂
    have hCap := hLe.trans (hBwd _ (Nat.lt_of_not_le hLt))
    omega
  have hAC2_1 : 1 ≤ numAC2Steps p₁ := by
    by_contra hz
    have h0 : numAC2Steps p₁ = 0 := by omega
    have hEq := cycTotalLen_eq_of_numAC2Steps_eq_zero p₁ h0
    have hPCyc : cycTotalLen P ≤ cap := by
      refine (cycTotalLen_le_rawTotalLen P).trans ?_
      simp only [rawTotalLen, Fin.sum_univ_two]; omega
    omega
  have hAC2_2 : 1 ≤ numAC2Steps p₂ := by
    by_contra hz
    have h0 : numAC2Steps p₂ = 0 := by omega
    have hEq := cycTotalLen_eq_of_numAC2Steps_eq_zero p₂ h0
    have hQCyc : cycTotalLen Q ≤ cap := by
      refine (cycTotalLen_le_rawTotalLen Q).trans ?_
      simp only [rawTotalLen, Fin.sum_univ_two]; omega
    omega
  have hPeak : cap + 1 ≤ maxPathTotalLen path := by
    by_contra hLt
    have hRaw := acEquivBoundedRaw_of_maxPathTotalLen_le (cap := cap) path (by omega)
    exact hNot (acEquivBoundedCyclic_of_acEquivBoundedRaw hRaw)
  have hNonAC1 : k₁ + k₂ ≤ numNonAC1Steps path := by
    unfold numNonAC1Steps at hk₁ hk₂ ⊢; omega
  have hTwoAC2 : 2 ≤ numAC2Steps path := by omega
  exact ⟨hNonAC1, hNonAC1.trans (numNonAC1Steps_le_acPathLength path), hTwoAC2, hPeak⟩

private lemma mk_map_ofLetTwo_eq_evalWord :
    ∀ (L : WordTwo), FreeGroup.mk (L.map ofLetTwo) = evalWord L
  | [] => rfl
  | (b, s) :: tl => by
    dsimp only [List.map, evalWord]
    rw [← mk_map_ofLetTwo_eq_evalWord tl, signedGen_eq_mk_singleton (genIdx b, s)]
    change FreeGroup.mk ([(genIdx b, s)] ++ tl.map ofLetTwo) = _
    rw [← FreeGroup.mul_mk]

private lemma toWord_len_le_of_evalWord {L : WordTwo} {w : FreeGroup (Fin 2)}
    (hEq : evalWord L = w) :
    w.toWord.length ≤ L.length := by
  rw [← hEq, ← mk_map_ofLetTwo_eq_evalWord L]
  simpa only [List.length_map] using toWord_mk_length_le (L.map ofLetTwo)

private lemma len_triv_0 : ((trivialPresentation 2) 0).toWord.length ≤ 1 := by
  change genX.toWord.length ≤ 1; rw [genX_toWord]; decide

private lemma len_triv_1 : ((trivialPresentation 2) 1).toWord.length ≤ 1 := by
  change genY.toWord.length ≤ 1; rw [genY_toWord]; decide

private lemma len_X2 :
    (length14CensusX2 0).toWord.length ≤ 7 ∧ (length14CensusX2 1).toWord.length ≤ 7 := by
  have h0 : evalWord [letX,letX,letX,letX,letY,letXi,letY] = length14CensusX2 0 := by
    change (genX * (genX * (genX * (genX * (genY * (genX⁻¹ * (genY * 1))))))) = _
    dsimp only [length14CensusX2, twistedBSTower, twistedBSRelator, Matrix.cons_val_zero]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    rw [h13, zpow_one]; simp [pow_succ, mul_assoc]
  have h1 : evalWord [letY,letY,letY,letX,letYi,letYi,letX] = length14CensusX2 1 := by
    change (genY * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genX * 1))))))) = _
    dsimp only [length14CensusX2, twistedBSTower, twistedBSRelatorY, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]; simp [pow_succ, mul_assoc]
  exact ⟨toWord_len_le_of_evalWord h0, toWord_len_le_of_evalWord h1⟩

private lemma len_X2_autSwap :
    ((applyAut autSwap length14CensusX2) 0).toWord.length ≤ 7 ∧
    ((applyAut autSwap length14CensusX2) 1).toWord.length ≤ 7 := by
  have h0 : evalWord [letY,letY,letY,letY,letX,letYi,letX] =
      (applyAut autSwap length14CensusX2) 0 := by
    change (genY * (genY * (genY * (genY * (genX * (genY⁻¹ * (genX * 1))))))) = _
    dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelator,
      Matrix.cons_val_zero]
    have h13 : (1 : ℤ) + 3 = 4 := rfl
    rw [h13, zpow_one]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]
  have h1 : evalWord [letX,letX,letX,letY,letXi,letXi,letY] =
      (applyAut autSwap length14CensusX2) 1 := by
    change (genX * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genY * 1))))))) = _
    dsimp only [applyAut, Function.comp_apply, length14CensusX2, twistedBSTower, twistedBSRelatorY,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    have h21 : (2 : ℤ) + 1 = 3 := rfl
    rw [h21]; simp [pow_succ, mul_assoc, autSwap_genX, autSwap_genY]
  exact ⟨toWord_len_le_of_evalWord h0, toWord_len_le_of_evalWord h1⟩

private lemma len_AK3 :
    ((akbulutKirby 3) 0).toWord.length ≤ 7 ∧ ((akbulutKirby 3) 1).toWord.length ≤ 6 := by
  have h0 : evalWord [letX,letX,letX,letYi,letYi,letYi,letYi] = (akbulutKirby 3) 0 := by
    change (genX * (genX * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
    dsimp only [akbulutKirby, Matrix.cons_val_zero]
    have h31 : (3 : ℤ) + 1 = 4 := rfl
    rw [h31]
    have hx : (genX : FreeGroup (Fin 2)) ^ (3 : ℤ) = genX ^ (3 : ℕ) := rfl
    have hy : (genY : FreeGroup (Fin 2)) ^ (4 : ℤ) = genY ^ (4 : ℕ) := rfl
    rw [hx, hy]; simp [pow_succ, mul_assoc]
  have h1 : evalWord [letX,letY,letX,letYi,letXi,letYi] = (akbulutKirby 3) 1 := by
    change (genX * (genY * (genX * (genY⁻¹ * (genX⁻¹ * (genY⁻¹ * 1)))))) = _
    dsimp only [akbulutKirby, Matrix.cons_val_one, Matrix.cons_val_zero]; group
  exact ⟨toWord_len_le_of_evalWord h0, toWord_len_le_of_evalWord h1⟩

private lemma len_P2_2 :
    ((millerSchuppP2 2) 0).toWord.length ≤ 7 ∧ ((millerSchuppP2 2) 1).toWord.length ≤ 7 := by
  have h0 : evalWord [letXi,letY,letY,letX,letYi,letYi,letYi] = (millerSchuppP2 2) 0 := by
    change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
    dsimp only [millerSchuppP2, millerSchupp, baumslagSolitarRelator, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]; simp [pow_succ, mul_assoc]
  have h1 : evalWord [letXi,letXi,letXi,letYi,letX,letX,letYi] = (millerSchuppP2 2) 1 := by
    change (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * (genY⁻¹ * (genX * (genX * (genY⁻¹ * 1))))))) = _
    dsimp only [millerSchuppP2, millerSchupp, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]
  exact ⟨toWord_len_le_of_evalWord h0, toWord_len_le_of_evalWord h1⟩

private lemma len_SBM_22 :
    ((solitarBurnsMacedonska 2 2) 0).toWord.length ≤ 7 ∧
    ((solitarBurnsMacedonska 2 2) 1).toWord.length ≤ 7 := by
  have h0 : evalWord [letXi,letY,letY,letX,letYi,letYi,letYi] =
      (solitarBurnsMacedonska 2 2) 0 := by
    change (genX⁻¹ * (genY * (genY * (genX * (genY⁻¹ * (genY⁻¹ * (genY⁻¹ * 1))))))) = _
    dsimp only [solitarBurnsMacedonska, baumslagSolitarRelator, Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]; simp [pow_succ, mul_assoc]
  have h1 : evalWord [letYi,letX,letX,letY,letXi,letXi,letXi] =
      (solitarBurnsMacedonska 2 2) 1 := by
    change (genY⁻¹ * (genX * (genX * (genY * (genX⁻¹ * (genX⁻¹ * (genX⁻¹ * 1))))))) = _
    dsimp only [solitarBurnsMacedonska, baumslagSolitarRelatorY, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have h23 : (2 : ℤ) + 1 = 3 := rfl
    rw [h23]; simp [pow_succ, mul_assoc]
  exact ⟨toWord_len_le_of_evalWord h0, toWord_len_le_of_evalWord h1⟩

private lemma len_X1 :
    (length14CensusX1 0).toWord.length ≤ 7 ∧ (length14CensusX1 1).toWord.length ≤ 7 := by
  have h0 : evalWord [letX,letX,letX,letX,letY,letY,letY] = length14CensusX1 0 := by
    change (genX * (genX * (genX * (genX * (genY * (genY * (genY * 1))))))) = _
    dsimp only [length14CensusX1, Matrix.cons_val_zero]; simp [pow_succ, mul_assoc]
  have h1 : evalWord [letX,letY,letX,letY,letY,letX,letYi] = length14CensusX1 1 := by
    change (genX * (genY * (genX * (genY * (genY * (genX * (genY⁻¹ * 1))))))) = _
    dsimp only [length14CensusX1, Matrix.cons_val_one, Matrix.cons_val_zero]
    simp [pow_succ, mul_assoc]
  exact ⟨toWord_len_le_of_evalWord h0, toWord_len_le_of_evalWord h1⟩

/-- **Unconditional Elementary Step-Count & Coupled `Peak × AC3` Lower Bounds on `X2 = T(1, 2; 3, 1)`**. -/
theorem unconditional_step_and_fox_bounds_length14CensusX2 :
    (∀ path : ACPath length14CensusX2 (trivialPresentation 2),
      7 ≤ numNonAC1Steps path ∧
      7 ≤ acPathLength path ∧
      2 ≤ numAC2Steps path ∧
      1 ≤ numAC3Steps path ∧
      23 ≤ maxPathTotalLen path ∧
      6 ≤ maxPassiveRelLen path * numAC3Steps path) ∧
    (∀ path : ACPath length14CensusX2 (applyAut autSwap length14CensusX2),
      4 ≤ numNonAC1Steps path ∧
      4 ≤ acPathLength path ∧
      2 ≤ numAC2Steps path ∧
      1 ≤ numAC3Steps path ∧
      23 ≤ maxPathTotalLen path ∧
      6 ≤ maxPassiveRelLen path * numAC3Steps path) := by
  have hValley := rankTwo_chiral_valley_vs_stabilized_collapse_length14CensusX2
  constructor
  · intro path
    have hB := step_bounds_of_closed_valley (k₁ := 2) (k₂ := 5)
      hValley.1 len_X2.1 len_X2.2 len_triv_0 len_triv_1 (by decide) (by decide)
      (fun s hs => by interval_cases s <;> decide)
      (fun s hs => by interval_cases s <;> decide) path
    let pCast := acPathCastRight (applyAut_one (trivialPresentation 2)).symm path
    have hFox := peak_mul_ac3Steps_ge_six_length14CensusX2 1 pCast
    rw [maxPassiveRelLen_acPathCastRight, numAC3Steps_acPathCastRight] at hFox
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hFox.2.2, hB.2.2.2, hFox.1⟩
  · intro path
    have hB := step_bounds_of_closed_valley (k₁ := 2) (k₂ := 2)
      hValley.2.2.1 len_X2.1 len_X2.2 len_X2_autSwap.1 len_X2_autSwap.2 (by decide) (by decide)
      (fun s hs => by interval_cases s <;> decide)
      (fun s hs => by interval_cases s <;> decide) path
    have hFox :=
      (full_four_coset_stabilized_nielsen_and_ac3_matrix_length14CensusX2).2.1.2 path
    exact ⟨hB.1, hB.2.1, hB.2.2.1, hFox.2.2, hB.2.2.2, hFox.2.1⟩

/-- **Unconditional Elementary Step-Count & Coupled `Peak × AC3` Lower Bounds on `AK(3)` (`13_1`)**. -/
theorem unconditional_step_and_fox_bounds_akbulutKirby_three
    (path : ACPath (akbulutKirby 3) (trivialPresentation 2)) :
    5 ≤ numNonAC1Steps path ∧
    5 ≤ acPathLength path ∧
    2 ≤ numAC2Steps path ∧
    1 ≤ numAC3Steps path ∧
    18 ≤ maxPathTotalLen path ∧
    3 ≤ maxPassiveRelLen path * numAC3Steps path := by
  have hB := step_bounds_of_closed_valley (k₁ := 1) (k₂ := 4)
    not_acEquivBoundedCyclic_17_akbulutKirby_three.1
    len_AK3.1 len_AK3.2 len_triv_0 len_triv_1 (by decide) (by decide)
    (fun s hs => by interval_cases s; decide)
    (fun s hs => by interval_cases s <;> decide) path
  let pCast := acPathCastRight (applyAut_one (trivialPresentation 2)).symm path
  have hFox := peak_mul_ac3Steps_ge_akbulutKirby_succ 2 1 pCast
  rw [maxPassiveRelLen_acPathCastRight, numAC3Steps_acPathCastRight] at hFox
  exact ⟨hB.1, hB.2.1, hB.2.2.1, hFox.2.2, hB.2.2.2, hFox.1⟩

/-- **Unconditional Elementary Step-Count Lower Bounds Across `14_1 = P₂(2)`, `14_2 = SBM(2, 2)`,
and `X1`**. -/
theorem unconditional_step_bounds_length14_frontier :
    (∀ path : ACPath (millerSchuppP2 2) (trivialPresentation 2),
      6 ≤ numNonAC1Steps path ∧ 6 ≤ acPathLength path ∧
      2 ≤ numAC2Steps path ∧ 21 ≤ maxPathTotalLen path) ∧
    (∀ path : ACPath (solitarBurnsMacedonska 2 2) (trivialPresentation 2),
      6 ≤ numNonAC1Steps path ∧ 6 ≤ acPathLength path ∧
      2 ≤ numAC2Steps path ∧ 21 ≤ maxPathTotalLen path) ∧
    (∀ path : ACPath length14CensusX1 (trivialPresentation 2),
      5 ≤ numNonAC1Steps path ∧ 5 ≤ acPathLength path ∧
      2 ≤ numAC2Steps path ∧ 18 ≤ maxPathTotalLen path) := by
  refine ⟨fun path => ?_, fun path => ?_, fun path => ?_⟩
  · exact step_bounds_of_closed_valley (k₁ := 1) (k₂ := 5)
      not_acEquivBoundedCyclic_20_millerSchuppP2_two.1
      len_P2_2.1 len_P2_2.2 len_triv_0 len_triv_1 (by decide) (by decide)
      (fun s hs => by interval_cases s; decide)
      (fun s hs => by interval_cases s <;> decide) path
  · exact step_bounds_of_closed_valley (k₁ := 1) (k₂ := 5)
      not_acEquivBoundedCyclic_20_solitarBurnsMacedonska_two_trivial
      len_SBM_22.1 len_SBM_22.2 len_triv_0 len_triv_1 (by decide) (by decide)
      (fun s hs => by interval_cases s; decide)
      (fun s hs => by interval_cases s <;> decide) path
  · exact step_bounds_of_closed_valley (k₁ := 1) (k₂ := 4)
      not_acEquivBoundedCyclic_17_length14CensusX1_trivial
      len_X1.1 len_X1.2 len_triv_0 len_triv_1 (by decide) (by decide)
      (fun s hs => by interval_cases s; decide)
      (fun s hs => by interval_cases s <;> decide) path

end TruthMines.AndrewsCurtisConjecture
