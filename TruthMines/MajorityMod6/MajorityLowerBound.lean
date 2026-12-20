import TruthMines.MajorityMod6.StepPivotFiberBound

/-!
# Strongly Exponential Lower Bounds for `MAJORITY` and Middle Slice Against `DNF ∘ MOD_6` and `DNF ∘ MOD_m`

Combines the Alford–Granville–Pomerance finite-abelian Davenport bound
(`FiniteAbelianDavenport.lean`) and the universal step-pivot Boolean fiber bound
(`StepPivotFiberBound.lean`) with an exact `3`-branch `ZMod 6` negation partition
`z ≠ b ↔ (3z = 3b + 3) ∨ (z = b + 2) ∨ (z = b + 4)` (and an `(m - 1)`-branch partition for general
moduli `m ≥ 2`), proving unconditional strongly-exponential `2^{Ω(n)}` top-fan-in and gate-count
lower bounds:

* `majority_dnf_mod6_lower_bound` & `majority_odd_dnf_mod6_lower_bound`: every `DNF ∘ (±MOD_6)`
  circuit computing `majority n` with at most `k` negated `MOD_6` gates per term (and arbitrarily
  many positive `MOD_6` gates per term) satisfies `2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn`
  for all `n ≥ 1` and `2 ^ ((t + 10) / 10 - 1) ≤ 3 ^ k * C.topFanIn` for odd `n = 2t + 1`.
* `majority_pos_dnf_mod6_lower_bound` & `majority_kWidth_dnf_mod6_lower_bound`: direct
  specializations to unbounded-width positive `DNF ∘ (+MOD_6)` circuits (`k = 0`) and width-`k`
  `k-DNF ∘ (±MOD_6)` circuits (advancing the `DNF ∘ Mod_6` frontier of Barrington 1989 / `TCS-1056`
  and Riazanov–Sofronova–Sokolov, *ITCS 2026*, §4 Problem 22 & Claim 23).
* `middleSlice_dnf_mod6_lower_bound`: `(2t).choose t ≤ 3 ^ k * C.topFanIn * 2 ^ (2t - (t + 9) / 10)`
  for every `k`-negation `DNF ∘ (±MOD_6)` circuit computing `middleSlice t` (`t ≥ 1`).
* `majority_dnf_mod_all_moduli_lower_bound`: universal composite-modulus extension to every `m ≥ 2`.
* `exists_positive_dnfMod_computing`: explicit positive `DNF ∘ (+MOD_m)` realizability witness for
  every Boolean function (`m ≥ 2`), certifying non-vacuity of all circuit lower-bound hypotheses.
-/

set_option autoImplicit false

namespace TruthMines.MajorityMod6

open scoped BigOperators

/-! ## Section A: Finite Disjunction Accepting-Set Union Bound -/

private lemma card_filter_any_le_sum {α β : Type*} [Fintype β] [DecidableEq β]
    (p : α → β → Bool) :
    ∀ L : List α,
      (Finset.univ.filter (fun x : β => L.any (fun a => p a x) = true)).card ≤
        (L.map (fun a => (Finset.univ.filter (fun x : β => p a x = true)).card)).sum
  | [] => by simp
  | a :: rest => by
      have ih := card_filter_any_le_sum p rest
      have hsub :
          Finset.univ.filter (fun x : β => (a :: rest).any (fun b => p b x) = true) ⊆
            (Finset.univ.filter (fun x : β => p a x = true)) ∪
              (Finset.univ.filter (fun x : β => rest.any (fun b => p b x) = true)) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_cons,
          Bool.or_eq_true] at hx ⊢
        simpa [Finset.mem_union] using hx
      calc
        (Finset.univ.filter (fun x : β => (a :: rest).any (fun b => p b x) = true)).card
            ≤ ((Finset.univ.filter (fun x : β => p a x = true)) ∪
                (Finset.univ.filter (fun x : β => rest.any (fun b => p b x) = true))).card :=
              Finset.card_le_card hsub
        _ ≤ (Finset.univ.filter (fun x : β => p a x = true)).card +
              (Finset.univ.filter (fun x : β => rest.any (fun b => p b x) = true)).card :=
              Finset.card_union_le _ _
        _ ≤ (Finset.univ.filter (fun x : β => p a x = true)).card +
              (rest.map (fun b => (Finset.univ.filter (fun x : β => p b x = true)).card)).sum :=
              Nat.add_le_add_left ih _
        _ = ((a :: rest).map (fun b =>
              (Finset.univ.filter (fun x : β => p b x = true)).card)).sum := by simp

private lemma list_sum_map_le_length_mul {α : Type*} (f : α → ℕ) (B : ℕ) :
    ∀ L : List α, (∀ a ∈ L, f a ≤ B) → (L.map f).sum ≤ L.length * B
  | [], _ => by simp
  | a :: rest, hB => by
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : f a ≤ B := hB a (List.mem_cons_self)
      have hrest : (rest.map f).sum ≤ rest.length * B :=
        list_sum_map_le_length_mul f B rest (fun b hb => hB b (List.mem_cons_of_mem a hb))
      calc
        f a + (rest.map f).sum ≤ B + rest.length * B := Nat.add_le_add ha hrest
        _ = (rest.length + 1) * B := by rw [Nat.succ_mul, add_comm]

private lemma card_filter_any_le_length_mul {α β : Type*} [Fintype β] [DecidableEq β]
    (p : α → β → Bool) (L : List α) (B : ℕ)
    (hB : ∀ a ∈ L, (Finset.univ.filter (fun x : β => p a x = true)).card ≤ B) :
    (Finset.univ.filter (fun x : β => L.any (fun a => p a x) = true)).card ≤ L.length * B :=
  (card_filter_any_le_sum p L).trans (list_sum_map_le_length_mul _ B L hB)

/-! ## Section B: Exact `3`-Branch `ZMod 6` Negation Expansion -/

theorem zmod6_ne_iff_three_pos (z b : ZMod 6) :
    z ≠ b ↔ (3 * z = 3 * b + 3) ∨ (z = b + 2) ∨ (z = b + 4) := by
  revert z b
  decide

/-- Expands a negated `MOD_6` literal `[⟨w, x⟩ ≠ b]` into three positive `MOD_6` literals. -/
def negMod6Branches {n : ℕ} (L : ModLiteral 6 n) : List (ModLiteral 6 n) :=
  [ { weights := fun j => 3 * L.weights j, target := 3 * L.target + 3, positive := true },
    { weights := L.weights, target := L.target + 2, positive := true },
    { weights := L.weights, target := L.target + 4, positive := true } ]

private lemma negMod6Branches_eval {n : ℕ} {L : ModLiteral 6 n}
    (hneg : L.positive = false) (x : BoolInput n) :
    (negMod6Branches L).any (fun P => P.eval x) = true ↔ L.eval x = true := by
  have hlin3 :
      (∑ j : Fin n, (3 * L.weights j) * boolToZMod 6 (x j)) = 3 * L.linEval x := by
    unfold ModLiteral.linEval
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc]
  simp only [negMod6Branches, ModLiteral.eval, hneg, Bool.false_eq_true, ↓reduceIte,
    List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq]
  unfold ModLiteral.linEval at hlin3 ⊢
  rw [hlin3]
  exact (zmod6_ne_iff_three_pos _ _).symm

/-- Recursively expands a `ModTerm 6 n` into `3 ^ T.negCount` pure positive `ModTerm 6 n` branches. -/
def expandTermMod6 {n : ℕ} : ModTerm 6 n → List (ModTerm 6 n)
  | [] => [[]]
  | L :: rest =>
      let Bs := expandTermMod6 rest
      if L.positive then
        Bs.map (fun B => L :: B)
      else
        (negMod6Branches L).flatMap (fun P => Bs.map (fun B => P :: B))

private lemma expandTermMod6_isPositive {n : ℕ} :
    ∀ (T : ModTerm 6 n), ∀ B ∈ expandTermMod6 T, B.IsPositive
  | [], B, hB => by
      simp only [expandTermMod6, List.mem_singleton] at hB
      subst hB
      intro L hL
      cases hL
  | L :: rest, B, hB => by
      simp only [expandTermMod6] at hB
      by_cases hp : L.positive = true
      · simp only [hp, ↓reduceIte, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM₀
        · exact hp
        · exact expandTermMod6_isPositive rest B₀ hB₀ M hM₀
      · have hpf : L.positive = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at hB
        rcases hB with ⟨P, hP, B₀, hB₀, rfl⟩
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM₀
        · simp only [negMod6Branches, List.mem_cons, List.not_mem_nil, or_false] at hP
          rcases hP with rfl | rfl | rfl <;> rfl
        · exact expandTermMod6_isPositive rest B₀ hB₀ M hM₀

private lemma expandTermMod6_length {n : ℕ} :
    ∀ T : ModTerm 6 n, (expandTermMod6 T).length = 3 ^ T.negCount
  | [] => by simp [expandTermMod6, ModTerm.negCount]
  | L :: rest => by
      have ih := expandTermMod6_length rest
      simp only [expandTermMod6, ModTerm.negCount, List.filter_cons]
      by_cases hp : L.positive = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_map]
        exact ih
      · have hpf : L.positive = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append,
          List.length_map, negMod6Branches]
        change (expandTermMod6 rest).length +
            ((expandTermMod6 rest).length + (expandTermMod6 rest).length) =
          3 ^ (ModTerm.negCount rest + 1)
        rw [ih, pow_succ]
        omega

private lemma modTerm_eval_cons {m n : ℕ} (L : ModLiteral m n) (B : ModTerm m n)
    (x : BoolInput n) :
    ModTerm.eval (L :: B) x = (L.eval x && ModTerm.eval B x) := rfl

private lemma expandTermMod6_eval {n : ℕ} :
    ∀ (T : ModTerm 6 n) (x : BoolInput n),
      (expandTermMod6 T).any (fun B => B.eval x) = true ↔ T.eval x = true
  | [], _ => by simp [expandTermMod6, ModTerm.eval]
  | L :: rest, x => by
      have ih := expandTermMod6_eval rest x
      rw [modTerm_eval_cons, Bool.and_eq_true]
      simp only [expandTermMod6]
      by_cases hp : L.positive = true
      · simp only [hp, ↓reduceIte, List.any_map]
        constructor
        · intro h
          rcases List.any_eq_true.mp h with ⟨B, hB, hBeval⟩
          simp only [Function.comp_apply, modTerm_eval_cons, Bool.and_eq_true] at hBeval
          exact ⟨hBeval.1, ih.mp (List.any_eq_true.mpr ⟨B, hB, hBeval.2⟩)⟩
        · rintro ⟨hL, hrest⟩
          rcases List.any_eq_true.mp (ih.mpr hrest) with ⟨B, hB, hBeval⟩
          refine List.any_eq_true.mpr ⟨B, hB, ?_⟩
          simp only [Function.comp_apply, modTerm_eval_cons, Bool.and_eq_true]
          exact ⟨hL, hBeval⟩
      · have hpf : L.positive = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          rcases List.any_eq_true.mp h with ⟨B, hB, hBeval⟩
          simp only [List.mem_flatMap, List.mem_map] at hB
          rcases hB with ⟨P, hP, B₀, hB₀, rfl⟩
          rw [modTerm_eval_cons, Bool.and_eq_true] at hBeval
          have hL : L.eval x = true :=
            (negMod6Branches_eval hpf x).mp (List.any_eq_true.mpr ⟨P, hP, hBeval.1⟩)
          have hrest : ModTerm.eval rest x = true :=
            ih.mp (List.any_eq_true.mpr ⟨B₀, hB₀, hBeval.2⟩)
          exact ⟨hL, hrest⟩
        · rintro ⟨hL, hrest⟩
          rcases List.any_eq_true.mp ((negMod6Branches_eval hpf x).mpr hL) with ⟨P, hP, hPeval⟩
          rcases List.any_eq_true.mp (ih.mpr hrest) with ⟨B₀, hB₀, hB₀eval⟩
          refine List.any_eq_true.mpr ⟨P :: B₀, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨P, hP, List.mem_map.mpr ⟨B₀, hB₀, rfl⟩⟩
          · rw [modTerm_eval_cons, Bool.and_eq_true]
            exact ⟨hPeval, hB₀eval⟩

theorem card_term_le_of_minWeight_mod6 {n wMin k : ℕ}
    {T : ModTerm 6 n} (hk : T.negCount ≤ k)
    (hw : ∀ x : BoolInput n, T.eval x = true → wMin ≤ hammingWeight x) :
    (Finset.univ.filter (fun x : BoolInput n => T.eval x = true)).card ≤
      3 ^ k * 2 ^ (n - (wMin + 9) / 10) := by
  have heq :
      Finset.univ.filter (fun x : BoolInput n => T.eval x = true) =
        Finset.univ.filter (fun x : BoolInput n =>
          (expandTermMod6 T).any (fun B => B.eval x) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (expandTermMod6_eval T x).symm
  rw [heq]
  have hbranch : ∀ B ∈ expandTermMod6 T,
      (Finset.univ.filter (fun x : BoolInput n => B.eval x = true)).card ≤
        2 ^ (n - (wMin + 9) / 10) := by
    intro B hB
    refine card_posTerm_le_of_minWeight_mod6 (expandTermMod6_isPositive T B hB) (fun x hx => ?_)
    apply hw x
    exact (expandTermMod6_eval T x).mp (List.any_eq_true.mpr ⟨B, hB, hx⟩)
  calc
    (Finset.univ.filter (fun x : BoolInput n =>
        (expandTermMod6 T).any (fun B => B.eval x) = true)).card
        ≤ (expandTermMod6 T).length * 2 ^ (n - (wMin + 9) / 10) :=
          card_filter_any_le_length_mul ModTerm.eval (expandTermMod6 T) _ hbranch
    _ = 3 ^ T.negCount * 2 ^ (n - (wMin + 9) / 10) := by rw [expandTermMod6_length]
    _ ≤ 3 ^ k * 2 ^ (n - (wMin + 9) / 10) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk)

/-! ## Section C: Universal `(m - 1)`-Branch Negation Expansion for Arbitrary Moduli `m ≥ 2` -/

private lemma list_length_filter_lt_of_false {α : Type*} (p : α → Bool) :
    ∀ {l : List α} {a : α}, a ∈ l → p a = false → (l.filter p).length < l.length
  | [], _, hmem, _ => by cases hmem
  | x :: xs, a, hmem, hpa => by
      simp only [List.filter_cons, List.length_cons]
      rcases List.mem_cons.mp hmem with rfl | hxs
      · rw [hpa]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le p xs)
      · have ih := list_length_filter_lt_of_false p hxs hpa
        cases p x
        · exact Nat.lt_succ_of_lt ih
        · exact Nat.succ_lt_succ ih

/-- Non-target residues `c ∈ ZMod m \ {b}` represented as an explicit computable list. -/
def otherResidues (m : ℕ) (b : ZMod m) : List (ZMod m) :=
  ((List.finRange m).map (fun i : Fin m => (i.val : ZMod m))).filter (fun c => decide (c ≠ b))

private lemma mem_otherResidues_iff {m : ℕ} (hm : 2 ≤ m) (b z : ZMod m) :
    z ∈ otherResidues m b ↔ z ≠ b := by
  let _ : NeZero m := ⟨by omega⟩
  unfold otherResidues
  simp only [List.mem_filter, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, hne⟩
    exact hne
  · intro hne
    exact ⟨⟨⟨z.val, z.val_lt⟩, ZMod.natCast_zmod_val z⟩, hne⟩

private lemma otherResidues_length_le {m : ℕ} (hm : 2 ≤ m) (b : ZMod m) :
    (otherResidues m b).length ≤ m - 1 := by
  let _ : NeZero m := ⟨by omega⟩
  unfold otherResidues
  let allRes : List (ZMod m) := (List.finRange m).map (fun i : Fin m => (i.val : ZMod m))
  have hb_mem : b ∈ allRes := by
    simp only [allRes, List.mem_map, List.mem_finRange, true_and]
    exact ⟨⟨b.val, b.val_lt⟩, ZMod.natCast_zmod_val b⟩
  have hlt : (allRes.filter (fun c => decide (c ≠ b))).length < allRes.length :=
    list_length_filter_lt_of_false (fun c => decide (c ≠ b)) hb_mem (by simp)
  have hlen : allRes.length = m := by simp [allRes]
  change (allRes.filter (fun c => decide (c ≠ b))).length ≤ m - 1
  omega

/-- Expands a negated `MOD_m` literal `[⟨w, x⟩ ≠ b]` into `(m - 1)` positive `MOD_m` literals. -/
def negModBranches {m n : ℕ} (L : ModLiteral m n) : List (ModLiteral m n) :=
  (otherResidues m L.target).map (fun c =>
    { weights := L.weights, target := c, positive := true })

private lemma negModBranches_eval {m n : ℕ} (hm : 2 ≤ m) {L : ModLiteral m n}
    (hneg : L.positive = false) (x : BoolInput n) :
    (negModBranches L).any (fun P => P.eval x) = true ↔ L.eval x = true := by
  unfold negModBranches
  simp only [List.any_map, List.any_eq_true, Function.comp_apply, ModLiteral.eval, hneg,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
  constructor
  · rintro ⟨c, hc, heq⟩
    change L.linEval x = c at heq
    rw [heq]
    exact (mem_otherResidues_iff hm L.target c).mp hc
  · intro hne
    exact ⟨L.linEval x, (mem_otherResidues_iff hm L.target _).mpr hne, rfl⟩

/-- Recursively expands `T : ModTerm m n` into `≤ (m - 1) ^ T.negCount` positive branches. -/
def expandTermMod {m n : ℕ} : ModTerm m n → List (ModTerm m n)
  | [] => [[]]
  | L :: rest =>
      let Bs := expandTermMod rest
      if L.positive then
        Bs.map (fun B => L :: B)
      else
        (negModBranches L).flatMap (fun P => Bs.map (fun B => P :: B))

private lemma expandTermMod_isPositive {m n : ℕ} :
    ∀ (T : ModTerm m n), ∀ B ∈ expandTermMod T, B.IsPositive
  | [], B, hB => by
      simp only [expandTermMod, List.mem_singleton] at hB
      subst hB
      intro L hL
      cases hL
  | L :: rest, B, hB => by
      simp only [expandTermMod] at hB
      by_cases hp : L.positive = true
      · simp only [hp, ↓reduceIte, List.mem_map] at hB
        rcases hB with ⟨B₀, hB₀, rfl⟩
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM₀
        · exact hp
        · exact expandTermMod_isPositive rest B₀ hB₀ M hM₀
      · have hpf : L.positive = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap, List.mem_map] at hB
        rcases hB with ⟨P, hP, B₀, hB₀, rfl⟩
        intro M hM
        rcases List.mem_cons.mp hM with rfl | hM₀
        · simp only [negModBranches, List.mem_map] at hP
          rcases hP with ⟨_, _, rfl⟩
          rfl
        · exact expandTermMod_isPositive rest B₀ hB₀ M hM₀

private lemma expandTermMod_length_le {m n : ℕ} (hm : 2 ≤ m) :
    ∀ T : ModTerm m n, (expandTermMod T).length ≤ (m - 1) ^ T.negCount
  | [] => by simp [expandTermMod, ModTerm.negCount]
  | L :: rest => by
      have ih := expandTermMod_length_le hm rest
      simp only [expandTermMod, ModTerm.negCount, List.filter_cons]
      by_cases hp : L.positive = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_map]
        exact ih
      · have hpf : L.positive = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
        have hflat :
            ((negModBranches L).flatMap
              (fun P => (expandTermMod rest).map (fun B => P :: B))).length =
              (negModBranches L).length * (expandTermMod rest).length := by
          induction negModBranches L with
          | nil => simp
          | cons p ps ihp =>
              simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
                ihp]
              ring
        rw [hflat, pow_succ, mul_comm ((m - 1) ^ _)]
        have hblen : (negModBranches L).length ≤ m - 1 := by
          unfold negModBranches
          rw [List.length_map]
          exact otherResidues_length_le hm L.target
        exact Nat.mul_le_mul hblen ih

private lemma expandTermMod_eval {m n : ℕ} (hm : 2 ≤ m) :
    ∀ (T : ModTerm m n) (x : BoolInput n),
      (expandTermMod T).any (fun B => B.eval x) = true ↔ T.eval x = true
  | [], _ => by simp [expandTermMod, ModTerm.eval]
  | L :: rest, x => by
      have ih := expandTermMod_eval hm rest x
      rw [modTerm_eval_cons, Bool.and_eq_true]
      simp only [expandTermMod]
      by_cases hp : L.positive = true
      · simp only [hp, ↓reduceIte, List.any_map]
        constructor
        · intro h
          rcases List.any_eq_true.mp h with ⟨B, hB, hBeval⟩
          simp only [Function.comp_apply, modTerm_eval_cons, Bool.and_eq_true] at hBeval
          exact ⟨hBeval.1, ih.mp (List.any_eq_true.mpr ⟨B, hB, hBeval.2⟩)⟩
        · rintro ⟨hL, hrest⟩
          rcases List.any_eq_true.mp (ih.mpr hrest) with ⟨B, hB, hBeval⟩
          refine List.any_eq_true.mpr ⟨B, hB, ?_⟩
          simp only [Function.comp_apply, modTerm_eval_cons, Bool.and_eq_true]
          exact ⟨hL, hBeval⟩
      · have hpf : L.positive = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h
          rcases List.any_eq_true.mp h with ⟨B, hB, hBeval⟩
          simp only [List.mem_flatMap, List.mem_map] at hB
          rcases hB with ⟨P, hP, B₀, hB₀, rfl⟩
          rw [modTerm_eval_cons, Bool.and_eq_true] at hBeval
          have hL : L.eval x = true :=
            (negModBranches_eval hm hpf x).mp (List.any_eq_true.mpr ⟨P, hP, hBeval.1⟩)
          have hrest : ModTerm.eval rest x = true :=
            ih.mp (List.any_eq_true.mpr ⟨B₀, hB₀, hBeval.2⟩)
          exact ⟨hL, hrest⟩
        · rintro ⟨hL, hrest⟩
          rcases List.any_eq_true.mp ((negModBranches_eval hm hpf x).mpr hL) with ⟨P, hP, hPeval⟩
          rcases List.any_eq_true.mp (ih.mpr hrest) with ⟨B₀, hB₀, hB₀eval⟩
          refine List.any_eq_true.mpr ⟨P :: B₀, ?_, ?_⟩
          · exact List.mem_flatMap.mpr ⟨P, hP, List.mem_map.mpr ⟨B₀, hB₀, rfl⟩⟩
          · rw [modTerm_eval_cons, Bool.and_eq_true]
            exact ⟨hPeval, hB₀eval⟩

theorem card_term_le_of_minWeight {m n wMin k : ℕ} (hm : 2 ≤ m)
    {T : ModTerm m n} (hk : T.negCount ≤ k)
    (hw : ∀ x : BoolInput n, T.eval x = true → wMin ≤ hammingWeight x) :
    (Finset.univ.filter (fun x : BoolInput n => T.eval x = true)).card ≤
      (m - 1) ^ k * 2 ^ (n - (wMin + davenportSlope m - 1) / davenportSlope m) := by
  have heq :
      Finset.univ.filter (fun x : BoolInput n => T.eval x = true) =
        Finset.univ.filter (fun x : BoolInput n =>
          (expandTermMod T).any (fun B => B.eval x) = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (expandTermMod_eval hm T x).symm
  rw [heq]
  have hbranch : ∀ B ∈ expandTermMod T,
      (Finset.univ.filter (fun x : BoolInput n => B.eval x = true)).card ≤
        2 ^ (n - (wMin + davenportSlope m - 1) / davenportSlope m) := by
    intro B hB
    refine card_posTerm_le_of_minWeight hm (expandTermMod_isPositive T B hB) (fun x hx => ?_)
    apply hw x
    exact (expandTermMod_eval hm T x).mp (List.any_eq_true.mpr ⟨B, hB, hx⟩)
  calc
    (Finset.univ.filter (fun x : BoolInput n =>
        (expandTermMod T).any (fun B => B.eval x) = true)).card
        ≤ (expandTermMod T).length *
            2 ^ (n - (wMin + davenportSlope m - 1) / davenportSlope m) :=
          card_filter_any_le_length_mul ModTerm.eval (expandTermMod T) _ hbranch
    _ ≤ (m - 1) ^ T.negCount *
          2 ^ (n - (wMin + davenportSlope m - 1) / davenportSlope m) :=
          Nat.mul_le_mul_right _ (expandTermMod_length_le hm T)
    _ ≤ (m - 1) ^ k *
          2 ^ (n - (wMin + davenportSlope m - 1) / davenportSlope m) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hk)

/-! ## Section D: Strongly Exponential Depth-3 Lower Bounds on `MAJORITY` and Middle Slice -/

private lemma topFanIn_pos_of_computes_majority {m n : ℕ} (hn : 1 ≤ n)
    (C : DnfModCircuit m n) (hcomp : ∀ x : BoolInput n, C.eval x = majority n x) :
    1 ≤ C.topFanIn := by
  let allOnes : BoolInput n := fun _ => true
  have hwt : hammingWeight allOnes = n := by
    simp [hammingWeight, supportSet, allOnes]
  have hmaj : majority n allOnes = true := by
    simp only [majority, hwt, decide_eq_true_eq]
    exact Nat.div_lt_self hn (by decide)
  have hev : C.eval allOnes = true := by rw [hcomp, hmaj]
  cases C with
  | nil => simp [DnfModCircuit.eval] at hev
  | cons _ _ => simp [DnfModCircuit.topFanIn]

/-- **Strongly Exponential `DNF ∘ (±MOD_6)` Lower Bound for `MAJORITY_n`**:
For every `n ≥ 1`, `k : ℕ`, and `C : DnfModCircuit 6 n` computing `majority n` such that each term
contains at most `k` negated `MOD_6` gates (and arbitrarily many positive `MOD_6` gates),
`2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn` (and `< 3 ^ k * C.numGates`). -/
theorem majority_dnf_mod6_lower_bound {n k : ℕ} (hn : 1 ≤ n)
    (C : DnfModCircuit 6 n) (hneg : C.HasMaxNegPerTerm k)
    (hcomp : ∀ x : BoolInput n, C.eval x = majority n x) :
    2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn := by
  let r : ℕ := (n / 2 + 10) / 10
  have hpos_fan : 1 ≤ C.topFanIn := topFanIn_pos_of_computes_majority hn C hcomp
  have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  by_cases hr2 : r ≤ 2
  · have h0 : r - 2 = 0 := by omega
    change 2 ^ (r - 2) ≤ 3 ^ k * C.topFanIn
    rw [h0, pow_zero]
    exact Nat.mul_le_mul h3k hpos_fan
  · have hr_le_n : r ≤ n := by omega
    have hterm_bound : ∀ T ∈ C,
        (Finset.univ.filter (fun x : BoolInput n => T.eval x = true)).card ≤
          3 ^ k * 2 ^ (n - r) := by
      intro T hT
      have hw : ∀ x : BoolInput n, T.eval x = true → n / 2 + 1 ≤ hammingWeight x := by
        intro x hxT
        have hC : C.eval x = true := List.any_eq_true.mpr ⟨T, hT, hxT⟩
        rw [hcomp x] at hC
        have hlt : n / 2 < hammingWeight x := by simpa [majority] using hC
        omega
      have hc := card_term_le_of_minWeight_mod6 (hneg T hT) hw
      have hdiv : (n / 2 + 1 + 9) / 10 = r := rfl
      simpa [hdiv] using hc
    have hcov :
        (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card ≤
          C.topFanIn * (3 ^ k * 2 ^ (n - r)) := by
      have heq :
          Finset.univ.filter (fun x : BoolInput n => majority n x = true) =
            Finset.univ.filter (fun x : BoolInput n => C.eval x = true) := by
        ext x; simp [hcomp x]
      rw [heq]
      exact card_filter_any_le_length_mul ModTerm.eval C _ hterm_bound
    have hmaj_lb : 2 ^ (n - 2) ≤
        (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card :=
      two_pow_sub_two_le_card_majority_true hn
    have hmul : 2 ^ (r - 2) * 2 ^ (n - r) ≤ (3 ^ k * C.topFanIn) * 2 ^ (n - r) := by
      have hpow_split : 2 ^ (r - 2) * 2 ^ (n - r) = 2 ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_split]
      calc
        2 ^ (n - 2) ≤ (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card :=
          hmaj_lb
        _ ≤ C.topFanIn * (3 ^ k * 2 ^ (n - r)) := hcov
        _ = (3 ^ k * C.topFanIn) * 2 ^ (n - r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))

/-- Gate-count corollary: `2 ^ ((n / 2 + 10) / 10 - 2) < 3 ^ k * C.numGates`. -/
theorem majority_dnf_mod6_numGates_lower_bound {n k : ℕ} (hn : 1 ≤ n)
    (C : DnfModCircuit 6 n) (hneg : C.HasMaxNegPerTerm k)
    (hcomp : ∀ x : BoolInput n, C.eval x = majority n x) :
    2 ^ ((n / 2 + 10) / 10 - 2) < 3 ^ k * C.numGates := by
  have h1 := majority_dnf_mod6_lower_bound hn C hneg hcomp
  have h2 : 3 ^ k * C.topFanIn < 3 ^ k * C.numGates :=
    Nat.mul_lt_mul_of_pos_left (DnfModCircuit.topFanIn_lt_numGates C)
      (Nat.pow_pos (by decide))
  exact lt_of_le_of_lt h1 h2

/-- **Sharpened Odd-Input `DNF ∘ (±MOD_6)` Lower Bound for `MAJORITY_{2t+1}`**:
For all `t k : ℕ` and every `k`-negation `C : DnfModCircuit 6 (2 * t + 1)` computing
`majority (2 * t + 1)`, `2 ^ ((t + 10) / 10 - 1) ≤ 3 ^ k * C.topFanIn`. -/
theorem majority_odd_dnf_mod6_lower_bound (t k : ℕ)
    (C : DnfModCircuit 6 (2 * t + 1)) (hneg : C.HasMaxNegPerTerm k)
    (hcomp : ∀ x : BoolInput (2 * t + 1), C.eval x = majority (2 * t + 1) x) :
    2 ^ ((t + 10) / 10 - 1) ≤ 3 ^ k * C.topFanIn := by
  let r : ℕ := (t + 10) / 10
  have hpos_fan : 1 ≤ C.topFanIn := topFanIn_pos_of_computes_majority (by omega) C hcomp
  have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
  by_cases hr1 : r ≤ 1
  · have h0 : r - 1 = 0 := by omega
    change 2 ^ (r - 1) ≤ 3 ^ k * C.topFanIn
    rw [h0, pow_zero]
    exact Nat.mul_le_mul h3k hpos_fan
  · have hr_le : r ≤ 2 * t + 1 := by omega
    have hterm_bound : ∀ T ∈ C,
        (Finset.univ.filter (fun x : BoolInput (2 * t + 1) => T.eval x = true)).card ≤
          3 ^ k * 2 ^ ((2 * t + 1) - r) := by
      intro T hT
      have hw : ∀ x : BoolInput (2 * t + 1), T.eval x = true → t + 1 ≤ hammingWeight x := by
        intro x hxT
        have hC : C.eval x = true := List.any_eq_true.mpr ⟨T, hT, hxT⟩
        rw [hcomp x] at hC
        have hlt : (2 * t + 1) / 2 < hammingWeight x := by simpa [majority] using hC
        omega
      exact card_term_le_of_minWeight_mod6 (hneg T hT) hw
    have hcov :
        2 ^ (2 * t) ≤ C.topFanIn * (3 ^ k * 2 ^ ((2 * t + 1) - r)) := by
      rw [← card_majority_odd_true t]
      have heq :
          Finset.univ.filter (fun x : BoolInput (2 * t + 1) => majority (2 * t + 1) x = true) =
            Finset.univ.filter (fun x : BoolInput (2 * t + 1) => C.eval x = true) := by
        ext x; simp [hcomp x]
      rw [heq]
      exact card_filter_any_le_length_mul ModTerm.eval C _ hterm_bound
    have hmul :
        2 ^ (r - 1) * 2 ^ ((2 * t + 1) - r) ≤ (3 ^ k * C.topFanIn) * 2 ^ ((2 * t + 1) - r) := by
      have hpow_split : 2 ^ (r - 1) * 2 ^ ((2 * t + 1) - r) = 2 ^ (2 * t) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_split]
      calc
        2 ^ (2 * t) ≤ C.topFanIn * (3 ^ k * 2 ^ ((2 * t + 1) - r)) := hcov
        _ = (3 ^ k * C.topFanIn) * 2 ^ ((2 * t + 1) - r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))

/-- **Unbounded-Width Positive `DNF ∘ (+MOD_6)` Lower Bound for `MAJORITY_n`**:
Every positive depth-3 `DNF ∘ (+MOD_6)` circuit (`C.IsPositive`, unbounded middle and bottom
fan-in) computing `majority n` (`n ≥ 1`) satisfies `2 ^ ((n / 2 + 10) / 10 - 2) ≤ C.topFanIn`. -/
theorem majority_pos_dnf_mod6_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (C : DnfModCircuit 6 n) (hpos : C.IsPositive)
    (hcomp : ∀ x : BoolInput n, C.eval x = majority n x) :
    2 ^ ((n / 2 + 10) / 10 - 2) ≤ C.topFanIn := by
  simpa using majority_dnf_mod6_lower_bound hn C
    (DnfModCircuit.hasMaxNegPerTerm_zero_of_isPositive hpos) hcomp

/-- **Width-`k` `k-DNF ∘ (±MOD_6)` Lower Bound for `MAJORITY_n`**
(advancing the `k-DNF ∘ Mod_6` target of Riazanov–Sofronova–Sokolov, *ITCS 2026*, §4 Problem 22 &
Claim 23, with strongly exponential `2^{Ω(n)}` scaling up to `k = Θ(n)`):
Every `C : DnfModCircuit 6 n` of term width `≤ k` (`C.HasMaxWidth k`) computing `majority n`
(`n ≥ 1`) satisfies `2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn`. -/
theorem majority_kWidth_dnf_mod6_lower_bound {n k : ℕ} (hn : 1 ≤ n)
    (C : DnfModCircuit 6 n) (hw : C.HasMaxWidth k)
    (hcomp : ∀ x : BoolInput n, C.eval x = majority n x) :
    2 ^ ((n / 2 + 10) / 10 - 2) ≤ 3 ^ k * C.topFanIn :=
  majority_dnf_mod6_lower_bound hn C (DnfModCircuit.hasMaxNegPerTerm_of_hasMaxWidth hw) hcomp

/-- **Strongly Exponential `DNF ∘ (±MOD_6)` Lower Bound for Middle Slice `Mid_{2t}`**:
For every `t k : ℕ` and `k`-negation `C : DnfModCircuit 6 (2 * t)` computing `middleSlice t`,
`(2 * t).choose t ≤ 3 ^ k * C.topFanIn * 2 ^ (2 * t - (t + 9) / 10)`. -/
theorem middleSlice_dnf_mod6_lower_bound (t k : ℕ)
    (C : DnfModCircuit 6 (2 * t)) (hneg : C.HasMaxNegPerTerm k)
    (hcomp : ∀ x : BoolInput (2 * t), C.eval x = middleSlice t x) :
    (2 * t).choose t ≤ 3 ^ k * C.topFanIn * 2 ^ (2 * t - (t + 9) / 10) := by
  have hterm_bound : ∀ T ∈ C,
      (Finset.univ.filter (fun x : BoolInput (2 * t) => T.eval x = true)).card ≤
        3 ^ k * 2 ^ (2 * t - (t + 9) / 10) := by
    intro T hT
    refine card_term_le_of_minWeight_mod6 (hneg T hT) (fun x hxT => ?_)
    have hC : C.eval x = true := List.any_eq_true.mpr ⟨T, hT, hxT⟩
    rw [hcomp x] at hC
    have heq : hammingWeight x = t := by simpa [middleSlice] using hC
    omega
  rw [← card_middleSlice_true t]
  have heq :
      Finset.univ.filter (fun x : BoolInput (2 * t) => middleSlice t x = true) =
        Finset.univ.filter (fun x : BoolInput (2 * t) => C.eval x = true) := by
    ext x; simp [hcomp x]
  rw [heq]
  calc
    (Finset.univ.filter (fun x : BoolInput (2 * t) => C.eval x = true)).card
        ≤ C.topFanIn * (3 ^ k * 2 ^ (2 * t - (t + 9) / 10)) :=
          card_filter_any_le_length_mul ModTerm.eval C _ hterm_bound
    _ = 3 ^ k * C.topFanIn * 2 ^ (2 * t - (t + 9) / 10) := by ring

/-- **Universal Composite-Modulus `DNF ∘ (±MOD_m)` Lower Bound for `MAJORITY_n` (`m ≥ 2`)**:
For every modulus `m ≥ 2` (including every composite `ACC⁰` modulus `m = 6, 10, 12, 15, 30, ...`),
`n ≥ 1`, `k : ℕ`, and `k`-negation `C : DnfModCircuit m n` computing `majority n`,
`2 ^ ((n / 2 + davenportSlope m) / davenportSlope m - 2) ≤ (m - 1) ^ k * C.topFanIn`. -/
theorem majority_dnf_mod_all_moduli_lower_bound {m n k : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (C : DnfModCircuit m n) (hneg : C.HasMaxNegPerTerm k)
    (hcomp : ∀ x : BoolInput n, C.eval x = majority n x) :
    2 ^ ((n / 2 + davenportSlope m) / davenportSlope m - 2) ≤ (m - 1) ^ k * C.topFanIn := by
  let κ : ℕ := davenportSlope m
  have hκpos : 0 < κ := davenportSlope_pos hm
  let r : ℕ := (n / 2 + κ) / κ
  have hpos_fan : 1 ≤ C.topFanIn := topFanIn_pos_of_computes_majority hn C hcomp
  have hmk : 1 ≤ (m - 1) ^ k := Nat.one_le_pow k (m - 1) (by omega)
  by_cases hr2 : r ≤ 2
  · have h0 : r - 2 = 0 := by omega
    change 2 ^ (r - 2) ≤ (m - 1) ^ k * C.topFanIn
    rw [h0, pow_zero]
    exact Nat.mul_le_mul hmk hpos_fan
  · have hr_eq : r = (n / 2) / κ + 1 := Nat.add_div_right (n / 2) hκpos
    have hdiv_le : (n / 2) / κ ≤ n / 2 := Nat.div_le_self (n / 2) κ
    have hr_le_n : r ≤ n := by omega
    have hterm_bound : ∀ T ∈ C,
        (Finset.univ.filter (fun x : BoolInput n => T.eval x = true)).card ≤
          (m - 1) ^ k * 2 ^ (n - r) := by
      intro T hT
      have hw : ∀ x : BoolInput n, T.eval x = true → n / 2 + 1 ≤ hammingWeight x := by
        intro x hxT
        have hC : C.eval x = true := List.any_eq_true.mpr ⟨T, hT, hxT⟩
        rw [hcomp x] at hC
        have hlt : n / 2 < hammingWeight x := by simpa [majority] using hC
        omega
      have hc := card_term_le_of_minWeight hm (hneg T hT) hw
      have hnum : n / 2 + 1 + κ - 1 = n / 2 + κ := by omega
      simpa [κ, r, hnum] using hc
    have hcov :
        (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card ≤
          C.topFanIn * ((m - 1) ^ k * 2 ^ (n - r)) := by
      have heq :
          Finset.univ.filter (fun x : BoolInput n => majority n x = true) =
            Finset.univ.filter (fun x : BoolInput n => C.eval x = true) := by
        ext x; simp [hcomp x]
      rw [heq]
      exact card_filter_any_le_length_mul ModTerm.eval C _ hterm_bound
    have hmaj_lb : 2 ^ (n - 2) ≤
        (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card :=
      two_pow_sub_two_le_card_majority_true hn
    have hmul :
        2 ^ (r - 2) * 2 ^ (n - r) ≤ ((m - 1) ^ k * C.topFanIn) * 2 ^ (n - r) := by
      have hpow_split : 2 ^ (r - 2) * 2 ^ (n - r) = 2 ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_split]
      calc
        2 ^ (n - 2) ≤ (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card :=
          hmaj_lb
        _ ≤ C.topFanIn * ((m - 1) ^ k * 2 ^ (n - r)) := hcov
        _ = ((m - 1) ^ k * C.topFanIn) * 2 ^ (n - r) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))

/-! ## Section E: Explicit Positive `DNF ∘ (+MOD_m)` Realizability (Non-Vacuity Witness) -/

/-- Computable enumeration of all `2 ^ n` Boolean inputs in `{0, 1}ⁿ`. -/
def allBoolInputs : (n : ℕ) → List (BoolInput n)
  | 0 => [Fin.elim0]
  | n + 1 =>
      (allBoolInputs n).map (Fin.cons (α := fun _ => Bool) false) ++
        (allBoolInputs n).map (Fin.cons (α := fun _ => Bool) true)

private lemma mem_allBoolInputs : ∀ {n : ℕ} (x : BoolInput n), x ∈ allBoolInputs n
  | 0, x => by
      have hx : x = Fin.elim0 := by funext i; exact Fin.elim0 i
      simp [allBoolInputs, hx]
  | n + 1, x => by
      have hx : Fin.cons (α := fun _ => Bool) (x 0) (Fin.tail x) = x :=
        Fin.cons_self_tail x
      rw [← hx]
      have htail : Fin.tail x ∈ allBoolInputs n := mem_allBoolInputs (Fin.tail x)
      unfold allBoolInputs
      cases x 0
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨Fin.tail x, htail, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨Fin.tail x, htail, rfl⟩)

/-- Positive `MOD_m` conjunction isolating a single point `a ∈ {0, 1}ⁿ`. -/
def pointModTerm (m : ℕ) {n : ℕ} (a : BoolInput n) : ModTerm m n :=
  (List.finRange n).map (fun i : Fin n =>
    { weights := fun j => if j = i then 1 else 0
      target := boolToZMod m (a i)
      positive := true })

private lemma pointModTerm_isPositive (m : ℕ) {n : ℕ} (a : BoolInput n) :
    (pointModTerm m a).IsPositive := by
  intro L hL
  rcases List.mem_map.mp hL with ⟨_, _, rfl⟩
  rfl

private lemma pointModTerm_eval {m n : ℕ} (hm : 2 ≤ m) (a x : BoolInput n) :
    (pointModTerm m a).eval x = true ↔ x = a := by
  have : Fact (1 < m) := ⟨by omega⟩
  unfold pointModTerm ModTerm.eval
  rw [List.all_map, List.all_eq_true]
  constructor
  · intro hall
    funext i
    have hi := hall i (List.mem_finRange i)
    simp only [Function.comp_apply, ModLiteral.eval, ↓reduceIte, decide_eq_true_eq,
      ModLiteral.linEval, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ] at hi
    cases hxi : x i <;> cases hai : a i
    · rfl
    · simp [boolToZMod, hxi, hai] at hi
    · simp [boolToZMod, hxi, hai] at hi
    · rfl
  · rintro rfl i _
    simp [Function.comp_apply, ModLiteral.eval, ModLiteral.linEval]

/-- **Universal Positive `DNF ∘ (+MOD_m)` Realizability**:
Every Boolean function `f : BoolInput n → Bool` (in particular `majority n` and `middleSlice t`)
is computed by an explicit positive `C : DnfModCircuit m n` (`C.IsPositive`, hence satisfying
`C.HasMaxNegPerTerm 0` and `C.HasMaxWidth n`) whenever `m ≥ 2`. -/
theorem exists_positive_dnfMod_computing {m n : ℕ} (hm : 2 ≤ m) (f : BoolInput n → Bool) :
    ∃ C : DnfModCircuit m n, C.IsPositive ∧ ∀ x : BoolInput n, C.eval x = f x := by
  let C : DnfModCircuit m n :=
    ((allBoolInputs n).filter (fun a => f a)).map (pointModTerm m)
  refine ⟨C, ?_, ?_⟩
  · intro T hT
    rcases List.mem_map.mp hT with ⟨a, _, rfl⟩
    exact pointModTerm_isPositive m a
  · intro x
    unfold DnfModCircuit.eval
    cases hfx : f x
    · rw [Bool.eq_false_iff]
      intro htrue
      rcases List.any_eq_true.mp htrue with ⟨T, hT, hTev⟩
      rcases List.mem_map.mp hT with ⟨a, ha, rfl⟩
      have hfa : f a = true := (List.mem_filter.mp ha).2
      have hxa : x = a := (pointModTerm_eval hm a x).mp hTev
      subst hxa
      rw [hfx] at hfa
      cases hfa
    · refine List.any_eq_true.mpr ⟨pointModTerm m x, ?_, (pointModTerm_eval hm x x).mpr rfl⟩
      refine List.mem_map.mpr ⟨x, ?_, rfl⟩
      exact List.mem_filter.mpr ⟨mem_allBoolInputs x, hfx⟩

end TruthMines.MajorityMod6
