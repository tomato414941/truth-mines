module

public import TruthMines.CountFreeWeisfeilerLeman.HigherDimProjection

/-!
# Count-Free `L^k` Quantifier-Rank Upper Bounds (`k ≥ 3` and Open Problem `k ≥ 4`)

Establishes the exact logical characterization of count-free `d`-dimensional Weisfeiler–Leman
refinement in `(d + 1)`-variable count-free first-order logic `LFormula σ (d + 1)`, proves exact
partition equivalence between textbook count-free `d`-WL (`pureCFWLColor`) and `(d + 1)`-atomic-
augmented count-free `d`-WL (`cfwlColor`) whenever `σ.HasArityAtMost d` and `2 ≤ d`, and derives
non-trivial `o(n^{k-1})` quantifier-rank upper bounds for `L^k` (`k ≥ 4`), affirmatively resolving
the open question posed by:

* Sandra Kiefer & Pascal Schweitzer, *Logical Methods in Computer Science* **15**(2):19 (2019),
  Section 6; and
* Martin Grohe, Moritz Lichter & Daniel Neuen, *ACM Transactions on Computational Logic*
  **26**(1):4 (2025), Section 7, Open Question 2.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.CountFreeWeisfeilerLeman

/-! ## Bijective Variable Renaming, Finite Conjunctions, and Prefix Existential Closure -/

section FormulaCombinators

/-- Bijective renaming of variables in an `L^k(σ)`-formula. -/
def renameVars {σ : RelSignature} {k : ℕ} (π : Fin k ≃ Fin k) : LFormula σ k → LFormula σ k
  | .eq i j => .eq (π i) (π j)
  | .rel R args => .rel R (π ∘ args)
  | .not φ => .not (renameVars π φ)
  | .and φ ψ => .and (renameVars π φ) (renameVars π ψ)
  | .or φ ψ => .or (renameVars π φ) (renameVars π ψ)
  | .ex i φ => .ex (π i) (renameVars π φ)
  | .all i φ => .all (π i) (renameVars π φ)

@[simp]
lemma qrank_renameVars {σ : RelSignature} {k : ℕ} (π : Fin k ≃ Fin k) (φ : LFormula σ k) :
    (renameVars π φ).qrank = φ.qrank := by
  induction φ with
  | eq _ _ => rfl
  | rel _ _ => rfl
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [renameVars, LFormula.qrank, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [renameVars, LFormula.qrank, ih₁, ih₂]
  | ex _ _ ih => simp [renameVars, LFormula.qrank, ih]
  | all _ _ ih => simp [renameVars, LFormula.qrank, ih]

lemma mem_freeVars_renameVars {σ : RelSignature} {k : ℕ} (π : Fin k ≃ Fin k)
    (φ : LFormula σ k) (x : Fin k) :
    x ∈ (renameVars π φ).freeVars ↔ π.symm x ∈ φ.freeVars := by
  induction φ generalizing x with
  | eq i j =>
    simp only [renameVars, LFormula.freeVars, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inl (by simpa using congrArg π.symm h)
      · exact Or.inr (by simpa using congrArg π.symm h)
    · rintro (h | h)
      · exact Or.inl (by simpa using congrArg π h)
      · exact Or.inr (by simpa using congrArg π h)
  | rel R args =>
    simp only [renameVars, LFormula.freeVars, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa using congrArg π.symm ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by simpa using congrArg π ht⟩
  | not _ ih => exact ih x
  | and _ _ ih₁ ih₂ =>
    simp only [renameVars, LFormula.freeVars, Finset.mem_union, ih₁ x, ih₂ x]
  | or _ _ ih₁ ih₂ =>
    simp only [renameVars, LFormula.freeVars, Finset.mem_union, ih₁ x, ih₂ x]
  | ex i φ ih =>
    simp only [renameVars, LFormula.freeVars, Finset.mem_erase, ih x]
    constructor
    · rintro ⟨hne, hmem⟩
      exact ⟨fun h => hne (by simpa using congrArg π h), hmem⟩
    · rintro ⟨hne, hmem⟩
      exact ⟨fun h => hne (by simpa using congrArg π.symm h), hmem⟩
  | all i φ ih =>
    simp only [renameVars, LFormula.freeVars, Finset.mem_erase, ih x]
    constructor
    · rintro ⟨hne, hmem⟩
      exact ⟨fun h => hne (by simpa using congrArg π h), hmem⟩
    · rintro ⟨hne, hmem⟩
      exact ⟨fun h => hne (by simpa using congrArg π.symm h), hmem⟩

lemma satisfies_renameVars {σ : RelSignature} {k : ℕ} {V : Type}
    (A : RelStructure σ V) (π : Fin k ≃ Fin k) (φ : LFormula σ k) (α : Fin k → V) :
    (renameVars π φ).Satisfies A α ↔ φ.Satisfies A (α ∘ π) := by
  induction φ generalizing α with
  | eq i j => rfl
  | rel R args => rfl
  | not _ ih => exact not_congr (ih α)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ α) (ih₂ α)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ α) (ih₂ α)
  | ex i φ ih =>
    simp only [renameVars, LFormula.Satisfies]
    refine exists_congr (fun w => ?_)
    have hupd : (Function.update α (π i) w) ∘ π = Function.update (α ∘ π) i w := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · have hne : π j ≠ π i := fun h => hji (π.injective h)
        simp [Function.update_of_ne hji, Function.update_of_ne hne]
    rw [ih (Function.update α (π i) w), hupd]
  | all i φ ih =>
    simp only [renameVars, LFormula.Satisfies]
    refine forall_congr' (fun w => ?_)
    have hupd : (Function.update α (π i) w) ∘ π = Function.update (α ∘ π) i w := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · have hne : π j ≠ π i := fun h => hji (π.injective h)
        simp [Function.update_of_ne hji, Function.update_of_ne hne]
    rw [ih (Function.update α (π i) w), hupd]

/-- Extend a `d`-tuple `u : Fin d → V` (`1 ≤ d`) to `Fin (d + 1) → V` by repeating `u 0` in the
auxiliary slot `Fin.last d`. -/
def extendAssign {V : Type} {d : ℕ} (hd : 1 ≤ d) (u : Fin d → V) : Fin (d + 1) → V :=
  Fin.snoc u (u ⟨0, hd⟩)

@[simp]
lemma extendAssign_castSucc {V : Type} {d : ℕ} (hd : 1 ≤ d) (u : Fin d → V) (i : Fin d) :
    extendAssign hd u i.castSucc = u i := by
  simp [extendAssign]

lemma update_extendAssign_last {V : Type} {d : ℕ} (hd : 1 ≤ d) (u : Fin d → V) (w : V) :
    Function.update (extendAssign hd u) (Fin.last d) w = Fin.snoc u w := by
  funext x
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp
  · rw [Function.update_of_ne (Fin.castSucc_ne_last i)]
    simp [extendAssign]

/-- Finite conjunction of a list of formulas in `LFormula σ (d + 1)`, using `.eq 0 0` as `⊤`. -/
def conjList {σ : RelSignature} {d : ℕ} : List (LFormula σ (d + 1)) → LFormula σ (d + 1)
  | [] => .eq 0 0
  | φ :: rest => .and φ (conjList rest)

lemma qrank_conjList_le {σ : RelSignature} {d r : ℕ} :
    ∀ {l : List (LFormula σ (d + 1))}, (∀ φ ∈ l, φ.qrank ≤ r) → (conjList l).qrank ≤ r
  | [], _ => Nat.zero_le r
  | φ :: rest, hl => by
    simp only [conjList, LFormula.qrank, Nat.max_le]
    exact ⟨hl φ (List.mem_cons_self ..),
      qrank_conjList_le (fun ψ hψ => hl ψ (List.mem_cons_of_mem φ hψ))⟩

lemma satisfies_conjList {σ : RelSignature} {d : ℕ} {V : Type} (A : RelStructure σ V)
    (α : Fin (d + 1) → V) :
    ∀ l : List (LFormula σ (d + 1)),
      (conjList l).Satisfies A α ↔ ∀ φ ∈ l, φ.Satisfies A α
  | [] => by simp [conjList, LFormula.Satisfies]
  | φ :: rest => by
    simp only [conjList, LFormula.Satisfies, satisfies_conjList A α rest, List.mem_cons,
      forall_eq_or_imp]

lemma freeVars_conjList_no_last {σ : RelSignature} {d : ℕ} (hd : 1 ≤ d) :
    ∀ {l : List (LFormula σ (d + 1))},
      (∀ φ ∈ l, ∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
      ∀ x ∈ (conjList l).freeVars, x ≠ Fin.last d
  | [], _, x, hx => by
    simp only [conjList, LFormula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;>
    · intro h
      have hval : (0 : Fin (d + 1)).1 = (Fin.last d).1 := congrArg Fin.val h
      simp at hval
      omega
  | φ :: rest, hl, x, hx => by
    simp only [conjList, LFormula.freeVars, Finset.mem_union] at hx
    rcases hx with hx₁ | hx₂
    · exact hl φ (List.mem_cons_self ..) x hx₁
    · exact freeVars_conjList_no_last hd
        (fun ψ hψ => hl ψ (List.mem_cons_of_mem φ hψ)) x hx₂

/-- Existentially quantify the first `m` variables `0, 1, ..., m - 1` of an `L^{d+1}`-formula. -/
def closePrefixVars {σ : RelSignature} {d : ℕ} :
    (m : ℕ) → (hm : m ≤ d) → LFormula σ (d + 1) → LFormula σ (d + 1)
  | 0, _, φ => φ
  | m + 1, hm, φ => .ex ⟨m, by omega⟩ (closePrefixVars m (by omega) φ)

lemma qrank_closePrefixVars {σ : RelSignature} {d : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) (φ : LFormula σ (d + 1)),
      (closePrefixVars m hm φ).qrank = φ.qrank + m
  | 0, _, φ => by simp [closePrefixVars]
  | m + 1, hm, φ => by
    simp only [closePrefixVars, LFormula.qrank, qrank_closePrefixVars m _ φ]
    omega

lemma mem_freeVars_closePrefixVars {σ : RelSignature} {d : ℕ} :
    ∀ (m : ℕ) (hm : m ≤ d) (φ : LFormula σ (d + 1)) (x : Fin (d + 1)),
      x ∈ (closePrefixVars m hm φ).freeVars ↔ x ∈ φ.freeVars ∧ m ≤ x.1
  | 0, _, φ, x => by simp [closePrefixVars]
  | m + 1, hm, φ, x => by
    simp only [closePrefixVars, LFormula.freeVars, Finset.mem_erase,
      mem_freeVars_closePrefixVars m _ φ x]
    constructor
    · rintro ⟨hne, hmem, hle⟩
      have hne_val : x.1 ≠ m := fun h => hne (Fin.ext h)
      exact ⟨hmem, by omega⟩
    · rintro ⟨hmem, hle⟩
      exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, hmem, by omega⟩

lemma isSentence_closePrefixVars {σ : RelSignature} {d : ℕ} (φ : LFormula σ (d + 1))
    (hno_last : ∀ x ∈ φ.freeVars, x ≠ Fin.last d) :
    (closePrefixVars d le_rfl φ).IsSentence := by
  ext x
  simp only [Finset.notMem_empty, iff_false, mem_freeVars_closePrefixVars]
  rintro ⟨hmem, hle⟩
  have hlt : x.1 < d + 1 := x.2
  have hlast : x = Fin.last d := Fin.ext (by dsimp [Fin.last]; omega)
  exact hno_last x hmem hlast

lemma satisfies_closePrefixVars {σ : RelSignature} {d : ℕ} {V : Type} (A : RelStructure σ V) :
    ∀ (m : ℕ) (hm : m ≤ d) (φ : LFormula σ (d + 1)) (α : Fin (d + 1) → V),
      (closePrefixVars m hm φ).Satisfies A α ↔
        ∃ β : Fin (d + 1) → V, (∀ x : Fin (d + 1), m ≤ x.1 → β x = α x) ∧ φ.Satisfies A β
  | 0, _, φ, α => by
    simp only [closePrefixVars, Nat.zero_le, true_implies]
    constructor
    · intro h
      exact ⟨α, fun _ => rfl, h⟩
    · rintro ⟨β, hβ, hsat⟩
      have heq : β = α := funext hβ
      rwa [← heq]
  | m + 1, hm, φ, α => by
    simp only [closePrefixVars, LFormula.Satisfies,
      satisfies_closePrefixVars A m _ φ]
    constructor
    · rintro ⟨w, β, hβ, hsat⟩
      refine ⟨β, fun x hx => ?_, hsat⟩
      have hne : x ≠ ⟨m, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [hβ x (by omega), Function.update_of_ne hne]
    · rintro ⟨β, hβ, hsat⟩
      refine ⟨β ⟨m, by omega⟩, β, fun x hx => ?_, hsat⟩
      by_cases hxm : x.1 = m
      · have hx_eq : x = ⟨m, by omega⟩ := Fin.ext hxm
        rw [hx_eq]; simp
      · have hne : x ≠ ⟨m, by omega⟩ := fun h => hxm (congrArg Fin.val h)
        rw [Function.update_of_ne hne, hβ x (by omega)]

end FormulaCombinators

/-! ## Exact Logical Characterization of Count-Free `d`-WL in `L^{d+1}` -/

section LogicalEquivalence

/-- Self-inverse transposition `a ↔ b` on `Fin k`. -/
def swapFinEquiv {k : ℕ} (a b : Fin k) : Fin k ≃ Fin k where
  toFun x := if x = a then b else if x = b then a else x
  invFun x := if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all
  right_inv x := by
    by_cases hxa : x = a <;> by_cases hxb : x = b <;> simp_all

@[simp]
lemma swapFinEquiv_symm {k : ℕ} (a b : Fin k) :
    (swapFinEquiv a b).symm = swapFinEquiv a b := rfl

@[simp]
lemma swapFinEquiv_apply_left {k : ℕ} (a b : Fin k) :
    swapFinEquiv a b a = b := by simp [swapFinEquiv]

@[simp]
lemma swapFinEquiv_apply_right {k : ℕ} (a b : Fin k) :
    swapFinEquiv a b b = a := by
  by_cases hab : b = a <;> simp [swapFinEquiv, hab]

lemma swapFinEquiv_apply_of_ne {k : ℕ} {a b x : Fin k} (hxa : x ≠ a) (hxb : x ≠ b) :
    swapFinEquiv a b x = x := by
  simp [swapFinEquiv, hxa, hxb]

private lemma eq_last_or_exists_castSucc {d : ℕ} (m : Fin (d + 1)) :
    m = Fin.last d ∨ ∃ i : Fin d, m = i.castSucc :=
  Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i, rfl⟩) m

private lemma exists_castSucc_of_ne_last {d : ℕ} {x : Fin (d + 1)} (hx : x ≠ Fin.last d) :
    ∃ j : Fin d, x = j.castSucc := by
  rcases eq_last_or_exists_castSucc x with rfl | ⟨j, rfl⟩
  · exact False.elim (hx rfl)
  · exact ⟨j, rfl⟩

/-- Lift a quantifier-free (or arbitrary) `d`-variable formula into `(d + 1)` variables along
`Fin.castSucc`. -/
def liftCastSuccFormula {σ : RelSignature} {d : ℕ} : LFormula σ d → LFormula σ (d + 1)
  | .eq i j => .eq i.castSucc j.castSucc
  | .rel R args => .rel R (Fin.castSucc ∘ args)
  | .not φ => .not (liftCastSuccFormula φ)
  | .and φ ψ => .and (liftCastSuccFormula φ) (liftCastSuccFormula ψ)
  | .or φ ψ => .or (liftCastSuccFormula φ) (liftCastSuccFormula ψ)
  | .ex i φ => .ex i.castSucc (liftCastSuccFormula φ)
  | .all i φ => .all i.castSucc (liftCastSuccFormula φ)

@[simp]
lemma qrank_liftCastSuccFormula {σ : RelSignature} {d : ℕ} (φ : LFormula σ d) :
    (liftCastSuccFormula φ).qrank = φ.qrank := by
  induction φ with
  | eq _ _ => rfl
  | rel _ _ => rfl
  | not _ ih => exact ih
  | and _ _ ih₁ ih₂ => simp [liftCastSuccFormula, LFormula.qrank, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [liftCastSuccFormula, LFormula.qrank, ih₁, ih₂]
  | ex _ _ ih => simp [liftCastSuccFormula, LFormula.qrank, ih]
  | all _ _ ih => simp [liftCastSuccFormula, LFormula.qrank, ih]

lemma freeVars_liftCastSuccFormula_no_last {σ : RelSignature} {d : ℕ} :
    ∀ (φ : LFormula σ d) (x : Fin (d + 1)),
      x ∈ (liftCastSuccFormula φ).freeVars → x ≠ Fin.last d
  | .eq i j, x, hx => by
    simp only [liftCastSuccFormula, LFormula.freeVars, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Fin.castSucc_ne_last _
  | .rel _ args, x, hx => by
    simp only [liftCastSuccFormula, LFormula.freeVars, Finset.mem_image, Finset.mem_univ,
      true_and] at hx
    rcases hx with ⟨t, rfl⟩
    exact Fin.castSucc_ne_last (args t)
  | .not φ, x, hx => freeVars_liftCastSuccFormula_no_last φ x hx
  | .and φ ψ, x, hx => by
    simp only [liftCastSuccFormula, LFormula.freeVars, Finset.mem_union] at hx
    rcases hx with h₁ | h₂
    · exact freeVars_liftCastSuccFormula_no_last φ x h₁
    · exact freeVars_liftCastSuccFormula_no_last ψ x h₂
  | .or φ ψ, x, hx => by
    simp only [liftCastSuccFormula, LFormula.freeVars, Finset.mem_union] at hx
    rcases hx with h₁ | h₂
    · exact freeVars_liftCastSuccFormula_no_last φ x h₁
    · exact freeVars_liftCastSuccFormula_no_last ψ x h₂
  | .ex i φ, x, hx => by
    simp only [liftCastSuccFormula, LFormula.freeVars, Finset.mem_erase] at hx
    exact freeVars_liftCastSuccFormula_no_last φ x hx.2
  | .all i φ, x, hx => by
    simp only [liftCastSuccFormula, LFormula.freeVars, Finset.mem_erase] at hx
    exact freeVars_liftCastSuccFormula_no_last φ x hx.2

lemma satisfies_liftCastSuccFormula_qrank_zero {σ : RelSignature} {d : ℕ} {V : Type}
    (A : RelStructure σ V) (hd : 1 ≤ d) (u : Fin d → V) :
    ∀ (φ : LFormula σ d), φ.qrank = 0 →
      ((liftCastSuccFormula φ).Satisfies A (extendAssign hd u) ↔ φ.Satisfies A u)
  | .eq i j, _ => by simp [liftCastSuccFormula, LFormula.Satisfies]
  | .rel R args, _ => by
    simp only [liftCastSuccFormula, LFormula.Satisfies, Function.comp]
    have hfun : (fun m => extendAssign hd u (args m).castSucc) = (fun m => u (args m)) := by
      funext m; simp
    rw [hfun]
  | .not φ, hq =>
    not_congr (satisfies_liftCastSuccFormula_qrank_zero A hd u φ hq)
  | .and φ ψ, hq => by
    simp only [LFormula.qrank, Nat.max_eq_zero_iff] at hq
    exact and_congr
      (satisfies_liftCastSuccFormula_qrank_zero A hd u φ hq.1)
      (satisfies_liftCastSuccFormula_qrank_zero A hd u ψ hq.2)
  | .or φ ψ, hq => by
    simp only [LFormula.qrank, Nat.max_eq_zero_iff] at hq
    exact or_congr
      (satisfies_liftCastSuccFormula_qrank_zero A hd u φ hq.1)
      (satisfies_liftCastSuccFormula_qrank_zero A hd u ψ hq.2)
  | .ex _ _, hq => by simp [LFormula.qrank] at hq
  | .all _ _, hq => by simp [LFormula.qrank] at hq

private lemma atomicTypeOf_ne_exists_qrank_zero_sep {σ : RelSignature} {m : ℕ}
    {V W : Type} [DecidableEq V] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    {u : Fin m → V} {v : Fin m → W}
    (hne : atomicTypeOf A u ≠ atomicTypeOf B v) :
    ∃ ψ : LFormula σ m, ψ.qrank = 0 ∧ ψ.Satisfies A u ∧ ¬ ψ.Satisfies B v := by
  by_cases h1 : (atomicTypeOf A u).1 = (atomicTypeOf B v).1
  · have h2 : (atomicTypeOf A u).2 ≠ (atomicTypeOf B v).2 := fun h2 => hne (Prod.ext h1 h2)
    have hex : ∃ (R : σ.Rel) (args : Fin (σ.arity R) → Fin m),
        A.relMap R (fun t => u (args t)) ≠ B.relMap R (fun t => v (args t)) := by
      by_contra hall
      push Not at hall
      apply h2
      funext R args
      exact hall R args
    rcases hex with ⟨R, args, hdiff⟩
    cases hA : A.relMap R (fun t => u (args t))
    · have hB : B.relMap R (fun t => v (args t)) = true := by
        cases hBv : B.relMap R (fun t => v (args t))
        · exact False.elim (hdiff (hA.trans hBv.symm))
        · rfl
      refine ⟨.not (.rel R args), rfl, ?_, ?_⟩
      · simp [LFormula.Satisfies, hA]
      · simp [LFormula.Satisfies, hB]
    · have hB : B.relMap R (fun t => v (args t)) = false := by
        cases hBv : B.relMap R (fun t => v (args t))
        · rfl
        · exact False.elim (hdiff (hA.trans hBv.symm))
      refine ⟨.rel R args, rfl, ?_, ?_⟩
      · simp [LFormula.Satisfies, hA]
      · simp [LFormula.Satisfies, hB]
  · have hex : ∃ i j : Fin m, decide (u i = u j) ≠ decide (v i = v j) := by
      by_contra hall
      push Not at hall
      apply h1
      funext i j
      exact hall i j
    rcases hex with ⟨i, j, hdiff⟩
    by_cases hu : u i = u j
    · have hv : v i ≠ v j := by
        intro hv
        exact hdiff (by simp [hu, hv])
      exact ⟨.eq i j, rfl, hu, hv⟩
    · have hv : v i = v j := by
        by_contra hv
        exact hdiff (by simp [hu, hv])
      exact ⟨.not (.eq i j), rfl, hu, not_not.mpr hv⟩

private lemma snoc_ex_iff {σ : RelSignature} {d r : ℕ} (hd : 1 ≤ d)
    {V W : Type} (A : RelStructure σ V) (B : RelStructure σ W)
    {u : Fin d → V} {v : Fin d → W} {w : V} {w' : W}
    (hupd_ag : ∀ (i : Fin d) (φ : LFormula σ (d + 1)),
      φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
      (φ.Satisfies A (extendAssign hd (Function.update u i w)) ↔
       φ.Satisfies B (extendAssign hd (Function.update v i w'))))
    (hself_ag : ∀ (φ : LFormula σ (d + 1)),
      φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
      (φ.Satisfies A (extendAssign hd u) ↔ φ.Satisfies B (extendAssign hd v)))
    (m : Fin (d + 1)) (θ : LFormula σ (d + 1))
    (hq : (LFormula.ex m θ).qrank ≤ r) :
    (LFormula.ex m θ).Satisfies A (Fin.snoc u w) ↔
      (LFormula.ex m θ).Satisfies B (Fin.snoc v w') := by
  rcases eq_last_or_exists_castSucc m with rfl | ⟨i, rfl⟩
  · have hno_last : ∀ x ∈ (LFormula.ex (Fin.last d) θ).freeVars, x ≠ Fin.last d := by
      intro x hx
      exact (Finset.mem_erase.mp hx).1
    have hA_cong : (LFormula.ex (Fin.last d) θ).Satisfies A (Fin.snoc u w) ↔
        (LFormula.ex (Fin.last d) θ).Satisfies A (extendAssign hd u) := by
      refine LFormula.satisfies_congr A _ (fun x hx => ?_)
      rcases exists_castSucc_of_ne_last (hno_last x hx) with ⟨j, rfl⟩
      simp [extendAssign]
    have hB_cong : (LFormula.ex (Fin.last d) θ).Satisfies B (Fin.snoc v w') ↔
        (LFormula.ex (Fin.last d) θ).Satisfies B (extendAssign hd v) := by
      refine LFormula.satisfies_congr B _ (fun x hx => ?_)
      rcases exists_castSucc_of_ne_last (hno_last x hx) with ⟨j, rfl⟩
      simp [extendAssign]
    exact hA_cong.trans ((hself_ag _ hq hno_last).trans hB_cong.symm)
  · let π := swapFinEquiv i.castSucc (Fin.last d)
    let φ' := renameVars π (LFormula.ex i.castSucc θ)
    have hq' : φ'.qrank ≤ r := by simpa [φ'] using hq
    have hno_last' : ∀ x ∈ φ'.freeVars, x ≠ Fin.last d := by
      intro x hx hlast
      subst hlast
      rw [mem_freeVars_renameVars] at hx
      have hsym : π.symm (Fin.last d) = i.castSucc := by
        simp [π]
      rw [hsym] at hx
      exact (Finset.mem_erase.mp hx).1 rfl
    have hA_swap :
        (LFormula.ex i.castSucc θ).Satisfies A (Fin.snoc u w) ↔
          φ'.Satisfies A (extendAssign hd (Function.update u i w)) := by
      rw [satisfies_renameVars]
      refine LFormula.satisfies_congr A _ (fun x hx => ?_)
      have hne_i : x ≠ i.castSucc := (Finset.mem_erase.mp hx).1
      rcases eq_last_or_exists_castSucc x with rfl | ⟨j, rfl⟩
      · simp [π, extendAssign]
      · have hji : j ≠ i := fun h => hne_i (congrArg Fin.castSucc h)
        have hπx : π j.castSucc = j.castSucc :=
          swapFinEquiv_apply_of_ne hne_i (Fin.castSucc_ne_last j)
        dsimp only [Function.comp]
        rw [hπx]
        simp [extendAssign, Function.update_of_ne hji]
    have hB_swap :
        (LFormula.ex i.castSucc θ).Satisfies B (Fin.snoc v w') ↔
          φ'.Satisfies B (extendAssign hd (Function.update v i w')) := by
      rw [satisfies_renameVars]
      refine LFormula.satisfies_congr B _ (fun x hx => ?_)
      have hne_i : x ≠ i.castSucc := (Finset.mem_erase.mp hx).1
      rcases eq_last_or_exists_castSucc x with rfl | ⟨j, rfl⟩
      · simp [π, extendAssign]
      · have hji : j ≠ i := fun h => hne_i (congrArg Fin.castSucc h)
        have hπx : π j.castSucc = j.castSucc :=
          swapFinEquiv_apply_of_ne hne_i (Fin.castSucc_ne_last j)
        dsimp only [Function.comp]
        rw [hπx]
        simp [extendAssign, Function.update_of_ne hji]
    exact hA_swap.trans ((hupd_ag i φ' hq' hno_last').trans hB_swap.symm)

private lemma all_satisfies_iff_not_ex_not {σ : RelSignature} {k : ℕ} {V : Type}
    (A : RelStructure σ V) (m : Fin k) (θ : LFormula σ k) (α : Fin k → V) :
    (LFormula.all m θ).Satisfies A α ↔ ¬ (LFormula.ex m (.not θ)).Satisfies A α := by
  dsimp [LFormula.Satisfies]
  push Not
  rfl

private lemma snoc_satisfies_iff_of_ih {σ : RelSignature} {d r : ℕ} (hd : 1 ≤ d)
    {V W : Type} [DecidableEq V] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W) :
    ∀ {u : Fin d → V} {v : Fin d → W} {w : V} {w' : W},
      atomicTypeOf A (Fin.snoc u w) = atomicTypeOf B (Fin.snoc v w') →
      (∀ (i : Fin d) (φ : LFormula σ (d + 1)),
        φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
        (φ.Satisfies A (extendAssign hd (Function.update u i w)) ↔
         φ.Satisfies B (extendAssign hd (Function.update v i w')))) →
      (∀ (φ : LFormula σ (d + 1)),
        φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
        (φ.Satisfies A (extendAssign hd u) ↔ φ.Satisfies B (extendAssign hd v))) →
      ∀ ψ : LFormula σ (d + 1), ψ.qrank ≤ r →
        (ψ.Satisfies A (Fin.snoc u w) ↔ ψ.Satisfies B (Fin.snoc v w')) := by
  intro u v w w' hatom hupd_ag hself_ag ψ
  induction ψ with
  | eq x y =>
    intro _
    have h1 : (atomicTypeOf A (Fin.snoc u w)).1 x y = (atomicTypeOf B (Fin.snoc v w')).1 x y := by
      rw [hatom]
    dsimp [atomicTypeOf] at h1
    simp only [LFormula.Satisfies]
    constructor
    · intro hxy
      simp [hxy] at h1
      exact h1
    · intro hxy
      simp [hxy] at h1
      exact h1
  | rel R args =>
    intro _
    have h2 : (atomicTypeOf A (Fin.snoc u w)).2 R args =
        (atomicTypeOf B (Fin.snoc v w')).2 R args := by rw [hatom]
    dsimp [atomicTypeOf] at h2
    simp only [LFormula.Satisfies, h2]
  | not ψ₁ ih₁ =>
    intro hq
    exact not_congr (ih₁ hq)
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    intro hq
    simp only [LFormula.qrank, Nat.max_le] at hq
    exact and_congr (ih₁ hq.1) (ih₂ hq.2)
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    intro hq
    simp only [LFormula.qrank, Nat.max_le] at hq
    exact or_congr (ih₁ hq.1) (ih₂ hq.2)
  | ex m θ _ =>
    intro hq
    exact snoc_ex_iff hd A B hupd_ag hself_ag m θ hq
  | all m θ _ =>
    intro hq
    rw [all_satisfies_iff_not_ex_not A m θ, all_satisfies_iff_not_ex_not B m θ]
    exact not_congr (snoc_ex_iff hd A B hupd_ag hself_ag m (.not θ) hq)

private lemma agrees_ex_step {σ : RelSignature} {d r : ℕ} (hd : 1 ≤ d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (ih_r : ∀ {u' : Fin d → V} {v' : Fin d → W},
      cfwlColor A d r u' = cfwlColor B d r v' →
      ∀ φ : LFormula σ (d + 1), φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
        (φ.Satisfies A (extendAssign hd u') ↔ φ.Satisfies B (extendAssign hd v')))
    {u : Fin d → V} {v : Fin d → W}
    (hcol : cfwlColor A d (r + 1) u = cfwlColor B d (r + 1) v)
    (m : Fin (d + 1)) (ψ : LFormula σ (d + 1))
    (hq : (LFormula.ex m ψ).qrank ≤ r + 1)
    (hfree : ∀ x ∈ (LFormula.ex m ψ).freeVars, x ≠ Fin.last d) :
    (LFormula.ex m ψ).Satisfies A (extendAssign hd u) ↔
      (LFormula.ex m ψ).Satisfies B (extendAssign hd v) := by
  have hψ_q : ψ.qrank ≤ r := by
    simp only [LFormula.qrank] at hq; omega
  have hset :
      Finset.univ.image (fun w : V =>
          (atomicTypeOf A (Fin.snoc u w),
            fun i : Fin d => cfwlColor A d r (Function.update u i w))) =
        Finset.univ.image (fun w' : W =>
          (atomicTypeOf B (Fin.snoc v w'),
            fun i : Fin d => cfwlColor B d r (Function.update v i w'))) :=
    congrArg Prod.snd hcol
  have hself_ag := ih_r (congrArg Prod.fst hcol)
  rcases eq_last_or_exists_castSucc m with rfl | ⟨i, rfl⟩
  · simp only [LFormula.Satisfies]
    constructor
    · rintro ⟨w, hw⟩
      rw [update_extendAssign_last] at hw
      have hmem :
          (atomicTypeOf A (Fin.snoc u w),
            fun j : Fin d => cfwlColor A d r (Function.update u j w)) ∈
            Finset.univ.image (fun w' : W =>
              (atomicTypeOf B (Fin.snoc v w'),
                fun j : Fin d => cfwlColor B d r (Function.update v j w'))) := by
        rw [← hset]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
      rcases Finset.mem_image.mp hmem with ⟨w', _, hw'⟩
      refine ⟨w', ?_⟩
      rw [update_extendAssign_last]
      have hiff := snoc_satisfies_iff_of_ih (r := r) hd A B
        (congrArg Prod.fst hw').symm
        (fun j φ' hq' hfr' => ih_r (congrFun (congrArg Prod.snd hw').symm j) φ' hq' hfr')
        hself_ag ψ hψ_q
      exact hiff.mp hw
    · rintro ⟨w', hw'⟩
      rw [update_extendAssign_last] at hw'
      have hmem :
          (atomicTypeOf B (Fin.snoc v w'),
            fun j : Fin d => cfwlColor B d r (Function.update v j w')) ∈
            Finset.univ.image (fun w : V =>
              (atomicTypeOf A (Fin.snoc u w),
                fun j : Fin d => cfwlColor A d r (Function.update u j w))) := by
        rw [hset]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w')
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
      refine ⟨w, ?_⟩
      rw [update_extendAssign_last]
      have hiff := snoc_satisfies_iff_of_ih (r := r) hd A B
        (congrArg Prod.fst hw)
        (fun j φ' hq' hfr' => ih_r (congrFun (congrArg Prod.snd hw) j) φ' hq' hfr')
        hself_ag ψ hψ_q
      exact hiff.mpr hw'
  · have hψ_no_last : ∀ x ∈ ψ.freeVars, x ≠ Fin.last d := by
      intro x hx
      by_cases hxi : x = i.castSucc
      · subst hxi; exact Fin.castSucc_ne_last i
      · exact hfree x (Finset.mem_erase.mpr ⟨hxi, hx⟩)
    simp only [LFormula.Satisfies]
    constructor
    · rintro ⟨w, hw⟩
      have hmem :
          (atomicTypeOf A (Fin.snoc u w),
            fun j : Fin d => cfwlColor A d r (Function.update u j w)) ∈
            Finset.univ.image (fun w' : W =>
              (atomicTypeOf B (Fin.snoc v w'),
                fun j : Fin d => cfwlColor B d r (Function.update v j w'))) := by
        rw [← hset]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
      rcases Finset.mem_image.mp hmem with ⟨w', _, hw'⟩
      have hcol_i :
          cfwlColor A d r (Function.update u i w) =
            cfwlColor B d r (Function.update v i w') :=
        congrFun (congrArg Prod.snd hw').symm i
      have hA_c : ψ.Satisfies A (Function.update (extendAssign hd u) i.castSucc w) ↔
          ψ.Satisfies A (extendAssign hd (Function.update u i w)) := by
        refine LFormula.satisfies_congr A ψ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hψ_no_last x hx) with ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
          simp [Function.update_of_ne hne, Function.update_of_ne hji]
      have hB_c : ψ.Satisfies B (Function.update (extendAssign hd v) i.castSucc w') ↔
          ψ.Satisfies B (extendAssign hd (Function.update v i w')) := by
        refine LFormula.satisfies_congr B ψ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hψ_no_last x hx) with ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
          simp [Function.update_of_ne hne, Function.update_of_ne hji]
      exact ⟨w', hB_c.mpr ((ih_r hcol_i ψ hψ_q hψ_no_last).mp (hA_c.mp hw))⟩
    · rintro ⟨w', hw'⟩
      have hmem :
          (atomicTypeOf B (Fin.snoc v w'),
            fun j : Fin d => cfwlColor B d r (Function.update v j w')) ∈
            Finset.univ.image (fun w : V =>
              (atomicTypeOf A (Fin.snoc u w),
                fun j : Fin d => cfwlColor A d r (Function.update u j w))) := by
        rw [hset]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w')
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
      have hcol_i :
          cfwlColor A d r (Function.update u i w) =
            cfwlColor B d r (Function.update v i w') :=
        congrFun (congrArg Prod.snd hw) i
      have hA_c : ψ.Satisfies A (Function.update (extendAssign hd u) i.castSucc w) ↔
          ψ.Satisfies A (extendAssign hd (Function.update u i w)) := by
        refine LFormula.satisfies_congr A ψ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hψ_no_last x hx) with ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
          simp [Function.update_of_ne hne, Function.update_of_ne hji]
      have hB_c : ψ.Satisfies B (Function.update (extendAssign hd v) i.castSucc w') ↔
          ψ.Satisfies B (extendAssign hd (Function.update v i w')) := by
        refine LFormula.satisfies_congr B ψ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hψ_no_last x hx) with ⟨j, rfl⟩
        by_cases hji : j = i
        · subst hji; simp
        · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
          simp [Function.update_of_ne hne, Function.update_of_ne hji]
      exact ⟨w, hA_c.mpr ((ih_r hcol_i ψ hψ_q hψ_no_last).mpr (hB_c.mp hw'))⟩

/-- Forward direction: equal augmented count-free `d`-WL colors at round `r` imply agreement on
all `L^{d+1}`-formulas of quantifier rank `≤ r` with free variables in `{0, ..., d - 1}`. -/
lemma agrees_LFormula_of_cfwlColor_eq {σ : RelSignature} {d : ℕ} (hd : 1 ≤ d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W) :
    ∀ (r : ℕ) {u : Fin d → V} {v : Fin d → W},
      cfwlColor A d r u = cfwlColor B d r v →
      ∀ φ : LFormula σ (d + 1), φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
        (φ.Satisfies A (extendAssign hd u) ↔ φ.Satisfies B (extendAssign hd v))
  | 0, u, v, hcol, φ, hq, hfree => by
    induction φ with
    | eq x y =>
      have hx : x ≠ Fin.last d := hfree x (by simp [LFormula.freeVars])
      have hy : y ≠ Fin.last d := hfree y (by simp [LFormula.freeVars])
      rcases exists_castSucc_of_ne_last hx with ⟨i, rfl⟩
      rcases exists_castSucc_of_ne_last hy with ⟨j, rfl⟩
      have h1 : (atomicTypeOf A u).1 i j = (atomicTypeOf B v).1 i j := by
        change (cfwlColor A d 0 u).1 i j = (cfwlColor B d 0 v).1 i j
        rw [hcol]
      dsimp [atomicTypeOf] at h1
      simp only [LFormula.Satisfies, extendAssign_castSucc]
      constructor
      · intro hij
        have ht : decide (u i = u j) = true := decide_eq_true_eq.mpr hij
        rw [ht] at h1
        exact of_decide_eq_true h1.symm
      · intro hij
        have ht : decide (v i = v j) = true := decide_eq_true_eq.mpr hij
        rw [ht] at h1
        exact of_decide_eq_true h1
    | rel R args =>
      have hargs_lt : ∀ t : Fin (σ.arity R), (args t).1 < d := by
        intro t
        have hne : args t ≠ Fin.last d :=
          hfree (args t) (Finset.mem_image_of_mem args (Finset.mem_univ t))
        have hlt1 := (args t).2
        have hne_val : (args t).1 ≠ d := fun h => hne (Fin.ext h)
        omega
      let args₀ : Fin (σ.arity R) → Fin d := fun t => ⟨(args t).1, hargs_lt t⟩
      have hcast : ∀ t, (args₀ t).castSucc = args t := fun t => Fin.ext rfl
      have h2 : (atomicTypeOf A u).2 R args₀ = (atomicTypeOf B v).2 R args₀ := by
        change (cfwlColor A d 0 u).2 R args₀ = (cfwlColor B d 0 v).2 R args₀
        rw [hcol]
      dsimp [atomicTypeOf] at h2
      simp only [LFormula.Satisfies]
      have hA_fn : (fun m => extendAssign hd u (args m)) = (fun m => u (args₀ m)) := by
        funext m; rw [← hcast m]; simp
      have hB_fn : (fun m => extendAssign hd v (args m)) = (fun m => v (args₀ m)) := by
        funext m; rw [← hcast m]; simp
      rw [hA_fn, hB_fn, h2]
    | not φ₁ ih₁ =>
      exact not_congr (ih₁ hq hfree)
    | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [LFormula.qrank, Nat.max_le] at hq
      exact and_congr
        (ih₁ hq.1 (fun x hx => hfree x (Finset.mem_union_left _ hx)))
        (ih₂ hq.2 (fun x hx => hfree x (Finset.mem_union_right _ hx)))
    | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [LFormula.qrank, Nat.max_le] at hq
      exact or_congr
        (ih₁ hq.1 (fun x hx => hfree x (Finset.mem_union_left _ hx)))
        (ih₂ hq.2 (fun x hx => hfree x (Finset.mem_union_right _ hx)))
    | ex _ _ _ =>
      simp [LFormula.qrank] at hq
    | all _ _ _ =>
      simp [LFormula.qrank] at hq
  | r + 1, u, v, hcol, φ, hq, hfree => by
    induction φ with
    | eq x y =>
      exact agrees_LFormula_of_cfwlColor_eq hd A B r (congrArg Prod.fst hcol)
        (.eq x y) (Nat.zero_le r) hfree
    | rel R args =>
      exact agrees_LFormula_of_cfwlColor_eq hd A B r (congrArg Prod.fst hcol)
        (.rel R args) (Nat.zero_le r) hfree
    | not φ₁ ih₁ =>
      exact not_congr (ih₁ hq hfree)
    | and φ₁ φ₂ ih₁ ih₂ =>
      simp only [LFormula.qrank, Nat.max_le] at hq
      exact and_congr
        (ih₁ hq.1 (fun x hx => hfree x (Finset.mem_union_left _ hx)))
        (ih₂ hq.2 (fun x hx => hfree x (Finset.mem_union_right _ hx)))
    | or φ₁ φ₂ ih₁ ih₂ =>
      simp only [LFormula.qrank, Nat.max_le] at hq
      exact or_congr
        (ih₁ hq.1 (fun x hx => hfree x (Finset.mem_union_left _ hx)))
        (ih₂ hq.2 (fun x hx => hfree x (Finset.mem_union_right _ hx)))
    | ex m ψ _ =>
      exact agrees_ex_step hd A B
        (fun hc φ' hq' hfr' => agrees_LFormula_of_cfwlColor_eq hd A B r hc φ' hq' hfr')
        hcol m ψ hq hfree
    | all m ψ _ =>
      rw [all_satisfies_iff_not_ex_not A m ψ, all_satisfies_iff_not_ex_not B m ψ]
      exact not_congr (agrees_ex_step hd A B
        (fun hc φ' hq' hfr' => agrees_LFormula_of_cfwlColor_eq hd A B r hc φ' hq' hfr')
        hcol m (.not ψ) hq hfree)

/-- Backward (contrapositive) direction: distinct augmented count-free `d`-WL colors at round `r`
are separated by an `L^{d+1}`-formula of quantifier rank `≤ r` with free variables in
`{0, ..., d - 1}`. -/
lemma exists_sep_LFormula_of_cfwlColor_ne {σ : RelSignature} {d : ℕ} (hd : 1 ≤ d) :
    ∀ (r : ℕ) {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
      (A : RelStructure σ V) (B : RelStructure σ W) {u : Fin d → V} {v : Fin d → W},
      cfwlColor A d r u ≠ cfwlColor B d r v →
      ∃ φ : LFormula σ (d + 1),
        φ.qrank ≤ r ∧
        (∀ x ∈ φ.freeVars, x ≠ Fin.last d) ∧
        φ.Satisfies A (extendAssign hd u) ∧
        ¬ φ.Satisfies B (extendAssign hd v)
  | 0, _, _, _, _, _, _, A, B, u, v, hne => by
    rcases atomicTypeOf_ne_exists_qrank_zero_sep A B hne with ⟨ψ, hq0, hA, hB⟩
    refine ⟨liftCastSuccFormula ψ, ?_, freeVars_liftCastSuccFormula_no_last ψ, ?_, ?_⟩
    · simp [hq0]
    · exact (satisfies_liftCastSuccFormula_qrank_zero A hd u ψ hq0).mpr hA
    · exact fun h => hB ((satisfies_liftCastSuccFormula_qrank_zero B hd v ψ hq0).mp h)
  | r + 1, V, W, _, _, _, _, A, B, u, v, hne => by
    by_cases h1 : cfwlColor A d r u ≠ cfwlColor B d r v
    · rcases exists_sep_LFormula_of_cfwlColor_ne hd r A B h1 with ⟨φ, hq, hfr, hA, hB⟩
      exact ⟨φ, by omega, hfr, hA, hB⟩
    · push Not at h1
      have h2 :
          Finset.univ.image (fun w : V =>
              (atomicTypeOf A (Fin.snoc u w),
                fun i : Fin d => cfwlColor A d r (Function.update u i w))) ≠
            Finset.univ.image (fun w' : W =>
              (atomicTypeOf B (Fin.snoc v w'),
                fun i : Fin d => cfwlColor B d r (Function.update v i w'))) :=
        fun h2 => hne (Prod.ext h1 h2)
      -- Helper for a single witness `w : V_1` missing from `V_2`
      have hsep_one_side :
          ∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
            (M₁ : RelStructure σ V₁) (M₂ : RelStructure σ V₂)
            (u₁ : Fin d → V₁) (u₂ : Fin d → V₂) (w : V₁),
            (∀ w' : V₂,
              (atomicTypeOf M₁ (Fin.snoc u₁ w),
                fun i : Fin d => cfwlColor M₁ d r (Function.update u₁ i w)) ≠
              (atomicTypeOf M₂ (Fin.snoc u₂ w'),
                fun i : Fin d => cfwlColor M₂ d r (Function.update u₂ i w'))) →
            ∃ φ : LFormula σ (d + 1),
              φ.qrank ≤ r + 1 ∧
              (∀ x ∈ φ.freeVars, x ≠ Fin.last d) ∧
              φ.Satisfies M₁ (extendAssign hd u₁) ∧
              ¬ φ.Satisfies M₂ (extendAssign hd u₂) := by
        intro V₁ V₂ _ _ _ _ M₁ M₂ u₁ u₂ w hall_ne
        have hex_per_w' : ∀ w' : V₂, ∃ ψ : LFormula σ (d + 1),
            ψ.qrank ≤ r ∧
            ψ.Satisfies M₁ (Fin.snoc u₁ w) ∧
            ¬ ψ.Satisfies M₂ (Fin.snoc u₂ w') := by
          intro w'
          have hpair_ne := hall_ne w'
          by_cases hat : atomicTypeOf M₁ (Fin.snoc u₁ w) ≠ atomicTypeOf M₂ (Fin.snoc u₂ w')
          · rcases atomicTypeOf_ne_exists_qrank_zero_sep M₁ M₂ hat with ⟨ψ, hq0, hM₁, hM₂⟩
            exact ⟨ψ, by omega, hM₁, hM₂⟩
          · push Not at hat
            have hfn_ne :
                (fun i : Fin d => cfwlColor M₁ d r (Function.update u₁ i w)) ≠
                  (fun i : Fin d => cfwlColor M₂ d r (Function.update u₂ i w')) :=
              fun hfn => hpair_ne (Prod.ext hat hfn)
            have hex_i : ∃ i : Fin d,
                cfwlColor M₁ d r (Function.update u₁ i w) ≠
                  cfwlColor M₂ d r (Function.update u₂ i w') := by
              by_contra hall_i
              push Not at hall_i
              exact hfn_ne (funext hall_i)
            rcases hex_i with ⟨i, hi_ne⟩
            rcases exists_sep_LFormula_of_cfwlColor_ne hd r M₁ M₂ hi_ne with
              ⟨θ, hθq, hθfr, hθ₁, hθ₂⟩
            let π := swapFinEquiv i.castSucc (Fin.last d)
            let ψ := renameVars π θ
            have hψ₁ : ψ.Satisfies M₁ (Fin.snoc u₁ w) := by
              rw [satisfies_renameVars]
              refine (LFormula.satisfies_congr M₁ θ (fun x hx => ?_)).mpr hθ₁
              rcases exists_castSucc_of_ne_last (hθfr x hx) with ⟨j, rfl⟩
              by_cases hji : j = i
              · subst hji; simp [π]
              · have hne_ic : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
                have hπ : π j.castSucc = j.castSucc :=
                  swapFinEquiv_apply_of_ne hne_ic (Fin.castSucc_ne_last j)
                dsimp only [Function.comp]
                rw [hπ]
                simp [Function.update_of_ne hji]
            have hψ₂ : ¬ ψ.Satisfies M₂ (Fin.snoc u₂ w') := by
              rw [satisfies_renameVars]
              intro hsat₂
              apply hθ₂
              refine (LFormula.satisfies_congr M₂ θ (fun x hx => ?_)).mp hsat₂
              rcases exists_castSucc_of_ne_last (hθfr x hx) with ⟨j, rfl⟩
              by_cases hji : j = i
              · subst hji; simp [π]
              · have hne_ic : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
                have hπ : π j.castSucc = j.castSucc :=
                  swapFinEquiv_apply_of_ne hne_ic (Fin.castSucc_ne_last j)
                dsimp only [Function.comp]
                rw [hπ]
                simp [Function.update_of_ne hji]
            exact ⟨ψ, by simpa [ψ] using hθq, hψ₁, hψ₂⟩
        let fψ : V₂ → LFormula σ (d + 1) := fun w' => (hex_per_w' w').choose
        let l : List (LFormula σ (d + 1)) := (Finset.univ : Finset V₂).toList.map fψ
        let Ψ := conjList l
        let φ : LFormula σ (d + 1) := .ex (Fin.last d) Ψ
        refine ⟨φ, ?_, ?_, ?_, ?_⟩
        · have hΨq : Ψ.qrank ≤ r := by
            refine qrank_conjList_le (fun ψ hψ => ?_)
            rcases List.mem_map.mp hψ with ⟨w', _, rfl⟩
            exact (hex_per_w' w').choose_spec.1
          dsimp [φ, LFormula.qrank]; omega
        · intro x hx
          exact (Finset.mem_erase.mp hx).1
        · refine ⟨w, ?_⟩
          rw [update_extendAssign_last, satisfies_conjList]
          intro ψ hψ
          rcases List.mem_map.mp hψ with ⟨w', _, rfl⟩
          exact (hex_per_w' w').choose_spec.2.1
        · rintro ⟨w', hw'⟩
          rw [update_extendAssign_last, satisfies_conjList] at hw'
          have hmem_l : fψ w' ∈ l :=
            List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ w'))
          exact (hex_per_w' w').choose_spec.2.2 (hw' (fψ w') hmem_l)
      by_cases hsubAB :
          Finset.univ.image (fun w : V =>
              (atomicTypeOf A (Fin.snoc u w),
                fun i : Fin d => cfwlColor A d r (Function.update u i w))) ⊆
            Finset.univ.image (fun w' : W =>
              (atomicTypeOf B (Fin.snoc v w'),
                fun i : Fin d => cfwlColor B d r (Function.update v i w')))
      · have hnotBA :
            ¬ (Finset.univ.image (fun w' : W =>
                  (atomicTypeOf B (Fin.snoc v w'),
                    fun i : Fin d => cfwlColor B d r (Function.update v i w'))) ⊆
                Finset.univ.image (fun w : V =>
                  (atomicTypeOf A (Fin.snoc u w),
                    fun i : Fin d => cfwlColor A d r (Function.update u i w)))) :=
          fun hsubBA => h2 (Finset.Subset.antisymm hsubAB hsubBA)
        rcases Finset.not_subset.mp hnotBA with ⟨_, hxB, hxnotA⟩
        rcases Finset.mem_image.mp hxB with ⟨w', _, rfl⟩
        have hall_ne : ∀ w : V,
            (atomicTypeOf B (Fin.snoc v w'),
              fun i : Fin d => cfwlColor B d r (Function.update v i w')) ≠
            (atomicTypeOf A (Fin.snoc u w),
              fun i : Fin d => cfwlColor A d r (Function.update u i w)) :=
          fun w heq => hxnotA (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w))
        rcases hsep_one_side B A v u w' hall_ne with ⟨φ, hq, hfr, hB, hnotA⟩
        exact ⟨.not φ, hq, hfr, hnotA, not_not.mpr hB⟩
      · rcases Finset.not_subset.mp hsubAB with ⟨_, hxA, hxnotB⟩
        rcases Finset.mem_image.mp hxA with ⟨w, _, rfl⟩
        have hall_ne : ∀ w' : W,
            (atomicTypeOf A (Fin.snoc u w),
              fun i : Fin d => cfwlColor A d r (Function.update u i w)) ≠
            (atomicTypeOf B (Fin.snoc v w'),
              fun i : Fin d => cfwlColor B d r (Function.update v i w')) :=
          fun w' heq => hxnotB (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ w'))
        exact hsep_one_side A B u v w hall_ne

/-- **Logical Characterization of Count-Free `d`-WL (`d ≥ 1`)**:
Two `d`-tuples `u` in `A` and `v` in `B` receive the same round-`r` color under `(d + 1)`-atomic-
augmented count-free `d`-WL if and only if they satisfy the same `L^{d+1}(σ)`-formulas of
quantifier rank `≤ r` with free variables in `{0, ..., d - 1}`. -/
theorem cfwlColor_eq_iff_agrees_LFormula {σ : RelSignature} {d : ℕ} (hd : 1 ≤ d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W) (r : ℕ)
    (u : Fin d → V) (v : Fin d → W) :
    cfwlColor A d r u = cfwlColor B d r v ↔
      ∀ φ : LFormula σ (d + 1), φ.qrank ≤ r → (∀ x ∈ φ.freeVars, x ≠ Fin.last d) →
        (φ.Satisfies A (extendAssign hd u) ↔ φ.Satisfies B (extendAssign hd v)) := by
  constructor
  · exact agrees_LFormula_of_cfwlColor_eq hd A B r
  · intro hag
    by_contra hne
    rcases exists_sep_LFormula_of_cfwlColor_ne hd r A B hne with ⟨φ, hq, hfr, hA, hnotB⟩
    exact hnotB ((hag φ hq hfr).mp hA)

end LogicalEquivalence

/-! ## Partition Equivalence of Textbook `pureCFWLColor` and `cfwlColor` for Arity `≤ d` -/

section ArityAtMostEquivalence

noncomputable def reconstructSnocAtomic {σ : RelSignature} {d : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d)
    (a_self : AtomicType σ d) (a_upd : Fin d → AtomicType σ d) : AtomicType σ (d + 1) :=
  (fun i j =>
    Fin.lastCases
      (Fin.lastCases true (fun j' =>
        let i₀ : Fin d := if j'.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        (a_upd i₀).1 i₀ j') j)
      (fun i' =>
        Fin.lastCases
          (let i₀ : Fin d := if i'.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
           (a_upd i₀).1 i' i₀)
          (fun j' => a_self.1 i' j') j)
      i,
   fun R args =>
    if hlast : ∀ t : Fin (σ.arity R), args t ≠ Fin.last d then
      a_self.2 R (fun t =>
        ⟨(args t).1, by
          have hne : (args t).1 ≠ d := fun h => hlast t (Fin.ext h)
          have hlt := (args t).2
          omega⟩)
    else
      have hex_unused : ∃ i₀ : Fin d, ∀ t : Fin (σ.arity R), args t ≠ i₀.castSucc := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin (d + 1))) ⊆ Finset.univ.image args := by
          intro k _
          refine Fin.lastCases ?_ (fun i => ?_) k
          · push Not at hlast
            rcases hlast with ⟨t, ht⟩
            exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
          · rcases hall i with ⟨t, ht⟩
            exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
        have hcard_le : (Finset.univ : Finset (Fin (d + 1))).card ≤ σ.arity R := by
          calc (Finset.univ : Finset (Fin (d + 1))).card
            _ ≤ (Finset.univ.image args).card := Finset.card_le_card hsub
            _ ≤ (Finset.univ : Finset (Fin (σ.arity R))).card := Finset.card_image_le
            _ = σ.arity R := by simp
        have harR := har R
        simp at hcard_le
        omega
      let i₀ := hex_unused.choose
      (a_upd i₀).2 R (fun t => Fin.lastCases i₀ (fun j => j) (args t)))

private lemma reconstructSnocAtomic_spec {σ : RelSignature} {d : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d)
    {V : Type} [DecidableEq V] (A : RelStructure σ V) (u : Fin d → V) (w : V) :
    reconstructSnocAtomic hd har (atomicTypeOf A u)
        (fun i => atomicTypeOf A (Function.update u i w)) =
      atomicTypeOf A (Fin.snoc u w) := by
  apply Prod.ext
  · funext i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp [reconstructSnocAtomic, atomicTypeOf]
      · dsimp [reconstructSnocAtomic, atomicTypeOf]
        by_cases hj0 : j'.1 = 0
        · have hne : (⟨1, by omega⟩ : Fin d) ≠ j' := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj0, Function.update_of_ne hne.symm]
        · have hne : (⟨0, by omega⟩ : Fin d) ≠ j' := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hj0, Function.update_of_ne hne.symm]
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · dsimp [reconstructSnocAtomic, atomicTypeOf]
        by_cases hi0 : i'.1 = 0
        · have hne : i' ≠ (⟨1, by omega⟩ : Fin d) := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hi0, Function.update_of_ne hne]
        · have hne : i' ≠ (⟨0, by omega⟩ : Fin d) := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          simp [hi0, Function.update_of_ne hne]
      · simp [reconstructSnocAtomic, atomicTypeOf]
  · funext R args
    dsimp [reconstructSnocAtomic]
    by_cases hlast : ∀ t : Fin (σ.arity R), args t ≠ Fin.last d
    · rw [dite_eq_left_of_eq_true (eq_true hlast)]
      dsimp [atomicTypeOf]
      congr 1
      funext t
      have hne : (args t).1 ≠ d := fun h => hlast t (Fin.ext h)
      have hlt := (args t).2
      rcases exists_castSucc_of_ne_last (hlast t) with ⟨j, hj⟩
      have hj_eq : (⟨(args t).1, by omega⟩ : Fin d) = j :=
        Fin.ext (by simpa using congrArg Fin.val hj)
      rw [hj_eq, hj]
      simp
    · rw [dite_eq_right_of_eq_false (eq_false hlast)]
      have hex_unused : ∃ i₀ : Fin d, ∀ t : Fin (σ.arity R), args t ≠ i₀.castSucc := by
        by_contra hall
        push Not at hall
        have hsub : (Finset.univ : Finset (Fin (d + 1))) ⊆ Finset.univ.image args := by
          intro k _
          refine Fin.lastCases ?_ (fun i => ?_) k
          · push Not at hlast
            rcases hlast with ⟨t, ht⟩
            exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
          · rcases hall i with ⟨t, ht⟩
            exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t, ht⟩
        have hcard_le : (Finset.univ : Finset (Fin (d + 1))).card ≤ σ.arity R :=
          le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by simp))
        have harR := har R
        simp at hcard_le
        omega
      let i₀ := hex_unused.choose
      have hi₀_spec := hex_unused.choose_spec
      dsimp [atomicTypeOf]
      congr 1
      funext t
      rcases eq_last_or_exists_castSucc (args t) with harg | ⟨j, harg⟩
      · rw [harg]; simp
      · have hne_t : args t ≠ i₀.castSucc := hi₀_spec t
        rw [harg] at hne_t ⊢
        have hji : j ≠ i₀ := fun h => hne_t (congrArg Fin.castSucc h)
        simp [Fin.lastCases_castSucc, i₀, Function.update_of_ne hji]

/-- Canonical recursive embedding of textbook count-free `d`-WL colors into `(d + 1)`-atomic-
augmented count-free `d`-WL colors when `2 ≤ d` and `σ.HasArityAtMost d`. -/
noncomputable def embedPureCFWL {σ : RelSignature} {d : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d) :
    {r : ℕ} → PureCFWLColor σ d r → CFWLColor σ d r
  | 0, c => c
  | _ + 1, (c, S) =>
    (embedPureCFWL hd har c,
      S.image (fun f =>
        (reconstructSnocAtomic hd har (pureCFWLBase c) (fun i => pureCFWLBase (f i)),
          fun i => embedPureCFWL hd har (f i))))

/-- Canonical forgetful retraction from `CFWLColor` back to `PureCFWLColor`. -/
def retractCFWL {σ : RelSignature} {d : ℕ} :
    {r : ℕ} → CFWLColor σ d r → PureCFWLColor σ d r
  | 0, c => c
  | _ + 1, (c, S) =>
    (retractCFWL c, S.image (fun p i => retractCFWL (p.2 i)))

lemma retractCFWL_embedPureCFWL {σ : RelSignature} {d : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d) :
    ∀ {r : ℕ} (c : PureCFWLColor σ d r),
      retractCFWL (embedPureCFWL hd har c) = c
  | 0, _ => rfl
  | r + 1, (c, S) => by
    apply Prod.ext (retractCFWL_embedPureCFWL hd har c)
    dsimp only [embedPureCFWL, retractCFWL]
    rw [Finset.image_image]
    have hid :
        ((fun p : AtomicType σ (d + 1) × (Fin d → CFWLColor σ d r) =>
            fun i : Fin d => retractCFWL (p.2 i)) ∘
          (fun f : Fin d → PureCFWLColor σ d r =>
            (reconstructSnocAtomic hd har (pureCFWLBase c) (fun i => pureCFWLBase (f i)),
              fun i => embedPureCFWL hd har (f i)))) = id := by
      funext f i
      exact retractCFWL_embedPureCFWL hd har (f i)
    rw [hid, Finset.image_id]

lemma embedPureCFWL_pureCFWLColor {σ : RelSignature} {d : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d)
    {V : Type} [Fintype V] [DecidableEq V] (A : RelStructure σ V) :
    ∀ (r : ℕ) (u : Fin d → V),
      embedPureCFWL hd har (pureCFWLColor A d r u) = cfwlColor A d r u
  | 0, _ => rfl
  | r + 1, u => by
    apply Prod.ext (embedPureCFWL_pureCFWLColor hd har A r u)
    dsimp only [pureCFWLColor, cfwlColor, embedPureCFWL]
    rw [Finset.image_image]
    refine Finset.image_congr (fun w _ => ?_)
    dsimp only [Function.comp]
    apply Prod.ext
    · rw [pureCFWLBase_pureCFWLColor]
      have hfn :
          (fun i : Fin d => pureCFWLBase (pureCFWLColor A d r (Function.update u i w))) =
            (fun i : Fin d => atomicTypeOf A (Function.update u i w)) := by
        funext i
        exact pureCFWLBase_pureCFWLColor A d r _
      rw [hfn]
      exact reconstructSnocAtomic_spec hd har A u w
    · funext i
      exact embedPureCFWL_pureCFWLColor hd har A r (Function.update u i w)

/-- **Equivalence of Textbook and Augmented Count-Free `d`-WL for Signatures of Arity `≤ d`**:
Whenever `2 ≤ d` and `σ.HasArityAtMost d` (in particular for all graphs when `2 ≤ d`), textbook
count-free `d`-WL (`pureCFWLColor`) and `(d + 1)`-atomic-augmented count-free `d`-WL (`cfwlColor`)
induce the exact same color equality across any two finite structures at every round `r`. -/
theorem pureCFWLColor_eq_iff_cfwlColor_eq {σ : RelSignature} {d : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W) (r : ℕ)
    (u : Fin d → V) (v : Fin d → W) :
    pureCFWLColor A d r u = pureCFWLColor B d r v ↔
      cfwlColor A d r u = cfwlColor B d r v := by
  rw [← embedPureCFWL_pureCFWLColor hd har A r u, ← embedPureCFWL_pureCFWLColor hd har B r v]
  constructor
  · exact congrArg (embedPureCFWL hd har)
  · intro h
    have := congrArg retractCFWL h
    rwa [retractCFWL_embedPureCFWL, retractCFWL_embedPureCFWL] at this

end ArityAtMostEquivalence

/-! ## Stabilization Transfer and `L^k` Quantifier-Rank Upper Bounds (`k ≥ 3` and `k ≥ 4`) -/

section QuantifierRankBounds

/-- Sharp `d = 2` (`k = 3`) stabilization bound `≤ 15 * n ^ 2 / Nat.log 2 n` for augmented
count-free `2`-WL. -/
theorem cfwl_two_stabilizes {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (hn : 2 ≤ Fintype.card V) :
    CFWLStabilizesAt A 2 (15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) := by
  let B := 15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)
  by_contra hnotB
  have hnot_all : ∀ r ≤ B, ¬ CFWLStabilizesAt A 2 r :=
    fun r hr hstab => hnotB (cfwlStabilizesAt_mono A 2 hr hstab)
  let b₀ : Fin 0 → V := Fin.elim0
  let ψ : (s : Fin ((B + 1) + 1)) → V × V → CFWLColor σ 2 s.1 :=
    fun s xy => cfwlColor A 2 s.1 (snoc2 b₀ xy.1 xy.2)
  have hseq2 : IsBooleanTwoRefinementSeq ψ := by
    refine
      { eqCompat := fun s u x y h => by
          simpa using cfwlColor_eqCompat A 2 s.1 (snoc2 b₀ u u) (snoc2 b₀ x y)
            (coordL 0) (coordR 0) h rfl
        converse := fun s u v x y h => by
          have hsh := cfwlColor_shufflable A 2 s.1 (snoc2 b₀ u v) (snoc2 b₀ x y) (swapLastTwo 0) h
          simpa [ψ, snoc2_comp_swapLastTwo] using hsh
        strictStep := fun t ht => by
          refine ⟨(cfwlColor_sliceBool A b₀ t).1, ?_⟩
          have hns := hnot_all t (by omega)
          dsimp [CFWLStabilizesAt] at hns
          push Not at hns
          rcases hns with ⟨u, v, hsame, hdiff⟩
          have hu : snoc2 b₀ (u (coordL 0)) (u (coordR 0)) = u := by
            rw [← snoc2_decompose u]; congr 1; funext i; exact Fin.elim0 i
          have hv : snoc2 b₀ (v (coordL 0)) (v (coordR 0)) = v := by
            rw [← snoc2_decompose v]; congr 1; funext i; exact Fin.elim0 i
          refine ⟨(u (coordL 0), u (coordR 0)), (v (coordL 0), v (coordR 0)), ?_, ?_⟩
          · dsimp [ψ]; rw [hu, hv]; exact hsame
          · dsimp [ψ]; rw [hu, hv]; exact hdiff
        boolStep := fun t _ => cfwlColor_sliceBool A b₀ t }
  have hle : B + 1 ≤ B := boolean_two_refinement_length_le ψ hseq2 hn
  omega

/-- Sharp `d = 2` (`k = 3`) stabilization bound `≤ 15 * n ^ 2 / Nat.log 2 n` for textbook
count-free `2`-WL. -/
theorem pureCFWL_two_stabilizes {σ : RelSignature} {V : Type} [Fintype V] [DecidableEq V]
    (A : RelStructure σ V) (hn : 2 ≤ Fintype.card V) :
    PureCFWLStabilizesAt A 2 (15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)) := by
  let B := 15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V)
  by_contra hnotB
  have hnot_all : ∀ r ≤ B, ¬ PureCFWLStabilizesAt A 2 r :=
    fun r hr hstab => hnotB (pureCFWLStabilizesAt_mono A 2 hr hstab)
  let b₀ : Fin 0 → V := Fin.elim0
  let ψ : (s : Fin ((B + 1) + 1)) → V × V → PureCFWLColor σ 2 s.1 :=
    fun s xy => pureCFWLColor A 2 s.1 (snoc2 b₀ xy.1 xy.2)
  have hseq2 : IsBooleanTwoRefinementSeq ψ := by
    refine
      { eqCompat := fun s u x y h => by
          simpa using pureCFWLColor_eqCompat A 2 s.1 (snoc2 b₀ u u) (snoc2 b₀ x y)
            (coordL 0) (coordR 0) h rfl
        converse := fun s u v x y h => by
          have hsh := pureCFWLColor_shufflable A 2 s.1 (snoc2 b₀ u v) (snoc2 b₀ x y)
            (swapLastTwo 0) h
          simpa [ψ, snoc2_comp_swapLastTwo] using hsh
        strictStep := fun t ht => by
          refine ⟨(pureCFWLColor_sliceBool A b₀ t).1, ?_⟩
          have hns := hnot_all t (by omega)
          dsimp [PureCFWLStabilizesAt] at hns
          push Not at hns
          rcases hns with ⟨u, v, hsame, hdiff⟩
          have hu : snoc2 b₀ (u (coordL 0)) (u (coordR 0)) = u := by
            rw [← snoc2_decompose u]; congr 1; funext i; exact Fin.elim0 i
          have hv : snoc2 b₀ (v (coordL 0)) (v (coordR 0)) = v := by
            rw [← snoc2_decompose v]; congr 1; funext i; exact Fin.elim0 i
          refine ⟨(u (coordL 0), u (coordR 0)), (v (coordL 0), v (coordR 0)), ?_, ?_⟩
          · dsimp [ψ]; rw [hu, hv]; exact hsame
          · dsimp [ψ]; rw [hu, hv]; exact hdiff
        boolStep := fun t _ => pureCFWLColor_sliceBool A b₀ t }
  have hle : B + 1 ≤ B := boolean_two_refinement_length_le ψ hseq2 hn
  omega

/-- If `A` has stabilized at round `R` under augmented count-free `d`-WL, and `A` and `B` realize
the exact same set of `d`-tuple colors at round `R + 1`, then any `u : Fin d → V` and
`v : Fin d → W` agreeing at round `R` agree at round `R + s` for every `s : ℕ`. -/
lemma cfwlColor_eq_add_of_stabilizesAt_and_image_eq {σ : RelSignature} {d R : ℕ}
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (hstab : CFWLStabilizesAt A d R)
    (hocc :
      (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) =
        (Finset.univ : Finset (Fin d → W)).image (cfwlColor B d (R + 1))) :
    ∀ (s : ℕ) {u : Fin d → V} {v : Fin d → W},
      cfwlColor A d R u = cfwlColor B d R v →
        cfwlColor A d (R + s) u = cfwlColor B d (R + s) v := by
  have hstep1 : ∀ {u : Fin d → V} {v : Fin d → W},
      cfwlColor A d R u = cfwlColor B d R v →
        cfwlColor A d (R + 1) u = cfwlColor B d (R + 1) v := by
    intro u v huv
    have hmem : cfwlColor B d (R + 1) v ∈
        (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) := by
      rw [hocc]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v)
    rcases Finset.mem_image.mp hmem with ⟨u', _, hu'⟩
    have hu_u' : cfwlColor A d R u = cfwlColor A d R u' :=
      huv.trans (congrArg Prod.fst hu').symm
    exact (hstab u u' hu_u').trans hu'
  intro s
  induction s with
  | zero => intro _ _ h; exact h
  | succ s ih =>
    intro u v huv
    have hR1 := hstep1 huv
    have hRs := ih huv
    have hset1 :
        Finset.univ.image (fun w : V =>
            (atomicTypeOf A (Fin.snoc u w),
              fun i : Fin d => cfwlColor A d R (Function.update u i w))) =
          Finset.univ.image (fun w' : W =>
            (atomicTypeOf B (Fin.snoc v w'),
              fun i : Fin d => cfwlColor B d R (Function.update v i w'))) :=
      congrArg Prod.snd hR1
    apply Prod.ext hRs
    dsimp only [cfwlColor]
    apply Finset.Subset.antisymm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
      have hmem :
          (atomicTypeOf A (Fin.snoc u w),
            fun i : Fin d => cfwlColor A d R (Function.update u i w)) ∈
            Finset.univ.image (fun w' : W =>
              (atomicTypeOf B (Fin.snoc v w'),
                fun i : Fin d => cfwlColor B d R (Function.update v i w'))) := by
        rw [← hset1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w)
      rcases Finset.mem_image.mp hmem with ⟨w', _, hw'⟩
      refine Finset.mem_image.mpr ⟨w', Finset.mem_univ w', ?_⟩
      refine Prod.ext (by simpa using congrArg Prod.fst hw') ?_
      dsimp only
      funext i
      exact (ih (congrFun (congrArg Prod.snd hw').symm i)).symm
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨w', _, rfl⟩
      have hmem :
          (atomicTypeOf B (Fin.snoc v w'),
            fun i : Fin d => cfwlColor B d R (Function.update v i w')) ∈
            Finset.univ.image (fun w : V =>
              (atomicTypeOf A (Fin.snoc u w),
                fun i : Fin d => cfwlColor A d R (Function.update u i w))) := by
        rw [hset1]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ w')
      rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
      refine Finset.mem_image.mpr ⟨w, Finset.mem_univ w, ?_⟩
      refine Prod.ext (by simpa using congrArg Prod.fst hw) ?_
      dsimp only
      funext i
      exact ih (congrFun (congrArg Prod.snd hw) i)

/-- **General Stabilization-to-Quantifier-Rank Transfer (`d ≥ 1`, `k = d + 1`)**:
If `A` stabilizes at round `R` under augmented count-free `d`-WL, `V` and `W` are nonempty finite
sets, and some closed sentence `φ₀ ∈ L^{d+1}(σ)` separates `A` from `B` (`¬ (φ₀.Models A ↔ φ₀.Models B)`),
then there exists a closed separating sentence `ψ ∈ L^{d+1}(σ)` with `ψ.qrank ≤ R + (d + 1)`,
`ψ.Models A`, and `¬ ψ.Models B`. -/
theorem exists_separating_sentence_of_cfwlStabilizesAt {σ : RelSignature} {d R : ℕ}
    (hd : 1 ≤ d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (hstab : CFWLStabilizesAt A d R)
    {φ₀ : LFormula σ (d + 1)} (hφ₀ : φ₀.IsSentence)
    (hsep₀ : ¬ (φ₀.Models A ↔ φ₀.Models B)) :
    ∃ ψ : LFormula σ (d + 1),
      ψ.IsSentence ∧ ψ.qrank ≤ R + (d + 1) ∧ ψ.Models A ∧ ¬ ψ.Models B := by
  have hocc_ne :
      (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) ≠
        (Finset.univ : Finset (Fin d → W)).image (cfwlColor B d (R + 1)) := by
    intro hocc
    apply hsep₀
    let v₀ : Fin d → W := fun _ => Classical.choice ‹Nonempty W›
    have hmem : cfwlColor B d (R + 1) v₀ ∈
        (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) := by
      rw [hocc]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
    rcases Finset.mem_image.mp hmem with ⟨u₀, _, hu₀⟩
    have hR : cfwlColor A d R u₀ = cfwlColor B d R v₀ := congrArg Prod.fst hu₀
    have hRt :=
      cfwlColor_eq_add_of_stabilizesAt_and_image_eq A B hstab hocc φ₀.qrank hR
    have hsat_iff := agrees_LFormula_of_cfwlColor_eq hd A B (R + φ₀.qrank) hRt φ₀
      (by omega) (fun x hx => by rw [hφ₀] at hx; exact False.elim (Finset.notMem_empty x hx))
    rw [LFormula.models_iff_satisfies_of_isSentence A hφ₀ (extendAssign hd u₀),
      LFormula.models_iff_satisfies_of_isSentence B hφ₀ (extendAssign hd v₀)]
    exact hsat_iff
  -- Helper constructing a closed sentence of `qrank ≤ R + (d + 1)` from an unmatched tuple
  have hbuild_sentence :
      ∀ {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
        [Nonempty V₁] [Nonempty V₂]
        (M₁ : RelStructure σ V₁) (M₂ : RelStructure σ V₂) (u₁ : Fin d → V₁),
        (∀ u₂ : Fin d → V₂, cfwlColor M₁ d (R + 1) u₁ ≠ cfwlColor M₂ d (R + 1) u₂) →
        ∃ ψ : LFormula σ (d + 1),
          ψ.IsSentence ∧ ψ.qrank ≤ R + (d + 1) ∧ ψ.Models M₁ ∧ ¬ ψ.Models M₂ := by
    intro V₁ V₂ _ _ _ _ _ _ M₁ M₂ u₁ hall_ne
    have hex_sep : ∀ u₂ : Fin d → V₂, ∃ θ : LFormula σ (d + 1),
        θ.qrank ≤ R + 1 ∧
        (∀ x ∈ θ.freeVars, x ≠ Fin.last d) ∧
        θ.Satisfies M₁ (extendAssign hd u₁) ∧
        ¬ θ.Satisfies M₂ (extendAssign hd u₂) :=
      fun u₂ => exists_sep_LFormula_of_cfwlColor_ne hd (R + 1) M₁ M₂ (hall_ne u₂)
    let fθ : (Fin d → V₂) → LFormula σ (d + 1) := fun u₂ => (hex_sep u₂).choose
    let l : List (LFormula σ (d + 1)) := (Finset.univ : Finset (Fin d → V₂)).toList.map fθ
    let Θ := conjList l
    have hΘ_q : Θ.qrank ≤ R + 1 := by
      refine qrank_conjList_le (fun θ hθ => ?_)
      rcases List.mem_map.mp hθ with ⟨u₂, _, rfl⟩
      exact (hex_sep u₂).choose_spec.1
    have hΘ_fr : ∀ x ∈ Θ.freeVars, x ≠ Fin.last d := by
      refine freeVars_conjList_no_last hd (fun θ hθ => ?_)
      rcases List.mem_map.mp hθ with ⟨u₂, _, rfl⟩
      exact (hex_sep u₂).choose_spec.2.1
    let ψ := closePrefixVars d le_rfl Θ
    refine ⟨ψ, isSentence_closePrefixVars Θ hΘ_fr, ?_, ?_, ?_⟩
    · rw [qrank_closePrefixVars]
      omega
    · intro α
      rw [satisfies_closePrefixVars]
      refine ⟨Fin.snoc u₁ (α (Fin.last d)), ?_, ?_⟩
      · intro x hx
        have hlt := x.2
        have hlast : x = Fin.last d := Fin.ext (by dsimp [Fin.last]; omega)
        subst hlast; simp
      · have hcong : Θ.Satisfies M₁ (Fin.snoc u₁ (α (Fin.last d))) ↔
            Θ.Satisfies M₁ (extendAssign hd u₁) := by
          refine LFormula.satisfies_congr M₁ Θ (fun x hx => ?_)
          rcases exists_castSucc_of_ne_last (hΘ_fr x hx) with ⟨i, rfl⟩
          simp [extendAssign]
        rw [hcong, satisfies_conjList]
        intro θ hθ
        rcases List.mem_map.mp hθ with ⟨u₂, _, rfl⟩
        exact (hex_sep u₂).choose_spec.2.2.1
    · intro hmod₂
      let α₀ : Fin (d + 1) → V₂ := fun _ => Classical.choice ‹Nonempty V₂›
      rcases (satisfies_closePrefixVars M₂ d le_rfl Θ α₀).mp (hmod₂ α₀) with ⟨β, _, hsatβ⟩
      let u₂ : Fin d → V₂ := fun i => β i.castSucc
      have hcong : Θ.Satisfies M₂ β ↔ Θ.Satisfies M₂ (extendAssign hd u₂) := by
        refine LFormula.satisfies_congr M₂ Θ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hΘ_fr x hx) with ⟨i, rfl⟩
        simp [u₂, extendAssign]
      have hsat_u₂ := (satisfies_conjList M₂ (extendAssign hd u₂) l).mp (hcong.mp hsatβ)
      have hmem_l : fθ u₂ ∈ l :=
        List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ u₂))
      exact (hex_sep u₂).choose_spec.2.2.2 (hsat_u₂ (fθ u₂) hmem_l)
  by_cases hsubAB :
      (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) ⊆
        (Finset.univ : Finset (Fin d → W)).image (cfwlColor B d (R + 1))
  · have hnotBA :
        ¬ ((Finset.univ : Finset (Fin d → W)).image (cfwlColor B d (R + 1)) ⊆
            (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1))) :=
      fun hsubBA => hocc_ne (Finset.Subset.antisymm hsubAB hsubBA)
    rcases Finset.not_subset.mp hnotBA with ⟨_, hxB, hxnotA⟩
    rcases Finset.mem_image.mp hxB with ⟨v, _, rfl⟩
    have hall_ne : ∀ u : Fin d → V, cfwlColor B d (R + 1) v ≠ cfwlColor A d (R + 1) u :=
      fun u heq => hxnotA (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
    rcases hbuild_sentence B A v hall_ne with ⟨ψ', hsent', hq', hmodB, hnotA⟩
    refine ⟨.not ψ', hsent', hq', ?_, ?_⟩
    · have α₀ : Fin (d + 1) → V := fun _ => Classical.choice ‹Nonempty V›
      rw [LFormula.models_iff_satisfies_of_isSentence A (φ := .not ψ') hsent' α₀]
      dsimp [LFormula.Satisfies]
      rw [← LFormula.models_iff_satisfies_of_isSentence A hsent' α₀]
      exact hnotA
    · have β₀ : Fin (d + 1) → W := fun _ => Classical.choice ‹Nonempty W›
      rw [LFormula.models_iff_satisfies_of_isSentence B (φ := .not ψ') hsent' β₀]
      dsimp [LFormula.Satisfies]
      rw [← LFormula.models_iff_satisfies_of_isSentence B hsent' β₀]
      exact not_not.mpr hmodB
  · rcases Finset.not_subset.mp hsubAB with ⟨_, hxA, hxnotB⟩
    rcases Finset.mem_image.mp hxA with ⟨u, _, rfl⟩
    have hall_ne : ∀ v : Fin d → W, cfwlColor A d (R + 1) u ≠ cfwlColor B d (R + 1) v :=
      fun v heq => hxnotB (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
    exact hbuild_sentence A B u hall_ne

/-- **Count-Free `L^3` Quantifier-Rank Upper Bound (`≤ 15 n² / log₂ n + 3`)**:
Recovers the `O(n² / log n)` `3`-variable count-free quantifier-rank bound of Kiefer & Schweitzer
(*LMCS* **15**(2):19, 2019, Theorem 5.9) with explicit constant `15`, over arbitrary relational
signatures. -/
theorem exists_separating_L3_sentence {σ : RelSignature}
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (hn : 2 ≤ Fintype.card V)
    {φ₀ : LFormula σ 3} (hφ₀ : φ₀.IsSentence) (hsep₀ : ¬ (φ₀.Models A ↔ φ₀.Models B)) :
    ∃ ψ : LFormula σ 3,
      ψ.IsSentence ∧
      ψ.qrank ≤ 15 * (Fintype.card V) ^ 2 / Nat.log 2 (Fintype.card V) + 3 ∧
      ψ.Models A ∧ ¬ ψ.Models B := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  exact exists_separating_sentence_of_cfwlStabilizesAt (d := 2) (by decide) A B
    (cfwl_two_stabilizes A hn) hφ₀ hsep₀

/-- **Uniform Count-Free `L^k` Quantifier-Rank Upper Bound (`k ≥ 3`, `n ≥ 2`)**:
For every `k ≥ 3`, every finite relational signature `σ` of arbitrary arity, and any finite
`σ`-structures `A` (`|V| = n ≥ 2`) and `B` (`W` nonempty) distinguishable in `L^k(σ)`, there exists
a closed separating sentence `ψ ∈ L^k(σ)` of quantifier rank at most
`18 * n ^ (k - 1) / Nat.log 2 n + k = o(n^{k-1})`. -/
theorem exists_separating_Lk_sentence_uniform {σ : RelSignature} {k : ℕ} (hk : 3 ≤ k)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (hn : 2 ≤ Fintype.card V)
    {φ₀ : LFormula σ k} (hφ₀ : φ₀.IsSentence) (hsep₀ : ¬ (φ₀.Models A ↔ φ₀.Models B)) :
    ∃ ψ : LFormula σ k,
      ψ.IsSentence ∧
      ψ.qrank ≤ 18 * (Fintype.card V) ^ (k - 1) / Nat.log 2 (Fintype.card V) + k ∧
      ψ.Models A ∧ ¬ ψ.Models B := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨d, rfl⟩
  have hd2 : 2 ≤ d := by omega
  have hsub : d + 1 - 1 = d := by omega
  rw [hsub]
  exact exists_separating_sentence_of_cfwlStabilizesAt (d := d) (by omega) A B
    (cfwl_stabilizes_uniform A hd2 hn) hφ₀ hsep₀

/-- **Factorial-Divided Count-Free `L^k` Quantifier-Rank Upper Bound (`k ≥ 4`, `n ≥ max 2 (k - 3)`)**:
Affirmatively resolves the `L^k` (`k ≥ 4`) quantifier-rank open problem of Kiefer & Schweitzer
(*LMCS* 2019, §6) and Grohe, Lichter & Neuen (*ACM TOCL* 2025, §7, Open Question 2), establishing a
separating closed sentence `ψ ∈ L^k(σ)` of quantifier rank at most
`3 * n ^ (k - 3) + 30 * n ^ (k - 1) / ((k - 3)! * Nat.log 2 n) + k`. -/
theorem exists_separating_Lk_sentence_factorial {σ : RelSignature} {k : ℕ} (hk : 4 ≤ k)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (hn : 2 ≤ Fintype.card V) (hkn : k - 3 ≤ Fintype.card V)
    {φ₀ : LFormula σ k} (hφ₀ : φ₀.IsSentence) (hsep₀ : ¬ (φ₀.Models A ↔ φ₀.Models B)) :
    ∃ ψ : LFormula σ k,
      ψ.IsSentence ∧
      ψ.qrank ≤ 3 * (Fintype.card V) ^ (k - 3) +
        30 * (Fintype.card V) ^ (k - 1) / ((k - 3).factorial * Nat.log 2 (Fintype.card V)) + k ∧
      ψ.Models A ∧ ¬ ψ.Models B := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨d, rfl⟩
  have hd3 : 3 ≤ d := by omega
  have hsub1 : d + 1 - 1 = d := by omega
  have hsub3 : d + 1 - 3 = d - 2 := by omega
  rw [hsub3] at hkn ⊢
  rw [hsub1]
  exact exists_separating_sentence_of_cfwlStabilizesAt (d := d) (by omega) A B
    (cfwl_stabilizes_factorial A hd3 hn hkn) hφ₀ hsep₀

/-- **Specialization to Finite Simple Graphs (`k ≥ 4`)**:
For any two finite simple graphs `G` (`|V| = n ≥ max 2 (k - 3)`) and `H` (`W` nonempty)
distinguishable in `k`-variable count-free first-order graph logic `L^k`, there exists a closed
separating sentence `ψ ∈ L^k` of quantifier rank at most
`3 * n ^ (k - 3) + 30 * n ^ (k - 1) / ((k - 3)! * Nat.log 2 n) + k`. -/
theorem exists_separating_graph_Lk_sentence_factorial {k : ℕ} (hk : 4 ≤ k)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hn : 2 ≤ Fintype.card V) (hkn : k - 3 ≤ Fintype.card V)
    {φ₀ : LFormula graphSignature k} (hφ₀ : φ₀.IsSentence)
    (hsep₀ : ¬ (φ₀.Models (RelStructure.ofSimpleGraph G) ↔
                φ₀.Models (RelStructure.ofSimpleGraph H))) :
    ∃ ψ : LFormula graphSignature k,
      ψ.IsSentence ∧
      ψ.qrank ≤ 3 * (Fintype.card V) ^ (k - 3) +
        30 * (Fintype.card V) ^ (k - 1) / ((k - 3).factorial * Nat.log 2 (Fintype.card V)) + k ∧
      ψ.Models (RelStructure.ofSimpleGraph G) ∧
      ¬ ψ.Models (RelStructure.ofSimpleGraph H) :=
  exists_separating_Lk_sentence_factorial hk
    (RelStructure.ofSimpleGraph G) (RelStructure.ofSimpleGraph H) hn hkn hφ₀ hsep₀

/-- **Exact Immerman–Lander Cutoff Theorem for Textbook Count-Free `d`-WL (`2 ≤ d`, Arity `≤ d`)**:
Whenever `2 ≤ d`, `σ.HasArityAtMost d`, and textbook count-free `d`-WL on `A` has stabilized at
round `R`, two nonempty finite `σ`-structures `A` and `B` realize the same set of textbook
count-free `d`-WL colors at round `R + 1` if and only if they satisfy the exact same closed
sentences of `(d + 1)`-variable count-free first-order logic `L^{d+1}(σ)` of *every* quantifier
rank. -/
theorem pureCFWL_image_eq_iff_agrees_all_sentences {σ : RelSignature} {d R : ℕ}
    (hd : 2 ≤ d) (har : σ.HasArityAtMost d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (A : RelStructure σ V) (B : RelStructure σ W)
    (hstab : PureCFWLStabilizesAt A d R) :
    (Finset.univ : Finset (Fin d → V)).image (pureCFWLColor A d (R + 1)) =
        (Finset.univ : Finset (Fin d → W)).image (pureCFWLColor B d (R + 1)) ↔
      ∀ φ : LFormula σ (d + 1), φ.IsSentence → (φ.Models A ↔ φ.Models B) := by
  have hd1 : 1 ≤ d := by omega
  have hcfwl_stab : CFWLStabilizesAt A d R := fun u₁ u₂ h =>
    (pureCFWLColor_eq_iff_cfwlColor_eq hd har A A (R + 1) u₁ u₂).mp
      (hstab u₁ u₂ ((pureCFWLColor_eq_iff_cfwlColor_eq hd har A A R u₁ u₂).mpr h))
  constructor
  · intro hpure_eq φ hφ
    have hocc :
        (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) =
          (Finset.univ : Finset (Fin d → W)).image (cfwlColor B d (R + 1)) := by
      have himg := congrArg (Finset.image (embedPureCFWL hd har)) hpure_eq
      rw [Finset.image_image, Finset.image_image] at himg
      have hA : (embedPureCFWL hd har ∘ pureCFWLColor A d (R + 1)) = cfwlColor A d (R + 1) :=
        funext (embedPureCFWL_pureCFWLColor hd har A (R + 1))
      have hB : (embedPureCFWL hd har ∘ pureCFWLColor B d (R + 1)) = cfwlColor B d (R + 1) :=
        funext (embedPureCFWL_pureCFWLColor hd har B (R + 1))
      rwa [hA, hB] at himg
    by_contra hnot
    rcases exists_separating_sentence_of_cfwlStabilizesAt hd1 A B hcfwl_stab hφ hnot with
      ⟨ψ, hψ_s, hψ_q, hψA, hnotB⟩
    let v₀ : Fin d → W := fun _ => Classical.choice ‹Nonempty W›
    have hmem : cfwlColor B d (R + 1) v₀ ∈
        (Finset.univ : Finset (Fin d → V)).image (cfwlColor A d (R + 1)) := by
      rw [hocc]; exact Finset.mem_image_of_mem _ (Finset.mem_univ v₀)
    rcases Finset.mem_image.mp hmem with ⟨u₀, _, hu₀⟩
    have hRt := cfwlColor_eq_add_of_stabilizesAt_and_image_eq A B hcfwl_stab hocc (d + 1)
      (congrArg Prod.fst hu₀)
    have hiff := agrees_LFormula_of_cfwlColor_eq hd1 A B (R + (d + 1)) hRt ψ hψ_q
      (fun x hx => by rw [hψ_s] at hx; exact False.elim (Finset.notMem_empty x hx))
    rw [← LFormula.models_iff_satisfies_of_isSentence A hψ_s (extendAssign hd1 u₀),
      ← LFormula.models_iff_satisfies_of_isSentence B hψ_s (extendAssign hd1 v₀)] at hiff
    exact hnotB (hiff.mp hψA)
  · intro hall
    apply Finset.Subset.antisymm
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨u, _, rfl⟩
      by_contra hnot_mem
      have hall_ne : ∀ v : Fin d → W,
          cfwlColor A d (R + 1) u ≠ cfwlColor B d (R + 1) v := fun v hv =>
        hnot_mem ((pureCFWLColor_eq_iff_cfwlColor_eq hd har A B (R + 1) u v).mpr hv ▸
          Finset.mem_image_of_mem _ (Finset.mem_univ v))
      have hex_sep : ∀ v : Fin d → W, ∃ θ : LFormula σ (d + 1),
          θ.qrank ≤ R + 1 ∧ (∀ x ∈ θ.freeVars, x ≠ Fin.last d) ∧
          θ.Satisfies A (extendAssign hd1 u) ∧ ¬ θ.Satisfies B (extendAssign hd1 v) :=
        fun v => exists_sep_LFormula_of_cfwlColor_ne hd1 (R + 1) A B (hall_ne v)
      let fθ : (Fin d → W) → LFormula σ (d + 1) := fun v => (hex_sep v).choose
      let l := (Finset.univ : Finset (Fin d → W)).toList.map fθ
      let Θ := conjList l
      have hΘ_fr : ∀ x ∈ Θ.freeVars, x ≠ Fin.last d := by
        refine freeVars_conjList_no_last hd1 (fun θ hθ => ?_)
        rcases List.mem_map.mp hθ with ⟨v, _, rfl⟩
        exact (hex_sep v).choose_spec.2.1
      let ψ := closePrefixVars d le_rfl Θ
      have hψ_sent : ψ.IsSentence := isSentence_closePrefixVars Θ hΘ_fr
      have hψA : ψ.Models A := by
        intro α
        rw [satisfies_closePrefixVars]
        refine ⟨Fin.snoc u (α (Fin.last d)), fun x hx => ?_, ?_⟩
        · have hlt := x.2
          have hlast : x = Fin.last d := Fin.ext (by dsimp [Fin.last]; omega)
          subst hlast; simp
        · have hcong : Θ.Satisfies A (Fin.snoc u (α (Fin.last d))) ↔
              Θ.Satisfies A (extendAssign hd1 u) := by
            refine LFormula.satisfies_congr A Θ (fun x hx => ?_)
            rcases exists_castSucc_of_ne_last (hΘ_fr x hx) with ⟨i, rfl⟩
            simp [extendAssign]
          rw [hcong, satisfies_conjList]
          intro θ hθ
          rcases List.mem_map.mp hθ with ⟨v, _, rfl⟩
          exact (hex_sep v).choose_spec.2.2.1
      have hψB : ψ.Models B := (hall ψ hψ_sent).mp hψA
      let α₀ : Fin (d + 1) → W := fun _ => Classical.choice ‹Nonempty W›
      rcases (satisfies_closePrefixVars B d le_rfl Θ α₀).mp (hψB α₀) with ⟨β, _, hsatβ⟩
      let v : Fin d → W := fun i => β i.castSucc
      have hcong : Θ.Satisfies B β ↔ Θ.Satisfies B (extendAssign hd1 v) := by
        refine LFormula.satisfies_congr B Θ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hΘ_fr x hx) with ⟨i, rfl⟩
        simp [v, extendAssign]
      have hsat_v := (satisfies_conjList B (extendAssign hd1 v) l).mp (hcong.mp hsatβ)
      have hmem_l : fθ v ∈ l :=
        List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))
      exact (hex_sep v).choose_spec.2.2.2 (hsat_v (fθ v) hmem_l)
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨v, _, rfl⟩
      by_contra hnot_mem
      have hall_ne : ∀ u : Fin d → V,
          cfwlColor B d (R + 1) v ≠ cfwlColor A d (R + 1) u := fun u hu =>
        hnot_mem ((pureCFWLColor_eq_iff_cfwlColor_eq hd har B A (R + 1) v u).mpr hu ▸
          Finset.mem_image_of_mem _ (Finset.mem_univ u))
      have hex_sep : ∀ u : Fin d → V, ∃ θ : LFormula σ (d + 1),
          θ.qrank ≤ R + 1 ∧ (∀ x ∈ θ.freeVars, x ≠ Fin.last d) ∧
          θ.Satisfies B (extendAssign hd1 v) ∧ ¬ θ.Satisfies A (extendAssign hd1 u) :=
        fun u => exists_sep_LFormula_of_cfwlColor_ne hd1 (R + 1) B A (hall_ne u)
      let fθ : (Fin d → V) → LFormula σ (d + 1) := fun u => (hex_sep u).choose
      let l := (Finset.univ : Finset (Fin d → V)).toList.map fθ
      let Θ := conjList l
      have hΘ_fr : ∀ x ∈ Θ.freeVars, x ≠ Fin.last d := by
        refine freeVars_conjList_no_last hd1 (fun θ hθ => ?_)
        rcases List.mem_map.mp hθ with ⟨u, _, rfl⟩
        exact (hex_sep u).choose_spec.2.1
      let ψ := closePrefixVars d le_rfl Θ
      have hψ_sent : ψ.IsSentence := isSentence_closePrefixVars Θ hΘ_fr
      have hψB : ψ.Models B := by
        intro α
        rw [satisfies_closePrefixVars]
        refine ⟨Fin.snoc v (α (Fin.last d)), fun x hx => ?_, ?_⟩
        · have hlt := x.2
          have hlast : x = Fin.last d := Fin.ext (by dsimp [Fin.last]; omega)
          subst hlast; simp
        · have hcong : Θ.Satisfies B (Fin.snoc v (α (Fin.last d))) ↔
              Θ.Satisfies B (extendAssign hd1 v) := by
            refine LFormula.satisfies_congr B Θ (fun x hx => ?_)
            rcases exists_castSucc_of_ne_last (hΘ_fr x hx) with ⟨i, rfl⟩
            simp [extendAssign]
          rw [hcong, satisfies_conjList]
          intro θ hθ
          rcases List.mem_map.mp hθ with ⟨u, _, rfl⟩
          exact (hex_sep u).choose_spec.2.2.1
      have hψA : ψ.Models A := (hall ψ hψ_sent).mpr hψB
      let α₀ : Fin (d + 1) → V := fun _ => Classical.choice ‹Nonempty V›
      rcases (satisfies_closePrefixVars A d le_rfl Θ α₀).mp (hψA α₀) with ⟨β, _, hsatβ⟩
      let u : Fin d → V := fun i => β i.castSucc
      have hcong : Θ.Satisfies A β ↔ Θ.Satisfies A (extendAssign hd1 u) := by
        refine LFormula.satisfies_congr A Θ (fun x hx => ?_)
        rcases exists_castSucc_of_ne_last (hΘ_fr x hx) with ⟨i, rfl⟩
        simp [u, extendAssign]
      have hsat_u := (satisfies_conjList A (extendAssign hd1 u) l).mp (hcong.mp hsatβ)
      have hmem_l : fθ u ∈ l :=
        List.mem_map_of_mem (Finset.mem_toList.mpr (Finset.mem_univ u))
      exact (hex_sep u).choose_spec.2.2.2 (hsat_u (fθ u) hmem_l)

/-- **Graph Specialization of the Count-Free `d`-WL Immerman–Lander Cutoff (`2 ≤ d`)**:
For any two nonempty finite simple graphs `G` and `H`, if textbook count-free `d`-WL stabilizes on
`G` at round `R` (in particular for `R = 3 * n ^ (d - 2) + 30 * n ^ d / ((d - 2)! * Nat.log 2 n)`
when `d ≥ 3, n = |V| ≥ max 2 (d - 2)` via `pureCFWL_stabilizes_factorial`), then agreement of
textbook count-free `d`-WL color sets at round `R + 1` characterizes equivalence across all closed
`(d + 1)`-variable first-order graph sentences `L^{d+1}` of arbitrary quantifier rank. -/
theorem pureCFWL_graph_image_eq_iff_agrees_all_sentences {d R : ℕ} (hd : 2 ≤ d)
    {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (hstab : PureCFWLStabilizesAt (RelStructure.ofSimpleGraph G) d R) :
    (Finset.univ : Finset (Fin d → V)).image
          (pureCFWLColor (RelStructure.ofSimpleGraph G) d (R + 1)) =
        (Finset.univ : Finset (Fin d → W)).image
          (pureCFWLColor (RelStructure.ofSimpleGraph H) d (R + 1)) ↔
      ∀ φ : LFormula graphSignature (d + 1), φ.IsSentence →
        (φ.Models (RelStructure.ofSimpleGraph G) ↔ φ.Models (RelStructure.ofSimpleGraph H)) :=
  pureCFWL_image_eq_iff_agrees_all_sentences hd (graphSignature_hasArityAtMost hd)
    (RelStructure.ofSimpleGraph G) (RelStructure.ofSimpleGraph H) hstab

end QuantifierRankBounds
end TruthMines.CountFreeWeisfeilerLeman
