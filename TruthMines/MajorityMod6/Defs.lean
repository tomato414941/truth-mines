import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

/-!
# Boolean `MAJORITY`, Middle Slice, and Modular Depth-3 / `AC⁰[m]` Circuit Models

Defines the standard Boolean functions (`majority n` and `middleSlice t` on
`BoolInput n := Fin n → Bool`), proves exact and lower accepting-set cardinalities, and defines
both unbounded-fan-in depth-3 `DNF ∘ MOD_m` circuits (`ModLiteral`, `ModTerm`, `DnfModCircuit`,
covering positive `DNF ∘ (+MOD_m)`, `k`-negation `DNF ∘ (±MOD_m)`, and `k-DNF ∘ (±MOD_m)`) and
arbitrary-depth `AC⁰[m]` circuits (`AC0ModCircuit`) for Barrington's `Majority ∉ AC⁰[6]` frontier.
-/

set_option autoImplicit false

namespace TruthMines.MajorityMod6

open scoped BigOperators

/-- Boolean `n`-bit input string `{0, 1}ⁿ`. -/
abbrev BoolInput (n : ℕ) : Type := Fin n → Bool

/-- Set of coordinates `i : Fin n` where `x i = true`. -/
def supportSet {n : ℕ} (x : BoolInput n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

/-- Hamming weight `|x|` of an `n`-bit Boolean string. -/
def hammingWeight {n : ℕ} (x : BoolInput n) : ℕ :=
  (supportSet x).card

/-- Strict Boolean majority function `MAJORITY_n(x) = 1[|x| > ⌊n/2⌋]`. -/
def majority (n : ℕ) (x : BoolInput n) : Bool :=
  decide (n / 2 < hammingWeight x)

/-- Exact middle-slice function `Mid_{2t}(x) = 1[|x| = t]`. -/
def middleSlice (t : ℕ) (x : BoolInput (2 * t)) : Bool :=
  decide (hammingWeight x = t)

/-- Bitwise complementation `¬x` on `{0, 1}ⁿ`. -/
def complInput {n : ℕ} (x : BoolInput n) : BoolInput n :=
  fun i => !(x i)

@[simp]
theorem complInput_involutive {n : ℕ} (x : BoolInput n) :
    complInput (complInput x) = x := by
  funext i
  simp [complInput]

theorem hammingWeight_add_compl {n : ℕ} (x : BoolInput n) :
    hammingWeight x + hammingWeight (complInput x) = n := by
  unfold hammingWeight supportSet complInput
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n => x i = true)
  have hnot :
      (Finset.univ.filter (fun i : Fin n => (!x i) = true)) =
        Finset.univ.filter (fun i : Fin n => ¬(x i = true)) := by
    ext i
    cases x i <;> simp
  rw [hnot]
  simpa using h

theorem card_middleSlice_true (t : ℕ) :
    (Finset.univ.filter (fun x : BoolInput (2 * t) => middleSlice t x = true)).card =
      (2 * t).choose t := by
  have hbij :
      (Finset.univ.filter (fun x : BoolInput (2 * t) => middleSlice t x = true)).card =
        ((Finset.univ : Finset (Fin (2 * t))).powersetCard t).card := by
    refine Finset.card_bij (fun x _ => supportSet x) ?_ ?_ ?_
    · intro x hx
      have hw : hammingWeight x = t := by
        simpa [middleSlice] using (Finset.mem_filter.mp hx).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hw⟩
    · intro x₁ _ x₂ _ heq
      funext i
      have hiff : i ∈ supportSet x₁ ↔ i ∈ supportSet x₂ := by rw [heq]
      simp only [supportSet, Finset.mem_filter, Finset.mem_univ, true_and] at hiff
      cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
    · intro S hS
      rcases Finset.mem_powersetCard.mp hS with ⟨_, hScard⟩
      let x : BoolInput (2 * t) := fun i => decide (i ∈ S)
      have hsupp : supportSet x = S := by
        ext i
        simp [supportSet, x]
      refine ⟨x, ?_, hsupp⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by simp [middleSlice, hammingWeight, hsupp, hScard]⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_majority_odd_true (t : ℕ) :
    (Finset.univ.filter (fun x : BoolInput (2 * t + 1) => majority (2 * t + 1) x = true)).card =
      2 ^ (2 * t) := by
  let A := Finset.univ.filter (fun x : BoolInput (2 * t + 1) => majority (2 * t + 1) x = true)
  let B := Finset.univ.filter (fun x : BoolInput (2 * t + 1) => ¬(majority (2 * t + 1) x = true))
  have hdiv : (2 * t + 1) / 2 = t := by omega
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun x _ => complInput x) ?_ ?_ ?_
    · intro x hx
      have hw : t < hammingWeight x := by
        have hm : (2 * t + 1) / 2 < hammingWeight x := by
          simpa [majority] using (Finset.mem_filter.mp hx).2
        omega
      have hsum := hammingWeight_add_compl x
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and, majority, decide_eq_true_eq,
        not_lt]
      omega
    · intro x₁ _ x₂ _ heq
      have := congrArg complInput heq
      simpa using this
    · intro y hy
      have hyw : ¬(t < hammingWeight y) := by
        have hm : ¬((2 * t + 1) / 2 < hammingWeight y) := by
          simpa [majority] using (Finset.mem_filter.mp hy).2
        omega
      have hsum := hammingWeight_add_compl y
      have hcw : (2 * t + 1) / 2 < hammingWeight (complInput y) := by omega
      refine ⟨complInput y, ?_, complInput_involutive y⟩
      simp [A, majority, hcw]
  have htot : A.card + B.card = 2 ^ (2 * t + 1) := by
    have h1 : A.card + B.card = (Finset.univ : Finset (BoolInput (2 * t + 1))).card :=
      Finset.card_filter_add_card_filter_not (fun x : BoolInput (2 * t + 1) =>
        majority (2 * t + 1) x = true)
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have hpow : 2 ^ (2 * t + 1) = 2 * 2 ^ (2 * t) := by
    rw [pow_succ, Nat.mul_comm]
  change A.card = 2 ^ (2 * t)
  omega

private lemma hammingWeight_cons_true {n : ℕ} (u : BoolInput n) :
    hammingWeight (Fin.cons (α := fun _ => Bool) true u) = hammingWeight u + 1 := by
  unfold hammingWeight supportSet
  have hsplit :
      (Finset.univ.filter (fun i : Fin (n + 1) =>
          Fin.cons (α := fun _ => Bool) true u i = true)) =
        insert 0 ((Finset.univ.filter (fun j : Fin n => u j = true)).map
          ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [Fin.succ_ne_zero]
  rw [hsplit, Finset.card_insert_of_notMem, Finset.card_map, add_comm]
  simp

theorem two_pow_sub_two_le_card_majority_true {n : ℕ} (hn : 1 ≤ n) :
    2 ^ (n - 2) ≤
      (Finset.univ.filter (fun x : BoolInput n => majority n x = true)).card := by
  rcases Nat.even_or_odd' n with ⟨t, rfl | rfl⟩
  · have ht : 1 ≤ t := by omega
    obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
    have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [heq]
    let Aodd := Finset.univ.filter
      (fun u : BoolInput (2 * m + 1) => majority (2 * m + 1) u = true)
    let emb : BoolInput (2 * m + 1) ↪ BoolInput ((2 * m + 1) + 1) :=
      ⟨fun u => Fin.cons (α := fun _ => Bool) true u, fun u₁ u₂ h => by
        funext j
        simpa using congrFun h j.succ⟩
    have hsub :
        Aodd.map emb ⊆
          Finset.univ.filter
            (fun x : BoolInput ((2 * m + 1) + 1) => majority ((2 * m + 1) + 1) x = true) := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      have huw : m < hammingWeight u := by
        have hm : (2 * m + 1) / 2 < hammingWeight u := by
          simpa [majority] using (Finset.mem_filter.mp hu).2
        omega
      have hxw : ((2 * m + 1) + 1) / 2 < hammingWeight (emb u) := by
        have hc : hammingWeight (emb u) = hammingWeight u + 1 := hammingWeight_cons_true u
        omega
      simp [majority, hxw]
    have hcard : Aodd.card ≤
        (Finset.univ.filter
          (fun x : BoolInput ((2 * m + 1) + 1) => majority ((2 * m + 1) + 1) x = true)).card := by
      simpa using Finset.card_le_card hsub
    have hodd : Aodd.card = 2 ^ (2 * m) := card_majority_odd_true m
    have hsub2 : ((2 * m + 1) + 1) - 2 = 2 * m := by omega
    rw [hsub2, ← hodd]
    exact hcard
  · rw [card_majority_odd_true t]
    exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Embeds a Boolean bit `b ∈ {false, true}` as `0` or `1` in `ZMod m`. -/
def boolToZMod (m : ℕ) (b : Bool) : ZMod m :=
  if b then 1 else 0

/-- A modular literal over `ZMod m` on `n` Boolean inputs:
`positive = true` tests `∑ j, weights j * x_j = target` (`+MOD_m`), while
`positive = false` tests `∑ j, weights j * x_j ≠ target` (`¬MOD_m`). -/
structure ModLiteral (m n : ℕ) where
  weights : Fin n → ZMod m
  target : ZMod m
  positive : Bool

namespace ModLiteral

/-- Linear form value `⟨weights, x⟩ ∈ ZMod m`. -/
def linEval {m n : ℕ} (L : ModLiteral m n) (x : BoolInput n) : ZMod m :=
  ∑ j : Fin n, L.weights j * boolToZMod m (x j)

/-- Boolean evaluation of a positive or negated `MOD_m` literal. -/
def eval {m n : ℕ} (L : ModLiteral m n) (x : BoolInput n) : Bool :=
  if L.positive then decide (L.linEval x = L.target)
  else decide (L.linEval x ≠ L.target)

end ModLiteral

/-- An unbounded-fan-in conjunction (`AND`) of `MOD_m` literals. -/
abbrev ModTerm (m n : ℕ) : Type := List (ModLiteral m n)

namespace ModTerm

/-- Evaluates a conjunction of `MOD_m` literals on `x ∈ {0, 1}ⁿ`. -/
def eval {m n : ℕ} (T : ModTerm m n) (x : BoolInput n) : Bool :=
  T.all (fun L => L.eval x)

/-- Predicate asserting that every literal in `T` is a positive `+MOD_m` gate. -/
def IsPositive {m n : ℕ} (T : ModTerm m n) : Prop :=
  ∀ L ∈ T, L.positive = true

/-- Number of negated `¬MOD_m` literals in `T`. -/
def negCount {m n : ℕ} (T : ModTerm m n) : ℕ :=
  (T.filter (fun L => !L.positive)).length

theorem negCount_eq_zero_of_isPositive {m n : ℕ} {T : ModTerm m n} (hpos : T.IsPositive) :
    T.negCount = 0 := by
  unfold negCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro L hL
  simp [hpos L hL]

theorem negCount_le_length {m n : ℕ} (T : ModTerm m n) :
    T.negCount ≤ T.length :=
  List.length_filter_le _ T

end ModTerm

/-- An unbounded-fan-in depth-3 `DNF ∘ MOD_m` (`OR ∘ AND ∘ (±MOD_m)`) circuit. -/
abbrev DnfModCircuit (m n : ℕ) : Type := List (ModTerm m n)

namespace DnfModCircuit

/-- Evaluates a `DNF ∘ MOD_m` circuit on `x ∈ {0, 1}ⁿ`. -/
def eval {m n : ℕ} (C : DnfModCircuit m n) (x : BoolInput n) : Bool :=
  C.any (fun T => T.eval x)

/-- Top `OR` fan-in (number of `AND ∘ MOD_m` terms) of `C`. -/
def topFanIn {m n : ℕ} (C : DnfModCircuit m n) : ℕ :=
  C.length

/-- Total number of gates (top `OR` + middle `AND` terms + bottom `MOD_m` literals) in `C`. -/
def numGates {m n : ℕ} (C : DnfModCircuit m n) : ℕ :=
  1 + C.length + (C.map List.length).sum

/-- Positive depth-3 `DNF ∘ (+MOD_m)` circuit (no negated `MOD_m` gates). -/
def IsPositive {m n : ℕ} (C : DnfModCircuit m n) : Prop :=
  ∀ T ∈ C, ModTerm.IsPositive T

/-- Each term in `C` contains at most `k` negated `¬MOD_m` gates (and arbitrarily many positive
`+MOD_m` gates). -/
def HasMaxNegPerTerm (k : ℕ) {m n : ℕ} (C : DnfModCircuit m n) : Prop :=
  ∀ T ∈ C, ModTerm.negCount T ≤ k

/-- Width-`k` depth-3 `k-DNF ∘ (±MOD_m)` circuit (each middle `AND` gate has fan-in `≤ k`, matching
Claim 23 of Riazanov–Sofronova–Sokolov, *ITCS 2026*). -/
def HasMaxWidth (k : ℕ) {m n : ℕ} (C : DnfModCircuit m n) : Prop :=
  ∀ T ∈ C, T.length ≤ k

theorem hasMaxNegPerTerm_zero_of_isPositive {m n : ℕ} {C : DnfModCircuit m n}
    (hpos : C.IsPositive) : C.HasMaxNegPerTerm 0 := by
  intro T hT
  rw [ModTerm.negCount_eq_zero_of_isPositive (hpos T hT)]

theorem hasMaxNegPerTerm_of_hasMaxWidth {m n k : ℕ} {C : DnfModCircuit m n}
    (hw : C.HasMaxWidth k) : C.HasMaxNegPerTerm k := by
  intro T hT
  exact (ModTerm.negCount_le_length T).trans (hw T hT)

theorem topFanIn_lt_numGates {m n : ℕ} (C : DnfModCircuit m n) :
    C.topFanIn < C.numGates := by
  unfold topFanIn numGates
  omega

end DnfModCircuit

/-- Arbitrary-depth unbounded-fan-in Boolean circuit over `{AND, OR, NOT, MOD_m}` (`AC⁰[m]`). -/
inductive AC0ModCircuit (m n : ℕ) : Type
  | input (i : Fin n)
  | const (b : Bool)
  | notGate (c : AC0ModCircuit m n)
  | andGate (cs : List (AC0ModCircuit m n))
  | orGate (cs : List (AC0ModCircuit m n))
  | modGate (cs : List (AC0ModCircuit m n)) (target : ZMod m)

namespace AC0ModCircuit

/-- Evaluates an `AC⁰[m]` circuit on `x ∈ {0, 1}ⁿ`. -/
def eval {m n : ℕ} : AC0ModCircuit m n → BoolInput n → Bool
  | input i, x => x i
  | const b, _ => b
  | notGate c, x => !(eval c x)
  | andGate cs, x => evalAnd cs x
  | orGate cs, x => evalOr cs x
  | modGate cs target, x => decide (evalModSum cs x = target)
where
  evalAnd : List (AC0ModCircuit m n) → BoolInput n → Bool
    | [], _ => true
    | c :: cs, x => eval c x && evalAnd cs x
  evalOr : List (AC0ModCircuit m n) → BoolInput n → Bool
    | [], _ => false
    | c :: cs, x => eval c x || evalOr cs x
  evalModSum : List (AC0ModCircuit m n) → BoolInput n → ZMod m
    | [], _ => 0
    | c :: cs, x => boolToZMod m (eval c x) + evalModSum cs x

/-- Unbounded-fan-in gate depth (counting `AND`, `OR`, and `MOD_m` layers). -/
def depth {m n : ℕ} : AC0ModCircuit m n → ℕ
  | input _ => 0
  | const _ => 0
  | notGate c => depth c
  | andGate cs => 1 + listMaxDepth cs
  | orGate cs => 1 + listMaxDepth cs
  | modGate cs _ => 1 + listMaxDepth cs
where
  listMaxDepth : List (AC0ModCircuit m n) → ℕ
    | [] => 0
    | c :: cs => max (depth c) (listMaxDepth cs)

/-- Total number of non-input gates in an `AC⁰[m]` circuit. -/
def numGates {m n : ℕ} : AC0ModCircuit m n → ℕ
  | input _ => 0
  | const _ => 0
  | notGate c => 1 + numGates c
  | andGate cs => 1 + listSumGates cs
  | orGate cs => 1 + listSumGates cs
  | modGate cs _ => 1 + listSumGates cs
where
  listSumGates : List (AC0ModCircuit m n) → ℕ
    | [] => 0
    | c :: cs => numGates c + listSumGates cs

end AC0ModCircuit

end TruthMines.MajorityMod6
