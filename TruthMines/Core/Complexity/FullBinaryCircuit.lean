module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Unrestricted Fan-In-Two Full-Binary-Basis Boolean Circuits (`B₂`)

Reusable fan-in-two, unbounded-fan-out Boolean circuit model over the complete sixteen-operation
binary basis (`FullBinaryCircuit`), consolidated from
`TruthMines.PvsNPCircuitReductions.FullBinaryCircuitFoundations`:

1. **Exact Algebraic Normal Form Dichotomy (`binaryOp_anf_eq`, `binaryOp_affine_or_andForm`)**:
   every binary gate operation `op : ZMod 2 → ZMod 2 → ZMod 2` decomposes over `𝔽₂` into either an
   affine operation `c + l * a + r * b` or a shifted `AND`-type operation
   `(a + α) * (b + β) + γ`.
2. **Exact `(s + 1)`-Active-Input External-Port Capacity Theorem
   (`FullBinaryCircuit.card_activeInputs_le_numGates_succ`)**: every `s`-gate unrestricted
   `FullBinaryCircuit` depends on at most `s + 1` active input variables (those with a directed path
   to the output wire), and its evaluation depends only on `activeInputs` (and hence only on
   `syntacticUsedInputs`).
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity

/-! ## Section A: Algebraic Normal Form Classification of All Sixteen Binary Operations -/

/-- Constant coefficient `op 0 0` in the `𝔽₂` algebraic normal form of `op`. -/
def anfConst (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 := op 0 0

/-- Left-linear coefficient `op 1 0 + op 0 0` in the `𝔽₂` algebraic normal form of `op`. -/
def anfLeft (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 := op 1 0 + op 0 0

/-- Right-linear coefficient `op 0 1 + op 0 0` in the `𝔽₂` algebraic normal form of `op`. -/
def anfRight (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 := op 0 1 + op 0 0

/-- Quadratic coefficient `op 1 1 + op 1 0 + op 0 1 + op 0 0` of `op` over `𝔽₂`. -/
def anfQuad (op : ZMod 2 → ZMod 2 → ZMod 2) : ZMod 2 :=
  op 1 1 + op 1 0 + op 0 1 + op 0 0

/-- Exact `𝔽₂` Algebraic Normal Form identity for every binary Boolean gate operation. -/
theorem binaryOp_anf_eq (op : ZMod 2 → ZMod 2 → ZMod 2) (a b : ZMod 2) :
    op a b = anfConst op + anfLeft op * a + anfRight op * b + anfQuad op * a * b := by
  unfold anfConst anfLeft anfRight anfQuad
  have htab : ∀ zzz zzo zoz zoo x y : ZMod 2,
      (if x = 0 then (if y = 0 then zzz else zzo) else (if y = 0 then zoz else zoo)) =
        zzz + (zoz + zzz) * x + (zzo + zzz) * y + (zoo + zoz + zzo + zzz) * x * y := by
    intro zzz zzo zoz zoo x y
    revert zzz zzo zoz zoo x y
    decide
  have hmatch :
      op a b =
        (if a = 0 then (if b = 0 then op 0 0 else op 0 1)
         else (if b = 0 then op 1 0 else op 1 1)) := by
    have htwo : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases htwo a with rfl | rfl <;> rcases htwo b with rfl | rfl <;> rfl
  rw [hmatch]
  exact htab (op 0 0) (op 0 1) (op 1 0) (op 1 1) a b

/-- **Binary Basis Dichotomy (`B₂`)**: every binary gate operation over `𝔽₂` is either affine
(`anfQuad op = 0`) or a shifted `AND`-type polynomial `(a + α) * (b + β) + γ` (`anfQuad op = 1`). -/
theorem binaryOp_affine_or_andForm (op : ZMod 2 → ZMod 2 → ZMod 2) :
    (anfQuad op = 0 ∧ ∀ a b : ZMod 2,
      op a b = anfConst op + anfLeft op * a + anfRight op * b) ∨
    (anfQuad op = 1 ∧ ∀ a b : ZMod 2,
      op a b = (a + anfRight op) * (b + anfLeft op) +
        (anfConst op + anfLeft op * anfRight op)) := by
  have htwo : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases htwo (anfQuad op) with hzero | hone
  · left
    refine ⟨hzero, fun a b => ?_⟩
    rw [binaryOp_anf_eq op a b, hzero]
    ring
  · right
    refine ⟨hone, fun a b => ?_⟩
    rw [binaryOp_anf_eq op a b, hone]
    have hcancel : anfLeft op * anfRight op + anfLeft op * anfRight op = 0 :=
      CharTwo.add_self_eq_zero _
    calc
      anfConst op + anfLeft op * a + anfRight op * b + 1 * a * b
          = anfConst op + anfLeft op * a + anfRight op * b + a * b +
              (anfLeft op * anfRight op + anfLeft op * anfRight op) := by
            rw [hcancel, add_zero, one_mul]
      _ = (a + anfRight op) * (b + anfLeft op) +
            (anfConst op + anfLeft op * anfRight op) := by ring


/-! ## Section B: Unrestricted Fan-In-Two Full-Binary-Basis Circuits (`FullBinaryCircuit`) -/

/-- A fan-in-two Boolean gate at topological position `idx` reading two earlier wires in
`Fin (n + idx)` (`< n` for primary inputs, `n + j` with `j < idx` for earlier gates). -/
structure FullBinaryGate (n idx : ℕ) where
  op : ZMod 2 → ZMod 2 → ZMod 2
  left : Fin (n + idx)
  right : Fin (n + idx)

/-- Output pin of a circuit on `wCount` total wires: either a fixed constant or a wire literal. -/
inductive OutputPin (wCount : ℕ) : Type
  | constBit (b : ZMod 2) : OutputPin wCount
  | wireLit (w : Fin wCount) (neg : ZMod 2) : OutputPin wCount

/-- Unrestricted fan-in-two, unbounded-fan-out Boolean circuit over the full sixteen-operation
binary basis `B₂` on `n` primary inputs with `numGates` internal gates. -/
structure FullBinaryCircuit (n : ℕ) where
  numGates : ℕ
  gates : (idx : Fin numGates) → FullBinaryGate n idx.val
  output : OutputPin (n + numGates)

namespace FullBinaryCircuit

/-- Prefix wire evaluation up to the first `t ≤ C.numGates` gates. -/
def prefixEval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) :
    (t : ℕ) → t ≤ C.numGates → Fin (n + t) → ZMod 2
  | 0, _, w => x ⟨w.val, by omega⟩
  | t + 1, ht, w =>
      let prev := C.prefixEval x t (Nat.le_of_succ_le ht)
      if hw : w.val < n + t then
        prev ⟨w.val, hw⟩
      else
        let g := C.gates ⟨t, ht⟩
        g.op (prev g.left) (prev g.right)

/-- Prefix wire evaluations agree on shared wire indices. -/
lemma prefixEval_mono {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ C.numGates) (w : Fin (n + s)) :
    C.prefixEval x t ht ⟨w.val, by omega⟩ =
      C.prefixEval x s (le_trans hst ht) w := by
  induction t with
  | zero =>
      have hs : s = 0 := by omega
      subst hs
      rfl
  | succ t ih =>
      rcases eq_or_lt_of_le hst with rfl | hlt
      · rfl
      · have hst' : s ≤ t := by omega
        have hw : w.val < n + t := by omega
        simp only [prefixEval, hw, ↓reduceDIte]
        exact ih hst' (Nat.le_of_succ_le ht)

/-- Value of wire `w : Fin (n + C.numGates)` on input `x`. -/
def wireEval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    (w : Fin (n + C.numGates)) : ZMod 2 :=
  C.prefixEval x C.numGates le_rfl w

/-- Input wires evaluate to primary input coordinates. -/
lemma wireEval_input {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) (i : Fin n) :
    C.wireEval x ⟨i.val, by omega⟩ = x i := by
  unfold wireEval
  have hzero : 0 ≤ C.numGates := Nat.zero_le _
  rw [C.prefixEval_mono x hzero le_rfl ⟨i.val, by omega⟩]
  rfl

/-- Internal gate wires evaluate to their gate operation applied to their two parent wires. -/
lemma wireEval_gate {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2)
    (idx : Fin C.numGates) :
    C.wireEval x ⟨n + idx.val, by omega⟩ =
      (C.gates idx).op
        (C.wireEval x ⟨(C.gates idx).left.val, by omega⟩)
        (C.wireEval x ⟨(C.gates idx).right.val, by omega⟩) := by
  unfold wireEval
  have hsucc : idx.val + 1 ≤ C.numGates := idx.isLt
  rw [C.prefixEval_mono x hsucc le_rfl ⟨n + idx.val, by omega⟩]
  have hnot : ¬ (n + idx.val < n + idx.val) := Nat.lt_irrefl _
  simp only [prefixEval, hnot, ↓reduceDIte]
  have hl :
      C.prefixEval x idx.val (Nat.le_of_succ_le hsucc) (C.gates idx).left =
        C.prefixEval x C.numGates le_rfl ⟨(C.gates idx).left.val, by omega⟩ :=
    (C.prefixEval_mono x (le_of_lt idx.isLt) le_rfl (C.gates idx).left).symm
  have hr :
      C.prefixEval x idx.val (Nat.le_of_succ_le hsucc) (C.gates idx).right =
        C.prefixEval x C.numGates le_rfl ⟨(C.gates idx).right.val, by omega⟩ :=
    (C.prefixEval_mono x (le_of_lt idx.isLt) le_rfl (C.gates idx).right).symm
  rw [hl, hr]

/-- Boolean value computed by `C` on input `x : Fin n → ZMod 2`. -/
def eval {n : ℕ} (C : FullBinaryCircuit n) (x : Fin n → ZMod 2) : ZMod 2 :=
  match C.output with
  | OutputPin.constBit b => b
  | OutputPin.wireLit w neg => C.wireEval x w + neg

/-- Decidable predicate testing whether `out : OutputPin wCount` reads wire index `k`. -/
def isOutputWire {wCount : ℕ} (out : OutputPin wCount) (k : ℕ) : Prop :=
  match out with
  | OutputPin.constBit _ => False
  | OutputPin.wireLit w _ => w.val = k

instance instDecidableIsOutputWire {wCount : ℕ} (out : OutputPin wCount) (k : ℕ) :
    Decidable (isOutputWire out k) := by
  cases out <;> unfold isOutputWire <;> infer_instance

/-- Set of primary inputs `i : Fin n` syntactically read by at least one gate or by `C.output`. -/
def syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ.filter fun i =>
    (∃ idx : Fin C.numGates,
      (C.gates idx).left.val = i.val ∨ (C.gates idx).right.val = i.val) ∨
    isOutputWire C.output i.val

/-- Set of primary inputs never referenced anywhere in `C`. -/
def syntacticUnusedInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ \ C.syntacticUsedInputs

/-- Exact partition `|syntacticUsedInputs| + |syntacticUnusedInputs| = n`. -/
lemma card_syntacticUsed_add_unused {n : ℕ} (C : FullBinaryCircuit n) :
    C.syntacticUsedInputs.card + C.syntacticUnusedInputs.card = n := by
  unfold syntacticUnusedInputs
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle : C.syntacticUsedInputs.card ≤ n := by
    simpa using Finset.card_le_univ C.syntacticUsedInputs
  omega

/-- Backward-reachable wires of `C` starting from `C.output`, computed top-down across `t` gates. -/
def reachableFromTop {n : ℕ} (C : FullBinaryCircuit n) :
    (t : ℕ) → t ≤ C.numGates → Finset (Fin (n + C.numGates)) → Finset (Fin (n + C.numGates))
  | 0, _, acc => acc
  | k + 1, hk, acc =>
      let gWire : Fin (n + C.numGates) := ⟨n + k, by omega⟩
      let nextAcc :=
        if gWire ∈ acc then
          let g := C.gates ⟨k, hk⟩
          acc ∪ {⟨g.left.val, by omega⟩, ⟨g.right.val, by omega⟩}
        else
          acc
      C.reachableFromTop k (Nat.le_of_succ_le hk) nextAcc

/-- Initial output seed wire set (`∅` for constant output, `{w}` for `wireLit w neg`). -/
def outputSeedWires {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin (n + C.numGates)) :=
  match C.output with
  | OutputPin.constBit _ => ∅
  | OutputPin.wireLit w _ => {w}

/-- All wires having a directed path to `C.output`. -/
def activeWires {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin (n + C.numGates)) :=
  C.reachableFromTop C.numGates le_rfl C.outputSeedWires

/-- Active primary input variables (inputs with a directed path to `C.output`). -/
def activeInputs {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin n) :=
  Finset.univ.filter fun i => (⟨i.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.activeWires

/-- Active internal gates (gates with a directed path to `C.output`). -/
def activeGates {n : ℕ} (C : FullBinaryCircuit n) : Finset (Fin C.numGates) :=
  Finset.univ.filter fun idx => (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.activeWires

lemma subset_reachableFromTop {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (acc : Finset (Fin (n + C.numGates))),
      acc ⊆ C.reachableFromTop t ht acc
  | 0, _, acc => Finset.Subset.refl acc
  | k + 1, hk, acc => by
      simp only [reachableFromTop]
      split_ifs
      · exact Finset.Subset.trans Finset.subset_union_left
          (C.subset_reachableFromTop k (Nat.le_of_succ_le hk) _)
      · exact C.subset_reachableFromTop k (Nat.le_of_succ_le hk) acc

/-- Top-down closure of `reachableFromTop`: every gate wire `< n + t` in the final set has both
parents in the final set, and every wire `≥ n + t` in the final set was already in `acc`. -/
lemma reachableFromTop_spec {n : ℕ} (C : FullBinaryCircuit n) :
    ∀ (t : ℕ) (ht : t ≤ C.numGates) (acc : Finset (Fin (n + C.numGates))),
      (∀ (idx : Fin C.numGates), idx.val < t →
        (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.reachableFromTop t ht acc →
        (⟨(C.gates idx).left.val, by omega⟩ : Fin (n + C.numGates)) ∈
          C.reachableFromTop t ht acc ∧
        (⟨(C.gates idx).right.val, by omega⟩ : Fin (n + C.numGates)) ∈
          C.reachableFromTop t ht acc) ∧
      (∀ w ∈ C.reachableFromTop t ht acc, w ∈ acc ∨
        ∃ (idx : Fin C.numGates), idx.val < t ∧
          (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.reachableFromTop t ht acc ∧
          (w.val = (C.gates idx).left.val ∨ w.val = (C.gates idx).right.val))
  | 0, _, acc => by
      refine ⟨fun idx hlt => (Nat.not_lt_zero _ hlt).elim, fun w hw => Or.inl hw⟩
  | k + 1, hk, acc => by
      let gWire : Fin (n + C.numGates) := ⟨n + k, by omega⟩
      let nextAcc : Finset (Fin (n + C.numGates)) :=
        if gWire ∈ acc then
          let g := C.gates ⟨k, hk⟩
          acc ∪ {⟨g.left.val, by omega⟩, ⟨g.right.val, by omega⟩}
        else
          acc
      have ih := C.reachableFromTop_spec k (Nat.le_of_succ_le hk) nextAcc
      have hsub := C.subset_reachableFromTop k (Nat.le_of_succ_le hk) nextAcc
      have hfold : C.reachableFromTop (k + 1) hk acc =
          C.reachableFromTop k (Nat.le_of_succ_le hk) nextAcc := rfl
      rw [hfold]
      refine ⟨?_, ?_⟩
      · intro idx hlt hmem
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt_k | heq_k
        · exact ih.1 idx hlt_k hmem
        · have hgk : (⟨n + idx.val, by omega⟩ : Fin (n + C.numGates)) = gWire := by
            ext
            dsimp [gWire]
            omega
          rw [hgk] at hmem
          rcases ih.2 gWire hmem with h_in_next | ⟨j, hj_lt, _, hj_par⟩
          · have hg_in_acc : gWire ∈ acc := by
              dsimp [nextAcc] at h_in_next
              split_ifs at h_in_next with hcond
              · exact hcond
              · exact h_in_next
            have hidx_eq : idx = ⟨k, hk⟩ := by
              ext
              exact heq_k
            subst hidx_eq
            have hl_next : (⟨(C.gates ⟨k, hk⟩).left.val, by omega⟩ : Fin (n + C.numGates)) ∈
                nextAcc := by
              simp [nextAcc, hg_in_acc]
            have hr_next : (⟨(C.gates ⟨k, hk⟩).right.val, by omega⟩ : Fin (n + C.numGates)) ∈
                nextAcc := by
              simp [nextAcc, hg_in_acc]
            exact ⟨hsub hl_next, hsub hr_next⟩
          · exfalso
            have hl_bound := (C.gates j).left.isLt
            have hr_bound := (C.gates j).right.isLt
            dsimp [gWire] at hj_par
            omega
      · intro w hw
        rcases ih.2 w hw with h_in_next | ⟨j, hj_lt, hj_mem, hj_par⟩
        · dsimp [nextAcc] at h_in_next
          split_ifs at h_in_next with hg_in_acc
          · simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h_in_next
            rcases h_in_next with hw_acc | rfl | rfl
            · exact Or.inl hw_acc
            · refine Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hsub ?_, Or.inl rfl⟩
              simp [nextAcc, hg_in_acc, gWire]
            · refine Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, hsub ?_, Or.inr rfl⟩
              simp [nextAcc, hg_in_acc, gWire]
          · exact Or.inl h_in_next
        · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj_lt, hj_mem, hj_par⟩

/-- If two inputs `x` and `y` agree on `C.activeInputs`, then `C.eval x = C.eval y`. -/
theorem eval_eq_of_eq_on_activeInputs {n : ℕ} (C : FullBinaryCircuit n)
    {x y : Fin n → ZMod 2} (hxy : ∀ i ∈ C.activeInputs, x i = y i) :
    C.eval x = C.eval y := by
  have hspec := (C.reachableFromTop_spec C.numGates le_rfl C.outputSeedWires).1
  have hwire : ∀ m : ℕ, ∀ w : Fin (n + C.numGates), w.val = m → w ∈ C.activeWires →
      C.wireEval x w = C.wireEval y w := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro w hwm hact
      by_cases hlt : m < n
      · have hw_eq : w = ⟨m, by omega⟩ := Fin.ext hwm
        rw [hw_eq, C.wireEval_input x ⟨m, hlt⟩, C.wireEval_input y ⟨m, hlt⟩]
        apply hxy ⟨m, hlt⟩
        simp only [activeInputs, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [hw_eq] using hact
      · let idx : Fin C.numGates := ⟨m - n, by omega⟩
        have hidx_val : idx.val = m - n := rfl
        have hw_eq : w = ⟨n + idx.val, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hw_eq] at hact ⊢
        rcases hspec idx idx.isLt hact with ⟨hl_act, hr_act⟩
        have hl_lt : (C.gates idx).left.val < m := by
          have hbound := (C.gates idx).left.isLt
          omega
        have hr_lt : (C.gates idx).right.val < m := by
          have hbound := (C.gates idx).right.isLt
          omega
        rw [C.wireEval_gate x idx, C.wireEval_gate y idx,
          ih _ hl_lt _ rfl hl_act, ih _ hr_lt _ rfl hr_act]
  unfold eval
  cases hout : C.output with
  | constBit b => rfl
  | wireLit w neg =>
      dsimp only
      have hw_seed : w ∈ C.outputSeedWires := by simp [outputSeedWires, hout]
      have hw_act : w ∈ C.activeWires :=
        C.subset_reachableFromTop C.numGates le_rfl C.outputSeedWires hw_seed
      rw [hwire w.val w rfl hw_act]

/-- Corollary: `C.eval` depends only on `C.syntacticUsedInputs` (since `activeInputs ⊆ syntacticUsedInputs`). -/
theorem activeInputs_subset_syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n) :
    C.activeInputs ⊆ C.syntacticUsedInputs := by
  intro i hi
  have hact : (⟨i.val, by omega⟩ : Fin (n + C.numGates)) ∈ C.activeWires :=
    (Finset.mem_filter.mp hi).2
  have hspec := (C.reachableFromTop_spec C.numGates le_rfl C.outputSeedWires).2
  rw [syntacticUsedInputs, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases hspec ⟨i.val, by omega⟩ hact with hseed | ⟨idx, _, _, hpar⟩
  · right
    unfold outputSeedWires at hseed
    cases hout : C.output with
    | constBit b =>
        rw [hout] at hseed
        exact (Finset.notMem_empty _ hseed).elim
    | wireLit w neg =>
        rw [hout, Finset.mem_singleton] at hseed
        simpa [isOutputWire] using congrArg Fin.val hseed.symm
  · left
    exact ⟨idx, hpar.imp Eq.symm Eq.symm⟩

theorem eval_eq_of_eq_on_syntacticUsedInputs {n : ℕ} (C : FullBinaryCircuit n)
    {x y : Fin n → ZMod 2} (hxy : ∀ i ∈ C.syntacticUsedInputs, x i = y i) :
    C.eval x = C.eval y :=
  C.eval_eq_of_eq_on_activeInputs fun i hi => hxy i (C.activeInputs_subset_syntacticUsedInputs hi)

/-- **Exact `(s + 1)`-Active-Input External-Port Capacity Theorem**:
Every unrestricted `s`-gate fan-in-two `FullBinaryCircuit` over `B₂` has at most `s + 1` active
primary input variables (`C.activeInputs.card ≤ C.numGates + 1`). -/
theorem card_activeInputs_le_numGates_succ {n : ℕ} (C : FullBinaryCircuit n) :
    C.activeInputs.card ≤ C.numGates + 1 := by
  have hspec := C.reachableFromTop_spec C.numGates le_rfl C.outputSeedWires
  let parentWires : Finset (Fin (n + C.numGates)) :=
    (C.activeGates.image fun idx => (⟨(C.gates idx).left.val, by omega⟩ : Fin (n + C.numGates))) ∪
    (C.activeGates.image fun idx => (⟨(C.gates idx).right.val, by omega⟩ : Fin (n + C.numGates)))
  have hparent_card : parentWires.card ≤ 2 * C.activeGates.card := by
    calc
      parentWires.card
          ≤ (C.activeGates.image fun idx =>
              (⟨(C.gates idx).left.val, by omega⟩ : Fin (n + C.numGates))).card +
            (C.activeGates.image fun idx =>
              (⟨(C.gates idx).right.val, by omega⟩ : Fin (n + C.numGates))).card :=
        Finset.card_union_le _ _
      _ ≤ C.activeGates.card + C.activeGates.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * C.activeGates.card := by ring
  have hact_decomp :
      ∀ w ∈ C.activeWires, w ∈ C.outputSeedWires ∨ w ∈ parentWires := by
    intro w hw
    rcases hspec.2 w hw with hseed | ⟨idx, _, hidx_act, hpar⟩
    · exact Or.inl hseed
    · right
      have hidx_mem : idx ∈ C.activeGates := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hidx_act⟩
      rcases hpar with hl | hr
      · apply Finset.mem_union_left
        refine Finset.mem_image.mpr ⟨idx, hidx_mem, ?_⟩
        ext
        exact hl.symm
      · apply Finset.mem_union_right
        refine Finset.mem_image.mpr ⟨idx, hidx_mem, ?_⟩
        ext
        exact hr.symm
  have hact_sub : C.activeWires ⊆ C.outputSeedWires ∪ parentWires := by
    intro w hw
    exact Finset.mem_union.mpr (hact_decomp w hw)
  have hseed_card : C.outputSeedWires.card ≤ 1 := by
    unfold outputSeedWires
    cases C.output <;> simp
  let inpEmbed : Fin n ↪ Fin (n + C.numGates) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext hv⟩
  let gateEmbed : Fin C.numGates ↪ Fin (n + C.numGates) :=
    ⟨fun idx => ⟨n + idx.val, by omega⟩, fun a b h => by
      have hv := congrArg Fin.val h
      dsimp at hv
      exact Fin.ext (by omega)⟩
  have hdisj :
      Disjoint (C.activeInputs.map inpEmbed) (C.activeGates.map gateEmbed) := by
    rw [Finset.disjoint_left]
    intro w hwin hwg
    rcases Finset.mem_map.mp hwin with ⟨i, _, rfl⟩
    rcases Finset.mem_map.mp hwg with ⟨idx, _, heq⟩
    have hv : n + idx.val = i.val := congrArg Fin.val heq
    omega
  have hboth_sub :
      (C.activeInputs.map inpEmbed) ∪ (C.activeGates.map gateEmbed) ⊆ C.activeWires := by
    refine Finset.union_subset ?_ ?_
    · intro w hw
      rcases Finset.mem_map.mp hw with ⟨i, hi, rfl⟩
      exact (Finset.mem_filter.mp hi).2
    · intro w hw
      rcases Finset.mem_map.mp hw with ⟨idx, hidx, rfl⟩
      exact (Finset.mem_filter.mp hidx).2
  have hsum_le :
      C.activeInputs.card + C.activeGates.card ≤ 1 + 2 * C.activeGates.card := by
    calc
      C.activeInputs.card + C.activeGates.card
          = ((C.activeInputs.map inpEmbed) ∪ (C.activeGates.map gateEmbed)).card := by
            rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
      _ ≤ C.activeWires.card := Finset.card_le_card hboth_sub
      _ ≤ (C.outputSeedWires ∪ parentWires).card := Finset.card_le_card hact_sub
      _ ≤ C.outputSeedWires.card + parentWires.card := Finset.card_union_le _ _
      _ ≤ 1 + 2 * C.activeGates.card := Nat.add_le_add hseed_card hparent_card
  have hgates_le : C.activeGates.card ≤ C.numGates := by
    simpa using Finset.card_le_univ C.activeGates
  omega

end FullBinaryCircuit

end TruthMines.Core.Complexity
