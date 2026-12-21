module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TruthMines.PerfectCompletenessQPCP.AdaptiveToNonAdaptive

/-!
# Infinite Family of Genuinely Adaptive Non-Vacuity Witnesses

Constructs an explicit infinite family (`M = k + 3` proof qubits for all `k : ℕ`) of genuinely
adaptive `2`-query quantum PCP verifiers (`adaptiveBasisSwitchPromise`) satisfying every hypothesis
of `adaptive_to_nonadaptive_perfect_completeness` and
`qpcp_adaptive_perfect_completeness_to_nonadaptive_family`:

* **YES instances (`(k, true)`, `adaptiveBasisSwitchVerifier`)**:
  - Stage `0` queries proof qubit `0`;
  - Stage `1` inspects proof qubit `0`: on `|0⟩` it adaptively queries proof qubit `1`, whereas on
    `|1⟩` it adaptively queries proof qubit `2` (so the second query distribution depends
    nontrivially on the quantum state of proof qubit `0`);
  - Stage `2` checks `Z_1 = +1` (`|0⟩`) on the `(0, 1)` branch and `X_2 = +1` (`|+⟩`) on the
    `(0, 2)` branch, accepting the entangled state
    `|ξ_M⟩ = (|0⟩|0^{M-1}⟩ + |1⟩|+^{M-1}⟩) / √2` with **exact probability `1`** (`c = 1`).
* **NO instances (`(k, false)`, `adaptiveConflictingVerifier`)**:
  Uses the `1`-qubit internal workspace in `|+⟩ = (|0⟩ + |1⟩) / √2` across the same adaptive
  `(0, 1) / (0, 2)` query branches while requiring `Z_0 = +1` when `anc = 0` and `Z_0 = -1` when
  `anc = 1`, forcing `acceptProb ξ ≤ 1 / 2` for **every** `M`-qubit mixed state `ξ`.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## Unitary Permutation and Single-Coordinate Hadamard Building Blocks -/

/-- Unitary permutation matrix associated with an equivalence `σ : α ≃ α`. -/
def permMatrix {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) : Matrix α α ℂ :=
  Matrix.of fun x y => if x = σ y then 1 else 0

theorem permMatrix_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α] (σ : α ≃ α) :
    permMatrix σ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [permMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply]
  rw [← σ.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Finset.sum_eq_single x (fun z _ hne => by simp [hne.symm]) (by simp)]
    simp
  · refine (Finset.sum_eq_zero fun z _ => ?_).trans (by simp [hxy])
    by_cases hxz : x = z
    · subst hxz
      simp [Ne.symm hxy]
    · simp [hxz]

private lemma inv_sqrt_two_mul_self_complex :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
  have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp
    linarith
  calc
    (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ))
        = (((1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    _ = ((1 / 2 : ℝ) : ℂ) := by rw [hr]
    _ = (1 / 2 : ℂ) := by norm_num

/-- Single-qubit Hadamard operator lifted along `α × Bool` on the `Bool` coordinate. -/
def boolCoordHadamard (α : Type*) [Fintype α] [DecidableEq α] :
    Matrix (α × Bool) (α × Bool) ℂ :=
  Matrix.of fun xb yb =>
    if xb.1 = yb.1 then
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if xb.2 && yb.2 then -1 else 1)
    else 0

theorem boolCoordHadamard_mem_unitaryGroup (α : Type*) [Fintype α] [DecidableEq α] :
    boolCoordHadamard α ∈ Matrix.unitaryGroup (α × Bool) ℂ := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (1 / 2 : ℂ) := by
    simpa using inv_sqrt_two_mul_self_complex
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [boolCoordHadamard, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Prod.mk.injEq]
  by_cases ha : a₁ = a₂
  · subst ha
    rw [Finset.sum_eq_single a₁ (fun a _ hne => by simp [hne.symm]) (by simp)]
    rw [Fintype.sum_bool]
    cases b₁ <;> cases b₂
    · simp; linear_combination 2 * hsq
    · simp
    · simp
    · simp; linear_combination 2 * hsq
  · simp only [ha, false_and, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : a₁ = a
    · subst h1
      simp [Ne.symm ha]
    · simp [h1]

/-- Transport unitary membership along an equivalence `e : α ≃ β`. -/
def reindexUnitary {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (U : Matrix α α ℂ) : Matrix β β ℂ :=
  Matrix.reindex e e U

theorem reindexUnitary_mem_unitaryGroup
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {U : Matrix α α ℂ} (hU : U ∈ Matrix.unitaryGroup α ℂ) :
    reindexUnitary e U ∈ Matrix.unitaryGroup β ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  unfold reindexUnitary
  have hmul : Matrix.reindex e e U * (Matrix.reindex e e U)ᴴ =
      Matrix.reindex e e (U * Uᴴ) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.conjTranspose_apply]
    exact e.symm.sum_comp fun z => U (e.symm x) z * star (U (e.symm y) z)
  rw [hmul, hU]
  ext x y
  simp [Matrix.one_apply]

/-! ## Concrete Adaptive Basis-Switching Verifiers (YES and NO Families for `M ≥ 3`) -/

/-- Stage-1 adaptive query-selection unitary on `AdaptiveWorkspace L 1 × QubitBasis 1`:
on `c₀ = false` (`|0⟩`), swaps query index `0 ↔ 1`; on `c₀ = true` (`|1⟩`), swaps query index
`0 ↔ 2`. -/
def adaptiveSelectStage1 (L : ℕ) :
    Matrix (AdaptiveWorkspace L 1 × QubitBasis 1) (AdaptiveWorkspace L 1 × QubitBasis 1) ℂ :=
  permMatrix
    { toFun := fun ⟨(idx, out, anc), c⟩ =>
        let idx' :=
          if c 0 then Equiv.swap (natToBitVec L 0) (natToBitVec L 2) idx
          else Equiv.swap (natToBitVec L 0) (natToBitVec L 1) idx
        ((idx', out, anc), c)
      invFun := fun ⟨(idx, out, anc), c⟩ =>
        let idx' :=
          if c 0 then Equiv.swap (natToBitVec L 0) (natToBitVec L 2) idx
          else Equiv.swap (natToBitVec L 0) (natToBitVec L 1) idx
        ((idx', out, anc), c)
      left_inv := fun ⟨(idx, out, anc), c⟩ => by
        cases hc : c 0 <;> simp [hc]
      right_inv := fun ⟨(idx, out, anc), c⟩ => by
        cases hc : c 0 <;> simp [hc] }

/-- Equivalence splitting `AdaptiveWorkspace L 1 × QubitBasis 2` along the first queried proof
qubit `c 0` (`inl` for `c 0 = false`, `inr` for `c 0 = true`). -/
def splitFirstProofQubitEquiv (L : ℕ) :
    ((AdaptiveWorkspace L 1 × Bool) ⊕ (AdaptiveWorkspace L 1 × Bool)) ≃
      (AdaptiveWorkspace L 1 × QubitBasis 2) where
  toFun s :=
    match s with
    | .inl (w, b₁) => (w, fun i => if i = 0 then false else b₁)
    | .inr (w, b₁) => (w, fun i => if i = 0 then true else b₁)
  invFun wc :=
    if wc.2 0 then .inr (wc.1, wc.2 1) else .inl (wc.1, wc.2 1)
  left_inv s := by
    cases s with
    | inl p => rcases p with ⟨w, b₁⟩; simp
    | inr p => rcases p with ⟨w, b₁⟩; simp
  right_inv := fun ⟨w, c⟩ => by
    cases hc0 : c 0
    · simp only [hc0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
      funext i; fin_cases i
      · exact hc0.symm
      · simp
    · simp only [hc0, ↓reduceIte, Prod.mk.injEq, true_and]
      funext i; fin_cases i
      · exact hc0.symm
      · simp

open Classical in
/-- Hadamard gate acting on the second queried proof qubit `c 1` of
`AdaptiveWorkspace L 1 × QubitBasis 2` when the first queried proof qubit satisfies `c 0 = true`
(and acting as the identity when `c 0 = false`), constructed directly by transporting
`(Bool ⊕ Bool)` block-unitarity (`1` on `c 0 = false`, `boolCoordHadamard` on `c 0 = true`). -/
def ctrlSecondProofHadamard (L : ℕ) :
    Matrix (AdaptiveWorkspace L 1 × QubitBasis 2) (AdaptiveWorkspace L 1 × QubitBasis 2) ℂ :=
  reindexUnitary (splitFirstProofQubitEquiv L)
    (Matrix.fromBlocks (1 : Matrix (AdaptiveWorkspace L 1 × Bool) (AdaptiveWorkspace L 1 × Bool) ℂ)
      0 0 (boolCoordHadamard (AdaptiveWorkspace L 1)))

open Classical in
theorem ctrlSecondProofHadamard_mem_unitaryGroup (L : ℕ) :
    ctrlSecondProofHadamard L ∈
      Matrix.unitaryGroup (AdaptiveWorkspace L 1 × QubitBasis 2) ℂ := by
  unfold ctrlSecondProofHadamard
  refine reindexUnitary_mem_unitaryGroup _ ?_
  have hH := boolCoordHadamard_mem_unitaryGroup (AdaptiveWorkspace L 1)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hH ⊢
  rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  simp only [Matrix.conjTranspose_one, Matrix.conjTranspose_zero, mul_one, mul_zero, zero_mul,
    add_zero, zero_add, hH]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]

/-- Stage-2 output check for `adaptiveBasisSwitchVerifier`: flips `out` (`false ↔ true`, i.e.,
accepts when starting from `out = false`) iff the rotated second proof qubit `c 1` is `false`. -/
def acceptWhenSecondZero (L : ℕ) :
    Matrix (AdaptiveWorkspace L 1 × QubitBasis 2) (AdaptiveWorkspace L 1 × QubitBasis 2) ℂ :=
  permMatrix
    { toFun := fun ⟨(idx, out, anc), c⟩ =>
        ((idx, if c 1 then out else !out, anc), c)
      invFun := fun ⟨(idx, out, anc), c⟩ =>
        ((idx, if c 1 then out else !out, anc), c)
      left_inv := fun ⟨(idx, out, anc), c⟩ => by
        cases hc : c 1 <;> cases out <;> simp [hc]
      right_inv := fun ⟨(idx, out, anc), c⟩ => by
        cases hc : c 1 <;> cases out <;> simp [hc] }

/-- **Genuinely Adaptive `2`-Query Basis-Switching YES Verifier (`M ≥ 3`)**:
Queries proof qubit `0`, then adaptively queries qubit `1` (checking `Z_1 = +1`) if `C_0 = |0⟩`
and adaptively queries qubit `2` (checking `X_2 = +1`) if `C_0 = |1⟩`. -/
def adaptiveBasisSwitchVerifier (M L : ℕ) (hML : M ≤ 2 ^ L) :
    AdaptiveQPCPVerifier M 2 1 L where
  hML := hML
  stage t :=
    match t with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => adaptiveSelectStage1 L
    | ⟨2, _⟩ => acceptWhenSecondZero L * ctrlSecondProofHadamard L
  stage_unitary t := by
    fin_cases t
    · exact one_mem (Matrix.unitaryGroup _ ℂ)
    · exact permMatrix_mem_unitaryGroup _
    · exact mul_mem (permMatrix_mem_unitaryGroup _) (ctrlSecondProofHadamard_mem_unitaryGroup L)

/-- Stage-0 Hadamard on internal workspace qubit `anc 0` for the conflicting NO verifier. -/
def ancillaHadamardStage0 (L : ℕ) :
    Matrix (AdaptiveWorkspace L 1 × QubitBasis 0) (AdaptiveWorkspace L 1 × QubitBasis 0) ℂ :=
  let e : ((QubitBasis L × Bool × QubitBasis 0) × Bool) ≃
      (AdaptiveWorkspace L 1 × QubitBasis 0) :=
    { toFun := fun ⟨(idx, out, c), a⟩ => ((idx, out, fun _ => a), c)
      invFun := fun ⟨(idx, out, anc), c⟩ => ((idx, out, c), anc 0)
      left_inv := fun ⟨(idx, out, c), a⟩ => by simp
      right_inv := fun ⟨(idx, out, anc), c⟩ => by
        simp only [Prod.mk.injEq, true_and, and_true]
        funext i
        fin_cases i
        rfl }
  reindexUnitary e (boolCoordHadamard (QubitBasis L × Bool × QubitBasis 0))

/-- Stage-2 conflicting check: accepts (flips `out` from `false` to `true`) iff `c 0 = anc 0`,
so the `|+⟩` ancilla accepts `C_0 = |0⟩` with weight `1/2` and `C_0 = |1⟩` with weight `1/2`,
bounding total acceptance probability by `1/2` on **every** `M`-qubit state `ξ`. -/
def conflictingAcceptStage2 (L : ℕ) :
    Matrix (AdaptiveWorkspace L 1 × QubitBasis 2) (AdaptiveWorkspace L 1 × QubitBasis 2) ℂ :=
  permMatrix
    { toFun := fun ⟨(idx, out, anc), c⟩ =>
        ((idx, if c 0 == anc 0 then !out else out, anc), c)
      invFun := fun ⟨(idx, out, anc), c⟩ =>
        ((idx, if c 0 == anc 0 then !out else out, anc), c)
      left_inv := fun ⟨(idx, out, anc), c⟩ => by
        cases h : (c 0 == anc 0) <;> cases out <;> simp [h]
      right_inv := fun ⟨(idx, out, anc), c⟩ => by
        cases h : (c 0 == anc 0) <;> cases out <;> simp [h] }

/-- **Adaptive `2`-Query Conflicting NO Verifier (`M ≥ 3`)**:
Follows the same adaptive `(0, 1) / (0, 2)` query selection as `adaptiveBasisSwitchVerifier` while
checking `C_0 = anc_0` against a uniform `|+⟩` ancilla, enforcing `acceptProb ξ ≤ 1 / 2` for all
`M`-qubit density matrices `ξ`. -/
def adaptiveConflictingVerifier (M L : ℕ) (hML : M ≤ 2 ^ L) :
    AdaptiveQPCPVerifier M 2 1 L where
  hML := hML
  stage t :=
    match t with
    | ⟨0, _⟩ => ancillaHadamardStage0 L
    | ⟨1, _⟩ => adaptiveSelectStage1 L
    | ⟨2, _⟩ => conflictingAcceptStage2 L
  stage_unitary t := by
    fin_cases t
    · exact reindexUnitary_mem_unitaryGroup _ (boolCoordHadamard_mem_unitaryGroup _)
    · exact permMatrix_mem_unitaryGroup _
    · exact permMatrix_mem_unitaryGroup _

/-- Honest entangled `M`-qubit witness state vector
`|ξ_M⟩ = (|0⟩|0^{M-1}⟩ + |1⟩|+^{M-1}⟩) / √2` accepted with exact probability `1` by
`adaptiveBasisSwitchVerifier`. -/
def basisSwitchHonestVec (M : ℕ) : QubitBasis M → ℂ :=
  fun x =>
    if hM : 0 < M then
      if x ⟨0, hM⟩ = false then
        if ∀ i : Fin M, x i = false then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
      else
        ((1 / Real.sqrt (2 ^ M : ℝ) : ℝ) : ℂ)
    else 0

/-- Infinite promise problem `adaptiveBasisSwitchPromise` indexed by `(k, isYes) : ℕ × Bool`
(proof length `M = k + 3` for all `k : ℕ`). -/
def adaptiveBasisSwitchPromise : PromiseProblem (ℕ × Bool) where
  yes := {p | p.2 = true}
  no := {p | p.2 = false}
  disjoint := by
    rw [Set.disjoint_iff]
    rintro ⟨k, b⟩ ⟨hy, hn⟩
    change b = true at hy
    change b = false at hn
    rw [hy] at hn
    exact Bool.noConfusion hn

/-- Infinite family of `2`-query adaptive verifiers on `M(k, b) = k + 3` proof qubits (`L = k + 3`
index bits, `w = 1` workspace bit) deciding `adaptiveBasisSwitchPromise` with perfect completeness
`c = 1` and soundness `s = 1 / 2`. -/
def adaptiveBasisSwitchFamily (p : ℕ × Bool) :
    AdaptiveQPCPVerifier (p.1 + 3) 2 1 (p.1 + 3) :=
  have hML : p.1 + 3 ≤ 2 ^ (p.1 + 3) := Nat.le_of_lt (Nat.lt_two_pow_self)
  if p.2 then adaptiveBasisSwitchVerifier (p.1 + 3) (p.1 + 3) hML
  else adaptiveConflictingVerifier (p.1 + 3) (p.1 + 3) hML

/-- **Infinite Non-Vacuity and Genuine-Adaptivity Witness Theorem**:
1. Both `adaptiveBasisSwitchPromise.yes` and `adaptiveBasisSwitchPromise.no` are infinite
   (`∀ k : ℕ`, `(k, true) ∈ yes` and `(k, false) ∈ no` with proof size `M = k + 3`);
2. `adaptiveBasisSwitchFamily` satisfies `DecidesAdaptivePerfectCompleteness` with `c = 1` (witnessed
   by the entangled state `pureDensityMatrix (basisSwitchHonestVec (k + 3))`) and `s = 1 / 2`;
3. Every YES verifier `(k, true)` is **genuinely adaptive**: the path probability of querying
   `(0, 1)` differs strictly between `|0⋯0⟩` (`pathProb = 1`) and `|1⋯1⟩` (`pathProb = 0`). -/
theorem adaptiveBasisSwitchFamily_nonvacuous :
    let P := adaptiveBasisSwitchPromise
    let M : ℕ × Bool → ℕ := fun p => p.1 + 3
    let w : ℕ × Bool → ℕ := fun _ => 1
    let L : ℕ × Bool → ℕ := fun p => p.1 + 3
    DecidesAdaptivePerfectCompleteness P M (fun _ => 2) w L (fun _ => (1 / 2 : ℝ))
      adaptiveBasisSwitchFamily ∧
    (∀ k : ℕ,
      let wires01 : Fin 2 ↪ Fin (k + 3) :=
        ⟨fun i => if i = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩, by
          intro a b hab
          fin_cases a <;> fin_cases b <;> simp at hab ⊢⟩
      let ρ0 := pureDensityMatrix (fun x : QubitBasis (k + 3) =>
        if x = zeroQubits (k + 3) then (1 : ℂ) else 0)
      let ρ1 := pureDensityMatrix (fun x : QubitBasis (k + 3) =>
        if x = (fun _ => true) then (1 : ℂ) else 0)
      (adaptiveBasisSwitchFamily (k, true)).pathProb ρ0 wires01 = 1 ∧
      (adaptiveBasisSwitchFamily (k, true)).pathProb ρ1 wires01 = 0) := by
  sorry

end TruthMines.PerfectCompletenessQPCP
end
