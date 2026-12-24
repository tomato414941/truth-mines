/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.InformationTheory.Quantum.TraceDistance
public import TruthMines.InjectivePEPSObstruction.KitaevShallowFloor
public import TruthMines.InjectivePEPSObstruction.PEPSGroundState

/-!
# Boundary Readout Postselection Collapse and CPTP vs. Linear-Span Separation on Injective PEPS

Proves three structural theorems on the physical `(2 * D + 1) * N`-qubit injective-PEPS
circuit-to-Hamiltonian model of Anshu, Breuckmann, and Nguyen (STOC 2024, `arXiv:2309.16475v2`,
`Definition 2.2` and `Section 6.1`) and its fault-tolerant circuit-compilation route
(Breuckmann, Golowich, and Vazirani, FOCS 2026, `arXiv:2608.16857v2`, `Section 1` and
`Definition 3.29`):

1. **Universal `δ`-Independent Boundary Postselection Collapse (`boundary_postselection_collapse`
   and `boundary_postselection_exact_zero`)**:
   Because the final physical column `Column (2D + 1)` carries `I_out` rather than `Λ(δ)` in
   `ABN24 Definition 2.2`, postselecting any ground state `Ψ₀ ∈ ker(H_parent)` on a `k`-check
   subset `I ⊆ Fin p` (`I.card ≤ k`) of `p` commuting `w`-local output projectors produces a
   normalized `(k * w)`-combinatorial pure state `Ψ_post` that has zero energy on all input and
   stabilizer checks `H_in + H_stab` and all bulk propagation layers `0, …, D - 2`, violates at
   most `k * w` final-layer propagation terms (`⟨H_parent⟩ ≤ k * w`), and satisfies
   `1 - Re Tr(Π_{|z| ≤ ε' p} ρ_out(Ψ_post)) ≤ (1 / s_{ε₁}(Ψ₀)) * ((1 - ε') / (1 - ε₁)) ^ k`
   and `(1 / p) ⟨H_out⟩ ≤ ε' + (1 / s_{ε₁}(Ψ₀)) * ((1 - ε') / (1 - ε₁)) ^ k`, uniformly across
   all location-varying `δ : InjectivityMap D N`.
2. **Full-Rank Output Positivity & Separation Between Physical CPTP Fault-Tolerance and
   `ABN24 Definition 4.2` Linear-Span Soundness (`pepsState_outputReducedState_ge_scalar_one`,
   `boundary_postselection_breaks_cptp_fault_tolerance`, `repetitionMemory_cptp_counterexample`)**:
   Every injective PEPS ground state `pepsState hD δ C v₀` has strictly positive-definite output
   marginal `ρ_out ≥ c(δ) • 1`. Consequently, on any `(r, ε', s_max)`-CPTP-sound circuit against
   non-Markovian extended adversaries with private quantum memory (`BGV26 Definition 3.29`),
   boundary postselection yields a `(k * w)`-combinatorial state (`O(1 / (N D))` parent energy
   density) whose output reduced density matrix has trace distance
   `traceDistance ρ_post ρ_mix ≥ 1 - s_max - η > 1 / 10` from **every** convex mixture of
   `r`-corrupted CPTP adversarial executions — witnessed unconditionally with exact
   `s_max = 0` and `traceDistance = 1` for all `0 < D`, `(D + 1) * r < p ≤ N`, and
   `δ : InjectivityMap D N` (`repetitionMemory_cptp_counterexample`).
3. **Machine-Checked `q`-Canceling Collapse on `ABN24 Claim 5.3` Fault-Tolerant Compilations
   (`abn24_claim53_fault_tolerant_energy_density_collapse`)**:
   Combining `KitaevShallowFloor.lean` (`kitaev_claim53_single_copy_floor` and
   `kitaev_alwaysRejectCircuit_no_instance`) with `D * N ≤ totalParentTerms F C * r_max`, for any
   `q`-copy fault-tolerant compilation (`q * (T + n) ≤ N`, bulk failure `δ_L < 1`), choosing
   `k = q * k₀` cancels `q` out of `k * w / m`, driving the false-acceptance tail exponentially to
   `0` as `(1 / (1 - δ_L)) * (4 * ((1 - ε') / (1 - ε₁)) ^ k₀) ^ q` at `q`- and `δ`-independent
   parent energy density `≤ (k₀ * w * r_max) / ((T + n) * D)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace TruthMines.InjectivePEPSObstruction

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev (Qubits On Off Op)

/-! ## Part 1: Commuting output projections, syndrome decomposition, and parent-term locality -/

theorem isStarProjection_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    {P : Op α} (hP : IsStarProjection P) : Pᴴ = P := by
  rw [← Matrix.star_eq_conjTranspose, hP.isSelfAdjoint.star_eq]

theorem LocalOutputProj.op_isStarProjection {N w : ℕ} (h : LocalOutputProj N w) :
    IsStarProjection h.op := by
  refine ⟨?_, ?_⟩
  · change h.op * h.op = h.op
    unfold LocalOutputProj.op liftSingle Kitaev.lift
    rw [← Kitaev.inflate_mul, h.isProj.isIdempotentElem]
  · change (h.op)ᴴ = h.op
    unfold LocalOutputProj.op liftSingle Kitaev.lift
    rw [Kitaev.inflate_adjoint, isStarProjection_conjTranspose h.isProj]

theorem liftOut_mul (D : ℕ) {N : ℕ} (A B : Op (OutBasis N)) :
    liftOut D (A * B) = liftOut D A * liftOut D B := by
  unfold liftOut
  rw [TruthMines.Core.kronecker_mul_kronecker, one_mul]

theorem liftOut_conjTranspose (D : ℕ) {N : ℕ} (A : Op (OutBasis N)) :
    (liftOut D A)ᴴ = liftOut D Aᴴ := by
  unfold liftOut
  rw [TruthMines.Core.kronecker_conjTranspose, Matrix.conjTranspose_one]

theorem liftOut_one (D N : ℕ) :
    liftOut D (1 : Op (OutBasis N)) = (1 : Op (PEPSBasis D N)) :=
  Matrix.one_kronecker_one

theorem liftOut_add (D : ℕ) {N : ℕ} (A B : Op (OutBasis N)) :
    liftOut D (A + B) = liftOut D A + liftOut D B := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  simp [liftOut, Matrix.kroneckerMap_apply, mul_add]

theorem liftOut_sub (D : ℕ) {N : ℕ} (A B : Op (OutBasis N)) :
    liftOut D (A - B) = liftOut D A - liftOut D B := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  simp [liftOut, Matrix.kroneckerMap_apply, mul_sub]

theorem liftOut_smul (D : ℕ) {N : ℕ} (z : ℂ) (A : Op (OutBasis N)) :
    liftOut D (z • A) = z • liftOut D A := by
  ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
  simp [liftOut, Matrix.kroneckerMap_apply, mul_left_comm]

theorem liftOut_sum (D : ℕ) {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op (OutBasis N)) :
    liftOut D (∑ i ∈ s, f i) = ∑ i ∈ s, liftOut D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [liftOut, Matrix.kroneckerMap_apply]
  | @insert a s ha ih => rw [Finset.sum_insert ha, liftOut_add, ih, Finset.sum_insert ha]

theorem liftOut_isStarProjection (D : ℕ) {N : ℕ} {P : Op (OutBasis N)}
    (hP : IsStarProjection P) : IsStarProjection (liftOut D P) := by
  refine ⟨?_, ?_⟩
  · change liftOut D P * liftOut D P = liftOut D P
    rw [← liftOut_mul, hP.isIdempotentElem]
  · change (liftOut D P)ᴴ = liftOut D P
    rw [liftOut_conjTranspose, isStarProjection_conjTranspose hP]

theorem isStarProjection_energy_eq_normSq {α : Type*} [Fintype α] [DecidableEq α]
    {P : Op α} (hP : IsStarProjection P) (ψ : α → ℂ) :
    Kitaev.energy P ψ = Kitaev.vectorNormSq (P *ᵥ ψ) := by
  have hEq : P = Pᴴ * P := by
    rw [isStarProjection_conjTranspose hP, hP.isIdempotentElem]
  conv_lhs => rw [hEq]
  exact Kitaev.energy_gram P ψ

theorem isStarProjection_isQuantumEffect {α : Type*} [Fintype α] [DecidableEq α]
    {P : Op α} (hP : IsStarProjection P) : IsQuantumEffect P :=
  ⟨isStarProjection_posSemidef hP, isStarProjection_posSemidef hP.one_sub⟩

private theorem list_prod_isStarProjection {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (xs : List (Op α)),
      (∀ A ∈ xs, IsStarProjection A) →
      (∀ A ∈ xs, ∀ B ∈ xs, Commute A B) →
      IsStarProjection xs.prod
  | [], _, _ => ⟨by change (1 : Op α) * 1 = 1; simp, by change (1 : Op α)ᴴ = 1; simp⟩
  | A :: as, hProj, hComm => by
      rw [List.prod_cons]
      have hA : IsStarProjection A := hProj A List.mem_cons_self
      have hAs : IsStarProjection as.prod :=
        list_prod_isStarProjection as
          (fun B hB => hProj B (List.mem_cons_of_mem A hB))
          (fun B hB C hC => hComm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC))
      have hCA : Commute A as.prod :=
        Commute.list_prod_right as A fun B hB =>
          hComm A List.mem_cons_self B (List.mem_cons_of_mem A hB)
      refine ⟨?_, ?_⟩
      · change (A * as.prod) * (A * as.prod) = A * as.prod
        calc
          (A * as.prod) * (A * as.prod) = A * (as.prod * A) * as.prod := by
            simp only [Matrix.mul_assoc]
          _ = A * (A * as.prod) * as.prod := by rw [hCA.eq]
          _ = (A * A) * (as.prod * as.prod) := by simp only [Matrix.mul_assoc]
          _ = A * as.prod := by rw [hA.isIdempotentElem, hAs.isIdempotentElem]
      · change (A * as.prod)ᴴ = A * as.prod
        rw [Matrix.conjTranspose_mul, isStarProjection_conjTranspose hAs,
          isStarProjection_conjTranspose hA, hCA.eq]

private theorem commute_syndromeFactor {N w p : ℕ} (Hout : CommutingOutputChecks N w p)
    (i j : Fin p) (b₁ b₂ : Bool) :
    Commute (if b₁ then (Hout.terms i).op else 1 - (Hout.terms i).op)
      (if b₂ then (Hout.terms j).op else 1 - (Hout.terms j).op) := by
  have h := Hout.pairwise_commute i j
  cases b₁ <;> cases b₂
  · exact (Commute.one_left _).sub_left ((Commute.one_right _).sub_right h)
  · exact (Commute.one_left _).sub_left h
  · exact (Commute.one_right _).sub_right h
  · exact h

theorem CommutingOutputChecks.postselectProj_isStarProjection {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (I : Finset (Fin p)) :
    IsStarProjection (Hout.postselectProj I) := by
  unfold CommutingOutputChecks.postselectProj
  refine list_prod_isStarProjection _ ?_ ?_
  · intro A hA
    rw [List.mem_map] at hA
    rcases hA with ⟨i, _, rfl⟩
    exact (Hout.terms i).op_isStarProjection.one_sub
  · intro A hA B hB
    rw [List.mem_map] at hA hB
    rcases hA with ⟨i, _, rfl⟩
    rcases hB with ⟨j, _, rfl⟩
    simpa using commute_syndromeFactor Hout i j false false

theorem CommutingOutputChecks.syndromeProj_isStarProjection {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (z : Fin p → Bool) :
    IsStarProjection (Hout.syndromeProj z) := by
  unfold CommutingOutputChecks.syndromeProj
  refine list_prod_isStarProjection _ ?_ ?_
  · intro A hA
    rw [List.mem_map] at hA
    rcases hA with ⟨i, _, rfl⟩
    cases z i
    · exact (Hout.terms i).op_isStarProjection.one_sub
    · exact (Hout.terms i).op_isStarProjection
  · intro A hA B hB
    rw [List.mem_map] at hA hB
    rcases hA with ⟨i, _, rfl⟩
    rcases hB with ⟨j, _, rfl⟩
    exact commute_syndromeFactor Hout i j (z i) (z j)

private theorem list_finRange_snoc :
    ∀ (m : ℕ), List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m]
  | 0 => rfl
  | m + 1 => by
      refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
      simp only [List.getElem_finRange]
      have hlt : idx < m + 2 := by simp at h1; omega
      by_cases hm : idx < m + 1
      · have hlen : idx < ((List.finRange (m + 1)).map Fin.castSucc).length := by simpa using hm
        rw [List.getElem_append_left hlen]
        simp
      · have hlen : ((List.finRange (m + 1)).map Fin.castSucc).length ≤ idx := by
          simp; omega
        rw [List.getElem_append_right hlen]
        have hidx : idx - ((List.finRange (m + 1)).map Fin.castSucc).length = 0 := by
          simp; omega
        simp only [hidx, List.getElem_cons_zero]
        apply Fin.ext; dsimp; omega

private def boolSnocEquiv (m : ℕ) : ((Fin m → Bool) × Bool) ≃ (Fin (m + 1) → Bool) where
  toFun zb i := if hi : i.val < m then zb.1 ⟨i.val, hi⟩ else zb.2
  invFun z := (fun i => z i.castSucc, z (Fin.last m))
  left_inv := by
    rintro ⟨zInit, bLast⟩
    refine Prod.ext ?_ ?_
    · funext i; simp [i.isLt]
    · simp
  right_inv := by
    intro z; funext i; dsimp
    by_cases hi : i.val < m
    · simp [hi]
    · simp [hi]
      have hEq : (Fin.last m : Fin (m + 1)) = i := by apply Fin.ext; dsimp; omega
      rw [hEq]

private theorem sum_finRange_binary_prod {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (m : ℕ) (Q : Fin m → Op α),
      (∑ z : Fin m → Bool,
        ((List.finRange m).map fun i => if z i then Q i else 1 - Q i).prod) = (1 : Op α)
  | 0, _ => by
      have hCard : Fintype.card (Fin 0 → Bool) = 1 := by simp
      rw [Fintype.sum_unique]
      rfl
  | m + 1, Q => by
      have hEqv :=
        (Fintype.sum_equiv (boolSnocEquiv m)
          (fun zb : (Fin m → Bool) × Bool =>
            let z := boolSnocEquiv m zb
            ((List.finRange (m + 1)).map fun i => if z i then Q i else 1 - Q i).prod)
          (fun z : Fin (m + 1) → Bool =>
            ((List.finRange (m + 1)).map fun i => if z i then Q i else 1 - Q i).prod)
          (fun _ => rfl)).symm
      rw [hEqv, Fintype.sum_prod_type]
      have hPair : ∀ zInit : Fin m → Bool,
          (∑ b : Bool,
            let z := boolSnocEquiv m (zInit, b)
            ((List.finRange (m + 1)).map fun i => if z i then Q i else 1 - Q i).prod) =
            ((List.finRange m).map fun i => if zInit i then Q i.castSucc else 1 - Q i.castSucc).prod := by
        intro zInit
        have hTerm : ∀ b : Bool,
            (let z := boolSnocEquiv m (zInit, b)
             ((List.finRange (m + 1)).map fun i => if z i then Q i else 1 - Q i).prod) =
              (((List.finRange m).map fun i =>
                if zInit i then Q i.castSucc else 1 - Q i.castSucc).prod) *
                (if b then Q (Fin.last m) else 1 - Q (Fin.last m)) := by
          intro b
          dsimp only
          rw [list_finRange_snoc m, List.map_append, List.map_map, List.map_singleton,
            List.prod_append, List.prod_singleton]
          congr 1
          · congr 1
            refine List.map_congr_left fun i _ => ?_
            have hCast : boolSnocEquiv m (zInit, b) i.castSucc = zInit i := by
              dsimp [boolSnocEquiv]
              exact dite_eq_left i.isLt
            dsimp [Function.comp]
            rw [hCast]
          · have hLast : boolSnocEquiv m (zInit, b) (Fin.last m) = b := by
              dsimp [boolSnocEquiv]
              exact dite_eq_right (Nat.lt_irrefl m)
            rw [hLast]
        simp only [hTerm, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, ← mul_add]
        have hAdd : Q (Fin.last m) + (1 - Q (Fin.last m)) = 1 := add_sub_cancel _ _
        rw [hAdd, mul_one]
      simp only [hPair]
      exact sum_finRange_binary_prod m (fun i => Q i.castSucc)

theorem CommutingOutputChecks.sum_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) :
    (∑ z : Fin p → Bool, Hout.syndromeProj z) = (1 : Op (OutBasis N)) :=
  sum_finRange_binary_prod p (fun i => (Hout.terms i).op)

private theorem syndromeFactor_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (i : Fin p) (b : Bool) (z : Fin p → Bool) :
    (if b then (Hout.terms i).op else 1 - (Hout.terms i).op) * Hout.syndromeProj z =
      if b = z i then Hout.syndromeProj z else 0 := by
  let f : Fin p → Op (OutBasis N) := fun j =>
    if z j then (Hout.terms j).op else 1 - (Hout.terms j).op
  let A : Op (OutBasis N) := if b then (Hout.terms i).op else 1 - (Hout.terms i).op
  obtain ⟨xsL, xsR, hSplit⟩ := List.append_of_mem (List.mem_finRange i)
  have hCA : Commute A ((xsL.map f).prod) := by
    refine Commute.list_prod_right _ _ fun B hB => ?_
    rw [List.mem_map] at hB
    rcases hB with ⟨j, _, rfl⟩
    exact commute_syndromeFactor Hout i j b (z j)
  have hSyn : Hout.syndromeProj z = (xsL.map f).prod * (f i * (xsR.map f).prod) := by
    unfold CommutingOutputChecks.syndromeProj
    change ((List.finRange p).map f).prod = _
    rw [hSplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons]
  change A * Hout.syndromeProj z = _
  rw [hSyn]
  have hPull :
      A * ((xsL.map f).prod * (f i * (xsR.map f).prod)) =
        (xsL.map f).prod * ((A * f i) * (xsR.map f).prod) := by
    calc
      A * ((xsL.map f).prod * (f i * (xsR.map f).prod))
          = (A * (xsL.map f).prod) * (f i * (xsR.map f).prod) := by simp only [Matrix.mul_assoc]
      _ = ((xsL.map f).prod * A) * (f i * (xsR.map f).prod) := by rw [hCA.eq]
      _ = (xsL.map f).prod * ((A * f i) * (xsR.map f).prod) := by simp only [Matrix.mul_assoc]
  rw [hPull]
  have hP := (Hout.terms i).op_isStarProjection
  have hIdem : (Hout.terms i).op * (Hout.terms i).op = (Hout.terms i).op := hP.isIdempotentElem
  have hIdemSub : (1 - (Hout.terms i).op) * (1 - (Hout.terms i).op) = 1 - (Hout.terms i).op :=
    hP.one_sub.isIdempotentElem
  cases hb : b <;> cases hzi : z i
  · dsimp [A, f]
    rw [hb, hzi]
    simp [hIdemSub]
  · dsimp [A, f]
    rw [hb, hzi]
    have h0 : (1 - (Hout.terms i).op) * (Hout.terms i).op = 0 := by
      rw [sub_mul, one_mul, hIdem, sub_self]
    simp [h0]
  · dsimp [A, f]
    rw [hb, hzi]
    have h0 : (Hout.terms i).op * (1 - (Hout.terms i).op) = 0 := by
      rw [mul_sub, mul_one, hIdem, sub_self]
    simp [h0]
  · dsimp [A, f]
    rw [hb, hzi]
    simp [hIdem]

theorem CommutingOutputChecks.term_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (i : Fin p) (z : Fin p → Bool) :
    (Hout.terms i).op * Hout.syndromeProj z =
      if z i = true then Hout.syndromeProj z else 0 := by
  have h := syndromeFactor_mul_syndromeProj Hout i true z
  cases hzi : z i <;> simpa [hzi] using h

theorem CommutingOutputChecks.one_sub_term_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (i : Fin p) (z : Fin p → Bool) :
    (1 - (Hout.terms i).op) * Hout.syndromeProj z =
      if z i = false then Hout.syndromeProj z else 0 := by
  have h := syndromeFactor_mul_syndromeProj Hout i false z
  cases hzi : z i <;> simpa [hzi] using h

private theorem list_one_sub_prod_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (z : Fin p → Bool) :
    ∀ (L : List (Fin p)),
      ((L.map fun i => 1 - (Hout.terms i).op).prod) * Hout.syndromeProj z =
        if (∀ i ∈ L, z i = false) then Hout.syndromeProj z else 0
  | [] => by simp
  | i :: is => by
      rw [List.map_cons, List.prod_cons, Matrix.mul_assoc,
        list_one_sub_prod_mul_syndromeProj Hout z is]
      by_cases his : ∀ j ∈ is, z j = false
      · rw [ite_eq_left his, Hout.one_sub_term_mul_syndromeProj]
        by_cases hi : z i = false
        · have hall : ∀ j ∈ i :: is, z j = false := by
            intro j hj
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact hi
            · exact his j hj'
          rw [ite_eq_left hi, ite_eq_left hall]
        · have hnot : ¬ (∀ j ∈ i :: is, z j = false) := fun hall => hi (hall i List.mem_cons_self)
          rw [ite_eq_right hi, ite_eq_right hnot]
      · have hnot : ¬ (∀ j ∈ i :: is, z j = false) :=
          fun hall => his fun j hj => hall j (List.mem_cons_of_mem i hj)
        rw [ite_eq_right his, mul_zero, ite_eq_right hnot]

theorem CommutingOutputChecks.postselectProj_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (I : Finset (Fin p)) (z : Fin p → Bool) :
    Hout.postselectProj I * Hout.syndromeProj z =
      if (∀ i ∈ I, z i = false) then Hout.syndromeProj z else 0 := by
  unfold CommutingOutputChecks.postselectProj
  rw [list_one_sub_prod_mul_syndromeProj]
  have hEquiv : (∀ i ∈ I.sort (· ≤ ·), z i = false) ↔ (∀ i ∈ I, z i = false) := by
    simp only [Finset.mem_sort]
  by_cases h : ∀ i ∈ I, z i = false
  · rw [ite_eq_left (hEquiv.mpr h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (hEquiv.mp h')), ite_eq_right h]

theorem CommutingOutputChecks.syndromeProj_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (z₁ z₂ : Fin p → Bool) :
    Hout.syndromeProj z₁ * Hout.syndromeProj z₂ =
      if z₁ = z₂ then Hout.syndromeProj z₁ else 0 := by
  by_cases hEq : z₁ = z₂
  · subst hEq
    rw [ite_eq_left rfl]
    exact (Hout.syndromeProj_isStarProjection z₁).isIdempotentElem
  · rw [ite_eq_right hEq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hEq
    let f₁ : Fin p → Op (OutBasis N) := fun j =>
      if z₁ j then (Hout.terms j).op else 1 - (Hout.terms j).op
    obtain ⟨xsL, xsR, hSplit⟩ := List.append_of_mem (List.mem_finRange i₀)
    have hSyn₁ : Hout.syndromeProj z₁ = ((xsL.map f₁).prod * (xsR.map f₁).prod) * f₁ i₀ := by
      have hCR : Commute (f₁ i₀) ((xsR.map f₁).prod) := by
        refine Commute.list_prod_right _ _ fun B hB => ?_
        rw [List.mem_map] at hB
        rcases hB with ⟨j, _, rfl⟩
        exact commute_syndromeFactor Hout i₀ j (z₁ i₀) (z₁ j)
      unfold CommutingOutputChecks.syndromeProj
      change ((List.finRange p).map f₁).prod = _
      rw [hSplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
        hCR.eq, Matrix.mul_assoc]
    rw [hSyn₁, Matrix.mul_assoc]
    have hFactor0 : f₁ i₀ * Hout.syndromeProj z₂ = 0 := by
      dsimp [f₁]
      rw [syndromeFactor_mul_syndromeProj, ite_eq_right hi₀]
    rw [hFactor0, mul_zero]

theorem CommutingOutputChecks.acceptSubspaceProj_isStarProjection {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (ε : ℝ) :
    IsStarProjection (Hout.acceptSubspaceProj ε) := by
  refine ⟨?_, ?_⟩
  · change Hout.acceptSubspaceProj ε * Hout.acceptSubspaceProj ε = Hout.acceptSubspaceProj ε
    unfold CommutingOutputChecks.acceptSubspaceProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z₁ _ => ?_
    by_cases hz₁ : (syndromeWeight z₁ : ℝ) ≤ ε * (p : ℝ)
    · rw [ite_eq_left hz₁, Finset.mul_sum, Finset.sum_eq_single z₁]
      · rw [ite_eq_left hz₁, Hout.syndromeProj_mul_syndromeProj, ite_eq_left rfl]
      · intro z₂ _ hne
        by_cases hz₂ : (syndromeWeight z₂ : ℝ) ≤ ε * (p : ℝ)
        · rw [ite_eq_left hz₂, Hout.syndromeProj_mul_syndromeProj, ite_eq_right hne.symm]
        · rw [ite_eq_right hz₂, mul_zero]
      · intro habs; exact (habs (mem_univ z₁)).elim
    · rw [ite_eq_right hz₁, zero_mul]
  · change (Hout.acceptSubspaceProj ε)ᴴ = Hout.acceptSubspaceProj ε
    unfold CommutingOutputChecks.acceptSubspaceProj
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : (syndromeWeight z : ℝ) ≤ ε * (p : ℝ)
    · rw [ite_eq_left hz, isStarProjection_conjTranspose (Hout.syndromeProj_isStarProjection z)]
    · simp [hz]

theorem CommutingOutputChecks.hamiltonian_mul_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (z : Fin p → Bool) :
    Hout.hamiltonian * Hout.syndromeProj z =
      (syndromeWeight z : ℂ) • Hout.syndromeProj z := by
  unfold CommutingOutputChecks.hamiltonian syndromeWeight
  rw [Finset.sum_mul]
  simp only [Hout.term_mul_syndromeProj]
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]

/-! ### Parent-term commutation with boundary postselection and active-gate counting -/

/-- Set of physical output wires in `Column (2D + 1)` touched by the selected checks `I`. -/
def selectedOutputWires {N w p : ℕ} (Hout : CommutingOutputChecks N w p)
    (I : Finset (Fin p)) : Finset (Fin N) :=
  I.biUnion fun i => (Hout.terms i).wires

theorem selectedOutputWires_card_le {N w p : ℕ} (Hout : CommutingOutputChecks N w p)
    (I : Finset (Fin p)) :
    (selectedOutputWires Hout I).card ≤ I.card * w := by
  unfold selectedOutputWires
  calc
    (I.biUnion fun i => (Hout.terms i).wires).card
        ≤ ∑ i ∈ I, ((Hout.terms i).wires).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, w := Finset.sum_le_sum fun i _ => (Hout.terms i).card_le
    _ = I.card * w := by simp

theorem liftBulk_commute_liftOut {D N : ℕ} (B : Op (BulkBasis D N)) (M : Op (OutBasis N)) :
    Commute (liftBulk B) (liftOut D M) := by
  change (B ⊗ₖ (1 : Op (OutBasis N))) * ((1 : Op (BulkBasis D N)) ⊗ₖ M) =
    ((1 : Op (BulkBasis D N)) ⊗ₖ M) * (B ⊗ₖ (1 : Op (OutBasis N)))
  rw [TruthMines.Core.kronecker_mul_kronecker, TruthMines.Core.kronecker_mul_kronecker,
    mul_one, one_mul, one_mul, mul_one]

theorem inputParentTerm_commute_liftOut {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (chk : LocalInputCheck N) (M : Op (OutBasis N)) :
    Commute (inputParentTerm hD δ chk) (liftOut D M) :=
  liftBulk_commute_liftOut _ M

theorem bulkPropTerm_commute_liftOut {D N : ℕ} (δ : InjectivityMap D N)
    (ℓ : Fin D) (hℓ : ℓ.val + 1 < D) (g : LayerGate N) (M : Op (OutBasis N)) :
    Commute (bulkPropTerm δ ℓ hℓ g) (liftOut D M) :=
  liftBulk_commute_liftOut _ M

theorem lastPropTerm_commute_liftOut_lift_of_disjoint {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (g : LayerGate N) {T : Finset (Fin N)}
    (hDisj : Disjoint g.wires T) (U : Op (On T)) :
    Commute (lastPropTerm hD δ g) (liftOut D (Kitaev.lift T U)) := by
  classical
  obtain ⟨R, hR⟩ := disjoint_lift_eq_reindex_one_kronecker hDisj.symm U
  let ℓL : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
  let E := splitPEPSLastLayer hD g.wires
  let M₂ : Op (({loc // loc ∉ layerLocs ℓL g.wires} → EPRSite) × Off g.wires) :=
    (1 : Op ({loc // loc ∉ layerLocs ℓL g.wires} → EPRSite)) ⊗ₖ R
  have hLiftOut :
      liftOut D (Kitaev.lift T U) =
        Matrix.reindex E.symm E.symm ((1 : Op (EPROn g.wires × On g.wires)) ⊗ₖ M₂) := by
    rw [hR]
    ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩
    simp only [liftOut, Matrix.kroneckerMap_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Matrix.one_apply, E, splitPEPSLastLayer, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.prodProdProdComm_apply, M₂]
    by_cases hb : b₁ = b₂
    · subst hb
      simp
    · have hsp : splitBulkSingleLayer ℓL g.wires b₁ ≠ splitBulkSingleLayer ℓL g.wires b₂ :=
        fun h => hb ((splitBulkSingleLayer ℓL g.wires).injective h)
      by_cases h1 : (splitBulkSingleLayer ℓL g.wires b₁).1 =
          (splitBulkSingleLayer ℓL g.wires b₂).1
      · have h2 : (splitBulkSingleLayer ℓL g.wires b₁).2 ≠
            (splitBulkSingleLayer ℓL g.wires b₂).2 := fun h2 => hsp (Prod.ext h1 h2)
        dsimp [ℓL] at h1 h2
        simp [hb, h1, h2]
      · dsimp [ℓL] at h1
        simp [hb, h1]
  change lastPropTerm hD δ g * liftOut D (Kitaev.lift T U) =
    liftOut D (Kitaev.lift T U) * lastPropTerm hD δ g
  rw [hLiftOut]
  unfold lastPropTerm Kitaev.inflate
  dsimp only
  change Matrix.reindex E.symm E.symm (_ ⊗ₖ 1) * Matrix.reindex E.symm E.symm (1 ⊗ₖ M₂) =
    Matrix.reindex E.symm E.symm (1 ⊗ₖ M₂) * Matrix.reindex E.symm E.symm (_ ⊗ₖ 1)
  rw [reindex_mul_reindex, reindex_mul_reindex, TruthMines.Core.kronecker_mul_kronecker,
    TruthMines.Core.kronecker_mul_kronecker, mul_one, one_mul, one_mul, mul_one]

theorem lastPropTerm_commute_postselectProj_of_disjoint {D N w p : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (g : LayerGate N) (Hout : CommutingOutputChecks N w p)
    (I : Finset (Fin p)) (hDisj : Disjoint g.wires (selectedOutputWires Hout I)) :
    Commute (lastPropTerm hD δ g) (liftOut D (Hout.postselectProj I)) := by
  have hList : ∀ (L : List (Fin p)),
      (∀ i ∈ L, i ∈ I) →
      Commute (lastPropTerm hD δ g)
        (liftOut D ((L.map fun i => 1 - (Hout.terms i).op).prod)) := by
    intro L
    induction L with
    | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, liftOut_one]
        exact Commute.one_right _
    | cons i is ih =>
        intro hSub
        rw [List.map_cons, List.prod_cons, liftOut_mul]
        have hi : i ∈ I := hSub i List.mem_cons_self
        have hSubWires : (Hout.terms i).wires ⊆ selectedOutputWires Hout I :=
          Finset.subset_biUnion_of_mem (fun j => (Hout.terms j).wires) hi
        have hDisjI : Disjoint g.wires (Hout.terms i).wires :=
          Finset.disjoint_of_subset_right hSubWires hDisj
        have hCommTerm : Commute (lastPropTerm hD δ g) (liftOut D (Hout.terms i).op) :=
          lastPropTerm_commute_liftOut_lift_of_disjoint hD δ g hDisjI (Hout.terms i).localOp
        have hCommFactor : Commute (lastPropTerm hD δ g) (liftOut D (1 - (Hout.terms i).op)) := by
          rw [liftOut_sub, liftOut_one]
          exact (Commute.one_right _).sub_right hCommTerm
        exact hCommFactor.mul_right (ih fun j hj => hSub j (List.mem_cons_of_mem i hj))
  unfold CommutingOutputChecks.postselectProj
  exact hList (I.sort (· ≤ ·)) fun i hi => (Finset.mem_sort (· ≤ ·)).mp hi

/-- Exact number of local terms in `parentHamiltonian hD δ F C` that do not annihilate `Ψ`
(`arXiv:2309.16475v2`, Section 4.1 / Theorem 4.4 combinatorial violation count). -/
def violatedParentTerms {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (F : InputCheckFamily N) (C : PEPSCircuit D N) (Ψ : PEPSBasis D N → ℂ) : ℕ :=
  (univ.filter fun s : Fin F.numChecks =>
    inputParentTerm hD δ (F.checks s) *ᵥ Ψ ≠ 0).card +
  ∑ ℓ : Fin D,
    (univ.filter fun i : Fin (C ℓ).numGates =>
      layerPropTerm hD δ C ℓ i *ᵥ Ψ ≠ 0).card

theorem card_nonDisjoint_gates_le {N : ℕ} (L : CircuitLayer N) (S : Finset (Fin N)) :
    (univ.filter fun i : Fin L.numGates => ¬ Disjoint (L.gates i).wires S).card ≤ S.card := by
  let active := univ.filter fun i : Fin L.numGates => ¬ Disjoint (L.gates i).wires S
  have hOneLe : ∀ i ∈ active, 1 ≤ ((L.gates i).wires ∩ S).card := by
    intro i hi
    have hnd : ¬ Disjoint (L.gates i).wires S := (Finset.mem_filter.mp hi).2
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨j, hj1, hj2⟩
    exact Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨hj1, hj2⟩⟩
  have hPairwise :
      (active : Set (Fin L.numGates)).PairwiseDisjoint fun i => (L.gates i).wires ∩ S := by
    intro i₁ _ i₂ _ hne
    exact (L.pairwise_disjoint hne).mono Finset.inter_subset_left Finset.inter_subset_left
  calc
    active.card = ∑ _i ∈ active, 1 := by simp
    _ ≤ ∑ i ∈ active, ((L.gates i).wires ∩ S).card := Finset.sum_le_sum hOneLe
    _ = (active.biUnion fun i => (L.gates i).wires ∩ S).card :=
          (Finset.card_biUnion hPairwise).symm
    _ ≤ S.card := by
          refine Finset.card_le_card ?_
          intro j hj
          rcases Finset.mem_biUnion.mp hj with ⟨i, _, hij⟩
          exact (Finset.mem_inter.mp hij).2

/-! ## Part 2: Universal `δ`-independent boundary postselection collapse (`Theorem 1`) -/

/-- Normalized boundary-postselected pure state
`Ψ_post = (I_bulk ⊗ Π_I) Ψ₀ / ‖(I_bulk ⊗ Π_I) Ψ₀‖` on `PEPSBasis D N`. -/
def postselectState {D N w p : ℕ} (Hout : CommutingOutputChecks N w p)
    (I : Finset (Fin p)) (Ψ₀ : PEPSBasis D N → ℂ) : PEPSBasis D N → ℂ :=
  normalizeVec ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀)

theorem energy_normalizeVec {α : Type*} [Fintype α] (M : Op α) {v : α → ℂ}
    (hv : 0 < Kitaev.vectorNormSq v) :
    Kitaev.energy M (normalizeVec v) = Kitaev.energy M v / Kitaev.vectorNormSq v := by
  unfold normalizeVec
  set r : ℝ := (Real.sqrt (Kitaev.vectorNormSq v))⁻¹
  have hC : r • v = (r : ℂ) • v := by funext x; simp [Complex.real_smul]
  have hScale : Kitaev.energy M (r • v) = r ^ 2 * Kitaev.energy M v := by
    unfold Kitaev.energy Kitaev.overlap dotProduct
    rw [hC, Matrix.mulVec_smul]
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
    have hsr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [hsr]
    have hPull :
        (∑ x : α, (r : ℂ) * star (v x) * ((r : ℂ) * (M *ᵥ v) x)) =
          ((r ^ 2 : ℝ) : ℂ) * ∑ x : α, star (v x) * (M *ᵥ v) x := by
      rw [Complex.ofReal_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hPull, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hScale]
  have hr2 : r ^ 2 = (Kitaev.vectorNormSq v)⁻¹ := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt (le_of_lt hv)]
  rw [hr2, div_eq_inv_mul]

theorem postselectState_parent_bounds {D N w p : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N)
    (Hout : CommutingOutputChecks N w p) (I : Finset (Fin p))
    {Ψ₀ : PEPSBasis D N → ℂ}
    (hKer : parentHamiltonian hD δ F C *ᵥ Ψ₀ = 0)
    (hSurv : 0 < Kitaev.vectorNormSq ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀)) :
    let Ψpost := postselectState Hout I Ψ₀
    Kitaev.vectorNormSq Ψpost = 1 ∧
      inputParentHamiltonian hD δ F *ᵥ Ψpost = 0 ∧
      Kitaev.energy (inputParentHamiltonian hD δ F) Ψpost = 0 ∧
      (∀ ℓ : Fin D, ℓ.val + 1 < D →
        layerPropHamiltonian hD δ C ℓ *ᵥ Ψpost = 0 ∧
          Kitaev.energy (layerPropHamiltonian hD δ C ℓ) Ψpost = 0) ∧
      violatedParentTerms hD δ F C Ψpost ≤ I.card * w ∧
      Kitaev.energy (parentHamiltonian hD δ F C) Ψpost ≤ (I.card * w : ℝ) := by
  intro Ψpost
  have hNorm : Kitaev.vectorNormSq Ψpost = 1 := normalizeVec_vectorNormSq hSurv
  have hParentE0 : Kitaev.energy (parentHamiltonian hD δ F C) Ψ₀ = 0 := by
    simp [Kitaev.energy, Kitaev.overlap, hKer]
  unfold parentHamiltonian at hParentE0
  rw [energy_add_eq] at hParentE0
  have hInE0 : Kitaev.energy (inputParentHamiltonian hD δ F) Ψ₀ = 0 := by
    have h1 := posSemidef_energy_nonneg (inputParentHamiltonian_posSemidef hD δ F) Ψ₀
    have h2 := posSemidef_energy_nonneg
      (Matrix.posSemidef_sum univ fun ℓ _ => layerPropHamiltonian_posSemidef hD δ C ℓ) Ψ₀
    linarith
  have hPropSumE0 : Kitaev.energy (∑ ℓ : Fin D, layerPropHamiltonian hD δ C ℓ) Ψ₀ = 0 := by
    have h1 := posSemidef_energy_nonneg (inputParentHamiltonian_posSemidef hD δ F) Ψ₀
    linarith
  have hInTerm0 : ∀ s : Fin F.numChecks, inputParentTerm hD δ (F.checks s) *ᵥ Ψ₀ = 0 := by
    intro s
    rw [← posSemidef_energy_eq_zero_iff (inputParentTerm_posSemidef_le_one hD δ (F.checks s)).1]
    unfold inputParentHamiltonian at hInE0
    rw [Kitaev.energy_sum] at hInE0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun s' _ =>
      posSemidef_energy_nonneg (inputParentTerm_posSemidef_le_one hD δ (F.checks s')).1 Ψ₀).mp
      hInE0 s (mem_univ s)
  have hLayerE0 : ∀ ℓ : Fin D, Kitaev.energy (layerPropHamiltonian hD δ C ℓ) Ψ₀ = 0 := by
    intro ℓ
    rw [Kitaev.energy_sum] at hPropSumE0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun ℓ' _ =>
      posSemidef_energy_nonneg (layerPropHamiltonian_posSemidef hD δ C ℓ') Ψ₀).mp
      hPropSumE0 ℓ (mem_univ ℓ)
  have hPropTerm0 : ∀ (ℓ : Fin D) (i : Fin (C ℓ).numGates),
      layerPropTerm hD δ C ℓ i *ᵥ Ψ₀ = 0 := by
    intro ℓ i
    rw [← posSemidef_energy_eq_zero_iff (layerPropTerm_posSemidef_le_one hD δ C ℓ i).1]
    have hLE := hLayerE0 ℓ
    unfold layerPropHamiltonian at hLE
    rw [Kitaev.energy_sum] at hLE
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
      posSemidef_energy_nonneg (layerPropTerm_posSemidef_le_one hD δ C ℓ i').1 Ψ₀).mp
      hLE i (mem_univ i)
  have hSmulZero : ∀ {M : Op (PEPSBasis D N)},
      M *ᵥ ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀) = 0 → M *ᵥ Ψpost = 0 := by
    intro M h0
    dsimp [Ψpost, postselectState, normalizeVec]
    set r : ℝ := (Real.sqrt (Kitaev.vectorNormSq ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀)))⁻¹
    have hC : r • ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀) =
        (r : ℂ) • ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀) := by
      funext x; simp [Complex.real_smul]
    rw [hC, Matrix.mulVec_smul, h0, smul_zero]
  have hInPost : ∀ s : Fin F.numChecks, inputParentTerm hD δ (F.checks s) *ᵥ Ψpost = 0 := by
    intro s
    refine hSmulZero ?_
    rw [Matrix.mulVec_mulVec, (inputParentTerm_commute_liftOut hD δ (F.checks s) _).eq,
      ← Matrix.mulVec_mulVec, hInTerm0 s, Matrix.mulVec_zero]
  have hInHam0 : inputParentHamiltonian hD δ F *ᵥ Ψpost = 0 := by
    unfold inputParentHamiltonian
    rw [Matrix.sum_mulVec]
    exact Finset.sum_eq_zero fun s _ => hInPost s
  have hBulkPost : ∀ (ℓ : Fin D), ℓ.val + 1 < D → ∀ i : Fin (C ℓ).numGates,
      layerPropTerm hD δ C ℓ i *ᵥ Ψpost = 0 := by
    intro ℓ hℓ i
    refine hSmulZero ?_
    have hEq : layerPropTerm hD δ C ℓ i = bulkPropTerm δ ℓ hℓ ((C ℓ).gates i) := by
      unfold layerPropTerm; exact dite_eq_left hℓ
    have h0 := hPropTerm0 ℓ i
    rw [hEq] at h0 ⊢
    rw [Matrix.mulVec_mulVec, (bulkPropTerm_commute_liftOut δ ℓ hℓ ((C ℓ).gates i) _).eq,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hBulkHam0 : ∀ ℓ : Fin D, ℓ.val + 1 < D →
      layerPropHamiltonian hD δ C ℓ *ᵥ Ψpost = 0 ∧
        Kitaev.energy (layerPropHamiltonian hD δ C ℓ) Ψpost = 0 := by
    intro ℓ hℓ
    have hK : layerPropHamiltonian hD δ C ℓ *ᵥ Ψpost = 0 := by
      unfold layerPropHamiltonian
      rw [Matrix.sum_mulVec]
      exact Finset.sum_eq_zero fun i _ => hBulkPost ℓ hℓ i
    exact ⟨hK, (posSemidef_energy_eq_zero_iff (layerPropHamiltonian_posSemidef hD δ C ℓ) _).mpr hK⟩
  let ℓL : Fin D := ⟨D - 1, Nat.sub_lt hD Nat.one_pos⟩
  have hLastDisj0 : ∀ i : Fin (C ℓL).numGates,
      Disjoint ((C ℓL).gates i).wires (selectedOutputWires Hout I) →
        layerPropTerm hD δ C ℓL i *ᵥ Ψpost = 0 := by
    intro i hDisj
    refine hSmulZero ?_
    have hnot : ¬ (ℓL.val + 1 < D) := by dsimp [ℓL]; omega
    have hEq : layerPropTerm hD δ C ℓL i = lastPropTerm hD δ ((C ℓL).gates i) := by
      unfold layerPropTerm; exact dite_eq_right hnot
    have h0 := hPropTerm0 ℓL i
    rw [hEq] at h0 ⊢
    rw [Matrix.mulVec_mulVec,
      (lastPropTerm_commute_postselectProj_of_disjoint hD δ ((C ℓL).gates i) Hout I hDisj).eq,
      ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  have hViolIn : (univ.filter fun s : Fin F.numChecks =>
      inputParentTerm hD δ (F.checks s) *ᵥ Ψpost ≠ 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro s _; exact not_not.mpr (hInPost s)
  have hViolBulk : ∀ ℓ : Fin D, ℓ ≠ ℓL →
      (univ.filter fun i : Fin (C ℓ).numGates =>
        layerPropTerm hD δ C ℓ i *ᵥ Ψpost ≠ 0) = ∅ := by
    intro ℓ hne
    have hlt : ℓ.val + 1 < D := by
      have h1 := ℓ.isLt
      have h2 : ℓ.val ≠ D - 1 := fun hEq => hne (Fin.ext hEq)
      omega
    rw [Finset.filter_eq_empty_iff]
    intro i _; exact not_not.mpr (hBulkPost ℓ hlt i)
  have hViolLastSub :
      (univ.filter fun i : Fin (C ℓL).numGates =>
        layerPropTerm hD δ C ℓL i *ᵥ Ψpost ≠ 0) ⊆
        (univ.filter fun i : Fin (C ℓL).numGates =>
          ¬ Disjoint ((C ℓL).gates i).wires (selectedOutputWires Hout I)) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨mem_univ i, fun hDisj => hi.2 (hLastDisj0 i hDisj)⟩
  have hViolCount : violatedParentTerms hD δ F C Ψpost ≤ I.card * w := by
    unfold violatedParentTerms
    rw [hViolIn, Finset.card_empty, zero_add, Finset.sum_eq_single ℓL]
    · calc
        (univ.filter fun i : Fin (C ℓL).numGates =>
          layerPropTerm hD δ C ℓL i *ᵥ Ψpost ≠ 0).card
            ≤ (univ.filter fun i : Fin (C ℓL).numGates =>
                ¬ Disjoint ((C ℓL).gates i).wires (selectedOutputWires Hout I)).card :=
              Finset.card_le_card hViolLastSub
        _ ≤ (selectedOutputWires Hout I).card :=
              card_nonDisjoint_gates_le (C ℓL) (selectedOutputWires Hout I)
        _ ≤ I.card * w := selectedOutputWires_card_le Hout I
    · intro ℓ _ hne; rw [hViolBulk ℓ hne, Finset.card_empty]
    · intro habs; exact (habs (mem_univ ℓL)).elim
  have hEnergyBound :
      Kitaev.energy (parentHamiltonian hD δ F C) Ψpost ≤
        (violatedParentTerms hD δ F C Ψpost : ℝ) := by
    unfold parentHamiltonian violatedParentTerms
    rw [energy_add_eq,
      (posSemidef_energy_eq_zero_iff (inputParentHamiltonian_posSemidef hD δ F) _).mpr hInHam0,
      zero_add, hViolIn, Finset.card_empty, zero_add,
      Kitaev.energy_sum, Nat.cast_sum]
    refine Finset.sum_le_sum fun ℓ _ => ?_
    unfold layerPropHamiltonian
    rw [Kitaev.energy_sum]
    let violℓ := univ.filter fun i : Fin (C ℓ).numGates =>
      layerPropTerm hD δ C ℓ i *ᵥ Ψpost ≠ 0
    have hSplitSum :
        (∑ i : Fin (C ℓ).numGates, Kitaev.energy (layerPropTerm hD δ C ℓ i) Ψpost) =
          ∑ i ∈ violℓ, Kitaev.energy (layerPropTerm hD δ C ℓ i) Ψpost := by
      symm
      refine Finset.sum_subset (Finset.subset_univ violℓ) fun i _ hiNot => ?_
      have h0 : layerPropTerm hD δ C ℓ i *ᵥ Ψpost = 0 := by
        by_contra hne
        exact hiNot (Finset.mem_filter.mpr ⟨mem_univ i, hne⟩)
      exact (posSemidef_energy_eq_zero_iff (layerPropTerm_posSemidef_le_one hD δ C ℓ i).1 _).mpr h0
    rw [hSplitSum]
    calc
      (∑ i ∈ violℓ, Kitaev.energy (layerPropTerm hD δ C ℓ i) Ψpost)
          ≤ ∑ _i ∈ violℓ, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle :=
              energy_le_vectorNormSq_of_le_one (layerPropTerm_posSemidef_le_one hD δ C ℓ i).2 Ψpost
            rwa [hNorm] at hle
      _ = (violℓ.card : ℝ) := by simp
  refine ⟨hNorm, hInHam0,
    (posSemidef_energy_eq_zero_iff (inputParentHamiltonian_posSemidef hD δ F) _).mpr hInHam0,
    hBulkHam0, hViolCount, hEnergyBound.trans ?_⟩
  exact_mod_cast hViolCount

theorem CommutingOutputChecks.postselectProj_eq_sum_syndromeProj {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (I : Finset (Fin p)) :
    Hout.postselectProj I =
      ∑ z : Fin p → Bool, if (∀ i ∈ I, z i = false) then Hout.syndromeProj z else 0 := by
  calc
    Hout.postselectProj I = Hout.postselectProj I * 1 := (mul_one _).symm
    _ = Hout.postselectProj I * ∑ z : Fin p → Bool, Hout.syndromeProj z := by
          rw [Hout.sum_syndromeProj]
    _ = ∑ z : Fin p → Bool, if (∀ i ∈ I, z i = false) then Hout.syndromeProj z else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => Hout.postselectProj_mul_syndromeProj I z

theorem CommutingOutputChecks.postselectProj_univ_eq_acceptZero {N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) :
    Hout.postselectProj univ = Hout.acceptSubspaceProj 0 := by
  rw [Hout.postselectProj_eq_sum_syndromeProj univ]
  unfold CommutingOutputChecks.acceptSubspaceProj
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [zero_mul]
  have hIff : (∀ i ∈ (univ : Finset (Fin p)), z i = false) ↔ (syndromeWeight z : ℝ) ≤ 0 := by
    have hNat : (syndromeWeight z : ℝ) ≤ 0 ↔ syndromeWeight z = 0 := by
      constructor
      · intro h
        have h' : syndromeWeight z ≤ 0 := by exact_mod_cast h
        omega
      · intro h; simp [h]
    rw [hNat]
    unfold syndromeWeight
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i _; rw [h i (mem_univ i)]; decide
    · intro h i hi
      have hne := h hi
      cases hzi : z i
      · rfl
      · exact (hne hzi).elim
  by_cases h : ∀ i ∈ (univ : Finset (Fin p)), z i = false
  · rw [ite_eq_left h, ite_eq_left (hIff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hIff.mpr h'))]

/-- **Exact-Zero Output Postselection Collapse (`Theorem 1a`)**:
When `Ψ₀ ∈ ker(H_parent)` has nonzero overlap `0 < acceptOutputWeight Hout 0 Ψ₀` with `ker(H_out)`,
postselecting on all `p` commuting `w`-local output checks (`I = univ`) yields a normalized
`(p * w)`-combinatorial state `Ψ_post` with exact zero output penalty `⟨H_out⟩ = 0` and parent
energy `≤ p * w`, uniformly across all location-varying `δ : InjectivityMap D N`. -/
theorem boundary_postselection_exact_zero {D N w p : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N)
    (Hout : CommutingOutputChecks N w p)
    {Ψ₀ : PEPSBasis D N → ℂ}
    (hKer : parentHamiltonian hD δ F C *ᵥ Ψ₀ = 0)
    (hs₀ : 0 < acceptOutputWeight Hout 0 Ψ₀) :
    let Ψpost := postselectState Hout univ Ψ₀
    Kitaev.vectorNormSq Ψpost = 1 ∧
      violatedParentTerms hD δ F C Ψpost ≤ p * w ∧
      Kitaev.energy (parentHamiltonian hD δ F C) Ψpost ≤ (p * w : ℝ) ∧
      Kitaev.energy Hout.onPEPS Ψpost = 0 ∧
      ∀ ε' : ℝ, 0 ≤ ε' → acceptOutputWeight Hout ε' Ψpost = 1 := by
  intro Ψpost
  have hProjUniv : IsStarProjection (liftOut D (Hout.postselectProj univ)) :=
    liftOut_isStarProjection D (Hout.postselectProj_isStarProjection univ)
  have hSurvEq :
      Kitaev.vectorNormSq ((liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀) =
        acceptOutputWeight Hout 0 Ψ₀ := by
    rw [← isStarProjection_energy_eq_normSq hProjUniv, Hout.postselectProj_univ_eq_acceptZero]
    rfl
  have hSurv : 0 < Kitaev.vectorNormSq ((liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀) := by
    rwa [hSurvEq]
  obtain ⟨hNorm, _, _, _, hViol, hParE⟩ :=
    postselectState_parent_bounds hD δ F C Hout univ hKer hSurv
  simp only [Finset.card_univ, Fintype.card_fin] at hViol hParE
  have hHamZero : Hout.hamiltonian * Hout.postselectProj univ = 0 := by
    rw [Hout.postselectProj_eq_sum_syndromeProj univ, Finset.mul_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : ∀ i ∈ (univ : Finset (Fin p)), z i = false
    · rw [ite_eq_left hz, Hout.hamiltonian_mul_syndromeProj]
      have hw0 : syndromeWeight z = 0 := by
        unfold syndromeWeight
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi; rw [hz i hi]; decide
      simp [hw0]
    · rw [ite_eq_right hz, mul_zero]
  have hOutE0 : Kitaev.energy Hout.onPEPS Ψpost = 0 := by
    dsimp [Ψpost, postselectState]
    rw [energy_normalizeVec _ hSurv]
    have hNum0 : Hout.onPEPS *ᵥ ((liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀) = 0 := by
      unfold CommutingOutputChecks.onPEPS
      rw [Matrix.mulVec_mulVec, ← liftOut_mul, hHamZero, ← Matrix.zero_mul (1 : Op (OutBasis N))]
      have hZ : liftOut D (0 * (1 : Op (OutBasis N))) = 0 := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [liftOut, Matrix.kroneckerMap_apply]
      rw [hZ, Matrix.zero_mulVec]
    simp [Kitaev.energy, Kitaev.overlap, hNum0]
  have hAcc1 : ∀ ε' : ℝ, 0 ≤ ε' → acceptOutputWeight Hout ε' Ψpost = 1 := by
    intro ε' hε'
    have hMul : Hout.acceptSubspaceProj ε' * Hout.postselectProj univ = Hout.postselectProj univ := by
      rw [Hout.postselectProj_eq_sum_syndromeProj univ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : ∀ i ∈ (univ : Finset (Fin p)), z i = false
      · rw [ite_eq_left hz]
        unfold CommutingOutputChecks.acceptSubspaceProj
        rw [Finset.sum_mul, Finset.sum_eq_single z]
        · have hw0 : syndromeWeight z = 0 := by
            unfold syndromeWeight
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro i hi; rw [hz i hi]; decide
          have hle : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) := by
            rw [hw0, Nat.cast_zero]
            exact mul_nonneg hε' (Nat.cast_nonneg p)
          rw [ite_eq_left hle, Hout.syndromeProj_mul_syndromeProj, ite_eq_left rfl]
        · intro z' _ hne
          by_cases hle' : (syndromeWeight z' : ℝ) ≤ ε' * (p : ℝ)
          · rw [ite_eq_left hle', Hout.syndromeProj_mul_syndromeProj, ite_eq_right hne]
          · rw [ite_eq_right hle', zero_mul]
        · intro habs; exact (habs (mem_univ z)).elim
      · rw [ite_eq_right hz, mul_zero]
    unfold acceptOutputWeight
    dsimp [Ψpost, postselectState]
    rw [energy_normalizeVec _ hSurv]
    have hVecEq :
        liftOut D (Hout.acceptSubspaceProj ε') *ᵥ
          ((liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀) =
          (liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀ := by
      rw [Matrix.mulVec_mulVec, ← liftOut_mul, hMul]
    have hNum :
        Kitaev.energy (liftOut D (Hout.acceptSubspaceProj ε'))
          ((liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀) =
          Kitaev.vectorNormSq ((liftOut D (Hout.postselectProj univ)) *ᵥ Ψ₀) := by
      unfold Kitaev.energy
      rw [hVecEq, Kitaev.overlap_self, Complex.ofReal_re]
    rw [hNum, div_self (ne_of_gt hSurv)]
  exact ⟨hNorm, hViol, hParE, hOutE0, hAcc1⟩

private theorem tuple_survival_sum {p : ℕ} (k : ℕ) (z : Fin p → Bool) :
    (∑ t : Fin k → Fin p,
      if (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then (1 : ℝ) else 0) =
      ((p : ℝ) - (syndromeWeight z : ℝ)) ^ k := by
  have hCond : ∀ t : Fin k → Fin p,
      (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) ↔ ∀ r : Fin k, z (t r) = false := by
    intro t
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h r => h (t r) ⟨r, rfl⟩, fun h i ⟨r, hr⟩ => hr ▸ h r⟩
  have hProd : ∀ t : Fin k → Fin p,
      (if ∀ r : Fin k, z (t r) = false then (1 : ℝ) else 0) =
        ∏ r : Fin k, (if z (t r) = false then (1 : ℝ) else 0) := by
    intro t
    by_cases hall : ∀ r : Fin k, z (t r) = false
    · rw [ite_eq_left hall]
      symm
      exact Finset.prod_eq_one fun r _ => by rw [ite_eq_left (hall r)]
    · rw [ite_eq_right hall]
      push Not at hall
      rcases hall with ⟨r₀, hr₀⟩
      symm
      exact Finset.prod_eq_zero (mem_univ r₀) (by simp [hr₀])
  have hRewrite :
      (∑ t : Fin k → Fin p,
        if (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then (1 : ℝ) else 0) =
        ∑ t : Fin k → Fin p, ∏ r : Fin k, (if z (t r) = false then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hProd t]
    by_cases h : ∀ r : Fin k, z (t r) = false
    · rw [ite_eq_left ((hCond t).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((hCond t).mp h')), ite_eq_right h]
  rw [hRewrite, ← Fintype.prod_sum (fun (_ : Fin k) (i : Fin p) =>
    if z i = false then (1 : ℝ) else 0)]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have hPart :
      (∑ i : Fin p, if z i = false then (1 : ℝ) else 0) + (syndromeWeight z : ℝ) = (p : ℝ) := by
    unfold syndromeWeight
    have hTrue :
        ((univ.filter fun i : Fin p => z i = true).card : ℝ) =
          ∑ i : Fin p, if z i = true then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [hTrue, ← Finset.sum_add_distrib]
    have hOne : ∀ i : Fin p,
        (if z i = false then (1 : ℝ) else 0) + (if z i = true then (1 : ℝ) else 0) = 1 := by
      intro i; cases z i <;> norm_num
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith

/-- **Universal `δ`-Independent Hypergeometric / Tuple Boundary Postselection Collapse
(`Theorem 1b`)**:
For **every** `0 < D`, **every** location-varying `δ : InjectivityMap D N`, **every** `F`, `C`,
**every** commuting `w`-local output Hamiltonian `Hout : CommutingOutputChecks N w p` (`0 < p`),
**every** sample budget `k : ℕ`, **every** `0 ≤ ε₁ < ε' ≤ 1`, and **every** normalized ground
state `Ψ₀ ∈ ker(H_parent)` with `0 < acceptOutputWeight Hout ε₁ Ψ₀`, there exists a subset
`I ⊆ Fin p` of at most `k` output checks (`I.card ≤ k`) such that `Ψ_post = postselectState Hout I Ψ₀`
is a normalized `(k * w)`-combinatorial state (`violatedParentTerms ≤ k * w`, zero energy on
`H_in + H_stab` and all bulk layers `< D - 1`, `⟨H_parent⟩ ≤ k * w`) satisfying:
* `1 - acceptOutputWeight Hout ε' Ψ_post ≤ (1 / s_{ε₁}(Ψ₀)) * ((1 - ε') / (1 - ε₁)) ^ k`, and
* `(1 / p) * ⟨Ψ_post| H_out |Ψ_post⟩ ≤ ε' + (1 / s_{ε₁}(Ψ₀)) * ((1 - ε') / (1 - ε₁)) ^ k`. -/
theorem boundary_postselection_collapse {D N w p : ℕ} (hD : 0 < D) (hp : 0 < p)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N)
    (Hout : CommutingOutputChecks N w p) (k : ℕ)
    {ε₁ ε' : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁lt : ε₁ < ε') (hε'1 : ε' ≤ 1)
    {Ψ₀ : PEPSBasis D N → ℂ} (hNorm₀ : Kitaev.vectorNormSq Ψ₀ = 1)
    (hKer : parentHamiltonian hD δ F C *ᵥ Ψ₀ = 0)
    (hs₀ : 0 < acceptOutputWeight Hout ε₁ Ψ₀) :
    ∃ I : Finset (Fin p),
      I.card ≤ k ∧
      0 < Kitaev.vectorNormSq ((liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀) ∧
      let Ψpost := postselectState Hout I Ψ₀
      Kitaev.vectorNormSq Ψpost = 1 ∧
      inputParentHamiltonian hD δ F *ᵥ Ψpost = 0 ∧
      (∀ ℓ : Fin D, ℓ.val + 1 < D → layerPropHamiltonian hD δ C ℓ *ᵥ Ψpost = 0) ∧
      violatedParentTerms hD δ F C Ψpost ≤ k * w ∧
      Kitaev.energy (parentHamiltonian hD δ F C) Ψpost ≤ (k * w : ℝ) ∧
      1 - acceptOutputWeight Hout ε' Ψpost ≤
        (1 / acceptOutputWeight Hout ε₁ Ψ₀) * ((1 - ε') / (1 - ε₁)) ^ k ∧
      (1 / (p : ℝ)) * Kitaev.energy Hout.onPEPS Ψpost ≤
        ε' + (1 / acceptOutputWeight Hout ε₁ Ψ₀) * ((1 - ε') / (1 - ε₁)) ^ k := by
  let wSyn : (Fin p → Bool) → ℝ := fun z =>
    Kitaev.energy (liftOut D (Hout.syndromeProj z)) Ψ₀
  have hwSyn0 : ∀ z : Fin p → Bool, 0 ≤ wSyn z := fun z =>
    posSemidef_energy_nonneg
      (isStarProjection_posSemidef
        (liftOut_isStarProjection D (Hout.syndromeProj_isStarProjection z))) Ψ₀
  have hwSynSum : (∑ z : Fin p → Bool, wSyn z) = 1 := by
    dsimp [wSyn]
    rw [← Kitaev.energy_sum, ← liftOut_sum, Hout.sum_syndromeProj, liftOut_one]
    simp [Kitaev.energy, Kitaev.overlap_self, hNorm₀]
  have hs₀Eq :
      acceptOutputWeight Hout ε₁ Ψ₀ =
        ∑ z : Fin p → Bool, if (syndromeWeight z : ℝ) ≤ ε₁ * (p : ℝ) then wSyn z else 0 := by
    unfold acceptOutputWeight CommutingOutputChecks.acceptSubspaceProj
    rw [liftOut_sum, Kitaev.energy_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : (syndromeWeight z : ℝ) ≤ ε₁ * (p : ℝ)
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz]
      have hZ : liftOut D (0 : Op (OutBasis N)) = 0 := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [liftOut, Matrix.kroneckerMap_apply]
      simp [hZ, Kitaev.energy, Kitaev.overlap]
  let Φ : Finset (Fin p) → (PEPSBasis D N → ℂ) :=
    fun I => (liftOut D (Hout.postselectProj I)) *ᵥ Ψ₀
  have hNormΦ : ∀ I : Finset (Fin p),
      Kitaev.vectorNormSq (Φ I) =
        ∑ z : Fin p → Bool, if (∀ i ∈ I, z i = false) then wSyn z else 0 := by
    intro I
    have hProjI := liftOut_isStarProjection D (Hout.postselectProj_isStarProjection I)
    rw [← isStarProjection_energy_eq_normSq hProjI, Hout.postselectProj_eq_sum_syndromeProj I,
      liftOut_sum, Kitaev.energy_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : ∀ i ∈ I, z i = false
    · rw [ite_eq_left hz, ite_eq_left hz]
    · rw [ite_eq_right hz, ite_eq_right hz]
      have hZ : liftOut D (0 : Op (OutBasis N)) = 0 := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [liftOut, Matrix.kroneckerMap_apply]
      simp [hZ, Kitaev.energy, Kitaev.overlap]
  have hAccΦ : ∀ I : Finset (Fin p),
      acceptOutputWeight Hout ε' (Φ I) =
        ∑ z : Fin p → Bool,
          if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) ∧ (∀ i ∈ I, z i = false) then wSyn z else 0 := by
    intro I
    have hProdEq :
        Hout.postselectProj I * Hout.acceptSubspaceProj ε' * Hout.postselectProj I =
          ∑ z : Fin p → Bool,
            if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) ∧ (∀ i ∈ I, z i = false) then
              Hout.syndromeProj z
            else 0 := by
      have hRight :
          Hout.acceptSubspaceProj ε' * Hout.postselectProj I =
            ∑ z : Fin p → Bool,
              if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) ∧ (∀ i ∈ I, z i = false) then
                Hout.syndromeProj z
              else 0 := by
        rw [Hout.postselectProj_eq_sum_syndromeProj I, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hzI : ∀ i ∈ I, z i = false
        · rw [ite_eq_left hzI]
          unfold CommutingOutputChecks.acceptSubspaceProj
          rw [Finset.sum_mul, Finset.sum_eq_single z]
          · by_cases hzE : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)
            · rw [ite_eq_left hzE, Hout.syndromeProj_mul_syndromeProj, ite_eq_left rfl,
                ite_eq_left ⟨hzE, hzI⟩]
            · rw [ite_eq_right hzE, zero_mul, ite_eq_right (fun h => hzE h.1)]
          · intro z' _ hne
            by_cases hzE' : (syndromeWeight z' : ℝ) ≤ ε' * (p : ℝ)
            · rw [ite_eq_left hzE', Hout.syndromeProj_mul_syndromeProj, ite_eq_right hne]
            · rw [ite_eq_right hzE', zero_mul]
          · intro habs; exact (habs (mem_univ z)).elim
        · rw [ite_eq_right hzI, mul_zero, ite_eq_right (fun h => hzI h.2)]
      rw [Matrix.mul_assoc, hRight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hcond : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) ∧ (∀ i ∈ I, z i = false)
      · rw [ite_eq_left hcond, Hout.postselectProj_mul_syndromeProj, ite_eq_left hcond.2]
      · rw [ite_eq_right hcond, mul_zero]
    unfold acceptOutputWeight Kitaev.energy
    dsimp [Φ]
    rw [Kitaev.overlap_mulVec_left, isStarProjection_conjTranspose (liftOut_isStarProjection D
      (Hout.postselectProj_isStarProjection I)),
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← liftOut_mul, ← liftOut_mul]
    change Kitaev.energy (liftOut D
      (Hout.postselectProj I * Hout.acceptSubspaceProj ε' * Hout.postselectProj I)) Ψ₀ = _
    rw [hProdEq, liftOut_sum, Kitaev.energy_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hcond : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) ∧ (∀ i ∈ I, z i = false)
    · rw [ite_eq_left hcond, ite_eq_left hcond]
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      have hZ : liftOut D (0 : Op (OutBasis N)) = 0 := by
        ext ⟨b₁, c₁⟩ ⟨b₂, c₂⟩; simp [liftOut, Matrix.kroneckerMap_apply]
      simp [hZ, Kitaev.energy, Kitaev.overlap]
  have hTailΦ : ∀ I : Finset (Fin p),
      Kitaev.vectorNormSq (Φ I) - acceptOutputWeight Hout ε' (Φ I) =
        ∑ z : Fin p → Bool,
          if ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)) ∧ (∀ i ∈ I, z i = false) then
            wSyn z
          else 0 := by
    intro I
    rw [hNormΦ I, hAccΦ I, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hzI : ∀ i ∈ I, z i = false <;>
      by_cases hzE : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) <;>
      simp [hzI, hzE]
  have hpPos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1subε₁Pos : 0 < 1 - ε₁ := by linarith
  have hSumNormLb :
      acceptOutputWeight Hout ε₁ Ψ₀ * ((1 - ε₁) * (p : ℝ)) ^ k ≤
        ∑ t : Fin k → Fin p, Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) := by
    simp only [hNormΦ]
    rw [Finset.sum_comm]
    have hEachZ : ∀ z : Fin p → Bool,
        (if (syndromeWeight z : ℝ) ≤ ε₁ * (p : ℝ) then wSyn z else 0) * ((1 - ε₁) * (p : ℝ)) ^ k ≤
          ∑ t : Fin k → Fin p,
            if (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then wSyn z else 0 := by
      intro z
      have hPullW :
          (∑ t : Fin k → Fin p,
            if (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then wSyn z else 0) =
            wSyn z * ((p : ℝ) - (syndromeWeight z : ℝ)) ^ k := by
        rw [← tuple_survival_sum k z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
      rw [hPullW]
      by_cases hz : (syndromeWeight z : ℝ) ≤ ε₁ * (p : ℝ)
      · rw [ite_eq_left hz]
        refine mul_le_mul_of_nonneg_left ?_ (hwSyn0 z)
        refine pow_le_pow_left₀ (mul_nonneg (le_of_lt h1subε₁Pos) (le_of_lt hpPos)) ?_ k
        linarith
      · rw [ite_eq_right hz, zero_mul]
        have hleP : (syndromeWeight z : ℝ) ≤ (p : ℝ) := by
          unfold syndromeWeight
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
        exact mul_nonneg (hwSyn0 z) (pow_nonneg (by linarith) k)
    rw [hs₀Eq, Finset.sum_mul]
    exact Finset.sum_le_sum fun z _ => hEachZ z
  have hSumTailUb :
      (∑ t : Fin k → Fin p,
        (Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) -
          acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t)))) ≤
        ((1 - ε') * (p : ℝ)) ^ k := by
    simp only [hTailΦ]
    rw [Finset.sum_comm]
    have hEachZ : ∀ z : Fin p → Bool,
        (∑ t : Fin k → Fin p,
          if ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)) ∧
              (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then
            wSyn z
          else 0) ≤
          wSyn z * ((1 - ε') * (p : ℝ)) ^ k := by
      intro z
      by_cases hz : ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ))
      · have hSimp :
            (∑ t : Fin k → Fin p,
              if ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)) ∧
                  (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then
                wSyn z
              else 0) =
              wSyn z * ((p : ℝ) - (syndromeWeight z : ℝ)) ^ k := by
          rw [← tuple_survival_sum k z, Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          by_cases ht : ∀ i ∈ (univ : Finset (Fin k)).image t, z i = false <;>
            simp [hz, ht]
        rw [hSimp]
        refine mul_le_mul_of_nonneg_left ?_ (hwSyn0 z)
        have hleP : (syndromeWeight z : ℝ) ≤ (p : ℝ) := by
          unfold syndromeWeight
          exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
        refine pow_le_pow_left₀ (by linarith) ?_ k
        push Not at hz
        linarith
      · have hZero :
            (∑ t : Fin k → Fin p,
              if ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)) ∧
                  (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then
                wSyn z
              else 0) = 0 := Finset.sum_eq_zero fun t _ => by simp [hz]
        rw [hZero]
        exact mul_nonneg (hwSyn0 z) (pow_nonneg (mul_nonneg (by linarith) (le_of_lt hpPos)) k)
    calc
      (∑ z : Fin p → Bool,
        ∑ t : Fin k → Fin p,
          if ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)) ∧
              (∀ i ∈ (univ : Finset (Fin k)).image t, z i = false) then
            wSyn z
          else 0)
          ≤ ∑ z : Fin p → Bool, wSyn z * ((1 - ε') * (p : ℝ)) ^ k :=
            Finset.sum_le_sum fun z _ => hEachZ z
      _ = (∑ z : Fin p → Bool, wSyn z) * ((1 - ε') * (p : ℝ)) ^ k := (Finset.sum_mul _ _ _).symm
      _ = ((1 - ε') * (p : ℝ)) ^ k := by rw [hwSynSum, one_mul]
  let η : ℝ := (1 / acceptOutputWeight Hout ε₁ Ψ₀) * ((1 - ε') / (1 - ε₁)) ^ k
  have hηNonneg : 0 ≤ η :=
    mul_nonneg (div_nonneg zero_le_one (le_of_lt hs₀))
      (pow_nonneg (div_nonneg (by linarith) (le_of_lt h1subε₁Pos)) k)
  have hSlackSum :
      (∑ t : Fin k → Fin p,
        ((Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) -
          acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t))) -
          η * Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)))) ≤ 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hEtaMatch :
        η * (acceptOutputWeight Hout ε₁ Ψ₀ * ((1 - ε₁) * (p : ℝ)) ^ k) =
          ((1 - ε') * (p : ℝ)) ^ k := by
      dsimp [η]
      have hsNe : acceptOutputWeight Hout ε₁ Ψ₀ ≠ 0 := ne_of_gt hs₀
      have h1Ne : 1 - ε₁ ≠ 0 := ne_of_gt h1subε₁Pos
      rw [mul_pow, mul_pow, div_pow]
      field_simp [hsNe, h1Ne]
    have hEtaLb :
        ((1 - ε') * (p : ℝ)) ^ k ≤
          η * ∑ t : Fin k → Fin p, Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) := by
      rw [← hEtaMatch]
      exact mul_le_mul_of_nonneg_left hSumNormLb hηNonneg
    linarith
  have hSumNormPos :
      0 < ∑ t : Fin k → Fin p, Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) :=
    lt_of_lt_of_le
      (mul_pos hs₀ (pow_pos (mul_pos h1subε₁Pos hpPos) k)) hSumNormLb
  have hExistsTuple :
      ∃ t₀ : Fin k → Fin p,
        0 < Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t₀)) ∧
        (Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t₀)) -
          acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t₀))) ≤
          η * Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t₀)) := by
    by_contra hNot
    push Not at hNot
    let Spos := (univ : Finset (Fin k → Fin p)).filter fun t =>
      0 < Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t))
    have hSposNe : Spos.Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      have hZeroAll :
          (∑ t : Fin k → Fin p, Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t))) = 0 := by
        refine Finset.sum_eq_zero fun t _ => ?_
        have hle0 : Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hmem : t ∈ Spos := Finset.mem_filter.mpr ⟨mem_univ t, hgt⟩
          rw [hEmpty] at hmem
          exact Finset.notMem_empty t hmem
        exact le_antisymm hle0 (Kitaev.vectorNormSq_nonneg _)
      linarith
    have hPosSlack :
        0 < ∑ t : Fin k → Fin p,
          ((Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) -
            acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t))) -
            η * Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t))) := by
      have hRestrict :
          (∑ t : Fin k → Fin p,
            ((Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) -
              acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t))) -
              η * Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)))) =
            ∑ t ∈ Spos,
              ((Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) -
                acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t))) -
                η * Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t))) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ Spos) fun t _ htNot => ?_
        have hN0 : Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) = 0 := by
          have hle0 : Kitaev.vectorNormSq (Φ ((univ : Finset (Fin k)).image t)) ≤ 0 :=
            not_lt.mp fun hgt => htNot (Finset.mem_filter.mpr ⟨mem_univ t, hgt⟩)
          exact le_antisymm hle0 (Kitaev.vectorNormSq_nonneg _)
        have hVec0 : Φ ((univ : Finset (Fin k)).image t) = 0 :=
          (Kitaev.vectorNormSq_eq_zero _).mp hN0
        have hAcc0 : acceptOutputWeight Hout ε' (Φ ((univ : Finset (Fin k)).image t)) = 0 := by
          rw [hVec0]
          simp [acceptOutputWeight, Kitaev.energy, Kitaev.overlap]
        rw [hN0, hAcc0]
        ring
      rw [hRestrict]
      refine Finset.sum_pos (fun t ht => ?_) hSposNe
      have hPosT := (Finset.mem_filter.mp ht).2
      have hLt := hNot t hPosT
      linarith
    linarith
  obtain ⟨t₀, hSurv₀, hTail₀⟩ := hExistsTuple
  let I₀ : Finset (Fin p) := (univ : Finset (Fin k)).image t₀
  have hCardI₀ : I₀.card ≤ k :=
    Finset.card_image_le.trans_eq (by simp)
  obtain ⟨hNormPost, hInPost, _, hBulkPost, hViolPost, hParEPost⟩ :=
    postselectState_parent_bounds hD δ F C Hout I₀ hKer hSurv₀
  have hViolKw : violatedParentTerms hD δ F C (postselectState Hout I₀ Ψ₀) ≤ k * w :=
    hViolPost.trans (Nat.mul_le_mul_right w hCardI₀)
  have hParEKw :
      Kitaev.energy (parentHamiltonian hD δ F C) (postselectState Hout I₀ Ψ₀) ≤ (k * w : ℝ) := by
    refine hParEPost.trans ?_
    exact_mod_cast Nat.mul_le_mul_right w hCardI₀
  have hAccTailPost :
      1 - acceptOutputWeight Hout ε' (postselectState Hout I₀ Ψ₀) ≤ η := by
    unfold acceptOutputWeight at hTail₀ ⊢
    dsimp [postselectState]
    rw [energy_normalizeVec _ hSurv₀]
    have hDiv :
        (Kitaev.vectorNormSq (Φ I₀) -
          Kitaev.energy (liftOut D (Hout.acceptSubspaceProj ε')) (Φ I₀)) /
          Kitaev.vectorNormSq (Φ I₀) ≤ η :=
      (div_le_iff₀ hSurv₀).mpr hTail₀
    rwa [sub_div, div_self (ne_of_gt hSurv₀)] at hDiv
  have hHamDom :
      Hout.hamiltonian ≤
        ((ε' * (p : ℝ) : ℝ) : ℂ) • (1 : Op (OutBasis N)) +
          ((p : ℝ) : ℂ) • (1 - Hout.acceptSubspaceProj ε') := by
    have hLhs :
        Hout.hamiltonian =
          ∑ z : Fin p → Bool, (syndromeWeight z : ℂ) • Hout.syndromeProj z := by
      calc
        Hout.hamiltonian = Hout.hamiltonian * 1 := (mul_one _).symm
        _ = Hout.hamiltonian * ∑ z : Fin p → Bool, Hout.syndromeProj z := by
              rw [Hout.sum_syndromeProj]
        _ = ∑ z : Fin p → Bool, (syndromeWeight z : ℂ) • Hout.syndromeProj z := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun z _ => Hout.hamiltonian_mul_syndromeProj z
    have hRhs :
        ((ε' * (p : ℝ) : ℝ) : ℂ) • (1 : Op (OutBasis N)) +
          ((p : ℝ) : ℂ) • (1 - Hout.acceptSubspaceProj ε') =
          ∑ z : Fin p → Bool,
            (((ε' * (p : ℝ)) + if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) then 0 else (p : ℝ) : ℝ) : ℂ) •
              Hout.syndromeProj z := by
      have hCompl :
          (1 : Op (OutBasis N)) - Hout.acceptSubspaceProj ε' =
            ∑ z : Fin p → Bool,
              if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) then 0 else Hout.syndromeProj z := by
        rw [← Hout.sum_syndromeProj]
        unfold CommutingOutputChecks.acceptSubspaceProj
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
      rw [hCompl, ← Hout.sum_syndromeProj, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) <;>
        simp [hz, add_smul]
    change (((ε' * (p : ℝ) : ℝ) : ℂ) • (1 : Op (OutBasis N)) +
      ((p : ℝ) : ℂ) • (1 - Hout.acceptSubspaceProj ε') - Hout.hamiltonian).PosSemidef
    rw [hRhs, hLhs, ← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun z _ => ?_
    have hSubSmul :
        ((((ε' * (p : ℝ)) + if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) then 0 else (p : ℝ) : ℝ) : ℂ) •
          Hout.syndromeProj z - (syndromeWeight z : ℂ) • Hout.syndromeProj z) =
          ((((ε' * (p : ℝ)) + (if (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ) then 0 else (p : ℝ)) -
            (syndromeWeight z : ℝ) : ℝ) : ℂ) • Hout.syndromeProj z) := by
      push_cast
      rw [sub_smul]
    rw [hSubSmul]
    refine (isStarProjection_posSemidef (Hout.syndromeProj_isStarProjection z)).smul
      (Complex.zero_le_real.mpr ?_)
    by_cases hz : (syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)
    · rw [ite_eq_left hz]; linarith
    · rw [ite_eq_right hz]
      have hleP : (syndromeWeight z : ℝ) ≤ (p : ℝ) := by
        unfold syndromeWeight
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin p)
      have hε'0 : 0 ≤ ε' := le_trans hε₁0 (le_of_lt hε₁lt)
      have hep0 : 0 ≤ ε' * (p : ℝ) := mul_nonneg hε'0 (le_of_lt hpPos)
      linarith
  have hOutEnergyBound :
      (1 / (p : ℝ)) * Kitaev.energy Hout.onPEPS (postselectState Hout I₀ Ψ₀) ≤ ε' + η := by
    let Ψp := postselectState Hout I₀ Ψ₀
    have hLiftLe :
        Hout.onPEPS ≤
          liftOut D (((ε' * (p : ℝ) : ℝ) : ℂ) • (1 : Op (OutBasis N)) +
            ((p : ℝ) : ℂ) • (1 - Hout.acceptSubspaceProj ε')) := by
      change (liftOut D _ - liftOut D Hout.hamiltonian).PosSemidef
      rw [← liftOut_sub]
      unfold liftOut
      exact Matrix.PosSemidef.one.kronecker hHamDom
    have hELe := energy_le_of_le hLiftLe Ψp
    rw [liftOut_add, liftOut_smul, liftOut_one, liftOut_smul, liftOut_sub, liftOut_one,
      energy_add_eq, Kitaev.energy_real_scale, Kitaev.energy_real_scale, energy_sub_eq] at hELe
    have hOneE : Kitaev.energy (1 : Op (PEPSBasis D N)) Ψp = 1 := by
      dsimp [Ψp]
      simp [Kitaev.energy, Kitaev.overlap_self, hNormPost]
    rw [hOneE, mul_one] at hELe
    change Kitaev.energy Hout.onPEPS Ψp ≤
      ε' * (p : ℝ) + (p : ℝ) * (1 - acceptOutputWeight Hout ε' Ψp) at hELe
    have hDivLe :
        (1 / (p : ℝ)) * Kitaev.energy Hout.onPEPS Ψp ≤
          (1 / (p : ℝ)) * (ε' * (p : ℝ) + (p : ℝ) * (1 - acceptOutputWeight Hout ε' Ψp)) :=
      mul_le_mul_of_nonneg_left hELe (by positivity)
    have hSimpRhs :
        (1 / (p : ℝ)) * (ε' * (p : ℝ) + (p : ℝ) * (1 - acceptOutputWeight Hout ε' Ψp)) =
          ε' + (1 - acceptOutputWeight Hout ε' Ψp) := by
      have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpPos
      field_simp [hpNe]
    rw [hSimpRhs] at hDivLe
    linarith
  exact ⟨I₀, hCardI₀, hSurv₀, hNormPost, hInPost,
    fun ℓ hℓ => (hBulkPost ℓ hℓ).1, hViolKw, hParEKw, hAccTailPost, hOutEnergyBound⟩


/-! ## Part 3: Full-rank output positivity & separation from CPTP fault-tolerance (`Theorem 2`) -/

/-- Native `TruthMines.Core.InformationTheory.Quantum.DensityMatrix` packaging of
`outputReducedState Ψ` for any unit vector `Ψ : PEPSBasis D N → ℂ`. -/
def outputDensityMatrix {D N : ℕ} (Ψ : PEPSBasis D N → ℂ)
    (hΨ : Kitaev.vectorNormSq Ψ = 1) : DensityMatrix (OutBasis N) where
  mat := outputReducedState Ψ
  posSemidef := posSemidef_partialTraceLeft (outerSelf_posSemidef Ψ)
  trace_one := by
    unfold outputReducedState
    simp only [Matrix.trace, Matrix.diag_apply, partialTraceLeft_apply, outerSelf, Matrix.of_apply]
    rw [Finset.sum_comm,
      ← Fintype.sum_prod_type (f := fun bc => Ψ bc * star (Ψ bc))]
    have hNormC :
        (∑ bc : PEPSBasis D N, Ψ bc * star (Ψ bc)) =
          ∑ bc : PEPSBasis D N, ((‖Ψ bc‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun bc _ => ?_
      rw [mul_comm]
      exact TruthMines.Core.complex_star_mul_eq_norm_sq (Ψ bc)
    rw [hNormC, ← Complex.ofReal_sum]
    change (Kitaev.vectorNormSq Ψ : ℂ) = 1
    rw [hΨ, Complex.ofReal_one]

theorem acceptOutputWeight_eq_re_hsInner {D N w p : ℕ}
    (Hout : CommutingOutputChecks N w p) (ε : ℝ)
    {Ψ : PEPSBasis D N → ℂ} (hΨ : Kitaev.vectorNormSq Ψ = 1) :
    acceptOutputWeight Hout ε Ψ =
      (hsInner (Hout.acceptSubspaceProj ε) (outputDensityMatrix Ψ hΨ).mat).re := by
  change Kitaev.energy (liftOut D (Hout.acceptSubspaceProj ε)) Ψ =
    ((Hout.acceptSubspaceProj ε)ᴴ * outputReducedState Ψ).trace.re
  rw [energy_liftOut_eq_trace_mul_outputReducedState,
    isStarProjection_conjTranspose (Hout.acceptSubspaceProj_isStarProjection ε)]

/-- Uniform scalar lower bound `(2^N * ∏_j δ_{0, j}^2) / ∏_{ℓ, j} (1 + 3 δ_{ℓ, j}^2) > 0` on all
eigenvalues of `outputReducedState (pepsState hD δ C v₀)`. -/
def layer0NoiseFloor {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N) : ℝ :=
  ((2 : ℝ) ^ N * ∏ j : Fin N, (δ.val ⟨0, hD⟩ j) ^ 2) / bulkNormFactor δ

theorem layer0NoiseFloor_pos {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N) :
    0 < layer0NoiseFloor hD δ := by
  unfold layer0NoiseFloor
  refine div_pos (mul_pos (pow_pos (by norm_num) N) ?_) (bulkNormFactor_pos δ)
  exact Finset.prod_pos fun j _ => pow_pos (δ.pos ⟨0, hD⟩ j) 2

/-- Embed a Layer-0 Pauli string `P₀ : Fin N → Fin 4` into `BulkLoc D N → Fin 4` by setting all
layers `ℓ ≠ 0` to `0` (`I`). -/
def embedLayer0 {D N : ℕ} (hD : 0 < D) (P₀ : Fin N → Fin 4) : BulkLoc D N → Fin 4 :=
  fun loc => if loc.1 = ⟨0, hD⟩ then P₀ loc.2 else 0

theorem embedLayer0_injective {D N : ℕ} (hD : 0 < D) :
    Function.Injective (embedLayer0 (N := N) hD) := by
  intro P₁ P₂ hEq
  funext j
  have h := congrFun hEq (⟨0, hD⟩, j)
  simpa [embedLayer0] using h

private theorem bulkNoiseProb_embedLayer0_ge {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (P₀ : Fin N → Fin 4) :
    (∏ j : Fin N, (δ.val ⟨0, hD⟩ j) ^ 2) / bulkNormFactor δ ≤
      bulkNoiseProb δ (embedLayer0 hD P₀) := by
  unfold bulkNoiseProb
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (bulkNormFactor_pos δ))
  have hWeightLb :
      (∏ j : Fin N, δ.val ⟨0, hD⟩ j) ≤ bulkWeight δ (embedLayer0 hD P₀) := by
    unfold bulkWeight
    rw [Fintype.prod_prod_type, Finset.prod_eq_single (⟨0, hD⟩ : Fin D)]
    · gcongr with j _
      · intro i _; exact le_of_lt (δ.pos ⟨0, hD⟩ i)
      · simp only [embedLayer0, ↓reduceIte]
        split_ifs
        · exact δ.le_one ⟨0, hD⟩ j
        · exact le_rfl
    · intro ℓ _ hne
      refine Finset.prod_eq_one fun j _ => ?_
      simp [embedLayer0, hne]
    · intro habs; exact (habs (mem_univ _)).elim
  calc
    (∏ j : Fin N, (δ.val ⟨0, hD⟩ j) ^ 2)
        = (∏ j : Fin N, δ.val ⟨0, hD⟩ j) ^ 2 := by
          rw [Finset.prod_pow]
    _ ≤ (bulkWeight δ (embedLayer0 hD P₀)) ^ 2 :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => le_of_lt (δ.pos ⟨0, hD⟩ j)) hWeightLb 2

private theorem list_ofFn_reverse_prod_layer0 {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ {D : ℕ} (hD : 0 < D) (M : Fin D → Op α) (B : Op α),
      ((List.ofFn fun ℓ : Fin D => M ℓ * (if ℓ = ⟨0, hD⟩ then B else 1)).reverse).prod =
        ((List.ofFn M).reverse).prod * B
  | 0, hD, _, _ => (Nat.lt_irrefl 0 hD).elim
  | m + 1, _, M, B => by
      rw [List.ofFn_succ, List.ofFn_succ, List.reverse_cons, List.reverse_cons,
        List.prod_append, List.prod_append, List.prod_singleton, List.prod_singleton]
      have h0 : (0 : Fin (m + 1)) = ⟨0, Nat.succ_pos m⟩ := rfl
      rw [ite_eq_left h0]
      have hTail :
          (List.ofFn fun i : Fin m =>
            M i.succ * (if i.succ = ⟨0, Nat.succ_pos m⟩ then B else 1)) =
            List.ofFn fun i : Fin m => M i.succ := by
        apply congrArg List.ofFn
        funext i
        have hne : i.succ ≠ ⟨0, Nat.succ_pos m⟩ := Fin.succ_ne_zero i
        rw [ite_eq_right hne, mul_one]
      rw [hTail, Matrix.mul_assoc]

private theorem noisyUnitary_embedLayer0 {D N : ℕ} (hD : 0 < D) (C : PEPSCircuit D N)
    (P₀ : Fin N → Fin 4) :
    C.noisyUnitary (embedLayer0 hD P₀) = C.noiselessUnitary * layerPauliOp P₀ := by
  unfold PEPSCircuit.noisyUnitary PEPSCircuit.noiselessUnitary
  have hFactor :
      (fun ℓ : Fin D => (C ℓ).unitary * layerPauliOp (fun j => embedLayer0 hD P₀ (ℓ, j))) =
        (fun ℓ : Fin D => (C ℓ).unitary * (if ℓ = ⟨0, hD⟩ then layerPauliOp P₀ else 1)) := by
    funext ℓ
    congr 1
    by_cases hℓ : ℓ = ⟨0, hD⟩
    · subst hℓ
      rw [ite_eq_left rfl]
      apply congrArg layerPauliOp
      funext j
      simp [embedLayer0]
    · rw [ite_eq_right hℓ]
      have hZero : (fun j : Fin N => embedLayer0 hD P₀ (ℓ, j)) = fun _ => 0 := by
        funext j; simp [embedLayer0, hℓ]
      rw [hZero, layerPauliOp_zero]
  rw [hFactor]
  exact list_ofFn_reverse_prod_layer0 hD (fun ℓ => (C ℓ).unitary) (layerPauliOp P₀)

private theorem sum_realPauli_twirl (a₁ a₂ b₁ b₂ : Fin 2) :
    (∑ p : Fin 4, realPauli p b₁ a₁ * star (realPauli p b₂ a₂)) =
      if a₁ = a₂ ∧ b₁ = b₂ then 2 else 0 := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    norm_num [Fin.sum_univ_four, realPauli, pauliMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem sum_outerSelf_layerPauliOp {N : ℕ} {v₀ : OutBasis N → ℂ}
    (hv₀ : Kitaev.vectorNormSq v₀ = 1) :
    (∑ P₀ : Fin N → Fin 4, outerSelf (layerPauliOp P₀ *ᵥ v₀)) =
      ((2 : ℂ) ^ N) • (1 : Op (OutBasis N)) := by
  ext y₁ y₂
  simp only [Matrix.sum_apply, outerSelf, Matrix.of_apply, Matrix.mulVec, dotProduct,
    layerPauliOp, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hExpand : ∀ P₀ : Fin N → Fin 4,
      (∑ x₁ : OutBasis N, (∏ j : Fin N, realPauli (P₀ j) (y₁ j) (x₁ j)) * v₀ x₁) *
        star (∑ x₂ : OutBasis N, (∏ j : Fin N, realPauli (P₀ j) (y₂ j) (x₂ j)) * v₀ x₂) =
        ∑ x₁ : OutBasis N, ∑ x₂ : OutBasis N,
          (v₀ x₁ * star (v₀ x₂)) *
            ∏ j : Fin N,
              realPauli (P₀ j) (y₁ j) (x₁ j) * star (realPauli (P₀ j) (y₂ j) (x₂ j)) := by
    intro P₀
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [star_mul', star_prod]
    calc
      ((∏ j : Fin N, realPauli (P₀ j) (y₁ j) (x₁ j)) * v₀ x₁) *
          ((∏ j : Fin N, star (realPauli (P₀ j) (y₂ j) (x₂ j))) * star (v₀ x₂))
          = (v₀ x₁ * star (v₀ x₂)) *
              ((∏ j : Fin N, realPauli (P₀ j) (y₁ j) (x₁ j)) *
                ∏ j : Fin N, star (realPauli (P₀ j) (y₂ j) (x₂ j))) := by ring
      _ = (v₀ x₁ * star (v₀ x₂)) *
            ∏ j : Fin N,
              realPauli (P₀ j) (y₁ j) (x₁ j) * star (realPauli (P₀ j) (y₂ j) (x₂ j)) := by
          rw [← Finset.prod_mul_distrib]
  simp only [hExpand]
  rw [Finset.sum_comm]
  have hSwap2 :
      (∑ x₁ : OutBasis N, ∑ P₀ : Fin N → Fin 4, ∑ x₂ : OutBasis N,
        (v₀ x₁ * star (v₀ x₂)) *
          ∏ j : Fin N,
            realPauli (P₀ j) (y₁ j) (x₁ j) * star (realPauli (P₀ j) (y₂ j) (x₂ j))) =
        ∑ x₁ : OutBasis N, ∑ x₂ : OutBasis N,
          (v₀ x₁ * star (v₀ x₂)) *
            (∏ j : Fin N, ∑ p : Fin 4,
              realPauli p (y₁ j) (x₁ j) * star (realPauli p (y₂ j) (x₂ j))) := by
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x₂ _ => ?_
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum (f := fun (j : Fin N) (p : Fin 4) =>
        realPauli p (y₁ j) (x₁ j) * star (realPauli p (y₂ j) (x₂ j)))]
  rw [hSwap2]
  simp only [sum_realPauli_twirl]
  by_cases hy : y₁ = y₂
  · subst hy
    rw [ite_eq_left rfl, mul_one]
    simp only [and_true]
    have hDiag : ∀ x₁ x₂ : OutBasis N,
        (∏ j : Fin N, if x₁ j = x₂ j then (2 : ℂ) else 0) =
          if x₁ = x₂ then (2 : ℂ) ^ N else 0 := by
      intro x₁ x₂
      by_cases hx : x₁ = x₂
      · subst hx; simp
      · rw [ite_eq_right hx]
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hx
        exact Finset.prod_eq_zero (mem_univ j₀) (by simp [hj₀])
    simp only [hDiag]
    have hCollapse :
        (∑ x₁ : OutBasis N, ∑ x₂ : OutBasis N,
          v₀ x₁ * star (v₀ x₂) * if x₁ = x₂ then (2 : ℂ) ^ N else 0) =
          ((2 : ℂ) ^ N) * ∑ x : OutBasis N, v₀ x * star (v₀ x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₁]
      · simp [mul_comm]
      · intro x₂ _ hne; simp [hne.symm]
      · intro habs; exact (habs (mem_univ x₁)).elim
    rw [hCollapse]
    have hNorm : (∑ x : OutBasis N, v₀ x * star (v₀ x)) = 1 := by
      have hSq : (∑ x : OutBasis N, v₀ x * star (v₀ x)) =
          ∑ x : OutBasis N, ((‖v₀ x‖ ^ 2 : ℝ) : ℂ) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [mul_comm]
        exact TruthMines.Core.complex_star_mul_eq_norm_sq (v₀ x)
      rw [hSq, ← Complex.ofReal_sum]
      change (Kitaev.vectorNormSq v₀ : ℂ) = 1
      rw [hv₀, Complex.ofReal_one]
    rw [hNorm, mul_one]
  · rw [ite_eq_right hy, mul_zero]
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hy
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => ?_
    have hProd0 :
        (∏ j : Fin N, if x₁ j = x₂ j ∧ y₁ j = y₂ j then (2 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (mem_univ j₀) (by simp [hj₀])
    rw [hProd0, mul_zero]

private theorem outerSelf_mulVec_conj {α : Type*} [Fintype α] (U : Op α) (w : α → ℂ) :
    outerSelf (U *ᵥ w) = U * outerSelf w * Uᴴ := by
  ext y₁ y₂
  simp only [outerSelf, Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring

/-- **Strict Full-Rank Positivity of the Injective PEPS Output Marginal**:
For **every** depth `0 < D`, **every** location-varying `δ : InjectivityMap D N`, **every** circuit
`C : PEPSCircuit D N`, and **every** unit input `v₀`, the output reduced density matrix satisfies
`layer0NoiseFloor hD δ • 1 ≤ outputReducedState (pepsState hD δ C v₀)`. -/
theorem pepsState_outputReducedState_ge_scalar_one {D N : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N)
    {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1) :
    (layer0NoiseFloor hD δ : ℂ) • (1 : Op (OutBasis N)) ≤
      outputReducedState (pepsState hD δ C v₀) := by
  rw [pepsState_outputReducedState hD δ C hv₀]
  let S₀ : Finset (BulkLoc D N → Fin 4) :=
    (univ : Finset (Fin N → Fin 4)).image (embedLayer0 hD)
  let c₀ : ℝ := (∏ j : Fin N, (δ.val ⟨0, hD⟩ j) ^ 2) / bulkNormFactor δ
  have hDropRest :
      (∑ P ∈ S₀, (bulkNoiseProb δ P : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀)) ≤
        ∑ P : BulkLoc D N → Fin 4,
          (bulkNoiseProb δ P : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀) := by
    change ((∑ P : BulkLoc D N → Fin 4,
        (bulkNoiseProb δ P : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀)) -
      ∑ P ∈ S₀, (bulkNoiseProb δ P : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀)).PosSemidef
    rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ S₀)]
    refine Matrix.posSemidef_sum _ fun P _ => ?_
    exact (outerSelf_posSemidef _).smul
      (Complex.zero_le_real.mpr (le_of_lt (bulkNoiseProb_pos δ P)))
  have hReindexS₀ :
      (∑ P ∈ S₀, (bulkNoiseProb δ P : ℂ) • outerSelf (C.noisyUnitary P *ᵥ v₀)) =
        ∑ P₀ : Fin N → Fin 4,
          (bulkNoiseProb δ (embedLayer0 hD P₀) : ℂ) •
            outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀) :=
    Finset.sum_image fun _ _ _ _ h => embedLayer0_injective hD h
  have hFloorEach :
      (∑ P₀ : Fin N → Fin 4,
        (c₀ : ℂ) • outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀)) ≤
        ∑ P₀ : Fin N → Fin 4,
          (bulkNoiseProb δ (embedLayer0 hD P₀) : ℂ) •
            outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀) := by
    change Matrix.PosSemidef
      ((∑ P₀ : Fin N → Fin 4,
          (bulkNoiseProb δ (embedLayer0 hD P₀) : ℂ) •
            outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀)) -
        ∑ P₀ : Fin N → Fin 4,
          (c₀ : ℂ) • outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀))
    rw [← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun P₀ _ => ?_
    rw [← sub_smul, ← Complex.ofReal_sub]
    exact (outerSelf_posSemidef _).smul
      (Complex.zero_le_real.mpr (sub_nonneg.mpr (bulkNoiseProb_embedLayer0_ge hD δ P₀)))
  have hTwirlSum :
      (∑ P₀ : Fin N → Fin 4,
        (c₀ : ℂ) • outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀)) =
        (layer0NoiseFloor hD δ : ℂ) • (1 : Op (OutBasis N)) := by
    rw [← Finset.smul_sum]
    have hUnitSum :
        (∑ P₀ : Fin N → Fin 4, outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀)) =
          ((2 : ℂ) ^ N) • (1 : Op (OutBasis N)) := by
      have hEach : ∀ P₀ : Fin N → Fin 4,
          outerSelf (C.noisyUnitary (embedLayer0 hD P₀) *ᵥ v₀) =
            C.noiselessUnitary * outerSelf (layerPauliOp P₀ *ᵥ v₀) * (C.noiselessUnitary)ᴴ := by
        intro P₀
        rw [noisyUnitary_embedLayer0 hD C P₀, ← Matrix.mulVec_mulVec, outerSelf_mulVec_conj]
      have hUU : C.noiselessUnitary * (C.noiselessUnitary)ᴴ = 1 :=
        Matrix.mem_unitaryGroup_iff.mp C.noiselessUnitary_mem_unitaryGroup
      simp only [hEach, ← Finset.mul_sum, ← Finset.sum_mul, sum_outerSelf_layerPauliOp hv₀]
      rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hUU]
    rw [hUnitSum, smul_smul]
    congr 1
    have h2 : ((2 : ℂ) ^ N) = (((2 : ℝ) ^ N : ℝ) : ℂ) := by push_cast; rfl
    rw [h2, ← Complex.ofReal_mul]
    congr 1
    dsimp [c₀, layer0NoiseFloor]
    ring
  rw [← hTwirlSum]
  rw [hReindexS₀] at hDropRest
  exact hFloorEach.trans hDropRest

theorem isStarProjection_trace_re_pos_of_ne_zero {α : Type*} [Fintype α] [DecidableEq α]
    {P : Op α} (hP : IsStarProjection P) (hNe : P ≠ 0) :
    0 < (P.trace).re := by
  have hEq : P = Pᴴ * P := by
    rw [isStarProjection_conjTranspose hP, hP.isIdempotentElem]
  have hTrEq : (P.trace).re = ∑ y : α, ∑ x : α, ‖P x y‖ ^ 2 := by
    conv_lhs => rw [hEq]
    unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    have hsq := TruthMines.Core.complex_star_mul_eq_norm_sq (P x y)
    have hre := congrArg Complex.re hsq
    rwa [Complex.ofReal_re] at hre
  rw [hTrEq]
  by_contra hNotPos
  have hZero : (∑ y : α, ∑ x : α, ‖P x y‖ ^ 2) = 0 :=
    le_antisymm (not_lt.mp hNotPos)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply hNe
  ext x y
  have hy0 : (∑ x' : α, ‖P x' y‖ ^ 2) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hZero y (mem_univ y)
  have hxy0 : ‖P x y‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hy0 x (mem_univ x)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hxy0)

theorem pepsState_acceptOutputWeight_pos_of_ne_zero {D N w p : ℕ} (hD : 0 < D)
    (δ : InjectivityMap D N) (C : PEPSCircuit D N) (Hout : CommutingOutputChecks N w p)
    (ε : ℝ) {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1)
    (hNe : Hout.acceptSubspaceProj ε ≠ 0) :
    0 < acceptOutputWeight Hout ε (pepsState hD δ C v₀) := by
  let P := Hout.acceptSubspaceProj ε
  have hProjP : IsStarProjection P := Hout.acceptSubspaceProj_isStarProjection ε
  have hPosP : P.PosSemidef := isStarProjection_posSemidef hProjP
  have hFloor := pepsState_outputReducedState_ge_scalar_one hD δ C hv₀
  have hPairNonneg :
      0 ≤ (hsInner P
        (outputReducedState (pepsState hD δ C v₀) -
          (layer0NoiseFloor hD δ : ℂ) • (1 : Op (OutBasis N)))).re :=
    (hsInner_posSemidef_nonneg hPosP hFloor).1
  have hSplit :
      (hsInner P
        (outputReducedState (pepsState hD δ C v₀) -
          (layer0NoiseFloor hD δ : ℂ) • (1 : Op (OutBasis N)))).re =
        acceptOutputWeight Hout ε (pepsState hD δ C v₀) -
          layer0NoiseFloor hD δ * (P.trace).re := by
    unfold acceptOutputWeight hsInner
    rw [energy_liftOut_eq_trace_mul_outputReducedState]
    dsimp [P]
    rw [isStarProjection_conjTranspose hProjP, Matrix.mul_sub, Matrix.trace_sub,
      Complex.sub_re, Algebra.mul_smul_comm, mul_one, Matrix.trace_smul]
    simp only [P, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hLower :
      layer0NoiseFloor hD δ * (P.trace).re ≤
        acceptOutputWeight Hout ε (pepsState hD δ C v₀) := by
    linarith
  exact lt_of_lt_of_le
    (mul_pos (layer0NoiseFloor_pos hD δ) (isStarProjection_trace_re_pos_of_ne_zero hProjP hNe))
    hLower

/-! ### Physical trace-preserving CPTP extended adversaries (`BGV26 Definition 3.29`) -/

/-- Equivalence splitting `OutBasis N × AdvMem` into `((On S × AdvMem) × Off S)` for a unitary
extended fault coupling `S ⊆ Fin N` to the adversary's private quantum memory `AdvMem`. -/
def advSplitEquiv {N : ℕ} (S : Finset (Fin N)) (AdvMem : Type*) :
    OutBasis N × AdvMem ≃ (On S × AdvMem) × Off S where
  toFun xa := (((Kitaev.splitSites S xa.1).1, xa.2), (Kitaev.splitSites S xa.1).2)
  invFun p := ((Kitaev.splitSites S).symm (p.1.1, p.2), p.1.2)
  left_inv := by rintro ⟨x, a⟩; simp
  right_inv := by rintro ⟨⟨xOn, a⟩, xOff⟩; simp

/-- Non-Markovian physical CPTP adversarial execution (`arXiv:2608.16857v2`, Definition 3.29
"extended fault"): across `D + 1` intervention steps (`0` before Layer `0`, `1, …, D - 1` between
layers, and `D` after Layer `D - 1`), the adversary selects at most `r` circuit wires
`corrupted t` per step and applies an arbitrary joint unitary coupling `corrupted t` to a private
quantum memory register `AdvMem`. -/
structure ExtendedAdversary (D N r : ℕ) (AdvMem : Type*)
    [Fintype AdvMem] [DecidableEq AdvMem] where
  initMem : AdvMem → ℂ
  initMem_normSq : Kitaev.vectorNormSq initMem = 1
  corrupted : Fin (D + 1) → Finset (Fin N)
  corrupted_card_le : ∀ t : Fin (D + 1), (corrupted t).card ≤ r
  faultUnitary : ∀ t : Fin (D + 1), Matrix.unitaryGroup (On (corrupted t) × AdvMem) ℂ

/-- Step-`t` extended fault lifted to the joint `OutBasis N × AdvMem` space. -/
def ExtendedAdversary.stepOp {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (E : ExtendedAdversary D N r AdvMem) (t : Fin (D + 1)) :
    Op (OutBasis N × AdvMem) :=
  Kitaev.inflate (advSplitEquiv (E.corrupted t) AdvMem) (E.faultUnitary t).val

theorem ExtendedAdversary.stepOp_mem_unitaryGroup {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (E : ExtendedAdversary D N r AdvMem) (t : Fin (D + 1)) :
    E.stepOp t ∈ Matrix.unitaryGroup (OutBasis N × AdvMem) ℂ :=
  Kitaev.inflate_unitary (advSplitEquiv (E.corrupted t) AdvMem) (E.faultUnitary t).property

/-- Total dilated unitary on `OutBasis N × AdvMem` for a depth-`D` adversarial execution. -/
def advTotalUnitary {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (C : PEPSCircuit D N) (E : ExtendedAdversary D N r AdvMem) :
    Op (OutBasis N × AdvMem) :=
  (((List.finRange D).reverse).map fun ℓ : Fin D =>
    E.stepOp ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ *
      ((C ℓ).unitary ⊗ₖ (1 : Op AdvMem))).prod *
    E.stepOp ⟨0, Nat.zero_lt_succ D⟩

theorem advTotalUnitary_mem_unitaryGroup {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (C : PEPSCircuit D N) (E : ExtendedAdversary D N r AdvMem) :
    advTotalUnitary C E ∈ Matrix.unitaryGroup (OutBasis N × AdvMem) ℂ := by
  have hKron : ∀ ℓ : Fin D,
      ((C ℓ).unitary ⊗ₖ (1 : Op AdvMem)) ∈ Matrix.unitaryGroup (OutBasis N × AdvMem) ℂ := by
    intro ℓ
    rw [Matrix.mem_unitaryGroup_iff']
    change ((C ℓ).unitary ⊗ₖ (1 : Op AdvMem))ᴴ * ((C ℓ).unitary ⊗ₖ (1 : Op AdvMem)) = 1
    have hCU : (C ℓ).unitaryᴴ * (C ℓ).unitary = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (C ℓ).unitary_mem_unitaryGroup
    rw [TruthMines.Core.kronecker_conjTranspose, Matrix.conjTranspose_one,
      TruthMines.Core.kronecker_mul_kronecker, hCU, one_mul, Matrix.one_kronecker_one]
  have hProd : ∀ (xs : List (Fin D)),
      ((xs.map fun ℓ : Fin D =>
        E.stepOp ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ *
          ((C ℓ).unitary ⊗ₖ (1 : Op AdvMem))).prod) ∈
        Matrix.unitaryGroup (OutBasis N × AdvMem) ℂ := by
    intro xs
    induction xs with
    | nil =>
        change (1 : Op (OutBasis N × AdvMem)) ∈ Matrix.unitaryGroup _ ℂ
        exact Matrix.mem_unitaryGroup_iff'.mpr (by simp)
    | cons ℓ rest ih =>
        rw [List.map_cons, List.prod_cons]
        exact mul_mem (mul_mem (E.stepOp_mem_unitaryGroup _) (hKron ℓ)) ih
  exact mul_mem (hProd _) (E.stepOp_mem_unitaryGroup _)

/-- Joint circuit-and-memory pure state at the end of an adversarial execution from `v₀`. -/
def advFinalVec {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (C : PEPSCircuit D N) (E : ExtendedAdversary D N r AdvMem)
    (v₀ : OutBasis N → ℂ) : OutBasis N × AdvMem → ℂ :=
  advTotalUnitary C E *ᵥ fun xa => v₀ xa.1 * E.initMem xa.2

theorem advFinalVec_vectorNormSq {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (C : PEPSCircuit D N) (E : ExtendedAdversary D N r AdvMem)
    {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1) :
    Kitaev.vectorNormSq (advFinalVec C E v₀) = 1 := by
  unfold advFinalVec
  rw [Kitaev.vectorNormSq_unitary (advTotalUnitary_mem_unitaryGroup C E)]
  unfold Kitaev.vectorNormSq
  rw [Fintype.sum_prod_type]
  have hFactor :
      (∑ x : OutBasis N, ∑ a : AdvMem, ‖v₀ x * E.initMem a‖ ^ 2) =
        (∑ x : OutBasis N, ‖v₀ x‖ ^ 2) * (∑ a : AdvMem, ‖E.initMem a‖ ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [norm_mul, mul_pow]
  rw [hFactor]
  change Kitaev.vectorNormSq v₀ * Kitaev.vectorNormSq E.initMem = 1
  rw [hv₀, E.initMem_normSq, mul_one]

/-- Output reduced `DensityMatrix (OutBasis N)` of a CPTP extended adversarial execution, obtained
by tracing out the adversary's private quantum memory `AdvMem`. -/
def advOutputDensity {D N r : ℕ} {AdvMem : Type*}
    [Fintype AdvMem] [DecidableEq AdvMem]
    (C : PEPSCircuit D N) (E : ExtendedAdversary D N r AdvMem)
    {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1) :
    DensityMatrix (OutBasis N) where
  mat := partialTraceRight (outerSelf (advFinalVec C E v₀))
  posSemidef := posSemidef_partialTraceRight (outerSelf_posSemidef _)
  trace_one := by
    simp only [Matrix.trace, Matrix.diag_apply, partialTraceRight_apply, outerSelf, Matrix.of_apply]
    rw [← Fintype.sum_prod_type
      (f := fun xa => advFinalVec C E v₀ xa * star (advFinalVec C E v₀ xa))]
    have hSq :
        (∑ xa : OutBasis N × AdvMem,
          advFinalVec C E v₀ xa * star (advFinalVec C E v₀ xa)) =
          ∑ xa : OutBasis N × AdvMem, ((‖advFinalVec C E v₀ xa‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun xa _ => ?_
      rw [mul_comm]
      exact TruthMines.Core.complex_star_mul_eq_norm_sq _
    rw [hSq, ← Complex.ofReal_sum]
    change (Kitaev.vectorNormSq (advFinalVec C E v₀) : ℂ) = 1
    rw [advFinalVec_vectorNormSq C E hv₀, Complex.ofReal_one]

/-- `(r, ε', s_max)`-CPTP adversarial soundness: every non-Markovian extended adversary with
per-step wire budget `r` and arbitrary finite private memory `AdvMem : Type` causes output
acceptance `Π_{|z| ≤ ε' p}` with probability at most `s_max`. -/
def IsCPTPSound {D N w p : ℕ} (C : PEPSCircuit D N) {v₀ : OutBasis N → ℂ}
    (hv₀ : Kitaev.vectorNormSq v₀ = 1) (Hout : CommutingOutputChecks N w p)
    (r : ℕ) (ε' sMax : ℝ) : Prop :=
  ∀ (AdvMem : Type) [Fintype AdvMem] [DecidableEq AdvMem]
    (E : ExtendedAdversary D N r AdvMem),
    (hsInner (Hout.acceptSubspaceProj ε') (advOutputDensity C E hv₀).mat).re ≤ sMax

/-- Predicate asserting that `ρ_mix : DensityMatrix (OutBasis N)` lies in the convex hull of output
states of `r`-corrupted CPTP extended adversarial executions from `v₀` (across arbitrary finite
adversary memory types `AdvMem`). -/
def IsCPTPAdversaryMixture {D N : ℕ} (C : PEPSCircuit D N) {v₀ : OutBasis N → ℂ}
    (hv₀ : Kitaev.vectorNormSq v₀ = 1) (r : ℕ)
    (ρmix : DensityMatrix (OutBasis N)) : Prop :=
  ∃ (m : ℕ) (prob : Fin m → ℝ) (ρs : Fin m → DensityMatrix (OutBasis N)),
    (∀ idx : Fin m, 0 ≤ prob idx) ∧
    (∑ idx : Fin m, prob idx) = 1 ∧
    (∀ idx : Fin m,
      ∃ (AdvMem : Type) (_ : Fintype AdvMem) (_ : DecidableEq AdvMem)
        (E : ExtendedAdversary D N r AdvMem),
        ρs idx = advOutputDensity C E hv₀) ∧
    ρmix.mat = ∑ idx : Fin m, (prob idx : ℂ) • (ρs idx).mat

theorem cptpMixture_accept_le {D N w p : ℕ} {C : PEPSCircuit D N}
    {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1)
    {Hout : CommutingOutputChecks N w p} {r : ℕ} {ε' sMax : ℝ}
    (hSound : IsCPTPSound C hv₀ Hout r ε' sMax)
    {ρmix : DensityMatrix (OutBasis N)} (hMix : IsCPTPAdversaryMixture C hv₀ r ρmix) :
    (hsInner (Hout.acceptSubspaceProj ε') ρmix.mat).re ≤ sMax := by
  rcases hMix with ⟨m, prob, ρs, hProb0, hProbSum, hAdv, hMat⟩
  have hEach : ∀ idx : Fin m,
      (hsInner (Hout.acceptSubspaceProj ε') (ρs idx).mat).re ≤ sMax := by
    intro idx
    rcases hAdv idx with ⟨AdvMem, hMemFin, hMemDec, E, hEq⟩
    rw [hEq]
    exact @hSound AdvMem hMemFin hMemDec E
  have hLin :
      (hsInner (Hout.acceptSubspaceProj ε') ρmix.mat).re =
        ∑ idx : Fin m,
          prob idx * (hsInner (Hout.acceptSubspaceProj ε') (ρs idx).mat).re := by
    rw [hMat]
    unfold hsInner
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [Algebra.mul_smul_comm, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hLin]
  calc
    (∑ idx : Fin m,
      prob idx * (hsInner (Hout.acceptSubspaceProj ε') (ρs idx).mat).re)
        ≤ ∑ idx : Fin m, prob idx * sMax :=
          Finset.sum_le_sum fun idx _ =>
            mul_le_mul_of_nonneg_left (hEach idx) (hProb0 idx)
    _ = (∑ idx : Fin m, prob idx) * sMax := (Finset.sum_mul _ _ _).symm
    _ = sMax := by rw [hProbSum, one_mul]

/-- **Model Separation Between Physical CPTP Adversarial Fault-Tolerance (`BGV26 Definition 3.29`)
and `ABN24 Definition 4.2` Linear-Span Soundness (`Theorem 2a`, Subsampled & Exact Forms)**:
1. **Encoded / Macroscopic Output Form (`k`-check subsampling)**: On any `(r, ε', s_max)`-CPTP-sound
   circuit `(C, v₀, Hout)` (`0 ≤ ε₁ < ε' ≤ 1`, `0 < p`) with `F.bareHamiltonian *ᵥ v₀ = 0` and
   `s₀ = acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀) > 0`, for every `k : ℕ` there exists
   `I ⊆ Fin p` (`I.card ≤ k`) such that `Ψ_post = postselectState Hout I (pepsState hD δ C v₀)` is
   a `(k * w)`-combinatorial state (`violatedParentTerms ≤ k * w`, `⟨H_parent⟩ ≤ k * w`) whose
   output reduced density matrix has trace distance
   `1 - s_max - (1 / s₀) * ((1 - ε') / (1 - ε₁)) ^ k ≤ traceDistance ρ_post ρ_mix`
   from **every** convex mixture `ρ_mix` of `r`-corrupted CPTP extended adversarial executions.
2. **Unconditional Full-`ker(H_out)` Form**: Whenever `Hout.acceptSubspaceProj 0 ≠ 0` and
   `0 ≤ ε'`, `s_0(pepsState hD δ C v₀) > 0` holds **automatically for all `δ ∈ (0, 1]^{D × N}`**,
   and `Ψ_post = postselectState Hout univ (pepsState hD δ C v₀)` is a `(p * w)`-combinatorial
   state with `⟨H_out⟩ = 0` and `1 - s_max ≤ traceDistance ρ_post ρ_mix`. -/
theorem boundary_postselection_breaks_cptp_fault_tolerance {D N w p : ℕ}
    (hD : 0 < D) (hp : 0 < p) (δ : InjectivityMap D N)
    (F : InputCheckFamily N) (C : PEPSCircuit D N) (Hout : CommutingOutputChecks N w p)
    {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1)
    (hv₀_ker : F.bareHamiltonian *ᵥ v₀ = 0)
    (r : ℕ) {ε₁ ε' sMax : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁lt : ε₁ < ε') (hε'1 : ε' ≤ 1)
    (hSound : IsCPTPSound C hv₀ Hout r ε' sMax) :
    (0 < acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀) →
      ∀ k : ℕ, ∃ I : Finset (Fin p),
        I.card ≤ k ∧
        ∃ hNormPost : Kitaev.vectorNormSq (postselectState Hout I (pepsState hD δ C v₀)) = 1,
          let Ψpost := postselectState Hout I (pepsState hD δ C v₀)
          violatedParentTerms hD δ F C Ψpost ≤ k * w ∧
          Kitaev.energy (parentHamiltonian hD δ F C) Ψpost ≤ (k * w : ℝ) ∧
          ∀ ρmix : DensityMatrix (OutBasis N),
            IsCPTPAdversaryMixture C hv₀ r ρmix →
              1 - sMax -
                (1 / acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀)) *
                  ((1 - ε') / (1 - ε₁)) ^ k ≤
                traceDistance (outputDensityMatrix Ψpost hNormPost) ρmix) ∧
    (Hout.acceptSubspaceProj 0 ≠ 0 →
      ∃ hNormUniv : Kitaev.vectorNormSq (postselectState Hout univ (pepsState hD δ C v₀)) = 1,
        let Ψuniv := postselectState Hout univ (pepsState hD δ C v₀)
        violatedParentTerms hD δ F C Ψuniv ≤ p * w ∧
        Kitaev.energy (parentHamiltonian hD δ F C) Ψuniv ≤ (p * w : ℝ) ∧
        Kitaev.energy Hout.onPEPS Ψuniv = 0 ∧
        ∀ ρmix : DensityMatrix (OutBasis N),
          IsCPTPAdversaryMixture C hv₀ r ρmix →
            1 - sMax ≤ traceDistance (outputDensityMatrix Ψuniv hNormUniv) ρmix) := by
  have hNormGS : Kitaev.vectorNormSq (pepsState hD δ C v₀) = 1 :=
    pepsState_vectorNormSq hD δ C hv₀
  have hKerGS : parentHamiltonian hD δ F C *ᵥ pepsState hD δ C v₀ = 0 :=
    (pepsState_mem_ker_parentHamiltonian hD δ F C hv₀_ker).1
  have hEff : IsQuantumEffect (Hout.acceptSubspaceProj ε') :=
    isStarProjection_isQuantumEffect (Hout.acceptSubspaceProj_isStarProjection ε')
  have hHelstrom : ∀ (Ψ : PEPSBasis D N → ℂ) (hN : Kitaev.vectorNormSq Ψ = 1)
      (ρmix : DensityMatrix (OutBasis N)),
      IsCPTPAdversaryMixture C hv₀ r ρmix →
        acceptOutputWeight Hout ε' Ψ - sMax ≤
          traceDistance (outputDensityMatrix Ψ hN) ρmix := by
    intro Ψ hN ρmix hMix
    have hVar :=
      re_hsInner_effect_sub_le_traceDistance (outputDensityMatrix Ψ hN) ρmix hEff
    have hDiff :
        (hsInner (Hout.acceptSubspaceProj ε')
          ((outputDensityMatrix Ψ hN).mat - ρmix.mat)).re =
          acceptOutputWeight Hout ε' Ψ -
            (hsInner (Hout.acceptSubspaceProj ε') ρmix.mat).re := by
      rw [acceptOutputWeight_eq_re_hsInner Hout ε' hN]
      unfold hsInner
      rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    have hMixUb := cptpMixture_accept_le hv₀ hSound hMix
    linarith
  refine ⟨?_, ?_⟩
  · intro hs₀ k
    obtain ⟨I, hCardI, _, hNormPost, _, _, hViol, hParE, hAccTail, _⟩ :=
      boundary_postselection_collapse hD hp δ F C Hout k hε₁0 hε₁lt hε'1 hNormGS hKerGS hs₀
    refine ⟨I, hCardI, hNormPost, hViol, hParE, fun ρmix hMix => ?_⟩
    have hH := hHelstrom _ hNormPost ρmix hMix
    linarith
  · intro hNe0
    have hs₀ : 0 < acceptOutputWeight Hout 0 (pepsState hD δ C v₀) :=
      pepsState_acceptOutputWeight_pos_of_ne_zero hD δ C Hout 0 hv₀ hNe0
    obtain ⟨hNormUniv, hViol, hParE, hOutE0, hAcc1⟩ :=
      boundary_postselection_exact_zero hD δ F C Hout hKerGS hs₀
    refine ⟨hNormUniv, hViol, hParE, hOutE0, fun ρmix hMix => ?_⟩
    have hε'0 : 0 ≤ ε' := le_trans hε₁0 (le_of_lt hε₁lt)
    have hH := hHelstrom _ hNormUniv ρmix hMix
    rw [hAcc1 ε' hε'0] at hH
    exact hH

/-! ### Explicit unconditional separation witness (`Theorem 2b`: `traceDistance = 1`) -/

/-- Single-wire computational-basis projector `|b⟩⟨b|` on `On {j}`. -/
def bitProjOn {N : ℕ} (j : Fin N) (b : Fin 2) : Op (On ({j} : Finset (Fin N))) :=
  Matrix.diagonal fun f => if f ⟨j, mem_singleton_self j⟩ = b then (1 : ℂ) else 0

theorem bitProjOn_isStarProjection {N : ℕ} (j : Fin N) (b : Fin 2) :
    IsStarProjection (bitProjOn j b) := by
  refine ⟨?_, ?_⟩
  · change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext f
    by_cases h : f ⟨j, mem_singleton_self j⟩ = b <;> simp [h]
  · change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext f
    by_cases h : f ⟨j, mem_singleton_self j⟩ = b <;> simp [h]

theorem liftSingle_bitProjOn {N : ℕ} (j : Fin N) (b : Fin 2) :
    liftSingle {j} (bitProjOn j b) =
      Matrix.diagonal fun x : OutBasis N => if x j = b then (1 : ℂ) else 0 := by
  unfold liftSingle Kitaev.lift bitProjOn
  rw [Kitaev.inflate_diagonal]
  rfl

/-- Single-wire identity `LayerGate` on `{j}`. -/
def idLayerGate {N : ℕ} (j : Fin N) : LayerGate N where
  wires := {j}
  matrix := 1

/-- `N`-wire identity `CircuitLayer` decomposing `OutBasis N` into `N` single-wire `1` gates. -/
def idCircuitLayer (N : ℕ) : CircuitLayer N where
  numGates := N
  gates := idLayerGate
  pairwise_disjoint := fun _ _ hne => Finset.disjoint_singleton.mpr hne
  covers_all := fun j => ⟨j, mem_singleton_self j⟩

theorem idCircuitLayer_unitary (N : ℕ) : (idCircuitLayer N).unitary = 1 := by
  unfold CircuitLayer.unitary idCircuitLayer
  have h1 : (fun i : Fin N => (idLayerGate i).onWires) = fun _ => (1 : Op (OutBasis N)) := by
    funext i
    unfold LayerGate.onWires idLayerGate liftSingle Kitaev.lift
    exact Kitaev.inflate_one _
  rw [h1, List.ofFn_const, List.prod_replicate, one_pow]

/-- Depth-`D`, width-`N` identity circuit `idPEPSCircuit D N`. -/
def idPEPSCircuit (D N : ℕ) : PEPSCircuit D N :=
  fun _ => idCircuitLayer N

/-- Computational-basis input vector `|1^N⟩` on `OutBasis N`. -/
def allOnesInput (N : ℕ) : OutBasis N → ℂ :=
  fun x => if x = (fun _ => 1) then 1 else 0

theorem allOnesInput_vectorNormSq (N : ℕ) :
    Kitaev.vectorNormSq (allOnesInput N) = 1 := by
  unfold Kitaev.vectorNormSq allOnesInput
  rw [Finset.sum_eq_single (fun _ : Fin N => (1 : Fin 2))]
  · simp
  · intro x _ hne; simp [hne]
  · intro habs; exact (habs (mem_univ _)).elim

/-- `N` single-wire input projectors `|0⟩⟨0|_j` uniquely pinning `|1^N⟩` on `Column 1`. -/
def allOnesInputChecks (N : ℕ) : InputCheckFamily N where
  numChecks := N
  checks := fun j =>
    { wires := {j}
      op := bitProjOn j 0
      posSemidef := isStarProjection_posSemidef (bitProjOn_isStarProjection j 0)
      le_one := isStarProjection_posSemidef (bitProjOn_isStarProjection j 0).one_sub }

theorem allOnesInputChecks_bareHamiltonian_mulVec (N : ℕ) :
    (allOnesInputChecks N).bareHamiltonian *ᵥ allOnesInput N = 0 := by
  unfold InputCheckFamily.bareHamiltonian allOnesInputChecks
  dsimp
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun j _ => ?_
  change liftSingle {j} (bitProjOn j 0) *ᵥ allOnesInput N = 0
  rw [liftSingle_bitProjOn]
  ext x
  rw [Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases hx : x = fun _ => 1
  · subst hx; simp [allOnesInput]
  · simp [allOnesInput, hx]

theorem totalParentTerms_allOnes (D N : ℕ) :
    totalParentTerms (allOnesInputChecks N) (idPEPSCircuit D N) = (D + 1) * N := by
  unfold totalParentTerms allOnesInputChecks idPEPSCircuit idCircuitLayer
  simp
  ring

/-- `p`-wire `1`-local commuting output checks `|1⟩⟨1|_{i}` on the first `p ≤ N` wires (`w = 1`),
whose zero-energy subspace requires all `p` code wires to be in state `|0⟩`. -/
def prefixZeroChecks (N p : ℕ) (hpN : p ≤ N) : CommutingOutputChecks N 1 p where
  terms := fun i =>
    { wires := {⟨i.val, lt_of_lt_of_le i.isLt hpN⟩}
      card_le := by simp
      localOp := bitProjOn ⟨i.val, lt_of_lt_of_le i.isLt hpN⟩ 1
      isProj := bitProjOn_isStarProjection _ 1 }
  pairwise_commute := by
    intro i₁ i₂
    change liftSingle _ (bitProjOn _ 1) * liftSingle _ (bitProjOn _ 1) =
      liftSingle _ (bitProjOn _ 1) * liftSingle _ (bitProjOn _ 1)
    rw [liftSingle_bitProjOn, liftSingle_bitProjOn, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring

private theorem list_map_diagonal_prod {α ι : Type*} [Fintype α] [DecidableEq α]
    (xs : List ι) (f : ι → α → ℂ) :
    ((xs.map fun i => Matrix.diagonal (f i)).prod) =
      Matrix.diagonal fun x => ((xs.map fun i => f i x).prod) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil]
      exact Matrix.diagonal_one.symm
  | cons i rest ih =>
      simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

private theorem prefixZeroChecks_acceptSubspaceProj_eq_diagonal {N p : ℕ} (hpN : p ≤ N)
    {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'lt : ε' * (p : ℝ) < 1) :
    (prefixZeroChecks N p hpN).acceptSubspaceProj ε' =
      Matrix.diagonal fun x : OutBasis N =>
        (((List.finRange p).map fun i : Fin p =>
          if x ⟨i.val, lt_of_lt_of_le i.isLt hpN⟩ = 1 then (0 : ℂ) else 1).prod) := by
  unfold CommutingOutputChecks.acceptSubspaceProj
  rw [Finset.sum_eq_single (fun _ : Fin p => false)]
  · have hWt0 : ((syndromeWeight (fun _ : Fin p => false) : ℕ) : ℝ) ≤ ε' * (p : ℝ) := by
      have h0 : syndromeWeight (fun _ : Fin p => false) = 0 := by
        simp [syndromeWeight]
      rw [h0, Nat.cast_zero]
      exact mul_nonneg hε'0 (Nat.cast_nonneg p)
    rw [ite_eq_left hWt0]
    unfold CommutingOutputChecks.syndromeProj
    have hMap :
        ((List.finRange p).map fun i : Fin p =>
          if false = true then ((prefixZeroChecks N p hpN).terms i).op
          else 1 - ((prefixZeroChecks N p hpN).terms i).op) =
          (List.finRange p).map fun i : Fin p =>
            Matrix.diagonal fun x : OutBasis N =>
              if x ⟨i.val, lt_of_lt_of_le i.isLt hpN⟩ = 1 then (0 : ℂ) else 1 := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      change 1 - liftSingle _ (bitProjOn _ 1) = _
      rw [liftSingle_bitProjOn]
      ext x y
      by_cases hxy : x = y
      · subst hxy
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq]
        split_ifs <;> norm_num
      · simp [Matrix.sub_apply, Matrix.one_apply_ne hxy, Matrix.diagonal_apply_ne _ hxy]
    rw [hMap, list_map_diagonal_prod]
  · intro z _ hne
    have hHasTrue : ∃ i : Fin p, z i = true := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      cases hzi : z i
      · exact (hi hzi).elim
      · exact ⟨i, hzi⟩
    obtain ⟨i₀, hi₀⟩ := hHasTrue
    have hCard1 : 1 ≤ syndromeWeight z :=
      Finset.one_le_card.mpr ⟨i₀, Finset.mem_filter.mpr ⟨mem_univ i₀, hi₀⟩⟩
    have hNotLe : ¬ ((syndromeWeight z : ℝ) ≤ ε' * (p : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (syndromeWeight z : ℝ) := by exact_mod_cast hCard1
      linarith
    exact ite_eq_right hNotLe
  · intro habs; exact (habs (mem_univ _)).elim

theorem prefixZeroChecks_acceptSubspaceProj_zero_ne_zero {N p : ℕ} (hpN : p ≤ N) :
    (prefixZeroChecks N p hpN).acceptSubspaceProj 0 ≠ 0 := by
  intro hZero
  have hDiag :=
    prefixZeroChecks_acceptSubspaceProj_eq_diagonal hpN (le_rfl : (0 : ℝ) ≤ 0) (by norm_num)
  have hAt0 := congrFun (congrFun hZero (fun _ => 0)) (fun _ => 0)
  rw [hDiag] at hAt0
  simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply] at hAt0
  have hOnes :
      (((List.finRange p).map fun _i : Fin p =>
        if (0 : Fin 2) = 1 then (0 : ℂ) else 1).prod) = 1 := by
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [h01, List.map_const']
  rw [hOnes] at hAt0
  exact one_ne_zero hAt0

theorem prefixZeroChecks_isCPTPSound {D N p r : ℕ} (hpN : p ≤ N)
    (hBudget : (D + 1) * r < p) {ε' : ℝ} (hε'0 : 0 ≤ ε') (hε'lt : ε' * (p : ℝ) < 1) :
    IsCPTPSound (idPEPSCircuit D N) (allOnesInput_vectorNormSq N)
      (prefixZeroChecks N p hpN) r ε' 0 := by
  intro AdvMem _ _ E
  let wireEmb : Fin p ↪ Fin N :=
    ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hpN⟩, fun a b h => Fin.ext (Fin.mk.inj h)⟩
  let prefixSet : Finset (Fin N) := (univ : Finset (Fin p)).map wireEmb
  let badWires : Finset (Fin N) := (univ : Finset (Fin (D + 1))).biUnion E.corrupted
  have hBadLe : badWires.card ≤ (D + 1) * r := by
    calc
      badWires.card ≤ ∑ t : Fin (D + 1), (E.corrupted t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin (D + 1), r := Finset.sum_le_sum fun t _ => E.corrupted_card_le t
      _ = (D + 1) * r := by simp
  have hPrefCard : prefixSet.card = p := by simp [prefixSet]
  have hNotSub : ¬ (prefixSet ⊆ badWires) := by
    intro hSub
    have hLe := Finset.card_le_card hSub
    omega
  obtain ⟨j₀, hj₀Pref, hj₀Clean⟩ := Finset.not_subset.mp hNotSub
  rcases Finset.mem_map.mp hj₀Pref with ⟨i₀, _, rfl⟩
  have hClean : ∀ t : Fin (D + 1), wireEmb i₀ ∉ E.corrupted t := by
    intro t ht
    exact hj₀Clean (Finset.mem_biUnion.mpr ⟨t, mem_univ t, ht⟩)
  let Inv : (OutBasis N × AdvMem → ℂ) → Prop :=
    fun ψ => ∀ xa : OutBasis N × AdvMem, xa.1 (wireEmb i₀) = 0 → ψ xa = 0
  have hStepInv : ∀ (t : Fin (D + 1)) {ψ : OutBasis N × AdvMem → ℂ},
      Inv ψ → Inv (E.stepOp t *ᵥ ψ) := by
    intro t ψ hΨ xa hxa0
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun yb _ => ?_
    unfold ExtendedAdversary.stepOp
    rw [Kitaev.inflate_apply]
    split_ifs with hOff
    · have hAt : xa.1 (wireEmb i₀) = yb.1 (wireEmb i₀) :=
        congrFun hOff ⟨wireEmb i₀, hClean t⟩
      rw [hΨ yb (hAt.symm.trans hxa0), mul_zero]
    · exact zero_mul _
  have hKronId : ∀ ℓ : Fin D,
      ((idPEPSCircuit D N ℓ).unitary ⊗ₖ (1 : Op AdvMem)) = 1 := by
    intro ℓ
    change ((idCircuitLayer N).unitary ⊗ₖ (1 : Op AdvMem)) = 1
    rw [idCircuitLayer_unitary, Matrix.one_kronecker_one]
  have hListInv : ∀ (xs : List (Fin D)) {ψ : OutBasis N × AdvMem → ℂ},
      Inv ψ →
      Inv ((((xs.map fun ℓ : Fin D =>
        E.stepOp ⟨ℓ.val + 1, Nat.succ_lt_succ ℓ.isLt⟩ *
          ((idPEPSCircuit D N ℓ).unitary ⊗ₖ (1 : Op AdvMem))).prod)) *ᵥ ψ) := by
    intro xs
    induction xs with
    | nil =>
        intro ψ hΨ
        simpa using hΨ
    | cons ℓ rest ih =>
        intro ψ hΨ
        rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hKronId ℓ, Matrix.one_mulVec]
        exact hStepInv _ (ih hΨ)
  have hInitInv : Inv (fun xa : OutBasis N × AdvMem => allOnesInput N xa.1 * E.initMem xa.2) := by
    intro xa hxa0
    have hne : xa.1 ≠ fun _ => 1 := by
      intro hEq
      have h1 : xa.1 (wireEmb i₀) = 1 := congrFun hEq (wireEmb i₀)
      rw [hxa0] at h1
      exact zero_ne_one h1
    simp [allOnesInput, hne]
  have hFinalInv : Inv (advFinalVec (idPEPSCircuit D N) E (allOnesInput N)) := by
    unfold advFinalVec advTotalUnitary
    rw [← Matrix.mulVec_mulVec]
    exact hListInv _ (hStepInv ⟨0, Nat.zero_lt_succ D⟩ hInitInv)
  have hTraceZero :
      hsInner ((prefixZeroChecks N p hpN).acceptSubspaceProj ε')
        (advOutputDensity (idPEPSCircuit D N) E (allOnesInput_vectorNormSq N)).mat = 0 := by
    rw [prefixZeroChecks_acceptSubspaceProj_eq_diagonal hpN hε'0 hε'lt]
    unfold hsInner
    rw [Matrix.diagonal_conjTranspose]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, Pi.star_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx0 : x (wireEmb i₀) = 0
    · have hRho0 :
          (advOutputDensity (idPEPSCircuit D N) E (allOnesInput_vectorNormSq N)).mat x x = 0 := by
        dsimp [advOutputDensity]
        refine Finset.sum_eq_zero fun a _ => ?_
        dsimp [outerSelf]
        rw [hFinalInv (x, a) hx0, zero_mul]
      rw [hRho0, mul_zero]
    · have hx1 : x (wireEmb i₀) = 1 := by
        generalize hb : x (wireEmb i₀) = b at hx0 ⊢
        fin_cases b
        · exact (hx0 rfl).elim
        · rfl
      have hProd0 :
          (((List.finRange p).map fun i : Fin p =>
            if x ⟨i.val, lt_of_lt_of_le i.isLt hpN⟩ = 1 then (0 : ℂ) else 1).prod) = 0 := by
        refine List.prod_eq_zero (List.mem_map.mpr ⟨i₀, List.mem_finRange i₀, ?_⟩)
        change (if x (wireEmb i₀) = 1 then (0 : ℂ) else 1) = 0
        rw [ite_eq_left hx1]
      rw [hProd0, star_zero, zero_mul]
  rw [hTraceZero, Complex.zero_re]

/-- **Unconditional Separation Witness Between CPTP Fault-Tolerance (`BGV26 Definition 3.29`) and
`ABN24 Theorem 4.3` / `Theorem 4.4` (`Theorem 2b`, Exact `traceDistance = 1`)**:
For **every** depth `0 < D`, **every** per-step wire budget `r : ℕ`, **every** check count `p` and
width `N` with `(D + 1) * r < p` and `p ≤ N`, and **every** location-varying injectivity map
`δ : InjectivityMap D N`:
1. `(idPEPSCircuit D N, allOnesInput N, prefixZeroChecks N p hpN)` is unconditionally
   `(r, 1 / (2 * p), 0)`-CPTP-sound (`s_max = 0`) against **all** non-Markovian extended
   adversaries with arbitrary finite quantum memory `AdvMem` (`BGV26 Definition 3.29`).
2. `totalParentTerms (allOnesInputChecks N) (idPEPSCircuit D N) = (D + 1) * N`.
3. Full boundary postselection `Ψ_univ = postselectState (prefixZeroChecks N p hpN) univ
   (pepsState hD δ (idPEPSCircuit D N) (allOnesInput N))` is a unit vector with
   `violatedParentTerms ≤ p`, combinatorial violation fraction and normalized parent energy density
   both `≤ p / ((D + 1) * N)` (vanishing `O(1 / N) → 0` as `N → ∞`, arbitrarily below
   `ABN24 Theorem 4.3`'s `δ^{200 D} / (D + 1)` and `Theorem 4.4`'s `ε / (D + 1)` thresholds),
   `⟨H_out⟩ = 0`, and **exact unit trace distance `traceDistance ρ_univ ρ_mix = 1 > 1 / 10`** from
   **every** state `ρ_mix` in the convex hull of `r`-corrupted CPTP adversarial executions. -/
theorem repetitionMemory_cptp_counterexample {D N p r : ℕ}
    (hD : 0 < D) (hpN : p ≤ N) (hBudget : (D + 1) * r < p) (δ : InjectivityMap D N) :
    let F := allOnesInputChecks N
    let C := idPEPSCircuit D N
    let Hout := prefixZeroChecks N p hpN
    let hv₀ := allOnesInput_vectorNormSq N
    let Ψuniv := postselectState Hout univ (pepsState hD δ C (allOnesInput N))
    IsCPTPSound C hv₀ Hout r (1 / (2 * (p : ℝ))) 0 ∧
    totalParentTerms F C = (D + 1) * N ∧
    ∃ hNormUniv : Kitaev.vectorNormSq Ψuniv = 1,
      violatedParentTerms hD δ F C Ψuniv ≤ p ∧
      ((violatedParentTerms hD δ F C Ψuniv : ℝ) / (totalParentTerms F C : ℝ)) ≤
        (p : ℝ) / (((D + 1) * N : ℕ) : ℝ) ∧
      (Kitaev.energy (parentHamiltonian hD δ F C) Ψuniv / (totalParentTerms F C : ℝ)) ≤
        (p : ℝ) / (((D + 1) * N : ℕ) : ℝ) ∧
      Kitaev.energy Hout.onPEPS Ψuniv = 0 ∧
      ∀ ρmix : DensityMatrix (OutBasis N),
        IsCPTPAdversaryMixture C hv₀ r ρmix →
          traceDistance (outputDensityMatrix Ψuniv hNormUniv) ρmix = 1 := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) hBudget
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hε'pos : (0 : ℝ) < 1 / (2 * (p : ℝ)) := by positivity
  have hε'le1 : (1 / (2 * (p : ℝ))) ≤ 1 := by
    have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hε'mul : (1 / (2 * (p : ℝ))) * (p : ℝ) < 1 := by
    have hpNe : (p : ℝ) ≠ 0 := ne_of_gt hpR
    have hHalf : (1 / (2 * (p : ℝ))) * (p : ℝ) = 1 / 2 := by
      field_simp [hpNe]
    linarith
  have hSound :
      IsCPTPSound (idPEPSCircuit D N) (allOnesInput_vectorNormSq N)
        (prefixZeroChecks N p hpN) r (1 / (2 * (p : ℝ))) 0 :=
    prefixZeroChecks_isCPTPSound hpN hBudget (le_of_lt hε'pos) hε'mul
  have hTot : totalParentTerms (allOnesInputChecks N) (idPEPSCircuit D N) = (D + 1) * N :=
    totalParentTerms_allOnes D N
  obtain ⟨hNormUniv, hViol, hParE, hOutE0, hDistLb⟩ :=
    (boundary_postselection_breaks_cptp_fault_tolerance hD hp δ
      (allOnesInputChecks N) (idPEPSCircuit D N) (prefixZeroChecks N p hpN)
      (allOnesInput_vectorNormSq N) (allOnesInputChecks_bareHamiltonian_mulVec N)
      r (le_rfl : (0 : ℝ) ≤ 0) hε'pos hε'le1 hSound).2
      (prefixZeroChecks_acceptSubspaceProj_zero_ne_zero hpN)
  have hViolP :
      violatedParentTerms hD δ (allOnesInputChecks N) (idPEPSCircuit D N)
        (postselectState (prefixZeroChecks N p hpN) univ
          (pepsState hD δ (idPEPSCircuit D N) (allOnesInput N))) ≤ p := by
    simpa using hViol
  have hDenNonneg : (0 : ℝ) ≤ (((D + 1) * N : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨hSound, hTot, hNormUniv, hViolP, ?_, ?_, hOutE0, ?_⟩
  · rw [hTot]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hViolP) hDenNonneg
  · rw [hTot]
    have hParEP :
        Kitaev.energy
          (parentHamiltonian hD δ (allOnesInputChecks N) (idPEPSCircuit D N))
          (postselectState (prefixZeroChecks N p hpN) univ
            (pepsState hD δ (idPEPSCircuit D N) (allOnesInput N))) ≤ (p : ℝ) := by
      simpa using hParE
    exact div_le_div_of_nonneg_right hParEP hDenNonneg
  · intro ρmix hMix
    have hLb := hDistLb ρmix hMix
    have hUb :=
      traceDistance_le_one
        (outputDensityMatrix
          (postselectState (prefixZeroChecks N p hpN) univ
            (pepsState hD δ (idPEPSCircuit D N) (allOnesInput N))) hNormUniv)
        ρmix
    linarith


/-! ## Part 4: `q`-canceling energy-density collapse on `ABN24 Claim 5.3` compilations (`Theorem 3`) -/

theorem layer_numGates_mul_gateArity_ge {N : ℕ} (L : CircuitLayer N) (gMax : ℕ)
    (hg : ∀ i : Fin L.numGates, (L.gates i).wires.card ≤ gMax) :
    N ≤ L.numGates * gMax := by
  have hSub : (univ : Finset (Fin N)) ⊆
      (univ : Finset (Fin L.numGates)).biUnion fun i => (L.gates i).wires := by
    intro j _
    obtain ⟨i, hi⟩ := L.covers_all j
    exact Finset.mem_biUnion.mpr ⟨i, mem_univ i, hi⟩
  calc
    N = (univ : Finset (Fin N)).card := by simp
    _ ≤ ((univ : Finset (Fin L.numGates)).biUnion fun i => (L.gates i).wires).card :=
        Finset.card_le_card hSub
    _ ≤ ∑ i : Fin L.numGates, ((L.gates i).wires).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin L.numGates, gMax := Finset.sum_le_sum fun i _ => hg i
    _ = L.numGates * gMax := by simp

theorem totalParentTerms_mul_gateArity_ge {D N : ℕ} (F : InputCheckFamily N)
    (C : PEPSCircuit D N) (gMax : ℕ)
    (hg : ∀ (ℓ : Fin D) (i : Fin (C ℓ).numGates), ((C ℓ).gates i).wires.card ≤ gMax) :
    D * N ≤ totalParentTerms F C * gMax := by
  calc
    D * N = ∑ _ℓ : Fin D, N := by simp
    _ ≤ ∑ ℓ : Fin D, (C ℓ).numGates * gMax :=
        Finset.sum_le_sum fun ℓ _ => layer_numGates_mul_gateArity_ge (C ℓ) gMax (hg ℓ)
    _ = (∑ ℓ : Fin D, (C ℓ).numGates) * gMax := (Finset.sum_mul _ _ _).symm
    _ ≤ (F.numChecks + ∑ ℓ : Fin D, (C ℓ).numGates) * gMax :=
        Nat.mul_le_mul_right gMax (Nat.le_add_left _ _)
    _ = totalParentTerms F C * gMax := rfl

/-- **`q`-Canceling Energy-Density Collapse on `ABN24 Claim 5.3` Fault-Tolerant PEPS Compilations
(`Theorem 3`)**:
Connecting the native physical `5`-local Feynman–Kitaev verifier floor on `alwaysRejectCircuit T out`
(`KitaevShallowFloor.lean`) to `boundary_postselection_collapse`:
1. **Zero-Error Base NO-Instance**: Whenever `out ∈ ancilla`, `alwaysRejectCircuit T out` rejects
   every initialized witness with probability `1` (`verifierAcceptMass = 0`).
2. **Order-Independent Single-Copy `Claim 5.3` Survival Floor**: For every `T ≥ 2` and every
   `L`-layer partition `part` of `Kitaev.VerifierTermIndex T ancilla`, the explicit witness
   `kitaevMaxClockAcceptVec T out` has `1 / 4 ≤ vectorNormSq (DL *ᵥ ξ₁)` (`(1 / 4) ^ q` across `q`
   parallel copies).
3. **`q`-Canceling Sublinear-Depth Collapse**: On any depth-`D`, width-`N` injective-PEPS circuit
   compilation `(δ, F, C, Hout, v₀)` (`0 < D`, `0 < q`, `q * (T + n) ≤ N`, `0 < p`, max gate wire
   arity `gMax`) of `q` parallel copies whose PEPS ground state preserves the `(1 / 4) ^ q`
   false-acceptance floor up to factor `1 - η` (`η < 1`,
   `(1 - η) * (1 / 4) ^ q ≤ acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀)`), subsampling
   `k = q * k₀` output checks (`k₀ : ℕ`) produces a unit state `Ψ_post` whose `q` factors cancel in
   the parent Hamiltonian density (`≤ (k₀ * w * gMax) / (D * (T + n))` independently of `q`) while
   driving output rejection tail and excess output energy density above `ε'` down by
   `(1 / (1 - η)) * (4 * ((1 - ε') / (1 - ε₁)) ^ k₀) ^ q`, uniformly across all
   `δ : InjectivityMap D N`. -/
theorem abn24_claim53_fault_tolerant_energy_density_collapse
    {T n L D N w p q gMax : ℕ}
    (hT2 : 2 ≤ T) (hq : 0 < q) (hD : 0 < D) (hp : 0 < p)
    (ancilla : Finset (Fin n)) (out : Fin n) (hout : out ∈ ancilla)
    (part : KitaevLayerPartition T (by omega) (alwaysRejectCircuit T out) ancilla out L)
    (hWidth : q * (T + n) ≤ N)
    (δ : InjectivityMap D N) (F : InputCheckFamily N) (C : PEPSCircuit D N)
    (hg : ∀ (ℓ : Fin D) (i : Fin (C ℓ).numGates), ((C ℓ).gates i).wires.card ≤ gMax)
    (Hout : CommutingOutputChecks N w p)
    {v₀ : OutBasis N → ℂ} (hv₀ : Kitaev.vectorNormSq v₀ = 1)
    (hv₀_ker : F.bareHamiltonian *ᵥ v₀ = 0)
    {ε₁ ε' η : ℝ} (hε₁0 : 0 ≤ ε₁) (hε₁lt : ε₁ < ε') (hε'1 : ε' ≤ 1) (hη : η < 1)
    (hCompiledFloor :
      (1 - η) * ((1 / 4 : ℝ) ^ q) ≤ acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀))
    (k₀ : ℕ) :
    (∀ (w_in : Kitaev.Data n → ℂ), Kitaev.isVerifierInput ancilla w_in →
      Kitaev.verifierAcceptMass (alwaysRejectCircuit T out) out w_in = 0) ∧
    ((1 / 4 : ℝ) ≤
      Kitaev.vectorNormSq
        (kitaevDetectabilityOp (by omega) (alwaysRejectCircuit T out) ancilla out part *ᵥ
          kitaevMaxClockAcceptVec T out)) ∧
    ∃ I : Finset (Fin p),
      I.card ≤ q * k₀ ∧
      let Ψpost := postselectState Hout I (pepsState hD δ C v₀)
      Kitaev.vectorNormSq Ψpost = 1 ∧
      inputParentHamiltonian hD δ F *ᵥ Ψpost = 0 ∧
      (∀ (ℓ : Fin D), ℓ.val + 1 < D →
        layerPropHamiltonian hD δ C ℓ *ᵥ Ψpost = 0) ∧
      ((violatedParentTerms hD δ F C Ψpost : ℝ) / (totalParentTerms F C : ℝ)) ≤
        ((k₀ * w * gMax : ℕ) : ℝ) / ((D : ℝ) * ((T + n : ℕ) : ℝ)) ∧
      (Kitaev.energy (parentHamiltonian hD δ F C) Ψpost / (totalParentTerms F C : ℝ)) ≤
        ((k₀ * w * gMax : ℕ) : ℝ) / ((D : ℝ) * ((T + n : ℕ) : ℝ)) ∧
      1 - acceptOutputWeight Hout ε' Ψpost ≤
        (1 / (1 - η)) * (4 * ((1 - ε') / (1 - ε₁)) ^ k₀) ^ q ∧
      (Kitaev.energy Hout.onPEPS Ψpost / (p : ℝ)) ≤
        ε' + (1 / (1 - η)) * (4 * ((1 - ε') / (1 - ε₁)) ^ k₀) ^ q := by
  have hNoInst : ∀ (w_in : Kitaev.Data n → ℂ), Kitaev.isVerifierInput ancilla w_in →
      Kitaev.verifierAcceptMass (alwaysRejectCircuit T out) out w_in = 0 :=
    kitaev_alwaysRejectCircuit_no_instance ancilla out hout
  have hFloor1 :
      (1 / 4 : ℝ) ≤
        Kitaev.vectorNormSq
          (kitaevDetectabilityOp (by omega) (alwaysRejectCircuit T out) ancilla out part *ᵥ
            kitaevMaxClockAcceptVec T out) :=
    (kitaev_claim53_single_copy_floor hT2 (alwaysRejectCircuit T out) ancilla out part).2.2.2
  have h1ηPos : 0 < 1 - η := sub_pos.mpr hη
  have hs₀Pos : 0 < acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀) :=
    lt_of_lt_of_le (mul_pos h1ηPos (pow_pos (by norm_num) q)) hCompiledFloor
  have hNormGS : Kitaev.vectorNormSq (pepsState hD δ C v₀) = 1 :=
    pepsState_vectorNormSq hD δ C hv₀
  have hKerGS : parentHamiltonian hD δ F C *ᵥ pepsState hD δ C v₀ = 0 :=
    (pepsState_mem_ker_parentHamiltonian hD δ F C hv₀_ker).1
  obtain ⟨I, hCardI, _, hNormPost, hInPost, hBulkPost, hViol, hParE, hAccTail, hOutE⟩ :=
    boundary_postselection_collapse hD hp δ F C Hout (q * k₀) hε₁0 hε₁lt hε'1
      hNormGS hKerGS hs₀Pos
  have hTNPos : 0 < T + n := by omega
  have hNPos : 0 < N := lt_of_lt_of_le (Nat.mul_pos hq hTNPos) hWidth
  have hTotGe : D * (q * (T + n)) ≤ totalParentTerms F C * gMax :=
    le_trans (Nat.mul_le_mul_left D hWidth) (totalParentTerms_mul_gateArity_ge F C gMax hg)
  have hDNPos : 0 < D * (q * (T + n)) := Nat.mul_pos hD (Nat.mul_pos hq hTNPos)
  have hTotPosNat : 0 < totalParentTerms F C := by
    by_contra hZero
    have hEq0 : totalParentTerms F C = 0 := Nat.eq_zero_of_not_pos hZero
    rw [hEq0, zero_mul] at hTotGe
    omega
  have hmPos : (0 : ℝ) < (totalParentTerms F C : ℝ) := Nat.cast_pos.mpr hTotPosNat
  have hDTPos : (0 : ℝ) < (D : ℝ) * ((T + n : ℕ) : ℝ) :=
    mul_pos (Nat.cast_pos.mpr hD) (Nat.cast_pos.mpr hTNPos)
  have hqPos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hTotGeR :
      (D : ℝ) * ((q : ℝ) * ((T + n : ℕ) : ℝ)) ≤
        (totalParentTerms F C : ℝ) * (gMax : ℝ) := by
    exact_mod_cast hTotGe
  have hDensityCancel : ∀ {A : ℝ}, 0 ≤ A → A ≤ (((q * k₀) * w : ℕ) : ℝ) →
      A / (totalParentTerms F C : ℝ) ≤
        ((k₀ * w * gMax : ℕ) : ℝ) / ((D : ℝ) * ((T + n : ℕ) : ℝ)) := by
    intro A hA0 hAUb
    rw [div_le_div_iff₀ hmPos hDTPos]
    apply le_of_mul_le_mul_left _ hqPos
    have hL :
        (q : ℝ) * (A * ((D : ℝ) * ((T + n : ℕ) : ℝ))) =
          A * ((D : ℝ) * ((q : ℝ) * ((T + n : ℕ) : ℝ))) := by ring
    have hR :
        (q : ℝ) * (((k₀ * w * gMax : ℕ) : ℝ) * (totalParentTerms F C : ℝ)) =
          (((q * k₀) * w : ℕ) : ℝ) * ((totalParentTerms F C : ℝ) * (gMax : ℝ)) := by
      push_cast; ring
    rw [hL, hR]
    exact mul_le_mul hAUb hTotGeR (by positivity) (by positivity)
  have hParNonneg :
      0 ≤ Kitaev.energy (parentHamiltonian hD δ F C)
        (postselectState Hout I (pepsState hD δ C v₀)) := by
    obtain ⟨R, hR⟩ :=
      CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (parentHamiltonian_posSemidef hD δ F C).nonneg
    have hGram : parentHamiltonian hD δ F C = Rᴴ * R := by
      rwa [← Matrix.star_eq_conjTranspose]
    rw [hGram, Kitaev.energy_gram]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTailUb :
      (1 / acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀)) *
        ((1 - ε') / (1 - ε₁)) ^ (q * k₀) ≤
        (1 / (1 - η)) * (4 * ((1 - ε') / (1 - ε₁)) ^ k₀) ^ q := by
    let ratio : ℝ := (1 - ε') / (1 - ε₁)
    have hRatio0 : 0 ≤ ratio :=
      div_nonneg (sub_nonneg.mpr hε'1) (sub_nonneg.mpr (le_trans (le_of_lt hε₁lt) hε'1))
    have hInvS₀ :
        1 / acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀) ≤
          (1 / (1 - η)) * ((4 : ℝ) ^ q) := by
      rw [div_le_iff₀ hs₀Pos]
      calc
        (1 : ℝ) = ((1 / (1 - η)) * ((4 : ℝ) ^ q)) * ((1 - η) * ((1 / 4 : ℝ) ^ q)) := by
          have h1ηNe : 1 - η ≠ 0 := ne_of_gt h1ηPos
          have hPow : ((4 : ℝ) ^ q) * ((1 / 4 : ℝ) ^ q) = 1 := by
            rw [← mul_pow]; norm_num
          calc
            (1 : ℝ) = ((1 / (1 - η)) * (1 - η)) * (((4 : ℝ) ^ q) * ((1 / 4 : ℝ) ^ q)) := by
              rw [one_div_mul_cancel h1ηNe, hPow, mul_one]
            _ = ((1 / (1 - η)) * ((4 : ℝ) ^ q)) * ((1 - η) * ((1 / 4 : ℝ) ^ q)) := by ring
        _ ≤ ((1 / (1 - η)) * ((4 : ℝ) ^ q)) *
              acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀) :=
            mul_le_mul_of_nonneg_left hCompiledFloor (by positivity)
    calc
      (1 / acceptOutputWeight Hout ε₁ (pepsState hD δ C v₀)) * ratio ^ (q * k₀)
          ≤ ((1 / (1 - η)) * ((4 : ℝ) ^ q)) * ratio ^ (q * k₀) :=
            mul_le_mul_of_nonneg_right hInvS₀ (pow_nonneg hRatio0 _)
      _ = ((1 / (1 - η)) * ((4 : ℝ) ^ q)) * ((ratio ^ k₀) ^ q) := by
            rw [mul_comm q k₀, pow_mul]
      _ = (1 / (1 - η)) * (4 * ratio ^ k₀) ^ q := by
            rw [mul_assoc, ← mul_pow]
  refine ⟨hNoInst, hFloor1, I, hCardI, hNormPost, hInPost, hBulkPost, ?_, ?_, ?_, ?_⟩
  · exact hDensityCancel (Nat.cast_nonneg _) (by exact_mod_cast hViol)
  · exact hDensityCancel hParNonneg (by simpa [Nat.cast_mul, mul_assoc] using hParE)
  · exact hAccTail.trans hTailUb
  · have hEqDiv :
        Kitaev.energy Hout.onPEPS (postselectState Hout I (pepsState hD δ C v₀)) / (p : ℝ) =
          (1 / (p : ℝ)) *
            Kitaev.energy Hout.onPEPS (postselectState Hout I (pepsState hD δ C v₀)) := by
      ring
    rw [hEqDiv]
    linarith

end

end TruthMines.InjectivePEPSObstruction
