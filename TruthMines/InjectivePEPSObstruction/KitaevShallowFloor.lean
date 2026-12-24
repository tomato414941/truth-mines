/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.InjectivePEPSObstruction.Defs

/-!
# Native `Kitaev.verifierTerm` Orthogonal Projections and Universal `1 / 4` NO-Instance Floor for `ABN24 Claim 5.3`

Proves directly on `TruthMines.Core.OperatorTheory.ManyBody.Kitaev.verifierTerm`:
1. Every physical `5`-local Feynman–Kitaev verifier term (`clockPenalty`, `inputPenalty`,
   `propagationTerm`, `readoutPenalty`) is an exact orthogonal projection (`IsStarProjection`) on
   the full unrestricted Hilbert space `Kitaev.Basis T n`.
2. For **every** circuit `G : Kitaev.Circuit T n` with `T ≥ 2` and **every** partition of
   `Kitaev.VerifierTermIndex T ancilla` into `L` layers (`KitaevLayerPartition`), the explicit
   computational-basis witness `kitaevMaxClockAcceptVec T out` (`|1^T⟩_clock ⊗ |e_out⟩_data`) is
   annihilated by every term except `propagationTerm G (lastClockBit hT)`, yielding exact
   expectation `overlap ξ₁ (DL *ᵥ ξ₁) = 1 / 2` and order-independent Detectability-Lemma survival
   probability `1 / 4 ≤ vectorNormSq (DL *ᵥ ξ₁)` (`(1 / 4) ^ q` across `q` parallel copies).
3. Non-vacuity on zero-error NO-instances (`kitaev_alwaysRejectCircuit_no_instance`): when
   `out ∈ ancilla`, `alwaysRejectCircuit T out` has `verifierAcceptMass = 0` on all initialized
   witnesses while still admitting `1 / 4 ≤ vectorNormSq (DL *ᵥ ξ₁)`.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder InnerProductSpace

namespace TruthMines.InjectivePEPSObstruction

noncomputable section

open TruthMines.Core
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev (Qubits On Off Op)

/-- A partition of all terms `Kitaev.VerifierTermIndex T ancilla` of the physical `5`-local
Feynman–Kitaev verifier Hamiltonian (`TruthMines.Core.OperatorTheory.ManyBody.Kitaev.Verifier`)
into `L` layers of pairwise commuting projectors (`arXiv:2309.16475v2`, Claim 5.3, p. 14). -/
structure KitaevLayerPartition (T : ℕ) {n : ℕ} (hT : 0 < T) (G : Kitaev.Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (L : ℕ) where
  layers : Fin L → Finset (Kitaev.VerifierTermIndex T ancilla)
  pairwise_disjoint : Pairwise fun ℓ₁ ℓ₂ => Disjoint (layers ℓ₁) (layers ℓ₂)
  covers_univ : ∀ idx : Kitaev.VerifierTermIndex T ancilla, ∃ ℓ : Fin L, idx ∈ layers ℓ
  layer_commute : ∀ (ℓ : Fin L) {q₁ q₂ : Kitaev.VerifierTermIndex T ancilla},
    q₁ ∈ layers ℓ → q₂ ∈ layers ℓ →
      Commute (Kitaev.verifierTerm hT G ancilla out q₁)
        (Kitaev.verifierTerm hT G ancilla out q₂)

/-- Layer projection `Π_ℓ = ∏_{q ∈ H_ℓ} (I - h_q)` in `ABN24 Claim 5.3`. -/
def kitaevLayerProj {T n L : ℕ} (hT : 0 < T) (G : Kitaev.Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n)
    (part : KitaevLayerPartition T hT G ancilla out L) (ℓ : Fin L) :
    Op (Kitaev.Basis T n) :=
  (((part.layers ℓ).toList).map fun q => 1 - Kitaev.verifierTerm hT G ancilla out q).prod

/-- Full Detectability-Lemma operator `DL = Π_{L-1} ⋯ Π_0` of `ABN24 Claim 5.3`
(`arXiv:2309.16475v2`, p. 14: `Pr[x = 0^m] = Tr(DL† DL |ξ⟩⟨ξ|)`). -/
def kitaevDetectabilityOp {T n L : ℕ} (hT : 0 < T) (G : Kitaev.Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n)
    (part : KitaevLayerPartition T hT G ancilla out L) :
    Op (Kitaev.Basis T n) :=
  (((List.finRange L).reverse).map (kitaevLayerProj hT G ancilla out part)).prod

/-- Explicit false-accepting computational-basis witness `|ξ₁⟩ = |1^T⟩_clock ⊗ |e_out⟩_data` on
`Kitaev.Basis T n` achieving order-independent single-copy Detectability-Lemma acceptance `≥ 1 / 4`
(with exact overlap `⟨ξ₁| DL |ξ₁⟩ = 1 / 2`) on every `Kitaev.Circuit T n` (`T ≥ 2`). -/
def kitaevMaxClockAcceptVec (T : ℕ) {n : ℕ} (out : Fin n) : Kitaev.Basis T n → ℂ :=
  fun cd =>
    if cd.1 = Kitaev.unary (Fin.last T) ∧ cd.2 = (fun j => if j = out then 1 else 0) then
      1
    else 0

/-- Trivial identity gate on `{out}` used to build an explicit zero-error rejecting NO-instance
circuit `alwaysRejectCircuit` when `out ∈ ancilla`. -/
def idleOutGate {n : ℕ} (out : Fin n) : Kitaev.Gate n where
  sites := {out}
  card_le := by simp
  matrix := 1

/-- Explicit `T`-step circuit of identity gates: when `out ∈ ancilla`, every initialized input has
`w x = 0` whenever `x out = 1`, so `verifierAcceptMass` is identically `0` on all initialized
witnesses (zero-error NO-instance). -/
def alwaysRejectCircuit (T : ℕ) {n : ℕ} (out : Fin n) : Kitaev.Circuit T n :=
  fun _ => idleOutGate out

/-! ## Orthogonal projection proof (`IsStarProjection`) for every `Kitaev.verifierTerm` -/

private theorem diagonal_indicator_isStarProjection {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    IsStarProjection (Matrix.diagonal fun x : α => if P x then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_⟩
  · change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext x
    by_cases h : P x <;> simp [h]
  · change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
    rw [Matrix.diagonal_conjTranspose]
    congr 1; funext x
    by_cases h : P x <;> simp [h]

private theorem raise_injective_on_lowerGuard {T : ℕ} (k : Fin T)
    {x₁ x₂ : Kitaev.Clock T} (h₁ : Kitaev.LowerGuard k x₁) (h₂ : Kitaev.LowerGuard k x₂)
    (heq : Kitaev.raise k x₁ = Kitaev.raise k x₂) : x₁ = x₂ := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    exact h₁.1.trans h₂.1.symm
  · have h := congrFun heq j
    simpa [Kitaev.raise, Function.update, hjk] using h

private theorem lowerProjector_mul_self {T : ℕ} (k : Fin T) :
    Kitaev.lowerProjector k * Kitaev.lowerProjector k = Kitaev.lowerProjector k := by
  classical
  unfold Kitaev.lowerProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  by_cases h : Kitaev.LowerGuard k x <;> simp [h]

private theorem lowerProjector_conjTranspose {T : ℕ} (k : Fin T) :
    (Kitaev.lowerProjector k)ᴴ = Kitaev.lowerProjector k := by
  classical
  unfold Kitaev.lowerProjector
  rw [Matrix.diagonal_conjTranspose]
  congr 1; funext x
  by_cases h : Kitaev.LowerGuard k x <;> simp [h]

private theorem lowerProjector_mul_pullTransition {T : ℕ} (k : Fin T) :
    Kitaev.lowerProjector k * Kitaev.pullTransition k = Kitaev.pullTransition k := by
  classical
  ext x y
  simp only [Kitaev.lowerProjector, Kitaev.pullTransition, Matrix.diagonal_mul, Matrix.of_apply]
  by_cases h : Kitaev.LowerGuard k x <;> simp [h]

private theorem pullTransition_mul_lowerProjector {T : ℕ} (k : Fin T) :
    Kitaev.pullTransition k * Kitaev.lowerProjector k = 0 := by
  classical
  ext x y
  simp only [Kitaev.lowerProjector, Kitaev.pullTransition, Matrix.mul_diagonal, Matrix.of_apply,
    Matrix.zero_apply]
  by_cases hy : Kitaev.LowerGuard k y
  · have hyk : y k = 0 := hy.1
    have hneq : y ≠ Kitaev.raise k x := by
      intro hEq
      have hk1 : y k = 1 := by simp [hEq, Kitaev.raise]
      rw [hyk] at hk1
      exact zero_ne_one hk1
    simp [hy, hneq]
  · simp [hy]

private theorem pullTransition_mul_conjTranspose {T : ℕ} (k : Fin T) :
    Kitaev.pullTransition k * (Kitaev.pullTransition k)ᴴ = Kitaev.lowerProjector k := by
  classical
  ext x₁ x₂
  simp only [Kitaev.pullTransition, Kitaev.lowerProjector, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h₁ : Kitaev.LowerGuard k x₁
  · by_cases h₂ : Kitaev.LowerGuard k x₂
    · by_cases hx : x₁ = x₂
      · subst hx
        rw [Finset.sum_eq_single (Kitaev.raise k x₁)]
        · simp [h₁]
        · intro y _ hy
          simp [hy]
        · intro habs; exact (habs (mem_univ _)).elim
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hy1 : y = Kitaev.raise k x₁
        · subst hy1
          have hy2 : Kitaev.raise k x₁ ≠ Kitaev.raise k x₂ := fun hEq =>
            hx (raise_injective_on_lowerGuard k h₁ h₂ hEq)
          simp [h₁, h₂, hy2]
        · simp [h₁, hy1]
    · by_cases hx : x₁ = x₂
      · subst hx; exact (h₂ h₁).elim
      · rw [ite_eq_right hx]
        exact Finset.sum_eq_zero fun y _ => by simp [h₂]
  · by_cases hx : x₁ = x₂
    · subst hx
      rw [ite_eq_left rfl, ite_eq_right h₁]
      exact Finset.sum_eq_zero fun y _ => by simp [h₁]
    · rw [ite_eq_right hx]
      exact Finset.sum_eq_zero fun y _ => by simp [h₁]

private theorem propagationTerm_isStarProjection {T n : ℕ} (G : Kitaev.Circuit T n) (k : Fin T) :
    IsStarProjection (Kitaev.propagationTerm G k) := by
  have hUU : (G k).onRegisterᴴ * (G k).onRegister = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Kitaev.Gate.onRegister_unitary (G k))
  have hLP : Kitaev.lowerProjector k * Kitaev.pullTransition k = Kitaev.pullTransition k :=
    lowerProjector_mul_pullTransition k
  have hPL : Kitaev.pullTransition k * Kitaev.lowerProjector k = 0 :=
    pullTransition_mul_lowerProjector k
  have hLPh : Kitaev.lowerProjector k * (Kitaev.pullTransition k)ᴴ = 0 := by
    have h := congrArg Matrix.conjTranspose hPL
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, lowerProjector_conjTranspose] at h
    exact h
  have hPPh : Kitaev.pullTransition k * (Kitaev.pullTransition k)ᴴ = Kitaev.lowerProjector k :=
    pullTransition_mul_conjTranspose k
  have hLD : (Kitaev.lowerProjector k ⊗ₖ (1 : Op (Kitaev.Data n))) *
      Kitaev.propagationDifference G k = Kitaev.propagationDifference G k := by
    unfold Kitaev.propagationDifference
    rw [mul_sub, TruthMines.Core.kronecker_mul_kronecker,
      TruthMines.Core.kronecker_mul_kronecker, lowerProjector_mul_self, one_mul, one_mul, hLP]
  have hDDh : Kitaev.propagationDifference G k * (Kitaev.propagationDifference G k)ᴴ =
      (Kitaev.lowerProjector k ⊗ₖ (1 : Op (Kitaev.Data n))) +
        (Kitaev.lowerProjector k ⊗ₖ (1 : Op (Kitaev.Data n))) := by
    unfold Kitaev.propagationDifference
    rw [Matrix.conjTranspose_sub, TruthMines.Core.kronecker_conjTranspose,
      TruthMines.Core.kronecker_conjTranspose, lowerProjector_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
      sub_mul, mul_sub, mul_sub]
    simp only [TruthMines.Core.kronecker_mul_kronecker, lowerProjector_mul_self, one_mul, mul_one,
      hLPh, hPL, Matrix.zero_kronecker, sub_zero, zero_sub, sub_neg_eq_add, hPPh, hUU]
  refine ⟨?_, ?_⟩
  · change Kitaev.propagationTerm G k * Kitaev.propagationTerm G k = Kitaev.propagationTerm G k
    unfold Kitaev.propagationTerm
    let D := Kitaev.propagationDifference G k
    change ((1 / 2 : ℂ) • (Dᴴ * D)) * ((1 / 2 : ℂ) • (Dᴴ * D)) = (1 / 2 : ℂ) • (Dᴴ * D)
    have hmul : (Dᴴ * D) * (Dᴴ * D) = (2 : ℂ) • (Dᴴ * D) := by
      calc (Dᴴ * D) * (Dᴴ * D)
          = Dᴴ * ((D * Dᴴ) * D) := by simp only [Matrix.mul_assoc]
        _ = Dᴴ * (((Kitaev.lowerProjector k ⊗ₖ (1 : Op (Kitaev.Data n))) +
              (Kitaev.lowerProjector k ⊗ₖ (1 : Op (Kitaev.Data n)))) * D) := by
            dsimp [D]; rw [hDDh]
        _ = Dᴴ * (D + D) := by dsimp [D]; rw [add_mul, hLD]
        _ = Dᴴ * D + Dᴴ * D := mul_add _ _ _
        _ = (2 : ℂ) • (Dᴴ * D) := (two_smul ℂ (Dᴴ * D)).symm
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hmul, smul_smul, smul_smul]
    norm_num
  · change (Kitaev.propagationTerm G k)ᴴ = Kitaev.propagationTerm G k
    unfold Kitaev.propagationTerm
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    norm_num

/-- Every physical `5`-local Feynman–Kitaev verifier term is an exact orthogonal projection. -/
theorem kitaev_verifierTerm_isStarProjection {T n : ℕ} (hT : 0 < T)
    (G : Kitaev.Circuit T n) (ancilla : Finset (Fin n)) (out : Fin n)
    (idx : Kitaev.VerifierTermIndex T ancilla) :
    IsStarProjection (Kitaev.verifierTerm hT G ancilla out idx) := by
  classical
  rcases idx with j | j | k | _
  · unfold Kitaev.verifierTerm Kitaev.clockPenalty
    exact diagonal_indicator_isStarProjection _
  · unfold Kitaev.verifierTerm Kitaev.inputPenalty Kitaev.endpointBitPenalty
    exact diagonal_indicator_isStarProjection _
  · unfold Kitaev.verifierTerm
    exact propagationTerm_isStarProjection G k
  · unfold Kitaev.verifierTerm Kitaev.readoutPenalty Kitaev.endpointBitPenalty
    exact diagonal_indicator_isStarProjection _

/-! ## Evaluation of `Kitaev.verifierTerm` and `kitaevDetectabilityOp` on `kitaevMaxClockAcceptVec` -/

private def acceptDataWord {n : ℕ} (out : Fin n) : Kitaev.Data n :=
  fun j => if j = out then 1 else 0

private def maxClockBasisPoint (T : ℕ) {n : ℕ} (out : Fin n) : Kitaev.Basis T n :=
  (Kitaev.unary (Fin.last T), acceptDataWord out)

private theorem kitaevMaxClockAcceptVec_eq_single (T : ℕ) {n : ℕ} (out : Fin n)
    (cd : Kitaev.Basis T n) :
    kitaevMaxClockAcceptVec T out cd =
      if cd = maxClockBasisPoint T out then 1 else 0 := by
  unfold kitaevMaxClockAcceptVec maxClockBasisPoint acceptDataWord
  by_cases h : cd = (Kitaev.unary (Fin.last T), fun j => if j = out then 1 else 0)
  · subst h; simp
  · have h' : ¬ (cd.1 = Kitaev.unary (Fin.last T) ∧ cd.2 = fun j => if j = out then 1 else 0) := by
      rintro ⟨h1, h2⟩
      exact h (Prod.ext h1 h2)
    simp [h, h']

theorem kitaevMaxClockAcceptVec_normSq (T : ℕ) {n : ℕ} (out : Fin n) :
    Kitaev.vectorNormSq (kitaevMaxClockAcceptVec T out) = 1 := by
  unfold Kitaev.vectorNormSq
  rw [Finset.sum_eq_single (maxClockBasisPoint T out)]
  · simp [kitaevMaxClockAcceptVec_eq_single]
  · intro cd _ hne
    simp [kitaevMaxClockAcceptVec_eq_single, hne]
  · intro habs; exact (habs (mem_univ _)).elim

private theorem unary_last_apply {T : ℕ} (i : Fin T) :
    Kitaev.unary (Fin.last T) i = 1 := by
  unfold Kitaev.unary
  exact ite_eq_left i.isLt

private theorem verifierTerm_mulVec_maxClock_eq_zero_of_ne {T n : ℕ} (hT : 0 < T)
    (G : Kitaev.Circuit T n) (ancilla : Finset (Fin n)) (out : Fin n)
    (idx : Kitaev.VerifierTermIndex T ancilla)
    (hne : idx ≠ .inr (.inr (.inl (Kitaev.lastClockBit hT)))) :
    Kitaev.verifierTerm hT G ancilla out idx *ᵥ kitaevMaxClockAcceptVec T out = 0 := by
  classical
  rcases idx with j | j | k | u
  · funext cd
    simp only [Kitaev.verifierTerm, Kitaev.clockPenalty, Matrix.mulVec_diagonal, Pi.zero_apply,
      kitaevMaxClockAcceptVec_eq_single]
    by_cases hcd : cd = maxClockBasisPoint T out
    · subst hcd
      have hnov : ¬ Kitaev.Violation j (Kitaev.unary (Fin.last T)) :=
        Kitaev.unary_no_violation j (Fin.last T)
      simp [maxClockBasisPoint, hnov]
    · simp [hcd]
  · funext cd
    simp only [Kitaev.verifierTerm, Kitaev.inputPenalty, Kitaev.endpointBitPenalty,
      Matrix.mulVec_diagonal, Pi.zero_apply, kitaevMaxClockAcceptVec_eq_single]
    by_cases hcd : cd = maxClockBasisPoint T out
    · subst hcd
      have h1 : (maxClockBasisPoint T out).1 ⟨0, hT⟩ = 1 := unary_last_apply ⟨0, hT⟩
      simp [h1]
    · simp [hcd]
  · have hk_ne : k ≠ Kitaev.lastClockBit hT := fun hk => hne (by rw [hk])
    have hk_lt : k.val + 1 < T := by
      have hlt := k.isLt
      have hval : k.val ≠ T - 1 := fun hv => hk_ne (Fin.ext hv)
      omega
    have hDiffZero :
        Kitaev.propagationDifference G k *ᵥ kitaevMaxClockAcceptVec T out = 0 := by
      funext ⟨x, y⟩
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (maxClockBasisPoint T out)]
      · have hxi : kitaevMaxClockAcceptVec T out (maxClockBasisPoint T out) = 1 := by
          simp [kitaevMaxClockAcceptVec_eq_single]
        rw [hxi, mul_one]
        unfold Kitaev.propagationDifference
        simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Kitaev.lowerProjector,
          Kitaev.pullTransition, Matrix.diagonal_apply, Matrix.of_apply, maxClockBasisPoint]
        have hNL : ¬ Kitaev.LowerGuard k (Kitaev.unary (Fin.last T)) := by
          intro hL
          have h0 := hL.1
          rw [unary_last_apply k] at h0
          exact one_ne_zero h0
        have hNR : ¬ (Kitaev.LowerGuard k x ∧ Kitaev.unary (Fin.last T) = Kitaev.raise k x) := by
          rintro ⟨hLx, hRaise⟩
          have hnext0 : x (Kitaev.nextSite k) = 0 := hLx.2.2 hk_lt
          have hnext_ne : Kitaev.nextSite k ≠ k := by
            unfold Kitaev.nextSite
            rw [dite_eq_left hk_lt]
            intro hEq
            have hv := congrArg Fin.val hEq
            dsimp at hv; omega
          have hRaiseNext : Kitaev.raise k x (Kitaev.nextSite k) = 0 := by
            simp [Kitaev.raise, Function.update, hnext_ne, hnext0]
          have hLastNext : Kitaev.unary (Fin.last T) (Kitaev.nextSite k) = 1 :=
            unary_last_apply (Kitaev.nextSite k)
          rw [hRaise, hRaiseNext] at hLastNext
          exact zero_ne_one hLastNext
        by_cases hx : x = Kitaev.unary (Fin.last T)
        · subst hx; simp [hNL]
        · simp [hx, hNR]
      · intro cd _ hcd
        simp [kitaevMaxClockAcceptVec_eq_single, hcd]
      · intro habs; exact (habs (mem_univ _)).elim
    unfold Kitaev.verifierTerm Kitaev.propagationTerm
    rw [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hDiffZero, Matrix.mulVec_zero, smul_zero]
  · funext cd
    simp only [Kitaev.verifierTerm, Kitaev.readoutPenalty, Kitaev.endpointBitPenalty,
      Matrix.mulVec_diagonal, Pi.zero_apply, kitaevMaxClockAcceptVec_eq_single]
    by_cases hcd : cd = maxClockBasisPoint T out
    · subst hcd
      have hout1 : (maxClockBasisPoint T out).2 out = 1 := by
        simp [maxClockBasisPoint, acceptDataWord]
      simp [hout1]
    · simp [hcd]

private theorem lastPropTerm_energy_maxClock {T n : ℕ} (hT2 : 2 ≤ T)
    (G : Kitaev.Circuit T n) (out : Fin n) :
    Kitaev.energy (Kitaev.propagationTerm G (Kitaev.lastClockBit (by omega)))
      (kitaevMaxClockAcceptVec T out) = 1 / 2 := by
  classical
  have hT : 0 < T := by omega
  let kLast := Kitaev.lastClockBit hT
  let ξ := kitaevMaxClockAcceptVec T out
  let xLow : Kitaev.Clock T := Function.update (Kitaev.unary (Fin.last T)) kLast 0
  have hxLowGuard : Kitaev.LowerGuard kLast xLow := by
    refine ⟨by simp [xLow], ?_, ?_⟩
    · intro _
      have hprev_ne : Kitaev.prevSite kLast ≠ kLast := by
        unfold Kitaev.prevSite kLast Kitaev.lastClockBit
        intro hEq
        have hv := congrArg Fin.val hEq
        dsimp at hv; omega
      simp [xLow, hprev_ne, unary_last_apply]
    · intro hlt
      dsimp [kLast, Kitaev.lastClockBit] at hlt
      omega
  have hRaiseLow : Kitaev.raise kLast xLow = Kitaev.unary (Fin.last T) := by
    funext j
    by_cases hj : j = kLast
    · subst hj; simp [Kitaev.raise, unary_last_apply]
    · simp [Kitaev.raise, xLow, Function.update, hj]
  have hEnergy :
      Kitaev.energy (Kitaev.propagationTerm G kLast) ξ =
        (1 / 2 : ℝ) * Kitaev.vectorNormSq (Kitaev.propagationDifference G kLast *ᵥ ξ) := by
    unfold Kitaev.propagationTerm
    have hc : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
    rw [← hc, Kitaev.energy_real_scale, Kitaev.energy_gram]
  rw [hEnergy]
  suffices hNorm : Kitaev.vectorNormSq (Kitaev.propagationDifference G kLast *ᵥ ξ) = 1 by
    rw [hNorm]; ring
  have hVec :
      ∀ (x : Kitaev.Clock T) (y : Kitaev.Data n),
        (Kitaev.propagationDifference G kLast *ᵥ ξ) (x, y) =
          if x = xLow then - ((G kLast).onRegisterᴴ *ᵥ (fun d => if d = acceptDataWord out then 1 else 0)) y
          else 0 := by
    intro x y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (maxClockBasisPoint T out)]
    · have hxi : ξ (maxClockBasisPoint T out) = 1 := by
        simp [ξ, kitaevMaxClockAcceptVec_eq_single]
      rw [hxi, mul_one]
      unfold Kitaev.propagationDifference
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, Kitaev.lowerProjector,
        Kitaev.pullTransition, Matrix.diagonal_apply, Matrix.of_apply, maxClockBasisPoint]
      have hFirst : (if x = Kitaev.unary (Fin.last T) then
          (if Kitaev.LowerGuard kLast x then (1 : ℂ) else 0) else 0) = 0 := by
        by_cases hx : x = Kitaev.unary (Fin.last T)
        · subst hx
          have hNL : ¬ Kitaev.LowerGuard kLast (Kitaev.unary (Fin.last T)) := by
            intro hL
            have h0 := hL.1
            rw [unary_last_apply kLast] at h0
            exact one_ne_zero h0
          simp [hNL]
        · simp [hx]
      have hFirst' : (if Kitaev.LowerGuard kLast x then
          (if x = Kitaev.unary (Fin.last T) then (1 : ℂ) else 0) else 0) *
          (1 : Op (Kitaev.Data n)) y (acceptDataWord out) = 0 := by
        by_cases hL : Kitaev.LowerGuard kLast x
        · have hne_last : x ≠ Kitaev.unary (Fin.last T) := by
            intro hEq
            have h0 := hL.1
            rw [hEq, unary_last_apply kLast] at h0
            exact one_ne_zero h0
          simp [hL, hne_last]
        · simp [hL]
      change (if x = Kitaev.unary (Fin.last T) then (if Kitaev.LowerGuard kLast x then (1 : ℂ) else 0) else 0) *
          (1 : Op (Kitaev.Data n)) y (acceptDataWord out) -
        (if Kitaev.LowerGuard kLast x ∧ Kitaev.unary (Fin.last T) = Kitaev.raise kLast x then (1 : ℂ) else 0) *
          (G kLast).onRegisterᴴ y (acceptDataWord out) = _
      rw [hFirst, zero_mul, zero_sub]
      have hUnitVec :
          ((G kLast).onRegisterᴴ *ᵥ (fun d => if d = acceptDataWord out then (1 : ℂ) else 0)) y =
            (G kLast).onRegisterᴴ y (acceptDataWord out) := by
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (acceptDataWord out)]
        · simp
        · intro d _ hd; simp [hd]
        · intro habs; exact (habs (mem_univ _)).elim
      rw [hUnitVec]
      by_cases hxEq : x = xLow
      · subst hxEq
        simp [hxLowGuard, hRaiseLow]
      · have hNotPull : ¬ (Kitaev.LowerGuard kLast x ∧
            Kitaev.unary (Fin.last T) = Kitaev.raise kLast x) := by
          rintro ⟨hLx, hR⟩
          exact hxEq (raise_injective_on_lowerGuard kLast hLx hxLowGuard (hR.symm.trans hRaiseLow.symm))
        simp [hxEq, hNotPull]
    · intro cd _ hcd
      simp [ξ, kitaevMaxClockAcceptVec_eq_single, hcd]
    · intro habs; exact (habs (mem_univ _)).elim
  unfold Kitaev.vectorNormSq
  rw [Fintype.sum_prod_type, Finset.sum_eq_single xLow]
  · simp only [hVec, ↓reduceIte, norm_neg]
    have hU : (G kLast).onRegisterᴴ ∈ Matrix.unitaryGroup (Kitaev.Data n) ℂ :=
      Kitaev.unitary_adjoint (Kitaev.Gate.onRegister_unitary (G kLast))
    let eOut : Kitaev.Data n → ℂ := fun d => if d = acceptDataWord out then 1 else 0
    change Kitaev.vectorNormSq ((G kLast).onRegisterᴴ *ᵥ eOut) = 1
    rw [Kitaev.vectorNormSq_unitary hU]
    unfold Kitaev.vectorNormSq eOut
    rw [Finset.sum_eq_single (acceptDataWord out)]
    · simp
    · intro d _ hd; simp [hd]
    · intro habs; exact (habs (mem_univ _)).elim
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hVec, hx]
  · intro habs; exact (habs (mem_univ _)).elim

private theorem list_prod_one_sub_mulVec_of_forall_zero {α ι : Type*}
    [Fintype α] [DecidableEq α] (h : ι → Op α) (ξ : α → ℂ) (xs : List ι)
    (hzero : ∀ q ∈ xs, h q *ᵥ ξ = 0) :
    ((xs.map fun q => 1 - h q).prod) *ᵥ ξ = ξ := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [ih (fun r hr => hzero r (List.mem_cons_of_mem q hr)), Matrix.sub_mulVec, Matrix.one_mulVec,
      hzero q List.mem_cons_self, sub_zero]

private theorem overlap_one_sub_herm_zero {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (ξ w : α → ℂ) (hA : Aᴴ = A) (hz : A *ᵥ ξ = 0) :
    Kitaev.overlap ξ ((1 - A) *ᵥ w) = Kitaev.overlap ξ w := by
  have hHerm : (1 - A)ᴴ = 1 - A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA]
  have hVec : (1 - A) *ᵥ ξ = ξ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hz, sub_zero]
  unfold Kitaev.overlap
  rw [Matrix.dotProduct_mulVec]
  nth_rw 1 [← hHerm]
  rw [← Matrix.star_mulVec, hVec]

private theorem overlap_list_prod_one_sub_of_forall_zero {α ι : Type*}
    [Fintype α] [DecidableEq α] (h : ι → Matrix α α ℂ) (ξ : α → ℂ) (xs : List ι)
    (hherm : ∀ q ∈ xs, (h q)ᴴ = h q)
    (hzero : ∀ q ∈ xs, h q *ᵥ ξ = 0) (v : α → ℂ) :
    Kitaev.overlap ξ (((xs.map fun q => 1 - h q).prod) *ᵥ v) = Kitaev.overlap ξ v := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [overlap_one_sub_herm_zero (h q) ξ _ (hherm q List.mem_cons_self)
      (hzero q List.mem_cons_self)]
    exact ih (fun r hr => hherm r (List.mem_cons_of_mem q hr))
      (fun r hr => hzero r (List.mem_cons_of_mem q hr))

/-- **Exact Projection & Universal `1 / 4` Single-Copy Floor for `ABN24 Claim 5.3` on Native
`TruthMines.Core.OperatorTheory.ManyBody.Kitaev.verifierTerm`**:
Every local term of the physical `5`-local Feynman–Kitaev verifier Hamiltonian is an orthogonal
projection, and for **every** circuit `G : Kitaev.Circuit T n` (`T ≥ 2`) and **every** layer
partition `part`, `kitaevMaxClockAcceptVec T out` achieves exact Detectability-Lemma diagonal
amplitude `(overlap ξ₁ (DL *ᵥ ξ₁)).re = 1 / 2` and order-independent acceptance probability
`1 / 4 ≤ vectorNormSq (DL *ᵥ ξ₁)`. -/
theorem kitaev_claim53_single_copy_floor {T n L : ℕ} (hT2 : 2 ≤ T)
    (G : Kitaev.Circuit T n) (ancilla : Finset (Fin n)) (out : Fin n)
    (part : KitaevLayerPartition T (by omega) G ancilla out L) :
    (∀ idx : Kitaev.VerifierTermIndex T ancilla,
      IsStarProjection (Kitaev.verifierTerm (by omega) G ancilla out idx)) ∧
      Kitaev.vectorNormSq (kitaevMaxClockAcceptVec T out) = 1 ∧
      (Kitaev.overlap (kitaevMaxClockAcceptVec T out)
        (kitaevDetectabilityOp (by omega) G ancilla out part *ᵥ
          kitaevMaxClockAcceptVec T out)).re = 1 / 2 ∧
      (1 / 4 : ℝ) ≤
        Kitaev.vectorNormSq
          (kitaevDetectabilityOp (by omega) G ancilla out part *ᵥ
            kitaevMaxClockAcceptVec T out) := by
  have hT : 0 < T := by omega
  let hTerm := Kitaev.verifierTerm hT G ancilla out
  let ξ := kitaevMaxClockAcceptVec T out
  let qStar : Kitaev.VerifierTermIndex T ancilla :=
    .inr (.inr (.inl (Kitaev.lastClockBit hT)))
  have hProj : ∀ idx, IsStarProjection (hTerm idx) :=
    kitaev_verifierTerm_isStarProjection hT G ancilla out
  have hNorm : Kitaev.vectorNormSq ξ = 1 := kitaevMaxClockAcceptVec_normSq T out
  have hFlat :
      kitaevDetectabilityOp hT G ancilla out part =
        (((((List.finRange L).reverse).flatMap fun ℓ => (part.layers ℓ).toList).map
          fun q => 1 - Kitaev.verifierTerm hT G ancilla out q)).prod := by
    unfold kitaevDetectabilityOp kitaevLayerProj
    induction ((List.finRange L).reverse) with
    | nil => simp
    | cons ℓ ℓs ih =>
      simp only [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append,
        List.prod_append, ih]
  let allIdx : List (Kitaev.VerifierTermIndex T ancilla) :=
    ((List.finRange L).reverse).flatMap fun ℓ => (part.layers ℓ).toList
  have hNodup : allIdx.Nodup := by
    dsimp [allIdx]
    rw [List.nodup_flatMap]
    refine ⟨fun ℓ _ => Finset.nodup_toList _, ?_⟩
    have hRevNodup : ((List.finRange L).reverse).Nodup :=
      List.nodup_reverse.mpr (List.nodup_finRange L)
    refine hRevNodup.pairwise_of_forall_ne ?_
    intro ℓ₁ _ ℓ₂ _ hne
    change List.Disjoint (part.layers ℓ₁).toList (part.layers ℓ₂).toList
    rw [List.disjoint_iff_ne]
    intro q₁ hq₁ q₂ hq₂ hEq
    subst hEq
    exact Finset.disjoint_left.mp (part.pairwise_disjoint hne)
      (Finset.mem_toList.mp hq₁) (Finset.mem_toList.mp hq₂)
  have hMem : qStar ∈ allIdx := by
    obtain ⟨ℓStar, hℓStar⟩ := part.covers_univ qStar
    dsimp [allIdx]
    rw [List.mem_flatMap]
    exact ⟨ℓStar, List.mem_reverse.mpr (List.mem_finRange ℓStar), Finset.mem_toList.mpr hℓStar⟩
  obtain ⟨xsL, xsR, hSplit⟩ := List.append_of_mem hMem
  have hNodupSplit : (xsL ++ qStar :: xsR).Nodup := hSplit ▸ hNodup
  have hNotL : qStar ∉ xsL := fun hL => by
    rw [List.nodup_append] at hNodupSplit
    exact hNodupSplit.2.2 qStar hL qStar List.mem_cons_self rfl
  have hNotR : qStar ∉ xsR := by
    rw [List.nodup_append] at hNodupSplit
    exact (List.nodup_cons.mp hNodupSplit.2.1).1
  have hOverlap : (Kitaev.overlap ξ (kitaevDetectabilityOp hT G ancilla out part *ᵥ ξ)).re = 1 / 2 := by
    rw [hFlat]
    change (Kitaev.overlap ξ (((allIdx.map fun q => 1 - hTerm q).prod) *ᵥ ξ)).re = 1 / 2
    rw [hSplit, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hRight : ((xsR.map fun q => 1 - hTerm q).prod) *ᵥ ξ = ξ :=
      list_prod_one_sub_mulVec_of_forall_zero hTerm ξ xsR fun q hq =>
        verifierTerm_mulVec_maxClock_eq_zero_of_ne hT G ancilla out q
          (fun hEq => hNotR (by simpa [qStar, ← hEq] using hq))
    rw [hRight]
    have hLeft :=
      overlap_list_prod_one_sub_of_forall_zero hTerm ξ xsL
        (fun q _ => (hProj q).isSelfAdjoint.star_eq)
        (fun q hq => verifierTerm_mulVec_maxClock_eq_zero_of_ne hT G ancilla out q
          (fun hEq => hNotL (by simpa [qStar, ← hEq] using hq)))
        ((1 - hTerm qStar) *ᵥ ξ)
    rw [hLeft, Matrix.sub_mulVec, Matrix.one_mulVec, Kitaev.overlap_sub_right, Kitaev.overlap_self,
      Complex.sub_re, Complex.ofReal_re, hNorm]
    change 1 - Kitaev.energy (Kitaev.propagationTerm G (Kitaev.lastClockBit hT)) ξ = 1 / 2
    rw [lastPropTerm_energy_maxClock hT2 G out]
    ring
  have hCS : (1 / 4 : ℝ) ≤ Kitaev.vectorNormSq (kitaevDetectabilityOp hT G ancilla out part *ᵥ ξ) := by
    let v := kitaevDetectabilityOp hT G ancilla out part *ᵥ ξ
    have h1 : |(Kitaev.overlap ξ v).re| ≤ ‖Kitaev.overlap ξ v‖ := Complex.abs_re_le_norm _
    have hre : |(Kitaev.overlap ξ v).re| = 1 / 2 := by
      dsimp [v]; rw [hOverlap]; norm_num
    rw [hre, Kitaev.overlap_eq_inner] at h1
    have h2 : ‖⟪WithLp.toLp 2 ξ, WithLp.toLp 2 v⟫_ℂ‖ ≤
        ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
    have h3 : (1 / 2 : ℝ) ≤ ‖WithLp.toLp 2 ξ‖ * ‖WithLp.toLp 2 v‖ := h1.trans h2
    have hSq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 2) h3
    have hNormXi : ‖WithLp.toLp 2 ξ‖ ^ 2 = 1 := by
      rw [← Kitaev.vectorNormSq_eq_norm, hNorm]
    have hNormV : ‖WithLp.toLp 2 v‖ ^ 2 = Kitaev.vectorNormSq v :=
      (Kitaev.vectorNormSq_eq_norm v).symm
    nlinarith
  exact ⟨hProj, hNorm, hOverlap, hCS⟩

/-- **Non-Vacuous Zero-Error Rejecting Base Circuit for `ABN24 Claim 5.3`**:
When `out ∈ ancilla`, `alwaysRejectCircuit T out` rejects **every** initialized witness with exact
probability `1` (`verifierAcceptMass = 0`), confirming that `kitaev_claim53_single_copy_floor` holds
unconditionally on unsatisfiable NO-instances. -/
theorem kitaev_alwaysRejectCircuit_no_instance {T n : ℕ}
    (ancilla : Finset (Fin n)) (out : Fin n) (hout : out ∈ ancilla)
    (w : Kitaev.Data n → ℂ) (hw : Kitaev.isVerifierInput ancilla w) :
    Kitaev.verifierAcceptMass (alwaysRejectCircuit T out) out w = 0 := by
  have hGateOne : (idleOutGate out).onRegister = 1 := by
    unfold Kitaev.Gate.onRegister idleOutGate Kitaev.lift
    exact Kitaev.inflate_one _
  have hPrefOne : ∀ k : ℕ, Kitaev.prefixNat (alwaysRejectCircuit T out) k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Kitaev.prefixNat, alwaysRejectCircuit]
      split
      · rw [hGateOne, ih, one_mul]
      · exact ih
  unfold Kitaev.verifierAcceptMass Kitaev.circuitPrefix
  rw [hPrefOne (Fin.last T).val, Matrix.one_mulVec]
  unfold Kitaev.vectorNormSq
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x out = 1
  · have hnot : ¬ Kitaev.initializedOn ancilla x := fun hinit => by
      have h0 := hinit out hout
      rw [hx] at h0
      exact one_ne_zero h0
    simp [hx, hw x hnot]
  · simp [hx]

end

end TruthMines.InjectivePEPSObstruction
