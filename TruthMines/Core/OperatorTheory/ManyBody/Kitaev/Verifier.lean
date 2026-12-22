/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.OperatorTheory.ManyBody.Kitaev.EndpointSpectrum

/-!
# Physical unary-clock verifier Hamiltonian

The verifier input is an arbitrary data amplitude vector with a designated
subset of ancillas set to zero. The circuit and register support are inherited
from the physical five-local unary-clock endpoint. The final output bit is
checked by a new two-site penalty, not by assuming a legal clock subspace.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Core.OperatorTheory.ManyBody.Kitaev

noncomputable section

variable {T n : ℕ}

/-- The data word has zeros on the initialized ancilla sites. -/
def initializedOn (ancilla : Finset (Fin n)) (x : Data n) : Prop :=
  ∀ j ∈ ancilla, x j = 0

/-- An allowed input only has amplitudes on initialized data words. -/
def isVerifierInput (ancilla : Finset (Fin n)) (w : Data n → ℂ) : Prop :=
  ∀ x, ¬ initializedOn ancilla x → w x = 0

/-- The final physical clock bit is set precisely at the last legal time. -/
def lastClockBit (hT : 0 < T) : Fin T := ⟨T-1, by omega⟩

/-- The rejection penalty checks the last physical clock bit and the output bit. -/
def readoutPenalty (hT : 0 < T) (out : Fin n) : Op (Basis T n) :=
  endpointBitPenalty (lastClockBit hT) out 1 0

/-- The verifier's squared acceptance mass, homogeneous in the input amplitude. -/
def verifierAcceptMass (G : Circuit T n) (out : Fin n) (w : Data n → ℂ) : ℝ :=
  vectorNormSq (fun x => if x out = 1 then (circuitPrefix G (Fin.last T) *ᵥ w) x else 0)

/-- Clock, selected ancillas, gates, and the final output test. -/
abbrev VerifierTermIndex (T : ℕ) {n : ℕ} (ancilla : Finset (Fin n)) :=
  Fin (T-1) ⊕ ({j // j ∈ ancilla} ⊕ (Fin T ⊕ Unit))

/-- A genuine local term on the whole binary unary-clock register. -/
def verifierTerm (hT : 0 < T) (G : Circuit T n) (ancilla : Finset (Fin n)) (out : Fin n) :
    VerifierTermIndex T ancilla → Op (Basis T n)
  | .inl j => clockPenalty n j
  | .inr (.inl j) => inputPenalty hT j.val
  | .inr (.inr (.inl k)) => propagationTerm G k
  | .inr (.inr (.inr _)) => readoutPenalty hT out

/-- The unpadded physical verifier-to-Hamiltonian construction. -/
def verifierHamiltonian (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) : Op (Basis T n) :=
  ∑ q, verifierTerm hT G ancilla out q

theorem verifierTerm_posSemidef (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (q : VerifierTermIndex T ancilla) :
    (verifierTerm hT G ancilla out q).PosSemidef := by
  rcases q with j | j | k | u
  · exact endpointTerm_posSemidef hT G (.inl j)
  · exact endpointTerm_posSemidef hT G (.inr (.inl j.val))
  · exact endpointTerm_posSemidef hT G (.inr (.inr k))
  · exact endpointBitPenalty_posSemidef (lastClockBit hT) out 1 0

theorem verifierTerm_local (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) (q : VerifierTermIndex T ancilla) :
    IsLocal 5 (verifierTerm hT G ancilla out q) := by
  rcases q with j | j | k | u
  · exact endpointTerm_local hT G (.inl j)
  · exact endpointTerm_local hT G (.inr (.inl j.val))
  · exact endpointTerm_local hT G (.inr (.inr k))
  · obtain ⟨S, R, A, hc, h⟩ := endpointBitPenalty_local (lastClockBit hT) out 1 0
    exact ⟨S, R, A, hc.trans (by decide), h⟩

theorem verifierHamiltonian_posSemidef (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) :
    (verifierHamiltonian hT G ancilla out).PosSemidef :=
  Matrix.posSemidef_sum _ fun q _ => verifierTerm_posSemidef hT G ancilla out q

/-- The exact target for physical completeness and full-space soundness.
No abstract path Hamiltonian or promised legal-clock subspace is used. -/
def VerifierCorrectness (hT : 0 < T) (G : Circuit T n)
    (ancilla : Finset (Fin n)) (out : Fin n) : Prop :=
  (∀ w : Data n → ℂ, isVerifierInput ancilla w → vectorNormSq w = 1 →
    vectorNormSq (historyOf G w) = 1 ∧
      energy (verifierHamiltonian hT G ancilla out) (historyOf G w) =
        (1 - verifierAcceptMass G out w) / ((T : ℝ)+1)) ∧
  (∀ b : ℝ, 0 ≤ b → b < 1 →
    (∀ w : Data n → ℂ, isVerifierInput ancilla w →
      verifierAcceptMass G out w ≤ b * vectorNormSq w) →
    ∀ ψ : Basis T n → ℂ, ((1-b)/(25*((T : ℝ)+1)^2))*vectorNormSq ψ ≤
      energy (verifierHamiltonian hT G ancilla out) ψ)

end

end TruthMines.Core.OperatorTheory.ManyBody.Kitaev
