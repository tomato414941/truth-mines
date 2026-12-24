/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.InjectivePEPSObstruction.ReadoutPostselection

/-!
# Boundary Readout Postselection Collapse and CPTP vs. Linear-Span Separation for Injective-PEPS Circuit-to-Hamiltonian Reductions

Top-level definitions and headline theorems on the physical `(2 * D + 1) * N`-qubit injective-PEPS
circuit-to-Hamiltonian reduction of Anshu, Breuckmann, and Nguyen (STOC 2024, `arXiv:2309.16475v2`,
`Claim 2.1`, `Definition 2.2`, `Definition 4.2`, `Theorem 4.3`, `Theorem 4.4`, `Claim 5.3`,
`Section 6.1`, `Claim 6.1`, and `Section 8`) and its adversarial quantum fault-tolerance
compilation route toward the Quantum PCP Conjecture (`OQP Problem A6`) proposed by Breuckmann,
Golowich, and Vazirani (FOCS 2026, `arXiv:2608.16857v2`, `Section 1`, `Theorem 1.1`, and
`Definition 3.29`):

1. **Physical PEPS Ground-State Fidelity & Full-Rank Output Positivity
   (`pepsState_mem_ker_parentHamiltonian`, `pepsState_outputReducedState`,
   `pepsState_outputReducedState_ge_scalar_one`)**:
   Every `Definition 2.2` parent term satisfies `0 ≤ h ≤ 1`, `pepsState hD δ C v₀` is a unit-norm
   frustration-free ground state whenever `v₀ ∈ ker(F.bareHamiltonian)`, and Layer-0 Pauli twirling
   forces a strictly positive-definite output marginal
   `layer0NoiseFloor hD δ • 1 ≤ outputReducedState (pepsState hD δ C v₀)` for every `0 < D` and
   `δ : InjectivityMap D N`.
2. **Universal `δ`-Independent Boundary Postselection Collapse
   (`boundary_postselection_collapse`, `boundary_postselection_exact_zero`)**:
   Because `Column (2D + 1)` carries `I_out` without `Λ(δ)` weighting in `ABN24 Definition 2.2`,
   subsampling `k` checks from `p` commuting `w`-local output projectors (`ABN24 Section 6.1`) on
   any ground state `Ψ₀ ∈ ker(H_parent)` yields a normalized `(k * w)`-combinatorial pure state
   `Ψ_post` (`violatedParentTerms ≤ k * w`, `⟨H_parent⟩ ≤ k * w`) that has exact zero energy on
   `H_in + H_stab` and all bulk propagation layers `0, …, D - 2` while exponentially suppressing
   output violation above `ε'` by `(1 / s_{ε₁}(Ψ₀)) * ((1 - ε') / (1 - ε₁)) ^ k` uniformly across
   all `δ ∈ (0, 1]^{D × N}`.
3. **Formal Refutation of the Physical CPTP-Adversarial `ABN24` Soundness Conjecture
   (`ABN24CPTPSoundnessConjecture`, `not_abn24_cptp_soundness_conjecture`,
   `ABN24CombinatorialCPTPConjecture`, `not_abn24_combinatorial_cptp_conjecture`,
   `boundary_postselection_breaks_cptp_fault_tolerance`,
   `repetitionMemory_cptp_counterexample`)**:
   Formalizes the CPTP-adversarial low-energy soundness hypothesis required to interface
   `BGV26 Definition 3.29` physical extended-fault soundness with `ABN24`'s parent Hamiltonian at
   energy-density threshold `ηE`, per-step fault budget `r`, and trace-distance bound `Δ`, and
   refutes it unconditionally for all `Δ < 1` (including `Δ = 1 / 10` of `ABN24 Theorem 4.3`)
   whenever `(D + 1) * r + 1 ≤ N` and `((D + 1) * r + 1) / ((D + 1) * N) ≤ ηE` — covering both
   `ABN24 Theorem 4.3`'s `ηE = δ^{200 D} / (D + 1)` regime for large `N` and `BGV26`'s
   `D = polylog(N)`, `r = N / 2^{Θ(√(log N))}`, `ηE = 1 / poly(D)` regime.
4. **`q`-Canceling Energy-Density Collapse on `ABN24 Claim 5.3` Compilations
   (`kitaev_claim53_single_copy_floor`, `kitaev_alwaysRejectCircuit_no_instance`,
   `abn24_claim53_fault_tolerant_energy_density_collapse`)**:
   On the native physical `5`-local Feynman–Kitaev verifier (`Kitaev.verifierTerm`) for the
   explicit zero-error NO-instance `alwaysRejectCircuit T out` (`verifierAcceptMass = 0`), every
   layer ordering of `ABN24 Claim 5.3` has single-copy survival `≥ 1 / 4`, and for any `q`-copy
   PEPS compilation (`q * (T + n) ≤ N`) subsampling `k = q * k₀` checks cancels `q` out of the
   parent energy density (`≤ (k₀ * w * gMax) / (D * (T + n))`) while driving the output rejection
   tail down as `(1 / (1 - η)) * (4 * ((1 - ε') / (1 - ε₁)) ^ k₀) ^ q`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder

namespace TruthMines.InjectivePEPSObstruction

noncomputable section

open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev (Op)

/-- **Physical CPTP-Adversarial Energy-Density Soundness Conjecture
(`ABN24 Section 1 / Theorem 4.3 / Section 8` paired with `BGV26 Section 1 / Definition 3.29`)**:
Asserts that at circuit depth `D`, width `N`, injectivity map `δ : InjectivityMap D N`, normalized
parent energy-density threshold `ηE`, per-step wire corruption budget `r`, and trace-distance
tolerance `Δ`, for every input check family `F`, layered unitary circuit `C`, and unit input
`v₀ ∈ ker(F.bareHamiltonian)`, every unit PEPS state `Ψ` satisfying
`⟨Ψ| H_parent |Ψ⟩ / m_parent ≤ ηE` has output reduced density matrix within trace distance `≤ Δ`
of some state `ρ_mix` in the convex hull of `r`-corrupted physical CPTP extended adversarial
executions (`IsCPTPAdversaryMixture`). -/
def ABN24CPTPSoundnessConjecture {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (ηE : ℝ) (r : ℕ) (Δ : ℝ) : Prop :=
  ∀ (F : InputCheckFamily N) (C : PEPSCircuit D N) (v₀ : OutBasis N → ℂ)
    (hv₀ : Kitaev.vectorNormSq v₀ = 1),
    F.bareHamiltonian *ᵥ v₀ = 0 →
    ∀ (Ψ : PEPSBasis D N → ℂ) (hΨ : Kitaev.vectorNormSq Ψ = 1),
      Kitaev.energy (parentHamiltonian hD δ F C) Ψ / (totalParentTerms F C : ℝ) ≤ ηE →
      ∃ ρmix : DensityMatrix (OutBasis N),
        IsCPTPAdversaryMixture C hv₀ r ρmix ∧
        traceDistance (outputDensityMatrix Ψ hΨ) ρmix ≤ Δ

/-- **Physical CPTP-Adversarial Combinatorial Soundness Conjecture
(`ABN24 Theorem 4.4` paired with `BGV26 Definition 3.29`)**:
Asserts that every unit PEPS state `Ψ` violating at most an `ηViol`-fraction of the local parent
Hamiltonian terms (`violatedParentTerms / m_parent ≤ ηViol`) has output reduced density matrix
within trace distance `≤ Δ` of the convex hull of `r`-corrupted CPTP extended adversarial
executions. -/
def ABN24CombinatorialCPTPConjecture {D N : ℕ} (hD : 0 < D) (δ : InjectivityMap D N)
    (ηViol : ℝ) (r : ℕ) (Δ : ℝ) : Prop :=
  ∀ (F : InputCheckFamily N) (C : PEPSCircuit D N) (v₀ : OutBasis N → ℂ)
    (hv₀ : Kitaev.vectorNormSq v₀ = 1),
    F.bareHamiltonian *ᵥ v₀ = 0 →
    ∀ (Ψ : PEPSBasis D N → ℂ) (hΨ : Kitaev.vectorNormSq Ψ = 1),
      (violatedParentTerms hD δ F C Ψ : ℝ) / (totalParentTerms F C : ℝ) ≤ ηViol →
      ∃ ρmix : DensityMatrix (OutBasis N),
        IsCPTPAdversaryMixture C hv₀ r ρmix ∧
        traceDistance (outputDensityMatrix Ψ hΨ) ρmix ≤ Δ

/-- **Unconditional Refutation of `ABN24CPTPSoundnessConjecture`**:
For **every** depth `0 < D`, per-step fault budget `r : ℕ`, width `N ≥ (D + 1) * r + 1`,
location-varying injectivity map `δ : InjectivityMap D N`, energy-density threshold
`ηE ≥ ((D + 1) * r + 1) / ((D + 1) * N)`, and trace-distance tolerance `Δ < 1` (in particular
`Δ = 1 / 10` as in `ABN24 Theorem 4.3`), `ABN24CPTPSoundnessConjecture hD δ ηE r Δ` is **false**. -/
theorem not_abn24_cptp_soundness_conjecture {D N r : ℕ} (hD : 0 < D)
    (hWidth : (D + 1) * r + 1 ≤ N) (δ : InjectivityMap D N)
    {ηE Δ : ℝ}
    (hThr : (((D + 1) * r + 1 : ℕ) : ℝ) / (((D + 1) * N : ℕ) : ℝ) ≤ ηE)
    (hΔ : Δ < 1) :
    ¬ ABN24CPTPSoundnessConjecture hD δ ηE r Δ := by
  intro hConj
  obtain ⟨_, _, hNormUniv, _, _, hEnergyDensity, _, hDistEq1⟩ :=
    repetitionMemory_cptp_counterexample hD hWidth (Nat.lt_succ_self ((D + 1) * r)) δ
  obtain ⟨ρmix, hMix, hDistLe⟩ :=
    hConj (allOnesInputChecks N) (idPEPSCircuit D N) (allOnesInput N)
      (allOnesInput_vectorNormSq N) (allOnesInputChecks_bareHamiltonian_mulVec N)
      _ hNormUniv (hEnergyDensity.trans hThr)
  have h1 : traceDistance (outputDensityMatrix _ hNormUniv) ρmix = 1 :=
    hDistEq1 ρmix hMix
  linarith

/-- **Unconditional Refutation of `ABN24CombinatorialCPTPConjecture`**:
Under the same quantitative hypotheses `(D + 1) * r + 1 ≤ N`,
`((D + 1) * r + 1) / ((D + 1) * N) ≤ ηViol`, and `Δ < 1`, the combinatorial violation-fraction CPTP
conjecture `ABN24CombinatorialCPTPConjecture hD δ ηViol r Δ` is **false** across all
`δ : InjectivityMap D N`. -/
theorem not_abn24_combinatorial_cptp_conjecture {D N r : ℕ} (hD : 0 < D)
    (hWidth : (D + 1) * r + 1 ≤ N) (δ : InjectivityMap D N)
    {ηViol Δ : ℝ}
    (hThr : (((D + 1) * r + 1 : ℕ) : ℝ) / (((D + 1) * N : ℕ) : ℝ) ≤ ηViol)
    (hΔ : Δ < 1) :
    ¬ ABN24CombinatorialCPTPConjecture hD δ ηViol r Δ := by
  intro hConj
  obtain ⟨_, _, hNormUniv, _, hViolFrac, _, _, hDistEq1⟩ :=
    repetitionMemory_cptp_counterexample hD hWidth (Nat.lt_succ_self ((D + 1) * r)) δ
  obtain ⟨ρmix, hMix, hDistLe⟩ :=
    hConj (allOnesInputChecks N) (idPEPSCircuit D N) (allOnesInput N)
      (allOnesInput_vectorNormSq N) (allOnesInputChecks_bareHamiltonian_mulVec N)
      _ hNormUniv (hViolFrac.trans hThr)
  have h1 : traceDistance (outputDensityMatrix _ hNormUniv) ρmix = 1 :=
    hDistEq1 ρmix hMix
  linarith

/-- **Asymptotic Fixed-Threshold Corollary (`ηE > 0`, `Δ < 1`, Arbitrary `δ`)**:
For **every** depth `0 < D`, fixed fault budget `r : ℕ`, positive energy-density threshold
`0 < ηE` (including `ηE = 1 / poly(D)` of `ABN24 Section 8` and `ηE = d^{200 D} / (D + 1)` of
`ABN24 Theorem 4.3`), and trace-distance bound `Δ < 1`, there exists `N₀ : ℕ` such that for all
`N ≥ N₀` and all `δ : InjectivityMap D N`, both `ABN24CPTPSoundnessConjecture` and
`ABN24CombinatorialCPTPConjecture` fail. -/
theorem exists_width_refuting_abn24_cptp_conjectures {D r : ℕ} (hD : 0 < D)
    {ηE Δ : ℝ} (hηE : 0 < ηE) (hΔ : Δ < 1) :
    ∃ N₀ : ℕ, ∀ (N : ℕ), N₀ ≤ N → ∀ (δ : InjectivityMap D N),
      ¬ ABN24CPTPSoundnessConjecture hD δ ηE r Δ ∧
      ¬ ABN24CombinatorialCPTPConjecture hD δ ηE r Δ := by
  let p : ℕ := (D + 1) * r + 1
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((p : ℝ) / (((D + 1 : ℕ) : ℝ) * ηE))
  refine ⟨max p N₁, fun N hN δ => ?_⟩
  have hpN : p ≤ N := le_trans (le_max_left p N₁) hN
  have hN₁le : N₁ ≤ N := le_trans (le_max_right p N₁) hN
  have hNgt : (p : ℝ) / (((D + 1 : ℕ) : ℝ) * ηE) < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (by exact_mod_cast hN₁le)
  have hD1Pos : (0 : ℝ) < ((D + 1 : ℕ) : ℝ) := by positivity
  have hNPos : (0 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (by positivity) hNgt
  have hThr : (p : ℝ) / (((D + 1) * N : ℕ) : ℝ) ≤ ηE := by
    have hMul : (p : ℝ) < (N : ℝ) * (((D + 1 : ℕ) : ℝ) * ηE) :=
      (div_lt_iff₀ (mul_pos hD1Pos hηE)).mp hNgt
    rw [div_le_iff₀ (by exact_mod_cast Nat.mul_pos (Nat.succ_pos D) (Nat.cast_pos.mp hNPos))]
    push_cast at hMul ⊢
    nlinarith
  exact ⟨not_abn24_cptp_soundness_conjecture hD hpN δ hThr hΔ,
    not_abn24_combinatorial_cptp_conjecture hD hpN δ hThr hΔ⟩

end

end TruthMines.InjectivePEPSObstruction
