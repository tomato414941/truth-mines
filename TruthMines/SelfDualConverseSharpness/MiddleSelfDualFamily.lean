module

public import TruthMines.SelfDualConverseSharpness.AdmissiblePairs

/-!
# Depth-`1/N` Middle-Extension Self-Dual Counterexample Family and Level-`N` Separation

For every prime `p`, every odd integer `N ≥ 3` with `N < p`, every finite extension `F / ℚ_[p]`
inside `Qpbar p`, every level-one additive character `ψ_F`, and either parity
`par ∈ {orthogonal, symplectic}`, this module constructs a pair of non-conjugate self-dual Howe
admissible pairs `P₁, P₂ : AdmissiblePair F (2 * N)` of parity `par` supported on a common
degree-`2N` extension `E = F(ϖ_L, u)` (`e(E | F) = N`, `f(E | F) = 2`, `ϖ_L^N = ϖ_F`,
`u^2 = ε ∈ μ'_F \ (μ'_F)^2`) at depth `d = 1 / N` (integer depth `n_E = 1` on `E`, represented by
`β = u * ϖ_L⁻¹` with `σ(β) = -β`) such that:
1. Both `P₁` and `P₂` are self-dual of parity `par` (`[AS26, Proposition 2.11]`);
2. `P₁` and `P₂` are not `F`-conjugate (`¬ IsConjugatePair P₁ P₂`);
3. `P₁.χ` and `P₂.χ` have identical restriction to `Fˣ` (`χ₁|_{Fˣ} = χ₂|_{Fˣ}`);
4. `P₁` and `P₂` have equal Mackey–Langlands twisted `γ`-factors `γ(s, ρ_{χ_i} ⊗ Ind_{K/F} η, ψ_F)`
   for **every** extension `K / F` of degree `1 ≤ [K : F] ≤ N - 1`, **every** smooth character
   `η : SmoothChar K`, and **every** `s ∈ ℂ`;
5. There exists a minimal totally ramified degree-`N` Howe admissible pair `Q : AdmissiblePair F N`
   (`L_c = F(ϖ_{L, c})` with `ϖ_{L, c}^N = c * ϖ_F`, `c ∈ μ'_F`, depth `1 / N`) separating their
   twisted `γ`-factors for **every** `s ∈ ℂ`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SelfDualConverseSharpness

open TruthMines.Core.NumberTheory.Arith.Local
open IntermediateField IsLocalRing
open scoped Classical

theorem exists_middle_self_dual_counterexamples
    {p : ℕ} [Fact p.Prime] {N : ℕ} (hN3 : 3 ≤ N) (hNodd : Odd N) (hpN : N < p)
    (F : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] F]
    {ψF : AddChar F ℂ} (hψF : IsLevelOneChar F ψF)
    (par : SelfDualParity) :
    ∃ P₁ P₂ : AdmissiblePair F (2 * N),
      P₁.IsSelfDualOfParity par ∧
      P₂.IsSelfDualOfParity par ∧
      ¬ IsConjugatePair P₁ P₂ ∧
      (∀ u : Fˣ,
        P₁.χ.toHom (Units.map (IntermediateField.inclusion P₁.hFE).toRingHom.toMonoidHom u) =
          P₂.χ.toHom (Units.map (IntermediateField.inclusion P₂.hFE).toRingHom.toMonoidHom u)) ∧
      (∀ (K : IntermediateField ℚ_[p] (Qpbar p)) [FiniteDimensional ℚ_[p] K] (hFK : F ≤ K),
        1 ≤ (let _ := inclusionAlgebra hFK; Module.finrank F K) →
        (let _ := inclusionAlgebra hFK; Module.finrank F K) ≤ N - 1 →
        ∀ (η : SmoothChar K) (s : ℂ),
          twistedGammaFactor P₁.hFE P₁.χ hFK η ψF s =
            twistedGammaFactor P₂.hFE P₂.χ hFK η ψF s) ∧
      (∃ Q : AdmissiblePair F N,
        ∀ s : ℂ,
          twistedGammaFactor P₁.hFE P₁.χ Q.hFE Q.χ ψF s ≠
            twistedGammaFactor P₂.hFE P₂.χ Q.hFE Q.χ ψF s) := by
  sorry

end TruthMines.SelfDualConverseSharpness
