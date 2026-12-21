-- SPDX-License-Identifier: MIT
import TruthMines.HigherDimAreaLaw.Bootstrap

/-!
# Entanglement Area Law for Gapped Local Hamiltonians in Three and Higher Dimensions

Formalizes and targets the **Higher-Dimensional (`d ≥ 3`) Gapped Entanglement Area Law Conjecture**
(reviewed in J. Eisert, M. Cramer, and M. B. Plenio, *"Colloquium: Area laws for the entanglement
entropy"*, *Rev. Mod. Phys.* **82**, 277 (2010), `doi:10.1103/RevModPhys.82.277`):

For every fixed spatial lattice dimension `d ≥ 3`, finite site spin dimension `q ≥ 1`, finite
interaction diameter `r₀ : ℕ`, interaction norm bound `J ≥ 0`, and uniform positive spectral gap
`Δ > 0`, there exists a constant `C ≥ 0` depending only on `(d, q, r₀, J, Δ)` such that for every
finite rectangular box `Λ ⊂ ℤ^d`, every range-`r₀`, strength-`J` Hermitian local Hamiltonian
`H = ∑_{S ⊆ Λ} h_S` with a unique normalized ground state `Ω` separated from the rest of the
spectrum by gap at least `Δ`, and every subregion `A ⊆ Λ`, the von Neumann entanglement entropy of
`ρ_A = Tr_{Λ \ A}(|Ω⟩⟨Ω|)` satisfies

`S(ρ_A) ≤ C · |∂_Λ A|`.

## Closest Known Results

- **One dimension (`d = 1`)**: proved by M. B. Hastings (*J. Stat. Mech.* **2007**, P08024,
  `doi:10.1088/1742-5468/2007/08/P08024`) and sharpened by I. Arad, A. Kitaev, Z. Landau, and
  U. Vazirani (`arXiv:1301.1162`).
- **Two dimensions (`d = 2`)**: proved for frustration-free spin systems with a **local** spectral
  gap across **vertical bipartitions** by A. Anshu, I. Arad, and D. Gosset (*"An area law for 2D
  frustration-free spin systems"*, *Proc. 54th ACM STOC*, pp. 12–18 (2022), `arXiv:2103.02492`),
  and for general 2D spin systems with a global spectral gap in September 2026
  (*"A two-dimensional area law from a global spectral gap"*, formalized in `AxiomMath/AreaLaw2D`).
- **Higher-dimensional Rényi `0 < α < 1` counterexample**: T. Kuwahara (`arXiv:2610.15199`, Oct
  2026) disproved the `α < 1` Rényi area law in high dimensions while establishing that the von
  Neumann (`α = 1`) area law holds on those models and remains open for `d ≥ 3`.

## Proof Architecture

1. **`Defs.lean` (kernel-verified, 0 `sorry`)**: Lattice boxes `IsGridBox Λ`, nearest-neighbor
   `edgeBoundary Λ A`, spin configuration spaces `Config Λ q`, local operator lifts `liftLocal`,
   `IsGappedLocalSystem`, reduced density matrices `reducedDensity`, eigenvalue nonnegativity, unit
   trace, and von Neumann entropy `groundEntanglementEntropy` bounds.
2. **`BoxIsoperimetry.lean` (kernel-verified, 0 `sorry`)**: Dimension-free discrete cube product
   and minority–perimeter inequalities `|E| · |Q \ E| ≤ u^{d+1} |∂_Q E|` and
   `min(|E|, |Q \ E|) ≤ 2 u |∂_Q E|` for all `u ≥ 1` and `E ⊆ gridCube o u`.
3. **`EntropyChain.lean` (kernel-verified, 0 `sorry`)**: Pure-state site-ordering
   conditional-entropy functional `entropyChain`, sorted bipartition identity, pure-state reversal
   antisymmetry `F_A(π.reverse) = -F_A(π)`, exact `2 * S(A)` chain comparison, strong-subadditivity
   swap bound `|ΔF_A| ≤ I(X : Y | U)`, and minority-site swap bound
   `|ΔF_A| ≤ 2 log q · min(|(X ∪ Y) ∩ A|, |(X ∪ Y) \ A|)`.
4. **`Bootstrap.lean` (in progress)**: Formalizes `bipartiteTraceDist`, `IsSubboxUnion`,
   `BoxCollarTraceDecoupling`, the codimension-2 contraction step `codimTwo_contraction_step`,
   the reflected-tiling ratio absorption `bootstrap_ratio_absorption`, the shifted dyadic
   majority-sorting bootstrap `bootstrap_area_law_of_trace_decoupling`, and the target collar
   decoupling theorem `box_collar_trace_decoupling`.
-/

set_option autoImplicit false

namespace TruthMines.HigherDimAreaLaw

/-- **Higher-Dimensional (`d ≥ 3`) Gapped Entanglement Area Law**:
for every fixed dimension `d ≥ 3`, local site dimension `q ≥ 1`, interaction range `r₀`, local
operator-norm bound `J ≥ 0`, and spectral gap `Δ > 0`, there exists `C ≥ 0` bounding the ground-state
von Neumann entanglement entropy `S(ρ_A) ≤ C · |∂_Λ A|` uniformly over all finite lattice boxes
`Λ ⊂ ℤ^d`, all gapped local Hamiltonians `(h, Ω, E₀)`, and all subregions `A ⊆ Λ`. -/
theorem higher_dim_gapped_area_law
    (d : ℕ) (hd : 3 ≤ d)
    (q : ℕ) (hq : 1 ≤ q)
    (r₀ : ℕ)
    (J : ℝ) (hJ : 0 ≤ J)
    (Δ : ℝ) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Λ : Finset (Site d)), IsGridBox Λ →
      ∀ (h : (S : Finset (Site d)) → Matrix (Config S q) (Config S q) ℂ)
        (Ω : Config Λ q → ℂ) (E₀ : ℝ),
        IsGappedLocalSystem r₀ J Δ Λ h Ω E₀ →
        ∀ (A : Finset (Site d)) (hA : A ⊆ Λ),
          groundEntanglementEntropy hA Ω ≤ C * ((edgeBoundary Λ A).card : ℝ) := by
  rcases Nat.eq_or_lt_of_le hq with rfl | hq2
  · refine ⟨0, le_refl 0, fun Λ _hΛ h Ω E₀ hsys A hA => ?_⟩
    have hle := groundEntanglementEntropy_le_card_mul_log (le_refl 1) hA hsys.ground_norm
    simpa using hle
  · exact bootstrap_area_law_of_trace_decoupling d hd q hq2 r₀ J hJ Δ hΔ
      (box_collar_trace_decoupling d hd q hq2 r₀ (max J Δ) (le_max_of_le_left hJ) Δ hΔ)

end TruthMines.HigherDimAreaLaw
