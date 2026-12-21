module

public import TruthMines.CFILinearSymmetricIPS.Defs
import TruthMines.CFILinearSymmetricIPS.Circuit

/-!
# Linear-Size Symmetric Linear IPS Refutations of the CFI Equations

Main theorem resolving the open question of Dawar, Grädel, Kullmann, and Pago
(*Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345, pp. 40:1–40:18,
Sections 1, 6.1, and 7; full version `arXiv:2504.16820`):

For every finite `3`-regular simple graph `G = (V, E)` and every distinguished vertex
`u ∈ V`, the unsatisfiable Cai–Fürer–Immerman equation system `F_CFI(G, u, 1)` over `𝔽₂`
admits a `Γ(G)`-symmetric `y`-linear Ideal Proof System refutation (`Γ(G)-sym-IPS_LIN`)
of linear gate size `|C| ≤ 55 |V|`, improving Theorem 16's `O(2^{|E|})` bound to `O(|V|)`
and ruling out an exponential separation between `sym-IPS` and `sym-IPS_LIN` on the CFI
equations.
-/

@[expose] public section

namespace TruthMines.CFILinearSymmetricIPS

/-- Soundness of `IsSymLinearIPSRefutation`: any polynomial system admitting a symmetric
linear IPS refutation has no common solution in any nontrivial commutative `F`-algebra `A`
(in particular over `F` and its algebraic closure). -/
theorem IsSymLinearIPSRefutation.no_common_solution
    {X Y F Γ A : Type*} [Fintype Y] [CommRing F] [CommRing A] [Nontrivial A] [Algebra F A]
    {axioms : Y → MvPolynomial X F}
    {actX : Γ → X → X} {actY : Γ → Y → Y}
    {C : AlgebraicCircuit (X ⊕ Y) F}
    (href : IsSymLinearIPSRefutation axioms actX actY C)
    (sol : X → A) :
    ∃ y : Y, MvPolynomial.aeval sol (axioms y) ≠ 0 := by
  by_contra! hzero
  have h1 : (MvPolynomial.aeval sol) (evalAxioms axioms C.eval) = (1 : A) := by
    rw [href.certificate.2, map_one]
  have h0 : (MvPolynomial.aeval sol) (evalAxioms axioms C.eval) = (0 : A) := by
    have hcomp :
        (MvPolynomial.aeval sol).comp (evalAxioms axioms) =
          (MvPolynomial.aeval sol).comp (evalZeroY (X := X) (Y := Y) (F := F)) := by
      ext z
      cases z with
      | inl x => simp [evalAxioms, evalZeroY]
      | inr y => simp [evalAxioms, evalZeroY, hzero y]
    have hEq := AlgHom.congr_fun hcomp C.eval
    simp only [AlgHom.comp_apply] at hEq
    rw [hEq, href.certificate.1, map_zero]
  exact one_ne_zero (h1.symm.trans h0)

/-- **Main Theorem (Resolving the CFI `sym-IPS_LIN` Open Question of Dawar–Grädel–Kullmann–Pago,
MFCS 2025):**
For every finite `3`-regular simple graph `G` on vertex set `V` and every distinguished
vertex `u ∈ V`, the unsatisfiable Cai–Fürer–Immerman equation system `F_CFI(G, u, 1)` over
`𝔽₂` admits a `Γ(G)`-symmetric `y`-linear Ideal Proof System refutation of size at most
`55 |V|`. -/
theorem cfi_linear_sym_ips_refutation
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3)
    (u : V) :
    ∃ C : AlgebraicCircuit (CFIVar G ⊕ CFIAxiomIdx G) (ZMod 2),
      IsSymLinearIPSRefutation (cfiAxiom G u 1)
        (cfiActVar (G := G)) (cfiActAxiom (G := G)) C ∧
      C.size ≤ 55 * Fintype.card V :=
  exists_cfi_linear_sym_ips_refutation G hreg u

/-- Non-vacuity and soundness sanity check on `K₄`: `(⊤ : SimpleGraph (Fin 4))` satisfies the
`3`-regularity hypothesis of `cfi_linear_sym_ips_refutation`, yielding a `Γ(K₄)`-symmetric
`y`-linear IPS refutation of size at most `220` certifying that `F_CFI(K₄, 0, 1)` has no
common zero in any nontrivial commutative `𝔽₂`-algebra. -/
theorem k4_cfi_linear_sym_ips_witness :
    ∃ C : AlgebraicCircuit
        (CFIVar (⊤ : SimpleGraph (Fin 4)) ⊕ CFIAxiomIdx (⊤ : SimpleGraph (Fin 4))) (ZMod 2),
      IsSymLinearIPSRefutation (cfiAxiom (⊤ : SimpleGraph (Fin 4)) 0 1)
        (cfiActVar (G := (⊤ : SimpleGraph (Fin 4))))
        (cfiActAxiom (G := (⊤ : SimpleGraph (Fin 4)))) C ∧
      C.size ≤ 220 ∧
      ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra (ZMod 2) A]
        (sol : CFIVar (⊤ : SimpleGraph (Fin 4)) → A),
        ∃ y, MvPolynomial.aeval sol (cfiAxiom (⊤ : SimpleGraph (Fin 4)) 0 1 y) ≠ 0 := by
  have hreg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := by
    intro v
    simp
  obtain ⟨C, hC, hsize⟩ := cfi_linear_sym_ips_refutation (⊤ : SimpleGraph (Fin 4)) hreg 0
  refine ⟨C, hC, ?_, fun A _ _ _ sol => hC.no_common_solution sol⟩
  simpa using hsize

end TruthMines.CFILinearSymmetricIPS
