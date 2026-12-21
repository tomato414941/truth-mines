module

public import TruthMines.BoundedDepthSymmetricIPS.Defs

/-!
# Super-Polynomial Lower Bounds for Bounded-Depth Symmetric Ideal Proof Systems

Unconditional super-polynomial size lower bounds (`n^{Ω(log n / Δ)}`) against bounded-depth
`(Sym_n × Sym_n)`-symmetric `IPS_LIN'` (and `IPS_LIN`) refutations—with **no** multilinearity
restriction and **no** semantic degree restriction—on the polynomial-degree `(Sym_n × Sym_n)`-
invariant Boolean polynomial equation system `bijTraceAxiom r` (`n = 2^{r + 1}`) over `ℚ`,
paired with an explicit polynomial-size, `O(log n)`-depth `(Sym_n × Sym_n)`-symmetric `y`-linear
IPS refutation of the same system:

* Anuj Dawar, Erich Grädel, Leon Kullmann, and Benedikt Pago,
  *Symmetric Proofs in the Ideal Proof System*, MFCS 2025, LIPIcs vol. 345,
  pp. 40:1–40:18 (`arXiv:2504.16820`); Benedikt Pago, PC25 Workshop Slides, p. 20.
* Anuj Dawar, Prateek Dwivedi, Benedikt Pago, and Tim Seppelt,
  *Depth Hierarchies for Symmetric Algebraic Circuits*, `arXiv:2611.23541` (November 2026),
  Section 1.3 (p. 9).
-/

@[expose] public section

namespace TruthMines.BoundedDepthSymmetricIPS

open TruthMines.CFILinearSymmetricIPS

/-- **Logarithmic-depth, polynomial-size `(Sym_n × Sym_n)`-symmetric `IPS_LIN` upper bound:**
For every `r ∈ ℕ` (`n = 2^{r + 1}`), the unsatisfiable bipartite bijection-trace polynomial
system `bijTraceAxiom r` over `ℚ` admits an explicit `(Sym_n × Sym_n)`-symmetric `y`-linear
Ideal Proof System refutation of depth at most `12 r + 32` (`O(log n)`) and gate size at most
`64 (r + 2) n^6` (`O(n^6 log n)`). -/
theorem bijTrace_log_depth_sym_ips_lin_upper_bound (r : ℕ) :
    ∃ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
      IsSymLinearIPSRefutation (bijTraceAxiom r)
        (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C ∧
      circuitDepth C ≤ 12 * r + 32 ∧
      C.size ≤ 64 * (r + 2) * (dimN r) ^ 6 := by
  sorry

/-- **Quantitative bounded-depth `(Sym_n × Sym_n)`-symmetric `IPS_LIN'` size lower bound:**
For every `r, Δ, p, k₀, m ∈ ℕ` (`n = 2^{r + 1}`) satisfying `1 ≤ p`, `1 ≤ k₀`, `1 ≤ m`,
`4 k₀ ≤ n`, `4 k₀ (p m + 2) ≤ n`, and `16 p · 3^{2 p Δ + 1} ≤ n`, every `(Sym_n × Sym_n)`-
symmetric `IPS_LIN'` refutation `C` of `bijTraceAxiom r` over `ℚ` of depth `≤ Δ` (with no
multilinearity or semantic degree restriction) has gate size at least `min (k₀!) (m^p)`. -/
theorem bijTrace_bounded_depth_sym_ips_lin1_lower_bound
    {r Δ p k₀ m : ℕ}
    (hp : 1 ≤ p) (hk₀ : 1 ≤ k₀) (hm : 1 ≤ m)
    (hBochert : 4 * k₀ ≤ dimN r)
    (hBoot : 4 * k₀ * (p * m + 2) ≤ dimN r)
    (hBall : 16 * p * 3 ^ (2 * p * Δ + 1) ≤ dimN r)
    (C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ)
    (hC : IsSymIPSLIN1Refutation (bijTraceAxiom r) .trace
      (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C)
    (hdepth : circuitDepth C ≤ Δ) :
    min (Nat.factorial k₀) (m ^ p) ≤ C.size := by
  sorry

/-- **Separation of bounded-depth symmetric linear IPS from logarithmic-depth / general
symmetric linear IPS:**
1. Every `bijTraceAxiom r` (`n = 2^{r + 1}`) admits an `(Sym_n × Sym_n)`-symmetric `y`-linear
   IPS refutation over `ℚ` of depth `O(log n)` and polynomial gate size `O(n^6 log n)`.
2. For every fixed depth bound `Δ ≥ 1` and every polynomial exponent `c ∈ ℕ`, for all
   sufficiently large `r`, every `(Sym_n × Sym_n)`-symmetric `IPS_LIN'` (and hence every
   `(Sym_n × Sym_n)`-symmetric `IPS_LIN`) refutation of `bijTraceAxiom r` of depth `≤ Δ`
   requires gate size strictly greater than `n^c`. -/
theorem bounded_depth_sym_ips_separation :
    (∀ r : ℕ,
      ∃ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
        IsSymLinearIPSRefutation (bijTraceAxiom r)
          (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C ∧
        circuitDepth C ≤ 12 * r + 32 ∧
        C.size ≤ 64 * (r + 2) * (dimN r) ^ 6) ∧
    (∀ (Δ : ℕ), 1 ≤ Δ → ∀ c : ℕ,
      ∃ r₀ : ℕ, ∀ r ≥ r₀,
        ∀ C : AlgebraicCircuit (BipVar (dimN r) ⊕ BijTraceAxiomIdx (dimN r)) ℚ,
          IsSymIPSLIN1Refutation (bijTraceAxiom r) .trace
            (bipActVar (n := dimN r)) (bijTraceActAxiom (n := dimN r)) C →
          circuitDepth C ≤ Δ →
          (dimN r) ^ c < C.size) := by
  sorry

end TruthMines.BoundedDepthSymmetricIPS
