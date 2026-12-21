import TruthMines.NestedSymmetricModularCircuits.Defs
import TruthMines.NestedSymmetricModularCircuits.BinomialPeriod
import TruthMines.NestedSymmetricModularCircuits.PolynomialDegree
import TruthMines.NestedSymmetricModularCircuits.DepthTwoLower
import TruthMines.NestedSymmetricModularCircuits.NestedUpper

/-!
# Exponential Size-Depth Tradeoffs for Nested Block-Symmetric Modular Circuits

Affirmative resolution of **Open Question 1** of Benedikt Pago, *Optimal Lower Bounds for
Symmetric Modular Circuits*, ICALP 2026, LIPIcs Vol. 374, pp. 187:1–187:20 (`arXiv:2604.04760v2`,
Section 1.1, p. 3 & Section 6, p. 20):

> *"1. Is there a size-depth tradeoff for nested block symmetric circuits?"*

While under full `Sym_n`-symmetry depth-2 `MOD_m`-circuits already achieve the optimal constant-depth
size `2^{Θ_m(n^{1/r} log n)}` (`r = ω(m) ≥ 2`), we prove that under nested wreath-product
symmetry `Aut(T_n^k) = Sym_{k₁} ≀ ⋯ ≀ Sym_{k_h}` on balanced height-`h` trees (`h ≥ 2`),
depth-2 circuits require `2^{Ω_{m,h}(n^{1/r} log n)}` gates (for `boolAnd`, `boolOr`, and
`boolMajority`), whereas depth-`2h` circuits compute `boolAnd` in size
`2^{O_{m,h}(n^{1/(h r)} log n)}` — an unconditional super-polynomial separation `(C_{2h}.size)^E < C_2.size`
for every exponent `E : ℕ`, as well as an exponential-vs.-quasilinear separation on constant-fanout
`m`-ary trees `T_{m^h}^{(m, …, m)}` where single-level bounds (`2^{Ω(k_max^{1/r})}`) degenerate to `O(1)`.
-/

namespace TruthMines.NestedSymmetricModularCircuits

/-- Quantitative size-depth tradeoff on balanced height-`h` trees `T_{k^h}^{(k, …, k)}`
(`h ≥ 1`, `r = m.primeFactors.card ≥ 2`, `k ≥ m * 2 ^ r`): there exists a scale `s ≥ 2` with
`m * s ^ r ≤ k < m * (s + 1) ^ r` such that depth-`2h` `TreeAut`-symmetric `MOD_m`-circuits
compute `boolAnd` in size `≤ h * k^h * (2 m k + 2)^((m + 2) m (s + 1) + 5)`, whereas every
depth-`2` `TreeAut`-symmetric `MOD_m`-circuit computing `boolAnd` or `boolOr` has at least
`(k.choose (s + 1)) ^ ((s + 1) ^ (h - 1))` gates. -/
theorem nested_symmetric_mod_size_depth_tradeoff
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    {h : ℕ} (hh : 1 ≤ h)
    {k : ℕ} (hk : m * 2 ^ m.primeFactors.card ≤ k) :
    ∃ s : ℕ,
      2 ≤ s ∧
      m * s ^ m.primeFactors.card ≤ k ∧
      k < m * (s + 1) ^ m.primeFactors.card ∧
      (∃ C_deep : ModCircuit (TreeLeaf (List.replicate h k)) m,
        C_deep.depth ≤ 2 * h ∧
        C_deep.IsSymmetric (TreeAut (List.replicate h k)) ∧
        C_deep.Computes boolAnd ∧
        C_deep.size ≤ h * k ^ h * (2 * m * k + 2) ^ ((m + 2) * m * (s + 1) + 5)) ∧
      (∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h k)) m,
        C_shallow.depth ≤ 2 →
        C_shallow.IsSymmetric (TreeAut (List.replicate h k)) →
        (C_shallow.Computes boolAnd ∨ C_shallow.Computes boolOr) →
        (k.choose (s + 1)) ^ ((s + 1) ^ (h - 1)) ≤ C_shallow.numGates) := by
  sorry

/-- Affirmative resolution of Pago (*ICALP 2026*, Open Question 1): for every composite modulus `m`
with `r = m.primeFactors.card ≥ 2`, every nesting height `h ≥ 2`, and every polynomial degree
`E : ℕ`, for all sufficiently large fanout `k`, there exists a depth-`2h`
`TreeAut (List.replicate h k)`-symmetric `MOD_m`-circuit `C_deep` computing `boolAnd` such that
every depth-`2` `TreeAut (List.replicate h k)`-symmetric `MOD_m`-circuit `C_shallow` computing
`boolAnd`, `boolOr`, or `boolMajority` satisfies `(C_deep.size) ^ E < C_shallow.numGates`. -/
theorem nested_symmetric_mod_superpolynomial_depth_separation
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    {h : ℕ} (hh : 2 ≤ h)
    (E : ℕ) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀,
      ∃ C_deep : ModCircuit (TreeLeaf (List.replicate h k)) m,
        C_deep.depth ≤ 2 * h ∧
        C_deep.IsSymmetric (TreeAut (List.replicate h k)) ∧
        C_deep.Computes boolAnd ∧
        ∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h k)) m,
          C_shallow.depth ≤ 2 →
          C_shallow.IsSymmetric (TreeAut (List.replicate h k)) →
          (C_shallow.Computes boolAnd ∨
            C_shallow.Computes boolOr ∨
            C_shallow.Computes boolMajority) →
          C_deep.size ^ E < C_shallow.numGates := by
  sorry

/-- Constant-fanout `m`-ary tree separation on `T_{m^h}^{(m, …, m)}` (`r = m.primeFactors.card ≥ 2`,
`h ≥ 1`, e.g. `m = 6` on balanced `6`-ary trees where single-level `k_max` bounds give `O(1)`):
every `TreeAut`-invariant polynomial over `ZMod m` weakly representing `boolAnd` or `boolOr` has
degree at least `2 ^ h`, every depth-`2` `TreeAut`-symmetric `MOD_m`-circuit computing `boolAnd`
or `boolOr` has at least `(m.choose 2) ^ (2 ^ (h - 1))` gates, while depth-`2h`
`TreeAut`-symmetric `MOD_m`-circuits compute `boolAnd` in size
`≤ h * m ^ h * (2 * m ^ 2 + 2) ^ ((m + 2) * m + 5)`. -/
theorem constant_fanout_nested_symmetric_mod_separation
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    {h : ℕ} (hh : 1 ≤ h) :
    (∀ F : MvPolynomial (TreeLeaf (List.replicate h m)) (ZMod m),
      IsBoolInvariant (TreeAut (List.replicate h m)) (evalBool m F) →
      (WeaklyRepresents m (evalBool m F) boolAnd ∨
        WeaklyRepresents m (evalBool m F) boolOr) →
      2 ^ h ≤ F.totalDegree) ∧
    (∀ C_shallow : ModCircuit (TreeLeaf (List.replicate h m)) m,
      C_shallow.depth ≤ 2 →
      C_shallow.IsSymmetric (TreeAut (List.replicate h m)) →
      (C_shallow.Computes boolAnd ∨ C_shallow.Computes boolOr) →
      (m.choose 2) ^ (2 ^ (h - 1)) ≤ C_shallow.numGates) ∧
    (∃ C_deep : ModCircuit (TreeLeaf (List.replicate h m)) m,
      C_deep.depth ≤ 2 * h ∧
      C_deep.IsSymmetric (TreeAut (List.replicate h m)) ∧
      C_deep.Computes boolAnd ∧
      C_deep.size ≤ h * m ^ h * (2 * m ^ 2 + 2) ^ ((m + 2) * m + 5)) := by
  sorry

end TruthMines.NestedSymmetricModularCircuits
