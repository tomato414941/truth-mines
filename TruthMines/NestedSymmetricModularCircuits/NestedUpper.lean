import TruthMines.NestedSymmetricModularCircuits.Defs

/-!
# Depth-`2h` Nested Block-Symmetric `MOD_m`-Circuit Upper Bounds

Self-contained construction of subexponential-size depth-`2h` `TreeAut ks`-symmetric
`MOD_m`-circuits computing `boolAnd` whenever `m` has `r = m.primeFactors.card ≥ 2` distinct
prime divisors (formalizing Theorem 5.1 / Theorem 5.5 of Pago, *ICALP 2026*, via explicit
closed-form `ℤ[p, q]`-expressions of Idziak, Kawałek, and Krzaczkowski, *LICS 2022*):

* `depth_two_full_symmetric_mod_upper`: for any `k ≥ 1`, `B ≥ 1`, and `m` with
  `2 ≤ m.primeFactors.card` and `k < B ^ m.primeFactors.card`, there exists a fully
  `Sym_k`-symmetric `ModCircuit (Fin k) m` of depth `≤ 2` computing `boolAnd` of total size
  (gates plus wires with multiplicities) at most `(2 * m * k + 2) ^ ((m + 2) * B + 5)`.
* `depth_two_h_nested_symmetric_mod_upper`: recursive block composition along `ks` (`ks ≠ []`)
  yields a `TreeAut ks`-symmetric `ModCircuit (TreeLeaf ks) m` of depth `≤ 2 * ks.length`
  computing `boolAnd` of total size at most
  `ks.length * ks.prod * (2 * m * K + 2) ^ ((m + 2) * B + 5)`.
-/

namespace TruthMines.NestedSymmetricModularCircuits

/-- Explicit depth-2 `Sym_k`-symmetric `MOD_m`-circuit computing `boolAnd` on `Fin k` whenever
`m` has `r ≥ 2` distinct prime factors and `k < B ^ r`. -/
theorem depth_two_full_symmetric_mod_upper
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    (k B : ℕ) (hk : 1 ≤ k) (hB : 1 ≤ B) (hkB : k < B ^ m.primeFactors.card) :
    ∃ C : ModCircuit (Fin k) m,
      C.depth ≤ 2 ∧
      C.IsSymmetric ⊤ ∧
      C.Computes boolAnd ∧
      C.size ≤ (2 * m * k + 2) ^ ((m + 2) * B + 5) := by
  sorry

/-- Explicit depth-`2h` `TreeAut ks`-symmetric `MOD_m`-circuit computing `boolAnd` on
`TreeLeaf ks` (`h = ks.length ≥ 1`) whenever `m` has `r ≥ 2` distinct prime factors and every
block size `k ∈ ks` satisfies `1 ≤ k ≤ K` and `k < B ^ r`. -/
theorem depth_two_h_nested_symmetric_mod_upper
    {m : ℕ} (hr : 2 ≤ m.primeFactors.card)
    (ks : List ℕ) (hne : ks ≠ [])
    (K B : ℕ) (hB : 1 ≤ B)
    (hks : ∀ k ∈ ks, 1 ≤ k ∧ k ≤ K ∧ k < B ^ m.primeFactors.card) :
    ∃ C : ModCircuit (TreeLeaf ks) m,
      C.depth ≤ 2 * ks.length ∧
      C.IsSymmetric (TreeAut ks) ∧
      C.Computes boolAnd ∧
      C.size ≤ ks.length * ks.prod * (2 * m * K + 2) ^ ((m + 2) * B + 5) := by
  sorry

end TruthMines.NestedSymmetricModularCircuits
