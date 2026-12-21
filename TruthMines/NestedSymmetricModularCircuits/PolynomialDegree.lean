import TruthMines.NestedSymmetricModularCircuits.Defs
import TruthMines.NestedSymmetricModularCircuits.BinomialPeriod

/-!
# Multiplicative `ZMod m`-Polynomial Degree Lower Bounds under Wreath-Product Symmetry

Generalizes the classical symmetric modular polynomial degree lower bound of Barrington, Beigel,
and Rudich (*Computational Complexity* 4:367–382, 1994) from full `Sym_n`-symmetry to arbitrary
iterated wreath products `TreeAut ks = Sym_{k₁} ≀ ⋯ ≀ Sym_{k_h}`:

* `nested_symmetric_multilinear_degree_lower`: every `TreeAut ks`-invariant multilinear
  representation over `ZMod m` (`m ≥ 2`) weakly representing `boolAnd` on `TreeLeaf ks` has
  degree at least `∏_{j=1}^h (s_j + 1)` whenever `binomialModPeriod m s_j ≤ k_j` at every level.
* `nested_symmetric_zmod_poly_degree_lower`: every `TreeAut ks`-invariant polynomial
  `F : MvPolynomial (TreeLeaf ks) (ZMod m)` weakly representing `boolAnd` satisfies
  `(ss.map (· + 1)).prod ≤ F.totalDegree`, yielding `ks.prod < m ^ ks.length * F.totalDegree ^ r`
  for `r = m.primeFactors.card ≥ 2` and `k_j ≥ m * 2 ^ r` (`nested_symmetric_zmod_poly_power_lower`),
  as well as `2 ^ h ≤ F.totalDegree` on constant-fanout `m`-ary trees `k_j = m`.
* `nested_symmetric_zmod_poly_or_degree_lower` and
  `nested_symmetric_zmod_poly_majority_degree_lower`: the same multiplicative degree lower bounds
  for `boolOr` and `boolMajority`.
-/

namespace TruthMines.NestedSymmetricModularCircuits

/-- `f : (α → Bool) → ZMod m` admits a multilinear representation over `ZMod m` of degree
at most `D`. -/
def HasMultilinearDegreeLe {α : Type*} [Fintype α] (m D : ℕ)
    (f : (α → Bool) → ZMod m) : Prop :=
  ∃ c : Finset α → ZMod m,
    (∀ I : Finset α, D < I.card → c I = 0) ∧
    ∀ x : α → Bool, f x = ∑ I : Finset α, c I * ∏ i ∈ I, boolToZMod m (x i)

/-- Core inductive degree lower bound for `TreeAut ks`-invariant multilinear representations
over `ZMod m` (`m ≥ 2`) weakly representing `boolAnd`. -/
theorem nested_symmetric_multilinear_degree_lower
    {m : ℕ} (hm : 2 ≤ m)
    (ks ss : List ℕ) (D : ℕ) (f : (TreeLeaf ks → Bool) → ZMod m)
    (hlen : ks.length = ss.length)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (hinv : IsBoolInvariant (TreeAut ks) f)
    (hrep : WeaklyRepresents m f boolAnd)
    (hdeg : HasMultilinearDegreeLe m D f) :
    (ss.map (· + 1)).prod ≤ D := by
  sorry

/-- Multiplicative `ZMod m`-polynomial degree lower bound for `boolAnd` under nested
wreath-product symmetry `TreeAut ks`. -/
theorem nested_symmetric_zmod_poly_degree_lower
    {m : ℕ} (hm : 2 ≤ m)
    (ks ss : List ℕ) (F : MvPolynomial (TreeLeaf ks) (ZMod m))
    (hlen : ks.length = ss.length)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (hinv : IsBoolInvariant (TreeAut ks) (evalBool m F))
    (hrep : WeaklyRepresents m (evalBool m F) boolAnd) :
    (ss.map (· + 1)).prod ≤ F.totalDegree := by
  sorry

/-- Power-law degree lower bound `n < m^h · (deg F)^r` (`deg F = Ω_{m,h}(n^{1/r})`) for any
modulus `m` with `r = m.primeFactors.card ≥ 2` distinct prime factors and block sizes
`k_j ≥ m * 2 ^ r`. -/
theorem nested_symmetric_zmod_poly_power_lower
    {m : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ m.primeFactors.card)
    (ks : List ℕ) (hk : ∀ k ∈ ks, m * 2 ^ m.primeFactors.card ≤ k)
    (F : MvPolynomial (TreeLeaf ks) (ZMod m))
    (hinv : IsBoolInvariant (TreeAut ks) (evalBool m F))
    (hrep : WeaklyRepresents m (evalBool m F) boolAnd) :
    ks.prod < m ^ ks.length * F.totalDegree ^ m.primeFactors.card := by
  sorry

/-- Multiplicative `ZMod m`-polynomial degree lower bound for `boolOr` under nested
wreath-product symmetry `TreeAut ks`. -/
theorem nested_symmetric_zmod_poly_or_degree_lower
    {m : ℕ} (hm : 2 ≤ m)
    (ks ss : List ℕ) (F : MvPolynomial (TreeLeaf ks) (ZMod m))
    (hlen : ks.length = ss.length)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (hinv : IsBoolInvariant (TreeAut ks) (evalBool m F))
    (hrep : WeaklyRepresents m (evalBool m F) boolOr) :
    (ss.map (· + 1)).prod ≤ F.totalDegree := by
  sorry

/-- Multiplicative `ZMod m`-polynomial degree lower bound for `boolMajority` on
`TreeLeaf (ks ++ [k_top])` under nested wreath-product symmetry `TreeAut (ks ++ [k_top])`,
via equivariant top-level subtree restriction to `k_top / 2` active subtrees. -/
theorem nested_symmetric_zmod_poly_majority_degree_lower
    {m : ℕ} (hm : 2 ≤ m)
    (ks ss : List ℕ) (k_top s_top : ℕ)
    (F : MvPolynomial (TreeLeaf (ks ++ [k_top])) (ZMod m))
    (hlen : ks.length = ss.length)
    (hper : ∀ p ∈ List.zip ks ss, binomialModPeriod m p.2 ≤ p.1)
    (hper_top : binomialModPeriod m s_top ≤ k_top / 2)
    (hinv : IsBoolInvariant (TreeAut (ks ++ [k_top])) (evalBool m F))
    (hrep : WeaklyRepresents m (evalBool m F) boolMajority) :
    (s_top + 1) * (ss.map (· + 1)).prod ≤ F.totalDegree := by
  sorry

end TruthMines.NestedSymmetricModularCircuits
