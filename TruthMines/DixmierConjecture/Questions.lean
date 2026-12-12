import TruthMines.Frontier
import TruthMines.DixmierConjecture.WeylAlgebraFoundation
import TruthMines.DixmierConjecture.HigherRankRefutationAndJacobianBridge
import TruthMines.DixmierConjecture.MatrixMoritaAndKontsevichObstruction
import TruthMines.DixmierConjecture.FractionalWeylAndMultiRootWronskian
import TruthMines.DixmierConjecture.MinimalCounterexampleDegreeBounds

/-!
# Frontier Questions for the Dixmier Conjecture on Weyl Algebras

Jacques Dixmier (*Bull. Soc. Math. France* 96 (1968), 209–242, Problem 1) asked whether every
`K`-algebra endomorphism of the first Weyl algebra `A_1(K)` over a characteristic-zero field `K`
is automatically an automorphism, and more generally whether every `K`-algebra endomorphism of the
rank-`n` Weyl algebra `A_n(K)` is surjective (`End_K(A_n(K)) = Aut_K(A_n(K))`).

While Tsuchimoto (*J. Math. Sci. Univ. Tokyo* 12 (2005), 419–499), Belov-Kanel & Kontsevich
(*Invent. Math.* 167 (2007), 395–412), and Adjamagbo & van den Essen (*Invent. Math.* 168 (2007),
423–428) established the implication `DC_n → JC_n` (and stable equivalence `DC_∞ ↔ JC_∞`),
Levent Alpöge (`arXiv:2602.07257`, 2026) refuted `DC_n` for all ranks `n ≥ 3` over every
characteristic-zero field, leaving `DC_1` (`A_1(K)`), `DC_2` (`A_2(K)`), and the Kanel-Belov &
Fedorov matrix generalization `End_K(M_2(A_1(K))) = Aut_K(M_2(A_1(K)))` (`arXiv:2610.33919`, 2026)
as the central open frontiers.

For `DC_1`, Guccione, Guccione, and Valqui (*J. Algebra* 399 (2014), 581–633, `arXiv:1111.6100`)
analyzed diagonal-crossing faces of Heisenberg-Weyl pairs `(P_0, Q_0) ∈ A_1(K)²` (`[Q_0, P_0] = 1`,
`(1, 1)`-degrees `(m B, n B)` with `gcd(m, n) = 1`, `m, n ≥ 2`, `B = gcd(deg P_0, deg Q_0)`),
treating the single-root Wronskian case `d = gcd(f_1 - 1, f_2 - 1) = 1` in Proposition 7.3(6) and
Corollary 7.4 to prove `B > 15`. Directly on actual operators `P_0, Q_0 : WeylAlgebra 1 K` and
`FractionalWeyl l K`, this package proves the Quantum GGV Central Theorem, UFD power factorization
`R^m, R^n` with `u + v ≤ B = gcd(weylTotalDeg P_0, weylTotalDeg Q_0)`, the multi-root Wronskian
residue-partition reduction for arbitrary `d ≥ 1`, the sharp universal lower bound
`6 d + 3 ≤ u + v ≤ B` (`6 d + 4 ≤ u + v ≤ B` for even `d`), multi-root degree and GCD exclusions
for `d ≥ 2` (`15 < u + v ≤ B`), `d ≥ 3` (`20 < u + v ≤ B`), and `d ≥ 4` (`27 < u + v ≤ B`), and
explicit polynomial sharpness witnesses at `u + v = 16` (`d = 2`) and `u + v = 21` (`d = 3`).
-/

set_option autoImplicit false

namespace TruthMines.DixmierConjecture

open TruthMines.JacobianConjecture
open TruthMines.JacobianConjecture.LaurentPolyY

/-- **Dixmier's Problem 1 (`DC_1`, 1968 — Open)**:
over every characteristic-zero field `K`, every `K`-algebra endomorphism of the first Weyl algebra
`WeylAlgebra 1 K` (`A_1(K)`) is bijective. -/
@[open_question, search_keys "Dixmier conjecture" "Weyl algebra" "rank 1"
  "automorphism" "first Weyl algebra"]
def DixmierConjectureRank1CharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], DixmierConjectureAt 1 K

/-- **Rank-2 Dixmier Conjecture (`DC_2` — Open)**:
over every characteristic-zero field `K`, every `K`-algebra endomorphism of the second Weyl algebra
`WeylAlgebra 2 K` (`A_2(K)`) is bijective (equivalently, implies the planar Jacobian Conjecture
`JC_2` via `dixmierConjectureAt_implies_jacobianConjectureAt`). -/
@[open_question, search_keys "Dixmier conjecture" "second Weyl algebra" "rank 2"
  "planar Jacobian conjecture"]
def DixmierConjectureRank2CharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K], DixmierConjectureAt 2 K

/-- **2-by-2 Matrix Dixmier Conjecture over the First Weyl Algebra (Open, Kanel-Belov &
Fedorov `arXiv:2610.33919`)**:
over every characteristic-zero field `K`, every `K`-algebra endomorphism of the matrix Weyl
algebra `Matrix (Fin 2) (Fin 2) (WeylAlgebra 1 K)` (`M_2(A_1(K))`) is bijective. -/
@[open_question, search_keys "Dixmier conjecture" "matrix Weyl algebra" "Morita"
  "2610.33919" "Kanel-Belov" "Fedorov"]
def MatrixDixmierConjectureRank1Size2CharZero : Prop :=
  ∀ (K : Type) [Field K] [CharZero K]
    (φ : Matrix (Fin 2) (Fin 2) (WeylAlgebra 1 K) →ₐ[K]
         Matrix (Fin 2) (Fin 2) (WeylAlgebra 1 K)),
    Function.Bijective φ

/-- **Operator-Level Multi-Root Crossing-Face GCD Degree Bounds and Sharpness on `WeylAlgebra 1 K`
(Settled)**:
directly for every characteristic-zero field `K`, every operator pair `P0, Q0 : WeylAlgebra 1 K`
satisfying `Q0 * P0 - P0 * Q0 = 1` with `(1, 1)`-degrees `weylTotalDeg P0 = m * B` and
`weylTotalDeg Q0 = n * B` (`2 ≤ m`, `2 ≤ n`, `Nat.Coprime m n`), and every diagonal-crossing face
`(ρ, σ)` (`0 < ρ`, `σ < 0`, `0 < ρ + σ`, `Int.gcd ρ σ = 1`) with proportional `(ρ, σ)`-weights
and face endpoints `stP.2 < stP.1`, `enP.1 < enP.2`:
1. there exist reduced polynomial generators `R, F` (`IsFaceEndpoints ρ σ R (r', s') (u, v)`,
   `enP = (m * u, m * v)`, `IsFaceEndpoints ρ σ F (1, 1) (f₁, f₂)`,
   `d = Nat.gcd (f₁ - 1) (f₂ - 1) ≥ 1`) such that
   `6 * d + 3 ≤ u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)` (and
   `6 * d + 4 ≤ u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)` when `Even d`), with
   `u + v ∉ {6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31}`;
2. in the multi-root regimes beyond Guccione–Guccione–Valqui (`arXiv:1111.6100` Prop. 7.3(6),
   `d = 1`):
   - `2 ≤ d → 15 < u + v ∧ 15 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧ u + v ∉ {17, 18, 19, 20, 23, 26, 27, 29, 31}`;
   - `3 ≤ d → 20 < u + v ∧ 20 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧ u + v ∉ {23, 24, 26, 27, 29, 30, 31, 32}`;
   - `4 ≤ d → 27 < u + v ∧ 27 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧ u + v ∉ {29, 30, 31, 32, 35}`; and
3. the reduced Wronskian thresholds `15 < u + v` (`d ≥ 2`) and `20 < u + v` (`d ≥ 3`) are sharp,
   witnessed by explicit solutions of `IsReducedWronskianPair` at `d = 2, u + v = 16`
   (`(u, v) = (4, 12)`) and `d = 3, u + v = 21` (`(u, v) = (6, 15)`). -/
@[open_question, search_keys "Dixmier conjecture" "Weyl algebra" "1111.6100"
  "Guccione" "Valqui" "crossing face" "multi-root Wronskian" "degree bound"]
def DixmierWeylMultiRootCrossingBounds : Prop :=
  (∀ (K : Type) [Field K] [CharZero K]
      (P0 Q0 : WeylAlgebra 1 K) (_ : Q0 * P0 - P0 * Q0 = 1)
      (m n B : ℕ) (_ : 2 ≤ m) (_ : 2 ≤ n) (_ : Nat.Coprime m n)
      (_ : weylTotalDeg P0 = m * B) (_ : weylTotalDeg Q0 = n * B)
      (ρ σ : ℤ) (_ : 0 < ρ) (_ : σ < 0) (_ : 0 < ρ + σ) (_ : Int.gcd ρ σ = 1)
      (_ : (n : ℤ) * vWeight ρ σ (weylSym1 P0) = (m : ℤ) * vWeight ρ σ (weylSym1 Q0))
      (stP enP : ℤ × ℤ) (_ : IsFaceEndpoints ρ σ (weylSym1 P0) stP enP)
      (_ : stP.2 < stP.1) (_ : enP.1 < enP.2),
    ∃ (R F : LaurentPolyY K) (r' s' u v f₁ f₂ d : ℕ),
      IsFaceEndpoints ρ σ R (r', s') (u, v) ∧
      enP = (((m * u : ℕ) : ℤ), ((m * v : ℕ) : ℤ)) ∧
      IsFaceEndpoints ρ σ F (1, 1) (f₁, f₂) ∧
      d = Nat.gcd (f₁ - 1) (f₂ - 1) ∧ 1 ≤ d ∧
      6 * d + 3 ≤ u + v ∧
      u + v ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
      (Even d → 6 * d + 4 ≤ u + v ∧ 6 * d + 4 ≤ Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0)) ∧
      u + v ∉ ({6, 7, 8, 11, 12, 13, 14, 17, 19, 23, 26, 29, 31} : Finset ℕ) ∧
      (2 ≤ d →
        15 < u + v ∧ 15 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
        u + v ∉ ({17, 18, 19, 20, 23, 26, 27, 29, 31} : Finset ℕ)) ∧
      (3 ≤ d →
        20 < u + v ∧ 20 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
        u + v ∉ ({23, 24, 26, 27, 29, 30, 31, 32} : Finset ℕ)) ∧
      (4 ≤ d →
        27 < u + v ∧ 27 < Nat.gcd (weylTotalDeg P0) (weylTotalDeg Q0) ∧
        u + v ∉ ({29, 30, 31, 32, 35} : Finset ℕ))) ∧
  (∀ (K : Type) [Field K] [CharZero K],
    (∃ gBar hTilde : Polynomial K,
      IsReducedWronskianPair 4 (-1) 1 0 gBar hTilde ∧
      hTilde.natDegree = 2 ∧ gBar.natDegree = 3) ∧
    (∃ gBar hTilde : Polynomial K,
      IsReducedWronskianPair 3 (-1) 1 0 gBar hTilde ∧
      hTilde.natDegree = 3 ∧ gBar.natDegree = 5))

theorem dixmierWeylMultiRootCrossingBounds_proved :
    DixmierWeylMultiRootCrossingBounds :=
  ⟨fun _ _ _ _ _ hcomm _ _ _ hm hn hcop hdegP hdegQ _ _ hρ hσ hsum hgcd hprop _ _ hendP hst hen =>
      weylAlgebra_multiRoot_crossing_gcd_bounds hcomm hm hn hcop hdegP hdegQ
        hρ hσ hsum hgcd hprop hendP hst hen,
   fun _ _ _ =>
      ⟨crossing_wronskian_sharpness_witness_sum_16,
       crossing_wronskian_sharpness_witness_sum_21⟩⟩

end TruthMines.DixmierConjecture
