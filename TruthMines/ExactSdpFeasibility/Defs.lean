module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-!
# Exact Semidefinite Feasibility, Reformulations, and Regular Facial Reduction

Definitions for integer and real semidefinite feasibility problems
$$\sum_{i=1}^m x_i A_i + B \succeq 0,$$
rational bit-size following Schrijver (§2.1) and Pataki–Touzov (*SIAM J. Optim.* 34(1):977–1005,
2024, §1), regular facial reduction sequences (Definition 1), problem reformulations
(Definition 2 and its affine extension), and dual orthogonality / singularity degree zero.
-/

@[expose] public section

namespace TruthMines.ExactSdpFeasibility

open Matrix

/-- A real semidefinite feasibility problem `B + ∑ i, x i • A i ⪰ 0` with `m` scalar variables
and `n × n` real symmetric data matrices. -/
structure RealSDP (m n : ℕ) where
  A : Fin m → Matrix (Fin n) (Fin n) ℝ
  B : Matrix (Fin n) (Fin n) ℝ
  symm_A : ∀ i : Fin m, (A i).IsSymm
  symm_B : B.IsSymm

/-- An integer semidefinite feasibility problem with `m` scalar variables and `n × n` integer
symmetric data matrices. -/
structure IntSDP (m n : ℕ) where
  A : Fin m → Matrix (Fin n) (Fin n) ℤ
  B : Matrix (Fin n) (Fin n) ℤ
  symm_A : ∀ i : Fin m, (A i).IsSymm
  symm_B : B.IsSymm

/-- Entrywise absolute-value bound `≤ K` on all constraint and constant matrices of an
integer semidefinite program. -/
def IntSDP.EntryBound {m n : ℕ} (P : IntSDP m n) (K : ℕ) : Prop :=
  (∀ (i : Fin m) (a b : Fin n), |P.A i a b| ≤ (K : ℤ)) ∧
    ∀ a b : Fin n, |P.B a b| ≤ (K : ℤ)

/-- Cast an integer semidefinite program to a real semidefinite program. -/
def IntSDP.toRealSDP {m n : ℕ} (P : IntSDP m n) : RealSDP m n where
  A i := (P.A i).map Int.cast
  B := P.B.map Int.cast
  symm_A i := by
    ext a b
    simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℝ) (congrFun₂ (P.symm_A i) a b)
  symm_B := by
    ext a b
    simpa [Matrix.transpose_apply] using congrArg (Int.cast : ℤ → ℝ) (congrFun₂ P.symm_B a b)

/-- Linear matrix pencil evaluation `S(x) = B + ∑ i, x i • A i`. -/
def RealSDP.eval {m n : ℕ} (P : RealSDP m n) (x : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P.B + ∑ i : Fin m, x i • P.A i

/-- Homogeneous linear pencil `∑ i, x i • A i`. -/
def RealSDP.homEval {m n : ℕ} (P : RealSDP m n) (x : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑ i : Fin m, x i • P.A i

/-- Real feasibility `S(x) ⪰ 0`. -/
def RealSDP.Feasible {m n : ℕ} (P : RealSDP m n) (x : Fin m → ℝ) : Prop :=
  (P.eval x).PosSemidef

/-- Strict real feasibility (Slater condition / primal singularity degree zero) `S(x) ≻ 0`. -/
def RealSDP.StrictlyFeasible {m n : ℕ} (P : RealSDP m n) (x : Fin m → ℝ) : Prop :=
  (P.eval x).PosDef

/-- The feasible spectrahedron `{x ∈ ℝ^m | S(x) ⪰ 0}`. -/
def RealSDP.feasibleSet {m n : ℕ} (P : RealSDP m n) : Set (Fin m → ℝ) :=
  {x | P.Feasible x}

/-- Linear independence of the constraint matrices `A_0, ..., A_{m-1}` over `ℝ`. -/
def RealSDP.Indep {m n : ℕ} (P : RealSDP m n) : Prop :=
  LinearIndependent ℝ P.A

/-- Rational feasibility of an integer semidefinite program. -/
def IntSDP.RatFeasible {m n : ℕ} (P : IntSDP m n) (q : Fin m → ℚ) : Prop :=
  P.toRealSDP.Feasible (fun i => (q i : ℝ))

/-- Strict rational feasibility of an integer semidefinite program. -/
def IntSDP.StrictlyRatFeasible {m n : ℕ} (P : IntSDP m n) (q : Fin m → ℚ) : Prop :=
  P.toRealSDP.StrictlyFeasible (fun i => (q i : ℝ))

/-- Strict integer feasibility of an integer semidefinite program. -/
def IntSDP.StrictlyIntFeasible {m n : ℕ} (P : IntSDP m n) (z : Fin m → ℤ) : Prop :=
  P.toRealSDP.StrictlyFeasible (fun i => (z i : ℝ))

/-- Dual orthogonality `Y ∈ L^⊥ ∩ S^n`, i.e., `Y` is symmetric and `trace (A_i * Y) = 0` for all `i`. -/
def RealSDP.DualOrthogonal {m n : ℕ} (P : RealSDP m n) (Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Y.IsSymm ∧ ∀ i : Fin m, (P.A i * Y).trace = 0

/-- Strict homogeneous dual feasibility `Y ≻ 0` with `A_i • Y = 0` for all `i` (Pataki–Touzov
eq. (2.7)), witnessing maximum dual rank `n` and dual singularity degree `k = 0`. -/
def RealSDP.StrictlyDualFeasible {m n : ℕ} (P : RealSDP m n)
    (Y : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Y.PosDef ∧ P.DualOrthogonal Y

/-- Proposition 1(2) of Pataki–Touzov (2024): `L ∩ S_+^n = {0}`. -/
def RealSDP.TrivialLinearPSDIntersection {m n : ℕ} (P : RealSDP m n) : Prop :=
  ∀ x : Fin m → ℝ, (P.homEval x).PosSemidef → P.homEval x = 0

/-- Prefix sum `r_0 + ... + r_{i-1}` of block sizes in a regular facial reduction sequence. -/
def blockPrefixSum {k : ℕ} (r : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), r j

/-- **Definition 1 of Pataki–Touzov (2024)**: `(C_0, ..., C_{k-1})` is a regular facial reduction
sequence for `S_+^n` with identity-block sizes `r_0, ..., r_{k-1}` if each `C_i` is symmetric and
its trailing `(n - (r_0 + ... + r_{i-1})) × (n - (r_0 + ... + r_{i-1}))` principal block has the
form `diag(I_{r_i}, 0)`, while entries with row index `< r_0 + ... + r_{i-1}` or column index
`< r_0 + ... + r_{i-1}` are completely unrestricted (`×` blocks). -/
structure IsRegularFacialReductionSeq {n k : ℕ} (r : Fin k → ℕ)
    (C : Fin k → Matrix (Fin n) (Fin n) ℝ) : Prop where
  total_le : (∑ i : Fin k, r i) ≤ n
  symm : ∀ i : Fin k, (C i).IsSymm
  trailing_block :
    ∀ (i : Fin k) (a b : Fin n),
      blockPrefixSum r i ≤ a.1 →
      blockPrefixSum r i ≤ b.1 →
      C i a b =
        if a.1 < blockPrefixSum r i + r i ∧ b.1 < blockPrefixSum r i + r i then
          if a = b then 1 else 0
        else 0

/-- **Definition 2 of Pataki–Touzov (2024)**: `P'` is a reformulation of `P` obtained by an
invertible linear change of variables `M ∈ GL_m(ℝ)` (generated by variable swaps and nonzero
row operations `A_i ← λ A_i + μ A_j`) together with an invertible matrix congruence
`A_i ← Tᵀ A_i T`, `B ← Tᵀ B T` (`T ∈ GL_n(ℝ)`). -/
def RealSDP.Reformulation {m n : ℕ} (P P' : RealSDP m n) : Prop :=
  ∃ (M : (Matrix (Fin m) (Fin m) ℝ)ˣ) (T : (Matrix (Fin n) (Fin n) ℝ)ˣ),
    (∀ i : Fin m, P'.A i = T.1ᵀ * (∑ j : Fin m, M.1 i j • P.A j) * T.1) ∧
      P'.B = T.1ᵀ * P.B * T.1

/-- Congruence-only ("similarity" / operation (3) of Definition 2) reformulation
`A'_i = Tᵀ A_i T`, `B' = Tᵀ B T`, which leaves the variable vector `x` unchanged. -/
def RealSDP.CongruenceReformulation {m n : ℕ} (P P' : RealSDP m n) : Prop :=
  ∃ T : (Matrix (Fin n) (Fin n) ℝ)ˣ,
    (∀ i : Fin m, P'.A i = T.1ᵀ * P.A i * T.1) ∧
      P'.B = T.1ᵀ * P.B * T.1

/-- Extended affine reformulation allowing, in addition to `(M, T) ∈ GL_m(ℝ) × GL_n(ℝ)`, an
arbitrary affine variable shift `B ← B + ∑ j, c_j A_j` (as in Pataki, *SIAM Review* 61(4), 2019). -/
def RealSDP.AffineReformulation {m n : ℕ} (P P' : RealSDP m n) : Prop :=
  ∃ (M : (Matrix (Fin m) (Fin m) ℝ)ˣ) (T : (Matrix (Fin n) (Fin n) ℝ)ˣ) (c : Fin m → ℝ),
    (∀ i : Fin m, P'.A i = T.1ᵀ * (∑ j : Fin m, M.1 i j • P.A j) * T.1) ∧
      P'.B = T.1ᵀ * (P.B + ∑ j : Fin m, c j • P.A j) * T.1

/-- A reformulated problem `P'` carries a nontrivial regular facial reduction prefix/subsequence
if some `k` of its constraint matrices `A'_{idx 0}, ..., A'_{idx (k-1)}` form a regular facial
reduction sequence with at least one positive identity block (`∑ i, r i > 0`). -/
def RealSDP.HasNontrivialRegularFacialReduction {m n : ℕ} (P' : RealSDP m n) : Prop :=
  ∃ (k : ℕ) (r : Fin k → ℕ) (idx : Fin k → Fin m),
    IsRegularFacialReductionSeq r (fun i => P'.A (idx i)) ∧ 0 < ∑ i : Fin k, r i

/-- Rational scalar bit-size `⌈log₂(|p| + 1)⌉ + ⌈log₂(q + 1)⌉ + 1` for `p / q ∈ ℚ` in reduced form
(Schrijver §2.1; Pataki–Touzov 2024, §1.1). -/
def ratBitSize (q : ℚ) : ℕ :=
  Nat.clog 2 (q.num.natAbs + 1) + Nat.clog 2 (q.den + 1) + 1

/-- Rational vector bit-size `m + ∑ i, size(q_i)` (Pataki–Touzov 2024, §1.1). -/
def vecBitSize {m : ℕ} (q : Fin m → ℚ) : ℕ :=
  m + ∑ i : Fin m, ratBitSize (q i)

lemma RealSDP.CongruenceReformulation.toReformulation {m n : ℕ} {P P' : RealSDP m n}
    (h : P.CongruenceReformulation P') : P.Reformulation P' := by
  rcases h with ⟨T, hA, hB⟩
  refine ⟨1, T, fun i => ?_, hB⟩
  have hsum : (∑ j : Fin m, (1 : Matrix (Fin m) (Fin m) ℝ) i j • P.A j) = P.A i := by
    simp [Matrix.one_apply]
  rw [Units.val_one, hsum, hA i]

lemma RealSDP.Reformulation.toAffineReformulation {m n : ℕ} {P P' : RealSDP m n}
    (h : P.Reformulation P') : P.AffineReformulation P' := by
  rcases h with ⟨M, T, hA, hB⟩
  refine ⟨M, T, 0, hA, ?_⟩
  simpa using hB

lemma RealSDP.StrictlyFeasible.feasible {m n : ℕ} {P : RealSDP m n} {x : Fin m → ℝ}
    (hx : P.StrictlyFeasible x) : P.Feasible x :=
  hx.posSemidef

lemma IntSDP.StrictlyIntFeasible.strictlyRatFeasible {m n : ℕ} {P : IntSDP m n} {z : Fin m → ℤ}
    (hz : P.StrictlyIntFeasible z) : P.StrictlyRatFeasible (fun i => (z i : ℚ)) := by
  simpa [IntSDP.StrictlyRatFeasible, IntSDP.StrictlyIntFeasible] using hz

lemma ratBitSize_ge_two (q : ℚ) : 2 ≤ ratBitSize q := by
  unfold ratBitSize
  have hden : 2 ≤ q.den + 1 := Nat.succ_le_succ q.pos
  have hclog : 0 < Nat.clog 2 (q.den + 1) := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    omega
  omega

lemma ratBitSize_ge_of_two_pow_le {q : ℚ} {N : ℕ} (hq : (2 : ℝ) ^ N ≤ (q : ℝ)) :
    N + 3 ≤ ratBitSize q := by
  unfold ratBitSize
  have hq_rat : (2 : ℚ) ^ N ≤ q := by exact_mod_cast hq
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hmul : (2 : ℚ) ^ N * (q.den : ℚ) ≤ (q.num : ℚ) := by
    have h := mul_le_mul_of_nonneg_right hq_rat hden_pos.le
    rwa [Rat.mul_den_eq_num] at h
  have hint : (2 : ℤ) ^ N * (q.den : ℤ) ≤ q.num := by exact_mod_cast hmul
  have hden1 : (1 : ℤ) ≤ (q.den : ℤ) := Int.ofNat_le.mpr q.pos
  have h2pos : (0 : ℤ) ≤ (2 : ℤ) ^ N := by positivity
  have hnum : (2 : ℤ) ^ N ≤ q.num := by
    calc
      (2 : ℤ) ^ N = (2 : ℤ) ^ N * 1 := (mul_one _).symm
      _ ≤ (2 : ℤ) ^ N * (q.den : ℤ) := mul_le_mul_of_nonneg_left hden1 h2pos
      _ ≤ q.num := hint
  have hnat : 2 ^ N ≤ q.num.natAbs := by
    have hnonneg : 0 ≤ q.num := le_trans h2pos hnum
    have habs : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnonneg
    have : ((2 ^ N : ℕ) : ℤ) ≤ (q.num.natAbs : ℤ) := by
      simpa [habs] using hnum
    exact Int.ofNat_le.mp this
  have hclog_num : N < Nat.clog 2 (q.num.natAbs + 1) := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    omega
  have hclog_den : 0 < Nat.clog 2 (q.den + 1) := by
    rw [Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    have : 2 ≤ q.den + 1 := Nat.succ_le_succ q.pos
    omega
  omega

lemma vecBitSize_ge_of_coord_two_pow_le {m : ℕ} {q : Fin m → ℚ} {i₀ : Fin m} {N : ℕ}
    (hq : (2 : ℝ) ^ N ≤ (q i₀ : ℝ)) :
    N + 3 * m + 1 ≤ vecBitSize q := by
  classical
  unfold vecBitSize
  have hi₀ : N + 3 ≤ ratBitSize (q i₀) := ratBitSize_ge_of_two_pow_le hq
  have hrest : ∑ i ∈ Finset.univ.erase i₀, 2 ≤ ∑ i ∈ Finset.univ.erase i₀, ratBitSize (q i) :=
    Finset.sum_le_sum fun i _ => ratBitSize_ge_two (q i)
  have hsum :
      ∑ i : Fin m, ratBitSize (q i) =
        ratBitSize (q i₀) + ∑ i ∈ Finset.univ.erase i₀, ratBitSize (q i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hcard : (Finset.univ.erase i₀).card = m - 1 := by
    simp [Finset.card_erase_of_mem]
  have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i₀.2)
  have hconst : ∑ i ∈ Finset.univ.erase i₀, 2 = 2 * (m - 1) := by
    simp [hcard, Nat.mul_comm]
  omega

end TruthMines.ExactSdpFeasibility
