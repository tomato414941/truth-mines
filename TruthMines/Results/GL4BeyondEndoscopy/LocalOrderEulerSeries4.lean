-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderEulerNumerator4
public import TruthMines.Core.Analysis.FiniteProductSeries

/-! # Euler-series identity for the conductor polynomial

The actual tuple series is absolutely convergent on the unit disk.
Multiplying by the maximal-order Euler denominator gives precisely
the polynomial constructed using the finite conductor truncation. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial Set
open scoped Classical Polynomial BigOperators Topology
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Results.GL4BeyondEndoscopy

section Local

variable (P : ℤ[X]) [Fact (Irreducible (P.map (algebraMap ℤ ℚ)))]
variable [NumberField (monogenicRationalAlgebra4 P)] (v : FinPlace ℚ)

local notation "E₀" => monogenicRationalAlgebra4 P
local notation "W" => Place.Above (algebraMap ℚ E₀) (Place.fin v)
local notation "T" => LocalTruncatedTuple4 P v
local notation "f" => localProductInertiaDegree4 P v
local notation "c" => localOrderTailCutoff4 P v
local notation "l" => normalizedLocalOrderColength4 P v

local instance localSeriesNormalizedLatticeFintype4 (hP : P.Monic) :
    Fintype (NormalizedLocalOrderLattice4 P v hP) := by
  let : Finite (NormalizedLocalOrderLattice4 P v hP) := normalizedLocalOrderLattice4_finite P v hP
  exact Fintype.ofFinite _

/-- The actual maximal-order Euler denominator, evaluated at the local
variable. -/
def localOrderEulerDenominator4 (z : ℂ) : ℂ := ∏ w : W, (1-z^(f w))

def localOrderShiftedSeriesTerm4 (hP : P.Monic) (M : NormalizedLocalOrderLattice4 P v hP)
    (z : ℂ) (k : W → ℕ) : ℂ :=
  if localValuationValid4 P v hP M k then z^(l hP M + ∑ w : W, f w*k w) else 0

def localTruncatedFiberSeries4 (hP : P.Monic) (t : T hP) (z : ℂ) (k : W → ℕ) : ℂ :=
  ∏ w : W, localTailCoordinateSeries4 (c hP w) (t w).val (f w) z (k w)

theorem localTruncatedFiberSeries4_summable (hP : P.Monic) (t : T hP)
    (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (localTruncatedFiberSeries4 P v hP t z) := by
  exact (TruthMines.Core.Analysis.hasSum_finitePi W
    (fun w k => localTailCoordinateSeries4 (c hP w) (t w).val (f w) z k)
    (fun w => localTailCoordinateSeries4_summable _ _ _ (localProductInertiaDegree4_pos P v w) z hz)).1.summable

theorem localTruncatedFiberSeries4_tsum_mul (hP : P.Monic) (t : T hP)
    (z : ℂ) (hz : ‖z‖ < 1) :
    localOrderEulerDenominator4 P v z * (∑' k, localTruncatedFiberSeries4 P v hP t z k) =
      z^(∑ w : W, f w*(t w).val) *
        ∏ w : W, (localTruncatedTailFactor4 P v hP w (t w)).eval z := by
  have hs := (TruthMines.Core.Analysis.hasSum_finitePi W
    (fun w k => localTailCoordinateSeries4 (c hP w) (t w).val (f w) z k)
    (fun w => localTailCoordinateSeries4_summable _ _ _ (localProductInertiaDegree4_pos P v w) z hz)).1
  unfold localOrderEulerDenominator4 localTruncatedFiberSeries4
  rw [hs.tsum_eq,←Finset.prod_mul_distrib,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro w _
  rw [localTailCoordinateSeries4_tsum_mul _ _ _ (Nat.le_of_lt_succ (t w).isLt)
    (localProductInertiaDegree4_pos P v w) z hz]
  congr 1
  unfold localTruncatedTailFactor4
  split_ifs <;> simp

theorem localTruncatedFiberSeries4_zero_of_ne (hP : P.Monic)
    (t : T hP) (z : ℂ) (k : W → ℕ)
    (ht : t ≠ truncateLocalTuple4 P v hP k) :
    localTruncatedFiberSeries4 P v hP t z k = 0 := by
  have hex : ∃ w : W, min (k w) (c hP w) ≠ (t w).val := by
    by_contra! h
    apply ht
    funext w
    apply Fin.ext
    exact (h w).symm
  obtain ⟨w,hw⟩ := hex
  unfold localTruncatedFiberSeries4
  apply Finset.prod_eq_zero (Finset.mem_univ w)
  simp [localTailCoordinateSeries4,hw]

theorem localTruncatedFiberSeries4_self (hP : P.Monic) (z : ℂ) (k : W → ℕ) :
    localTruncatedFiberSeries4 P v hP (truncateLocalTuple4 P v hP k) z k =
      z^(∑ w : W, f w*k w) := by
  unfold localTruncatedFiberSeries4 localTailCoordinateSeries4 truncateLocalTuple4
  simp only [ite_true]
  exact Finset.prod_pow_eq_pow_sum _ _ _

/-- Decompose the genuine stable-ideal valuation series into the
finitely many rectangular conductor fibers. -/
theorem localOrderShiftedSeriesTerm4_eq_sum (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (z : ℂ) (k : W → ℕ) :
    localOrderShiftedSeriesTerm4 P v hP M z k =
      ∑ t : T hP,
        if localValuationValid4 P v hP M (fun w => (t w).val) then
          z^(l hP M)*localTruncatedFiberSeries4 P v hP t z k else 0 := by
  rw [Finset.sum_eq_single (truncateLocalTuple4 P v hP k)]
  · unfold localOrderShiftedSeriesTerm4
    rw [localTruncatedFiberSeries4_self]
    have hvalid := localOrderTailCutoff4_valid P v hP M k
    change localValuationValid4 P v hP M k ↔
      localValuationValid4 P v hP M (fun w => (truncateLocalTuple4 P v hP k w).val) at hvalid
    rw [←hvalid]
    split_ifs
    · rw [pow_add]
    · rfl
  · intro t _ ht
    rw [localTruncatedFiberSeries4_zero_of_ne P v hP t z k ht]
    simp
  · exact fun h => False.elim (h (Finset.mem_univ _))

/-- For each normalized lattice class the entire genuine valuation
series is summable, and its numerator after multiplication by the
maximal-order denominator is the finite conductor polynomial row. -/
theorem localOrderShiftedSeries4_row (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (localOrderShiftedSeriesTerm4 P v hP M z) ∧
      localOrderEulerDenominator4 P v z *
          (∑' k, localOrderShiftedSeriesTerm4 P v hP M z k) =
        ∑ t : T hP,
          Polynomial.eval z
            (if localValuationValid4 P v hP M (fun w => (t w).val) then
              X^(localTruncatedTupleWeight4 P v hP M t) *
                ∏ w : W, localTruncatedTailFactor4 P v hP w (t w)
            else 0) := by
  let g (t : T hP) (k : W → ℕ) :=
    if localValuationValid4 P v hP M (fun w => (t w).val) then
      z^(l hP M)*localTruncatedFiberSeries4 P v hP t z k else 0
  have hg (t : T hP) : Summable (g t) := by
    unfold g
    split_ifs
    · exact (localTruncatedFiberSeries4_summable P v hP t z hz).mul_left _
    · exact summable_zero
  have hseq : localOrderShiftedSeriesTerm4 P v hP M z =
      fun k => ∑ t : T hP, g t k := funext (localOrderShiftedSeriesTerm4_eq_sum P v hP M z)
  rw [hseq]
  refine ⟨summable_finsetSum _ (fun t _ => hg t),?_⟩
  rw [Summable.tsum_finsetSum (fun t _ => hg t),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  dsimp only [g]
  split_ifs
  · rw [tsum_mul_left,←mul_assoc,mul_comm (localOrderEulerDenominator4 P v z),mul_assoc,
      localTruncatedFiberSeries4_tsum_mul P v hP t z hz,←mul_assoc,←pow_add]
    simp [localTruncatedTupleWeight4,Polynomial.eval_mul,Polynomial.eval_prod]
  · simp

end Local

end TruthMines.Results.GL4BeyondEndoscopy
