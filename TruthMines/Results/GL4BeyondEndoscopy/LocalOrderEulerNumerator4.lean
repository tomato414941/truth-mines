-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.LocalOrderIdealIndex4
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # The local polynomial numerator from the actual conductor

The polynomial is obtained from the finite genuine normalized lattices
and the finitely many conductor-truncated valuation tuples. The special
value at one records all the actual normalized lattices. -/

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

local instance normalizedLocalOrderLattice4_fintype (hP : P.Monic) :
    Fintype (NormalizedLocalOrderLattice4 P v hP) := by
  let : Finite (NormalizedLocalOrderLattice4 P v hP) := normalizedLocalOrderLattice4_finite P v hP
  exact Fintype.ofFinite _

def localOrderTailCutoff4 (hP : P.Monic) : W → ℕ :=
  Classical.choose (localValuationValid4_finiteTail P v hP)

theorem localOrderTailCutoff4_valid (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ) :
    localValuationValid4 P v hP M k ↔
      localValuationValid4 P v hP M (fun w => min (k w) (localOrderTailCutoff4 P v hP w)) :=
  (Classical.choose_spec (localValuationValid4_finiteTail P v hP)).1 M k

theorem localOrderTailCutoff4_all_valid (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (k : W → ℕ)
    (hk : ∀ w, localOrderTailCutoff4 P v hP w ≤ k w) :
    localValuationValid4 P v hP M k :=
  (Classical.choose_spec (localValuationValid4_finiteTail P v hP)).2 M k hk

abbrev LocalTruncatedTuple4 (hP : P.Monic) :=
  (w : W) → Fin (localOrderTailCutoff4 P v hP w+1)

def truncateLocalTuple4 (hP : P.Monic) (k : W → ℕ) : LocalTruncatedTuple4 P v hP :=
  fun w => ⟨min (k w) (localOrderTailCutoff4 P v hP w),
    Nat.lt_succ_of_le (min_le_right _ _)⟩

def localTruncatedTupleTop4 (hP : P.Monic) : LocalTruncatedTuple4 P v hP :=
  fun w => ⟨localOrderTailCutoff4 P v hP w,Nat.lt_succ_self _⟩

def localTruncatedTailFactor4 (hP : P.Monic) (w : W)
    (a : Fin (localOrderTailCutoff4 P v hP w+1)) : ℂ[X] :=
  if a.val < localOrderTailCutoff4 P v hP w then
    1-X^(localProductInertiaDegree4 P v w)
  else 1

def localTruncatedTupleWeight4 (hP : P.Monic)
    (M : NormalizedLocalOrderLattice4 P v hP) (t : LocalTruncatedTuple4 P v hP) : ℕ :=
  normalizedLocalOrderColength4 P v hP M +
    ∑ w : W, localProductInertiaDegree4 P v w*(t w).val

/-- The shifted polynomial numerator, with no division by a monomial
during its definition. -/
def localOrderShiftedEulerNumerator4 (hP : P.Monic) : ℂ[X] :=
  ∑ M : NormalizedLocalOrderLattice4 P v hP,
    ∑ t : LocalTruncatedTuple4 P v hP,
      if localValuationValid4 P v hP M (fun w => (t w).val) then
        X^(localTruncatedTupleWeight4 P v hP M t) *
          ∏ w : W, localTruncatedTailFactor4 P v hP w (t w)
      else 0

/-- The actual local ideal-zeta numerator: the finite index shift is
removed using the proved colength of the order. -/
def localOrderEulerNumerator4 (hP : P.Monic) : ℂ[X] :=
  ∑ M : NormalizedLocalOrderLattice4 P v hP,
    ∑ t : LocalTruncatedTuple4 P v hP,
      if localValuationValid4 P v hP M (fun w => (t w).val) then
        X^(localTruncatedTupleWeight4 P v hP M t - monogenicLocalOrderColength4 P v hP) *
          ∏ w : W, localTruncatedTailFactor4 P v hP w (t w)
      else 0

theorem localOrderShiftedEulerNumerator4_eq (hP : P.Monic) :
    localOrderShiftedEulerNumerator4 P v hP =
      X^(monogenicLocalOrderColength4 P v hP)*localOrderEulerNumerator4 P v hP := by
  unfold localOrderShiftedEulerNumerator4 localOrderEulerNumerator4
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro M _
  apply Finset.sum_congr rfl
  intro t _
  split_ifs with ht
  · have hle := (localOrderIdealValuation_card4 P v hP M (fun w => (t w).val) ht).1
    change monogenicLocalOrderColength4 P v hP ≤
      localTruncatedTupleWeight4 P v hP M t at hle
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le hle]
  · rw [mul_zero]

/-- The local numerator at one counts the entire normalized lattice
family, because all lower truncated valuations vanish and the top
conductor tail is actually admissible. -/
theorem localOrderEulerNumerator4_eval_one (hP : P.Monic) :
    (localOrderEulerNumerator4 P v hP).eval 1 =
      Nat.card (NormalizedLocalOrderLattice4 P v hP) := by
  let top := localTruncatedTupleTop4 P v hP
  have ht (M : NormalizedLocalOrderLattice4 P v hP) :
      localValuationValid4 P v hP M (fun w => (top w).val) :=
    localOrderTailCutoff4_all_valid P v hP M _ (fun _ => le_rfl)
  unfold localOrderEulerNumerator4
  simp only [Polynomial.eval_finset_sum]
  have hs (M : NormalizedLocalOrderLattice4 P v hP) :
      (∑ t : LocalTruncatedTuple4 P v hP,
        Polynomial.eval 1
          (if localValuationValid4 P v hP M (fun w => (t w).val) then
            X^(localTruncatedTupleWeight4 P v hP M t - monogenicLocalOrderColength4 P v hP) *
              ∏ w : W, localTruncatedTailFactor4 P v hP w (t w)
           else 0)) = 1 := by
    rw [Finset.sum_eq_single top]
    · rw [if_pos (ht M),Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,one_pow,
          one_mul,Polynomial.eval_prod]
      apply Finset.prod_eq_one
      intro w _
      simp [localTruncatedTailFactor4,top,localTruncatedTupleTop4]
    · intro t _ hne
      have hex : ∃ w : W, (t w).val < localOrderTailCutoff4 P v hP w := by
        by_contra! h
        apply hne
        funext w
        apply Fin.ext
        exact Nat.le_antisymm (Nat.le_of_lt_succ (t w).isLt) (h w)
      obtain ⟨w,hw⟩ := hex
      split_ifs
      · rw [Polynomial.eval_mul,Polynomial.eval_prod]
        have hz : Polynomial.eval 1 (localTruncatedTailFactor4 P v hP w (t w)) = 0 := by
          simp [localTruncatedTailFactor4,hw]
        rw [Finset.prod_eq_zero (Finset.mem_univ w) hz,mul_zero]
      · exact Polynomial.eval_zero
    · exact fun h => False.elim (h (Finset.mem_univ _))
  simp_rw [hs]
  rw [Finset.sum_const,Finset.card_univ,nsmul_one,Nat.card_eq_fintype_card]

end Local

section Coordinate

/-- The geometric series restricted to one conductor-truncation fiber.
This is the exact single-coordinate factor in the Euler numerator. -/
def localTailCoordinateSeries4 (c a e : ℕ) (t : ℂ) (k : ℕ) : ℂ :=
  if min k c = a then t^(e*k) else 0

theorem localTailCoordinateSeries4_summable (c a e : ℕ) (he : 0 < e)
    (t : ℂ) (ht : ‖t‖ < 1) :
    Summable (fun k => ‖localTailCoordinateSeries4 c a e t k‖) := by
  let u := t^e
  have hu : ‖u‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht he.ne'
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) ?_
    (summable_geometric_of_lt_one (norm_nonneg u) hu)
  intro k
  unfold localTailCoordinateSeries4
  split_ifs
  · rw [pow_mul,←norm_pow]
  · rw [norm_zero]
    positivity

theorem localTailCoordinateSeries4_tsum_mul (c a e : ℕ) (ha : a ≤ c) (he : 0 < e)
    (t : ℂ) (ht : ‖t‖ < 1) :
    (1-t^e)*(∑' k, localTailCoordinateSeries4 c a e t k) =
      t^(e*a)*(if a<c then 1-t^e else 1) := by
  let u := t^e
  have hu : ‖u‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) ht he.ne'
  have hu1 : 1-u ≠ 0 := by
    intro h
    have heq : u=1 := (sub_eq_zero.mp h).symm
    rw [heq,norm_one] at hu
    exact (lt_irrefl (1 : ℝ)) hu
  by_cases h : a<c
  · have hs : (∑' k, localTailCoordinateSeries4 c a e t k) = t^(e*a) := by
      rw [tsum_eq_single a]
      · simp [localTailCoordinateSeries4,min_eq_left ha]
      · intro k hk
        apply if_neg
        intro hh
        by_cases hkc : k≤c
        · exact hk ((min_eq_left hkc).symm.trans hh)
        · have heq := (min_eq_right (le_of_not_ge hkc)).symm.trans hh
          omega
    rw [hs,if_pos h,mul_comm]
  · have hca : a=c := Nat.le_antisymm ha (le_of_not_gt h)
    subst a
    rw [if_neg (lt_irrefl c)]
    let f := localTailCoordinateSeries4 c c e t
    have hsum : Summable f := (localTailCoordinateSeries4_summable c c e he t ht).of_norm
    have hs₀ : ∑ k ∈ Finset.range c, f k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkc := Finset.mem_range.mp hk
      simp [f,localTailCoordinateSeries4,min_eq_left hkc.le,hkc.ne]
    have hs₁ (k : ℕ) : f (k+c) = u^c*u^k := by
      simp [f,localTailCoordinateSeries4,min_eq_right (Nat.le_add_left c k),pow_mul,pow_add,mul_comm]
    have hs := hsum.sum_add_tsum_nat_add c
    rw [hs₀,zero_add] at hs
    change (1-u)*(∑' k, f k) = t^(e*c)*1
    rw [←hs]
    simp_rw [hs₁]
    rw [tsum_mul_left,(hasSum_geometric_of_norm_lt_one hu).tsum_eq,pow_mul,mul_one]
    rw [←mul_assoc,mul_comm (1-u),mul_assoc,mul_inv_cancel₀ hu1,mul_one]

end Coordinate

end TruthMines.Results.GL4BeyondEndoscopy
