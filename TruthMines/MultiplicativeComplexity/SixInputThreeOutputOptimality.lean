import TruthMines.MultiplicativeComplexity.FiveGateOptimality
import TruthMines.MultiplicativeComplexity.FourOutputSeparation

set_option autoImplicit false

/-!
# Optimality of quadratic circuits for three-output maps on up to six inputs

We prove in Lean 4 that every quadratic map `f : (Fin 6 → F) → Fin 3 → F` has a quadratic circuit
with at most six AND gates (`qmcLe_six_of_three_quad_outputs`). Combining this universal six-gate
quadratic upper bound with the arbitrary-input five-gate optimality theorem `qmcLe_of_mcLe_le_five`
from `FiveGateOptimality` and input padding/restriction (`Fin n` to `Fin 6`) establishes:

* `noSeparationWithThreeOutputsOnSixInputs : ∀ f : (Fin 6 → F) → Fin 3 → F, ¬ Separates f`
* `noSeparationWithThreeOutputsUpToSixInputs : ∀ n ≤ 6, ∀ f : (Fin n → F) → Fin 3 → F, ¬ Separates f`

Prior work in `my-name-is-yu/math` (`research/mul5/triple-transfer`) and `xennygrimmato/math`
(`research/mm/quadratic-question.md`) checked the six-input three-output bound via external C++ and
Python searches. Here we give a complete, kernel-checked Lean 4 proof via Fano-plane (`PG(2, 2)`)
Pfaffian dichotomy in `Λ²(𝔽₂⁶) ≅ 𝔽₂¹⁵`, factored Dickson pivot normalization over thirty-three
elementary transformations, and symplectic stabilizer reduction to the two canonical planes
`⟨16897, 692⟩` and `⟨513, 1040⟩`.
-/

namespace TruthMines.MultiplicativeComplexity

open SixVsSeven hiding F
open Finset

/-! ### Kernel-friendly strict evaluation and binary-split range checker -/

private def withNatVal {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] private theorem withNatVal_eq {α : Type} (n : Nat) (k : Nat → α) :
    withNatVal n k = k n := by
  cases n <;> rfl

private def bsearchStep (getter : Nat → Nat) (total step m idx : Nat) : Nat :=
  withNatVal (idx + step) fun cand =>
    if cand < total && getter cand ≤ m then cand else idx

def allRange (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | 1, p => p lo
  | n + 2, p =>
      let mid := (n + 2) / 2
      allRange lo mid p && allRange (lo + mid) (n + 2 - mid) p
termination_by len => len
decreasing_by all_goals omega

theorem allRange_ok (p : Nat → Bool) :
    ∀ (len lo : Nat), allRange lo len p = true → ∀ x, lo ≤ x → x < lo + len → p x = true
  | 0, _, _, _, hlo, hhi => by omega
  | 1, lo, h, x, hlo, hhi => by
      have hx : x = lo := by omega
      subst hx
      simpa [allRange] using h
  | n + 2, lo, h, x, hlo, hhi => by
      unfold allRange at h
      dsimp only at h
      rw [Bool.and_eq_true] at h
      let mid := (n + 2) / 2
      by_cases hx : x < lo + mid
      · exact allRange_ok p mid lo h.1 x hlo hx
      · exact allRange_ok p (n + 2 - mid) (lo + mid) h.2 x (by omega) (by omega)
termination_by len => len
decreasing_by all_goals omega

/-! ### Fifteen-bit exterior masks and wedge-cover algebra -/

private theorem bit_mul_and (a b : Bool) :
    (if a then (1 : F) else 0) * (if b then 1 else 0) = if (a && b) then 1 else 0 := by
  revert a b; decide

private theorem bit_add_xor (a b : Bool) :
    (if a then (1 : F) else 0) + (if b then 1 else 0) = if xor a b then 1 else 0 := by
  revert a b; decide

private theorem testBit_false_of_lt_pow {x n i : Nat} (hx : x < 2 ^ n) (hi : n ≤ i) :
    x.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hi))

theorem vecFromMask_xor (mA mB : Nat) :
    vecFromMask (mA ^^^ mB) = vecFromMask mA + vecFromMask mB := by
  funext p
  simp only [vecFromMask, Pi.add_apply, Nat.testBit_xor]
  cases mA.testBit p.val <;> cases mB.testBit p.val <;> decide

/-- Pack a fifteen-coordinate `𝔽₂` vector into a fifteen-bit natural number `< 32768`. -/
def maskFromVec (v : Fin 15 → F) : Nat :=
  (if v 0 = 1 then 1 else 0) |||
  (if v 1 = 1 then 2 else 0) |||
  (if v 2 = 1 then 4 else 0) |||
  (if v 3 = 1 then 8 else 0) |||
  (if v 4 = 1 then 16 else 0) |||
  (if v 5 = 1 then 32 else 0) |||
  (if v 6 = 1 then 64 else 0) |||
  (if v 7 = 1 then 128 else 0) |||
  (if v 8 = 1 then 256 else 0) |||
  (if v 9 = 1 then 512 else 0) |||
  (if v 10 = 1 then 1024 else 0) |||
  (if v 11 = 1 then 2048 else 0) |||
  (if v 12 = 1 then 4096 else 0) |||
  (if v 13 = 1 then 8192 else 0) |||
  (if v 14 = 1 then 16384 else 0)

private theorem testBit_ite_single (cond : Prop) [Decidable cond] (bit k : Nat) :
    (if cond then (1 <<< bit) else 0).testBit k = (decide cond && (bit == k)) := by
  have hpow : (1 <<< bit) = 2 ^ bit := by simp [Nat.shiftLeft_eq]
  by_cases hc : cond <;> simp [hc, hpow, Nat.testBit_two_pow]

private theorem ite_lt_pow_fifteen (cond : Prop) [Decidable cond] {c : Nat} (hc : c < 2 ^ 15) :
    (if cond then c else 0) < 2 ^ 15 := by
  split <;> omega

theorem maskFromVec_lt (v : Fin 15 → F) : maskFromVec v < 32768 := by
  change maskFromVec v < 2 ^ 15
  unfold maskFromVec
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (ite_lt_pow_fifteen _ (by omega)) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))

theorem vecFromMask_maskFromVec (v : Fin 15 → F) : vecFromMask (maskFromVec v) = v := by
  funext p
  fin_cases p <;>
  · dsimp only [vecFromMask, maskFromVec, Fin.val_zero, Fin.isValue]
    rcases f_zero_or_one (v _) with hv | hv <;>
    · simp only [Nat.testBit_or]
      first | simp [hv] | decide

theorem wedgeBitMask_lt (u v : Nat) : wedgeBitMask u v < 32768 := by
  change wedgeBitMask u v < 2 ^ 15
  unfold wedgeBitMask
  refine Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow
      (ite_lt_pow_fifteen _ (by omega)) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))) (ite_lt_pow_fifteen _ (by omega)))
      (ite_lt_pow_fifteen _ (by omega))

theorem xor_lt_pow_fifteen {a b : Nat} (ha : a < 32768) (hb : b < 32768) :
    (a ^^^ b) < 32768 :=
  Nat.xor_lt_two_pow (n := 15) ha hb

/-- A list `S` of fifteen-bit masks is covered by `r` wedges in `Λ²(𝔽₂⁶)`. -/
def HasMaskWedgeCover (r : ℕ) (S : List Nat) : Prop :=
  ∃ (u v : Fin r → Fin 6 → F),
    ∀ m ∈ S, ∃ c : Fin r → F, vecFromMask m = ∑ k : Fin r, c k • wedgeF (u k) (v k)

def InWedgeSpan {r : ℕ} (u v : Fin r → Fin 6 → F) (m : Nat) : Prop :=
  ∃ c : Fin r → F, vecFromMask m = ∑ k : Fin r, c k • wedgeF (u k) (v k)

theorem inWedgeSpan_zero {r : ℕ} (u v : Fin r → Fin 6 → F) : InWedgeSpan u v 0 :=
  ⟨0, by simp [vecFromMask_zero]⟩

theorem inWedgeSpan_xor {r : ℕ} {u v : Fin r → Fin 6 → F} {mA mB : Nat}
    (hA : InWedgeSpan u v mA) (hB : InWedgeSpan u v mB) : InWedgeSpan u v (mA ^^^ mB) := by
  obtain ⟨cA, hcA⟩ := hA
  obtain ⟨cB, hcB⟩ := hB
  refine ⟨cA + cB, ?_⟩
  rw [vecFromMask_xor, hcA, hcB, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Pi.add_apply, add_smul]

theorem hasMaskWedgeCover_zero_singleton : HasMaskWedgeCover 0 [0] := by
  refine ⟨0, 0, fun m hm => ?_⟩
  simp only [List.mem_singleton] at hm
  subst hm
  exact ⟨0, by simp [vecFromMask_zero]⟩

theorem hasMaskWedgeCover_single_wedge {u v : Nat} (hu : u < 64) (hv : v < 64) :
    HasMaskWedgeCover 1 [wedgeBitMask u v] := by
  refine ⟨fun _ => dec ⟨u, hu⟩, fun _ => dec ⟨v, hv⟩, fun m hm => ?_⟩
  simp only [List.mem_singleton] at hm
  subst hm
  refine ⟨fun _ => 1, ?_⟩
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_smul]
  exact (wedgeF_dec_eq_vecFromMask ⟨u, hu⟩ ⟨v, hv⟩).symm

theorem hasMaskWedgeCover_mono {r t : ℕ} {S : List Nat}
    (h : HasMaskWedgeCover r S) (hle : r ≤ t) : HasMaskWedgeCover t S := by
  obtain ⟨u, v, hmem⟩ := h
  let uPad : Fin t → Fin 6 → F := fun k => if hk : k.val < r then u ⟨k.val, hk⟩ else 0
  let vPad : Fin t → Fin 6 → F := fun k => if hk : k.val < r then v ⟨k.val, hk⟩ else 0
  refine ⟨uPad, vPad, fun m hm => ?_⟩
  obtain ⟨c, hc⟩ := hmem m hm
  refine ⟨fun k => if hk : k.val < r then c ⟨k.val, hk⟩ else 0, ?_⟩
  rw [hc]
  symm
  have hsub : (Finset.univ.filter (fun k : Fin t => k.val < r)).sum
      (fun k => (if hk : k.val < r then c ⟨k.val, hk⟩ else 0) • wedgeF (uPad k) (vPad k)) =
      ∑ j : Fin r, c j • wedgeF (u j) (v j) := by
    refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg (fun x : Fin r => x.val) hab))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      (fun k hk => ?_)
    have hkr : k.val < r := (Finset.mem_filter.mp hk).2
    simp [uPad, vPad, hkr]
  rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin t => k.val < r)]
  have hzero : (Finset.univ.filter (fun k : Fin t => ¬ k.val < r)).sum
      (fun k => (if hk : k.val < r then c ⟨k.val, hk⟩ else 0) • wedgeF (uPad k) (vPad k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hnk : ¬ k.val < r := (Finset.mem_filter.mp hk).2
    simp [hnk]
  rw [hzero, add_zero]

theorem hasMaskWedgeCover_append {rA rB : ℕ} {SA SB : List Nat}
    (hA : HasMaskWedgeCover rA SA) (hB : HasMaskWedgeCover rB SB) :
    HasMaskWedgeCover (rA + rB) (SA ++ SB) := by
  obtain ⟨uA, vA, hmA⟩ := hA
  obtain ⟨uB, vB, hmB⟩ := hB
  let u : Fin (rA + rB) → Fin 6 → F := Fin.addCases uA uB
  let v : Fin (rA + rB) → Fin 6 → F := Fin.addCases vA vB
  refine ⟨u, v, fun m hm => ?_⟩
  rcases List.mem_append.mp hm with hInA | hInB
  · obtain ⟨cA, hcA⟩ := hmA m hInA
    refine ⟨Fin.addCases cA (fun _ => 0), ?_⟩
    rw [Fin.sum_univ_add, hcA]
    simp [u, v]
  · obtain ⟨cB, hcB⟩ := hmB m hInB
    refine ⟨Fin.addCases (fun _ => 0) cB, ?_⟩
    rw [Fin.sum_univ_add, hcB]
    simp [u, v]

theorem hasMaskWedgeCover_of_span {r : ℕ} {S T : List Nat}
    (hS : HasMaskWedgeCover r S)
    (hT : ∀ {u v : Fin r → Fin 6 → F}, (∀ x ∈ S, InWedgeSpan u v x) → ∀ y ∈ T, InWedgeSpan u v y) :
    HasMaskWedgeCover r T := by
  obtain ⟨u, v, hm⟩ := hS
  exact ⟨u, v, hT hm⟩

theorem hasMaskWedgeCover_canonical_single (r : Nat)
    (hr : r = 1 ∨ r = 513 ∨ r = 16897) :
    (r = 1 → HasMaskWedgeCover 1 [r]) ∧
    (r = 513 → HasMaskWedgeCover 2 [r]) ∧
    HasMaskWedgeCover 3 [r] := by
  have hOne : HasMaskWedgeCover 1 [1] := by
    have hw : wedgeBitMask 1 2 = 1 := by decide
    rw [← hw]; exact hasMaskWedgeCover_single_wedge (by omega) (by omega)
  have hFive : HasMaskWedgeCover 1 [512] := by
    have hw : wedgeBitMask 4 8 = 512 := by decide
    rw [← hw]; exact hasMaskWedgeCover_single_wedge (by omega) (by omega)
  have hTop : HasMaskWedgeCover 1 [16384] := by
    have hw : wedgeBitMask 16 32 = 16384 := by decide
    rw [← hw]; exact hasMaskWedgeCover_single_wedge (by omega) (by omega)
  have hTwo : HasMaskWedgeCover 2 [513] := by
    have h12 := hasMaskWedgeCover_append hOne hFive
    refine hasMaskWedgeCover_of_span h12 fun h y hy => ?_
    simp only [List.mem_singleton] at hy; subst hy
    have hEq : (1 ^^^ 512) = 513 := by decide
    rw [← hEq]
    exact inWedgeSpan_xor (h 1 (by simp)) (h 512 (by simp))
  have hThree : HasMaskWedgeCover 3 [16897] := by
    have h123 := hasMaskWedgeCover_append hTwo hTop
    refine hasMaskWedgeCover_of_span h123 fun h y hy => ?_
    simp only [List.mem_singleton] at hy; subst hy
    have hEq : (513 ^^^ 16384) = 16897 := by decide
    rw [← hEq]
    exact inWedgeSpan_xor (h 513 (by simp)) (h 16384 (by simp))
  refine ⟨fun h1 => by subst h1; exact hOne, fun h2 => by subst h2; exact hTwo, ?_⟩
  rcases hr with rfl | rfl | rfl
  · exact hasMaskWedgeCover_mono hOne (by omega)
  · exact hasMaskWedgeCover_mono hTwo (by omega)
  · exact hThree

/-! ### Packed six-wedge cover verifier and canonical plane covers -/

def covPairU (cov : Nat) (k : Fin 6) : Fin 64 :=
  ⟨(cov >>> (12 * k.val)) % 64, Nat.mod_lt _ (by omega)⟩

def covPairV (cov : Nat) (k : Fin 6) : Fin 64 :=
  ⟨(cov >>> (12 * k.val + 6)) % 64, Nat.mod_lt _ (by omega)⟩

def expandSixMask (cov cm : Nat) : Nat :=
  (if cm.testBit 0 then wedgeBitMask (covPairU cov 0).val (covPairV cov 0).val else 0) ^^^
  (if cm.testBit 1 then wedgeBitMask (covPairU cov 1).val (covPairV cov 1).val else 0) ^^^
  (if cm.testBit 2 then wedgeBitMask (covPairU cov 2).val (covPairV cov 2).val else 0) ^^^
  (if cm.testBit 3 then wedgeBitMask (covPairU cov 3).val (covPairV cov 3).val else 0) ^^^
  (if cm.testBit 4 then wedgeBitMask (covPairU cov 4).val (covPairV cov 4).val else 0) ^^^
  (if cm.testBit 5 then wedgeBitMask (covPairU cov 5).val (covPairV cov 5).val else 0)

def checkSixWedgeCover (cov mA mB mC : Nat) : Bool :=
  (expandSixMask cov ((cov >>> 72) % 64) == mA) &&
  (expandSixMask cov ((cov >>> 78) % 64) == mB) &&
  (expandSixMask cov ((cov >>> 84) % 64) == mC)

private theorem vecFromMask_ite_wedge (b : Bool) (u v : Fin 64) :
    vecFromMask (if b then wedgeBitMask u.val v.val else 0) =
      (if b then (1 : F) else 0) • wedgeF (dec u) (dec v) := by
  cases b
  · simp [vecFromMask_zero]
  · simp [wedgeF_dec_eq_vecFromMask]

private theorem inWedgeSpan_expandSixMask (cov cm : Nat) :
    InWedgeSpan (fun k => dec (covPairU cov k)) (fun k => dec (covPairV cov k))
      (expandSixMask cov cm) := by
  refine ⟨fun k => if cm.testBit k.val then 1 else 0, ?_⟩
  unfold expandSixMask
  iterate 5 rw [vecFromMask_xor]
  iterate 6 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero, add_zero]
  simp only [Fin.val_zero, Fin.val_succ, Fin.isValue, vecFromMask_ite_wedge]
  abel

theorem hasMaskWedgeCover_of_checkSixWedgeCover {cov mA mB mC : Nat}
    (h : checkSixWedgeCover cov mA mB mC = true) :
    HasMaskWedgeCover 6 [mA, mB, mC] := by
  simp only [checkSixWedgeCover, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨hA, hB⟩, hC⟩
  refine ⟨fun k => dec (covPairU cov k), fun k => dec (covPairV cov k), fun m hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · rw [← hA]; exact inWedgeSpan_expandSixMask cov _
  · rw [← hB]; exact inWedgeSpan_expandSixMask cov _
  · rw [← hC]; exact inWedgeSpan_expandSixMask cov _

private def canonFiveU : Fin 5 → Fin 64 := ![1, 4, 16, 1, 2]
private def canonFiveV : Fin 5 → Fin 64 := ![2, 8, 32, 40, 20]

/-- The canonical all-rank-six plane `⟨16897, 692⟩` is covered by five wedges. -/
theorem hasMaskWedgeCover_five_canonPlaneSix : HasMaskWedgeCover 5 [16897, 692] := by
  refine ⟨fun k => dec (canonFiveU k), fun k => dec (canonFiveV k), fun m hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · refine ⟨![1, 1, 1, 0, 0], ?_⟩
    funext p; revert p; decide +kernel
  · refine ⟨![0, 1, 0, 1, 1], ?_⟩
    funext p; revert p; decide +kernel

private def canonFourU : Fin 4 → Fin 64 := ![1, 4, 1, 4]
private def canonFourV : Fin 4 → Fin 64 := ![2, 8, 32, 16]

/-- The canonical four-wedge all-rank-four plane `⟨513, 1040⟩` is covered by four wedges. -/
theorem hasMaskWedgeCover_four_canonPlaneFour : HasMaskWedgeCover 4 [513, 1040] := by
  refine ⟨fun k => dec (canonFourU k), fun k => dec (canonFourV k), fun m hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · refine ⟨![1, 1, 0, 0], ?_⟩
    funext p; revert p; decide +kernel
  · refine ⟨![0, 0, 1, 1], ?_⟩
    funext p; revert p; decide +kernel

/-! ### Six-by-six binary matrices and exterior mask pullback -/

def vecSix (n : Nat) (i : Fin 6) : F :=
  if n.testBit i.val then 1 else 0

theorem vecSix_eq_dec {n : Nat} (hn : n < 64) : vecSix n = dec ⟨n, hn⟩ := rfl

def matId : Nat := 0x810204081

def matRow (A i : Nat) : Nat :=
  (A >>> (6 * i)) % 64

theorem matRow_lt (A i : Nat) : matRow A i < 64 :=
  Nat.mod_lt _ (by omega)

def rowMul (A B i : Nat) : Nat :=
  withNatVal (matRow A i) fun r =>
    (if r.testBit 0 then matRow B 0 else 0) ^^^
    (if r.testBit 1 then matRow B 1 else 0) ^^^
    (if r.testBit 2 then matRow B 2 else 0) ^^^
    (if r.testBit 3 then matRow B 3 else 0) ^^^
    (if r.testBit 4 then matRow B 4 else 0) ^^^
    (if r.testBit 5 then matRow B 5 else 0)

def matMul (A B : Nat) : Nat :=
  rowMul A B 0 |||
  (rowMul A B 1 <<< 6) |||
  (rowMul A B 2 <<< 12) |||
  (rowMul A B 3 <<< 18) |||
  (rowMul A B 4 <<< 24) |||
  (rowMul A B 5 <<< 30)

def sympInvEntry (A i j : Nat) : Nat :=
  if A.testBit (6 * (j ^^^ 1) + (i ^^^ 1)) then (1 <<< (6 * i + j)) else 0

def sympInvRow (A i : Nat) : Nat :=
  sympInvEntry A i 0 ||| sympInvEntry A i 1 ||| sympInvEntry A i 2 |||
  sympInvEntry A i 3 ||| sympInvEntry A i 4 ||| sympInvEntry A i 5

def sympInv (A : Nat) : Nat :=
  sympInvRow A 0 ||| sympInvRow A 1 ||| sympInvRow A 2 |||
  sympInvRow A 3 ||| sympInvRow A 4 ||| sympInvRow A 5

def applyMat (A : Nat) (x : Fin 6 → F) : Fin 6 → F :=
  fun i => lin6 (vecSix (matRow A i.val)) x

def trMatVec (A : Nat) (u : Fin 6 → F) : Fin 6 → F :=
  fun j => ∑ i : Fin 6, u i * vecSix (matRow A i.val) j

theorem applyMat_zero (A : Nat) : applyMat A 0 = 0 := by
  funext i; simp [applyMat, lin6]

theorem applyMat_add (A : Nat) (x y : Fin 6 → F) :
    applyMat A (x + y) = applyMat A x + applyMat A y := by
  funext i; exact lin6_add _ x y

private theorem vecSix_matRow_matId (i : Fin 6) :
    vecSix (matRow matId i.val) = Pi.single i 1 := by
  funext j; revert i j; decide

theorem applyMat_matId (x : Fin 6 → F) : applyMat matId x = x := by
  funext i
  simp [applyMat, lin6, vecSix_matRow_matId, Pi.single_apply]

theorem linForm_applyMat (A : Nat) (u x : Fin 6 → F) :
    lin6 u (applyMat A x) = lin6 (trMatVec A u) x := by
  simp only [lin6, applyMat, trMatVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem xor_lt_sixty_four {a b : Nat} (ha : a < 64) (hb : b < 64) : (a ^^^ b) < 64 :=
  Nat.xor_lt_two_pow (n := 6) ha hb

private theorem rowMul_lt (A B i : Nat) : rowMul A B i < 64 := by
  unfold rowMul
  rw [withNatVal_eq]
  have hlt : ∀ k, (if (matRow A i).testBit k then matRow B k else 0) < 64 := by
    intro k; split
    · exact matRow_lt B k
    · omega
  exact xor_lt_sixty_four (xor_lt_sixty_four (xor_lt_sixty_four
    (xor_lt_sixty_four (xor_lt_sixty_four (hlt 0) (hlt 1)) (hlt 2)) (hlt 3)) (hlt 4)) (hlt 5)

private theorem matRow_pack_six (rA rB rC rD rE rG : Nat)
    (hA : rA < 64) (hB : rB < 64) (hC : rC < 64) (hD : rD < 64) (hE : rE < 64) (hG : rG < 64)
    (i : Fin 6) :
    matRow (rA ||| (rB <<< 6) ||| (rC <<< 12) ||| (rD <<< 18) ||| (rE <<< 24) ||| (rG <<< 30)) i.val =
      ![rA, rB, rC, rD, rE, rG] i := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 6
  · have hmodL : ∀ M : Nat, (M % 64).testBit k = M.testBit k := by
      intro M
      change (M % 2 ^ 6).testBit k = M.testBit k
      rw [Nat.testBit_mod_two_pow]
      simp [hk]
    fin_cases i <;>
    · dsimp only [matRow, Fin.val_zero, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hmodL]
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      try rw [testBit_false_of_lt_pow (n := 6) hA (by omega)]
      try rw [testBit_false_of_lt_pow (n := 6) hB (by omega)]
      try rw [testBit_false_of_lt_pow (n := 6) hC (by omega)]
      try rw [testBit_false_of_lt_pow (n := 6) hD (by omega)]
      try rw [testBit_false_of_lt_pow (n := 6) hE (by omega)]
      simp
  · have hltL : matRow (rA ||| (rB <<< 6) ||| (rC <<< 12) ||| (rD <<< 18) ||| (rE <<< 24) ||| (rG <<< 30)) i.val < 64 :=
      matRow_lt _ _
    have hltR : (![rA, rB, rC, rD, rE, rG] i) < 64 := by
      fin_cases i <;> assumption
    rw [testBit_false_of_lt_pow (n := 6) hltL (by omega),
        testBit_false_of_lt_pow (n := 6) hltR (by omega)]

private theorem vecSix_xor (a b : Nat) : vecSix (a ^^^ b) = vecSix a + vecSix b := by
  funext j
  simp only [vecSix, Pi.add_apply, Nat.testBit_xor]
  cases a.testBit j.val <;> cases b.testBit j.val <;> decide

private theorem vecSix_ite (cond : Bool) (a : Nat) :
    vecSix (if cond then a else 0) = (if cond then (1 : F) else 0) • vecSix a := by
  cases cond <;> funext j <;> simp [vecSix]

theorem applyMat_matMul (A B : Nat) (x : Fin 6 → F) :
    applyMat A (applyMat B x) = applyMat (matMul A B) x := by
  funext i
  rw [applyMat, linForm_applyMat, applyMat]
  congr 1
  have hrow : matRow (matMul A B) i.val = rowMul A B i.val := by
    unfold matMul
    rw [matRow_pack_six _ _ _ _ _ _ (rowMul_lt A B 0) (rowMul_lt A B 1) (rowMul_lt A B 2)
      (rowMul_lt A B 3) (rowMul_lt A B 4) (rowMul_lt A B 5) i]
    fin_cases i <;> rfl
  rw [hrow]
  unfold rowMul trMatVec
  rw [withNatVal_eq]
  iterate 5 rw [vecSix_xor]
  funext j
  iterate 6 rw [Fin.sum_univ_succ]
  rw [Fin.sum_univ_zero, add_zero]
  simp only [Pi.add_apply, vecSix_ite, Pi.smul_apply, smul_eq_mul, vecSix, Fin.val_zero,
    Fin.val_succ, Fin.isValue]
  ring

/-! ### Quadratic polynomial realizations and affine difference criterion -/

def polyOfMask (m : Nat) (x : Fin 6 → F) : F :=
  ∑ p : Fin 15, vecFromMask m p * (x (pr p).1 * x (pr p).2)

private theorem isAffineFn_coordSix (i : Fin 6) : IsAffineFn (fun x : Fin 6 → F => x i) := by
  have h : (fun x : Fin 6 → F => x i) = fun x => 0 + linForm (Pi.single i 1) x := by
    funext x; simp [linForm, Pi.single_apply]
  rw [h]
  exact isAffineFn_const_add_linForm 0 (Pi.single i 1)

theorem isQuadFn_polyOfMask (m : Nat) : IsQuadFn (polyOfMask m) := by
  unfold polyOfMask
  exact Submodule.sum_mem (quadSub 6) fun p _ =>
    isQuadFn_smul (vecFromMask m p)
      ((isQuadFn_mul_affine (isAffineFn_coordSix (pr p).1) (isAffineFn_coordSix (pr p).2)).1)

private theorem wedgeF_single_pair (q p : Fin 15) :
    wedgeF (Pi.single (pr q).1 1) (Pi.single (pr q).2 1) p = if p = q then 1 else 0 := by
  revert q p; decide

private theorem coef_monomial_pair (q p : Fin 15) :
    coef (fun x : Fin 6 → F => x (pr q).1 * x (pr q).2) p = if p = q then 1 else 0 := by
  have hfn : (fun x : Fin 6 → F => x (pr q).1 * x (pr q).2) =
      fun x => (0 + lin6 (Pi.single (pr q).1 1) x) * (0 + lin6 (Pi.single (pr q).2 1) x) := by
    funext x
    simp [lin6, Pi.single_apply]
  rw [hfn, coef_mul, wedgeF_single_pair]

theorem coef_polyOfMask (m : Nat) : coef (polyOfMask m) = vecFromMask m := by
  funext p
  unfold polyOfMask
  rw [coef_sum]
  have hterm : ∀ q : Fin 15,
      coef (fun x : Fin 6 → F => vecFromMask m q * (x (pr q).1 * x (pr q).2)) p =
        if p = q then vecFromMask m q else 0 := by
    intro q
    rw [coef_smul, coef_monomial_pair]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

private theorem exists_pr_of_lt (i j : Fin 6) (hij : i < j) :
    ∃ p : Fin 15, pr p = (i, j) := by
  revert i j hij; decide

theorem isAffineFn_of_isQuadFn_coef_zero {f : Bfn 6}
    (hf : IsQuadFn f) (hc : ∀ p : Fin 15, coef f p = 0) : IsAffineFn f := by
  apply isAffineFn_of_polarForm_zero
  have hbasis : ∀ i j : Fin 6, polarForm f (e i) (e j) = 0 := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · obtain ⟨p, hp⟩ := exists_pr_of_lt i j hij
      have hcp := hc p
      unfold coef at hcp
      rw [hp] at hcp
      exact hcp
    · exact polarForm_self f (e i)
    · rw [polarForm_comm]
      obtain ⟨p, hp⟩ := exists_pr_of_lt j i hji
      have hcp := hc p
      unfold coef at hcp
      rw [hp] at hcp
      exact hcp
  intro a b
  change polarBilin f hf a b = 0
  rw [vec_eq_sum_single a, vec_eq_sum_single b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine mul_eq_zero_of_right (b j) (Finset.sum_eq_zero fun i _ => ?_)
  change a i * polarForm f (e i) (e j) = 0
  rw [hbasis i j, mul_zero]

def pullTerm (A m : Nat) (p : Fin 15) : Nat :=
  if m.testBit p.val then wedgeBitMask (matRow A (pr p).1.val) (matRow A (pr p).2.val) else 0

def pullMask (A m : Nat) : Nat :=
  pullTerm A m 0 ^^^ pullTerm A m 1 ^^^ pullTerm A m 2 ^^^ pullTerm A m 3 ^^^ pullTerm A m 4 ^^^
  pullTerm A m 5 ^^^ pullTerm A m 6 ^^^ pullTerm A m 7 ^^^ pullTerm A m 8 ^^^ pullTerm A m 9 ^^^
  pullTerm A m 10 ^^^ pullTerm A m 11 ^^^ pullTerm A m 12 ^^^ pullTerm A m 13 ^^^ pullTerm A m 14

theorem pullMask_lt (A m : Nat) : pullMask A m < 32768 := by
  have ht : ∀ p : Fin 15, pullTerm A m p < 32768 := by
    intro p; unfold pullTerm; split
    · exact wedgeBitMask_lt _ _
    · omega
  unfold pullMask
  exact xor_lt_pow_fifteen (xor_lt_pow_fifteen (xor_lt_pow_fifteen (xor_lt_pow_fifteen
    (xor_lt_pow_fifteen (xor_lt_pow_fifteen (xor_lt_pow_fifteen (xor_lt_pow_fifteen
    (xor_lt_pow_fifteen (xor_lt_pow_fifteen (xor_lt_pow_fifteen (xor_lt_pow_fifteen
    (xor_lt_pow_fifteen (xor_lt_pow_fifteen (ht 0) (ht 1)) (ht 2)) (ht 3)) (ht 4)) (ht 5))
    (ht 6)) (ht 7)) (ht 8)) (ht 9)) (ht 10)) (ht 11)) (ht 12)) (ht 13)) (ht 14)

private theorem testBit_pullTerm_xor (A mA mB : Nat) (p : Fin 15) (k : Nat) :
    (pullTerm A (mA ^^^ mB) p).testBit k =
      ((pullTerm A mA p).testBit k != (pullTerm A mB p).testBit k) := by
  unfold pullTerm
  rw [Nat.testBit_xor]
  cases mA.testBit p.val <;> cases mB.testBit p.val <;> simp

private theorem bne_comm_bool (a b : Bool) : (a != b) = (b != a) := by
  cases a <;> cases b <;> rfl

private theorem bne_left_comm_bool (a b c : Bool) : (a != (b != c)) = (b != (a != c)) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem pullMask_xor (A mA mB : Nat) :
    pullMask A (mA ^^^ mB) = pullMask A mA ^^^ pullMask A mB := by
  apply Nat.eq_of_testBit_eq
  intro k
  unfold pullMask
  simp only [Nat.testBit_xor, testBit_pullTerm_xor]
  generalize (pullTerm A mA 0).testBit k = aA, (pullTerm A mB 0).testBit k = bA
  generalize (pullTerm A mA 1).testBit k = aB, (pullTerm A mB 1).testBit k = bB
  generalize (pullTerm A mA 2).testBit k = aC, (pullTerm A mB 2).testBit k = bC
  generalize (pullTerm A mA 3).testBit k = aD, (pullTerm A mB 3).testBit k = bD
  generalize (pullTerm A mA 4).testBit k = aE, (pullTerm A mB 4).testBit k = bE
  generalize (pullTerm A mA 5).testBit k = aG, (pullTerm A mB 5).testBit k = bG
  generalize (pullTerm A mA 6).testBit k = aH, (pullTerm A mB 6).testBit k = bH
  generalize (pullTerm A mA 7).testBit k = aI, (pullTerm A mB 7).testBit k = bI
  generalize (pullTerm A mA 8).testBit k = aJ, (pullTerm A mB 8).testBit k = bJ
  generalize (pullTerm A mA 9).testBit k = aK, (pullTerm A mB 9).testBit k = bK
  generalize (pullTerm A mA 10).testBit k = aL, (pullTerm A mB 10).testBit k = bL
  generalize (pullTerm A mA 11).testBit k = aM, (pullTerm A mB 11).testBit k = bM
  generalize (pullTerm A mA 12).testBit k = aN, (pullTerm A mB 12).testBit k = bN
  generalize (pullTerm A mA 13).testBit k = aO, (pullTerm A mB 13).testBit k = bO
  generalize (pullTerm A mA 14).testBit k = aP, (pullTerm A mB 14).testBit k = bP
  simp only [Bool.bne_assoc, bne_left_comm_bool, bne_comm_bool]

theorem pullMask_zero (A : Nat) : pullMask A 0 = 0 := by
  simp [pullMask, pullTerm]

private theorem vecFromMask_pullTerm (A m : Nat) (p : Fin 15) :
    vecFromMask (pullTerm A m p) =
      vecFromMask m p •
        wedgeF (vecSix (matRow A (pr p).1.val)) (vecSix (matRow A (pr p).2.val)) := by
  unfold pullTerm
  rw [vecSix_eq_dec (matRow_lt A _), vecSix_eq_dec (matRow_lt A _), wedgeF_dec_eq_vecFromMask]
  by_cases hb : m.testBit p.val
  · have hvp : vecFromMask m p = 1 := by simp [vecFromMask, hb]
    simp [hb, hvp]
  · have hvp : vecFromMask m p = 0 := by simp [vecFromMask, hb]
    simp [hb, hvp, vecFromMask_zero]

theorem vecFromMask_pullMask (A m : Nat) :
    vecFromMask (pullMask A m) = coef (fun x => polyOfMask m (applyMat A x)) := by
  unfold pullMask
  iterate 14 rw [vecFromMask_xor]
  funext q
  unfold polyOfMask
  rw [coef_sum]
  have hterm : ∀ p : Fin 15,
      coef (fun x : Fin 6 → F => vecFromMask m p * (applyMat A x (pr p).1 * applyMat A x (pr p).2)) q =
        vecFromMask (pullTerm A m p) q := by
    intro p
    rw [coef_smul, vecFromMask_pullTerm]
    have hmul : (fun x : Fin 6 → F => applyMat A x (pr p).1 * applyMat A x (pr p).2) =
        fun x => (0 + lin6 (vecSix (matRow A (pr p).1.val)) x) *
          (0 + lin6 (vecSix (matRow A (pr p).2.val)) x) := by
      funext x; simp [applyMat]
    rw [hmul, coef_mul]
    rfl
  simp_rw [hterm]
  generalize (fun p : Fin 15 => vecFromMask (pullTerm A m p)) = t
  have hsum : (∑ p : Fin 15, t p q) =
      (t 0 + t 1 + t 2 + t 3 + t 4 + t 5 + t 6 + t 7 + t 8 + t 9 +
        t 10 + t 11 + t 12 + t 13 + t 14) q := by
    iterate 15 rw [Fin.sum_univ_succ]
    rw [Fin.sum_univ_zero, add_zero]
    simp only [Pi.add_apply, Fin.val_zero, Fin.val_succ, Fin.isValue]
    ring
  exact hsum.symm

private theorem isQuadFn_comp_applyMat {g : Bfn 6} (hg : IsQuadFn g) (A : Nat) :
    IsQuadFn (fun y => g (applyMat A y)) := by
  intro x a b
  have h := hg (applyMat A x) (applyMat A a) (applyMat A b)
  simpa only [polarForm, applyMat_add, applyMat_zero] using h

private theorem isAffineFn_comp_applyMat {g : Bfn 6} (hg : IsAffineFn g) (A : Nat) :
    IsAffineFn (fun y => g (applyMat A y)) := by
  intro x a
  have h := hg (applyMat A x) (applyMat A a)
  simpa only [applyMat_add, applyMat_zero] using h

/-- Invertible `6 × 6` binary matrix pullback transfers `r`-wedge covers. -/
theorem hasMaskWedgeCover_of_pullMask {r : ℕ} {A B : Nat} (hAB : matMul A B = matId)
    {S : List Nat} (hcov : HasMaskWedgeCover r (S.map (pullMask A))) :
    HasMaskWedgeCover r S := by
  obtain ⟨u, v, hmem⟩ := hcov
  let u' : Fin r → Fin 6 → F := fun k => trMatVec B (u k)
  let v' : Fin r → Fin 6 → F := fun k => trMatVec B (v k)
  refine ⟨u', v', fun m hm => ?_⟩
  obtain ⟨c, hc⟩ := hmem (pullMask A m) (List.mem_map_of_mem hm)
  refine ⟨c, ?_⟩
  let fA : Bfn 6 := fun y => polyOfMask m (applyMat A y)
  let fW : Bfn 6 := fun y => ∑ k : Fin r, c k * (lin6 (u k) y * lin6 (v k) y)
  let diff : Bfn 6 := fun y => fA y + fW y
  have hfA_quad : IsQuadFn fA := isQuadFn_comp_applyMat (isQuadFn_polyOfMask m) A
  have hfW_quad : IsQuadFn fW :=
    Submodule.sum_mem (quadSub 6) fun k _ => isQuadFn_smul (c k) (wedgeFn_isQuadFn (u k) (v k))
  have hdiff_quad : IsQuadFn diff := isQuadFn_add hfA_quad hfW_quad
  have hcoef_fW : ∀ p : Fin 15, coef fW p = (∑ k : Fin r, c k • wedgeF (u k) (v k)) p := by
    intro p
    dsimp only [fW]
    rw [coef_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coef_smul]
    have hmul : (fun y : Fin 6 → F => lin6 (u k) y * lin6 (v k) y) =
        fun y => (0 + lin6 (u k) y) * (0 + lin6 (v k) y) := by
      funext y; simp
    rw [hmul, coef_mul]
  have hdiff_coef : ∀ p : Fin 15, coef diff p = 0 := by
    intro p
    dsimp only [diff]
    rw [coef_add, ← congrFun (vecFromMask_pullMask A m) p, hc, hcoef_fW p]
    exact f_add_self _
  have hdiff_aff : IsAffineFn diff := isAffineFn_of_isQuadFn_coef_zero hdiff_quad hdiff_coef
  have hdiffB_aff : IsAffineFn (fun x => diff (applyMat B x)) := isAffineFn_comp_applyMat hdiff_aff B
  obtain ⟨cAff, aAff, hAffEq⟩ := (isAffineFn_iff_exists _).mp hdiffB_aff
  have hdiffB_coef : ∀ p : Fin 15, coef (fun x => diff (applyMat B x)) p = 0 := by
    intro p
    have heqFn : (fun x => diff (applyMat B x)) = fun x => cAff + lin6 aAff x := by
      funext x; exact hAffEq x
    rw [heqFn]
    exact coef_affine cAff aAff p
  have hdiffB_expand : (fun x => diff (applyMat B x)) =
      fun x => polyOfMask m x + ∑ k : Fin r, c k * (lin6 (u' k) x * lin6 (v' k) x) := by
    funext x
    dsimp only [diff, fA, fW, u', v']
    rw [applyMat_matMul, hAB, applyMat_matId]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [linForm_applyMat, linForm_applyMat]
  funext p
  have hz := hdiffB_coef p
  rw [hdiffB_expand, coef_add, congrFun (coef_polyOfMask m) p, coef_sum] at hz
  have hsum_eq : (∑ k : Fin r, coef (fun x => c k * (lin6 (u' k) x * lin6 (v' k) x)) p) =
      (∑ k : Fin r, c k • wedgeF (u' k) (v' k)) p := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coef_smul]
    have hmul : (fun x : Fin 6 → F => lin6 (u' k) x * lin6 (v' k) x) =
        fun x => (0 + lin6 (u' k) x) * (0 + lin6 (v' k) x) := by
      funext x; simp
    rw [hmul, coef_mul]
  rw [hsum_eq] at hz
  exact f_eq_of_add_zero _ _ hz

/-! ### Sub-Pfaffian one-wedge detector and six-by-six Pfaffian -/

/-- Fast Boolean test that all fifteen `4 × 4` sub-Pfaffians vanish (`rank ≤ 2`). -/
def isLeOneWedgeBool (m : Nat) : Bool :=
  !(xor (xor (m.testBit 0 && m.testBit 9) (m.testBit 1 && m.testBit 6)) (m.testBit 2 && m.testBit 5)) &&
  !(xor (xor (m.testBit 0 && m.testBit 10) (m.testBit 1 && m.testBit 7)) (m.testBit 3 && m.testBit 5)) &&
  !(xor (xor (m.testBit 0 && m.testBit 11) (m.testBit 1 && m.testBit 8)) (m.testBit 4 && m.testBit 5)) &&
  !(xor (xor (m.testBit 0 && m.testBit 12) (m.testBit 2 && m.testBit 7)) (m.testBit 3 && m.testBit 6)) &&
  !(xor (xor (m.testBit 0 && m.testBit 13) (m.testBit 2 && m.testBit 8)) (m.testBit 4 && m.testBit 6)) &&
  !(xor (xor (m.testBit 0 && m.testBit 14) (m.testBit 3 && m.testBit 8)) (m.testBit 4 && m.testBit 7)) &&
  !(xor (xor (m.testBit 1 && m.testBit 12) (m.testBit 2 && m.testBit 10)) (m.testBit 3 && m.testBit 9)) &&
  !(xor (xor (m.testBit 1 && m.testBit 13) (m.testBit 2 && m.testBit 11)) (m.testBit 4 && m.testBit 9)) &&
  !(xor (xor (m.testBit 1 && m.testBit 14) (m.testBit 3 && m.testBit 11)) (m.testBit 4 && m.testBit 10)) &&
  !(xor (xor (m.testBit 2 && m.testBit 14) (m.testBit 3 && m.testBit 13)) (m.testBit 4 && m.testBit 12)) &&
  !(xor (xor (m.testBit 5 && m.testBit 12) (m.testBit 6 && m.testBit 10)) (m.testBit 7 && m.testBit 9)) &&
  !(xor (xor (m.testBit 5 && m.testBit 13) (m.testBit 6 && m.testBit 11)) (m.testBit 8 && m.testBit 9)) &&
  !(xor (xor (m.testBit 5 && m.testBit 14) (m.testBit 7 && m.testBit 11)) (m.testBit 8 && m.testBit 10)) &&
  !(xor (xor (m.testBit 6 && m.testBit 14) (m.testBit 7 && m.testBit 13)) (m.testBit 8 && m.testBit 12)) &&
  !(xor (xor (m.testBit 9 && m.testBit 14) (m.testBit 10 && m.testBit 13)) (m.testBit 11 && m.testBit 12))

/-- Fast Boolean `6 × 6` Pfaffian over `𝔽₂` (`rank = 6` iff `true`). -/
def pfaffianBool (m : Nat) : Bool :=
  xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor (xor ((m.testBit 0 && m.testBit 9 && m.testBit 14)) (m.testBit 0 && m.testBit 10 && m.testBit 13)) (m.testBit 0 && m.testBit 11 && m.testBit 12)) (m.testBit 1 && m.testBit 6 && m.testBit 14)) (m.testBit 1 && m.testBit 7 && m.testBit 13)) (m.testBit 1 && m.testBit 8 && m.testBit 12)) (m.testBit 2 && m.testBit 5 && m.testBit 14)) (m.testBit 2 && m.testBit 7 && m.testBit 11)) (m.testBit 2 && m.testBit 8 && m.testBit 10)) (m.testBit 3 && m.testBit 5 && m.testBit 13)) (m.testBit 3 && m.testBit 6 && m.testBit 11)) (m.testBit 3 && m.testBit 8 && m.testBit 9)) (m.testBit 4 && m.testBit 5 && m.testBit 12)) (m.testBit 4 && m.testBit 6 && m.testBit 10)) (m.testBit 4 && m.testBit 7 && m.testBit 9)

/-- Algebraic `6 × 6` Pfaffian on fifteen-coordinate vectors over `𝔽₂`. -/
def pfaffianVec (v : Fin 15 → F) : F :=
  v 0 * v 9 * v 14 +
  v 0 * v 10 * v 13 +
  v 0 * v 11 * v 12 +
  v 1 * v 6 * v 14 +
  v 1 * v 7 * v 13 +
  v 1 * v 8 * v 12 +
  v 2 * v 5 * v 14 +
  v 2 * v 7 * v 11 +
  v 2 * v 8 * v 10 +
  v 3 * v 5 * v 13 +
  v 3 * v 6 * v 11 +
  v 3 * v 8 * v 9 +
  v 4 * v 5 * v 12 +
  v 4 * v 6 * v 10 +
  v 4 * v 7 * v 9

theorem pfaffianVec_vecFromMask (m : Nat) :
    pfaffianVec (vecFromMask m) = if pfaffianBool m then 1 else 0 := by
  unfold pfaffianVec pfaffianBool vecFromMask
  simp only [Fin.isValue, Fin.val_zero, bit_mul_and, bit_add_xor]
  rfl

private def nonzeroWedgeMaskChunkAt (q : Nat) : Nat :=
  if q < 6 then
    (if q < 3 then (if q < 1 then 0x620060e060c0602060004aa04a904a304a0048b048804830480042b042904220420040a040804020400026602650263026002470244024302400227022502220220020602040202020001ff01fe01e101e001dd01dc01c101c001bb01ba01a101a00199019801810180017701760161016001550154014101400133013201210120011101100101010000ef00ee00e100e000cd00cc00c100c000ab00aa00a100a00089008800810080006700660061006000450044004100400023002200210020001f001e001d001c001b001a0019001800170016001500140013001200110010000f000e000d000c000b000a000900080007000600050004000300020001 else (if q < 2 then 0x1660160c160a1606160014ee14e914e714e0148f148814871480146f146914661460140e14081406140012ee12eb12e512e012af12aa12a512a0124f124b12441240120e120a1204120010cc10c910c510c0108d108810851080104d104910441040100c1008100410000ffe0ffd0fe30fe00fdf0fdc0fc30fc00e3f0e3d0e220e200e1e0e1c0e020e000dba0db90da30da00d9b0d980d830d800c3b0c390c220c200c1a0c180c020c000b760b750b630b600b570b540b430b400a370a350a220a200a160a140a020a00093209310923092009130910090309000833083108220820081208100802080006ee06ed06e306e006cf06cc06c306c0062f062d0622 else 0x3e603e1c3e1a3e063e003dfe3df93de73de03d9f3d983d873d803c7f3c793c663c603c1e3c183c063c0033fe33fb33e533e033bf33ba33a533a0325f325b32443240321e321a3204320031dc31d931c531c0319d319831853180305d305930443040301c3018300430002b542b532b472b402b352b322b272b202a752a732a662a602a142a122a062a0029762971296729602917291029072900287728712866286028162810280628002376237323652360233723322325232022572253224422402216221222042200215421512145214021152110210521002055205120442040201420102004200016cc16cb16c716c016ad16aa16a716a0166d166b1666)) else (if q < 4 then 0x5ea05e1c5e165e0a5e005bfe5bf55beb5be05b5f5b545b4b5b405abf5ab55aaa5aa05a1e5a145a0a5a0055fe55f755e955e0557f557655695560549f549754885480541e54165408540051dc51d551c951c0515d515451495140509d509550885080501c5014500850004d984d934d8b4d804d394d324d2b4d204cb94cb34caa4ca04c184c124c0a4c0049ba49b149ab49a0491b4910490b490048bb48b148aa48a0481a4810480a480045ba45b345a945a0453b453245294520449b449344884480441a44124408440041984191418941804119411041094100409940914088408040184010400840003fdc3fdb3fc73fc03fbd3fba3fa73fa03e7d3e7b3e66 else (if q < 5 then 0x7ce07c187c167c0e7c007bba7bb57baf7ba07b5b7b547b4f7b407afb7af57aee7ae07a1a7a147a0e7a0077ba77b777ad77a0777b7776776d776076db76d776cc76c0761a7616760c760071987195718d718071597154714d714070d970d570cc70c070187014700c70006fdc6fd36fcf6fc06f3d6f326f2f6f206efd6ef36eee6ee06e1c6e126e0e6e0069fe69f169ef69e0691f6910690f690068ff68f168ee68e0681e6810680e680067fe67f367ed67e0673f6732672d672066df66d366cc66c0661e6612660c660061dc61d161cd61c0611d6110610d610060dd60d160cc60c0601c6010600c60005fdc5fd75fcb5fc05f7d5f765f6b5f605ebd5eb75eaa else 0x7d987d977d8f7d807d797d767d6f7d607cf97cf77cee)))
  else 0

def nonzeroWedgeMaskAt (idx : Nat) : Nat :=
  (nonzeroWedgeMaskChunkAt (idx / 128) >>> (16 * (idx % 128))) % 65536

private def nonzeroWedgePairChunkAt (q : Nat) : Nat :=
  if q < 6 then
    (if q < 3 then (if q < 1 then 0x684064506050644060404c7048704c60486044704070446040604c5048504c40484044504050444040402c7028702c60286024702070246020602c5028502c4028402450205024402040f430f030f420f020e430e030e420e020d430d030d420d020c430c030c420c020b430b030b420b020a430a030a420a020943090309420902084308030842080207430703074207020643060306420602054305030542050204430403044204020343030303420302024302030242020201430103014201020f810f010e810e010d810d010c810c010b810b010a810a010981090108810801078107010681060105810501048104010381030102810201018101010081 else (if q < 2 then 0x58c054d050d054c050c04cf048f04ce048e044f040f044e040e04cd048d04cc048c044d040d044c040c05cb058b05ca058a054b050b054a050a05c9058905c80588054905090548050804cb048b04ca048a044b040b044a040a04c9048904c8048804490409044804080ec70e870ec60e860e470e070e460e060ec50e850ec40e840e450e050e440e040cc70c870cc60c860c470c070c460c060cc50c850cc40c840c450c050c440c040ac70a870ac60a860a470a070a460a060ac50a850ac40a840a450a050a440a0408c7088708c60886084708070846080608c5088508c40884084508050844080406c7068706c60686064706070646060606c5068506c4 else 0xd8c0d4d0d0d0d4c0d0c0ccf0c8f0cce0c8e0c4f0c0f0c4e0c0e0ccd0c8d0ccc0c8c0c4d0c0d0c4c0c0c0dcb0d8b0dca0d8a0d4b0d0b0d4a0d0a0dc90d890dc80d880d490d090d480d080ccb0c8b0cca0c8a0c4b0c0b0c4a0c0a0cc90c890cc80c880c490c090c480c0809cf098f09ce098e094f090f094e090e09cd098d09cc098c094d090d094c090c08cf088f08ce088e084f080f084e080e08cd088d08cc088c084d080d084c080c09cb098b09ca098a094b090b094a090a09c9098909c80988094909090948090808cb088b08ca088a084b080b084a080a08c9088908c80888084908090848080805cf058f05ce058e054f050f054e050e05cd058d05cc)) else (if q < 4 then 0xb940b550b150b540b140ad70a970ad60a960a570a170a560a160ad50a950ad40a940a550a150a540a140bd30b930bd20b920b530b130b520b120bd10b910bd00b900b510b110b500b100ad30a930ad20a920a530a130a520a120ad10a910ad00a900a510a110a500a1009d7099709d60996095709170956091609d5099509d40994095509150954091408d7089708d60896085708170856081608d5089508d40894085508150854081409d3099309d20992095309130952091209d1099109d00990095109110950091008d3089308d20892085308130852081208d1089108d0089008510811085008100dcf0d8f0dce0d8e0d4f0d0f0d4e0d0e0dcd0d8d0dcc else (if q < 5 then 0xb9c0b5d0b1d0b5c0b1c0adf0a9f0ade0a9e0a5f0a1f0a5e0a1e0add0a9d0adc0a9c0a5d0a1d0a5c0a1c0bdb0b9b0bda0b9a0b5b0b1b0b5a0b1a0bd90b990bd80b980b590b190b580b180adb0a9b0ada0a9a0a5b0a1b0a5a0a1a0ad90a990ad80a980a590a190a580a1809df099f09de099e095f091f095e091e09dd099d09dc099c095d091d095c091c08df089f08de089e085f081f085e081e08dd089d08dc089c085d081d085c081c09db099b09da099a095b091b095a091a09d9099909d80998095909190958091808db089b08da089a085b081b085a081a08d9089908d8089808590819085808180bd70b970bd60b960b570b170b560b160bd50b950bd4 else 0xbdf0b9f0bde0b9e0b5f0b1f0b5e0b1e0bdd0b9d0bdc)))
  else 0

def nonzeroWedgePairAt (idx : Nat) : Nat :=
  (nonzeroWedgePairChunkAt (idx / 128) >>> (16 * (idx % 128))) % 65536

def findNonzeroWedgeIdx (m : Nat) : Nat :=
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 512 m 0) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 256 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 128 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 64 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 32 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 16 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 8 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 4 m idx) fun idx =>
  withNatVal (bsearchStep nonzeroWedgeMaskAt 651 2 m idx) fun idx =>
  bsearchStep nonzeroWedgeMaskAt 651 1 m idx


def checkSubPfaffianWedges : Bool :=
  allRange 0 32768 fun m =>
    !isLeOneWedgeBool m || (m == 0) ||
      withNatVal (findNonzeroWedgeIdx m) fun idx =>
        withNatVal (nonzeroWedgePairAt idx) fun uv =>
          (idx < 651) && (nonzeroWedgeMaskAt idx == m) &&
            (wedgeBitMask (uv % 64) ((uv >>> 6) % 64) == m)

theorem checkSubPfaffianWedges_ok : checkSubPfaffianWedges = true := by decide +kernel

theorem hasMaskWedgeCover_one_of_isLeOneWedgeBool {m : Nat} (hm : m < 32768)
    (hw : isLeOneWedgeBool m = true) : HasMaskWedgeCover 1 [m] := by
  have hm_ok := allRange_ok _ 32768 0 checkSubPfaffianWedges_ok m (Nat.zero_le _) hm
  dsimp only at hm_ok
  simp only [withNatVal_eq] at hm_ok
  rw [hw] at hm_ok
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at hm_ok
  rcases hm_ok with rfl | ⟨⟨_, _⟩, hwedge⟩
  · exact hasMaskWedgeCover_mono hasMaskWedgeCover_zero_singleton (by omega)
  · rw [← hwedge]
    exact hasMaskWedgeCover_single_wedge (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))

/-! ### Thirty-three elementary symplectic steps and factored Dickson normalizer -/

def elemMat : Fin 33 → Nat :=
  ![0x810204081,
    0x810202101,
    0x810084201,
    0x802204401,
    0x90204801,
    0x810202044,
    0x810084048,
    0x802204050,
    0x90204060,
    0x810081204,
    0x802201404,
    0x90201804,
    0x802044408,
    0x90044808,
    0x81204810,
    0x810204085,
    0x810204089,
    0x810204091,
    0x8102040a1,
    0x810204181,
    0x810204281,
    0x810204481,
    0x810204881,
    0x810204081,
    0x808404081,
    0x210804081,
    0x808110081,
    0x210120081,
    0x204810081,
    0x810214081,
    0x810224081,
    0x810604081,
    0x810a04081]

def elemInv : Fin 33 → Nat :=
  ![0x810204081,
    0x810202101,
    0x810084201,
    0x802204401,
    0x90204801,
    0x810201102,
    0x810044202,
    0x801204402,
    0x50204802,
    0x810081204,
    0x802201404,
    0x90201804,
    0x802044408,
    0x90044808,
    0x81204810,
    0x810204085,
    0x810204089,
    0x810204091,
    0x8102040a1,
    0x810204181,
    0x810204281,
    0x810204481,
    0x810204881,
    0x810204081,
    0x808404081,
    0x210804081,
    0x804408081,
    0x110808081,
    0x204810081,
    0x810214081,
    0x810224081,
    0x810604081,
    0x810a04081]

theorem elemMat_mul_inv (e : Fin 33) :
    matMul (elemMat e) (elemInv e) = matId := by
  revert e; decide +kernel

def elemBasisMask : Fin 33 → Fin 15 → Nat :=
  ![![0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x2, 0x1, 0x4, 0x8, 0x10, 0x20, 0x200, 0x400, 0x800, 0x40, 0x80, 0x100, 0x1000, 0x2000, 0x4000],
    ![0x4, 0x2, 0x1, 0x8, 0x10, 0x200, 0x40, 0x1000, 0x2000, 0x20, 0x400, 0x800, 0x80, 0x100, 0x4000],
    ![0x8, 0x2, 0x4, 0x1, 0x10, 0x400, 0x1000, 0x80, 0x4000, 0x200, 0x20, 0x800, 0x40, 0x2000, 0x100],
    ![0x10, 0x2, 0x4, 0x8, 0x1, 0x800, 0x2000, 0x4000, 0x100, 0x200, 0x400, 0x20, 0x1000, 0x40, 0x80],
    ![0x2, 0x20, 0x200, 0x400, 0x800, 0x1, 0x4, 0x8, 0x10, 0x40, 0x80, 0x100, 0x1000, 0x2000, 0x4000],
    ![0x4, 0x200, 0x40, 0x1000, 0x2000, 0x2, 0x1, 0x8, 0x10, 0x20, 0x400, 0x800, 0x80, 0x100, 0x4000],
    ![0x8, 0x400, 0x1000, 0x80, 0x4000, 0x2, 0x4, 0x1, 0x10, 0x200, 0x20, 0x800, 0x40, 0x2000, 0x100],
    ![0x10, 0x800, 0x2000, 0x4000, 0x100, 0x2, 0x4, 0x8, 0x1, 0x200, 0x400, 0x20, 0x1000, 0x40, 0x80],
    ![0x200, 0x2, 0x20, 0x400, 0x800, 0x4, 0x40, 0x1000, 0x2000, 0x1, 0x8, 0x10, 0x80, 0x100, 0x4000],
    ![0x400, 0x2, 0x200, 0x20, 0x800, 0x8, 0x1000, 0x80, 0x4000, 0x4, 0x1, 0x10, 0x40, 0x2000, 0x100],
    ![0x800, 0x2, 0x200, 0x400, 0x20, 0x10, 0x2000, 0x4000, 0x100, 0x4, 0x8, 0x1, 0x1000, 0x40, 0x80],
    ![0x1000, 0x200, 0x4, 0x40, 0x2000, 0x400, 0x8, 0x80, 0x4000, 0x2, 0x20, 0x800, 0x1, 0x10, 0x100],
    ![0x2000, 0x200, 0x4, 0x1000, 0x40, 0x800, 0x10, 0x4000, 0x100, 0x2, 0x400, 0x20, 0x8, 0x1, 0x80],
    ![0x4000, 0x400, 0x1000, 0x8, 0x80, 0x800, 0x2000, 0x10, 0x100, 0x200, 0x2, 0x20, 0x4, 0x40, 0x1],
    ![0x21, 0x2, 0x204, 0x408, 0x810, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x41, 0x202, 0x4, 0x1008, 0x2010, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x81, 0x402, 0x1004, 0x8, 0x4010, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x101, 0x802, 0x2004, 0x4008, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x3, 0x2, 0x4, 0x8, 0x10, 0x20, 0x240, 0x480, 0x900, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x5, 0x2, 0x4, 0x8, 0x10, 0x220, 0x40, 0x1080, 0x2100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x9, 0x2, 0x4, 0x8, 0x10, 0x420, 0x1040, 0x80, 0x4100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x11, 0x2, 0x4, 0x8, 0x10, 0x820, 0x2040, 0x4080, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x1, 0x2, 0x4, 0x8, 0x10, 0x20, 0x40, 0x80, 0x100, 0x200, 0x400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x1, 0x2, 0x8, 0x4, 0x10, 0x20, 0x80, 0x40, 0x100, 0x400, 0x200, 0x800, 0x1000, 0x4000, 0x2000],
    ![0x1, 0x2, 0x10, 0x8, 0x4, 0x20, 0x100, 0x80, 0x40, 0x800, 0x400, 0x200, 0x4000, 0x2000, 0x1000],
    ![0x1, 0x8, 0x2, 0x4, 0x10, 0x80, 0x20, 0x40, 0x100, 0x400, 0x1000, 0x4000, 0x200, 0x800, 0x2000],
    ![0x1, 0x10, 0x2, 0x8, 0x4, 0x100, 0x20, 0x80, 0x40, 0x800, 0x4000, 0x2000, 0x400, 0x200, 0x1000],
    ![0x1, 0x8, 0x10, 0x2, 0x4, 0x80, 0x100, 0x20, 0x40, 0x4000, 0x400, 0x1000, 0x800, 0x2000, 0x200],
    ![0x1, 0xa, 0x4, 0x8, 0x10, 0xa0, 0x40, 0x80, 0x100, 0x1200, 0x400, 0x4800, 0x1000, 0x2000, 0x4000],
    ![0x1, 0x12, 0x4, 0x8, 0x10, 0x120, 0x40, 0x80, 0x100, 0x2200, 0x4400, 0x800, 0x1000, 0x2000, 0x4000],
    ![0x1, 0x2, 0xc, 0x8, 0x10, 0x20, 0xc0, 0x80, 0x100, 0x600, 0x400, 0x800, 0x1000, 0x6000, 0x4000],
    ![0x1, 0x2, 0x14, 0x8, 0x10, 0x20, 0x140, 0x80, 0x100, 0xa00, 0x400, 0x800, 0x5000, 0x2000, 0x4000]]

theorem pullMask_elemMat_basis (e : Fin 33) (q : Fin 15) :
    wedgeBitMask (matRow (elemMat e) (pr q).1.val) (matRow (elemMat e) (pr q).2.val) =
      elemBasisMask e q := by
  revert e q; decide +kernel

private def elemBasisBit : Fin 33 → Fin 15 → Fin 15 → F :=
  ![![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]]

private theorem vecFromMask_elemBasisMask (e : Fin 33) (q r : Fin 15) :
    vecFromMask (elemBasisMask e q) r = elemBasisBit e q r := by
  revert e q r; decide +kernel

def elemPullVec (e : Fin 33) (v : Fin 15 → F) : Fin 15 → F :=
  (![![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14],
    ![v 1, v 0, v 2, v 3, v 4, v 5, v 9, v 10, v 11, v 6, v 7, v 8, v 12, v 13, v 14],
    ![v 2, v 1, v 0, v 3, v 4, v 9, v 6, v 12, v 13, v 5, v 10, v 11, v 7, v 8, v 14],
    ![v 3, v 1, v 2, v 0, v 4, v 10, v 12, v 7, v 14, v 9, v 5, v 11, v 6, v 13, v 8],
    ![v 4, v 1, v 2, v 3, v 0, v 11, v 13, v 14, v 8, v 9, v 10, v 5, v 12, v 6, v 7],
    ![v 5, v 0, v 6, v 7, v 8, v 1, v 9, v 10, v 11, v 2, v 3, v 4, v 12, v 13, v 14],
    ![v 6, v 5, v 0, v 7, v 8, v 9, v 2, v 12, v 13, v 1, v 10, v 11, v 3, v 4, v 14],
    ![v 7, v 5, v 6, v 0, v 8, v 10, v 12, v 3, v 14, v 9, v 1, v 11, v 2, v 13, v 4],
    ![v 8, v 5, v 6, v 7, v 0, v 11, v 13, v 14, v 4, v 9, v 10, v 1, v 12, v 2, v 3],
    ![v 9, v 1, v 5, v 10, v 11, v 2, v 6, v 12, v 13, v 0, v 3, v 4, v 7, v 8, v 14],
    ![v 10, v 1, v 9, v 5, v 11, v 3, v 12, v 7, v 14, v 2, v 0, v 4, v 6, v 13, v 8],
    ![v 11, v 1, v 9, v 10, v 5, v 4, v 13, v 14, v 8, v 2, v 3, v 0, v 12, v 6, v 7],
    ![v 12, v 9, v 2, v 6, v 13, v 10, v 3, v 7, v 14, v 1, v 5, v 11, v 0, v 4, v 8],
    ![v 13, v 9, v 2, v 12, v 6, v 11, v 4, v 14, v 8, v 1, v 10, v 5, v 3, v 0, v 7],
    ![v 14, v 10, v 12, v 3, v 7, v 11, v 13, v 4, v 8, v 9, v 1, v 5, v 2, v 6, v 0],
    ![v 0, v 1, v 2, v 3, v 4, v 0 + v 5, v 6, v 7, v 8, v 2 + v 9, v 3 + v 10, v 4 + v 11, v 12, v 13, v 14],
    ![v 0, v 1, v 2, v 3, v 4, v 5, v 0 + v 6, v 7, v 8, v 1 + v 9, v 10, v 11, v 3 + v 12, v 4 + v 13, v 14],
    ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 0 + v 7, v 8, v 9, v 1 + v 10, v 11, v 2 + v 12, v 13, v 4 + v 14],
    ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 0 + v 8, v 9, v 10, v 1 + v 11, v 12, v 2 + v 13, v 3 + v 14],
    ![v 0, v 0 + v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 6 + v 9, v 7 + v 10, v 8 + v 11, v 12, v 13, v 14],
    ![v 0, v 1, v 0 + v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 5 + v 9, v 10, v 11, v 7 + v 12, v 8 + v 13, v 14],
    ![v 0, v 1, v 2, v 0 + v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 5 + v 10, v 11, v 6 + v 12, v 13, v 8 + v 14],
    ![v 0, v 1, v 2, v 3, v 0 + v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 5 + v 11, v 12, v 6 + v 13, v 7 + v 14],
    ![v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11, v 12, v 13, v 14],
    ![v 0, v 1, v 3, v 2, v 4, v 5, v 7, v 6, v 8, v 10, v 9, v 11, v 12, v 14, v 13],
    ![v 0, v 1, v 4, v 3, v 2, v 5, v 8, v 7, v 6, v 11, v 10, v 9, v 14, v 13, v 12],
    ![v 0, v 2, v 3, v 1, v 4, v 6, v 7, v 5, v 8, v 12, v 9, v 13, v 10, v 14, v 11],
    ![v 0, v 2, v 4, v 3, v 1, v 6, v 8, v 7, v 5, v 13, v 12, v 9, v 14, v 11, v 10],
    ![v 0, v 3, v 4, v 1, v 2, v 7, v 8, v 5, v 6, v 14, v 10, v 12, v 11, v 13, v 9],
    ![v 0, v 1, v 2, v 1 + v 3, v 4, v 5, v 6, v 5 + v 7, v 8, v 9, v 10, v 11, v 9 + v 12, v 13, v 11 + v 14],
    ![v 0, v 1, v 2, v 3, v 1 + v 4, v 5, v 6, v 7, v 5 + v 8, v 9, v 10, v 11, v 12, v 9 + v 13, v 10 + v 14],
    ![v 0, v 1, v 2, v 2 + v 3, v 4, v 5, v 6, v 6 + v 7, v 8, v 9, v 9 + v 10, v 11, v 12, v 13, v 13 + v 14],
    ![v 0, v 1, v 2, v 3, v 2 + v 4, v 5, v 6, v 7, v 6 + v 8, v 9, v 10, v 9 + v 11, v 12, v 13, v 12 + v 14]] : Fin 33 → Fin 15 → F) e

private theorem vecFromMask_pullTerm_elem (e : Fin 33) (u : Nat) (q : Fin 15) :
    vecFromMask (pullTerm (elemMat e) u q) =
      vecFromMask u q • vecFromMask (elemBasisMask e q) := by
  unfold pullTerm
  rw [pullMask_elemMat_basis]
  by_cases hb : u.testBit q.val
  · have hvu : vecFromMask u q = 1 := by simp [vecFromMask, hb]
    simp [hb, hvu]
  · have hvu : vecFromMask u q = 0 := by simp [vecFromMask, hb]
    simp [hb, hvu, vecFromMask_zero]

theorem vecFromMask_pullMask_elemMat (e : Fin 33) (u : Nat) :
    vecFromMask (pullMask (elemMat e) u) = elemPullVec e (vecFromMask u) := by
  unfold pullMask
  iterate 14 rw [vecFromMask_xor]
  simp only [vecFromMask_pullTerm_elem]
  generalize vecFromMask u = v
  funext r
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecFromMask_elemBasisMask]
  fin_cases e <;> fin_cases r <;>
  · dsimp only [elemBasisBit, elemPullVec, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    ring

theorem pfaffianVec_elemPullVec (e : Fin 33) (v : Fin 15 → F) :
    pfaffianVec (elemPullVec e v) = pfaffianVec v := by
  have hTwo : (2 : F) = 0 := rfl
  fin_cases e <;>
  · dsimp only [pfaffianVec, elemPullVec, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons]
    ring_nf
    simp [hTwo]

theorem pfaffianBool_pullMask_elemMat (e : Fin 33) (u : Nat) :
    pfaffianBool (pullMask (elemMat e) u) = pfaffianBool u := by
  have h := pfaffianVec_elemPullVec e (vecFromMask u)
  rw [← vecFromMask_pullMask_elemMat, pfaffianVec_vecFromMask, pfaffianVec_vecFromMask] at h
  cases hL : pfaffianBool (pullMask (elemMat e) u) <;>
    cases hR : pfaffianBool u <;> simp [hL, hR] at h ⊢

def applyElemSeq (seq : List (Fin 33)) (m : Nat) : Nat :=
  seq.foldl (fun acc e => withNatVal (pullMask (elemMat e) acc) fun next => next) m

theorem applyElemSeq_nil (m : Nat) : applyElemSeq [] m = m := rfl

theorem applyElemSeq_cons (e : Fin 33) (seq : List (Fin 33)) (m : Nat) :
    applyElemSeq (e :: seq) m = applyElemSeq seq (pullMask (elemMat e) m) := by
  simp [applyElemSeq, withNatVal_eq]

theorem applyElemSeq_append (sA sB : List (Fin 33)) (m : Nat) :
    applyElemSeq (sA ++ sB) m = applyElemSeq sB (applyElemSeq sA m) :=
  List.foldl_append

theorem applyElemSeq_lt (seq : List (Fin 33)) {m : Nat} (hm : m < 32768) :
    applyElemSeq seq m < 32768 := by
  induction seq generalizing m with
  | nil => exact hm
  | cons e rest ih =>
    rw [applyElemSeq_cons]
    exact ih (pullMask_lt (elemMat e) m)

theorem applyElemSeq_xor (seq : List (Fin 33)) (mA mB : Nat) :
    applyElemSeq seq (mA ^^^ mB) = applyElemSeq seq mA ^^^ applyElemSeq seq mB := by
  induction seq generalizing mA mB with
  | nil => rfl
  | cons e rest ih =>
    simp only [applyElemSeq_cons, pullMask_xor]
    exact ih _ _

theorem applyElemSeq_zero (seq : List (Fin 33)) :
    applyElemSeq seq 0 = 0 := by
  induction seq with
  | nil => rfl
  | cons e rest ih =>
    simp only [applyElemSeq_cons, pullMask_zero]
    exact ih

theorem pfaffianBool_applyElemSeq (seq : List (Fin 33)) (m : Nat) :
    pfaffianBool (applyElemSeq seq m) = pfaffianBool m := by
  induction seq generalizing m with
  | nil => rfl
  | cons e rest ih =>
    rw [applyElemSeq_cons, ih, pfaffianBool_pullMask_elemMat]

theorem hasMaskWedgeCover_of_applyElemSeq {r : ℕ} (seq : List (Fin 33)) {S : List Nat}
    (hcov : HasMaskWedgeCover r (S.map (applyElemSeq seq))) :
    HasMaskWedgeCover r S := by
  induction seq generalizing S with
  | nil =>
    simpa [applyElemSeq_nil] using hcov
  | cons e rest ih =>
    have hmap : S.map (applyElemSeq (e :: rest)) =
        (S.map (pullMask (elemMat e))).map (applyElemSeq rest) := by
      simp [List.map_map, Function.comp_def, applyElemSeq_cons]
    rw [hmap] at hcov
    exact hasMaskWedgeCover_of_pullMask (elemMat_mul_inv e) (ih hcov)

private theorem testBit_zero_elemSwap (p : Fin 15) (m : Nat) :
    (pullMask (elemMat ⟨p.val, by omega⟩) m).testBit 0 = m.testBit p.val := by
  have hv := congrFun (vecFromMask_pullMask_elemMat ⟨p.val, by omega⟩ m) 0
  fin_cases p <;>
  · dsimp only [elemPullVec, vecFromMask, Fin.isValue, Fin.val_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.head_cons] at hv
    cases hL : (pullMask _ m).testBit 0 <;> cases hR : m.testBit _ <;> simp [hL, hR] at hv ⊢

def firstElimSeq (lo : Nat) : List (Fin 33) :=
  (if lo.testBit 5 then [⟨15, by omega⟩] else []) ++
  (if lo.testBit 6 then [⟨16, by omega⟩] else []) ++
  (if lo.testBit 7 then [⟨17, by omega⟩] else []) ++
  (if lo.testBit 8 then [⟨18, by omega⟩] else []) ++
  (if lo.testBit 1 then [⟨19, by omega⟩] else []) ++
  (if lo.testBit 2 then [⟨20, by omega⟩] else []) ++
  (if lo.testBit 3 then [⟨21, by omega⟩] else []) ++
  (if lo.testBit 4 then [⟨22, by omega⟩] else [])

def firstElimDelta (lo : Nat) : Nat :=
  (applyElemSeq (firstElimSeq lo) lo) >>> 9

def checkFirstElimSeq : Bool :=
  allRange 0 512 fun lo =>
    ((List.range 6).all fun r =>
      applyElemSeq (firstElimSeq lo) (1 <<< (9 + r)) == (1 <<< (9 + r))) &&
    (!lo.testBit 0 ||
      withNatVal (applyElemSeq (firstElimSeq lo) lo) fun img =>
        ((img >>> 9) < 64) && (img == (1 ^^^ ((img >>> 9) <<< 9))))

theorem checkFirstElimSeq_ok : checkFirstElimSeq = true := by decide +kernel

private theorem mask_lo_hi_split {m : Nat} (hm : m < 32768) :
    m = (m % 512) ^^^ ((m >>> 9) <<< 9) ∧ m % 512 < 512 ∧ (m >>> 9) < 64 := by
  refine ⟨?_, Nat.mod_lt _ (by omega), ?_⟩
  · apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_xor]
    change m.testBit k = ((m % 2 ^ 9).testBit k != ((m >>> 9) <<< 9).testBit k)
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    by_cases hk : k < 9
    · have hnot : ¬ (k ≥ 9) := by omega
      simp [hk, hnot]
    · have hge : k ≥ 9 := by omega
      have hsub : 9 + (k - 9) = k := by omega
      simp [hk, hge, hsub]
  · omega

private theorem hi_six_bit_decomp {hi : Nat} (hhi : hi < 64) :
    (hi <<< 9) =
      (if hi.testBit 0 then 1 <<< 9 else 0) ^^^
      (if hi.testBit 1 then 1 <<< 10 else 0) ^^^
      (if hi.testBit 2 then 1 <<< 11 else 0) ^^^
      (if hi.testBit 3 then 1 <<< 12 else 0) ^^^
      (if hi.testBit 4 then 1 <<< 13 else 0) ^^^
      (if hi.testBit 5 then 1 <<< 14 else 0) := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 15
  · interval_cases k <;> simp [Nat.testBit_shiftLeft, Nat.testBit_xor, testBit_ite_single]
  · have hlt : hi <<< 9 < 32768 := by change hi * 512 < 32768; omega
    rw [testBit_false_of_lt_pow (n := 15) hlt (by omega)]
    have hne : ∀ b : Nat, b < 15 → (b == k) = false := fun b hb => beq_eq_false_iff_ne.mpr (by omega)
    simp [Nat.testBit_xor, testBit_ite_single, hne 9 (by omega), hne 10 (by omega),
      hne 11 (by omega), hne 12 (by omega), hne 13 (by omega), hne 14 (by omega)]

theorem firstElimSeq_spec {m : Nat} (hm : m < 32768) (hbZ : m.testBit 0 = true) :
    let lo := m % 512
    let hOut := firstElimDelta lo ^^^ (m >>> 9)
    hOut < 64 ∧ applyElemSeq (firstElimSeq lo) m = (1 ^^^ (hOut <<< 9)) := by
  obtain ⟨hsplit, hlo, hhi⟩ := mask_lo_hi_split hm
  have hloZ : (m % 512).testBit 0 = true := by
    change (m % 2 ^ 9).testBit 0 = true
    rw [Nat.testBit_mod_two_pow]
    simp [hbZ]
  have hlo_chk := allRange_ok _ 512 0 checkFirstElimSeq_ok (m % 512) (Nat.zero_le _) hlo
  dsimp only at hlo_chk
  simp only [withNatVal_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hlo_chk
  obtain ⟨hhigh, hlow_or⟩ := hlo_chk
  have hlow : firstElimDelta (m % 512) < 64 ∧
      applyElemSeq (firstElimSeq (m % 512)) (m % 512) = (1 ^^^ (firstElimDelta (m % 512) <<< 9)) := by
    rcases hlow_or with hfalse | hok
    · rw [hloZ] at hfalse; cases hfalse
    · exact hok
  have hpHi : applyElemSeq (firstElimSeq (m % 512)) ((m >>> 9) <<< 9) = ((m >>> 9) <<< 9) := by
    conv_lhs => rw [hi_six_bit_decomp hhi]
    iterate 5 rw [applyElemSeq_xor]
    have hr : ∀ r < 6, ∀ cond : Bool,
        applyElemSeq (firstElimSeq (m % 512)) (if cond then 1 <<< (9 + r) else 0) =
          if cond then 1 <<< (9 + r) else 0 := by
      intro r hrLt cond
      cases cond
      · simp [applyElemSeq_zero]
      · simp [hhigh r hrLt]
    rw [hr 0 (by omega), hr 1 (by omega), hr 2 (by omega), hr 3 (by omega),
        hr 4 (by omega), hr 5 (by omega), ← hi_six_bit_decomp hhi]
  refine ⟨xor_lt_sixty_four hlow.1 hhi, ?_⟩
  conv_lhs => rw [hsplit]
  rw [applyElemSeq_xor, hlow.2, hpHi, Nat.xor_assoc]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro k
  simp [Nat.testBit_xor, Nat.testBit_shiftLeft]

def tailElemSeq : Fin 64 → List (Fin 33) :=
  ![[],
    [23],
    [24],
    [23, 31],
    [25],
    [23, 32],
    [24, 32],
    [23, 31, 32],
    [26],
    [23, 29],
    [24, 29],
    [23, 29, 31],
    [25],
    [23, 29, 32],
    [24, 29, 32],
    [23, 29, 31, 32],
    [27],
    [23, 30],
    [24],
    [23, 30, 31],
    [25, 30],
    [23, 30, 32],
    [24, 32],
    [23, 30, 31, 32],
    [26, 32],
    [23, 29, 30],
    [24, 29],
    [23, 29, 30, 31],
    [25, 30],
    [23, 29, 30, 32],
    [24, 29, 32],
    [23, 29, 30, 31, 32],
    [28],
    [23],
    [24, 30],
    [23, 31],
    [25, 29],
    [23, 32],
    [24, 30, 32],
    [23, 31, 32],
    [26, 30],
    [23, 29],
    [24, 29, 30],
    [23, 29, 31],
    [25, 29],
    [23, 29, 32],
    [24, 29, 30, 32],
    [23, 29, 31, 32],
    [27, 29],
    [23, 30],
    [24, 30],
    [23, 30, 31],
    [25, 29, 30],
    [23, 30, 32],
    [24, 30, 32],
    [23, 30, 31, 32],
    [26, 30, 32],
    [23, 29, 30],
    [24, 29, 30],
    [23, 29, 30, 31],
    [25, 29, 30],
    [23, 29, 30, 32],
    [24, 29, 30, 32],
    [23, 29, 30, 31, 32]]

def checkTailElemSeq : Bool :=
  (List.finRange 64).all fun h =>
    withNatVal (applyElemSeq (tailElemSeq h) (1 ^^^ (h.val <<< 9))) fun r =>
      (r == 1) || (r == 513) || (r == 16897)

theorem checkTailElemSeq_ok : checkTailElemSeq = true := by decide +kernel

private theorem exists_set_bit_of_pos {m : Nat} (hmZ : m ≠ 0) (hm : m < 32768) :
    ∃ p : Fin 15, m.testBit p.val = true := by
  by_contra hnone
  push Not at hnone
  apply hmZ
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.zero_testBit]
  by_cases hk : k < 15
  · exact eq_false_of_ne_true (hnone ⟨k, hk⟩)
  · exact testBit_false_of_lt_pow (n := 15) hm (by omega)

/-- Symplectic pivot normalization of any nonzero fifteen-bit mask `m < 32768` via a sequence of
elementary steps in `elemMat`, preserving `pfaffianBool` on all companion masks. -/
theorem exists_norm_elemSeq {m : Nat} (hmZ : m ≠ 0) (hm : m < 32768) :
    ∃ seq : List (Fin 33),
      let r := applyElemSeq seq m
      r = 1 ∨ r = 513 ∨ r = 16897 := by
  obtain ⟨p, hp⟩ := exists_set_bit_of_pos hmZ hm
  let eSwap : Fin 33 := ⟨p.val, by omega⟩
  let mOne := pullMask (elemMat eSwap) m
  have hmOne_lt : mOne < 32768 := pullMask_lt _ m
  have hmOne_bZ : mOne.testBit 0 = true := by
    dsimp only [mOne, eSwap]
    rw [testBit_zero_elemSwap p m, hp]
  obtain ⟨hhOut_lt, hmTwo_eq⟩ := firstElimSeq_spec hmOne_lt hmOne_bZ
  let seqOne := firstElimSeq (mOne % 512)
  let hIdx : Fin 64 := ⟨firstElimDelta (mOne % 512) ^^^ (mOne >>> 9), hhOut_lt⟩
  let seqTwo := tailElemSeq hIdx
  refine ⟨([eSwap] ++ seqOne) ++ seqTwo, ?_⟩
  change applyElemSeq (([eSwap] ++ seqOne) ++ seqTwo) m = 1 ∨ _
  rw [applyElemSeq_append, applyElemSeq_append]
  have hSwap : applyElemSeq [eSwap] m = mOne := by simp [applyElemSeq, withNatVal_eq, mOne]
  rw [hSwap, hmTwo_eq]
  have hok := checkTailElemSeq_ok
  simp only [checkTailElemSeq, withNatVal_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
  rcases hok hIdx (List.mem_finRange hIdx) with (h1 | h2) | h3
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)

theorem hasMaskWedgeCover_three_single {m : Nat} (hm : m < 32768) :
    HasMaskWedgeCover 3 [m] := by
  by_cases hmZ : m = 0
  · subst hmZ
    exact hasMaskWedgeCover_mono hasMaskWedgeCover_zero_singleton (by omega)
  · obtain ⟨seq, hcanon⟩ := exists_norm_elemSeq hmZ hm
    refine hasMaskWedgeCover_of_applyElemSeq seq (S := [m]) ?_
    simpa using (hasMaskWedgeCover_canonical_single _ hcanon).2.2

theorem hasMaskWedgeCover_two_of_pfaffian_false {m : Nat} (hm : m < 32768)
    (hpf : pfaffianBool m = false) : HasMaskWedgeCover 2 [m] := by
  by_cases hmZ : m = 0
  · subst hmZ
    exact hasMaskWedgeCover_mono hasMaskWedgeCover_zero_singleton (by omega)
  · obtain ⟨seq, hcanon⟩ := exists_norm_elemSeq hmZ hm
    have hpfR : pfaffianBool (applyElemSeq seq m) = false := by
      rw [pfaffianBool_applyElemSeq, hpf]
    refine hasMaskWedgeCover_of_applyElemSeq seq (S := [m]) ?_
    rcases hcanon with h1 | h2 | h3
    · simpa [h1] using hasMaskWedgeCover_mono
        ((hasMaskWedgeCover_canonical_single _ (Or.inl h1)).1 h1) (by omega)
    · simpa [h2] using (hasMaskWedgeCover_canonical_single _ (Or.inr (Or.inl h2))).2.1 h2
    · rw [h3] at hpfR
      exact absurd hpfR (by decide)

/-! ### All-rank-six plane table (`2,880` masks in `Sp₆(𝔽₂)`) and five-wedge plane theorem -/

private def spPlaneMaskChunkAt (q : Nat) : Nat :=
  if q < 12 then
    (if q < 6 then (if q < 3 then (if q < 1 then 0xe540e500e4c0e480df60df00dee0de80dd40dd00dcc0dc80d7e0d720d680d640d5c0d520d480d460d360d340d260d240d1e0d1c0d0e0d0c0cfe0cf00cea0ce40cdc0cd00cca0cc60cae0cac0ca60ca40c9e0c9c0c960c940c740c720c6c0c6a0c560c520c4e0c4a0bf80bf20bec0be60bd80bd20bce0bc40b9e0b9c0b860b840b3e0b3c0b2e0b2c0afc0af20ae80ae60ade0ad20ac80ac40a8e0a8c0a860a840a7e0a780a6e0a680a5c0a580a4c0a4809fa09f609e809e409da09d409c809c609be09bc09a609a409960994098e098c097e0978096e0968095c0958094c094808f808f608ea08e408d808d408ca08c608ae08ac08a608a4089e089c08960894087c087a086c086a085e085a084e084a07f807f407ea07e607d807d607ca07c4079e079c07860784077c0770076a0766075e0750074a0744071607140706070406be06bc06b606b4067e067806760670065c06580654065005fa05f005ee05e405da05d005cc05c605be05bc05a605a405960594058e058c05780572056e056405580552054c05460536053405260524051e051c050e050c04fe04f804f604f004dc04d804d404d0047c047a04740472045e045a0456045203f403f203ec03ea03d603d203ce03ca03b603b403ae03ac037c037a036c036a035e035a034e034a033e033c032e032c02fc02fa02f402f202de02da02d602d202be02bc02b602b4 else (if q < 2 then 0x1a5e1a5a1a4e1a4a1a3e1a3c1a361a3419d819d219ce19c419b819b619ac19a2199c199a19841982197a1970196c1966193c1930192e1922191619121906190218fc18f218e818e618da18d618c818c4188e188c1886188418761870186e1868185c1858184c1848183a18381832183017d817d217ce17c417b817b417ae17a2179c179a17841782175a1750174e1744173c1730172e1722171417121704170216fc16fa16f416f2165c165816541650163a16381632163015fc15fa15e415e215de15d015cc15c215be15b015aa15a415941592158c158a157415721564156215581556154c154215381536152a1524151c151a150c150a14dc14d814d414d014ba14b814b214b0145e145a14561452143e143c1436143413f813f213ec13e613b813b613ac13a2139e139a13861382137a1370136c1366133e1330132c1322131613121306130212de12da12d612d2127e127812761270123a12381232123011fc11f011ee11e211de11da11c611c211bc11b011aa11a611961192118e118a11781174116e1162115611521146114211381134112a1126111e111a110e110a10fe10f810f610f010ba10b810b210b0107c107a10741072103e103c103610340fb60fb40fae0fac0f7a0f700f6c0f660f5a0f500f4e0f440f160f140f060f040efa0ef40ee80ee60eda0ed60ec80ec40e8e0e8c0e860e840e760e700e6e0e68 else 0x24762470246e2468245c245824542450243a2438242a242823f823f423ea23e623b823b423ae23a2239e239a23862382235e235a234e234a22fa22f422e822e622be22b422a822a2228e228a22862282227e2278226e2268223a2238222a222821fc21f621e821e221de21da21c621c221bc21b221a821a621962192218e218a217e2178216e2168213a2138212a212820f820f620ec20e220ce20ca20c620c220b820b220ac20a6209e209a20962092207c207a206c206a203e203c202e202c1ffc1ff01fee1fe21fde1fda1fc61fc21fbc1fb21fa81fa61f941f901f8c1f881f741f721f641f621f581f561f4c1f421f3a1f361f281f241f1e1f181f0e1f081efe1ef01eea1ee41ed81ed41eca1ec61eae1eac1ea61ea41e9a1e981e921e901e7c1e7a1e6c1e6a1e561e521e4e1e4a1e3e1e3c1e361e341df81df21dec1de61db81db41dae1da21d9e1d9a1d861d821d5a1d501d4e1d441d3e1d301d2c1d221d141d121d041d021cfa1cf41ce81ce61cde1cd21cc81cc41c8e1c8c1c861c841c7e1c781c6e1c681c541c501c4c1c481c3a1c381c321c301bfc1bfa1be41be21bde1bd01bcc1bc21bbe1bb21ba81ba41b961b901b8e1b881b781b741b6e1b621b561b521b461b421b3a1b341b281b261b1c1b181b0c1b081af81af61aea1ae41adc1ad01aca1ac61aae1aac1aa61aa41a9a1a981a921a901a741a721a6c1a6a)) else (if q < 4 then 0x2eec2eea2ee42ee22ed82ed42ece2ec22eba2eb02eae2ea42e9e2e982e962e902e7c2e7a2e742e722e562e522e4e2e4a2e3e2e3c2e2e2e2c2df82df42dea2de62db82db62dac2da22d9e2d9a2d862d822d7a2d702d6c2d662d5e2d502d4a2d442d162d142d062d042cda2cd62cc82cc42cbe2cb42ca82ca22c8c2c8a2c842c822c7e2c782c762c702c542c502c4c2c482c3a2c382c2a2c282bd82bd62bca2bc42bb82bb62bac2ba22b9c2b9a2b842b822b7c2b7a2b6c2b6a2ada2ad62ac82ac42abc2ab62aa82aa22a8c2a8a2a842a822a5c2a582a4c2a482a3a2a382a2a2a2829fc29fa29e429e229de29d429c829c229be29b229a829a429942992298c298a295c2958294c2948293a2938292a292828ec28ea28e428e228d828d428ce28c228b828b228ae28a4289c289a28942892285e285a284e284a283e283c282e282c27fc27fa27e427e227de27d427c827c227be27b027aa27a427962790278e278827782772276e2764275c2752274827462736273427262724271a2718270a270826f826f626ec26e226ce26ca26c626c226ba26b026ac26a6269c26982694269026742672266c266a265e265a26562652263e263c262e262c25d825d625ca25c425b825b425ae25a2259c259a25842582257c2570256a2566255a2550254e2544251625142506250424fa24f424e824e624bc24b624a824a2248e248a24862482 else (if q < 5 then 0x393e3930392c3922391639123906390238de38d238c838c438bc38b638a838a2388c388a38843882387e387838763870385c3858384c384838323830382a382837fa37f037ee37e437da37d437c837c637be37bc37a637a437923790378a37883774377237643762375c37563748374237383736372a3724371e3718370e370836fe36f036ec36e236ce36ca36c636c236b836b236ac36a6369c369836943690367c367a366c366a365e365a3656365236363634362e362c35f835f435ea35e635d835d235ce35c4359e359c35863584355e3550354a3544353c3530352e3522351435123504350234fc34f234e834e634be34b434a834a2348e348a34863482347e3478346e3468345c34583454345034323430342a342833d633d233ce33ca337c3370336a3366333c3330332e3322331633123306330232fc32f232e832e632bc32b632a832a2328e328a3286328232763270326e326832323230322a322831f631f031ee31e831b231b031aa31a8317e3174316831623156315231463142313a313431283126311e311a310e310a30fe30f030ec30e230ce30ca30c630c230ba30b030ac30a6309e309a3096309230743072306c306a30363034302e302c2ffc2ff62fe82fe22fde2fda2fc62fc22fbc2fb02faa2fa62f942f902f8c2f882f7e2f722f682f642f582f522f4c2f462f362f342f262f242f1a2f182f0a2f08 else 0x473e473c472e472c471647144706470446fc46fa46f446f246de46da46d646d2467e467846764670465c46584654465045f845f445ea45e645d845d645ca45c4459e459c45864584457c4570456a4566455e4550454a4544451645144506450444be44bc44b644b4447e447844764470445c44584454445041f441f241ec41ea41d641d241ce41ca41b641b441ae41ac417c417a416c416a415e415a414e414a413e413c412e412c40fc40fa40f440f240de40da40d640d240be40bc40b640b43ff43ff23fec3fea3f5e3f503f4a3f443f3e3f303f2c3f223f143f123f043f023ede3ed23ec83ec43ebe3eb43ea83ea23e8c3e8a3e843e823e543e503e4c3e483e323e303e2a3e283dd43dd03dcc3dc83db23db03daa3da83d743d723d643d623d5c3d563d483d423d3a3d363d283d243d1c3d1a3d0c3d0a3cec3cea3ce43ce23cdc3cd03cce3cc23cba3cb03cae3ca43c9c3c9a3c943c923c563c523c4e3c4a3c363c343c2e3c2c3bfa3bf63be83be43bda3bd03bcc3bc63bbe3bbc3ba63ba43b923b903b8a3b883b7e3b743b683b623b563b523b463b423b383b343b2a3b263b1c3b183b0c3b083aec3aea3ae43ae23adc3ad03ace3ac23ab83ab23aae3aa43a9e3a983a963a903a7c3a7a3a743a723a5e3a5a3a4e3a4a3a363a343a2e3a2c39f839f239ec39e639d839d639ca39c4399e399c39863984397c3970396a3966))) else (if q < 9 then (if q < 7 then 0x535e535a534e534a533c5330532e5322531653125306530252fc52fa52f452f252be52bc52b652b4527e527852765270523a52385232523051f851f251ec51e651b851b651ac51a2519e519a51865182517a5170516c5166513e5130512c5122511651125106510250de50da50d650d2507e507850765070503a5038503250304ff44ff24fec4fea4fd64fd24fce4fca4f7c4f704f6a4f664f5e4f504f4a4f444f3e4f3c4f2e4f2c4f164f144f064f044efc4ef24ee84ee64ede4ed24ec84ec44ebe4ebc4eb64eb44e8e4e8c4e864e844e764e704e6e4e684e544e504e4c4e484db64db44dae4dac4d7a4d704d6c4d664d5a4d504d4e4d444d164d144d064d044cfa4cf44ce84ce64cda4cd64cc84cc44c8e4c8c4c864c844c764c704c6e4c684c544c504c4c4c484bf84bf44bea4be64bd84bd64bca4bc44bb64bb44bae4bac4b9e4b9c4b864b844b7c4b7a4b6c4b6a4b5e4b5a4b4e4b4a4afa4af44ae84ae64ada4ad64ac84ac44abe4abc4ab64ab44a8e4a8c4a864a844a7e4a784a6e4a684a5c4a584a4c4a4849f849f249ec49e649d849d249ce49c4499e499c49864984493e493c492e492c48fc48f248e848e648de48d248c848c4488e488c48864884487e4878486e4868485c4858484c484847f847f247ec47e647d847d247ce47c447b647b447ae47ac479e479c47864784477a4770476c4766475a4750474e4744 else (if q < 8 then 0x5d7e5d785d6e5d685d5c5d525d485d465d385d345d2a5d265d1c5d1a5d0c5d0a5cf85cf65cec5ce25cdc5cd05cce5cc25cba5cb85cb25cb05c9e5c9c5c965c945c745c725c645c625c5e5c5a5c465c425c2e5c2c5c265c245bda5bd05bcc5bc65bbc5bb25ba85ba65b965b905b8e5b885b785b725b6e5b645b3a5b365b285b245b1c5b185b0c5b085af85af65aec5ae25adc5ad05ace5ac25a9a5a985a925a905a7c5a7a5a645a625a565a525a465a425a2e5a2c5a265a2459f659f059ee59e859da59d459c859c659bc59b059aa59a659945992598c598a597e597259685964595c5958594c594859385936592a5924591e591a590e590a58fe58f058ec58e258d858d458ce58c258ba58b858b258b0589e589c58965894587c587a586458625856585258465842582e582c5826582457f457f257ec57ea57d857d657ca57c457b857b657ac57a2579c579a57845782577c577a576c576a575e5750574a5744573e5730572c5722571457125704570256de56da56d656d256be56bc56b656b4565c565856545650563a56385632563055d855d255ce55c455b855b455ae55a2559c559a55845582555a5550554e5544553c5530552e5522551455125504550254fc54fa54f454f2545c545854545450543a54385432543053f853f453ea53e653d653d253ce53ca53b853b453ae53a2539e539a53865382537c5370536a5366 else 0x67da67d467c867c667bc67b067aa67a667966790678e678867786774676e6762675c675667486742671a6718670a670866f866f666ea66e466ba66b066ae66a4669c669866946690667c667a66646662664e664a66466642663666346626662465f665f065ee65e865da65d065cc65c665bc65b265a865a665946592658c658a657e65746568656265586556654c6542653a6538652a6528651e651c650e650c64fe64f064ea64e464dc64d864d464d064b864b264ae64a4649e649a64966492647c647a64646462644e644a64466442643664346426642463f863f263ec63e663d663d263ce63ca63b863b663ac63a2639e639a63866382637c637a636c636a633e633c632e632c62fc62f262e862e662de62da62d662d262bc62b662a862a2628e628a62866282627e6278626e6268623a6238622a622861f861f461ea61e661b861b461ae61a2619e619a61866182615e615a614e614a60fa60f460e860e660be60b460a860a2608e608a60866082607e6078606e6068603a6038602a60285ffa5ff05fee5fe45fbe5fb25fa85fa45f945f905f8c5f885f585f525f4c5f465f3a5f345f285f265f1e5f185f0e5f085efe5ef05eec5ee25ed85ed45ece5ec25e9a5e985e925e905e745e725e645e625e5e5e5a5e465e425e2e5e2c5e265e245dfa5df65de85de45dd45dd05dcc5dc85dbe5db05daa5da45d965d925d8e5d8a)) else (if q < 10 then 0x731673127306730272fa72f472e872e672de72da72d672d272be72b472a872a2728e728a7286728272767270726e726872327230722a722871d671d271ce71ca717c7170716a7166713c7130712e7122711671127106710270fc70f270e870e670bc70b670a870a2708e708a7086708270767070706e706870327030702a70286ffa6ff66fe86fe46fbe6fb06faa6fa46f946f906f8c6f886f7e6f746f686f626f586f566f4c6f426f1a6f186f0a6f086ed86ed46eca6ec66eba6eb06eac6ea66e9e6e986e966e906e6c6e6a6e646e626e5e6e5a6e466e426e366e346e266e246dfa6df06dee6de46dd46dd06dcc6dc86dbe6db26da86da46d966d926d8e6d8a6d786d746d6e6d626d5c6d566d486d426d3a6d386d2a6d286d1e6d1c6d0e6d0c6cfe6cf86cf66cf06cdc6cd06cca6cc66cb86cb26cac6ca66c9c6c9a6c946c926c6c6c6a6c646c626c5e6c5a6c466c426c366c346c266c246bf46bf26bec6bea6bd86bd26bce6bc46bb86bb46bae6ba26b9c6b9a6b846b826b5e6b5a6b4e6b4a6b3e6b3c6b2e6b2c6afc6afa6af46af26ade6ad26ac86ac46abe6ab46aa86aa26a8c6a8a6a846a826a5c6a586a4c6a486a3a6a386a2a6a2869d869d669ca69c469b869b669ac69a2699c699a69846982697c697a696c696a68da68d668c868c468bc68b668a868a2688c688a68846882685c6858684c6848683a6838682a6828 else (if q < 11 then 0x7cde7cd27cc87cc47cbe7cb47ca87ca27c8c7c8a7c847c827c547c507c4c7c487c327c307c2a7c287bfc7bf67be87be27bde7bd07bcc7bc27b927b907b8a7b887b7e7b727b687b647b387b367b2a7b247b1c7b187b0c7b087adc7ad07aca7ac67ab87ab27aac7aa67a9e7a987a967a907a6c7a6a7a647a627a567a527a467a427a3e7a3c7a267a2479fc79f079ee79e279de79d479c879c279b279b079aa79a879967994798e798c79787972796e7964795c7958794c7948793a793679287924791e791a790e790a78fe78f878f678f078d878d478ca78c678ba78b078ac78a6789c789a78947892786c786a786478627856785278467842783e783c7826782477fc77f077ee77e277de77d477c877c277927790778a7788775c77527748774677387734772a7726771e7718770e770876fe76f076ea76e476b876b276ae76a4769c7698769476907674767276647662764e764a76467642763e763c7626762475fc75f675e875e275de75d075cc75c275b275b075aa75a875967594758e758c757e7578756e756875587552754c7546753a753475287526751c751a750c750a74f874f674ea74e474dc74d874d474d074ba74b074ae74a4749e749a749674927474747274647462744e744a74467442743e743c7426742473f473f273ec73ea73b673b473ae73ac737a7370736c7366735e735a734e734a733e7330732c7322 else 0x7fd67fd27fce7fca7fb67fb47fae7fac7f7c7f7a7f6c7f6a7f5a7f507f4e7f447f3c7f307f2e7f227f147f127f047f027efc7efa7ef47ef27eda7ed67ec87ec47ebc7eb67ea87ea27e8c7e8a7e847e827e547e507e4c7e487e327e307e2a7e287df47df27dec7dea7d5e7d507d4a7d447d3e7d307d2c7d227d147d127d047d02))))
  else 0

def spPlaneMaskAt (idx : Nat) : Nat :=
  (spPlaneMaskChunkAt (idx / 256) >>> (16 * (idx % 256))) % 65536

private def spPlaneMatChunkAt (q : Nat) : Nat :=
  if q < 23 then
    (if q < 11 then (if q < 5 then (if q < 2 then (if q < 1 then 0xe227f9571c21204073e3c5b00b1c221080b383322ea6283322e2e281b22c0e283320c0e2e107080839507445d6810344047f50359047630f08081d50744597d50744057f1050d057d61a045c1d61b045c1971f045c1d61b04581d507445d6e107495d6d50744056520b04083d506445d6e21b095c1810344046eed7f567ef1060c083521b045c1520b04081521b04581d506445c1d507445c1d507445819507445c1e107080c1e10708081e10749581e107495c1f1050d5c1f1050d581b1050d5c1e105095c1d64744062570e04072e9064d447cd011d456833b6e2c7565f44077e9050d447833b6e307974644cc1974744cc1974744c81cd011d447632f086c27b2d3a09bc64f448c1d21b04dc181d36e2cc474644073fd07494464647448e2565f4ff0a474744073f6b1b77d2de77cd70a474644cc1474744cc1474744c814647448c1565e44dc1565f44dc1561a04dc1561b04dc1d6e74e88b6ee74ea4b7bb64bcce564f44063565f44df67bb48bf4ef3a5b209b561b040778313449e6831344066474744cf247474407283ba6cbced64744063dd010d1d14647440638102040838101080838101080438102040438103040838301080818301080c1c102040428303040818302040818302040c1c20204081c10204083c10108083c202040838103040428102040c283020404281020c0428102040428101080c24302040814302040c1810108042c1020c08181020c0c181020c0818103080818101080c1c1010808181010c0818101080818102040c1c10204081810304081810204081 else 0x524f04083534a04042f2c50d5c183636e2ecf3a50df6b560b44067570e44df6f3a50d5abd7276d2be570f44076570f44df6e2a7080bbd72c2df8a471204063c2ad880bbdd048d70ad7276df8ad7876770a570f4ff0add07cd70afac39a0b9465744cc1461204cc1f79565076560b449c1570f44d81570e44dc1570f44dc1560b449e6b7756b7e647122626b6fb20e88b570f44db7570f440778331cc0ed7b03b32c76fb20e2e9f3b50e5e9d90191244e3c570073ae23a85e0d7276dfb47ac3ba09b570f4f2bcdd07cd29c46120407383bbce16c8319e6244fac39a0bb4f322e2e2edb22c0e24f320c0e2834b0404381038808b81038824b834b04083c24f0404283ab880ab83ab88a6b834a04083834b040c1c24f04081834b04081834a040818103882c24247040818321088c2838b08042c2cd0c0818321080a383c90c0c183c90c081838b080c1838b08081c28f0808183ca0c081814b040c1c14f04081814b04081814a04081834b040c2834b0404283c90c042814b04042c24f04083834a04042c14f04083c28f08083831204063815b048a3815b040638312048a38313040631f276df8a815a040639d07cd70a8312048c18313048c1c21204cc183322e88be907886c2970f44d81e90788642970f44dc183d1aea6281f90c0e281712c0e283d1ae2e2c29f3bf73c1af080b3970f44df61ef7495fee23216e8b81598e88b83122626b83b20e88b815a0ea4b7e6afeb77e22b880b383b18e88b83b20e2e9e3c5b00b3c22108cc28392248a342e318093955f44dc1eaa7886c21ef749f97) else (if q < 3 then 0x73137806681794986fc16d4d2fa352f5cdfb4e02040e26e02062e2d6aa0f70a97ff0a5cfd903445d183b169bcec90744191cd0204491e1021c083d1011c083e2022c083e1021c04363023c08173033808162022c08163023c0c1e1021c0c263023c042e1021c042e1021404283030b34ea1021c083e20224081f1031804281010d1c6a3023c081e2022c081f20328081f1031808353013c081a1021c042f2032808381010d1c1d5011d5c1d5011d581d1011c081e1021c0c1e1021c081f10318081a1021c081e102140c1e10214081f10314081a10214081e1a2240bb670d08c81f90749456cd0744456cd07445875f4744d47cd0759447cd0744447e1a22c0bba9a23e0bbe90354447474dafcaaccd76a447c1a23eec2b90749447817b09be183512d066d906044c2f9060c442d90604442474119cc147411dcc147411dc818d0744447c1a23e0bbf34c29cc1c1a23ee7bf34c29c81570138c8156513ddc1f907494477cb1aef6bd473935fe83512d06783512d9a757512d06783d28b365e1221c0bb817b093afa9221c0bbc122060bbf6abc750ad6a9cf70ad6a9cf58a83bb29bcecd07441d1d90604091dd0344591d657445819757445c1d656445c1d657445c1c1038808be100c95df8102cc34e534b040838101cc0cee3f7495ee8101cc34e534a04083534b040c1524f04081534b04081534a0408183034404772cd0c081e2870808373c90c081638b08081c507cd68c83636e2e773ca0c081d14b040c1d54b045c1d14b04081c54f444c1534b040c2534b04042e287080c1e28708081 else (if q < 4 then 0x8102893c883028b348f67bbb7f683a2a134883212d9c683038f24cf2e3180bde7276df8681da0d2c1e2b21ce7ae2b21c0fa81da0d28183d30b8cd83312d987dd01d824367027c3c183da2fa6383d30b363970f782c183d30bba34b0f44c46fef3db0c6dd01d824afd03d824a83b90b0c6fd03d40c6c2123e27b57017c3ce56016c3c157017c381ed038865257017c3c1e2b21ce83c2123eec942a70a08f7ff9cf289811327363dd01d8289c2af0a08d83fa0f2897ff9cf24383fa0f2434ff50fe83c2af0a3c2d559cf8cafe33e80f583710d1e67ff9cf0cac26f0608f837a0724a83fa0f24ac2af0a08f83d30b36ee3d7cb56ef90694085fec3db0fae1051c083d1061c083d50759057e1051c043630d3c081730d38081810349047630d3c0c1d61b285c1f503541c6e1051c042e107140428301cb34ea1051c083810349046f10518042d507595d6a30d3c081e2092c081630dfc0fed61b3eb7b530e3c081d61b3e5bbe10754057d507595c1d5065d5c19507595c1d50759581e1051c0c1e1051c081f10518081a1051c081f503541c1e10714081e10754581e107545c1dd06040d25f4644d47cd0119447cd0644447833b432c7ed0508483621b09dc1dd0604443dd011848333476dcc1ad035445746477a8ffd387ae0b3e3476d073ded7d8d3e835b699c1474759cc147465dcc1c9011d446c90744446837847244cd02040d281504f16ccd0204452e3476dcc1d6477a73fe3476dc8156ef782df565f79dc1fb3b702c7f90509447fae3932c7d477535fe81d8cd2c7f9050c091d47753a7e else 0x8169cf263a1059c09d8329ebb63ce757b478e1029c09d9627595f34b232bb63f6757bd9f8301432cff6757b7e946921c07be2951c07b8340ed1eb83416d06bde47f973ea30dbc0bff6c57b5368f0f44c47f6757b7f6f6757ba768103cd28cd1069c09d8103c124c7f6eeef6747923e263fa23a8d4283a3cd2ac43038f24c81d94d2c1d9019c08fe2b51c0fa81d94d28183516904fdd07d8283dd07d8243ed07d414383d1efa63dede5f57eed07cd70650fb3f0fa4be318b6fd7277aa4a4be3180afd6ee9d5bfd9019c3c2f903941c2d9019c342d5b77a5bf570f78281f90394087570f782c1570e7c3c1d787702c1d7877028183d3652c183f9cf289d9019c3cd7b03b408783d8e52ef83facf18583f9cf24383facf14383f9cf283d3ea9a0878159cf8ca837bc724a83f9cf24a83f9cf0cad7277a2a3d7277aa63d727595e383facf0c66f875e2ef81f3eb0c6f90394085955dc1f448101852cfd5039d5cbd5039d70b81018510f83ab8d1ebc24f3afc2834a2fa4372232809f8102893c768b22eaf3e107d4543810289207834b29b81c24f39fc1834b29bc1834a2dac1e1059c09fd101857db834b29bee6feddde6ff2e3180bfd5049958ef2d31807ff2e318f7fe107d40d681008d28683e3078ce6e5deae6fc24f3a0bfe10794097834a2fa6a834a2daeae1059c09d834b29bafdd4b04543d50381719c24f3a0bd834a2faa983232bb63c2323e2f2de3b3ebf9810381245e2921c07bfb8749e6f630d7c07f630dbc0bfaf017cc7fc24f39ffe4f0f44d874f0f44c4781038124c83a9a1364))) else (if q < 8 then (if q < 6 then 0xfae39a0857ff16dacad726445e377d94d2cad477445e3561b1eb5bf9051a0856f87aceaf8371e80ca8371e824a83f3e824a83d9682cae1021608b81020e08b81020e24b83e98e08b4ba21c0ab83a22e0ab83a22ea6b83c3a80ab83412c0c1c2413c08183412c08183c3a80a981020e2c283a22eac28322048c283822c0428322048638322040a3c28234081816b040a383822c0c183822c081c2823c08183c3280818341aea6bc2823c0428341ae0ab83c32808343821c0c143821c08143c31808142821c08183c3a8ac26b223e0a383c328042c2823c083831108063c2a234cf1c2a2340b17ea9f4b718311088c1cd075e2c7870109dc15f475ebc7e1a22e0b36aa23ee7b6aa23e0bb83bb24883e9021e6c2ded1e137e83f1ae26b83f1a826b837b040e2817b04862817b040e2e2a2160b18353a82e2c1a23c0b3817b280e24aa21c0bbe122160b3817b04883e222260b383b38888be22226cc2e2222ecc2c22204cc2c2220ccc2e1221e0b32e2eeef73e2222e0b3e2222ec7381d90c0638353a82e983f3248834aa21cec2c122040b383918e262c222040b3c22204c73833b88a62833b882e281bb080e2c2220c0b34fb21ca83a1059c09f534b29beefa23a80b74fb21c0ea4fb23e86a4fb23e2eafa23a80b58100c93c7f106940975f939a1eb47921c06be503886d2a10794097834169bc183416dac1c101852cfd1069c09f8103cd30ada21a80bde1029c09f8101c528e834169bee7a23a8095f507941d28103cd286e102d45568103cd3068341ef0ea81694d2ea534b29bc181694d86a else (if q < 7 then 0x817a0eae2e9059e09bc16f040b3c16f0b373c1923c0738373a8262c1613c0b383d1a82e2e3c5a60b383122eac9833204883833108883968f5cdc1d7ca589c1831b8826bd78b5c9c18373a826b8373a88ab83122e26b83122e8abe0c7ae0b38371280e183fa248839e87f570a8132040e283920e2628332040e28332048628131080e28393882628331080e2833108862d5074e5cbd501563cb6fe74ee4bd5074e70bd5074e2d7f1050e097630f35fc1d5074e717d6b67f5fa83c368aab83c36806bd6b67fb7ad737445b4d61b29ec1834a6cbc1d61b29e81e1071609f81014228e834a6cbee81014210ef1050e5c2dba7aef42db87ac5c2532f045c2e3e7495af9507535cbd5065260e81014210ac24ebc0bf4ba59c0b583c36806af1050f54343859c09fd737445a2553f44da2d7974e722d654ce5cbd7976d07ec5005a345c5005e24583c368ac1a32f0a097832accb63c23f882f2d61b3f5fa6b2d3e09fd61b3fb7af1050f0d54f013dc4783294228e4f00fa3c781004e24cd6b67f5ed832b44846533f04583db17aef49e3772f0e6d5074e5dcc1004f24cc2fc4f24ce9051e0877ae3ba087833b44847d477448d78371e8243d9071a08fe2b7080fa6ee77a5bfded7e657e835b682c1e61b3f6f68371e8289d76b045e3fae39a1c283136eacc457744ca2c2e3b4087ded7cd84ad43a045e3e61b246c1fae39a087f9051a0877e6dedfab570f053c1c9074e6cc6799493c177d94d2c177d94d28183996c3c1da619a08f83d9682c183d968281d726445f48151682c177d94d28b8373682a1 else 0xd6574e5cb83896c06fd42b045a2c507de2459627449339627445f3552b449f3d503ce71981c36806b5b610d867d5e67f5fa8103ce309d614ff5fa83416806bd14b29bc1c54f78bc1f2298e5c2479236263522b045c28101c2284523b040d6b3d50de818103ce14c8103ce24c6f32162e1c2c38fd4cc1038f14cc1038f24ce9029e0876fb92f0c6dd07c7243e9029e1477bbdaff6ad9019a08ff3b50d5ea7bbdaf5eaad039a5d28351682c1c251782c183516828183bbe40c6f9039a1c2d43b045e3f9039a14257fb5b9def904da1df4be3140affb4a9a085f9039a0877cb16dfab7f9dedfabfb4a9a0878393ce2657b03ba087e2a7160a5d727448d7d7876d2c1e6757f6f67b2dafd237b2daf5e3d727445f483f9e8243dbca9a08f7b2daf5f4d476445e3e9029e085f9039a085f9039a1c5456744ce3b685747c1d727445e3d72744d238351682ca7bbdaff574b611c0a783f9e80cae1079608b81018e08b81018e24b83ea0e08b4ba51c0ab83a9ae0ab83a9aea6b834b28083c24f38081834b280c1834a2c081834b2808181018e2c283a9aeac28323048c283892c0428323048638323040a3c28f34081816a040a383892c0c183892c081c28d3c08183c928081c24f3bf7e814b280c1834a2e0ab814b28081c24f3808343851c081c24f3bf43834a2eac2834b280c2834b2804283c928042c28d3c08383b9080e183b2240e183920e8abf6193697b4232040d283fa248a1c2af340b183b90888383120c0637ff9ebb6e8173a826b83b224883ad019a7d2b903932c7e347ae0b38373a8ac9)) else (if q < 9 then 0x81f9cf24a83f16daca83f3e724a83d94d2caded7f956b83f0edacce9050f4c5d4777aa63d6e77afd6f399553c183f3eb14683f3eb0c6c1020e2c2d2411c08183010d1c181030b343c1020e08ba1021608b81030b34ef1031734e6ba22e0aba3a21c0ab81030734e73c3a80abf2c318083e5074e6c753412c08173c3a80a94b22040a34b2204863e2821c083d96b040a363822c08163822c0c162823c08173c328081834183beb83c327343e2821c04273c328083f2c318081a3821c081e2821c0c1e2821c081f2c314081a3223e0a383c32734ee28214081e2a214e7b57113d063dd7b040e2e2a2140bbe2a21ce7ba9a23c0b357013ddf6e2a21c0bbc2a236e7b471108063c2a2360bb6d7b3f0e28ee77a4478d075e2c7461108cc18f3744447c2a23ee7b89a22e0b3c2a23e0bbdd035f70a56012d9c157013dd81570139dc157013ddc1d7c3a85fef73b952e2c2220e0b9c2220eef983992b96383b3af1694a2204cc2ce3744447e2abdcee557013d0776a222e0b3f34c9809be2a214ec2e2a21cec2cfe76a447c2a23eec28922040b3c2dccd2c74a22040b383b3af16cdbe62a442f34c2acc281bb29bcee222240b9d6b98e5cbd467445a2e102df543d6b98e70bd504ce5cb4fb2140ea67121626acdb23c0ead6b9bf5faa1058a09f83c96806b6f32340e9c54f6bf2ee1029e5c283416cbc1c28dbc0bd83cae4966523b04543a107cb543532e045c2d8e7ac5c2c101833cb962744cd7522b04097d1068609f8101c238a8101c210a8103c230af239cf543f2c50f5438363e826ac28dbc0bf else (if q < 10 then 0x99019a08ffd03d70ca839b0904efd03d724af9068e087f906937c75701793c1fd03d7243e1321c0fac2de0d2c183da0d2c183da0d28183938f265f6190c05fe2a59c0a5cf274446583da0d04b81d30b363a9a0bb23ed6ec7a593b9039a085f907cb4c5f9068e085fd03db0c5837a2f0ca3e8fdcd431f27445e383da0d2cafd03d7289fe03eb0c6d7211d5e3c2ad3e0878101433cbe107435cbe1074370bc1014210ede3a04543661b08ec1e1050b543730e0dec18101432cfd507535cbd5075370b81014310fe5020e6d2e1050a5c26b2f0a5c2b1050f54395074e5cbd6b64b8ced5015710ed5064b60ee1050b0d681034f286e1050b55681034f306e1070a09f8303cd286f5035f30ad5015710a834bc70eae1050a0978141ef0eaf1051b5431b37445a2a3859c09f838265bc181004f30981004f2456e821e2ea4e823e2ea6e823c0ea630d0a0b7d737595a2dee94960e46821c06b531e2ae6fe1050a095e1050b595a32d3e09ff5a57b7f6f673631f6f741a87f6f67ed57f68101432c49f3f04543832b6f2864b2b4484681034f28c95074e5dc81004f24c81004f14c81794d86bd6a3fe593f6a3541fb81794d2abded7f9f95c2dd4d2cadd061f24342f5cf24a835b452c1ded7f957e835b45281ded7f9afec2e3ba08716d7cb57ef61a0c7c1e61b086c18399493ced6e77aa7f1ae7495bfd6e77a5bfc6d7f94f8fae394087565f782c1d6e77a5a98399493c1c2dd4d2c183d94d2c183d94d281c2e3ba08547476acef83d9632ef83d96392f83d94d04b83d963bcb83d94d28b83f3eb183 else 0xd2669c0a9a32dbe0a3f6d3541c1f6657a7b783d8cd307fd05db0de570f79df683d8cd2c750eb3e0b9e7bd886aaf9039330be2a51c0bbcbbdaf4466fb2240e1c223bdeccca2744446d72770f8ad7877a70a83d8cd2ccdd07d270a83f9ebb6e47120c063c2adbe0bb6fb224883570f79d81f903932c7570f79dc1570e7ddc1d9019734447122eac94f3204883ce3644447368f5cd81368f5cdc18319c124d378b5c9c1f903932ccf7357b2e247122e26b7f3dfb862df613956583f9ebb43cfedea44750eb3e0bbcd32040e267920e2624f32040e24f3204862cd31080e2cefdfb4528319c12448319c1344de3b04543e107cb583e107cb543de3b045838101833cbc2bf39fce83ea2d84b81018310bde3b040d58101832cfc101c210a47d50d07ad2611c0b5e1078a5c2834b05bc1e1078a54283c92b96647c56b52683e30b8ce6fedcb60ef123180bff2e3140bff2131737fe6f7776fee1058a09f6fedea5af834b05bee6fedeae6f814a2fa6a83ca27a6ae367b2097a5039a55281038f24581028b3457c21aed2281038f30583ca25ac1c28f35fc1838b25bc181038f30983610d867d2611c0b78302893c7d5038f719814b29bc1814a2dac1814b29b81c14f39fc1da2b045c283890b9665a2b04dc2fa290c7c247d50dec147d50de8181028b14881028b3486f3dead227a29bf5f381038f14c81038f24ca903db593c2213ddc6839b0904f7f94c9f8f7bbbf6f6a83b92f183e2b2140fac16f093feb9039a087835a052c14c97f9c7ed21b457c183b92f0c6fd03db0c6f6190c7c1fd03db146)))) else (if q < 17 then (if q < 14 then (if q < 12 then 0x8303c824a8103482ca8389c824a832b48aca630d0bd76e105497defa03a40877fadf286b8103482c1d507582c1d50758281810348281d5015c3c1d501582c195015c3c1d5015c381c24e84087f1060d6c1e5021d6c1e5021d681834ac40c6f505597c1e105497c1f505582c156ff5bde94f411fc43e9070544fcd021d44bf3b9fe92a7ac33a0a37bb15c3aad9054944fc907486ca8333eea65c9074844a8d054c44fd6e758d3fdad7982ffd6e7582ff464e848e6c261b808ba2c5a00a3d6e1582ff474ac4cb7cefa8c44fcd054c78fcd064c44fcd054c44f6049100814a479a0a3f069b20ab1eff49dde83b2ec0ce56ff5bdde72fd12ddeeaff5bddec2edb808b83b9ec34e83b9e290ecd054c3d1dfbb1c343e2a22fc7be2a22f2bb8372ac36f83510e885c1a20fcca817b0abcd83f18c3ede2a227c7bdfbb30343d493bf5f0f6b6777fa83510e162835384162ad015c45f81538416283d2ae1e28352841628172acbe28372ac3625747c4dc5817b0a362817b0abe2c2a20f2b35603849e2d60384162e903486d1c2a1cfcca5703c4db3835384167c2a207ccac2a20fccadfbb1c0ced2111b17783510e8a757010f173c1018e2c24e3204c43d657595c18101cb343c1018e08ba1079608b8101cb34e7bea0e08b6ba9ae0aba3a51c0ab7efdfbf7e534b28083524f38081534b280c167ed6aeed534b280814b23040a36bd7cdc4ae2851c083d96a040a363892c08163892c0c1628d3c08173c928081524f3bf7e83cae7343534a2e0abd14b28081f2c518081a3851c081e2851c0c1e2851c081 else (if q < 13 then 0x8353c41637b2dba0a3d787715c1d787715817b233a8637b233a0a397f74fcca796a3a0a3614b10081e3c530083c22f48ecaf34a320abf38930081f389300c1e3c93008157af5bdde474b84cf6a2c520081e3c530081e3c5300c1834b84147810284087810284147834b84087834a84147810384087810384147834a8408781018c08f81028c08fc103c824a81018c34ff1038d5db834a841c583e3260af834a840858103841c281018c3c28303841c2810384142d503845d2d503982d2d653845d2d5038415283028414783028408783612e96783612e0a7830384147830384087814a84147814a84087d503845c58103841c581038408581028408583612e9e5776e6efe583612e0a583ca8c08fd61fc45d283e326bc283612e9c283612e942834a841c2834a841426b276b5e383ca8c3c2dd01dc383de01ec343ed02dc343dd01dc34356f45bdf2570384172570384df2dd06dc34383312e1e5813a8cb4fdd01dc34ec907c864ac2920f273815b0ab62570384dc581f90a9e2815b0ab4fc2610fcc6819b06b4fde71dc343e2322f0f2e2322fc726bf74fcca6bf74fe4a83132636fe225c8eca83b90e8a7dfc6f034383312e1e283312e96281312e1e28393a41e2833aae1e2622f5bdd3c22fc8e73833a8c3e283c34e9eb83a3482abd5015c04fd61f84593f505597de81034828b81034804b834ac418381014c38fc103482cad5075804b81014c04fd6f1633fe834ac40c5c65a844c5f5055905fd501582ca5f01f824a8303c40c6df297aacad507582caf505582cac20384087e1054905f else 0x83020f24a81020d2ca83822724a83222daca8103093cef103153cec1020d04bd614ba5bfe507486daa102152cae5074805af1031504f8103093c181020d2c181020d281c1020d2c18102052c18103053c1c102052c1810205281e1021d2c1f5064c7c1e507486c1e50748681e102152c1e10215281a102152c1f103153c1cd074868b4f47c4c434f47c4c83cd074844b5f476b6a84f47dbc4383f3093e183112f9a383bb0b0cd83918726dc1223deca4649fe8fbc2a20dc7bc9064c7ce83f3093ee8d074844b4f47c40f147412b17783f3053ee6d7b31be264d1aaeedf34c2bc43d9060d44bcd031544fe2a225ccae2a22dcca83f309b8f4f47c4c7283bb0b0ce83bb0b34e6fbb0b0ce8338ada8c83bb270ce83112f166d6a9e2c4ad6a9e2ecad503c45938303482818303482c1d657582c18103c41838103c82838103c82438103c41438103c40c6ffb9300c68103c4146e219097c1c10384087f501982d2c10384147534a84087c1018c08f8103c80ca8103c824a8101c824ab1038d5dbe1008959e7be3260af534a840858389482c18103c8289d7dc182c15b612e0a7430384087832bc82a3d6f7715f4d14a84087c103840858103c40c5c506c44c5c507c44c58363ee265e3672e0a55b612e0a573ca8c08fd467525bff665582f78363ee26cf2f5315fda501dc4ddf6d5582c1e3672e0a7f6d5597c1f3a9b20abf3a5320abe34b3008361cd10081f603641c1d901982c2e347300819d01dc343e34b300c1d907982c2e34b30081d90798242d9019808b97f7765eed9019824bdd038d71b)) else (if q < 15 then 0x6a277b5f39a17845f342b21f0da83738db078392072638193ad1ebcef76647883320fa834232070dadd06c40d59d07c40d59907845d5815b0bb4ec2613e0b7f90691758d729d9b63ad07c80d94f4b84c76fd03d124cd6e9cb60e81712f0e683738d1ecf7897106f83f88f28c4301cf24ac1014d2cadb17845e3db111e5e3f5054c7de83a14d2ab83a14d86bf5054c05e531f2ff6a81014d28b81014d04b5bbfa7d6af5054c79f83e1632eff5054c05ff5031505f8301cf24a81014d2ca838be724a83296daca8302cf146b5054c7dec2038a087e1055c05f8101493cef503552ca8303cb0c6fa03aa085e505486dae107157dee1055c05efa03aa0878101493c181014d2c181014d281c1014d2c1d507452c18103452c1d107057c1d50745281f5054c781f5054c7c1e505486c1b5054c7c1e107552c1f503157c1e107157c1f503552c183b9cb3434f46c4c4381da4d1c1e7adc86ebd4d76c5c194d77c5c1d496685c1d4d76c58160cf2c08147476b72e60cf2c0c147476bcaee0cb1c081a0cf1c081e0cb1c0c1c9054c44e68ef2e0aba0ef1c0ab837ac734e708ea80ab50cf2c08150cb3c081cd055944f50cb3c0c14a47840a3e0cb1c083da47840a3704934081c2ed8e08b83b9cb34ef3b9d734e8333eda8ce0491408183b2e734e50cb3c083a247be0a383c38d9eb83a20d2ab83a20d86b4ba23f86b43020f24ac1020d2ca81030904f4b222daca83e9a3bcb81020d28b81020d04be1021504b63023724ae102152ca6b2217aca43821724a83010f146e5074869b8323adacce5074805b else (if q < 16 then 0xdd07c40d64f322da8b67922506bdd07c4556d907845c2f9058c7c2d907845425b0f84dc247122faa3f9058c09f4f320f0e95b0f84df5d9078d5cb83bbe70ead9078d70be22b0a097de711f5437f3deed22f9039124cd5b76c5a2d9078d5dce2277b5f3f9039130983f84f3098393c7263f79547523679207263e22b0a5c2dd07c40d5d907845d5dd07c4595d907840955b0f840b74f4a84c76d6eb0b58ee614f76feed07c80d98159cb8ce731d26d6b7bbd8e70b83f84f14c83f84f24c73f74fd4c83516710e81038d2c7e105dc783834aa9bc781038d30781038d1cb834b2bb83834b2bb4381038d30b62322f0d2f504d52df83e30586f834aabb45f5028c7d2f2e3160b14e47c40e247955c076834b2b0ee9504d95cf834b2bb6e4fbf7e2dfe105dc0dee105d529e834aa9be8834aabb684e47c4843e212250738389099c16f3d3f0dee105dc0dd379b1cdc1818b0b0ed72232a09383e3a32c783eaa3bc7834b2bbad834aaba2d838b27b6e81038d2cc7f6caed27f2232a0b1e727486e346c54c8c147c54cc8147c54ccc1810181244810181344e6f7716f847c54c073cd078448783322da8b83922506bdd0284552c2613e0b59907845c2dd06c4543670f48ec183d18136983122faa383320f0e9670f48efa99078d5cb465deecebdd06c960e83310f0e5d906845c25e0bc49439d07c4543ad07c8643c907c44c6d4dedd5dcc21ffe24cdd06c455683b1a7364d729d710add01d510a57017710a8132070ea83b2270ea81b22f0ea83122f26a83322d2e183120daabb9039124ccc1755478 else 0xd5010e5d281030a3c2c1020f243c1010f143c1020f28981030a08d73c3253c1836b840a7c2020f24a8389acb6f8389ac0af83ab0a08d8323849e58323840a58341aab6f8341aa0afc2823724ae282170ca83c32608f83e92a0876b2215a636b22152a3c2823724383c3263c24382152c1e102172898341aabc2d6fc7b5d283112e16757111b167d7238a5f0dd070734383112a167d723849f0d723845f083bb2a8af7ea9fe5bb83bb2abcd7ea9feb7b7ea9d9b7b8352ac3e2dedb0a54dd723845e74aa9f3b7bd72384c17f9074268c7f33153e27ec878b7be23bc80f27cb1beb7b83332a3edc2223fcf9e2221fecae22217eca4a223deca83332a88f5f476cd6f83112e162c22237e738333263e28391aa3e2cd074f68cc2223fe7383332a3e28100cd2c7e503c86938340e9bc7730374dc1d504d95cf534b2b0ee534b2bb6ef6c54c063f1059809bf105953dbf1059865bd6f7665fef5018c7d2c1038d2c7f5018c352d6574f70ac241be0bbd503dd58a8341ebb6ed503dd70ae102dc0de7fabb7f6bde47c40e17e5deef6bd614e85fe7cedeeac98101c124d5f313f0e24b4784c424b4784cc2c94f844c24bc58ccc2e0eb1c0bbebe5234478341ebbad4b47ab72d478748cc1c1038d2cc4687488c167121726bed321f0e28100cd2cc6f323f8626f323f0e28101c13448101c1244671217ac96f323f883ed07c8683dd07c4583dd07c4543ed07c8643d9078409783396da8bdd0398252dd0384552d476535fae2b5325fae22b0a095ed07c865acd32070ea6fb2270eaedb22f0ea47122f26a))) else (if q < 20 then (if q < 18 then 0xd5064a5cfcfadee447834aecb4395074f70a81034e2c7f503532c7e1071774381034e30797a15c3eb97adeef6b83c364067d6f9bb5fef1060e6c2e209099c1c24ebbf78b30d0ddc1834aec0eed5075258a834aecb6ed5075270ae107170de7fadd9f6be1071775e834aeab68531f12f6bd61fbfb6866823d0636f3ff40ded7377b2e2d7377ba62832ac48e5553f5b2e24385dc0ded5a77b5fed733c45b097adeef568389ec0ee8389ecb6e81004210cd77e9270a4e821f0e281004634433974f723d79752723e7221d6e38ea9fe44747c315c8147c315cc1cd011e487833b48a8b83994806b8d010b543dedcca552f3b9f30ea8333c80e9d6e7715b4e0c72e09d99011e5c2dd011b54367023dec18333c49a5d4d77b7178333c40e56fb14d2ead9011a5c2835b62b269d011f543e34771bc1d4db0a5edf9031a09f831bee24c83f1622ae475705e81d4d77b5dc831aea348d6477bf9c8131c80ea83b9c80ead6a15c3fb831bc826a833b482e14277c454383d94cbc166f78f2638391c82638333c4943e673bf6d28333c8a83de77db543d64ebb719c16e840b56cff2f0ea4e02070eadfccdb5436e022f0ead6477b73e564f5bf1ed6e77189683d962ba483f3e2286e34cae09ffd044a74583d96292e83d9622ae83f16290a3e77fc54383d96290a83f3e230a7fa4caf4f83ab0a08fc1010f1466302352c183a92e08781030a08fc1020f24ac1020724ae1021728381010e08781010e147e102172434ba23d8cae102170cae1021f24ae1021724a83a92e1c281010e1c2d1011b14643020d2c1 else (if q < 19 then 0x6fb22fa83f9059a09fe2292e09fe34b31beed9079a5c2e34b31b81d9079a542e34b31bc1dd07db0d68d00da3c767922d06bdd07db55683bbc80ea83b34886a83bbc8a6a83b3482ea8393c8263c22384d4267920f2637b03b124c839b48ac183b348a8b77d32906f7b2315b636fb20da8b7b0f49c47817ac40e5f3a9bd3648133c40e5dd07db0d57b0dba0bfd649bb73e560b4fb0a77a44afcd6f876ce6f6f876c5af837bc40e69e8f1f54381d96292e83d1e22a483f9e2b8a83f9e290a837be2b0ae3d53106f83a2ae08781018a08fc101cf24ac103c724af504ca7c781038a087c2fdcf24a834aae08783e32abed81028e08781028e14783e32a0ad83ea8cb6f83e32ab6f83ea8c0af83e32a0afd6b3bf5d2d5038a5d28382acbc283228494281018a3c281038a1c2c2fdcf243c101cf2439fd7e956e8382acb6f8382ac0af81038a08583890a96783038a087834aacb6f834aac0af8322849e58322840a5834b2ab6f834b2a0af83ea8e14783e3aa14783ea8e08783e3aa087de96fd57a83ea8cbc2834aacbc242d54c7c183e32ab4283e32abc2834b2abc283e3aa1c2324f1c081334b1c0c1334b1c081234a1808183b1aa36f36577c5818373841e5dd01db3436bf76b5eedd01db0cec22fc4cf5839b2a8ad83d18c362c292072738373841e2334b1c083e232270f277da4d1c16f63552e76b876ce6e8173841e583710e88737876c5c137876c581831a8c36f83132a36f614f6d4c183132a8afd76ec45e7811a8cbe299078f709dd06ca54dd7613b5e7839b2ab6283132a3628339aa3e2 else 0xfba930087f1031608fa1021f24aa1021724a8382252c181020f28983c3253c1c282352c16389ac0af8389a52ef81010f185c2020d2ca83222fa6383222f2a3816b0b363816b0bba3dffc18243e282152cac282352ca7be92a0877323b80a5e69748681e2821d2c183c3253cef1031608de737486a2e282152c1834181b44ccd77b45ac1a205eca83510f8c5e34c1c083e34c1c0c1a2481c081e34c1c081f34c1808183510f166d9061e2c21f23845f0fb66a80a197fdab5eefda3ee173d6a9feb7bd789ec5bb83510f1634e77c4c43e222152b3e22215e7383510b1637b2e8c0a3d78c6c5c1d78c6c58183990904783992d047c2223decac22235ecaf38c24081a2481c08381bb0b0cec2223d2bb5b2ebe0a38d074f68c83b38d2ecf799141c167123d063cfa66e447d6fb0a5cfc2c3b8ec2c2c3b80b9d14b2bb6e63027ddc16f321588bd6f7582bed6f77ba7ed6f758d3ed6f77b5fec241b80bb6ba9a33ebf2f5325fe7efdf2d3ef5018a7d2c103832c7a30f49dc18102c2206771339063e36717ede7be30986fd6f77b5e983ca649c14b479acc2d6564a5cf97574f70ad614fb5fe73c9299c1832bc48e55a212e0b342c39809bd6f77bf978363c41a56fd78de8b83a3eea6c83a3ee16c4792158a3dee7fa5bdc2c3b80bb6f32152e26f32370e2cdb23f0e2cbf76b446e375497e667121f26b4fb23d88b7bbdb386a83bbc8a83c2218c0bded07d765ad9079a097a24f220bf839b4806bdd038a552e902933c7dd07db583dd07db543ed07d76436fb22f0ea6fb20d86ac223840b56fb20d2ea)) else (if q < 21 then 0x730d0dd8172090d9c1630d09dc1730d0ddc1d506535cf4bade3f6bf5054751ece7a84447e1074258a7fadeeafde1074270ae1054250a7fadcf70ad5074f58af5054750ad5074f70a7fa92ef78d5074f296c141be0bbd5074f7167fa15c3eb7fadeef6b7fcc68f6b7fadee5ab44a758bff7fcc68afd8300cd2c76fe92ae7c531f2ef6b4b411ecc2537ea8f6bd22aae0b3e0e72c0bb7fadeef56f50547294fa73ad1f5d5074f29cd5074f59cd7974f8dc8f7e844477efc7bf78810047244d7974f7236e823f0e2832969bce8389cb0ee46821d0636f3fc80e28358c52cfdd011f583dd011f543ed021f643dedcf955283b9efa838391cf8c96aa1733fbd9011e097cd065a3c783996d06bd789ac5fa7f5c68d2295a77c5f3de77c40d58333cb0e5464758fc1de77c4556474758bc1dd011f556da6784542fae58c7c2da67845c2d6e1623bfd9011e5c2f903167c2d9011e5425b013edc283b9ef0ea83b14d86a4f33c40e583b14d2eade77c4543de77c4583e34c9c09deeb7c86438391cf263de7384552c2d1be2f28391cfaa383996dac1c2dd79fc183d969bc183d969b81dd011f0d546477b73ed6476673e47466ecebcfe9aa47c6b0d0dc47f0aa180bf4f4c9ca7683d969beee34c9c09f77d96292e83d94792e83f26d9c6837aef0e683736f2a6d7267eb6383020d281c2020d2c18303093c183020d2c1d1011a08781020f28381020f24381010f14381010f0c6e5074f68681010f146e5074f70683a20f8ca81020f0ca81020f24a81020724ac1010e087e7476c68181010b146e7476c6c1 else (if q < 22 then 0x83da4d1c1d38b1c081d78b1d5c1d78b1d581d7c6685c196877c5c1d7876c5c1d7876c581614f2c081614b3c081714a38081614b3c0c1f34a18042a24f1c083d9078f709f385255c15b213e0a3a2cd14081e3c914081d7876c5d683a9a33eb83610f1a3834b07b43ce7b844478103832c7630f49d81630f49dc162b23f0d2c2b20d2fa6b2742f8a83e30986fd6fedd5fe83610f8c6d5048f58a834b07b6ed5048f70a814b2bb6ef869300bb83e30984ed5048f716e105cb0de7fa66ef6bff4ce87436af77b5fe814aa9bc7ff4ce80dd83038d2c7d2212e0b183c9299c1e2122d07383212f963d2212e0b383610f8e583caa99cf72e33a0936af77bf9783ab8f16c810187244d7948f723ce7fc445247c5589c1f21329073f223260b3ca6ac44468103832cc832329bce52212e093f2e329cceb9059a09f83b22fa8383920f8c94f41dca4383712f0e599079a5c2dd06df543670f75ec1cd079a48783922daab83922d06b8393ad1eb6fbbc80ea9bf7ab5ed42230609f6fb3482ea9f77c4543f9069609fda66845c2fd03d230a47415ca8146415cec1f614fb7f647415cac183b90d846fd03d22869d07db54383d88d28683b22f0ea83b20d86a83b22fa6a83b20d2ea83920f263839b2bb63cef77b47883920faa3de76c45439b67845c283d32906fe23215e7283922dac183b20da8b3e75497f6c2923dec1dfc6e85438393adac79a87bc5c2474deecebc2923debbc2923d07b8f876ce6fd729fe8eddaf63b47dd38c9c09fd729feb4efd03de24c83712f0e69e87fc543d729feb63dbc628f42 else 0x83014d2818103cb183e0fb1c0fa83014d2c18101cf283d503cb5938102cf1438101cf24383a1cf8ca8101cf0ca8101cf24a8103c724ac1038a087b504ca7c78102cf146d6f74f8ca8103cb0c6b648787c1f74c687c17be32a0adfba530087f1069608f7bea8c0af7be32a0af8103cb0c5c1038a085c507db4c5f74c6805f838b652c18101cf289f6d54c7dec28f752c18329efa638329ef2a3534b2ab6f534b2a0af61ed120af81e1632eff6d54c05f7be3aa087e695486c1b7d54c7c1f6d54c781f6d54c7c1e2192d05fb6254c7f38363e126c8341c1b44e34b1c043f9039608be3472c083e34b1c083e34b1c0c1a24f1c081e34b1c081f34a1808183da4d1c6e3576c5c1e3472c081e3576c58197f76b5eed3ab9c0abf34a180838393ed1aa)))))
  else 0

def spPlaneMatAt (idx : Nat) : Nat :=
  (spPlaneMatChunkAt (idx / 128) >>> (36 * (idx % 128))) % 68719476736

def findSpPlaneIdx (m : Nat) : Nat :=
  withNatVal (bsearchStep spPlaneMaskAt 2880 2048 m 0) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 1024 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 512 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 256 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 128 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 64 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 32 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 16 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 8 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 4 m idx) fun idx =>
  withNatVal (bsearchStep spPlaneMaskAt 2880 2 m idx) fun idx =>
  bsearchStep spPlaneMaskAt 2880 1 m idx


def checkSpPlaneTable : Bool :=
  allRange 0 2880 (fun idx =>
    withNatVal (spPlaneMaskAt idx) fun b =>
      withNatVal (spPlaneMatAt idx) fun A =>
        (matMul A (sympInv A) == matId) &&
        (pullMask A 16897 == 16897) &&
        withNatVal (pullMask A b) fun pb =>
          (pb == 692) || (pb == (692 ^^^ 16897))) &&
  allRange 0 16384 (fun k =>
    withNatVal (k <<< 1) fun b =>
      !(pfaffianBool b && pfaffianBool (16897 ^^^ b)) ||
        withNatVal (findSpPlaneIdx b) fun idx =>
          (idx < 2880) && (spPlaneMaskAt idx == b))

theorem checkSpPlaneTable_ok : checkSpPlaneTable = true := by decide +kernel

theorem spPlane_lookup_spec {b : Nat} (hb : b < 32768) (hbZ : b.testBit 0 = false)
    (hpfB : pfaffianBool b = true) (hpfX : pfaffianBool (16897 ^^^ b) = true) :
    let idx := findSpPlaneIdx b
    let A := spPlaneMatAt idx
    matMul A (sympInv A) = matId ∧
      pullMask A 16897 = 16897 ∧
      (pullMask A b = 692 ∨ pullMask A b = (692 ^^^ 16897)) := by
  have hok := checkSpPlaneTable_ok
  unfold checkSpPlaneTable at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hentries_all, hexh_all⟩ := hok
  have heven : (b >>> 1) <<< 1 = b := by
    have hmod : b % 2 = 0 := by
      have := Nat.testBit_zero b
      rw [hbZ] at this; omega
    change (b / 2) * 2 = b; omega
  have hk_lt : b >>> 1 < 16384 := by change b / 2 < 16384; omega
  have hfind := allRange_ok _ 16384 0 hexh_all (b >>> 1) (Nat.zero_le _) hk_lt
  dsimp only at hfind
  simp only [withNatVal_eq] at hfind
  rw [heven, hpfB, hpfX] at hfind
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hfind
  obtain ⟨hidx_lt, hmask_eq⟩ := hfind
  have hent := allRange_ok _ 2880 0 hentries_all (findSpPlaneIdx b) (Nat.zero_le _) hidx_lt
  dsimp only at hent
  simp only [withNatVal_eq, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hent
  rw [hmask_eq] at hent
  exact ⟨hent.1.1, hent.1.2, hent.2⟩

/-- Every pair of fifteen-bit masks is covered by at most five wedges. -/
theorem hasMaskWedgeCover_five_pair {pA pB : Nat} (hA : pA < 32768) (hB : pB < 32768) :
    HasMaskWedgeCover 5 [pA, pB] := by
  by_cases hpfA : pfaffianBool pA = false
  · exact hasMaskWedgeCover_append
      (hasMaskWedgeCover_two_of_pfaffian_false hA hpfA) (hasMaskWedgeCover_three_single hB)
  · have hpfA_true : pfaffianBool pA = true := Bool.eq_true_of_not_eq_false hpfA
    have hpAZ : pA ≠ 0 := by intro h; subst h; cases hpfA_true
    by_cases hpfB : pfaffianBool pB = false
    · have h32 := hasMaskWedgeCover_append
        (hasMaskWedgeCover_three_single hA) (hasMaskWedgeCover_two_of_pfaffian_false hB hpfB)
      exact hasMaskWedgeCover_of_span h32 fun h y hy => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact h pA (by simp)
        · exact h pB (by simp)
    · have hpfB_true : pfaffianBool pB = true := Bool.eq_true_of_not_eq_false hpfB
      by_cases hpfX : pfaffianBool (pA ^^^ pB) = false
      · have h32 := hasMaskWedgeCover_append (hasMaskWedgeCover_three_single hA)
          (hasMaskWedgeCover_two_of_pfaffian_false (xor_lt_pow_fifteen hA hB) hpfX)
        refine hasMaskWedgeCover_of_span h32 fun h y hy => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact h pA (by simp)
        · have hx : pA ^^^ (pA ^^^ pB) = pB := by
            rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [← hx]
          exact inWedgeSpan_xor (h pA (by simp)) (h (pA ^^^ pB) (by simp))
      · have hpfX_true : pfaffianBool (pA ^^^ pB) = true := Bool.eq_true_of_not_eq_false hpfX
        obtain ⟨seq, hcanon⟩ := exists_norm_elemSeq hpAZ hA
        have hpfR : pfaffianBool (applyElemSeq seq pA) = true := by
          rw [pfaffianBool_applyElemSeq, hpfA_true]
        have hrEq : applyElemSeq seq pA = 16897 := by
          rcases hcanon with h1 | h2 | h3
          · rw [h1] at hpfR; cases hpfR
          · rw [h2] at hpfR; cases hpfR
          · exact h3
        let q := applyElemSeq seq pB
        have hq_lt : q < 32768 := applyElemSeq_lt seq hB
        have hpfQ : pfaffianBool q = true := by
          dsimp only [q]; rw [pfaffianBool_applyElemSeq, hpfB_true]
        have hpfQX : pfaffianBool (16897 ^^^ q) = true := by
          have hx : 16897 ^^^ q = applyElemSeq seq (pA ^^^ pB) := by
            rw [applyElemSeq_xor, hrEq]
          rw [hx, pfaffianBool_applyElemSeq, hpfX_true]
        refine hasMaskWedgeCover_of_applyElemSeq seq (S := [pA, pB]) ?_
        change HasMaskWedgeCover 5 [applyElemSeq seq pA, q]
        rw [hrEq]
        let b := if q.testBit 0 then 16897 ^^^ q else q
        have hb_lt : b < 32768 := by
          dsimp only [b]; split
          · exact xor_lt_pow_fifteen (by omega) hq_lt
          · exact hq_lt
        have hbZ : b.testBit 0 = false := by
          dsimp only [b]
          by_cases hq0 : q.testBit 0 <;> simp [hq0]
        have hpf_b : pfaffianBool b = true := by
          dsimp only [b]; split
          · exact hpfQX
          · exact hpfQ
        have hpf_bX : pfaffianBool (16897 ^^^ b) = true := by
          dsimp only [b]; split
          · have hx : 16897 ^^^ (16897 ^^^ q) = q := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [hx]; exact hpfQ
          · exact hpfQX
        obtain ⟨hAB, hpM6, hpB⟩ := spPlane_lookup_spec hb_lt hbZ hpf_b hpf_bX
        have hcovB : HasMaskWedgeCover 5 [16897, b] := by
          refine hasMaskWedgeCover_of_pullMask hAB (S := [16897, b]) ?_
          change HasMaskWedgeCover 5 [pullMask _ 16897, pullMask _ b]
          rw [hpM6]
          refine hasMaskWedgeCover_of_span hasMaskWedgeCover_five_canonPlaneSix fun h y hy => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact h 16897 (by simp)
          · rcases hpB with hEq | hEq <;> rw [hEq]
            · exact h 692 (by simp)
            · exact inWedgeSpan_xor (h 692 (by simp)) (h 16897 (by simp))
        refine hasMaskWedgeCover_of_span hcovB fun h y hy => ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact h 16897 (by simp)
        · dsimp only [b] at h
          by_cases hq0 : q.testBit 0
          · simp only [hq0, ite_true] at h
            have hx : 16897 ^^^ (16897 ^^^ q) = q := by
              rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rw [← hx]
            exact inWedgeSpan_xor (h 16897 (by simp)) (h (16897 ^^^ q) (by simp))
          · simp only [hq0, Bool.false_eq_true, ite_false] at h
            exact h q (by simp)

/-! ### Case 1: Monochromatic `pfaffianBool = true` plane (`⟨16897, 692, c⟩`) -/

private def stabPlaneMatChunkAt (q : Nat) : Nat :=
  if q < 9 then
    (if q < 4 then (if q < 2 then (if q < 1 then 0x225a98293225a2e8bd2250b680b20fab02b320fa0c8bf20f0bc80320daba29b20da2c8b720d096821207a9a2b92070be823205a90291205a048952050948011f6f988fd1f690b7651f1fa68de1f1689e571ecfa18fa1ec6b7e4d1eb6ade741d5f858c41d59117411d2fbb8e71d268ee691cffbc8c31cf6b0e731c8f828e01c89287621c86aae4a1bed236471beadac9d1b87e6b491a7adcca91a77d2b7b1a1d3a66c1a17cdb56195d11641193aeecb61937cbb7d18c7ffb4f18ad0866a18aae8c8218a7e0b6215d50706415d13956315c51207515c43b44e15c12956715950607415851306515842e44b14d51606114d43a45b14c43f44f14942f45e14913856614850206014842a44a14812856211f51946b11e50946f11e07841711b06c41611a56416311a51d47e10f57017310f07c40310e57516710e51c47b10b56517610b51846e10a56016210a50846a10a0684020eafcacc80eac223020ea3e8f200e9c1230e0e93e7f1c0e63d7f2f0e5ff6ccb0e5c2e33d0e53d8f130dac1d33e0da3e4f230d9fc6cf40d6ffacf70d6c2130d0d63dbf2c0d5c113010d53d4f100bfa8f88c0bf8332030bf2bca300bdaa58ae0bd81320b0b781b2210b5aa788e0b583b2290b529ca1209f81922b09da878a409d839223097aaf8a6097831209095a85884095811201095294a1007f43310307f17c53007e55a45d07e42310707e17952407b54e45c07b16953507a55b44d07a43711607a16c52106f55e44906f17853106e43611306e17d52506b43210606b16d53406a54a44806a42210206a168520 else 0x3cbf3d0d33cbc25cf63cb318fee3c8f020e03c8c2acca3c8328fe23c7f3e0e33c7c1acf93c4f010d03c4c15cc53bfd7c9f03bf733ec33b1d499d73b1a6649e3b172fef83add729d93ada744ab3a3d479fe3a3a5d4b93a371aee4398d6e9cb398a534a5396d5b9ec396a7a4b7396721ecd38ad609e238aa6848238a708eea384d559c5384714ed137febc6f037fb33dc337f58f84c369ea76dc369b12dce3695b587b364e9d6c7364b3edf935eeb16e635eb09def35e5b8857353e8b6fd3535ae876348eaa6ca348b28de2348582860345e906d134559484133afec3e133af37cd6339fe33dd3390e4c3e336f0bce53360d8c3d335fdc3d2335f3bce93350e7c0e30afe03e230af08cea30a0e8c02309fef3de309f38ce6306fdf3ed305fd03d13050d4c012f9f644fe2f9963d9d2f9607b9a2eaf4a4c82ea968da02ea622b822e194dd962e163abac2dcf524f52dc97bd8e2dc629ba72d7f6f4e62d795edb82d7631b892cff7c4c32cf970db32cf60cbbf2c4955d852ae83d8a52ae236a932aca210ba2ac83788d2a68178af2a621eab12a4a2309a2a481d8872a423eab928ea2909228e8358a728e21cabb28ca030b028c83f88f28c23cab328681f8ad284a01090284815885284214a9127de1398b27dbf6798274e2b9ad2745f2c5f26ae2298226abe87a026a5cac48263e1a9a4263bc77be25be0d9ba25b5ecc56252e3599c252bce7a924ce3c9b324cbff78f245e04995245bd07912455d4c4122fab82b122fa2689722f09e80922dab229922d0b482b227a922bb227a0e8b522709c829) else (if q < 3 then 0x5c2bea9a25c278ae285b9ea4dfe5b984735a5b96e3b1d5b4eb2ddf5b486b36d5afe9edc95af8663575af6f8b315a2e88de85a284a3605a26c2b2a598e93de55986eeb0b595e85dc459585134158e85c37b58e6f5b2758387034c5836cfb3c55747104955646104d55617a13755350b43d55346505855316e13655250e42955247505c54751a43954717e12354350f43c54347004c54250a42854246004854216a12253705b16153641857d53604b16553344313f53340c57c52745213b52741c56952704e17552645712f52640957852605e17152344713e52341d57952305a16452244212a52240856852204a1604fbb8ed9c4fb2e9f754f0bb3d8f4e8ba0daa4e894260a4e82e2f484e395a6244e32c7f7e4debb8d974de94962f4d5b85d844d59516014d52d4f504cdb96da14cd2faf5b4bcef09ff4bcd4370f4ae3bda654a0ee29ca4a0d6a7284a0388a4249beec9d6495d51701495394a50489d787264893afa5e487efe9e348739aa7947d15340b47c14340f47c13053f47912453e47906355d47815741e47813152f47806654946d13452b46d07255946c12153a46c07754d46915240e46913553b46906755c46814240a46812052a46806254843557b52943546714e43511c05243456b52d43447215f43146615e43110905743057f53c43047314f42556e53d42547614b42511805342457e53942411d04742157a52c42110d05642056a52842046214a4201080423fbf0e0dc3fbc29cf53fb327fd23f8f310ef3f8c26cc93f8317fde3f7c16cfa3f731bfe13f4f320df3f432bfed else 0x7e9d27c9c7e9652ace7dd679ae37dbb6c1967c4d15c857c2d0aca87c2b6a1a27c2660ac87bce305ff7bc243bcf7b5e275ce7b5c5c9927b527bbe97abc6d9b47ab272bc67a2e085e87a2c429aa7a224abe079ac649a379a25dbfe793e2e5f6793265bd878de165e178dc7a99b784e015d0784c55985784254bd177ce438cf77c1f093f77be678d277b1ce91c766f976af761f8d696761e7a8ec75fe598eb7581d3925745f90691745e448d57451d4901742f8a6a8742e608c87421ea92273ea639c773e49ad5d730a7f9fc7304b3d4f72cef738d722ec23aa722a4a9e0722488d68719486d74717a719c97174afd6670bee53b670ba589ee705ed0391705a449d5705494d416feb1a59d6fe363e876f3b0c5bc6e8b205aa6e8862dc86e8342e8a6e5b3658b6e5858dd36df359eab6d2b3b5a76c9b175b16c986fdde6c9378ea66c4b015906c4855dc56bd753f8b6ba777f966a7e5c1e96a79128fb6a0e621ca6a09088c26a076afa869ee781d769e9318e669e749faf699e461f46849158c5684754f9168390f8fc683770f8c677b5bca16711a6d1e66eafd7e5668b42c8a668ae27c86681a0d2a65cb69ca765c192d35645ad07d1645194d01643b70c8c643acf7fc6384f196f633b832ff6334cc97c62bbad2f4620f6ada8620b882c26204e294a61df79da361d4c7964616f61d8d6164fa97760ebb52e760e4e9952605b902d16054d49415fac772565fabdb98d5f3bcc9bc5edbf49ab5ed7b2e195e4c7e2795e479de075dcc692675dcbd29b55d5c512415cbc5826e5cb7a5e365c2c60248)) else (if q < 6 then (if q < 5 then 0x9a5276e0b99d7b9c6399d247e24994781c459945d1bc4994250e1598a788c6a98a5e0be298a268e029837b0c4c9835cfbfc97ed9a2dd97eba3f4797e6394e4975da72ce975bbbf6996ddb42eb96d6324d9966d892f89666174ef95bdac2d6950d912c5950b95f549506044c1948d822e0948ba8f6294862a4ca943bb0f4c94360f4fc934fabe6d9348f269f9338cc6bc9337431ff92efb6e5392e77d1e5929f92e4e9297671dc917fb1e4991775e1f8910f95e549107441c190d8d66a190d77a1db90af88e6a90a8e868290a7601e28f769b9218f71d6fba8f0773e4f8f06bf93c8ed774e6b8ed1f2f998ea74ae488ea6a29028ea1e8fa08d4750e558d46819058d41d1f848d376ee768d36a59188d31cbfbd8ce769e528ce69c93b8ce1f5fa78c96b89268c91eff9e8be2a38078be21aa1d8be0b9aa48bc28380f8bc230a3f8bc0b3a8c8b628b8258b6218a3d8b42ab82d8b4232a1f89e28982f89e238a1789e0b1aa689c2a982789c212a3589c0bba8e8962a180d89623aa3789609baac894281805894210a15894091a8487ce83b0f87cdf06ff87c37358c871de66de87134959786aea2b0286adca6c886a3685a0867e8eb35867ddc6e98673525bb85deb9b2385ddc76e4850e95b1485034458184be98b2e84b3655b684635f5ad83aab7a1683a89b28d83a22c0a1838a97a1e8388b12af838226089830abfa3c8308b328f81aa9da3e81a2240a38188932a581822e08b812ab5a1c8128bb2a781220e0a9810a95a148108912858102040817f6b581bd7f664bae57efd38cb17efb5e189 else 0xb8ad884eab8a2e8602b81f45954b81d904c4b7cd30affb7c1837cfb7ad1bacdb65d36acbb65c98653b63d1daf9b63c8767eb6319a7e4b57d2fae6b571b17c9b51d04ad4b4ecb5667b48d02ae0b48caa64ab481a87e2b3ddf6358b3d5936cbb30873e8fb2bded374b26dd736fb1cdfb34eb1c852eb5b1c5a96e7b11844e94b0ade0362b0a868e82b0a5886eab07dda379b0787eea3af5cbb1a9af3b43d3faf37cc67caecb77d0daeaca2182aeab68d20aea7ca648adec891afadeb71d26ade7f8657ad8b6ed0bac7b5ad39ac77fe663ac1c90184ac1b45d14aaba2d834aab8b2086aa9a2781caa989208eaa92b523baa3a0783eaa389a0a4aa329d239aa1a0d816aa18ba0acaa12b721ba8ba25836a8b8980aea8b2bd213a89a2f81ea898b80a6a89297231a83a0f83ca838b008ca81a05814a81890084a81295211a78d71eefa789e6709a7849739ea76d58efda7648b3a5a6ad4aec8a6a9e8720a6a4a2382a649dd707a644be3b9a5f4993aba51d44ed4a519c1715a51485390a4dd56ee1a4d9fa71ba439cf73ca434b038ca3b8a9235a3b80ea9ca3b0a7292a398a321da39824abea3388323fa3380cabca31889217a31826a9ea310af2b8a1b82ca96a1b08d2baa19806ab4a1388b23da1382eab6a11881215a11804a94a110852909fd725a6e9fd4b6ed89fd393d4b9f370ca7c9f3483eff9ef71ea499ef4b8ef19e1737a5b9e148ded69e13bad6c9da4a4ee39d4710a559d4491ec49d4381d459c8702a609c84aaeca9c83a8d629c649feed9bb5e9bf59bb24ee1c9ac5f7bcd9a55d8bd3) else (if q < 7 then 0xda24c2baada22ca960d9f2d996bd94610f55d942c1945d8c603f70d8c4ffb8fd8c2fc973d8763ef63d874dabb9d799e43bed77edba61d6bef2a46d6b72d4b4d65eeea7dd659f638bd65718493d5eec9a6fd5e9f8397d5e7314a6d50ed5a54d509d1385d50704481d4cefca73d4c73f48fd42ee0a48d429ea3a2d4270a4a8d3dad3b4bd3bc8e7dcd24afeb79d2465d187d22c887e8d22acab60d226421aad16cba7f7d16ae1b4dd10ad5b54d0fcbc7c3d0faccb7fd0f6701b3d09af8b66d0966f19eceb0edff4ce83c2c0ace8320f2ace80e2fc8ce731cf29ce70d2ffbce4323f1ace40ddfc7cdb32cf16cd8313f25cd80eefcbcd73f1c09cd732ff26cd43c1c05cd4310f15cbf7f3d03cb9664b7eca6197aefca07ead28ca0662b4aca0188ac2c947c1d05c94650b55c8d656b61c8d1baadbc8b7d8d2ec8b1a5af6c7fbf3e03c76bcbe25c769987bdc68bc2e0ac689a07aac682625c8c61bfae2cc6124d5d6c599867b4c502445c1c4ebdce3bc4e9a9792c4e2755e7c479be7a3c4725a5f9c2fcde3c9c2f3380f1c2cce13fac2c3370cdc23fdaf24c23cdd3f9c233070fec20feaf28c20ce23cac203080c2c1ffd9f2bc1cfe9f27c1ccd23f5c13cee3f6c10fd5f14c10cd13c5bf9e23c5dbf97a427ebf07b324fbeee3dc65bee9b65d3be7e12c7bbe779c269bdf9995ebbd69a15cdbd67ba277bc8e2ac4abc89a85e2bc8782260bc1e05c54bc19905c4bc1795251bbcd834cfbbc2f063fbb7f5697abb7d9b4e1baff78971baf2de609ba4f5d947ba4dbe4f9b992c6634b92f4e969b8af60962 else (if q < 8 then 0xf81e45914f818d01c4f81695751f7f4f32c3f74972b9ff744eb2edf6cdb760df67d9263bf6795cba9f674ce2f5f5ada4623f5a4dd2fef51944b94f514c52d0f49daf61ef494f82e6f42d8a628f4296aba2f424e02c8f2ecfd325f2e0f63d3f2dcf2319f2dc34febf22cc232af22c08fe8f220ca3e0f21ccd316f210fa3ecf1ec38fd7f1e0c93eff1dc07fe4f1d0f93e3f12cce329f12c3bfe7f120f53dcf11c04fd4f110c53d0efaa6cd61efa9f7496efa39b70def49eb4adef43b271fee8a62d48ee89c248aee83a072aee6a57d6fedd9f94a3edd387724ed3a4bd7ded33ae736ecfa70d73ecf9cc4bfecf3bc703ec1a45d54ec19d0484ec1395711ebbde7592ebb6ce35ceb6dcb5a5eb66d837deadb32859ead6f436bea0dea5a8ea0b08842ea06e234ae9addd5bee97df1589e976ef366e8cdfc5b3e8cb3f84fe81dd0584e81b05854e75927f8ee751fb6a9e6f91ef89e6f8f8771e68920faae688e2748e681c268ae5693afb7e561e168de51904f94e518c1755e4c8ff74fe4c1fc6b3e4b93df93e4b8e5776e4b1d86aee3ec5abdde3e9b9264e3e5e3787e375db7a1e29c75bfbe299a725ce295d278ee20c62bcae20988242e205ea7a8e18c53be5e11c44bd4e11981255e0fc7cbc3e0f9b0273e0f5cc7bfe0699f26ddf86d785edf56fb869dee6f6853dee5bdea5de36da864de3587ebedd9346b34dd46c1845dd4350b15dcf6cc87fdcf5b0eb3dcf37cb03dc26e0848dc258aea8dc236ab22dba61bf4ddba2f7956db1626f5edb12ef978da9635f7bda94e7b9cda92d294eda2608f68 else 0xffef39c24ffece30c7ffe3da31dffdcd30cbff1f09c17ff13e631efcef35c27fcecdc0fbfcdf3ac1bfcdcec0f7fcd3d6321fc2f0ac28fc2ce00c8fc23ea322fc1f05c14fc1cd00c4fbf8f31c3fb8e66909fb88d71defb86b176ffa5e58913fa58ee1fdfa56b674bfa2e4292afa28ca1e0fa2688768f9c8e91e7f9c692775f9b6ac756f86e5f92d))))
  else 0

def stabPlaneMatAt (idx : Nat) : Nat :=
  (stabPlaneMatChunkAt (idx / 128) >>> (36 * (idx % 128))) % 68719476736

private def stabPlaneInvChunkAt (q : Nat) : Nat :=
  if q < 9 then
    (if q < 4 then (if q < 2 then (if q < 1 then 0x2a481d887a31826a9e0b583b22928e8358a7a39824abe09783120928c83f88fa3380cabc0bf83320328681f8ad0bd81320b284815885a11804a940958112012dc629ba75afe9edc9274e2b9ad9e148ded6adec891af369ea76dc1eb6ade748d4681905705494d4187ce83b0f94360f4fc0d6c2130d3cbc25cf607e42310752741c56914942f45e4cdb96da17f664bae59297671dc5dcc692673a3d479fe6e5b3658b1a17cdb56645194d0177ce438cf9835cfbfc309fef3de46d13452b55646104d10b5651768ea6a2902722488d682ea622b82b48caa64a5a2e88de826ae2298286aea2b0294862a4ca0eac223023c8c2acca348eaa6ca1c86aae4a7a2e085e806a42210214842a44a5224085686681a0d2a4e8ba0daa7c2660ac8742e608c890a7601e2c689a07aa38ad609e25c2c6024830afe03e2ce8320f2a18a7e0b626e8b205aa10a56016246812052a54246004853604b16514d51606106b16d5343c7f3e0e30e93e7f1c263bc77be5b486b36db65d36acb2e194dd9696ddb42eb84b3655b673ea639c77bc243bcf1cffbc8c3a439cf73c345594841ac1b45d148b628b82520d096821aaba2d83489e28982f2070be82322f09e8098b42ab82d2250b680baa1a0d81622d0b482b8be2a380722709c8298bc28380f20f0bc803894281805205094801a81a05814348582860aeab68d207a224abe01c8f828e0a6a9e8720722a4a9e08ea1e8fa0d22acab60948d822e086a3685a05a284a3602ea968da09c8702a6026abe87a03c8f020e00ea3e8f2052204a16014850206006a168520 else 0xa434b038c1cf6b0e737bce305ff06b43210614d43a45b53641857d0e9c1230e3c7c1acf9ac1c90184345e906d1baff7897165c192d359a55d8bd3761e7a8ecef43b271f3add729d95cbc5826e1a77d2b7bf494f82e66feb1a59d90d77a1dbd6bef2a46b07dda3797e9652ace4debb8d9710f57017354347004c47c13053f305fd03d1cd4310f15beee3dc65719486d748f769b9211ec6b7e4d793e2e5f6a5f4993ab364e9d6c7db1626f5eb4ecb56675b9ea4dfe2d7631b899c649feed27de1398b14c43f44f53340c57c07f4331033c4c15cc50d5c1130192e77d1e5c599867b49ac5f7bcd75fe598eb4fbb8ed9c7dd679ae3ba4f5d9476711a6d1edf56fb86910e57516747912453e55747104918c7ffb4f6f3b0c5bc306fdf3ed384d559c55d5c5124170ba589ee8ed1f2f99bd67ba27752305a16406f17853115c5120750e53d8f133f4f320df7ab272bc6a4d9fa71b1f6f988fdda92d294eac7b5ad3935e5b885758387034c2cf970db3b7cd30aff245bd079122fab82b189c212a35a8b8980ae22dab2299227a922bb8be21aa1daa18ba0ac225a982938b4232a1fa838b008c20fab02b38bc230a3faab8b208620daba29b8b6218a3d207a9a2b9a81890084205a90291894210a153535ae876aecb77d0d1f1fa68de7b527bbe915950607406e17d52553705b1613fbf0e0dc0e63d7f2fbf97a427e717a719c995bdac2d684635f5ad9f370ca7c24cbff78fb51d04ad42c4955d855958513412ae83d8a5a19806ab40b781b2212ac83788d09f81922b2a68178afa3b80ea9c09d839223) else (if q < 3 then 0x47c14340f54350f43c35eb09defac77fe663da94e7b9c3f432bfed0e5ff6ccb1f690b765a4dd56ee17abc6d9b415c12956706f55e44952344713e97eba3f47d0966f19e9d4381d452455d4c418ed774e6b70bee53b62cff7c4c35836cfb3c30a0e8c0218aae8c826e8342e8adc258aea8b8a2e8602668b42c8ad4270a4a890a8e86827c2d0aca84e894260a5c278ae2838aa6848254250a42810a06840246814240a26a5cac483c8328fe20eafcacc8da24c2baa348b28de27a2c429aa1c8928762a6ad4aec8722ec23aabc89a85e28ea74ae485a26c2b2ab481a87e22eaf4a4c852244212a14812856206a54a448336f0bce5ceb0edff4934fabe6d11e50946f54717e12346906755c7efb5e1894e32c7f7e396721ecd5edbf49ab994781c457451d4901ec1a45d541bed236476c986fdde69e749faf487efe9e362bbad2f443456b52d42547614b42110d056616f61d8d6054d4941e81b058546a7e5c1e94893afa5e4bcd4370f68390f8fc7421ea9225c2bea9a238a708eea30af08ceace80e2fc8d429ea3a290af88e6ac682625c818ad0866a6e8862dc8b8ad884ea668ae27c87c2b6a1a2b0a5886ea4e82e2f4854216a12210a50846a4680625486204e294aca07ead28ea0b088424a0ee29ca6a076afa8620f6ada8ca0188ac2c20ce23cac20feaf28e20c62bca4a0d6a7286a09088c2ca0662b4a620b882c26a0e621ca4a0388a4242046214a42056a528420108042263e1a9a49ef4b8ef1f9c69277584be98b2e96d6324d9d16cba7f7be7e12c7b73e49ad5d2e163abac5b4eb2ddf else 0x5ed7b2e19396a7a4b73360d8c3d643b70c8c745f9069154751a43946915240e11e0784173cb318fee0d6ffacf79e13bad6cfa5e589132745f2c5f5af6f8b312dcf524f514913856652745213b07e55a45dd0f6701b387cdf06ff369b12dceade7f86571eb93274678dc7a99bbc19905c4705ed03918d4750e55193aeecb66df359eabb992c6634677b5bca1766f976af5e479de073b1a6649e3390e4c3ec7fbf3e037c4d15c85b11844e944d595160154651f42d11b06c41647d15340b0d9fc6cf43f731bfe1871de66de975bbbf6972cef738d52645712f07b54e45c15d13956337fb33dc325b5ecc569fd393d4b58e6f5b272f9f644fe784c55985a51d44ed41d59117413a371aee45dcbd29b5309f38ce610b51846e46d07255955617a1371a1d3a66c6e5858dd377c1f093f929f92e4eb2b5b26c64cd2faf5b7f6b581bdb81d904c4645ad07d16164fa977c1ccd23f5489d787266a79128fb42157a52c42511805343447215f683770f8ce0f9b02734bcef09ff62bf72d86605b902d1c94650b5548739aa7969ee781d777b1ce91c335f3bce966eafd7e555316e13646c07754d11f51946b5f3bcc9bc3bf733ec36c4855dc5195d116417dbb6c1964c62dff6dc1ffd9f2bca6197aef61df79da34ae3bda6543146615e42411d04743557b5296334cc97ccbf7f3d0349beec9d66bd753f8b60ebb52e7e97df15896849158c5495d5170190d8d66a1c76bcbe2565cb69ca74de94962f7e9d27c9c9a5276e0b761f8d6961a7adcca96fe363e873050d4c013ada744ab5cb7a5e3610f07c403)) else (if q < 6 then (if q < 5 then 0x5e4c7e27967718dd2cdee6f68534d5b85d84b11dc13557c4654ad147d12552e11b5611775464740596dfb2d5861937cbb7d2f261fbb4598e93de5b7acac6618f06bf93c7304b3d4f0dac1d33e3f8c26cc9ad8cbd1b6372e866eb252e3599c850e95b14d10c917c59506044c107a43711653241956d15842e44b79ae395c71d268ee694f0bb3d8f7f067fafc758e7d8f69b25c6bebcd8313f2533afec3e16d2b3b5a71b87e6b4965a1b9d07b92f4e969c509917859107441c15fac77256398d6e9cb47813152f55247505c11a56416337f58f84caf3b43d3fd24afeb79975da72ce58e85c37b2f9963d9d52605e17115d50706407b169535784254bd11d5f858c4a519c171572ca569dbbdf7ad2468d31cbfbdf868f41d99fd725a6e25bbe17b73f7f0d0ec0d93ebf1f09da878a42a621eab1a3b8a9235097aaf8a628e21cabba398a321d0bfa8f88c28c23cab30b5aa788e2a423eab90bdaa58ae286234a99a1b8a12370b7a8d8ac2ae236a93a198ab21f09faad8862ac216a9ba1388b23d095a85884284214a91a118812151d2fbb8e779a25dbfea789e6709730a7f9fc8f01ccf8315851306553205f17407a16c521b7ad1bacd59887d3762f2946dab37259986ddba2f7956950d912c58503445813f8f310ef0da3e4f23252bce7a98188932a5832a9fa3483a22c0a18128bb2a781aa9da3e8382260898308b328f830abfa3c8388b12af81a2240a383aab7a1681822e08b81a8b9287838a97a1e81220e0a9810891285810a95a148102040816c9378ea61beadac9d7efd38cb14e395a624 else 0x46c12153a5534650581957d4b506c4b015902cf60cbbf583ebfdf3867e8eb350e5c2e33d3f4c19cc6a4d4ac3b71f6693e6e7abe1f5d98ed68691f70b4bdd53245e0499535eeb16e606f42611715c43b44e52341d579bbcf7394c6431bfd33d65eeea7d1be7f9b64336fd33eeb1cdfb34e7ef666ad74e3b9ddb9745e448d511e57116654746405d46913553b396d5b9ec5edc4625f3645a385a8f71d6fba719a6d9f227dbf679814c50307007f17c53053304f1701ecfa18faa5f9f4732793265bd885d37e59a2d795edb85b984735a3c4f010d00d53d4f100bf2bca3028ca030b00bd2b6a18286a2b0b2a1b08d2ba0b7296a3a2aea0b098a190ad2b20b529ca122a4a2309aa310af2b809f2b4a322aca210baa130a529809d2bea1a2a6a090b8a3b0a729209729ea3828ea29092095294a10284a01090a11085290d0faccb7f87c37358c943dbf2f378d26cbf71ebf9f8d952704e17507e179524149517071274bd97869e1737a5b3695b587b705a449d58d41d1f84bc17952515af8663572dc97bd8e0d63dbf2c3cbf3d0d38be0b9aa4227a0e8b5a892972318bc0b3a8c20fa0c8bf8b6093aae20da2c8b78b4099a86225a2e8bdaa12b721b207a2489daa92b523b22fa2689789609baac22da0689f894091a84205a04895a812952118ce69c93bbf9e23c5d7174afd6624ce3c9b39f3483eff0e6c1e3313fbc29cf5a644be3b91f1689e577b5e275ce95b6214f72c4614b91b51c81655595e85dc406e43611315942b45f53740d56c353e8b6fd9bb5e9bf5766e5e8f1339fe33dd3b1d499d7) else (if q < 7 then 0x53344313f07f54f44c27d5e5c6e3c4314fd10d5fc5cc4bee9b65d3719eeb39f8f774de6c1ec91675b793c4b9bd65ab5dcbe33a0dbc0d398a534a55fa7ace21b30873e8f4f097f63c7f0d0cc831b8af1caf6d2375e9cf5ada46239108d1685c50bd5e14d507044819b2259e2d758fae68b11a07940747815741e55250e4292525fbc67372b1fdf48f0773e4f730ecc38315813d57607a55b44d53244612b3f8317fde0daff9cc7850dd16c51d293575ca78d71eef79ac649a32f2f594ed5986eeb0b4fb2e9f7555716f12610e51c47b47906355d18cd3c6736f3843dffba4dbe4f9671ac97d7306f34cd992efb6e53c5926b5df75f1ed9069ac796c5b5d5bc5984384714ed161d4c796460ef5cdbb633b832ff43546714e42457e539431109057495ec59c4684754f914aed7671369992b8df6bde651ee49b3a1a777581d39255fabdb98d39873def655217b12711a51d47e4780665497f0b7318f4f02ccf4333af37cd6c502445c1df8371b2fb92db54dc65aae47e31b8d1765e6d284ede94b2d5f7346ba92c8e1e9addd5be638ba62c96bae5b1cde185fd7b64b2386a6b43047314f43057f53c43010c0436384f196f4b2ed99ed6ba777f96638f57d9ec10cd13c5c10fd5f149fd4b6ed825be0d9ba871eafb3837febc6f0d8c603f703f7c16cfa0d9c2d33272c4a1d7a58eea9dd22f9607b9a15d43e45a52640957807b4271121d5694e50784e015d0a514853904c6babdb27db64dafabb7f5697a66e18bd183bfd7c9f05f3c4f270335fdc3d2ce4323f1a77be678d291775e1f811f574172 else (if q < 8 then 0x5956d4b102c4f414d0b511857d03090d7c316e536eebd1a1af7c9b77cfb368c7f6d13cae4cd96c637b2b85fe99d5e7314a69298f56bb645b44c95b812d56115dc7bbe0e3a3a5d4b955651b42c46d14641f10b07d41373eef93a48c9757e717bcc7398c1cf90c77f53645312e14d12c57706b55f4595b46d9b062e1f774db3c7324fdd0e9ff5cfb9ef3a6d572635ddc79d1665b1ac96db86f5f84bdfd6d3345b04dd5ac17d5651c7f27c5f0d4c9c33b0933f8fe705e4be399a3b172fef847d07655854616b13211b50d47a677ad67fa7661c99389bb7a7c52cd70deff8339f07cda6df874df2f6c961bba193d256584d52d4f507c4b41190b115856d0e8c6c3370633f4fdb04aeecb9d869976dfb26bd9368d849bd4d73a42446315a43511c05243156f538c2cce13fa60e4e9952cb97c7d1aca6649b7861dbbe2da684e411d0495394a509a57aec7d7611f791b1a7d0e6756fe879de410f50c47f47c07354c54317f1333ad706edf5cbbfd993305f04cd5cd40d1fc465cafb7cede335db39b075a46dd4de2f1f667e9b751bb6a774efb5e3e9b9264489ed79f162b4df959e0f5cc7bf4bc3b3a4c683e7f1f342556e53d43411904642147715bc2ffe6f17605f44d95c94191ac4487d6471d69e9318e6e29c75bfb616b9b2ec9178ef6a63350e7c0e99d247e2477bfa96b53bfa4f48c5f3783e3f66eb76c93195ac5c846c4354e91b3d865eae7dbd21cb74c697461911f06d40655350b43d46c15641b966b9ef7185ddc76e4364b3edf9af57e764eb4e19c7fb5b96e3b1d2d7f6f4e614c13c573 else 0xf7fdbc63018cac3cb06f334feb03060ebc32df559ce92671b6fcb875ffb46b29ac261e3a7ddd3ec9ab26849eb84fb96761255751e43810e06941247914741a5d5794e10384a4149024c5c3c70d3d676198846deb6f295bb8df7a7b5c5c992a64d63eda1f192f77853745613a06e54b45815912d5720e6fc9cf83fb327fd2353b25dd8717ede3b8))))
  else 0

def stabPlaneInvAt (idx : Nat) : Nat :=
  (stabPlaneInvChunkAt (idx / 128) >>> (36 * (idx % 128))) % 68719476736


def caseRankSixRepMask : Fin 12 → Nat :=
  ![40, 72, 88, 242, 250, 378, 490, 1360, 1362, 1520, 2096, 23184]

def caseRankSixRepMaskAt (idx : Nat) : Nat :=
  if idx < 12 then (if idx < 6 then (if idx < 3 then (if idx < 1 then 0x28 else (if idx < 2 then 0x48 else 0x58)) else (if idx < 4 then 0xf2 else (if idx < 5 then 0xfa else 0x17a))) else (if idx < 9 then (if idx < 7 then 0x1ea else (if idx < 8 then 0x550 else 0x552)) else (if idx < 10 then 0x5f0 else (if idx < 11 then 0x830 else 0x5a90)))) else 0

private theorem caseRankSixRepMaskAt_eq (r : Fin 12) :
    caseRankSixRepMaskAt r.val = caseRankSixRepMask r := by
  revert r; decide

def caseRankSixRepCover : Fin 12 → Nat :=
  ![0x2a647681402285811204881,
    0x2a647601742207811204881,
    0x2a647e01742207811204881,
    0x2a6479814885caa11548881,
    0x2a647d814885caa11548881,
    0x2a647a43407685911644881,
    0x2a647857207742a04815881,
    0x2a647b43402285911644881,
    0x2a647a03542205911644881,
    0x2a647e43407685811204881,
    0x2a647894285402204811881,
    0x2a647a95402285811204881]

private def caseRankSixMaskChunkAt (q : Nat) : Nat :=
  if q < 17 then
    (if q < 8 then (if q < 4 then (if q < 2 then (if q < 1 then 0x9e809da09ca09c809c009ba09b8099a0998098a098809820980097a09780970096a09680960095a09580952095009480930092a09280922091208fa08f808f208ea08e808da08d808ca08c808c0088a088808820880087a0870086a08680860085a085808520850084a0848083a083808320830082a0828081a081807fa07f807f207f007ea07da07d807d007ca07c807c207ba07b807b007aa07920790078a078807820780077807720770076a07680762075a075807520750074a0738072a07220720071a071807120710070a070806f806f006ea06e206ca06c806c206ba06b806b206b006780670066a066806620660065a065806520650064a064205fa05f805f205f005ea05da05d205d005ca05c805c005ba05b805b205b005a205a005820580057805720570056a05620560055a055805520550054005320530052a0528052205200512051004fa04f804f204f004e804e004d804d004ca04c804c204c0048a0482047a047204680460045804520450042a0428041a04180412041003fa03f203f003ea03d203ca03c803b203b0038a037a036a0362035a03580352032a0328031a02fa02f802f202da02ca02c2026a0262025201fa01f801f201ea01d801ca01c801b8019a018a01880182017a016a0162015a015801500122011a01180112010200fa00f200c8008a0082006a00680062005800500048002a0028 else 0x11f811f211f011e211da11d811d211ca11c211c011ba11b811b211b011aa11a211981192118a118211801178116a1162115a115811521150114211381132112a11221120111a111811121110110a110210fa10f810f210ca10c810c210b810b2108a1082107a1072106a10681062106010581050102a1022101a1018101210100ffa0ff20ff00fe80fd00fca0fc80fc20fba0fb80fb20fb00faa0fa80f900f880f820f800f7a0f780f700f680f620f600f5a0f580f520f500f420f280f1a0f180efa0ef80ef00ee80ee20eda0ed80eca0ec80ec20ec00eba0eb00e720e700e6a0e680e620e5a0e520e500e4a0e480e2a0e280e1a0e180e120e100dfa0df80df20df00de80dd80dd20dd00dca0dc80dc00db80db20db00da20d820d720d6a0d600d5a0d520d500d480d220d200d1a0d180d120d100d020d000cfa0cf80cf20cf00cea0ce00cda0cd00cca0cc80cc20cc00c8a0c880c820c800c720c700c6a0c680c620c600c580c520c500c4a0c400c3a0c380c320c300c2a0c280c120c100bfa0bf80bf20bf00be80bda0bd80bd20bca0bc80bc20bb20b8a0b880b720b680b620b580b520b500b420b3a0b380b2a0b280b220b200b180b120b100b080afa0af80af20af00aea0ae80ad80ad20aca0ac80ac20ab80ab20a780a720a6a0a680a620a600a5a0a580a520a500a480a420a2a0a280a1a0a180a120a1009fa09f809f2) else (if q < 3 then 0x199a1992198a198819821980197a19781970196a196819621958195219501948193a1930192a19281922191a191819121910190a190218fa18f818f218f018ea18e818da18d818ca18c818c218c018ba18b818b218b0188a18881882188018721870186a18681862185a18581852185018481842183a183818321830181a18181812181017fa17f817f017e217d817d217d017c817c217c017b817b217b017a817a2179a1790178a178817821778176a1762175a175817521750174817381730172a172817221720171a171817121710170a170216fa16f816f216f016ea16e216ca16c216b816b0168a168816821680166a16681662165816521650163a16381632163015fa15f815f215f015e215d015c215c015ba15b815b015aa15a0159a1592158a158815821580157a15721570156a15621560155a1558155015381530152a152815221520151a15121510150a150014fa14f214e814d814d014c814c014ba14b0148a14821468145a1458145214501448144014281420141a14181412141013fa13f813f213f013e213da13c213c013ba13b813b213b013aa13a2139a1392138a138813821380137a13721370136a13681362135a13581352133a1330132a13281322131a131813121308130212f812da12d212ca12c812c212c012ba12b2128a1288128212801270126a1262125a1252124a1242123a123812321230 else 0x1ffa1ff81ff21ff01fe21fda1fca1fc21fc01fba1fb81fb21fb01fa81fa01f981f901f8a1f881f821f801f721f6a1f601f5a1f581f521f501f421f3a1f321f2a1f281f221f201f1a1f181f121f101f081f001efa1ef81ef21ef01eea1ee01eda1ed81eca1ec81ec01e9a1e981e921e901e8a1e881e821e801e7a1e701e6a1e681e601e581e521e501e4a1e401e3a1e381e321e301e2a1e281e221e201e1a1e181e121e101dfa1df81df21df01de21dd01dc81dc21dc01dba1db81db21db01daa1da21d9a1d901d8a1d881d821d721d681d621d5a1d581d521d501d481d381d301d2a1d281d221d201d1a1d181d121d081d021cfa1cf81cf01ce81ce21cd81cd21cca1cc81cc21cba1cb81cb21cb01c8a1c881c821c801c781c721c6a1c681c621c601c5a1c521c501c4a1c481c3a1c381c321c301c1a1c181c121c101bfa1bf81bf21be21bd81bd21bd01bca1bc21bc01bba1bb81bb21ba81ba21b9a1b901b881b821b801b7a1b781b701b6a1b621b601b5a1b521b501b421b3a1b301b281b221b201b181b121b101b081b021afa1af81af21aea1ae81ada1ad01aca1ac81ac21ac01a9a1a981a921a901a8a1a881a821a801a721a701a6a1a681a621a601a5a1a581a521a501a4a1a481a3a1a381a321a301a2a1a281a221a201a1a1a181a121a1019fa19f219f019e219da19d819d219c819c219c019b819b219b019a819a2)) else (if q < 6 then (if q < 5 then 0x272827222720271a271827122710270a2708270026fa26f826f226e826e226e026da26ca26c826c226c026ba26b026982690268a268826822680267226682660265a2658265226502640263a2632262a262826222620261a2618261226102608260225fa25f025e825da25d825d025ca25c825c225b825b225b025a2259a25922590258a2588258225802570256a256825622560255a2558255225502548253a252a25282522251a25182510250a24fa24f824f024ea24e824e224d824ca24c224c024ba24b824b224b024a824a2249a2498248a24882482247a24722470246a24682462245a2458245224502442243a2438242a242824202418241223fa23f823f023ea23da23ca23c823c223b823b223b023a2239a238a238823822372236a23682362235a23582352234a23482342233a232a23282322231a23182312230822fa22f822e822d822ca22c822c222ba22b822b222a822a2229a2298228a22882282227a22782272226a22682262225a225822522242223a2238222a22282222221821fa21f821f221ea21e821e221da21ca21c021ba21b22192218a21822180216a21682160215a21522150213a21382132212a212821222120211a211220fa20f820f220e220da20ca20c820c220c020b820b2209a2092208a208820822080207a206a2060205820522050203a2032202a202820222020201a20182012200a else 0x2e682e622e602e582e522e502e4a2e382e302e2a2e282e222e202e1a2e182e122e102e0a2e002dfa2df82df22df02dea2dd02dca2dc82dc22db82db22db02da22d9a2d922d902d8a2d882d822d802d7a2d722d702d6a2d682d622d582d522d502d4a2d482d422d382d2a2d282d202d1a2d182d122d082cfa2cf82cf02ce22cda2cca2cc82cc22cc02cba2cb82cb22cb02ca82ca22c9a2c982c8a2c882c822c7a2c782c702c6a2c622c602c5a2c582c522c502c482c3a2c382c2a2c282c222c1a2c102bfa2bf82be82bd82bca2bc82bb82bb22bb02ba22b9a2b8a2b882b822b7a2b6a2b682b622b602b582b522b502b482b382b2a2b282b1a2b182b102b0a2afa2af82aea2ada2aca2ac82ac22aba2ab82ab02aa82a9a2a982a8a2a882a822a7a2a6a2a622a5a2a582a522a502a482a3a2a382a2a2a282a202a1a2a1029fa29f829f229e229d829ca29c829c229c029b829b229a82992298a298229802970296a2962295829502948293a29382930292a29282922292029182912290228fa28f828f228ea28e828e228d828c828c228c028b8289a2892288a288828822880287028682862285a2858285028382830282a282828222820281a281828122808280227fa27f827f227f027e227d227ca27c827c227c027ba27b827b227b027aa27a227a02790278827822780277827722770276a27622760275a2752275027482730) else (if q < 7 then 0x35b035aa3590358a358835823572356835623560355a355835523550354a3530352a35283522351a351835123510350a3508350234f834f234f034ea34e834e234d834ca34c834c234ba34b834b234b034a834a2349a3498348a34823480347a34783472346a34683462345a345834523450344a34323430342a342834203418341233fa33f233f033e233d233ca33c833c233c033b233b033aa3392338a338833803370336a3362335a335233423330332a33283322331a33183312330232f832f232e832ca32c232c032ba32b832b232a2329a3298328a32823280327a32723270326a32683262325a32583252324a32323230322a322832223218321231f231f031e831d231ca31c831ba31b831b231b031aa31a831a2319a31883182317a316a316831623160315a315231503142313a31283122311a31123110310a30fa30f230e230da30ca30c830c230c030ba309a3092308a3088308230803072306a30683058305230503048303a3032302a302830223020301a30123010300830022ff82ff22ff02fea2fe82fe22fda2fd82fd22fca2fc22fc02fba2fb82fb22fb02faa2fa22fa02f902f822f802f722f6a2f682f602f5a2f582f522f502f402f322f2a2f222f202f1a2f182f122f102f0a2f082f022efa2ef82ef22eea2ee22ee02ed82eca2ec82ec22ec02eba2eb02e982e902e8a2e882e822e802e7a2e722e70 else 0x3c103c0a3bf83bf23be83bda3bd23bd03bca3bc83bc03bba3bb83bb23ba23b983b923b903b8a3b883b823b803b703b6a3b683b623b603b5a3b583b523b503b423b383b323b303b2a3b283b223b203b183b123b103b083afa3af83af23aea3ae83ae23ad03aca3ac83ac23ac03ab83ab23a983a903a8a3a883a823a803a7a3a723a703a6a3a683a603a5a3a583a503a4a3a383a303a2a3a283a223a203a1a3a183a123a103a083a0239fa39f839f239f039e239d839ca39c839c239c039b839b239b039a83992398a39883980397839723970396a3968396239583952395039423930392a39283922391a391839123910390a3908390238f838f038ea38d238ca38c838c238c038ba38b838b238b038a838a2389a3898388a38823880387a38783870386a38683862385a385838523850384838323830382a38283822381a381037fa37f837f237f037ea37da37ca37c837c037ba37b837b037a0379a37923790378a378837823780377a37723770376a37623760375a37523750374837423740373837323730372a37283722372037123710370836fa36f236f036e836e236e036da36ca36c836c236c036b836b236983690368a368836823680367a366a36683660365a3658365236503648363a3632362a362836223620361a361836123610360a360035fa35f835f035ea35e835e235d835d235d035c835c235c035ba35b2))) else (if q < 12 then (if q < 10 then (if q < 9 then 0x459a459845924590458a4588457a457845724570456a455845524550454a45484542453a45384530452a4528451a4518450a45084502450044ea44e844e044d844d044ca449a449844924490447a447844724470446a446244584450444a44484442444043fa43ea43e843e243da43d843d043c843aa43a8439a43924390438a4388437a437843724362435843484342433a4338431a4318430a4308430242ea42e242d8429a4298427a4272426a4262424a4248424241f241ea41e841e241da41d241d041ca41aa41a841924190417a41784172416a415a41484142413a4138410a410840fa40f240ea40e240da40d840d0409a409840924090407a4072404a3ffa3ff23ff03fea3fe83fe23fd03fc83fc23fb83fb23fb03fa83f903f8a3f883f823f683f623f603f583f523f503f303f2a3f283f223f1a3f183f123f023efa3ef03ee23eca3ec83ec23eba3eb83eb03ea83ea23e9a3e983e8a3e823e803e7a3e6a3e683e623e5a3e583e523e503e483e323e303e2a3e283e203e103df83df23df03dea3dd03dca3dc83dc03dba3db83db23db03daa3da83da03d8a3d823d723d6a3d623d603d5a3d583d503d483d423d403d283d203d1a3d123d103d0a3cfa3cf83cf23cea3ce23ce03cd03cc83cc23cc03cba3cb03c9a3c923c8a3c883c823c803c703c6a3c683c583c523c503c4a3c383c303c2a3c283c223c203c1a3c12 else 0x4da24da04d9a4d924d904d8a4d884d7a4d784d724d704d624d5a4d584d504d484d424d404d3a4d384d0a4d084cfa4cf84cea4ce84ce24ce04cda4cd84cd04cc84cc24c9a4c984c924c904c7a4c724c704c6a4c684c524c504c4a4c484c424c3a4c384c324c304c084c024bf84bea4be84bda4bd84bd04bca4baa4ba84b9a4b984b924b904b8a4b884b7a4b784b724b704b6a4b5a4b584b524b4a4b484b424b3a4b384b324b2a4b284b0a4b084afa4af84aea4ae84ae24ada4ad84ad04aca4ac84a9a4a984a924a904a7a4a784a724a704a6a4a684a584a524a4a4a484a424a3a4a3849fa49f849f249ea49e849e249da49d849d249d049c849aa49a849924990497849724970495249484940493a493849324930492a4928491a4918490a4908490248f848f248ea48e848e248da48d848d248d048ca48c8489a489848924890487a4878487248704868486248584852484a484848424840483a4838483248304808480247f847f247f047ea47e847e247da47d847d247d047c847b247b047aa47a847a247a047924790477a4778477247704762475a47524750474847424740473a473847324730472a4728470a470846fa46f246ea46e846e246e046da46d846d246d046ca46c2469246904678467246704650464a4642460a46084602460045fa45f845f045ea45e845e245da45d845d245d045ca45b245b045aa45a845a2) else (if q < 11 then 0x55d855d255d055c855b855b055aa55a855a255a0559a559855925590558a55825578557255705562555a55585550554855425540553a553855305528552255185512550a5508550254fa54f254ea54e854e254e054d854d0549a549854925490547a5472546254585450544a544254385430540a540253f853ea53e853e253da53d853d253d053ca53b853b253aa53a853a2539a539853925390538a5382537853725370536a535a53585352534a53485342533a533853325330532a532253185312530a5308530252f252ea52e252d852d052ca52c2529a529852925290527a527852725270526a5262524a5242523a52385232523051fa51f851f251ea51e851e251da51d251d051c851b851b251aa51a851a2519a5192519051885182517a5178517251705162515251485142513a513851325130512a5122511a5112510a51085102510050e250da50d850d250d050ca50c2509a509850925090507a50785072504850425040503a5032500a50024ffa4ff24ff04fea4fe84fe24fda4fd84fd24fd04fca4fb24fb04faa4fa84fa04f924f904f784f724f704f504f4a4f424f3a4f384f1a4f184f0a4f084f024f004ef84ef24eea4ee84ee24ee04eda4ed84ed24ed04ec84ec24e9a4e984e924e904e7a4e724e704e684e624e524e504e4a4e484e424e404e324e304df04dea4de84dda4dd24dd04dc84db24db04daa4da8 else 0x5ce05cda5cd25cd05cc25cc05cba5cb85cb25cb05caa5ca05c9a5c985c925c905c7a5c785c725c705c625c605c5a5c585c4a5c485c425c405c3a5c385c325c305c0a5c085c025c005bf85bea5be85bda5bd85bd25bd05bca5bba5bb25baa5ba85ba25ba05b9a5b985b905b885b825b7a5b785b725b705b605b5a5b4a5b425b3a5b385b325b305b285b205b185b125b085b025b005af85af25ae85ae25ae05ada5ad25ad05ac85ac25aa85aa25a9a5a985a925a905a7a5a785a705a625a605a585a525a4a5a485a425a405a3a5a385a325a305a2a5a285a225a205a085a0259f059ea59e859da59d859d259d059c859b859b059aa59a859a259a0599a599859925990598a5982597a5978597259705968595859485940593a593859325930592a5922591a5912590a59085902590058f258f058e858e258e058da58d858d258d058c858c258ba58b858b258b058a858a2589a589858925890587a587858705868586258585852584858425840583a583858325830580a58085802580057fa57f257f057ea57e857e257da57d857d057ca57b857b057aa57a857a257a0579a5792579057885782577a577857725770576a575057485742573a5738573057285722571a5712570a57085702570056ea56e256e056da56d256d0569a569856925690567a56585650564a564856425640563a56385632563055f055ea55e855e255da)) else (if q < 14 then (if q < 13 then 0x640a64086402640063fa63f863f263ea63e863e263da63d263ca63b863aa63a863a2639a6392637a63786372636a6352634863426340633a63386332632a631a630a6308630062f262ea62e862da62d862d262d062ca62a2629a629862926290628a6282627a627262686252624a62426240623a62386232622a6228620a620061f861ea61e861e261da61d861d061c861b861aa61a861a2619a619861926190618a61886182617a61786162615a61586152614a61486142613a61386132612a6118610a6108610260fa60ea60e860e260da60d860d060ca60a860a2609a609860926090608a6082607a60786072606a60686062604a60486042603a60386032602a6028600860025ffa5ff25ff05fea5fe85fe05fda5fd85fd25fca5fb85fb25fa85fa25fa05f9a5f985f925f905f885f805f7a5f785f705f585f525f505f4a5f425f405f3a5f325f305f285f225f185f105f0a5f085f025f005ef25ef05eea5ee85ee25ee05eda5ed85ed25ed05ec25ec05ea85ea25e9a5e985e925e905e7a5e785e725e705e685e625e5a5e585e485e425e405e3a5e385e325e305e2a5e285e225e205e085e025dfa5df85df25dea5de85de05dd85dd25dd05dc85dba5db05daa5da25da05d9a5d985d925d8a5d805d7a5d785d705d5a5d525d505d4a5d485d405d385d325d305d2a5d205d1a5d105d0a5d025d005cf85cf25cea5ce85ce2 else 0x6b186b0a6b086b026afa6af86af26aea6ae86ae26ad86ad26ad06ac86aa86aa26a9a6a986a926a906a8a6a826a7a6a726a626a586a4a6a486a426a3a6a386a306a2a6a286a086a0269fa69ea69e869e269da69d869d069ca69b869aa69a8699a699869926990698a69886982697a697869726970696a6958694869426940693a693869306928691a690a690868f868ea68e868e268da68d868d068c868a868a2689a689868926890688a6882687a6870686a6858684a684868426840683a68386830682a6828680a67f867ea67e267da67d867d267ca67c867c067ba67b867b067aa67a867a267a0679a679867906788677a6778677267706762675a674a67486742674067386730671a67186712670a67086702670066fa66f866f266ea66e866e066da66d266d066c866ba66b066aa66a866a266a066986692669066826680667a667866706668666266606650664a664866426640663a663866326630662a6622661a6610660a6608660265f065ea65e865e265e065da65d865d265d065c065b265a865a265a0659a65986592658a657a65726570656865626560655865426540653a653865326530652a65286522651265086502650064fa64f264f064ea64e864e064da64d864d264d064c864b264a864a264a0649a6492649064826480647a647064626450644a644864426440643a64386432643064286420641a6410) else (if q < 15 then 0x72327230722a72287208720271ea71e871e271da71d871d271d071ca71b271aa71a871a271927190718a71787172716a715871487142713a71387122711a71187112710a71087102710070f270ea70e270da70d870d070c270a870a2709a709870927090708a7082707a70727070706a706870627052704a70427040703a70327030702a7028700a6ffa6fea6fe86fe26fe06fda6fd86fd26fba6fb86fb06faa6fa86fa26fa06f9a6f986f906f886f7a6f786f706f686f626f606f5a6f586f506f4a6f426f406f3a6f306f226f1a6f186f106f0a6f086f026f006ef26eea6ee86eda6ed86ed26ed06eca6eba6eb06eaa6ea86ea26ea06e986e926e906e826e806e786e726e706e6a6e686e626e5a6e4a6e486e426e406e3a6e386e326e306e286e206e186e0a6e086e026dfa6df86df06dea6de26de06dd86dd26dd06dca6dc86dc06db26da86da26da06d9a6d986d926d8a6d7a6d786d706d626d506d4a6d486d426d406d3a6d386d326d306d2a6d286d206d106d0a6d026d006cf86cf26cf06cea6ce86ce06cda6cd86cd26cd06cca6cb86cb26caa6ca26ca06c9a6c926c906c826c806c786c726c706c6a6c626c606c486c426c406c3a6c386c326c306c2a6c226c186c126c0a6c086c026c006bea6be86be26bda6bd86bd26bd06bc86bb86baa6ba86ba26b9a6b906b826b786b726b626b5a6b486b426b3a6b386b306b28 else (if q < 16 then 0x78da78d878d278d078ca78b078aa78a878a2789a78927890788a7888787878727870786a786878627852784878427840783a783878327830782a782278187812780a78087802780077f877f277f077ea77e277e077da77d877d277ca77c877c277b877a877a2779a779877927790778a77887780777a77787770776a7752774a774877427740773a773877327730772a77227720771877087702770076fa76f276f076ea76e876e076da76d276d076b876b276aa76a876a276a0769876927690768a76887678767276707668766276607650764a764876427640763a763876327630762a76227610760a7608760275f275ea75e875e275e075d875d275d075ba75b275b075aa75a875a275a0759a759875927580757a75787570756a75687560755a75587552754a75487540753a753275307528751a750a7502750074fa74f874f274ea74e874e074da74d874d274d074c074ba74b074aa74a874a0749a74927490748a74887472747074627450744a744874427440743a74387432743074287420741a7410740a74087402740073f273ea73e873e273da73d273d073c873b273aa73a873a2739a739273907388737a7378737273707362735a734a73487342733a73387330732273127308730272fa72e872e272da72d872d272d072c272a872a2729a729872927290728a7282727a7272727072687252724a72487242723a else 0x7ff07fea7fe87fe27fda7fd27fd07fca7fb07faa7fa87fa07f987f927f907f8a7f7a7f787f6a7f5a7f587f507f487f427f407f3a7f387f307f227f0a7f027efa7ef87ef27eea7ee27ee07eda7ed87ed07ea87e9a7e987e927e907e8a7e827e7a7e727e707e6a7e507e4a7e487e427e387e327e307e2a7e287e0a7e007dfa7df27df07dea7de87de27dd87dd07dc87db07daa7da87da07d9a7d927d907d887d7a7d787d727d627d507d4a7d487d427d3a7d387d307d227d1a7d187d127d0a7d087d027d007cf87cea7ce27cd87cd27cd07cc87ca87ca27c9a7c987c927c907c8a7c827c727c707c627c507c4a7c487c427c407c387c327c307c2a7c287c087c027bf87bea7be87be27be07bda7bd87bd27bd07bc27baa7ba27b9a7b987b927b907b8a7b887b827b7a7b727b707b6a7b687b607b5a7b4a7b487b3a7b387b327b307b2a7b227b207b187b087b027b007af27ae87ae27ada7ad87ad27ad07aca7ab87ab27aaa7aa87aa27aa07a987a927a907a8a7a887a787a727a707a6a7a627a607a527a4a7a487a427a407a3a7a387a327a307a287a207a187a127a0a7a087a0279f079ea79e279d879d279d079ca79c879c279b879b279b079aa79a879a279a0799a799879907982797a797879727970796a7958794a794879427940793a793279307928791a790a7902790078f878f278f078e878e278e0)))))
  else 0

def caseRankSixMaskAt (idx : Nat) : Nat :=
  (caseRankSixMaskChunkAt (idx / 256) >>> (16 * (idx % 256))) % 65536

private def caseRankSixMetaChunkAt (q : Nat) : Nat :=
  if q < 17 then
    (if q < 8 then (if q < 4 then (if q < 2 then (if q < 1 then 0x63355042338a334142b120250136540962b303362191332942b3621c6186a235426620640046235482f8001e00396063119643e7314a207c2022324c801222845145607063c6a0b1823903f773ef72c141f4411a72815064119892ca4393005331cd700123ce003b108062451363a2ef101fa04603ae039c0013013301f792d942fb408c528d50de52666407322f021623ef33624380230610c052f760943007409403d4231160b713d75161235022a8315000f1310272d9840410d210892007414c310933064249014623b0507f6249435130db53e461b0332622fe439e028902460228027b512361a34361317f33e640530265406421a132d252ab6046412c440802399000505b61bf52ed525b02843402241240003087222c03535280600001b1213462c6110051303391215522bd33a4040881ce7000104662d9502c01c0235c328f42d903c020694110315c31ee4193633453f9525660d232df204f40fc02ee01e700f763c151de41c132b1419722533144026802190015006a01400170433a0018010f610a10164335240e2014010a240d510a01dd410a429f241c01fc03212183201201f82180200d118000e5208240bd310a228601fd036043a96321116a23fe41a2216a118341753282228f53214321001a200f422c00402016435f31e12087101442043321231001b8009c01d7215d23c623150035115d02570204 else 0x42c40304005263c0528551ff627f21d831a0015e21ca33727297004f535f540362cda1eb826f72bb016453c043c00254301e029e83e77094128762c412a8808240b70048331d21300295436c60c2622430ec203543c1038a2411214a029602ac00ad00e3628751e9337721854267004531b1436902ad03ad425b42cd715372e8032a2370740d61a251ad3138336640db03b1216833b442206220536f116f203d33c6440463e0634da17900d242ed20fc807d219800fe037460fa20b1205a039f909141a50193135450fc631d131400a2229972da304e00c000d153d5633830f0840d2216741201b4801aa1cc600d0073008a43c673b04109722c333703a241538310517a612551c2125b43e043193406206532a641f0139f23fc631431b92415306c7080434952c30340216f01a420e83201403251be603200ac73b3415103a1514212cc621d62e540b33179018222ce40c970a9723e401b636f523d030342c342f802a4422b805b0407519752d3a0fc141aa287102c02ae0297013e00244343828630710120523410de535263ea417d421c31d021cc213f01966080233c313232db425a73145218511160ba40ba31762028011f20af300d41ce102500a44218407d012a611151d5539e52e001bf828d42a000890074103150d7025d711e42150122200401c9323541cb605d631f01da01c742a6735c41e17311211270120200) else (if q < 3 then 0x53e75185319823a902e5727463d160dba2362267430f028733f940b171c351c9625ba23971b0008d83e93354233a031f71c550b451f020830190339070b9629911b461be51cc418201d3031a43704081421f71cc70b1734c7401729d726b614aa0480314812c71d8400a00dd03b471c2535012afa0d4113913eca04543b77407427171bf00a50194421761b1602e5382530f21fa017e305183fe022b73fe6120a26f6216116c43e403f1805d51b102ff41b1007e3374724981f0130e61a6613202b94231329920f9306b20390185723452e55380332c20b442ef00d4513d630e426833c000d0018d431e73b57085405132f420e541b022a623ed0366a1cf11ea10ffa3e6909402a3409e41f751df1255414722bb00c342c68297621712bd6117604732452161010642d663e450f9109730ee221e216c2273431104015175523001a1710131f22181808372d10067a10960300253221d141152c6619741a3318603db03f2009b00f62062427d317431f943f2635152db039b0298734370a840de4030407e42399249012b53e512aa22d143d3207533ce43080128629f61b9514c531f32e920fe00b4717a61de507513fa205e215f32f543b021c4026b63a2a083740e0207840e41de0355821d115f628420fb61c1506c418731d6335e43d0007201d97290422f4184717813ed02fe205d334d433450b7639ea35e120a12d4a14b else 0x312602cd40a88062510153e2418633bf31d7300322c40230723c51ce51a160f2623f2377316540d90211617d213c30c2200381f6010201ca60445404504f72f10403221732cf232c30594103019b62c06418311940172237036e6082623053b262b582cf308420ee1070a1c21237a335701e44037374423050c351b08237006f406e037a907d43171003526710d512c4121711eb416e441640a1424142a5722d4107735b42e880fb33e9003053d65233434d31f831b222d230d541ae040a638563f0603911a8410e023e80566319304721e8823a22cf018103a460d3606f63560020425031eb22df433302c180c5119d60fe82be0385402653c1504812cf52ef4005923a03d071597237415443f64121438340dc42cb640363153262406d215902d722f5326e80036202511d10aca2eea265125d72f8401d707d41f5207d71a402906147618853b31377335d40cc43d1405c013183dc62aa12766382a126835103df739e627e62b1a079030e22ef4285312372a141cc51826255126482f101ba428c81c103017197a3e961ff008082fb71fa62a6a0c35155137d73520139025c43d91071a3d31202a11e4185710240b473a463ce13f7226f016d330272224112017b02b041c950b16409a380a3e7a1f0a14c733b70fd72c3718241e270e743c77192008522f8733663d3132c511e63c33173427e4375812600e973c160dea08b)) else (if q < 6 then (if q < 5 then 0x42d2415030368233341303c4735e61fea34c616142e30405214b12c7631152ff60c64256028283a031dd21d9022262c9a1a640077235013c020b53cb22c7403672ef307f81b000d6526f10a563fa006002be41b6416022f0440531fd0195609352f8331f0410607113ba534f523a238522bc4146415c22200032122051ef60fd11ba42ec02ca91ee4203125282b3722a40a922b6233743f97366800012bc540243390377023d20000249438810003352403f43476087a35061786056701c413c3370300030fa42f443766405510253e611a982bc42d501b6503751096363240630d7222a435892ef439903f4114b10d7527071ce815d02c6403432003139029c0111521652aa032f3317007f217a4355010d6150504332ff42ca4075632043dc42bc425831ce330d31371077526550606222427333103034005b42c1209662ca228a3315526c526e72cf02f2212e203342cf325b62bc5198627462c18278217d30e8140062cf521c03e721753233234d02a54212607250f2526392bc02f441dc21782292230d4262521d10495227626b31a1015c2031301050b602734345016103e333d60156005d3096004162181048535d9405423642a2015031d420dd33344229323a611c50cb836302132029016533cb41d952b1607772bc21bd33330168138b43e9014d0357407a003c509363ec40c2231732550153233420e700841072 else 0x32d721f0035f439601b5230461c6530462ab232070a2022c31de32ed322040f8409261ee53072392830e415270e36322524503eb00dc33c501793153219750ac13e2604e50070256233b804802c061e0636e60b643bf2037215b21022252419563e261a060a8524a703733734200232333d203c15317433e3145322762de507000cf808b03ce204e20a241ee33e0017a6002527f511752fd9290009240df61f1500d5252224723e83319407c020d4398930e11ee63a762e0808022a333b021c6024a324000d360b8605b026632d3735920760127102261f9339520ad23d3622792c1008b00a6012d422743ac41d25262522c03b34222232b009873191085238e33f85343518872ca01cc201f202723b2011d103350c8102781d7735f001c506640c5228d005882843111730e5126127551cf43e3811e012e31c641c600ab03a3333850d5613822f482ef400b71c141ef208f640652224178322d7278a2300252306f32240037a3cb53296331114100c2800f21c9004b21fc435d614d420c3147433f6329a314608560e47004302e42aa206610db611901c5016b412e42a910b0017340834359039a003d60eca23a40b8700f0079004d2001438933a262a952e9814b419223ea73e96310604543af81ee708320f0714b007131e980146377a292623d624a30bb3265423d51d450fb11e9339e314c32bc417c439c430d62af5313) else (if q < 7 then 0x70e650955005210c31e001b053d741f6409f42c2030a01d203ba931461f6525d239e3343023502ab23a880c3023f61cd53061233336e23e7017513e462e95052619e20a50215410443e6203b0234321c502e62d85224530d420b908502c952e16028105b4054017423e631bd8089014a4413627862d36060212b831433110095219e3070025e012151eb6341826720ec735143d840b9011e535c129023760210717da07a33850300311700e6a18513fc02b820f873cb301c20f6214761d6035d426f103c00af038b43cb211d216903b212b253b61169039581f8717562906201a080427b33d3427c4255327f72ce60365405126383b3423202eb419e319e32f0004462c7628d32e002ed00772182841c0047629b520110d8637f2040417361e4031802fa923e004941e442ea4367511961d0213543e843b5335b72e350b94056205b507a53e97287336f82160167207a12b1626242eb42be027401605153224831b3241a00b1709153c3a1f662f4741c42c701dc004a312022da436462be506b20fa42ee23ae510b52c0122753415132123a228521a0406243e231df022d8290509262db51f951680147424a5100407f4318423a02ea013a90800379623a63ee211e31f320e3031280ee414130b8628153ee52f440c6035e21ee128d5279616862e3433d02a680c0304340bb3178500261a520ac42c003d232c451941216606b else 0x219210d003ee32e5633751f65156137922d0206f43d430e4439142df532061306381a29d83e2333d00ca71741300428122038032737b4123207182d9738a12d0632c61d5a084807c313d0337737e322132ee41d5609521d03142237b5362609950e6137e038d438c926743cc218d00b96092a29f01e8039d4306717963b5628fa15531c241ed4288311241e8739560c56097130402a903a7416b4293301803a0224041cf624b507d21257126837e40e7628660d483e64312224c726f01d5032c40f4522f12d922d900944365523c5062113d338032d03197421a42fd42ae637d10ba02b320ba417f425f009193e642b66038113153e820b840e45359508300b283c132f77267306332d9432b40ec53a461cf51ee119c029382d0436d63b0525410b8427801cf237e301a819501e142ab6054511c11428180740401f3332a42b44214709b214e8287610b531d0328017730cb209b32de23b3641050ec60a9541003af82f540d832c763d262d76184225141b220e623a443a0230062e86051623352c951d6606c8085035b33e5423303d340955028238f21ef317d5300637353c613e6928741ea03be4065422133b552d8639301e03217225d423f61f3427a33d531e421cd0299804902835338625650a5703b231333e4035c407642c9326630ba63e651a74265229720635322523f11e411f651b95138230f40fb2051432a31f1))) else (if q < 12 then (if q < 10 then (if q < 9 then 0x432530d240d130545099615d030702c4237280956285a3fa6052630420d2404400fc02b422cd20bb61ce51cd53636180407430c640f73046238a04112109027721b3138a43dd7233736e408e337e401940a433ee63d5528160645413231f316100fb404650d8310b3180436073d4227f0008611e30334014224b2074000261f05390715540163327533b6350204a323f418332b263e7530220d102d820934257339f2045030b02ba336043b2528c610c309220c4434251413322315d410f0305202e714663b3300f415d324a41347350416a31d153a8615532c020794180341c30954069505c6323411d310f205532c9413771ad4163420970d8319642a420d44119215722fd505d108b51e46401304f017f32b4328641c460b96091028d423e23fb034f02323101021d01af33fb6391033243f122343254409140f951bd4126037f139a00b0406603cd400322b230de535462d061c5623e319182e32319627031a3437c31f6005921ac010880a953c55275541800ec9230404d23b5036f33ec0241528452553005041602f703914098415a91cf10c362c35173323c225c6313435a42f142d032fd3404334253a752ee104b341b22cc01c440e00130518401f0235f33e253e01397600360d04414018c21863359418d50db604b310e002872d02043502f2346308222eb03bd700350846139524b20054047034332aa026e21a3 else 0x42f630fc22d8225b00936380502982357032315b037110fc10a852d26333314323f02314416f32da31d5438a607f541c43a8020f0238440782c702f84223513752f0701f42cc43a1736322f733ea801e63c551a36109a1ba005e831170827071431441557236016f0183125a43b322fc02b1027e41ca639f41d730b132ef41b8325241c861d75027817972b332510113106452df12fb610e20802356332422db02212034529b635f405a30b960cb5334312580d5207f807f021e7315a13163624283725d42a7731700bd41bf433b011562f7500f52405342007d80b84116038f037b50d352cd607d331e041223890319903241e3436852c730014025323d4366034c21d540f251964196003632e3418e306440ed51f1638a614c51ac20de024b2002124050d2425d911e00a0227404173029709561eb11d5741a4381425c7099418c0031008773355319101a61a161563097434820180042715a43504080733700250014624c53d3103040be43fe33e800a934018045402f526163ed522d40c03037414f330e31fe43ed01a7021721f2824a630fa2d760a56194006440d3204630e64089328741e7535b641133814411614550a943db3410314b42ba313022e540d20062533d60fc03c803fd2362236603ed136602e223f802fc03fe03b902bb514712cd60f04344440e31ef426c80d4326b02815118504e6404203000342221) else (if q < 11 then 0x82ee326f00de53fb5391124d01f57030023744014260016c40e1019950ba1230328142f2722950fd61fd6360a3d702ef40fa230e31c9210081e9515d617a5008610202724202907562ef504b0286430e223030f933404219411c41f3723f73560055215611d753336137330441450206036b00e201aa52d733a034114304025b3083826543d25096601e53b50021415f929700cb4040028e730413e950ee30a943bd737c5038610f6018a10022874063026701c3404c02a8429252b310ee53ed63d6209732c3821711f8234f00c430a543d56342510e40b54050728f730624033075031042876267507731364330432e4242729f7385107551a2626e42a34018337f03b5240773fc63526234518023d73182813d92be00f542b5530563a4835b22e903a9015b62ed614222aa335672cd02c5426b015910ef515052201403420a02dc418a015f226543e13405338842b0532763b240c8401c72c073f0339222774323228221d7015d0269031c009a01e562f85044503032e603ef236443ab422692b3017d50b86175533100bb206c22b4413f3222029d223d4418539f00e4439f31cc41f861f851693300419f326742c8517d11dd028f71a240a702cc412433fa01ad21fd634f604f400c70ac41087005001940ac93b313195046123d60d5032d21c5724a31ac022a0247133c411e230c418103d100db61966366537341db3278 else 0x33d7209133c3806b51c16237140711bfa032a0ba031b0205420840687077723221260240329b740311016165628051fe427f0225018740384082434f41b3421d733c408d7079406711cc23b943524309437801e39220510d10835091429d00707284011b40cb041d93c161a7529031a7002d835f722012675340434002af0338434c0271721652ca126f6307508591b043c5000e52c1510c44198202011203e143ec91c2530e106b0346028a92c79215929db000822c0350721d61e1a2c1531412d301fe438673d3000572c44190432d7217118211c9a2d0a2bc03ff02fd10b123c941c290ba037543bb413b5332524910b442a102764171015703b7725b02b54135532412db33070384817570ba12ef5136037d4136026441c3029240eb118550945143106c0202408f00c770de6282a23e705d837d015540ce03810317714712e05080107d12f8a094a000036a026a43de41bc7299713d8275037040f3523e532312e95287021b9352413972c7705b728d70b8420772aa4301713c608410f95335412b42bb314d702221bf017861c212f55032401102a1415702bd82c423fa321854116101822d206b033a0251626660d733f02255416c03a691cc51786374112652f5001d70a503c541fc410c314e22e221e1018021f842e7422e7087700722ee611d51d131cf430b40da3365706f71a640a3418f536e319533ed40a541e0)) else (if q < 14 then (if q < 13 then 0x30943044414441626042622f6153410b22a9201e02e330f2a1f151a0401202d2002231c52122039402cb32375299505932b500aa000600ba22b341d612b352e600754022000f52e8334f227a818532af4077000d625223cb4275401f0076001063d7101c21df4254519e607a4078210f000a825220cc302862f0623c20720001517943aa4049412d4280424f413a53fa6001400f30fb300280793077020371eea363600f60750285304863e5519553f0101e2077404520d300b8404823d662f5603340613045309360c8311d4248322a31bf404a71f362793085400202e830fe23934132625d50bb237f3080201c52a6602752e3007a403c007c83354041001f12a9517430724072611250fa53a2009d30b6217e03e0034d40fe634051f863fb806633a821790260434a01a8419912ca52d92061406f0135605c1235532c309123f722c0807a2235333b609651d710915000019d42dc018a42d413d660593331723023e902f000cd402e40fd024e5381602c037c0229901e922d9077922c43bc310002332202618563f86159535122ca82e931887039424040a270fea411a3ed121812c302bc03b850635120637000c13184215e40390186021c6136532a62519159023b4237211930fd804b6118538a23a54385008f628c53771179223f21b432ca9237415900e1615b52006261536680772262303860b461b303e222b542f3 else 0x50013099725240085056635c10184252037e21cf236300167310524c41c53066031130b7201a730d61e9536042e1210d50d0635920db03864129714c8366011c51f3131240933008604343ae440f420643b843f3436b61dd53114001035283b50027310d436e61d153655144817440272084732c62ee52c40409325d003a22d3040c73311178519100834033639533514346324732f84415709262ff0033208802aa034b410d7097a30a632601ef40e5106611cf407b90644357003e039291ce40ea529f52be2085a3fc00c6329f434122c121a7631e60d8602f1401618251d0914b4071415802f5209402d9441010942326806442f970f661b263a073d54387804622c9306021fe63a812c1537f43c4935e014342dd50e460e8110903e6403721742293704503495125511260bb03223052414b241740230144935f538552d021ce0380314151fd637212c653378072024370463409405b723d033c0172614ea21762755003224a435431ff6247009f922a023a020e9366036701480227622a51dd437742f5327901df41ba22616143226621e9431011c5504753bf633200fa32c1807532ab02367405a41a60b162d2537d416140f630c5632a6176a2a9333543f5422a031d230203da801f52021222024c222d21c103e483ed73e7122d539543c201d013cb1174007b403d90464244703d22af328c0191534d6413614b5374) else (if q < 15 then 0x838a738013af52de424b3305326102d50315432720ca822073ed127813b5005f22e0729b026f42b250e8318501d6626f61263403038801c242da53b0632753885326333242d78178016950722332427901e222b142b763cb20bf02b2025502bf433273fa6144a13a24054300014b50c5622c11fd50f020997286016a41729404014e52a951a6229010c671f88249223642db323400d701b353b46029136e82c10132022f22c3302f234203fa539323b822a143fa5247105753f813ac5315522a417921a6240f234c437f61735087639011a0823d0356013d203853d2237c321d33208403010941e96037515b635e42e04392328532b30099414281c2537e104e31ad214c0404109d6198527e54017064328081c6029a435621393284002f50346005124a2145231203d550d411f1541b332331f032be31b032633175528612565274636521c221e630c80294212f707a120031a50090028050fe606223c370f981cf422d00e78091415b305b517f61235392617f2335327021b76305a2756306311e4228424701eb229b0149809f51595372630d30302222406b335c805423446048641b20b73155235d50c65282622d039940d50359026301d441a9409912de6179603451bf435e219003d6327e3118036d0082741180ba23c441d112e35033302772a94085226b41d063e830b401f9608363e90365323032e821b0010c5139 else (if q < 16 then 0x25980d031be70d2507110b92351235b00f001de841171f0135b501c235e01ee40e650366191136253ea21b6025a70d400e8305c237d70af5186633d501e637e324930d34326412f501050451373310c33e732a9335f327533c112ab531051c5635d229d414d01e920fd81d503f0528f630212c93393016e002c503960fb435b84057075218801b9823e2218040212d761ac517651a50097326c2137505451e1635b3350217322c6038c03cb41eb525161743032330f414e42d3036340d78352514b11cd438f33b3402a6008a26360075237233100d5805102a7026c321623ec43f052b46317109523d523af0145105471d78094215a406c03f80142317a514e63f9515c82ca0192328d4251311c21fb21a2615c23ca21c34097109f51b3538f50821367537b23ff229f4235235233b621ab6388132a70660105216210c1635453d1238001ce3042302c70fc03cf819e526b51f262fd42e920b932cd322c80c620be60c360102229305d51e060e682303313413d03624363419c023c027511f36235540762b44174216d010133d161bd429743ff40bc426942e443ca601a53ec23c130a8032343053363730052da835e4169226e73776265521700a130ac01be72be3169429052b261ef44062401107a403503e890fc416601ec43cd1405307a427403b032c621dd72fd510f613d338f31c1428a601c6254433c307d72c90270 else 0x5235420e408b42fa430a4148402c509710322032022041f9041c00f943fc531e030f30c361df535653a01374204440d4204b02df440d03fc505123a13274514a616952782395214d331440b00066006523594263441a00f8041b13956100337b33b2438e63b662e14079340772de31682375830061d4624020d002da634361ad6402432222be237434180278a37360ee40c302c72101324b43a530d462b20086006d315953ce51650316038332023062441c32d862daa099641c60f902b673e681c9304b51c642ff23e5440b03d92360606642d8329000a8303921a541b9522160ac3156233e50a86300337d80b403c6404b041a41af81a2535e12be30d040d0638f0057937b01f6011401e4034e03ac938a637b33a723810324419a40ca9174633b123e514d22ed213d428650c251b21274610d323e00634337937e00ee4291540661c9126b124943ee2249000013590406418940af002b40ae90d2135e53706221232d437e3194010b434b03269175506f52bc437b31a2428b620063b4a2be52b52390024582db000901bb041571d5428d6392a2c452cf6263209541983382a022005431a62307223e4138614162e6626c62df61cca01f325680f971cf015a40ad3056413052af214480fc418b70ad63bf6195209280d2426d7145432c32e140ee501a6324211803e54131501861f210b730d82404014c)))))
  else 0

def caseRankSixMetaAt (idx : Nat) : Nat :=
  (caseRankSixMetaChunkAt (idx / 256) >>> (16 * (idx % 256))) % 65536

def findCaseRankSixIdx (m : Nat) : Nat :=
  withNatVal (bsearchStep caseRankSixMaskAt 4348 4096 m 0) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 2048 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 1024 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 512 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 256 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 128 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 64 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 32 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 16 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 8 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 4 m idx) fun idx =>
  withNatVal (bsearchStep caseRankSixMaskAt 4348 2 m idx) fun idx =>
  bsearchStep caseRankSixMaskAt 4348 1 m idx


def canonCosetSix (x : Nat) : Nat :=
  withNatVal (if x.testBit 0 then x ^^^ 16897 else x) fun x1 =>
    if x1.testBit 2 then x1 ^^^ 692 else x1

def inPlaneSixBool (x : Nat) : Bool :=
  (x == 16897) || (x == 692) || (x == (16897 ^^^ 692))

def needsCaseRankSixTable (c : Nat) : Bool :=
  withNatVal (c ^^^ 16897) fun dB =>
    withNatVal (c ^^^ 692) fun dC =>
      withNatVal (c ^^^ (16897 ^^^ 692)) fun dD =>
        (!isLeOneWedgeBool c) && (!isLeOneWedgeBool dB) &&
        (!isLeOneWedgeBool dC) && (!isLeOneWedgeBool dD) &&
        decide (2 ≤ (if pfaffianBool c then 1 else 0) + (if pfaffianBool dB then 1 else 0) +
          (if pfaffianBool dC then 1 else 0) + (if pfaffianBool dD then 1 else 0))

def checkCaseRankSixAll : Bool :=
  ((List.finRange 12).all fun rIdx =>
    checkSixWedgeCover (caseRankSixRepCover rIdx) 16897 692 (caseRankSixRepMask rIdx)) &&
  allRange 0 1054 (fun gIdx =>
    withNatVal (stabPlaneMatAt gIdx) fun A =>
      (matMul A (stabPlaneInvAt gIdx) == matId) &&
      inPlaneSixBool (pullMask A 16897) &&
      inPlaneSixBool (pullMask A 692)) &&
  allRange 0 4348 (fun idx =>
    withNatVal (caseRankSixMaskAt idx) fun c =>
      withNatVal (caseRankSixMetaAt idx) fun metaVal =>
        withNatVal (metaVal % 4096) fun gIdx =>
          withNatVal (metaVal >>> 12) fun rIdx =>
            (gIdx < 1054) && (rIdx < 12) &&
            (canonCosetSix (pullMask (stabPlaneMatAt gIdx) c) == caseRankSixRepMaskAt rIdx)) &&
  allRange 0 8192 (fun k =>
    withNatVal ((k % 2) <<< 1 ||| ((k >>> 1) <<< 3)) fun c =>
      !needsCaseRankSixTable c ||
        withNatVal (findCaseRankSixIdx c) fun idx =>
          (idx < 4348) && (caseRankSixMaskAt idx == c))

theorem checkCaseRankSixAll_ok : checkCaseRankSixAll = true := by decide +kernel

private theorem compress_zero_two {c : Nat} (hc : c < 32768)
    (hb0 : c.testBit 0 = false) (hb2 : c.testBit 2 = false) :
    ∃ k < 8192, ((k % 2) <<< 1 ||| ((k >>> 1) <<< 3)) = c := by
  let k := (if c.testBit 1 then 1 else 0) ||| ((c >>> 3) <<< 1)
  have hk_lt : k < 8192 :=
    Nat.or_lt_two_pow (n := 13) (by split <;> omega) (by change (c / 8) * 2 < 2 ^ 13; omega)
  refine ⟨k, hk_lt, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  dsimp only [k]
  by_cases hi0 : i = 0
  · subst hi0; simp [hb0, Nat.testBit_or, Nat.testBit_shiftLeft]
  · by_cases hi1 : i = 1
    · subst hi1
      change (((if c.testBit 1 then 1 else 0) ||| ((c >>> 3) <<< 1)) % 2 ^ 1 <<< 1 ||| _).testBit 1 = c.testBit 1
      simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
    · by_cases hi2 : i = 2
      · subst hi2
        change (((if c.testBit 1 then 1 else 0) ||| ((c >>> 3) <<< 1)) % 2 ^ 1 <<< 1 ||| _).testBit 2 = c.testBit 2
        simp [hb2, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      · have hge3 : i ≥ 3 := by omega
        change (((if c.testBit 1 then 1 else 0) ||| ((c >>> 3) <<< 1)) % 2 ^ 1 <<< 1 |||
          ((((if c.testBit 1 then 1 else 0) ||| ((c >>> 3) <<< 1)) >>> 1) <<< 3)).testBit i = c.testBit i
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
        have hnot1 : ¬ (i - 1 < 1) := by omega
        simp only [show i ≥ 1 by omega, decide_true, Bool.true_and, hnot1, decide_false,
          Bool.false_and, Bool.false_or]
        rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_or,
          Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        have hadd : 3 + (1 + (i - 3) - 1) = i := by omega
        have h1ne : (if c.testBit 1 then 1 <<< 0 else 0).testBit (1 + (i - 3)) = false := by
          rw [testBit_ite_single]
          have : (0 == 1 + (i - 3)) = false := beq_eq_false_iff_ne.mpr (by omega)
          rw [this, Bool.and_false]
        simp [hge3, h1ne, hadd]

private theorem hasMaskWedgeCover_six_canonPlaneSix_coset (c : Nat) (hc : c < 32768)
    (hb0 : c.testBit 0 = false) (hb2 : c.testBit 2 = false) :
    HasMaskWedgeCover 6 [16897, 692, c] := by
  let dA := c
  let dB := c ^^^ 16897
  let dC := c ^^^ 692
  let dD := c ^^^ (16897 ^^^ 692)
  have hdB_lt : dB < 32768 := xor_lt_pow_fifteen hc (by omega)
  have hdC_lt : dC < 32768 := xor_lt_pow_fifteen hc (by omega)
  have hdD_lt : dD < 32768 := xor_lt_pow_fifteen hc (by omega)
  have hFromCoset : ∀ d : Nat, (d = dA ∨ d = dB ∨ d = dC ∨ d = dD) →
      HasMaskWedgeCover 1 [d] → HasMaskWedgeCover 6 [16897, 692, c] := by
    intro d hd h1
    have h51 := hasMaskWedgeCover_append hasMaskWedgeCover_five_canonPlaneSix h1
    refine hasMaskWedgeCover_of_span h51 fun h y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact h 16897 (by simp)
    · exact h 692 (by simp)
    · rcases hd with rfl | rfl | rfl | rfl
      · exact h c (by simp)
      · have hx : (c ^^^ 16897) ^^^ 16897 = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [← hx]; exact inWedgeSpan_xor (h dB (by simp)) (h 16897 (by simp))
      · have hx : (c ^^^ 692) ^^^ 692 = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [← hx]; exact inWedgeSpan_xor (h dC (by simp)) (h 692 (by simp))
      · have hx : ((c ^^^ (16897 ^^^ 692)) ^^^ 16897) ^^^ 692 = c := by
          rw [Nat.xor_assoc, Nat.xor_assoc, ← Nat.xor_assoc 16897 692 16897,
            Nat.xor_comm 16897 692, Nat.xor_assoc 692 16897 16897, Nat.xor_self,
            Nat.xor_zero, Nat.xor_self, Nat.xor_zero]
        rw [← hx]
        exact inWedgeSpan_xor (inWedgeSpan_xor (h dD (by simp)) (h 16897 (by simp))) (h 692 (by simp))
  by_cases hwA : isLeOneWedgeBool dA = true
  · exact hFromCoset dA (Or.inl rfl) (hasMaskWedgeCover_one_of_isLeOneWedgeBool hc hwA)
  · by_cases hwB : isLeOneWedgeBool dB = true
    · exact hFromCoset dB (Or.inr (Or.inl rfl)) (hasMaskWedgeCover_one_of_isLeOneWedgeBool hdB_lt hwB)
    · by_cases hwC : isLeOneWedgeBool dC = true
      · exact hFromCoset dC (Or.inr (Or.inr (Or.inl rfl)))
          (hasMaskWedgeCover_one_of_isLeOneWedgeBool hdC_lt hwC)
      · by_cases hwD : isLeOneWedgeBool dD = true
        · exact hFromCoset dD (Or.inr (Or.inr (Or.inr rfl)))
            (hasMaskWedgeCover_one_of_isLeOneWedgeBool hdD_lt hwD)
        · by_cases hneed : needsCaseRankSixTable c = false
          · have hwA' : isLeOneWedgeBool dA = false := Bool.eq_false_iff.mpr hwA
            have hwB' : isLeOneWedgeBool dB = false := Bool.eq_false_iff.mpr hwB
            have hwC' : isLeOneWedgeBool dC = false := Bool.eq_false_iff.mpr hwC
            have hwD' : isLeOneWedgeBool dD = false := Bool.eq_false_iff.mpr hwD
            unfold needsCaseRankSixTable at hneed
            simp only [withNatVal_eq] at hneed
            change (!isLeOneWedgeBool dA && !isLeOneWedgeBool dB && !isLeOneWedgeBool dC &&
              !isLeOneWedgeBool dD && _) = false at hneed
            rw [hwA', hwB', hwC', hwD'] at hneed
            simp only [Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at hneed
            have hthree :
                (pfaffianBool dA = false ∧ pfaffianBool dB = false ∧ pfaffianBool dC = false) ∨
                (pfaffianBool dA = false ∧ pfaffianBool dB = false ∧ pfaffianBool dD = false) ∨
                (pfaffianBool dA = false ∧ pfaffianBool dC = false ∧ pfaffianBool dD = false) ∨
                (pfaffianBool dB = false ∧ pfaffianBool dC = false ∧ pfaffianBool dD = false) := by
              cases hA_pf : pfaffianBool dA <;> cases hB_pf : pfaffianBool dB <;>
                cases hC_pf : pfaffianBool dC <;> cases hD_pf : pfaffianBool dD <;>
                simp [hA_pf, hB_pf, hC_pf, hD_pf] at hneed ⊢
            rcases hthree with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · have h222 := hasMaskWedgeCover_append
                (hasMaskWedgeCover_append (hasMaskWedgeCover_two_of_pfaffian_false hc h1)
                  (hasMaskWedgeCover_two_of_pfaffian_false hdB_lt h2))
                (hasMaskWedgeCover_two_of_pfaffian_false hdC_lt h3)
              refine hasMaskWedgeCover_of_span h222 fun h y hy => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · have hx : dA ^^^ dB = 16897 := by dsimp [dA, dB]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dA (by simp)) (h dB (by simp))
              · have hx : dA ^^^ dC = 692 := by dsimp [dA, dC]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dA (by simp)) (h dC (by simp))
              · exact h dA (by simp [dA])
            · have h222 := hasMaskWedgeCover_append
                (hasMaskWedgeCover_append (hasMaskWedgeCover_two_of_pfaffian_false hc h1)
                  (hasMaskWedgeCover_two_of_pfaffian_false hdB_lt h2))
                (hasMaskWedgeCover_two_of_pfaffian_false hdD_lt h3)
              refine hasMaskWedgeCover_of_span h222 fun h y hy => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · have hx : dA ^^^ dB = 16897 := by dsimp [dA, dB]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dA (by simp)) (h dB (by simp))
              · have hx : dB ^^^ dD = 692 := by
                  dsimp [dB, dD]
                  rw [← Nat.xor_assoc, Nat.xor_assoc c 16897 c, Nat.xor_comm 16897 c,
                    ← Nat.xor_assoc c c 16897, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc,
                    Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dB (by simp)) (h dD (by simp))
              · exact h dA (by simp [dA])
            · have h222 := hasMaskWedgeCover_append
                (hasMaskWedgeCover_append (hasMaskWedgeCover_two_of_pfaffian_false hc h1)
                  (hasMaskWedgeCover_two_of_pfaffian_false hdC_lt h2))
                (hasMaskWedgeCover_two_of_pfaffian_false hdD_lt h3)
              refine hasMaskWedgeCover_of_span h222 fun h y hy => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · have hx : dC ^^^ dD = 16897 := by
                  dsimp [dC, dD]
                  rw [← Nat.xor_assoc, Nat.xor_assoc c 692 c, Nat.xor_comm 692 c,
                    ← Nat.xor_assoc c c 692, Nat.xor_self, Nat.zero_xor, Nat.xor_comm 16897 692,
                    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dC (by simp)) (h dD (by simp))
              · have hx : dA ^^^ dC = 692 := by dsimp [dA, dC]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dA (by simp)) (h dC (by simp))
              · exact h dA (by simp [dA])
            · have h222 := hasMaskWedgeCover_append
                (hasMaskWedgeCover_append (hasMaskWedgeCover_two_of_pfaffian_false hdB_lt h1)
                  (hasMaskWedgeCover_two_of_pfaffian_false hdC_lt h2))
                (hasMaskWedgeCover_two_of_pfaffian_false hdD_lt h3)
              refine hasMaskWedgeCover_of_span h222 fun h y hy => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              rcases hy with rfl | rfl | rfl
              · have hx : dC ^^^ dD = 16897 := by
                  dsimp [dC, dD]
                  rw [← Nat.xor_assoc, Nat.xor_assoc c 692 c, Nat.xor_comm 692 c,
                    ← Nat.xor_assoc c c 692, Nat.xor_self, Nat.zero_xor, Nat.xor_comm 16897 692,
                    ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dC (by simp)) (h dD (by simp))
              · have hx : dB ^^^ dD = 692 := by
                  dsimp [dB, dD]
                  rw [← Nat.xor_assoc, Nat.xor_assoc c 16897 c, Nat.xor_comm 16897 c,
                    ← Nat.xor_assoc c c 16897, Nat.xor_self, Nat.zero_xor, ← Nat.xor_assoc,
                    Nat.xor_self, Nat.zero_xor]
                rw [← hx]; exact inWedgeSpan_xor (h dB (by simp)) (h dD (by simp))
              · have hx : (dB ^^^ dC) ^^^ dD = c := by
                  dsimp [dB, dC, dD]
                  apply Nat.eq_of_testBit_eq
                  intro i; simp only [Nat.testBit_xor]
                  cases c.testBit i <;> cases (16897 : Nat).testBit i <;>
                    cases (692 : Nat).testBit i <;> rfl
                rw [← hx]
                exact inWedgeSpan_xor (inWedgeSpan_xor (h dB (by simp)) (h dC (by simp))) (h dD (by simp))
          · have hneed_true : needsCaseRankSixTable c = true := Bool.eq_true_of_not_eq_false hneed
            have hok := checkCaseRankSixAll_ok
            unfold checkCaseRankSixAll at hok
            simp only [Bool.and_eq_true] at hok
            obtain ⟨⟨⟨hreps_all, hg1_all⟩, hentries_all⟩, hexh_all⟩ := hok
            rw [List.all_eq_true] at hreps_all
            obtain ⟨k, hk_lt, hk_eq⟩ := compress_zero_two hc hb0 hb2
            have hfind := allRange_ok _ 8192 0 hexh_all k (Nat.zero_le _) hk_lt
            dsimp only at hfind
            simp only [withNatVal_eq] at hfind
            rw [hk_eq, hneed_true] at hfind
            simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
              beq_iff_eq] at hfind
            obtain ⟨hidx_lt, hmask_eq⟩ := hfind
            have hent := allRange_ok _ 4348 0 hentries_all (findCaseRankSixIdx c) (Nat.zero_le _) hidx_lt
            dsimp only at hent
            simp only [withNatVal_eq] at hent
            rw [hmask_eq] at hent
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hent
            obtain ⟨⟨hgIdx_lt, hrIdx_lt⟩, hcanon_eq⟩ := hent
            let metaVal := caseRankSixMetaAt (findCaseRankSixIdx c)
            let gIdx := metaVal % 4096
            let rIdx := metaVal >>> 12
            let repFin : Fin 12 := ⟨rIdx, hrIdx_lt⟩
            have hrep_eq : caseRankSixRepMaskAt rIdx = caseRankSixRepMask repFin :=
              caseRankSixRepMaskAt_eq repFin
            rw [hrep_eq] at hcanon_eq
            have hg_ok := allRange_ok _ 1054 0 hg1_all gIdx (Nat.zero_le _) hgIdx_lt
            dsimp only at hg_ok
            simp only [withNatVal_eq, Bool.and_eq_true, beq_iff_eq, inPlaneSixBool,
              Bool.or_eq_true] at hg_ok
            obtain ⟨⟨hAB, hpM6⟩, hpB6⟩ := hg_ok
            have hrep_cov : HasMaskWedgeCover 6 [16897, 692, caseRankSixRepMask repFin] :=
              hasMaskWedgeCover_of_checkSixWedgeCover (hreps_all repFin (List.mem_finRange repFin))
            refine hasMaskWedgeCover_of_pullMask hAB (S := [16897, 692, c]) ?_
            change HasMaskWedgeCover 6 [pullMask _ 16897, pullMask _ 692, pullMask _ c]
            refine hasMaskWedgeCover_of_span hrep_cov fun h y hy => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
            have hInP : ∀ z, (z = 16897 ∨ z = 692) ∨ z = (16897 ^^^ 692) →
                InWedgeSpan _ _ z := by
              rintro z ((rfl | rfl) | rfl)
              · exact h 16897 (by simp)
              · exact h 692 (by simp)
              · exact inWedgeSpan_xor (h 16897 (by simp)) (h 692 (by simp))
            rcases hy with rfl | rfl | rfl
            · exact hInP _ hpM6
            · exact hInP _ hpB6
            · have hRep := h (caseRankSixRepMask repFin) (by simp)
              rw [← hcanon_eq] at hRep
              unfold canonCosetSix at hRep
              rw [withNatVal_eq] at hRep
              let pc := pullMask (stabPlaneMatAt gIdx) c
              change InWedgeSpan _ _ pc
              by_cases hb0_pc : pc.testBit 0
              · simp only [pc, hb0_pc, ite_true] at hRep
                by_cases hb2_pc : (pc ^^^ 16897).testBit 2
                · simp only [hb2_pc, ite_true] at hRep
                  have hx : ((pc ^^^ 16897) ^^^ 692) ^^^ 692 ^^^ 16897 = pc := by
                    rw [Nat.xor_assoc (pc ^^^ 16897) 692 692, Nat.xor_self, Nat.xor_zero,
                      Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                  rw [← hx]
                  exact inWedgeSpan_xor (inWedgeSpan_xor hRep (h 692 (by simp))) (h 16897 (by simp))
                · simp only [hb2_pc, Bool.false_eq_true, ite_false] at hRep
                  have hx : (pc ^^^ 16897) ^^^ 16897 = pc := by
                    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                  rw [← hx]; exact inWedgeSpan_xor hRep (h 16897 (by simp))
              · simp only [pc, hb0_pc, Bool.false_eq_true, ite_false] at hRep
                by_cases hb2_pc : pc.testBit 2
                · simp only [hb2_pc, ite_true] at hRep
                  have hx : (pc ^^^ 692) ^^^ 692 = pc := by
                    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                  rw [← hx]; exact inWedgeSpan_xor hRep (h 692 (by simp))
                · simp only [hb2_pc, Bool.false_eq_true, ite_false] at hRep
                  exact hRep

/-- Any triple `[gA, gB, gC]` whose first two generators span an all-rank-six plane is covered by at
most six wedges. -/
theorem hasMaskWedgeCover_six_of_all_pfaffian_true {gA gB gC : Nat}
    (hA : gA < 32768) (hB : gB < 32768) (hC : gC < 32768)
    (hpfA : pfaffianBool gA = true) (hpfB : pfaffianBool gB = true)
    (hpfAB : pfaffianBool (gA ^^^ gB) = true) :
    HasMaskWedgeCover 6 [gA, gB, gC] := by
  have hgAZ : gA ≠ 0 := by intro h; subst h; cases hpfA
  obtain ⟨seq, hcanon⟩ := exists_norm_elemSeq hgAZ hA
  have hpfR : pfaffianBool (applyElemSeq seq gA) = true := by
    rw [pfaffianBool_applyElemSeq, hpfA]
  have hrEq : applyElemSeq seq gA = 16897 := by
    rcases hcanon with h1 | h2 | h3
    · rw [h1] at hpfR; cases hpfR
    · rw [h2] at hpfR; cases hpfR
    · exact h3
  let qB := applyElemSeq seq gB
  let qC := applyElemSeq seq gC
  have hqB_lt : qB < 32768 := applyElemSeq_lt seq hB
  have hqC_lt : qC < 32768 := applyElemSeq_lt seq hC
  have hpf_qB : pfaffianBool qB = true := by dsimp [qB]; rw [pfaffianBool_applyElemSeq, hpfB]
  have hpf_qBX : pfaffianBool (16897 ^^^ qB) = true := by
    have hx : 16897 ^^^ qB = applyElemSeq seq (gA ^^^ gB) := by rw [applyElemSeq_xor, hrEq]
    rw [hx, pfaffianBool_applyElemSeq, hpfAB]
  refine hasMaskWedgeCover_of_applyElemSeq seq (S := [gA, gB, gC]) ?_
  change HasMaskWedgeCover 6 [applyElemSeq seq gA, qB, qC]
  rw [hrEq]
  let b := if qB.testBit 0 then 16897 ^^^ qB else qB
  have hb_lt : b < 32768 := by
    dsimp [b]; split
    · exact xor_lt_pow_fifteen (by omega) hqB_lt
    · exact hqB_lt
  have hb0 : b.testBit 0 = false := by
    dsimp [b]; by_cases h0 : qB.testBit 0 <;> simp [h0]
  have hpf_b : pfaffianBool b = true := by
    dsimp [b]; split
    · exact hpf_qBX
    · exact hpf_qB
  have hpf_bX : pfaffianBool (16897 ^^^ b) = true := by
    dsimp [b]; split
    · have hx : 16897 ^^^ (16897 ^^^ qB) = qB := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [hx]; exact hpf_qB
    · exact hpf_qBX
  obtain ⟨hAB, hpM6, hpB⟩ := spPlane_lookup_spec hb_lt hb0 hpf_b hpf_bX
  let A := spPlaneMatAt (findSpPlaneIdx b)
  have hcovB : HasMaskWedgeCover 6 [16897, b, qC] := by
    refine hasMaskWedgeCover_of_pullMask hAB (S := [16897, b, qC]) ?_
    change HasMaskWedgeCover 6 [pullMask A 16897, pullMask A b, pullMask A qC]
    rw [hpM6]
    let rC := pullMask A qC
    let c := canonCosetSix rC
    have hrC_lt : rC < 32768 := pullMask_lt A qC
    have hc1_lt : (if rC.testBit 0 then rC ^^^ 16897 else rC) < 32768 := by
      split
      · exact xor_lt_pow_fifteen hrC_lt (by omega)
      · exact hrC_lt
    have hc_lt : c < 32768 := by
      dsimp [c, canonCosetSix]; rw [withNatVal_eq]; split
      · exact xor_lt_pow_fifteen hc1_lt (by omega)
      · exact hc1_lt
    have hc_b0 : c.testBit 0 = false := by
      dsimp [c, canonCosetSix]; rw [withNatVal_eq]
      have h1 : (if rC.testBit 0 then rC ^^^ 16897 else rC).testBit 0 = false := by
        by_cases h0 : rC.testBit 0 <;> simp [h0]
      by_cases h2 : (if rC.testBit 0 then rC ^^^ 16897 else rC).testBit 2 <;> simp [h2, h1]
    have hc_b2 : c.testBit 2 = false := by
      dsimp [c, canonCosetSix]; rw [withNatVal_eq]
      by_cases h2 : (if rC.testBit 0 then rC ^^^ 16897 else rC).testBit 2 <;> simp [h2]
    have hcovC := hasMaskWedgeCover_six_canonPlaneSix_coset c hc_lt hc_b0 hc_b2
    refine hasMaskWedgeCover_of_span hcovC fun h y hy => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact h 16897 (by simp)
    · rcases hpB with hEq | hEq <;> rw [hEq]
      · exact h 692 (by simp)
      · exact inWedgeSpan_xor (h 692 (by simp)) (h 16897 (by simp))
    · have hC_in := h c (by simp)
      dsimp only [c, canonCosetSix] at hC_in
      rw [withNatVal_eq] at hC_in
      change InWedgeSpan _ _ rC
      by_cases h0 : rC.testBit 0
      · simp only [h0, ite_true] at hC_in
        by_cases h2 : (rC ^^^ 16897).testBit 2
        · simp only [h2, ite_true] at hC_in
          have hx : ((rC ^^^ 16897) ^^^ 692) ^^^ 692 ^^^ 16897 = rC := by
            rw [Nat.xor_assoc (rC ^^^ 16897) 692 692, Nat.xor_self, Nat.xor_zero,
              Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [← hx]
          exact inWedgeSpan_xor (inWedgeSpan_xor hC_in (h 692 (by simp))) (h 16897 (by simp))
        · simp only [h2, Bool.false_eq_true, ite_false] at hC_in
          have hx : (rC ^^^ 16897) ^^^ 16897 = rC := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [← hx]; exact inWedgeSpan_xor hC_in (h 16897 (by simp))
      · simp only [h0, Bool.false_eq_true, ite_false] at hC_in
        by_cases h2 : rC.testBit 2
        · simp only [h2, ite_true] at hC_in
          have hx : (rC ^^^ 692) ^^^ 692 = rC := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
          rw [← hx]; exact inWedgeSpan_xor hC_in (h 692 (by simp))
        · simp only [h2, Bool.false_eq_true, ite_false] at hC_in
          exact hC_in
  refine hasMaskWedgeCover_of_span hcovB fun h y hy => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · exact h 16897 (by simp)
  · dsimp only [b] at h
    by_cases h0 : qB.testBit 0
    · simp only [h0, ite_true] at h
      have hx : 16897 ^^^ (16897 ^^^ qB) = qB := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← hx]; exact inWedgeSpan_xor (h 16897 (by simp)) (h (16897 ^^^ qB) (by simp))
    · simp only [h0, Bool.false_eq_true, ite_false] at h
      exact h qB (by simp)
  · exact h qC (by simp)

/-! ### Case 2: Monochromatic `pfaffianBool = false` plane (`⟨513, y, c⟩`) -/

def tenSplitUA : Fin 10 → Fin 64 := ![1, 1, 1, 1, 2, 3, 2, 3, 2, 3]
def tenSplitVA : Fin 10 → Fin 64 := ![2, 6, 10, 14, 5, 5, 9, 9, 13, 13]
def tenSplitUB : Fin 10 → Fin 64 := ![4, 4, 5, 5, 4, 4, 6, 7, 6, 7]
def tenSplitVB : Fin 10 → Fin 64 := ![8, 9, 8, 9, 10, 11, 8, 8, 10, 11]

theorem tenSplit_xor_eq (s : Fin 10) :
    wedgeBitMask (tenSplitUA s).val (tenSplitVA s).val ^^^
      wedgeBitMask (tenSplitUB s).val (tenSplitVB s).val = 513 := by
  revert s; decide +kernel

def hasThreeWedgeSplitBool (y : Nat) : Bool :=
  (List.finRange 10).any fun s =>
    isLeOneWedgeBool (y ^^^ wedgeBitMask (tenSplitUA s).val (tenSplitVA s).val) ||
    isLeOneWedgeBool (y ^^^ wedgeBitMask (tenSplitUB s).val (tenSplitVB s).val)

theorem hasMaskWedgeCover_three_of_split {y : Nat} (hy : y < 32768)
    (hsp : hasThreeWedgeSplitBool y = true) : HasMaskWedgeCover 3 [513, y] := by
  simp only [hasThreeWedgeSplitBool, List.any_eq_true, Bool.or_eq_true] at hsp
  obtain ⟨s, _, hbranch⟩ := hsp
  let wA := wedgeBitMask (tenSplitUA s).val (tenSplitVA s).val
  let wB := wedgeBitMask (tenSplitUB s).val (tenSplitVB s).val
  have hwA_cov : HasMaskWedgeCover 1 [wA] :=
    hasMaskWedgeCover_single_wedge (tenSplitUA s).isLt (tenSplitVA s).isLt
  have hwB_cov : HasMaskWedgeCover 1 [wB] :=
    hasMaskWedgeCover_single_wedge (tenSplitUB s).isLt (tenSplitVB s).isLt
  have h513 : wA ^^^ wB = 513 := tenSplit_xor_eq s
  rcases hbranch with hYA | hYB
  · have hwC_cov := hasMaskWedgeCover_one_of_isLeOneWedgeBool
      (xor_lt_pow_fifteen hy (wedgeBitMask_lt _ _)) hYA
    have h111 := hasMaskWedgeCover_append (hasMaskWedgeCover_append hwA_cov hwB_cov) hwC_cov
    refine hasMaskWedgeCover_of_span h111 fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rw [← h513]; exact inWedgeSpan_xor (h wA (by simp)) (h wB (by simp))
    · have hx : (y ^^^ wA) ^^^ wA = y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [← hx]; exact inWedgeSpan_xor (h (y ^^^ wA) (by simp)) (h wA (by simp))
  · have hwC_cov := hasMaskWedgeCover_one_of_isLeOneWedgeBool
      (xor_lt_pow_fifteen hy (wedgeBitMask_lt _ _)) hYB
    have h111 := hasMaskWedgeCover_append (hasMaskWedgeCover_append hwA_cov hwB_cov) hwC_cov
    refine hasMaskWedgeCover_of_span h111 fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · rw [← h513]; exact inWedgeSpan_xor (h wA (by simp)) (h wB (by simp))
    · have hx : (y ^^^ wB) ^^^ wB = y := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      rw [← hx]; exact inWedgeSpan_xor (h (y ^^^ wB) (by simp)) (h wB (by simp))

private def stabRankFourMaskChunkAt (q : Nat) : Nat :=
  if q < 6 then
    (if q < 3 then (if q < 1 then 0xe360e340e320e300e2e0e2c0e2a0e280e160e140e120e100e0e0e0c0e0a0e080d760d740d620d600d560d540d420d400d320d300d220d200d120d100d020d000cee0cec0ce20ce00cce0ccc0cc20cc00caa0ca80ca20ca00c8a0c880c820c800c360c340c320c300c2e0c2c0c2a0c280c160c140c120c100c0e0c0c0c0a0c080bfe0bfc0be20be00bde0bdc0bc20bc00bba0bb80ba20ba00b9a0b980b820b800aee0aec0ae20ae00ace0acc0ac20ac00aaa0aa80aa20aa00a8a0a880a820a800a3e0a3c0a3a0a380a2e0a2c0a2a0a280a1e0a1c0a1a0a180a0e0a0c0a0a0a0809fe09fc09e209e009de09dc09c209c009ba09b809a209a0099a09980982098008ee08ec08e208e008ce08cc08c208c008aa08a808a208a0088a088808820880083e083c083a0838082e082c082a0828081e081c081a0818080e080c080a080807fe07fc07e207e007de07dc07c207c007ba07b807a207a0079a0798078207800776077407620760075607540742074007320730072207200712071007020700063e063c063a06380636063406320630061e061c061a0618061606140612061005fe05fc05e205e005de05dc05c205c005ba05b805a205a0059a0598058205800576057405620560055605540542054005320530052205200512051005020500043e043c043a04380436043404320430041e041c041a04180416041404120410 else (if q < 2 then 0x197c1978196e196a195e195a194e194a193e193a192c1928191c1918190c190818fa18f818f618f418de18dc18d218d018be18bc18b618b4189a18981892189017fe17f817e617e017dc17da17c617c017bc17ba17a617a0179e1798178617801776177017661760175417521746174017341732172617201716171017061700167e167c167a16781676167416721670161e161c161a1618161616141612161015fe15f815e615e015dc15da15c615c015bc15ba15a615a0159e1598158615801576157015661560155415521546154015341532152615201516151015061500147e147c147a14781476147414721470141e141c141a1418141614141412141013fe13fa13e413e013dc13d813c413c013be13ba13a413a0139c1398138413801376137213641360135413501344134013361332132413201314131013041300125e125c125a12581256125412521250121e121c121a1218121612141212121011fe11fa11e411e011dc11d811c411c011be11ba11a411a0119c1198118411801176117211641160115411501144114011361132112411201114111011041100105e105c105a10581056105410521050101e101c101a101810161014101210100f760f740f620f600f560f540f420f400f320f300f220f200f120f100f020f000eee0eec0ee20ee00ece0ecc0ec20ec00eaa0ea80ea20ea00e8a0e880e820e80 else 0x23fe23fa23e423e023dc23d823c423c023be23ba23a423a0239c23982384238022ee22ea22e422e022cc22c822c422c022ae22aa22a422a0228c228822842280225e225c225a2258224e224c224a2248221e221c221a2218220e220c220a220821fe21fa21e421e021dc21d821c421c021be21ba21a421a0219c21982184218020ee20ea20e420e020cc20c820c420c020ae20aa20a420a0208c208820842080205e205c205a2058204e204c204a2048201e201c201a2018200e200c200a20081ff61ff21fec1fe81fd41fd01fcc1fc81fb41fb01fae1faa1f961f921f8e1f8a1f7e1f781f6e1f681f5c1f5a1f4e1f481f3e1f381f2c1f2a1f1c1f1a1f0c1f0a1efa1ef81ef61ef41ede1edc1ed21ed01eba1eb81eb21eb01e9e1e9c1e961e941df41df01dee1dea1dd61dd21dce1dca1db61db21dac1da81d941d901d8c1d881d7c1d7a1d6c1d6a1d5e1d581d4c1d4a1d3c1d3a1d2e1d281d1e1d181d0e1d081cfe1cfc1cf21cf01cda1cd81cd61cd41cbe1cbc1cb61cb41c9a1c981c921c901bf61bf01bee1be81bd41bd21bce1bc81bb61bb01bac1baa1b941b921b8c1b8a1b7e1b7a1b6c1b681b5c1b581b4c1b481b3c1b381b2e1b2a1b1e1b1a1b0e1b0a1afe1afc1af21af01ada1ad81ad61ad41aba1ab81ab21ab01a9e1a9c1a961a9419f419f219ec19ea19d619d019cc19ca19b419b219ae19a819961990198e1988)) else (if q < 4 then 0x2efe2ef82ef62ef02edc2eda2ed62ed02ebe2eb82eb42eb22e9c2e9a2e942e922df62df22dec2de82dd62dd22dce2dca2db42db02dae2daa2d942d902d8c2d882d7e2d7c2d6a2d682d5a2d582d4e2d4c2d3e2d3c2d2e2d2c2d1a2d182d0a2d082cfc2cfa2cf42cf22cde2cd82cd42cd22cbc2cba2cb62cb02c9e2c982c962c902bfe2bf82be62be02bdc2bda2bc62bc02bbc2bba2ba62ba02b9e2b982b862b802aee2ae82ae62ae02acc2aca2ac62ac02aac2aaa2aa62aa02a8e2a882a862a802a7e2a7c2a7a2a782a6e2a6c2a6a2a682a1e2a1c2a1a2a182a0e2a0c2a0a2a0829fe29f829e629e029dc29da29c629c029bc29ba29a629a0299e29982986298028ee28e828e628e028cc28ca28c628c028ac28aa28a628a0288e288828862880287e287c287a2878286e286c286a2868281e281c281a2818280e280c280a280827f627f027ee27e827d627d027cc27ca27b427b227ae27a827942792278c278a277e277c276a2768275a2758274e274c273a2738272a2728271e271c270e270c26fe26fa26f426f026dc26d826d426d026bc26b826b626b2269e269a2696269225f425f225ec25ea25d425d225ce25c825b625b025ac25aa25962590258e2588257a2578256e256c255e255c254a2548253e253c252e252c251a2518250a250824fc24f824f624f224de24da24d624d224be24ba24b424b0249c249824942490 else (if q < 5 then 0x397e397a396c3968395e395a394e394a393c3938392e392a391c3918390c390838fc38fa38f438f238dc38da38d638d038be38b838b438b2389e38983896389037f637f437ea37e837d237d037ce37cc37b237b037aa37a837963794378e378c377e3778376e3768375e3758374c374a373c373a372e3728371c371a370c370a36fc36f836f636f236dc36d836d436d036be36ba36b436b0369e369a3696369235f235f035ee35ec35d635d435ca35c835b635b435ae35ac35923590358a3588357c357a356c356a355c355a354e3548353e3538352c352a351e3518350e350834fe34fa34f434f034de34da34d634d234bc34b834b634b2349c349834943490337633723364336033543350334433403336333233243320331433103304330032ee32ea32e432e032cc32c832c432c032ae32aa32a432a0328c3288328432803256325432523250324e324c324a32483216321432123210320e320c320a3208317631723164316031543150314431403136313231243120311431103104310030ee30ea30e430e030cc30c830c430c030ae30aa30a430a0308c3088308430803056305430523050304e304c304a30483016301430123010300e300c300a30082ff42ff02fee2fea2fd42fd02fcc2fc82fb62fb22fac2fa82f962f922f8e2f8a2f7a2f782f6e2f6c2f5e2f5c2f4a2f482f3a2f382f2a2f282f1e2f1c2f0e2f0c else 0x3f763f703f663f603f543f523f463f403f343f323f263f203f163f103f063f003eee3ee83ee63ee03ecc3eca3ec63ec03eac3eaa3ea63ea03e8e3e883e863e803e763e743e723e703e6e3e6c3e6a3e683e163e143e123e103e0e3e0c3e0a3e083d763d703d663d603d543d523d463d403d343d323d263d203d163d103d063d003cee3ce83ce63ce03ccc3cca3cc63cc03cac3caa3ca63ca03c8e3c883c863c803c763c743c723c703c6e3c6c3c6a3c683c163c143c123c103c0e3c0c3c0a3c083bf23bf03bee3bec3bd63bd43bca3bc83bb23bb03baa3ba83b963b943b8e3b8c3b7c3b783b6e3b6a3b5c3b583b4c3b483b3e3b3a3b2c3b283b1e3b1a3b0e3b0a3afe3af83af63af03ade3ad83ad43ad23abc3aba3ab63ab03a9c3a9a3a943a9239f639f439ea39e839d239d039ce39cc39b639b439ae39ac39923990398a3988)))
  else 0

def stabRankFourMaskAt (idx : Nat) : Nat :=
  (stabRankFourMaskChunkAt (idx / 256) >>> (16 * (idx % 256))) % 65536

private def stabRankFourMatChunkAt (q : Nat) : Nat :=
  if q < 12 then
    (if q < 6 then (if q < 3 then (if q < 1 then 0x42c2040834a82040834a82040438121c110d4e82040834282040834a82040424282040424242040834a02040834a02040434242040424e02040834202040834a02040424202040424a02052c16b0204081a381c13444b2204081adb1c13444a8204081a101c13444a020408142c2052c14382040814342040814302040818121c13444282040814242040814202040818182453cea1b2052caad220504b99020504ba1a2052ca8182052caa1b20504b81820504bbd02052ca81b2052ca81e20504bb9020504b81a2052caa902052ca81b20504bad020504ba30384087a1a204083b97344047b90344047a1b204083a18204083a1a204042a1820404291820408381a20408381a20404381920404281b20408381820408381a204042818204042ad22052c1a1b2052c181a2052c181b2052c1a1b204081a1a20408181b20408181a20408181d2052c18182052c1ad12052c1ad02052c1b90204081a18204081819204081818204081b102052ca8132052ca81220504bb1020504b8122052caa102052ca81220504aa1020504b8152052ca4b23840874b23c414381120504b5f73840878102052ca4f33c414381020504bb10204083a12204083a12204043a11204042a13204083a10204083a12204042a102040429102040838122040838122040438112040428132040838102040838122040428102040428122052c18132052c1a122052c1adb2052c1a13204081a12204081813204081812204081b102052c1a102052c18112052c18102052c1a11204081a10204081811204081810204081 else (if q < 2 then 0xb93384085a322040819d03840858b02040817a8384085ca82040818b02052c1c22204081a31204081a3020408183920408183820408183d2052c1c28204081b302052c1e20204081a12384087a103841c2a103c4143a133c4143a10384087a38204083a10384147a382040429103840878123840878123c41438153c41438173840878103840878133c41438103c41434a83840874283841c24283c41434e83c4143428384087e28204083428384147e282040424243840874a03840874a03c41434253c41435e03840874203840874e03c41434203c4143a10384085ab0204081813384085832204081428384085c2a2040814e0384085ca0204081a39204081a38204081831204081830204081b3c2052c1e28204081c21204081c202040818181852cf4b8204083b921c510e8901c510e4f82040836302040834b82040426302040424372040834b0204083ad01c510e81b1c510e4f02040834332040834b020404243220404281b1c13494ab204083ad21c110d81b1c110d4eb20408342b204083b921c110d81e1c110d4272040834a3204083b901c110d8181c110d4e3204083423204083ad01c110d4222040426ec2052c14b8204081bbe1c13444b0204081b5b1c1344a1b1c1344b901c1344ad01c134483b1c13446302040818381c134443220408181b1c134481e1c13448181c134442220408142c2052cab101852cfb501c510e8121c510ea101852cf438204083a101c510e4382040424342040834b22040834b22040434342040424f32040834302040834b2204042430204042 else 0x8181493cea5f1493cea5f14904e81814904eb951493ce81f1493ce81f14904eb9014d04ba5e1493ce8191493cea5e14904e81914904e81e1493ceb901493ce81e14904eb9014904ea3010e087a1a108083b5b10d047b9010d04781810d1c681a10808381b10d04781810d047a1b108083a18108083a1b10d047ad010d04781b10808381810808381a108042818108042bd214c3c181e1493c1b1f14c3c181f14c3c1b5b10d1c181b10d1c1a1b10d1c181a10808181814d2c1bd114c3c181c14c3c1bd014c3c1a1c10c08181810d1c1ad010d1c1818108081a1014d2ca8121493ce81214904ea1014c04f8151493ceb9f1493ceb9f14904e81114904e8131493cea501493ce81314904ea5014904eb9e1493ce8101493ceb9e14904e81014904ea1010c083a12108083a7910f143a1010c042910108083812108083812108043811108042a13108083a10108083a12108042a1010804281310808381010808381210804281010804281214c3c1b1214c3c181214d2c1bdf14c3c1a1210c081813108081a12108081812108081a1014c3c181114c3c1b1014c3c181014c3c1a1010c081811108081a10108081810108081a90384087b92384087bd23c4143bd53c4143b97384087b90384087bd33c4143bd03c414389738408789038408789038414781a3c41439d038408781e3840878d03c414381f3c414381e2c13484ae3840877e83c414381e3c114c5ee38408742e3840874ef3c414342f3c4143b902c13484223840879903c114cad03c114c4273840877a03840874233c41437e03c4143)) else (if q < 4 then 0xa1018c3c2b7d1cb343a131cc343a101cc34381118c3c28120cd2c78121cc3439101cc343a381cb343b1018c3c2b531cc343b501cc34381218c3c281018c3c28131cc3438101cc3438321cb34eb7d1cb34ea3818e08b81318c08da381cb34e8371cb34e4b220f24a81218c08d8311cb34ea101cc38da1018c08d91018c08dbb01cb34e8301cb34eb5018c08d81018c08dbd020d2ca81b20d2ca81e20d04bb9020d04b81820d2caa1a20d2caa1b20d04b81820d04bb5a20d2ca81d20d2cab5b20d04b81d20d04b81a20d2caa9020d2ca81b20d04bad020d04b81c3491c681e20c08383c3cb14681d20c042a1c20c083a1f20c083a1e20c042a1c20c042b1f20c083b1c20c083b1e20c042b1c20c04281f20c08381c20c08381e20c04281c20c04281a20d2c1a1b20d2c1b5b20d2c181b20d2c181b20c081a1e20c081b1e20c08181e20c081ad120d2c181820d2c181d20d2c1ad020d2c181d20c081a1c20c081b1c20c08181c20c08191020d2caa9b20d2caa1220d04b81120d04ba1020d2ca81220d2ca81220d04aa1020d04b81320d2cab5020d2ca81220d04bb5020d04ba9a20d2ca81020d2caadb20d04b81020d04b91020c08381220c08381220c04381120c042a1020c083a1320c083a1220c042a1020c042b1320c083b1020c083b1220c042b1020c04281320c08381020c08381220c04281020c042a1220d2c181320d2c181220d2c1adb20d2c181320c081a1220c081b1220c08181220c08181120d2c1a1020d2c1b5020d2c181020d2c181120c081a1020c081b1020c08181020c081 else (if q < 5 then 0xab920f24a83920f24a81b388089a3220e08bab820f24a83820f24aaf820e08b83820e08b83f20f24aa7020f24abbe20e08b83e20e08b83a20f24aa3020f24a83b20e08ba3020e08ba1028c08f81238808b8123cd30aa103cd30a91038808bb9b38808bbda3c824a8113c824a81738808ba1038808b8123c824aa503c824aa7920e08981038808ba7920f2898103c824a81138d2c781238d2c78123c82438153c8243a1038d2c7a7920f243a3820e2c2b503c8243b5738d2c7b5038d2c7b7d20e2c2a503c824381738d2c781038d2c78133c82438103c824381338d2cca3920f24aaf220e08b83220e08b83220f24aa7920f24a813388089a3820e08ba1038d2cc83120f24a83120e08ba3e20e08bab020f24a83020f24aaf020e08b83020e08bbd018808b81e18c08f81b1cc34ead01cc34e99018c08fbd218c08fb971cc34e81d1cc34eb1f18c08f81c18c08fb5e1cc34e81c1cc34e81f18c08fbd018c08f81e1cc34eb901cc34eb900cd2c7b1f18c3c2ad31cc343ad01cc34399018c3c281f18c3c281e1cc34381d1cc343bd218c3c2bd018c3c2b5b1cc343b901cc34381e0cd2c781c18c3c281b1cc34381c1cc3438381cb34eb771cb34ebd218c08d8b218e08bbbd1cb34e83d1cb34eb5f18c08d81f18c08d83b1cb34eb701cb34ebd018c08d81c18c08dbbe1cb34e83e1cb34eafb18e08b81d18c08d81118c08fb1218c08fa381cb38d8111cc34ea1018c08f81218c08f8171cc34ea101cc34e81318c08fb1018c08f8121cc34eb501cc34ebdf18c08f81018c08fb7d1cb38d8101cc34e else 0x4231493ce7e91493ceb9314210e81914210e81e1463cb7e01493cebd014710a81f14210e7a91493ce6601493ceb9214210e89014210e7a01493ce42e1493ceb9014210e81e14210e4331493ce4ab108083ad704210881b04210842310d1c64a3108083b9004210881d0421084eb10808342b108083b9704210881e0421084e3108083423108083ad0042108422108042bd21433c4ad01433c4bd31433c4bd01433c4b5b047344b90047344a1b047344ad00473448191433c481e1433c48d01433c481f1433c481b04734481804734481e0473444221080818121432cf4a01493cea5014210e81314210e4251493ce4b2108083b9f14210e81514210e4e01493ce4291493ceb1014710a81214210e4f31080834201493ceb9e14210e81014210e42810c0834a8108083a7914210e8170421084241080834a0108083b500421084241080424e8108083428108083b3c14710a4281080424e01080834201080834a0108042420108042a501433c4bde1433c44a014d2c14b2108081a791433c4a100473444a81080814a01080818121433c48151433c48131433c48101433c442810c0814241080814281080814201080819d038808bad238808ba5f3c824a8193c824ab9038808b81e38808b81f3c824abd03c824aa1b38808b81838808ba5a3c824a8183c824a81b38808bad038808b81a3c824aa903c824a81838d2c781b38d2c781b38d3078193c8243b9038d2c7b9738d2c7bd33c8243bd03c8243ad738d2c7ad038d2c7a5f3c8243bbe20e2c281e38d2c781d38d2c781f3c82438183c8243))) else (if q < 9 then (if q < 7 then 0x42420c0834a020c0834a020c04346020c04242820c0834ac20c083a381c210e42820c0424ec20c08342c20c083b7d1c210e42c20c0424e020c08342020c0834a020c04242020c0424a820d2c1a101c23844a020d2c14b220c081b101872444a820c0814ac20c0814a020c08146020d2c142820d2c142d20d2c142020d2c146020c08142820c08142c20c08142020c081b9020608b81e20608b81f20724abd020724aa1b20608b81820608b81820724aa5a20724aad220608b99020608ba9720724a81920724aad020608b81b20608ba9020724a81a20724ab902062c2a1b2062c2bd3207243bd0207243ad22062c2ad02062c2a5f207243ad02072439902062c281b2062c281a20724381920724381e2062c28182062c281f20724381820724381f207289a97207289a5e20608981e206089818207289a90207289ad0206089818206089a5a20728981a207289b9220608981b206089bd0207289819207289b90206089819206089a1220608b81120608b81120724aa5720724aa1020608b81320608b81220724aa5020724ab1020608b81220608bb1020724a81720724aadb20608b81020608ba9a20724a81020724ab102062c2f6d1cb34eb13207243b10207243e281cb34ea102062c2a53207243a502072438112062c28122072838122072439102072438122062c28102062c2813207243810207243812207289b7d2c734ea53206089813206089811207289b10207289b10206089910206089a382c734e817207289a52206089812206089a50207289810207289a50206089810206089 else (if q < 8 then 0x8182c738da7020724ab3020608b8b020608b83820724aa7720724aaf820608b83820608bab920724a83920724aa3220608b9b620608ba3020724a83a20724aa3020608b83b20608ba1038608b81738608b8122c734eb502c734eb3c20608981138608b8112c734eade2c734eb1038608b81238608ba102c734e8172c734ea7920608981038608bb9e2c734e8102c734eb503832c7b3c207243b3c2062c2b103c2306a103832c7e6920f24aa103c2306e2820e08b8123832c78113832c78113c23068122c73438173832c78103832c78163c23068103c230683120724aa102c738db1038608983120608b83220724aa7920724aa3820608b813386089b3c20724a83720724ab3c20608b83220608bab020724a83020724aaf020608b83020608b81e1833cb6e020d2caad01c210e81b1c210e62020d2ca6ed20d2cab971c210e9d01c210e6ad20d2ca76020d2cab921c210e8901c210e6a020d2ca42a20d2cab901c210e81e1c210e8181c63494a320c083b701c210e83b1c210e42b20c0834af20c083bb91c210e9f71c210e4ef20c08342f20c083bbc1c210e8b21c210e4e320c08342320c083bbe1c210e42220c042ad01c23846e820d2c16ed20d2c16e020d2c1a90187244a5f187244b1f187244bd018724481b1c238462020d2c176020d2c142b20d2c181c18724481f18724481a18724442220c08142420d2ca4b220c083b9b1c210e9101c210e42820d2ca4a020d2caa101c210e8171c210e4e020d2ca42d20d2cab501c210e8121c210e4f320c08342020d2cab9e1c210e8101c210e else 0xad010e087b9210e087a5f10f143bd010b14681b10e08789010e08781810f14681a10b146b9710e087b9010e087bd610f146bd010f1469d010e08781e10e08799010f14681f10f14681e04b348b5b04b348b1f04b14881e04b148b9004b34881d04b34899004b148bd004b148a1b04b34881b04b348a1b04b14881b04b14881804b348ad004b34881804b148ad004b148a5e10e08581910e085a321080818b0108081b3214c3c18b014c3c1bfc14c3c183f14c3c1a3010c08181b10e085a3010808183810808183814d2c1a3014c3c183c14c3c1b3014c3c1b9b10e087a1010a087a5010f143a5310f14391010e08781210e08781210f14381510f146a1010e087a38108083a1010f146a3810804281710e08781010e08781610f14681010f146b5704b34881204b34881204b148a3814c04f81104b348b5004b348b1004b14881504b14881704b348a791493ce81704b148a7914904ea1004b34881004b348a1004b14881004b148a5010e08581310e085a1010f18583210808183214c3c1a1004b34581204b345bf014c3c1a3810c081831108081a38108081830108081a3814c3c183114c3c1b3c14c3c183014c3c1b9238608b89038608b8182c734eb5e2c734eb9038608b81e38608b81b2c734ead02c734ead238608b99038608bb972c734e81d2c734ead038608b81b38608bb902c734e81e2c734ead73832c7ad03832c7ad03c2306b1f3c2306b973832c7b903832c7bd63c2306bd03c23068d03832c781b3832c7fae20e08b81c3c23069d03832c781e3832c79903c230681f3c2306)) else (if q < 10 then 0xa1018e2c2a381cc343b531cb343b501cb3438121cb38342420f2898111cb3438121cb3434a020f289b7d1cc343a101cb343adb1cb34381218e2c281018e2c28131cb3438101cb343a101cb38d8111cb38d42420f2434a020f2438171cb38dade1cb38da3818c08f81218e0898121cb38db9e1cb38d81318e089b3c18c08fb501cb38d8101cb38da5018e08981018e08981920e08bad220e08ba5f20f24a81920f24aa1b20e08b81820e08ba5a20f24a81820f24ab9020e08b81e20e08b81f20f24abd020f24a81b20e08bad020e08b81a20f24aa9020f24a81d20e2c281b20e2c281a20f24381920f243ad220e2c2ad020e2c2ad020f243a5f20f243b9220e2c2b9020e2c2bd320f243bd020f24381820e2c281e20e2c281820f24381f20f243a5a20f28981a20f28981b20e089b9220e08981820f289a9020f289ad020e08981820e089a5f20f28981f20f289a5e20e08981e20e08981920f289bd020f28981920e089b9020e089b9820e08b81220e08b81220e24ba9920f24a81320e08ba1020e08b81220f24aa5020f24a81120e08bb9b20e08bbda20f24a81120f24aadb20e08b81020e08ba9a20f24a81020f24a81220f28381120e2c291020f24381220f243a1020e2c2a1220e2c2a5320f243a5020f243b5020e2c2adb20e2c2b5020f243bdf20f24381220e2c281020e2c281320f24381020f24381220e2c9bda20f289a5220e08981220e089b5020e2c981120f28991020e089b9820e08981220f289a9a20f28981320e089b9e20e089a5020f28981020f289a5020e08981020e089 else (if q < 11 then 0x81c3cb185a3220c081b3220c0818b020c0818b020d2c1af820d2c1afd20d2c183b20d2c183d20c081a3020c081b3020c08183c20c081ad038f24583820d2c183d20d2c1b7020d2c191038a08781238a0878123cb1438153cb146a3820c083a1038a087a103cb146a3820c042b103cb0c6b3c20c083b103cb146b3c20c04281738a08781038a0878163cb1468103cb14691038f24ca5038f24ca1038f14c8153ce149a3820d2ca81238f24c8123ce149a3820d04b81738f24cb7d20d2ca8133ce149b7d20d04bb1038f24c81038f24ca503ce1498103ce14981338a085a103cb185a1038a08583220c081b5038f24581338f24583220d2c1af020d2c183120c081a3820c081b3c20c08183020c08183120d2c1a3820d2c1b7d20d2c183020d2c1b9218e08b89018e08b8181cb34eb5e1cb34ead218e08b99018e08bb5b1cb34e81d1cb34eb9018e08b81e18e08b81b1cb34ead01cb34ead018e08b81b18e08bb901cb34e81e1cb34ead218e2c2ad018e2c2b901cb343b5b1cb34399018e2c281b18e2c281e1cb34381d1cb343b9218e2c2b9018e2c2ad31cb343ad01cb34389018e2c281e18e2c28d01cb34381b1cb3438181cb38db901cb38da3018c08f89018e089b5e1cb38d81e1cb38d9b618c08fb9218e089b5b1cb38d81b1cb38da5e18e08981e18e08981d1cb38dad01cb38d81918e089b9018e089a1018e08b8121cb0ce8121cb34eb501cb34e4a020f24a81218e08ba101cb34e8171cb34eb9b18e08b42420f24a8111cb34eade1cb34eadb18e08b81018e08bb9e1cb34e8101cb34e else 0x81b28e08789038a08781c3cb14681e3cb146b9038a087b9738a087bd63cb146bd03cb146a9738a087a9038a087ad63cb146ad03cb1469d038a08781a38a0879903cb14681b3cb146a9038f24c81938f24c8183ce149ad038f14c81e38f24ca5f38f24ca5f3ce14981f3ce149b1f38f24c81f38f24ca5e3ce14981e3ce14981c38f24cbd038f24c8193ce149b903ce149))))
  else 0

def stabRankFourMatAt (idx : Nat) : Nat :=
  (stabRankFourMatChunkAt (idx / 128) >>> (36 * (idx % 128))) % 68719476736

private def stabRankFourInvChunkAt (q : Nat) : Nat :=
  if q < 12 then
    (if q < 6 then (if q < 3 then (if q < 1 then 0x7202040836222040836232040c281e1c23846212040836202040836212040426202040425202040834222040834232040c252020404242120408342020408342120404242020404242b2052c1eaa2040819f01c1344c22204081b9e1c13446222040819d01c13444222040817602052c1e20204081d20204081c2020408181d1c134462020408152020408142020408181b2c7343a1220724385b2062c2b502062c2a11207243818207243a112062c28182062c29502072438122072438152062c29502062c28112072438502072438112062c28502062c2bbe384087a1a204083b513841c2b503841c2a19204083a18204083a19204042a1820404291820408381a20408381b2040c281a20404281920408381820408381920404281820404289b2052c1a122052c18132052c18122052c1a1b204081a1a20408181b20408181a20408181c2052c18182052c18912052c18902052c1b90204081a18204081819204081818204081bd020724381a20724381b2062c2b902062c2819207243a10207243819206242a102062c2814207243c22384087c273441c68122062c2c21384087810207243c213441c68102062c2b10204083a12204083a132040c2a12204042a11204083a10204083a11204042a102040429102040838122040838132040c281220404281120408381020408381120404281020404281b2052c181a2052c1a1b2052c18922052c1a13204081a12204081813204081812204081b502052c1a102052c18112052c18102052c1a11204081a10204081811204081810204081 else (if q < 2 then 0xa17384085a3a2040818d03840858b22040817a838408563a204081afb2052c14b2204081a39204081a3820408183920408183820408183c2052c1638204081b7d2052c1438204081b92384087b50344047b503441c6b513441c6b90384087a30204083bd03c40c6a302040429103840878123840878173441c68123441c68113840878103840878113441c68103441c67a23840877603440477603441c67613441c67a03840876302040837e03c40c66302040425203840874223840874273441c64a03441c64213840874203840874213441c64203441c6b90384085aba2040818173840858322040817a03840856ba204081427384085432204081a31204081a30204081831204081830204081b702052c163020408147120408143020408181e3832c7ea220408385c3c2306b103c2306e61204083e28204083e61204042e28204042d60204083ca22040839503c23068153c2306c61204083c60204083c61204042c6020404281e1433c4662204083b5e1c238481d1c2384661204083660204083ade1c238481b1c2384560204083462204083ad01c23848171c2384461204083460204083b501c23844602040427622052c1ea2204081af01c1344ca220408189e1c13449de1c1344ad01c1344b901c134483e1c1344e282040818371c1344ca020408181e1c134481b1c13448171c13444a02040817e0207243b503832c7ad03c230681c3c2306b903832c7e20204083bd03c2306e20204042d20204083c22204083c232040c2d20204042c21204083c20204083c21204042c20204042 else 0x8171cb3439121cb34391318a34281618a3428581cb3438121cb34381318a342a5030a3c29111cb3438141cb34391118a34281418a3428111cb3438501cb34381118a34285018a342bbe38808b9161080839173882c2b503882c281f3c82438161080838173882c281e3882c2915108083914108083b973882c29d03882c28151080838141080838151080428141080428973491c18131493c19123491c18123491c19173482c18173482c1b573482c181610808181c3093c18913491c18143491c18903491c1b1430808181d3482c19d03482c1814108081b1030b34381d1cb34381d18a342b9038a1c28181cb3438521cb34385318a34281218a34281e1cb3439101cb34381f18a34291018a3428511cb3438101cb34385118a34281018a342b103080839121080839f03482cab10308042a101080838121080838131080c28121080429111080839101080839111080429101080428111080838101080838111080428101080428173491c19173491c181f3093c18923491c1b12308081813108081912108081812108081b503491c18113491c19103491c18103491c1b10308081811108081910108081810108081b10384087a12384087a173441c6a123441c6a11384087a10384087a113441c6a103441c68913840878903840878d03c40c681a3441c68503840878183840878503441c68183441c681b0473446223840877683441c681c1c63446213840876203840876213441c66203441c6ad00473444a0384087ad01c6344b901c63444603840874283840874603441c64283441c6)) else (if q < 4 then 0xb503490478b01493ceb513491c6b503491c681734904781f2893c78173491c6a503491c69701493ce9103490478913491c68903491c68113490478103490478113491c68103491c683d1cb34e8b01cb34eb3030a08f81738a0859f01cb34e8381cb34ec2920f24a81238a08583e1cb34ebd03cb185b9038a085a9038a0858711cb34e8301cb34e85038a08581038a085b5020f24381220f24381d20e2c2b5020e2c281820f243a1120f243a1120e2c281820e2c291120f24381420f24391120e2c281420e2c281120f24385020f24381120e2c285020e2c281b1cc34381620c08383b1cc34e81620c042a1420c083a1520c083a1520c042a1420c04291520c08391420c08391520c04291420c04281520c08381420c08381520c04281420c04281320d2c1a1220d2c191220d2c181220d2c181b20c081a1620c08191620c08181620c08189120d2c181820d2c181420d2c189020d2c181520c081a1420c08191420c08181420c081bd020f24385220f243a1b20e2c281220e2c2a1020f24381920f24381920e242a1020e2c281a20f24391020f24381b20e2c291020e2c285120f24381020f24385120e2c281020e2c2b1020c08381220c08381320c0c281220c042a1020c083a1120c083a1120c042a1020c04291120c08391020c08391120c04291020c04281120c08381020c08381120c04281020c042a1b20d2c181a20d2c181b20d2c189220d2c181320c081a1220c08191220c08181220c08181120d2c1a1020d2c191020d2c181020d2c181120c081a1020c08191020c08181020c081 else (if q < 5 then 0x87320f24a83220f24a81310e085a3a20e08b87920f24a83820f24a87920e08b83820e08b83420f24a8b220f24a93020e08b83420e08b83120f24aa3820f24a83120e08ba3820e08ba9028e08781210e08781c34f306b5034f306b9010e087a1110e087a1110f14681610f14681b10e08791010e08781510f14689010f14687020e08981010e08787020f28981010f14681738d2c781b38d2c781710d1c681b10d1c6b9038d2c78b020d2caa3020d04bbd010d1c691138d2c791038d2c7bb020d04b89010d1c681138d2c781038d2c781110d1c681010d1c681c38f245a3a20f24a87320e08b83220e08b83920f24a8b020f24a81710e085a3020e08bb9038f24583a20f24a83b20e08ba3c20e08b87120f24a83020f24a87120e08b83020e08bad010a08781638a08781c3cb146b103cb146a1038a08785238a0878583cb1468123cb14691138a08781438a0878913cb1468143cb14681138a08785038a0878113cb1468503cb146b102893c7912349047b113491c6b103491c6a103490478123490478133491c68123491c689134904789034904789c3491c68d03491c681c2893c781434904781c3491c68143491c68371cb34e8ba1cb34e8d238a0858b030a08f8731cb34e8321cb34e85338a08581338a0858341cb34e8b21cb34e8d038a08581438a0858701cb34e8311cb34e87030a08f81138a08581738a08791238a0879f01cb38d8163cb146b9038a08781238a0878183cb146bd03cb14681538a08791038a0878153cb1468903cb14685138a08781038a0878701cb38d8103cb146 else 0x7a01cb3435221cb34385e1c210a81d1c210a8193431cb4221cb343a5034230a81b1c210a5211cb3434241cb3438541c210a9101c210a4211cb3434601cb3438501c210a8111c210afa01cb343562108083b5e04210881d0421086a03c82434621080839d004210881b0421085611080835601080839de042108817042108461108083460108083b5004210846010804289d1c13498d01c13498941c13498901c134989e2c13489d02c1348ade2c1348b902c134881e1c134981b1c13499101c13498121c134981e2c134881b2c13488172c13484a010808181f1833cb42d1cb343b501c210a81e1c210a6201cb343c2210808385b1c210a8181c210a42e1cb3435201cb343bd034230a8141c210ac211080834201cb3438511c210a8101c210a720308083522108083b701c210a81e042108620108083422108083ad0042108620108042521108083520108083bf034230a520108042421108083420108083421108042420108042b901c134989b1c134942f3093c1c22108081bb01c1349ad02c134852210808142210808181d1c13498181c13498141c13498101c1349720308081620108081520108081420108081ad010e08785210e08789810f14681210f146a1010e08781810e08781810f146a1010f14691110e08781410e08789110f14681410f14681110e08785010e08781110f14685010f14681e38d2c781238d2c78133cd28681210d1c6a1038d2c7a1138d2c7a1110d1c6a1010d1c689138d2c789038d2c789810d1c693020d04b81838d2c781438d2c781810d1c681410d1c6))) else (if q < 9 then (if q < 7 then 0x72020c08342220c08342320c0c242220c04262020c08352220c0839f01c210e62020c04252120c08352020c083af01c210e52020c04242120c08342020c08342120c04242020c04262b20d2c19d01c110d42b20d2c1c2220c081bd038124c62220c08152220c08142220c08142120d2c162020d2c152020d2c142020d2c142120c08162020c08152020c08142020c081b1020608b81c20608b81c20724ab1020724aa1120608b81820608b81820724a89120724a85220608b91020608b85420724a81220724a85020608b81120608b85020724a81120724ab1020504ba1220504bb112052cab102052ca89120504b89020504b89c2052caa502052ca91020504b81220504b8132052ca8122052ca81c20504b81820504b81c2052ca8182052ca81c20728989420728985c20608981c2060898182072898902072898d0206089818206089852207289812207289b12206089813206089b10207289811207289b10206089811206089a1220608b81b20608b81a20724a89420724aa1020608b81920608b81920724a89020724ab9020608b81220608bbd020724a81420724a85120608b81020608b85120724a81020724ab5020504b4b01cb34eb512052cab502052ca5f01cb34ea1020504b8912052ca8902052ca81b20504b81a20528b81b2052ca9502052ca81120504b81020504b8112052ca8102052ca81a2072898b02c734e85b20608981b206089819207289bd0207289b90206089990206089af02c734e814207289852206089812206089850207289810207289850206089810206089 else (if q < 8 then 0x81b2c738d8b220724abbe20608b8b220608b83820724a8b620724a87920608b83820608b87320724a83220724aa3a20608b93020608ba3820724a83120724aa3820608b83120608bb1030608f81b30608f81d2c734e8902c734ebb020608981f30608f81e2c734ea112c734ea9030608f81230608fad02c734e8142c734e87020608981030608f8512c734e8102c734eb101852cfb702052cab7020504b8901c510e9901852cf4b020f24a9d01c510e63020e08b81b1852cf81f1852cf81e1c510e81f2453ce8111852cf8101852cf8111c510e8101c510e83a20724aad02c738da9030608d83b20608b83920724a8b020724aa3020608b81f30608dbf020724a83420724abb020608b83220608b87120724a83020724a87120608b83020608b81d1432cf42220f243b501c210e81d1c210e42820f24352220f2438581c210ea101c210e52120f24342420f2438541c210e9101c210e42120f24346020f2438501c210e8111c210e81d3431cc46220c083afb1c210e83d1c210e66020c08356220c0838781c210ea301c210e56120c08356020c0838741c210e9301c210e46120c08346020c0838701c210e46020c042b901c110d62220d2c152220d2c142220d2c19d038124c89a38124cbda38124ca9038124c81e1c110d42820d2c142420d2c14a020d2c181f38124c81a38124c81738124c4a020c0817e020f243c2220c08385d1c210e8901c210e62020f24342920f2439d01c210e8181c210e42a20f24352020f243ad01c210e8141c210ec2120c08342020f2438511c210e8101c210e else 0x9d038808b91238808b9d43482cab101c824a81738808b89038808b81f3c824a81e1c824a91138808b91038808b9113c824a9103c824a85038808b81438808b8503c824a8143c824a81704b34889404b348ade04a34881604a3489d004b34881204b3489d004a348b9004a34885404b34881404b34885404a34881404a34881104b34891004b34881104a34891004a3489d43880898173880899361080818b21080819333491c19f73491c18b63491c18323491c1b3c30808181538808993410808183410808183c3093c1b7d3491c18343491c19343491c191738808b99018808b9d03482ca9d13482caa1038808b81238808b81b3482ca8123c824ab9038808b930108083bd03c824a93010804281138808b81038808b8113c824a8103c824a89e04b34881d04b34881d04a348bb038a1c281804b34889004b348ad004a34881204a34881e04b3489301cb34381f04a34893018a34285004b34881004b34885004a34881004a3489d038808981b388089bd03c82898321080818373491c18d00c93c881f0c93c88b23491c1b30308081831108081930108081830108081b703491c18313491c19303491c18303491c1a1230608f89030608f81b2c734e8912c734ea1030608f81830608f8182c734ea102c734e85230608f91030608f8542c734e8122c734e85030608f81130608f8502c734e8112c734e8911852cf8901852cfb501c510e8981c510ea111852cfa101852cfa111c510ea101c510e9101852cf8121852cf53020e08b8121c510e8501852cf8181852cf8501c510e8181c510e)) else (if q < 10 then 0xb1030904fb703491c68911493ce8901493ce81e14938f7e020f28981e1493ce81f1493ce42a20f2898b03491c69501493ce9141493ce81130904f81030904f8111493ce8101493ce9d01cb38d81d1cb38d76020d2ca42b20d2ca8181cb38d9121cb38dbb038a08781230a08d81e1cb38d8921cb38d81f30a08d93038a0878501cb38d8101cb38d85030a08d81030a08d81320e08b85220e08b89420f24a81220f24aa1120e08b81820e08b89120f24a81820f24a91020e08b81420e08b81420f24a91020f24a81120e08b85020e08b81120f24a85020f24a81e20d04b81220d04b81320d2ca81220d2ca89120d04b89020d04ba5020d2ca89420d2ca91120d04b91020d04b91120d2ca91020d2ca81820d04b81420d04b81820d2ca81420d2ca85220f28981220f28981320e08991220e08981820f28989020f2898d020e08981820e08985420f28981420f28985420e08981420e08981120f28991020f28981120e08991020e08991820e08b81220e08b81320f0ca85220f24a81920e08ba1020e08b81920f24a89020f24a81b20e08b91120e08b91120f24a81a20f24a85120e08b81020e08b85120f24a81020f24a81a20d28b81b20d04bb5020d2ca81b20d2caa1020d04ba1120d04b89120d2ca89020d2cab9020d04b89220d04bbd020d2ca91420d2ca81120d04b81020d04b81120d2ca81020d2ca81320f0c991220f28985220e08981220e089b9020f0c981920f289b9020e08991820e08981a20f28989220f28981b20e08991420e08985020f28981020f28985020e08981020e089 else (if q < 11 then 0x81b1cc38da3a20c08193620c0818b220c081afb20d2c18ba20d2c18b620d2c183220d2c183520c081a3820c08193420c08183420c081a5038d2cc83820d2c183420d2c193420d2c1b1018c08f81218c08f81f14c3ce8121cc34ea3020c08399018c08f9d01cc34ea3020c042a9018c34f93020c083ad01cc34e93020c04281118c08f81018c08f8111cc34e8101cc34ebd038f24c89038f24cbd03ce24c81234e1cca3020f24381938f24c81734e1cca3020e2c281a38f24c93020f24381b34e1cc93020e2c285038f24c81038f24c85034e1cc81034e1cc81f18c08d9d01cc38d99018c08d83220c081bd038d2cc81738d2cc83b20d2c18b220d2c183120c081a3020c08193020c08183020c08183120d2c1a3020d2c193020d2c183020d2c191230a08f89030a08f8171cb34e8911cb34e85230a08fa1030a08f8941cb34e8121cb34e91030a08f81430a08f8141cb34e9101cb34e85030a08f81130a08f8501cb34e8111cb34e89130904f89030904f8d01493ce8941493cea1030904f81230904f8131493ce8121493ce91130904f91030904f9111493ce9101493ce85030904f81430904f8501493ce8141493ce8171cb38d8901cb38dbbe38a08789030a08d8521cb38d8121cb38da3038a08791230a08d8541cb38d8141cb38d85430a08d81430a08d8111cb38d9101cb38d81130a08d91030a08db1030a08f81d18a34f81d1cb34e8901cb34e42920f24a81230a08f9d01cb34e8181cb34e91130a08f7e020f24a81e1cb34e9111cb34e85130a08f81030a08f8511cb34e8101cb34e else 0x81728c08f89018c08f81b1cc34e8161cc34ea1018c08fa1118c08fa111cc34ea101cc34e91118c08f91018c08f9111cc34e9101cc34e85018c08f81418c08f8501cc34e8141cc34e9d038f24c81238f24c81d34e1cca903ce24c81838f24c89438f24c85834e1cc81834e1cc85438f24c81438f24c85434e1cc81434e1cc81138f24c91038f24c81134e1cc91034e1cc))))
  else 0

def stabRankFourInvAt (idx : Nat) : Nat :=
  (stabRankFourInvChunkAt (idx / 128) >>> (36 * (idx % 128))) % 68719476736

def findStabRankFourIdx (m : Nat) : Nat :=
  withNatVal (bsearchStep stabRankFourMaskAt 1440 1024 m 0) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 512 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 256 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 128 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 64 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 32 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 16 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 8 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 4 m idx) fun idx =>
  withNatVal (bsearchStep stabRankFourMaskAt 1440 2 m idx) fun idx =>
  bsearchStep stabRankFourMaskAt 1440 1 m idx


def needsStabRankFourTable (y : Nat) : Bool :=
  withNatVal (513 ^^^ y) fun yX =>
    (!pfaffianBool y) && (!pfaffianBool yX) &&
    (!isLeOneWedgeBool y) && (!isLeOneWedgeBool yX) &&
    (!hasThreeWedgeSplitBool y)

def checkStabRankFourTable : Bool :=
  allRange 0 1440 (fun idx =>
    withNatVal (stabRankFourMaskAt idx) fun y =>
      withNatVal (stabRankFourMatAt idx) fun A =>
        (matMul A (stabRankFourInvAt idx) == matId) &&
        (pullMask A 513 == 513) &&
        withNatVal (pullMask A y) fun py =>
          (py == 1040) || (py == (1040 ^^^ 513))) &&
  allRange 0 16384 (fun k =>
    withNatVal (k <<< 1) fun y =>
      !needsStabRankFourTable y ||
        withNatVal (findStabRankFourIdx y) fun idx =>
          (idx < 1440) && (stabRankFourMaskAt idx == y))

theorem checkStabRankFourTable_ok : checkStabRankFourTable = true := by decide +kernel

private def caseRankFourMaskChunkAt (q : Nat) : Nat :=
  if q < 3 then
    (if q < 1 then 0x32ce32ca32c632c232ac32a832a632a230ec30e830e630e2308e308a308630822fec2fce2fae2f8c2dea2dc82da82d8a2be22bc22ba42b842aec2aea2ae42ae22ace2ac82ac42ac229e429c429a2298228ae28a828a428a2288c288a2884288227ec27ce27ac278e25e825ca25a8258a23e223c223a6238622ec22e822e622e222ce22ca22c622c221e621c621a2218220ac20a820a620a2208e208a208620821f6c1f4a1f2e1f081d6e1d481d2c1d0a1b6a1b4e1b2c1b081968194c192e190a17641742172417021564154215241502136213461326130211621146112611020e6e0e6c0e6a0e680e4e0e4c0e4a0e480c6e0c6c0c6a0c680c4e0c4c0c4a0c48 else (if q < 2 then 0x6ba66b846aca6ac86ac66ac469a8698a67ae678e65a2658264ea64e864e664e464ae64a864a464a2648e648a6486648263a4638662ea62e862e662e461a8618a5f2c5f085d265d025c4c5c485c465c425b2e5b0859245902586e58685864586257265702564e564a56465642552e550a53245302526c526a52645262512c510a4f624f424e6e4e684e644e624e4c4e484e464e424e2e4e2c4e264e244d684d484b644b464a2e4a2c4a264a24496e494c47624742466c466a46644662464e464a46464642462e462c46264624456a454a43644346422e422c42264224416c414e3eec3eea3ee43ee23eae3ea83ea43ea23cce3cc83cc43cc23c8c3c8a3c843c82 else 0x7fe27fc67eac7ea87ea67ea27dec7dc87bec7bca79e279c4788c788a7884788277ea77ce75e675c2748e748a7486748273e473c272ae72a872a472a271e871ce6fac6f8c6da26d826cca6cc86cc66cc46cac6ca86ca66ca26c8c6c8a6c846c82))
  else 0

def caseRankFourMaskAt (idx : Nat) : Nat :=
  (caseRankFourMaskChunkAt (idx / 128) >>> (16 * (idx % 128))) % 65536

private def caseRankFourCoverChunkAt (q : Nat) : Nat :=
  if q < 5 then
    (if q < 2 then (if q < 1 then 0x2a6478d891181008124410102a64789895185008124410102a6478d895185008124410102a64789891181008124410102a6479db85095108124410102a6479df85495508124410102a64799b81091120224610102a64799f81491520224610102a6479dd81491520224610102a64799d85495520224610102a6479dd85495520224610102a64799d81491520224610102a6479d981091120224610102a64799985095120224610102a6479d985095120224610102a64799981091120224610102a647b1295585428124510102a647a1385495528124510102a647b5291581420324710102a647a5381491520324710102a647b1695185028124510102a647a1785095128124510102a647b5691181020324710102a647a5781091120324710102a647b5781091124528110102a647a5691181024528110102a647b1785095124620210102a647a1695185024620210102a647b5381491524528110102a647a5291581424528110102a647b1385495524620210102a647a1295585424620210102a647b5695585424528110102a647a5785495524528110102a647b1691581424720310102a647a1781491524720310102a647b5295185024528110102a647a5385095124528110102a647b1291181024720310102a647a1381091124720310102a647b1381091128124510102a647a1291181028124510102a647b5385095120224610102a647a5295185020224610102a647b1781491528124510102a647a1691581428124510102a647b5785495520224610102a647a5695585420224610102a647a84c0144524720310102a647ac4c0144524720310102a647a84c0144524620210102a647ac4c0144524620210102a647e4544480124620210102a647e0544480124620210102a647a04c0144524620210102a647a44c0144524620210102a647e8544480120224610102a647ec544480120224610102a647884c0144524620210102a6478c4c0144524620210102a647601805c4424620210102a647701805c4424620210102a647c4544480124620210102a647c05444801246202101 else 0x2a647ad891181008124410102a647a9895185008124410102a647ad895185008124410102a647a9891181008124410102a647b9d85495520224610102a647bdd81491520224610102a647b9d81491520224610102a647bdd85495520224610102a647adc91581408124410102a647a9c95585408124410102a647adc95585408124410102a647a9c91581408124410102a647b9985095120224610102a647bd981091120224610102a647b9981091120224610102a647bd985095120224610102a6479da91581424408110102a6479de91181024408110102a64799a95585424720310102a64799e95185024720310102a64789f85095124408110102a64789b85495524408110102a6478df81091124720310102a6478db81491524720310102a64789e91181008124410102a64789a91581408124410102a6478de95185020224610102a6478da95585420224610102a6478dc91181008124410102a64789c95185008124410102a6478dc95185008124410102a64789c91181008124410102a6478d891581408124410102a64789895585408124410102a6478d895585408124410102a64789891581408124410102a6479db85495508124410102a6479df85095108124410102a64799b81491520224610102a64799f81091120224610102a6478dc91181024620210102a64789c95185024620210102a6479dd85095120224610102a64799d81091120224610102a6478d891581424620210102a64789895585424620210102a6479d985495520224610102a64799981491520224610102a6479da91181024408110102a6479de91581424408110102a64799a95185024720310102a64799e95585424720310102a64789f85495524408110102a64789b85095124408110102a6478df81491524720310102a6478db81091124720310102a64789e91581408124410102a64789a91181008124410102a6478de95585420224610102a6478da95185020224610102a6478dc91581408124410102a64789c95585408124410102a6478dc95585408124410102a64789c915814081244101) else (if q < 3 then 0x2a647a8781091124528110102a647a4781091120538110102a647ec495185024720310102a647e8495185024620210102a647e8491181024720310102a647ec491181024620210102a647a4585095124620210102a647e0495185024620210102a647a0581091124620210102a647e4491181024620210102a647a8585095124408110102a647ac585095124408110102a647a8581091124408110102a647ac581091124408110102a647b4385495520538110102a647a4385495524528110102a647ac691181020538110102a647a4691181024528110102a647e8581091124408110102a647ec581091124408110102a647e8585095124408110102a647ec585095124408110102a647b4295585424528110102a647a4295585420538110102a647a8781491524528110102a647a4781491520538110102a64768495185024720310102a6476c495185024620210102a64768491181024720310102a6476c491181024620210102a64764591181024620210102a64764495185024620210102a64764595185024620210102a64764491181024620210102a6476c591181024408110102a64768591181024408110102a6476c595185024408110102a64768595185024408110102a647b4385095120538110102a647a4385095124528110102a647ac691581420538110102a647a4691581424528110102a6472c595185024408110102a64728595185024408110102a6472c591181024408110102a64728591181024408110102a647b4295185024528110102a647a4295185020538110102a647bdc91181008124410102a647b9c95185008124410102a647bdc95185008124410102a647b9c91181008124410102a647a998549553022c610102a647ad98149153022c610102a647a998149153022c610102a647ad98549553022c610102a647bd891581408124410102a647b9895585408124410102a647bd895585408124410102a647b9891581408124410102a647a9d8509513022c610102a647add8109113022c610102a647a9d8109113022c610102a647add8509513022c6101 else (if q < 4 then 0x2a64799a805c4424720310102a64799e90140424720310102a6478d9e44a4520508120102a6478d9e04a0520508120102a647899e44a4520508120102a647899e04a0520508120102a6478df40490124720310102a6478dbc0484524720310102a6479db44480124620210102a6479dfc0484524620210102a64789e805c4424620210102a64789a80144424620210102a6479dde44a4520508120102a6479dde04a0520508120102a64799de04a0520508120102a64799de44a4520508120102a6478dc845c0424620210102a6478dc805c4424720310102a64789c845c0424720310102a64789c805c4424620210102a6478d880144424620210102a647898c0144524620210102a6478d8c0144524620210102a64789880144424620210102a64799a90140424720310102a64799e805c4424720310102a6478dde04a0520508120102a6478dde44a4520508120102a64789de44a4520508120102a64789de04a0520508120102a6478dfc0484524720310102a6478db40490124720310102a647b17405d0124620210102a647a16d0140524620210102a647b13c4480524620210102a647a12805c4424620210102a6474cd91581428414310102a64748d9158142c414210102a6474cd95585428414310102a64748d9558542c414210102a647b16c0144524720310102a647a17445c0124720310102a647b12845c0424720310102a647a13c0484524720310102a6474c991581428414310102a6474899158142c414210102a6474c995585428414310102a6474899558542c414210102a647b17c4480524620210102a647a16805c4424620210102a6475cd91181028414310102a64758d9118102c414210102a6475cd95185028414310102a64758d9518502c414210102a647b13445c0124620210102a647a12c0144524620210102a647b16845c0424720310102a647a17c0484524720310102a6475c991181028414310102a6475899118102c414210102a6475c995185028414310102a6475899518502c414210102a647b12d0140524720310102a647a13405d01247203101 else 0x2a647d8b85495524408110102a647dce91181024408110102a647adc80144424620210102a647a9cd0140524620210102a647adcd0140524620210102a647a9c80144424620210102a647cce95185020418110102a647c8b81491520418110102a647dca95585420418110102a647d8f81091120418110102a647c8f85095124408110102a647cca91581424408110102a647bdc8014442c630210102a647b9cc014452c630210102a647bdcc014452c630210102a647b9c8014442c630210102a647d8b81091120418110102a647dce95585420418110102a647cce91581424408110102a647c8b85095124408110102a647ad880144424620210102a647a98c0144524620210102a647ad8c0144524620210102a647a9880144424620210102a647dca91181024408110102a647d8f85495524408110102a647bd88014442c630210102a647b98d014052c630210102a647bd8d014052c630210102a647b988014442c630210102a647c8f81491520418110102a647cca95185020418110102a6479dbc0484524620210102a6479df44480124620210102a64789e80144424620210102a64789a805c4424620210102a6479d9e04a0520508120102a6479d9e44a4520508120102a647999e04a0520508120102a647999e44a4520508120102a6478dc80144424620210102a64789cd0140524620210102a6478dcd0140524620210102a64789c80144424620210102a6478d8845c0424620210102a6478d8805c4424720310102a647898845c0424720310102a647898805c44246202101)))
  else 0

def caseRankFourCoverAt (idx : Nat) : Nat :=
  (caseRankFourCoverChunkAt (idx / 64) >>> (96 * (idx % 64))) % 79228162514264337593543950336

def findCaseRankFourIdx (m : Nat) : Nat :=
  withNatVal (bsearchStep caseRankFourMaskAt 304 256 m 0) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 128 m idx) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 64 m idx) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 32 m idx) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 16 m idx) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 8 m idx) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 4 m idx) fun idx =>
  withNatVal (bsearchStep caseRankFourMaskAt 304 2 m idx) fun idx =>
  bsearchStep caseRankFourMaskAt 304 1 m idx


def allFourCosetPfaffianTrue (c : Nat) : Bool :=
  pfaffianBool c && pfaffianBool (c ^^^ 513) &&
  pfaffianBool (c ^^^ 1040) && pfaffianBool (c ^^^ (513 ^^^ 1040))

def checkCaseRankFourTable : Bool :=
  allRange 0 304 (fun idx =>
    checkSixWedgeCover (caseRankFourCoverAt idx) 513 1040 (caseRankFourMaskAt idx)) &&
  allRange 0 8192 (fun k =>
    withNatVal (((k % 8) <<< 1) ||| ((k >>> 3) <<< 5)) fun c =>
      !allFourCosetPfaffianTrue c ||
        withNatVal (findCaseRankFourIdx c) fun idx =>
          (idx < 304) && (caseRankFourMaskAt idx == c))

theorem checkCaseRankFourTable_ok : checkCaseRankFourTable = true := by decide +kernel

private theorem compress_zero_four {c : Nat} (hc : c < 32768)
    (hb0 : c.testBit 0 = false) (hb4 : c.testBit 4 = false) :
    ∃ k < 8192, (((k % 8) <<< 1) ||| ((k >>> 3) <<< 5)) = c := by
  let k := ((c >>> 1) % 8) ||| ((c >>> 5) <<< 3)
  have hk_lt : k < 8192 :=
    Nat.or_lt_two_pow (n := 13) (by change (c / 2) % 8 < 2 ^ 13; omega)
      (by change (c / 32) * 8 < 2 ^ 13; omega)
  refine ⟨k, hk_lt, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro i
  dsimp only [k]
  by_cases hi0 : i = 0
  · subst hi0; simp [hb0, Nat.testBit_or, Nat.testBit_shiftLeft]
  · by_cases hi4 : i < 4
    · have hi13 : i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases hi13 with rfl | rfl | rfl <;>
      · change (((((c >>> 1) % 2 ^ 3) ||| ((c >>> 5) <<< 3)) % 2 ^ 3) <<< 1 ||| _).testBit _ = _
        simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    · by_cases hiEq4 : i = 4
      · subst hiEq4
        change (((((c >>> 1) % 2 ^ 3) ||| ((c >>> 5) <<< 3)) % 2 ^ 3) <<< 1 ||| _).testBit 4 = c.testBit 4
        simp [hb4, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
      · have hge5 : i ≥ 5 := by omega
        change (((((c >>> 1) % 2 ^ 3) ||| ((c >>> 5) <<< 3)) % 2 ^ 3) <<< 1 |||
          (((((c >>> 1) % 2 ^ 3) ||| ((c >>> 5) <<< 3)) >>> 3) <<< 5)).testBit i = c.testBit i
        rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
        have hnot3 : ¬ (i - 1 < 3) := by omega
        simp only [show i ≥ 1 by omega, decide_true, Bool.true_and, hnot3, decide_false,
          Bool.false_and, Bool.false_or]
        rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_or,
          Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
        have hnot3' : ¬ (3 + (i - 5) < 3) := by omega
        have hadd : 5 + (3 + (i - 5) - 3) = i := by omega
        simp [hge5, hnot3', hadd]

private theorem hasMaskWedgeCover_six_canonPlaneFour_coset (c : Nat) (hc : c < 32768)
    (hb0 : c.testBit 0 = false) (hb4 : c.testBit 4 = false) :
    HasMaskWedgeCover 6 [513, 1040, c] := by
  let dA := c
  let dB := c ^^^ 513
  let dC := c ^^^ 1040
  let dD := c ^^^ (513 ^^^ 1040)
  have hFromTwo : ∀ d : Nat, d < 32768 → (d = dA ∨ d = dB ∨ d = dC ∨ d = dD) →
      pfaffianBool d = false → HasMaskWedgeCover 6 [513, 1040, c] := by
    intro d hd_lt hd hpf
    have h42 := hasMaskWedgeCover_append hasMaskWedgeCover_four_canonPlaneFour
      (hasMaskWedgeCover_two_of_pfaffian_false hd_lt hpf)
    refine hasMaskWedgeCover_of_span h42 fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h 513 (by simp)
    · exact h 1040 (by simp)
    · rcases hd with rfl | rfl | rfl | rfl
      · exact h c (by simp)
      · have hx : (c ^^^ 513) ^^^ 513 = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [← hx]; exact inWedgeSpan_xor (h dB (by simp)) (h 513 (by simp))
      · have hx : (c ^^^ 1040) ^^^ 1040 = c := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        rw [← hx]; exact inWedgeSpan_xor (h dC (by simp)) (h 1040 (by simp))
      · have hx : ((c ^^^ (513 ^^^ 1040)) ^^^ 513) ^^^ 1040 = c := by
          apply Nat.eq_of_testBit_eq
          intro i; simp only [Nat.testBit_xor]
          cases c.testBit i <;> cases (513 : Nat).testBit i <;> cases (1040 : Nat).testBit i <;> rfl
        rw [← hx]
        exact inWedgeSpan_xor (inWedgeSpan_xor (h dD (by simp)) (h 513 (by simp))) (h 1040 (by simp))
  by_cases hpfA : pfaffianBool dA = false
  · exact hFromTwo dA hc (Or.inl rfl) hpfA
  · by_cases hpfB : pfaffianBool dB = false
    · exact hFromTwo dB (xor_lt_pow_fifteen hc (by omega)) (Or.inr (Or.inl rfl)) hpfB
    · by_cases hpfC : pfaffianBool dC = false
      · exact hFromTwo dC (xor_lt_pow_fifteen hc (by omega)) (Or.inr (Or.inr (Or.inl rfl))) hpfC
      · by_cases hpfD : pfaffianBool dD = false
        · exact hFromTwo dD (xor_lt_pow_fifteen hc (by omega)) (Or.inr (Or.inr (Or.inr rfl))) hpfD
        · have hall : allFourCosetPfaffianTrue c = true := by
            unfold allFourCosetPfaffianTrue
            simp [Bool.eq_true_of_not_eq_false hpfA, Bool.eq_true_of_not_eq_false hpfB,
              Bool.eq_true_of_not_eq_false hpfC, Bool.eq_true_of_not_eq_false hpfD]
          have hok := checkCaseRankFourTable_ok
          unfold checkCaseRankFourTable at hok
          rw [Bool.and_eq_true] at hok
          obtain ⟨hentries_all, hexh_all⟩ := hok
          obtain ⟨k, hk_lt, hk_eq⟩ := compress_zero_four hc hb0 hb4
          have hfind := allRange_ok _ 8192 0 hexh_all k (Nat.zero_le _) hk_lt
          dsimp only at hfind
          simp only [withNatVal_eq] at hfind
          rw [hk_eq, hall] at hfind
          simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
            beq_iff_eq] at hfind
          obtain ⟨hidx_lt, hmask_eq⟩ := hfind
          have hcov := allRange_ok _ 304 0 hentries_all (findCaseRankFourIdx c) (Nat.zero_le _) hidx_lt
          dsimp only at hcov
          rw [hmask_eq] at hcov
          exact hasMaskWedgeCover_of_checkSixWedgeCover hcov

/-- Any triple `[gA, gB, gC]` whose first two generators span a `pfaffianBool = false` plane is
covered by at most six wedges. -/
theorem hasMaskWedgeCover_six_of_all_pfaffian_false {gA gB gC : Nat}
    (hA : gA < 32768) (hB : gB < 32768) (hC : gC < 32768)
    (hpfA : pfaffianBool gA = false) (hpfB : pfaffianBool gB = false)
    (hpfAB : pfaffianBool (gA ^^^ gB) = false) :
    HasMaskWedgeCover 6 [gA, gB, gC] := by
  by_cases hgAZ : gA = 0
  · subst hgAZ
    have h05 := hasMaskWedgeCover_append hasMaskWedgeCover_zero_singleton
      (hasMaskWedgeCover_five_pair hB hC)
    exact hasMaskWedgeCover_mono h05 (by omega)
  · obtain ⟨seq, hcanon⟩ := exists_norm_elemSeq hgAZ hA
    have hpfR : pfaffianBool (applyElemSeq seq gA) = false := by
      rw [pfaffianBool_applyElemSeq, hpfA]
    rcases hcanon with h1 | h513 | h16897
    · have hA1 : HasMaskWedgeCover 1 [gA] := by
        refine hasMaskWedgeCover_of_applyElemSeq seq (S := [gA]) ?_
        simpa [h1] using (hasMaskWedgeCover_canonical_single _ (Or.inl h1)).1 h1
      exact hasMaskWedgeCover_append hA1 (hasMaskWedgeCover_five_pair hB hC)
    · let qB := applyElemSeq seq gB
      let qC := applyElemSeq seq gC
      have hqB_lt : qB < 32768 := applyElemSeq_lt seq hB
      have hqC_lt : qC < 32768 := applyElemSeq_lt seq hC
      have hpf_qB : pfaffianBool qB = false := by dsimp [qB]; rw [pfaffianBool_applyElemSeq, hpfB]
      have hpf_qBX : pfaffianBool (513 ^^^ qB) = false := by
        have hx : 513 ^^^ qB = applyElemSeq seq (gA ^^^ gB) := by rw [applyElemSeq_xor, h513]
        rw [hx, pfaffianBool_applyElemSeq, hpfAB]
      refine hasMaskWedgeCover_of_applyElemSeq seq (S := [gA, gB, gC]) ?_
      change HasMaskWedgeCover 6 [applyElemSeq seq gA, qB, qC]
      rw [h513]
      let y := if qB.testBit 0 then 513 ^^^ qB else qB
      have hy_lt : y < 32768 := by
        dsimp [y]; split
        · exact xor_lt_pow_fifteen (by omega) hqB_lt
        · exact hqB_lt
      have hy0 : y.testBit 0 = false := by
        dsimp [y]; by_cases h0 : qB.testBit 0 <;> simp [h0]
      have hpf_y : pfaffianBool y = false := by
        dsimp [y]; split
        · exact hpf_qBX
        · exact hpf_qB
      have hpf_yX : pfaffianBool (513 ^^^ y) = false := by
        dsimp [y]; split
        · have hx : 513 ^^^ (513 ^^^ qB) = qB := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [hx]; exact hpf_qB
        · exact hpf_qBX
      have hcovY : HasMaskWedgeCover 6 [513, y, qC] := by
        have hTwo513 : HasMaskWedgeCover 2 [513] :=
          (hasMaskWedgeCover_canonical_single 513 (Or.inr (Or.inl rfl))).2.1 rfl
        by_cases hwY : isLeOneWedgeBool y = true
        · exact hasMaskWedgeCover_append
            (hasMaskWedgeCover_append hTwo513 (hasMaskWedgeCover_one_of_isLeOneWedgeBool hy_lt hwY))
            (hasMaskWedgeCover_three_single hqC_lt)
        · by_cases hwYX : isLeOneWedgeBool (513 ^^^ y) = true
          · have h213 := hasMaskWedgeCover_append
              (hasMaskWedgeCover_append hTwo513
                (hasMaskWedgeCover_one_of_isLeOneWedgeBool (xor_lt_pow_fifteen (by omega) hy_lt) hwYX))
              (hasMaskWedgeCover_three_single hqC_lt)
            refine hasMaskWedgeCover_of_span h213 fun h z hz => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl | rfl
            · exact h 513 (by simp)
            · have hx : 513 ^^^ (513 ^^^ y) = y := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              rw [← hx]; exact inWedgeSpan_xor (h 513 (by simp)) (h (513 ^^^ y) (by simp))
            · exact h qC (by simp)
          · by_cases hsp : hasThreeWedgeSplitBool y = true
            · exact hasMaskWedgeCover_append (hasMaskWedgeCover_three_of_split hy_lt hsp)
                (hasMaskWedgeCover_three_single hqC_lt)
            · have hneed : needsStabRankFourTable y = true := by
                unfold needsStabRankFourTable
                simp [withNatVal_eq, hpf_y, hpf_yX, Bool.eq_false_iff.mpr hwY,
                  Bool.eq_false_iff.mpr hwYX, Bool.eq_false_iff.mpr hsp]
              have hok := checkStabRankFourTable_ok
              unfold checkStabRankFourTable at hok
              rw [Bool.and_eq_true] at hok
              obtain ⟨hentries_all, hexh_all⟩ := hok
              have heven : (y >>> 1) <<< 1 = y := by
                have hmod : y % 2 = 0 := by have := Nat.testBit_zero y; rw [hy0] at this; omega
                change (y / 2) * 2 = y; omega
              have hk_lt : y >>> 1 < 16384 := by change y / 2 < 16384; omega
              have hfind := allRange_ok _ 16384 0 hexh_all (y >>> 1) (Nat.zero_le _) hk_lt
              dsimp only at hfind
              simp only [withNatVal_eq] at hfind
              rw [heven, hneed] at hfind
              simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
                beq_iff_eq] at hfind
              obtain ⟨hidx_lt, hmask_eq⟩ := hfind
              have hent := allRange_ok _ 1440 0 hentries_all (findStabRankFourIdx y) (Nat.zero_le _) hidx_lt
              dsimp only at hent
              simp only [withNatVal_eq] at hent
              rw [hmask_eq] at hent
              simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hent
              obtain ⟨⟨hAB, hp513⟩, hpY⟩ := hent
              let A := stabRankFourMatAt (findStabRankFourIdx y)
              refine hasMaskWedgeCover_of_pullMask hAB (S := [513, y, qC]) ?_
              change HasMaskWedgeCover 6 [pullMask A 513, pullMask A y, pullMask A qC]
              rw [hp513]
              let rC := pullMask A qC
              let c1 := if rC.testBit 0 then rC ^^^ 513 else rC
              let c := if c1.testBit 4 then c1 ^^^ 1040 else c1
              have hrC_lt : rC < 32768 := pullMask_lt A qC
              have hc1_lt : c1 < 32768 := by
                dsimp [c1]; split
                · exact xor_lt_pow_fifteen hrC_lt (by omega)
                · exact hrC_lt
              have hc_lt : c < 32768 := by
                dsimp [c]; split
                · exact xor_lt_pow_fifteen hc1_lt (by omega)
                · exact hc1_lt
              have hc_b0 : c.testBit 0 = false := by
                have h1 : c1.testBit 0 = false := by
                  dsimp [c1]; by_cases h0 : rC.testBit 0 <;> simp [h0]
                dsimp [c]; by_cases h4 : c1.testBit 4 <;> simp [h4, h1]
              have hc_b4 : c.testBit 4 = false := by
                dsimp [c]; by_cases h4 : c1.testBit 4 <;> simp [h4]
              have hcovC := hasMaskWedgeCover_six_canonPlaneFour_coset c hc_lt hc_b0 hc_b4
              refine hasMaskWedgeCover_of_span hcovC fun h z hz => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
              rcases hz with rfl | rfl | rfl
              · exact h 513 (by simp)
              · rcases hpY with hEq | hEq <;> rw [hEq]
                · exact h 1040 (by simp)
                · exact inWedgeSpan_xor (h 1040 (by simp)) (h 513 (by simp))
              · have hC_in := h c (by simp)
                dsimp only [c, c1] at hC_in
                change InWedgeSpan _ _ rC
                by_cases h0 : rC.testBit 0
                · simp only [h0, ite_true] at hC_in
                  by_cases h4 : (rC ^^^ 513).testBit 4
                  · simp only [h4, ite_true] at hC_in
                    have hx : ((rC ^^^ 513) ^^^ 1040) ^^^ 1040 ^^^ 513 = rC := by
                      rw [Nat.xor_assoc (rC ^^^ 513) 1040 1040, Nat.xor_self, Nat.xor_zero,
                        Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                    rw [← hx]
                    exact inWedgeSpan_xor (inWedgeSpan_xor hC_in (h 1040 (by simp))) (h 513 (by simp))
                  · simp only [h4, Bool.false_eq_true, ite_false] at hC_in
                    have hx : (rC ^^^ 513) ^^^ 513 = rC := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                    rw [← hx]; exact inWedgeSpan_xor hC_in (h 513 (by simp))
                · simp only [h0, Bool.false_eq_true, ite_false] at hC_in
                  by_cases h4 : rC.testBit 4
                  · simp only [h4, ite_true] at hC_in
                    have hx : (rC ^^^ 1040) ^^^ 1040 = rC := by rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
                    rw [← hx]; exact inWedgeSpan_xor hC_in (h 1040 (by simp))
                  · simp only [h4, Bool.false_eq_true, ite_false] at hC_in
                    exact hC_in
      refine hasMaskWedgeCover_of_span hcovY fun h z hz => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact h 513 (by simp)
      · dsimp only [y] at h
        by_cases h0 : qB.testBit 0
        · simp only [h0, ite_true] at h
          have hx : 513 ^^^ (513 ^^^ qB) = qB := by rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
          rw [← hx]; exact inWedgeSpan_xor (h 513 (by simp)) (h (513 ^^^ qB) (by simp))
        · simp only [h0, Bool.false_eq_true, ite_false] at h
          exact h qB (by simp)
      · exact h qC (by simp)
    · rw [h16897] at hpfR
      exact absurd hpfR (by decide)

/-! ### Fano-plane (`PG(2, 2)`) two-coloring dichotomy and universal six-wedge cover -/

private theorem fano_monochromatic_line (cA cB cAB cC cAC cBC cABC : Bool) :
    (cA = cB ∧ cB = cAB) ∨
    (cA = cC ∧ cC = cAC) ∨
    (cB = cC ∧ cC = cBC) ∨
    (cA = cBC ∧ cBC = cABC) ∨
    (cB = cAC ∧ cAC = cABC) ∨
    (cC = cAB ∧ cAB = cABC) ∨
    (cAB = cAC ∧ cAC = cBC) := by
  revert cA cB cAB cC cAC cBC cABC; decide

private theorem hasMaskWedgeCover_six_of_monochromatic_plane {gA gB gC : Nat}
    (hA : gA < 32768) (hB : gB < 32768) (hC : gC < 32768)
    (heq1 : pfaffianBool gA = pfaffianBool gB)
    (heq2 : pfaffianBool gB = pfaffianBool (gA ^^^ gB)) :
    HasMaskWedgeCover 6 [gA, gB, gC] := by
  cases hpfA : pfaffianBool gA
  · have hpfB : pfaffianBool gB = false := heq1.symm.trans hpfA
    have hpfAB : pfaffianBool (gA ^^^ gB) = false := heq2.symm.trans hpfB
    exact hasMaskWedgeCover_six_of_all_pfaffian_false hA hB hC hpfA hpfB hpfAB
  · have hpfB : pfaffianBool gB = true := heq1.symm.trans hpfA
    have hpfAB : pfaffianBool (gA ^^^ gB) = true := heq2.symm.trans hpfB
    exact hasMaskWedgeCover_six_of_all_pfaffian_true hA hB hC hpfA hpfB hpfAB

/-- Every three fifteen-bit masks in `Λ²(𝔽₂⁶)` are covered by at most six wedges. -/
theorem hasMaskWedgeCover_six_triple {mA mB mC : Nat}
    (hA : mA < 32768) (hB : mB < 32768) (hC : mC < 32768) :
    HasMaskWedgeCover 6 [mA, mB, mC] := by
  let xAB := mA ^^^ mB
  let xAC := mA ^^^ mC
  let xBC := mB ^^^ mC
  let xABC := (mA ^^^ mB) ^^^ mC
  have hAB : xAB < 32768 := xor_lt_pow_fifteen hA hB
  have hAC : xAC < 32768 := xor_lt_pow_fifteen hA hC
  have hBC : xBC < 32768 := xor_lt_pow_fifteen hB hC
  have hmono := fano_monochromatic_line (pfaffianBool mA) (pfaffianBool mB) (pfaffianBool xAB)
    (pfaffianBool mC) (pfaffianBool xAC) (pfaffianBool xBC) (pfaffianBool xABC)
  rcases hmono with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact hasMaskWedgeCover_six_of_monochromatic_plane hA hB hC e1 e2
  · have hcov := hasMaskWedgeCover_six_of_monochromatic_plane hA hC hB e1 e2
    refine hasMaskWedgeCover_of_span hcov fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> [exact h mA (by simp); exact h mB (by simp); exact h mC (by simp)]
  · have hcov := hasMaskWedgeCover_six_of_monochromatic_plane hB hC hA e1 e2
    refine hasMaskWedgeCover_of_span hcov fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl <;> [exact h mA (by simp); exact h mB (by simp); exact h mC (by simp)]
  · have hxEq : mA ^^^ xBC = xABC := by dsimp [xBC, xABC]; rw [Nat.xor_assoc]
    have hcov := hasMaskWedgeCover_six_of_monochromatic_plane hA hBC hB e1 (by rw [hxEq]; exact e2)
    refine hasMaskWedgeCover_of_span hcov fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h mA (by simp)
    · exact h mB (by simp)
    · have hc : mB ^^^ xBC = mC := by dsimp [xBC]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← hc]; exact inWedgeSpan_xor (h mB (by simp)) (h xBC (by simp))
  · have hxEq : mB ^^^ xAC = xABC := by
      dsimp [xAC, xABC]
      rw [← Nat.xor_assoc, Nat.xor_comm mB mA]
    have hcov := hasMaskWedgeCover_six_of_monochromatic_plane hB hAC hA e1 (by rw [hxEq]; exact e2)
    refine hasMaskWedgeCover_of_span hcov fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h mA (by simp)
    · exact h mB (by simp)
    · have hc : mA ^^^ xAC = mC := by dsimp [xAC]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← hc]; exact inWedgeSpan_xor (h mA (by simp)) (h xAC (by simp))
  · have hxEq : mC ^^^ xAB = xABC := by dsimp [xAB, xABC]; rw [Nat.xor_comm]
    have hcov := hasMaskWedgeCover_six_of_monochromatic_plane hC hAB hA e1 (by rw [hxEq]; exact e2)
    refine hasMaskWedgeCover_of_span hcov fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h mA (by simp)
    · have hb : mA ^^^ xAB = mB := by dsimp [xAB]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← hb]; exact inWedgeSpan_xor (h mA (by simp)) (h xAB (by simp))
    · exact h mC (by simp)
  · have hxEq : xAB ^^^ xAC = xBC := by
      dsimp [xAB, xAC, xBC]
      apply Nat.eq_of_testBit_eq
      intro i; simp only [Nat.testBit_xor]
      cases mA.testBit i <;> cases mB.testBit i <;> cases mC.testBit i <;> rfl
    have hcov := hasMaskWedgeCover_six_of_monochromatic_plane hAB hAC hA e1 (by rw [hxEq]; exact e2)
    refine hasMaskWedgeCover_of_span hcov fun h z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h mA (by simp)
    · have hb : mA ^^^ xAB = mB := by dsimp [xAB]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← hb]; exact inWedgeSpan_xor (h mA (by simp)) (h xAB (by simp))
    · have hc : mA ^^^ xAC = mC := by dsimp [xAC]; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      rw [← hc]; exact inWedgeSpan_xor (h mA (by simp)) (h xAC (by simp))

/-! ### Universal six-gate quadratic realization and three-output optimality up to six inputs -/

/-- Every six-input, three-output Boolean map with quadratic coordinate functions has a quadratic
circuit with at most six AND gates. -/
theorem qmcLe_six_of_three_quad_outputs (f : (Fin 6 → F) → Fin 3 → F)
    (hq : ∀ o : Fin 3, IsQuadFn (fun x => f x o)) :
    QMCLe f 6 := by
  let m : Fin 3 → Nat := fun o => maskFromVec (coef (fun x => f x o))
  obtain ⟨u, v, hmem⟩ := hasMaskWedgeCover_six_triple
    (maskFromVec_lt (coef (fun x => f x 0)))
    (maskFromVec_lt (coef (fun x => f x 1)))
    (maskFromVec_lt (coef (fun x => f x 2)))
  have hexC : ∀ o : Fin 3, ∃ c : Fin 6 → F,
      coef (fun x => f x o) = ∑ k : Fin 6, c k • wedgeF (u k) (v k) := by
    intro o
    have hin : m o ∈ [m 0, m 1, m 2] := by fin_cases o <;> simp
    obtain ⟨c, hc⟩ := hmem (m o) hin
    rw [vecFromMask_maskFromVec] at hc
    exact ⟨c, hc⟩
  let cOut : Fin 3 → Fin 6 → F := fun o => Classical.choose (hexC o)
  have hcOut : ∀ o : Fin 3,
      coef (fun x => f x o) = ∑ k : Fin 6, cOut o k • wedgeF (u k) (v k) :=
    fun o => Classical.choose_spec (hexC o)
  let rem : Fin 3 → Bfn 6 := fun o x =>
    f x o + ∑ k : Fin 6, cOut o k * (lin6 (u k) x * lin6 (v k) x)
  have hrem_aff : ∀ o : Fin 3, IsAffineFn (rem o) := by
    intro o
    have hrem_quad : IsQuadFn (rem o) :=
      isQuadFn_add (hq o)
        (Submodule.sum_mem (quadSub 6) fun k _ =>
          isQuadFn_smul (cOut o k) (wedgeFn_isQuadFn (u k) (v k)))
    refine isAffineFn_of_isQuadFn_coef_zero hrem_quad fun p => ?_
    dsimp only [rem]
    rw [coef_add, coef_sum, congrFun (hcOut o) p]
    have hsum : (∑ k : Fin 6, coef (fun x => cOut o k * (lin6 (u k) x * lin6 (v k) x)) p) =
        (∑ k : Fin 6, cOut o k • wedgeF (u k) (v k)) p := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [coef_smul]
      have hmul : (fun x : Fin 6 → F => lin6 (u k) x * lin6 (v k) x) =
          fun x => (0 + lin6 (u k) x) * (0 + lin6 (v k) x) := by funext x; simp
      rw [hmul, coef_mul]
    rw [hsum]
    exact f_add_self _
  have hexAff : ∀ o : Fin 3, ∃ ca : F × (Fin 6 → F),
      ∀ x : Fin 6 → F, rem o x = ca.1 + lin6 ca.2 x := by
    intro o
    obtain ⟨c0, a0, heq⟩ := (isAffineFn_iff_exists (rem o)).mp (hrem_aff o)
    exact ⟨(c0, a0), heq⟩
  let C : Circuit (Fin 6) (Fin 3) :=
    { size := 6
       left := fun k => ⟨0, u k, 0⟩
       right := fun k => ⟨0, v k, 0⟩
       out := fun o => ⟨(Classical.choose (hexAff o)).1, (Classical.choose (hexAff o)).2, cOut o⟩ }
  refine ⟨C, fun _ _ => ⟨rfl, rfl⟩, le_rfl, fun x o => ?_⟩
  have hgate : ∀ k : Fin 6, C.gateVal x k = lin6 (u k) x * lin6 (v k) x := by
    intro k
    rw [gateVal_unfold]
    simp [C, Affine.evalBelow, lin6]
  dsimp only [Circuit.outVal, Affine.evalBelow]
  have hgatSum : (∑ k : Fin C.size,
      if hk : k.val < C.size then (C.out o).gat k * C.gateVal x k else 0) =
      ∑ k : Fin 6, cOut o k * (lin6 (u k) x * lin6 (v k) x) := by
    change (∑ k : Fin 6, if hk : k.val < 6 then cOut o k * C.gateVal x k else 0) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [k.isLt, hgate k]
  rw [hgatSum]
  have hremEq := Classical.choose_spec (hexAff o) x
  dsimp only [C]
  change (Classical.choose (hexAff o)).1 + lin6 (Classical.choose (hexAff o)).2 x +
    ∑ k : Fin 6, cOut o k * (lin6 (u k) x * lin6 (v k) x) = f x o
  rw [← hremEq]
  dsimp only [rem]
  have hcancel : ∀ a b : F, a + b + b = a := by intro a b; revert a b; decide
  exact hcancel _ _

theorem qmcLe_mono {I O : Type} [Fintype I] {f : (I → F) → O → F} {s t : ℕ}
    (h : QMCLe f s) (hst : s ≤ t) : QMCLe f t := by
  obtain ⟨C, hCq, hCsz, hCcomp⟩ := h
  exact ⟨C, hCq, le_trans hCsz hst, hCcomp⟩

/-- On six inputs, no three-output Boolean map separates multiplicative complexity from quadratic
multiplicative complexity. -/
theorem noSeparationWithThreeOutputsOnSixInputs (f : (Fin 6 → F) → Fin 3 → F) :
    ¬ Separates f := by
  rintro ⟨⟨tQ, htQ⟩, t, hmc, hnqmc⟩
  have hq : ∀ o : Fin 3, IsQuadFn (fun x => f x o) := isQuadFn_of_qmcLe htQ
  by_cases ht : t ≤ 5
  · exact hnqmc (qmcLe_of_mcLe_le_five hq ht hmc)
  · exact hnqmc (qmcLe_mono (qmcLe_six_of_three_quad_outputs f hq) (by omega))

private def projInput {n : ℕ} (hn : n ≤ 6) (x : Fin 6 → F) : Fin n → F :=
  fun i => x (Fin.castLE hn i)

private def padInput {n : ℕ} (y : Fin n → F) : Fin 6 → F :=
  fun j => if hj : j.val < n then y ⟨j.val, hj⟩ else 0

private theorem projInput_padInput {n : ℕ} (hn : n ≤ 6) (y : Fin n → F) :
    projInput hn (padInput y) = y := by
  funext i
  simp [projInput, padInput, i.isLt]

private def liftAffine {n g : ℕ} (A : Affine (Fin n) g) : Affine (Fin 6) g where
  const := A.const
  lin := fun j => if hj : j.val < n then A.lin ⟨j.val, hj⟩ else 0
  gat := A.gat

private def restrictAffine {n g : ℕ} (hn : n ≤ 6) (A : Affine (Fin 6) g) : Affine (Fin n) g where
  const := A.const
  lin := fun i => A.lin (Fin.castLE hn i)
  gat := A.gat

private theorem sum_liftAffine_lin {n g : ℕ} (hn : n ≤ 6) (A : Affine (Fin n) g) (x : Fin 6 → F) :
    (∑ j : Fin 6, (liftAffine A).lin j * x j) = ∑ i : Fin n, A.lin i * projInput hn x i := by
  have hsub : (Finset.univ.filter (fun j : Fin 6 => j.val < n)).sum
      (fun j => (liftAffine A).lin j * x j) =
      ∑ i : Fin n, A.lin i * projInput hn x i := by
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg (fun x : Fin n => x.val) hab))
      (fun i _ => ⟨Fin.castLE hn i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => ?_)
    have hjn : j.val < n := (Finset.mem_filter.mp hj).2
    simp [liftAffine, projInput, hjn, Fin.castLE]
  rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 => j.val < n)]
  have hzero : (Finset.univ.filter (fun j : Fin 6 => ¬ j.val < n)).sum
      (fun j => (liftAffine A).lin j * x j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnj : ¬ j.val < n := (Finset.mem_filter.mp hj).2
    simp [liftAffine, hnj]
  rw [hzero, add_zero]

private theorem sum_restrictAffine_lin {n g : ℕ} (hn : n ≤ 6)
    (A : Affine (Fin 6) g) (y : Fin n → F) :
    (∑ i : Fin n, (restrictAffine hn A).lin i * y i) = ∑ j : Fin 6, A.lin j * padInput y j := by
  symm
  have hsub : (Finset.univ.filter (fun j : Fin 6 => j.val < n)).sum
      (fun j => A.lin j * padInput y j) =
      ∑ i : Fin n, (restrictAffine hn A).lin i * y i := by
    refine Finset.sum_bij (fun j hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => Fin.ext (by simpa using congrArg (fun x : Fin n => x.val) hab))
      (fun i _ => ⟨Fin.castLE hn i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
      (fun j hj => ?_)
    have hjn : j.val < n := (Finset.mem_filter.mp hj).2
    simp [restrictAffine, padInput, hjn, Fin.castLE]
  rw [← hsub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin 6 => j.val < n)]
  have hzero : (Finset.univ.filter (fun j : Fin 6 => ¬ j.val < n)).sum
      (fun j => A.lin j * padInput y j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hnj : ¬ j.val < n := (Finset.mem_filter.mp hj).2
    simp [padInput, hnj]
  rw [hzero, add_zero]

private def liftCircuit {n : ℕ} {O : Type} (C : Circuit (Fin n) O) : Circuit (Fin 6) O where
  size := C.size
  left := fun r => liftAffine (C.left r)
  right := fun r => liftAffine (C.right r)
  out := fun o => liftAffine (C.out o)

private def restrictCircuit {n : ℕ} {O : Type} (hn : n ≤ 6) (C : Circuit (Fin 6) O) :
    Circuit (Fin n) O where
  size := C.size
  left := fun r => restrictAffine hn (C.left r)
  right := fun r => restrictAffine hn (C.right r)
  out := fun o => restrictAffine hn (C.out o)

private theorem liftCircuit_gateVal {n : ℕ} {O : Type} (hn : n ≤ 6)
    (C : Circuit (Fin n) O) (x : Fin 6 → F) :
    ∀ (m : ℕ) (r : Fin C.size), r.val < m →
      (liftCircuit C).gateVal x r = C.gateVal (projInput hn x) r
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, hr => by
      rw [gateVal_unfold (liftCircuit C), gateVal_unfold C]
      have heval : ∀ A : Affine (Fin n) C.size,
          (liftAffine A).evalBelow x r.val (fun j _ => (liftCircuit C).gateVal x j) =
            A.evalBelow (projInput hn x) r.val (fun j _ => C.gateVal (projInput hn x) j) := by
        intro A
        simp only [Affine.evalBelow, sum_liftAffine_lin hn]
        congr 1
        · rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < r.val
          · have hjm : j.val < m := by omega
            simp [liftAffine, hj, liftCircuit_gateVal hn C x m j hjm]
          · simp [hj]
      exact congrArg₂ (· * ·) (heval (C.left r)) (heval (C.right r))

private theorem liftCircuit_outVal {n : ℕ} {O : Type} (hn : n ≤ 6)
    (C : Circuit (Fin n) O) (x : Fin 6 → F) (o : O) :
    (liftCircuit C).outVal x o = C.outVal (projInput hn x) o := by
  simp only [Circuit.outVal, liftCircuit, Affine.evalBelow, sum_liftAffine_lin hn]
  congr 1
  · rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [liftAffine, j.isLt, liftCircuit_gateVal hn C x C.size j j.isLt]

private theorem restrictCircuit_gateVal {n : ℕ} {O : Type} (hn : n ≤ 6)
    (C : Circuit (Fin 6) O) (y : Fin n → F) :
    ∀ (m : ℕ) (r : Fin C.size), r.val < m →
      (restrictCircuit hn C).gateVal y r = C.gateVal (padInput y) r
  | 0, _, hr => absurd hr (Nat.not_lt_zero _)
  | m + 1, r, hr => by
      rw [gateVal_unfold (restrictCircuit hn C), gateVal_unfold C]
      have heval : ∀ A : Affine (Fin 6) C.size,
          (restrictAffine hn A).evalBelow y r.val (fun j _ => (restrictCircuit hn C).gateVal y j) =
            A.evalBelow (padInput y) r.val (fun j _ => C.gateVal (padInput y) j) := by
        intro A
        simp only [Affine.evalBelow, sum_restrictAffine_lin hn]
        congr 1
        · rfl
        · refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j.val < r.val
          · have hjm : j.val < m := by omega
            simp [restrictAffine, hj, restrictCircuit_gateVal hn C y m j hjm]
          · simp [hj]
      exact congrArg₂ (· * ·) (heval (C.left r)) (heval (C.right r))

private theorem restrictCircuit_outVal {n : ℕ} {O : Type} (hn : n ≤ 6)
    (C : Circuit (Fin 6) O) (y : Fin n → F) (o : O) :
    (restrictCircuit hn C).outVal y o = C.outVal (padInput y) o := by
  simp only [Circuit.outVal, restrictCircuit, Affine.evalBelow, sum_restrictAffine_lin hn]
  congr 1
  · rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp [restrictAffine, j.isLt, restrictCircuit_gateVal hn C y C.size j j.isLt]

/-- For every `n ≤ 6`, no three-output Boolean map on `n` inputs separates multiplicative
complexity from quadratic multiplicative complexity. -/
theorem noSeparationWithThreeOutputsUpToSixInputs (n : ℕ) (hn : n ≤ 6)
    (f : (Fin n → F) → Fin 3 → F) : ¬ Separates f := by
  rintro ⟨⟨tQ, CQ, hCQ_quad, hCQ_sz, hCQ_comp⟩, t, ⟨C, hC_sz, hC_comp⟩, hnqmc⟩
  let fSix : (Fin 6 → F) → Fin 3 → F := fun x => f (projInput hn x)
  have hQSix : QMCLe fSix tQ :=
    ⟨liftCircuit CQ, hCQ_quad, hCQ_sz, fun x o => by
      rw [liftCircuit_outVal hn, hCQ_comp]⟩
  have hMSix : MCLe fSix t :=
    ⟨liftCircuit C, hC_sz, fun x o => by
      rw [liftCircuit_outVal hn, hC_comp]⟩
  have hNSix : ¬ QMCLe fSix t := by
    rintro ⟨CSix, hCSix_quad, hCSix_sz, hCSix_comp⟩
    refine hnqmc ⟨restrictCircuit hn CSix, hCSix_quad, hCSix_sz, fun y o => ?_⟩
    rw [restrictCircuit_outVal hn, hCSix_comp]
    dsimp only [fSix]
    rw [projInput_padInput hn]
  exact noSeparationWithThreeOutputsOnSixInputs fSix ⟨⟨tQ, hQSix⟩, t, hMSix, hNSix⟩

end TruthMines.MultiplicativeComplexity
