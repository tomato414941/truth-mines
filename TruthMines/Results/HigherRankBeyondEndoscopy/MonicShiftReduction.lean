-- SPDX-License-Identifier: MIT
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalIdealDecomposition
public import TruthMines.Results.HigherRankBeyondEndoscopy.QBinomIdentities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Generating-series reduction of the shared finite-colength ideal decomposition. -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.HigherRankBeyondEndoscopy

open NumberField Polynomial
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta TruthMines.Core.NumberTheory.Arith.Local
open scoped BigOperators Classical Polynomial

/-- Weighted count `W_d(k, m) = ∑_{J : |R[X]/J| = q^k, monicDeg J ≤ d, constVal J = m} q^{m - k}`
of polynomial ideals of colength `k`, monic degree `≤ d`, and constant-term valuation `m`. -/
def weightedPolyIdealSum (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (d k m : ℕ) : ℂ :=
  (Nat.card {J : Ideal R[X] //
      Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ d ∧ constVal J = m} : ℂ) *
    ((residueCard R : ℂ) ^ ((m : ℤ) - (k : ℤ)))

/-- Formal power-series relation `(1 - X) * mk B = mk A`. -/
theorem averagedReducedIdealSeries_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) (c : R)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    ((1 - PowerSeries.X : PowerSeries ℂ) *
      PowerSeries.mk (averagedLocalIdealCount R n c rep)) =
      PowerSeries.mk (averagedLocalReducedIdealCoeff R n c rep) := by
  have h1 : (1 - PowerSeries.X : PowerSeries ℂ) = 1 - PowerSeries.C 1 * PowerSeries.X := by
    simp
  rw [h1, powerSeries_one_sub_C_mul_X_mul_mk]
  ext k
  cases k with
  | zero =>
    simp [averagedLocalIdealCount, averagedLocalReducedIdealCoeff, localReducedIdealCoeff]
  | succ k =>
    simp only [PowerSeries.coeff_mk, one_mul]
    unfold averagedLocalReducedIdealCoeff averagedLocalIdealCount
    let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ (k + 1)) := Fintype.ofFinite _
    let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := Fintype.ofFinite _
    rw [tsum_fintype, tsum_fintype, tsum_fintype]
    simp only [localReducedIdealCoeff, Int.cast_sub, Int.cast_natCast, Finset.sum_sub_distrib,
      mul_sub]
    congr 1
    let factorHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ k) :
      (IsLocalRing.maximalIdeal R) ^ (k + 1) ≤ (IsLocalRing.maximalIdeal R) ^ k)
    have hcongr :
        (∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ (k + 1)),
          (localIdealCount R n (fun i => rep (k + 1) (α i)) c k : ℂ)) =
        (∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ (k + 1)),
          (localIdealCount R n (fun i => rep k (factorHom (α i))) c k : ℂ)) := by
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      refine localIdealCount_congr_mod n le_rfl (fun i => ?_) rfl
      rw [hrep k (factorHom (α i))]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (α i)
      have h1' : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (k + 1))
          (rep (k + 1) (α i)) = Ideal.Quotient.mk _ r := by rw [hrep, hr]
      have hmem : rep (k + 1) (α i) - r ∈ (IsLocalRing.maximalIdeal R) ^ (k + 1) :=
        Ideal.Quotient.eq.mp h1'
      have hmem_k : rep (k + 1) (α i) - r ∈ (IsLocalRing.maximalIdeal R) ^ k :=
        Ideal.pow_le_pow_right (Nat.le_succ k) hmem
      have hfac_eq : factorHom (α i) = Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) r := by
        rw [← hr]; rfl
      rw [hfac_eq]
      exact Ideal.Quotient.eq.mpr hmem_k
    rw [hcongr]
    have hpull := sum_pullback_quot_maxIdeal_pow (R := R) (n - 1) (Nat.le_succ k)
      (fun β => (localIdealCount R n (fun i => rep k (β i)) c k : ℂ))
    dsimp only at hpull
    rw [hpull, show k + 1 - k = 1 from by omega, mul_one]
    have hq_ne : (residueCard R : ℂ) ≠ 0 := by
      exact_mod_cast (residueCard_pos R).ne'
    have hexp : (n - 1) * (k + 1) = (n - 1) * k + (n - 1) := by ring
    rw [hexp, pow_add]
    field_simp [pow_ne_zero _ hq_ne]

/-- Formal power-series monic-shift reduction `(1 - X ^ n) * mk B = ∑_{m = 0}^e mk (W_{n - 1}(·, m))`. -/
theorem averagedIdealSeries_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrep : ∀ (k : ℕ) (x : R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (rep k x) = x) :
    ((1 - PowerSeries.X ^ n : PowerSeries ℂ) *
      PowerSeries.mk (averagedLocalIdealCount R n c rep)) =
      ∑ m ∈ Finset.range (multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c}) + 1),
        PowerSeries.mk (fun k => weightedPolyIdealSum R (n - 1) k m) := by
  let q := residueCard R
  let e := multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})
  have hq_ne : (q : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos R).ne'
  ext k
  rw [sub_mul, one_mul, map_sub, map_sum, PowerSeries.coeff_mk]
  simp only [PowerSeries.coeff_mk]
  have hshift_coeff :
      (PowerSeries.coeff k ((PowerSeries.X : PowerSeries ℂ) ^ n *
        PowerSeries.mk (averagedLocalIdealCount R n c rep))) =
      if n ≤ k then averagedLocalIdealCount R n c rep (k - n) else 0 := by
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs <;> simp
  -- Prove `B_k - (if n ≤ k then B_{k - n} else 0) = ∑ m ∈ range (e + 1), W_{n - 1}(k, m)`
  rw [hshift_coeff]
  unfold averagedLocalIdealCount
  let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := Fintype.ofFinite _
  rw [tsum_fintype]
  -- Rewrite each `localIdealCount` via `localIdealCount_eq_polyIdeal_card` + `polyIdealCard_monic_split`
  have hterm_split : ∀ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      (localIdealCount R n (fun i => rep k (α i)) c k : ℂ) =
        (Nat.card {J : Ideal R[X] //
          steinbergCharPoly n (fun i => rep k (α i)) c ∈ J ∧
            Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1} : ℂ) +
        if n ≤ k then
          (localIdealCount R n (fun i => rep k (α i)) c (k - n) : ℂ)
        else 0 := by
    intro α
    let P := steinbergCharPoly n (fun i => rep k (α i)) c
    have hP_mon : P.Monic := steinbergCharPoly_monic (by omega) _ _
    have hP_deg : P.natDegree = n := steinbergCharPoly_natDegree (by omega) _ _
    rw [localIdealCount_eq_polyIdeal_card]
    have hsp := polyIdealCard_monic_split hP_mon (by rw [hP_deg]; omega) k
    change (Nat.card {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = q ^ k} : ℂ) = _
    rw [hsp, hP_deg, Nat.cast_add]
    congr 1
    split_ifs with hnk
    · rw [localIdealCount_eq_polyIdeal_card]
    · simp
  simp_rw [hterm_split, Finset.sum_add_distrib, mul_add]
  -- First cancel the `if n ≤ k` shifted term!
  have hshift_match :
      (((q : ℂ) ^ ((n - 1) * k))⁻¹ *
        ∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
          if n ≤ k then (localIdealCount R n (fun i => rep k (α i)) c (k - n) : ℂ) else 0) =
      if n ≤ k then
        (((q : ℂ) ^ ((n - 1) * (k - n)))⁻¹ *
          ∑' β : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ (k - n)),
            (localIdealCount R n (fun i => rep (k - n) (β i)) c (k - n) : ℂ))
      else 0 := by
    split_ifs with hnk
    · let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ (k - n)) := Fintype.ofFinite _
      rw [tsum_fintype]
      let factorHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.sub_le k n) :
        (IsLocalRing.maximalIdeal R) ^ k ≤ (IsLocalRing.maximalIdeal R) ^ (k - n))
      have hcongr :
          (∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
            (localIdealCount R n (fun i => rep k (α i)) c (k - n) : ℂ)) =
          (∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
            (localIdealCount R n (fun i => rep (k - n) (factorHom (α i))) c (k - n) : ℂ)) := by
        refine Finset.sum_congr rfl fun α _ => ?_
        congr 1
        refine localIdealCount_congr_mod n le_rfl (fun i => ?_) rfl
        rw [hrep (k - n) (factorHom (α i))]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (α i)
        have h1' : Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k)
            (rep k (α i)) = Ideal.Quotient.mk _ r := by rw [hrep, hr]
        have hmem := Ideal.Quotient.eq.mp h1'
        have hmem_kn := Ideal.pow_le_pow_right (Nat.sub_le k n) hmem
        have hfac_eq : factorHom (α i) =
            Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ (k - n)) r := by
          rw [← hr]; rfl
        rw [hfac_eq]
        exact Ideal.Quotient.eq.mpr hmem_kn
      rw [hcongr]
      have hpull := sum_pullback_quot_maxIdeal_pow (R := R) (n - 1) (Nat.sub_le k n)
        (fun β => (localIdealCount R n (fun i => rep (k - n) (β i)) c (k - n) : ℂ))
      dsimp only at hpull
      rw [hpull, show k - (k - n) = n from by omega]
      have hexp : (n - 1) * k = (n - 1) * (k - n) + (n - 1) * n := by
        rw [← mul_add, Nat.sub_add_cancel hnk]
      dsimp only [q]
      rw [hexp, pow_add, mul_inv, mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hq_ne)]
    · simp only [Finset.sum_const_zero, mul_zero]
  rw [hshift_match, add_sub_cancel_right]
  -- Swap the double finite sum over `α` and `J : {J // card = q ^ k ∧ monicDeg J ≤ n - 1}`
  have : Finite {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1} :=
    finite_polyIdeals_of_card_monicDeg k (n - 1)
  let _ : Fintype {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1} :=
    Fintype.ofFinite _
  have hswap :
      (∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
        (Nat.card {J : Ideal R[X] //
          steinbergCharPoly n (fun i => rep k (α i)) c ∈ J ∧
            Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1} : ℂ)) =
      ∑ J : {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1},
        (Nat.card {α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) //
          steinbergCharPoly n (fun i => rep k (α i)) c ∈ J.1} : ℂ) := by
    have hL : ∀ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
        (Nat.card {J : Ideal R[X] //
          steinbergCharPoly n (fun i => rep k (α i)) c ∈ J ∧
            Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1} : ℂ) =
        ∑ J : {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1},
          if steinbergCharPoly n (fun i => rep k (α i)) c ∈ J.1 then (1 : ℂ) else 0 := by
      intro α
      rw [Finset.sum_boole]
      congr 1
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun J => ⟨⟨J.1, ⟨J.2.2.1, J.2.2.2⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2.1⟩⟩
          invFun := fun J => ⟨J.1.1, ⟨(Finset.mem_filter.mp J.2).2, J.1.2.1, J.1.2.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hR : ∀ J : {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1},
        (Nat.card {α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) //
          steinbergCharPoly n (fun i => rep k (α i)) c ∈ J.1} : ℂ) =
        ∑ α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
          if steinbergCharPoly n (fun i => rep k (α i)) c ∈ J.1 then (1 : ℂ) else 0 := by
      intro J
      rw [Finset.sum_boole]
      congr 1
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      exact Nat.card_congr
        { toFun := fun α => ⟨α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, α.2⟩⟩
          invFun := fun α => ⟨α.1, (Finset.mem_filter.mp α.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    simp_rw [hL, hR]
    exact Finset.sum_comm
  rw [hswap, Finset.mul_sum]
  -- Evaluate each `J`-fiber via `steinbergFiberCard_of_monicDeg_le` and partition by `m = constVal J ≤ e`
  have hJ_val : ∀ J : {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1},
      (((q : ℂ) ^ ((n - 1) * k))⁻¹ *
        (Nat.card {α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) //
          steinbergCharPoly n (fun i => rep k (α i)) c ∈ J.1} : ℂ)) =
      if constVal J.1 ≤ e then (q : ℂ) ^ ((constVal J.1 : ℤ) - (k : ℤ)) else 0 := by
    intro J
    rw [steinbergFiberCard_of_monicDeg_le hn hc k (rep k) (hrep k) J.2.1 J.2.2]
    split_ifs with hle_e
    · rw [Nat.cast_pow]
      have hcv_le : constVal J.1 ≤ k := (evalZeroIdeal_eq_maxIdeal_pow J.2.1).2
      have hk_le : k ≤ (n - 1) * k := by
        have hn1 : 1 ≤ n - 1 := by omega
        have hmul := Nat.mul_le_mul_right k hn1
        omega
      change (((residueCard R : ℂ) ^ ((n - 1) * k))⁻¹ *
        ((residueCard R : ℂ) ^ ((n - 1) * k + constVal J.1 - k))) =
        (residueCard R : ℂ) ^ ((constVal J.1 : ℤ) - (k : ℤ))
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq_ne]
      congr 1
      omega
    · rw [Nat.cast_zero, mul_zero]
  rw [Finset.sum_congr rfl fun J _ => hJ_val J]
  -- Group the sum over `constVal J.1 ∈ Finset.range (e + 1)`
  symm
  refine (Finset.sum_congr rfl (g := fun m =>
    ∑ J ∈ (Finset.univ : Finset {J : Ideal R[X] //
        Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1}).filter (fun J => constVal J.1 = m),
      if constVal J.1 ≤ e then (q : ℂ) ^ ((constVal J.1 : ℤ) - (k : ℤ)) else 0)
    fun m hm => ?_).trans ?_
  · unfold weightedPolyIdealSum
    have hcard_m :
        (Nat.card {J : Ideal R[X] //
          Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1 ∧ constVal J = m} : ℂ) =
        ((Finset.univ : Finset {J : Ideal R[X] //
          Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1}).filter
            (fun J => constVal J.1 = m)).card := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      congr 1
      exact Nat.card_congr
        { toFun := fun J => ⟨⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, J.2.2.2⟩⟩
          invFun := fun J => ⟨J.1.1, ⟨J.1.2.1, J.1.2.2, (Finset.mem_filter.mp J.2).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_m, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [Finset.mem_filter] at hJ
    rw [Finset.mem_range] at hm
    have hme : m ≤ e := by omega
    simp only [hJ.2, hme, ↓reduceIte]
    rfl
  · rw [← Finset.sum_biUnion]
    · have hfilter :
          ((Finset.range (e + 1)).biUnion fun m =>
            Finset.univ.filter fun J : {J : Ideal R[X] //
              Nat.card (R[X] ⧸ J) = q ^ k ∧ monicDeg J ≤ n - 1} => constVal J.1 = m) =
          Finset.univ.filter (fun J => constVal J.1 ≤ e) := by
        ext J
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun ⟨m, hm1, hm2⟩ => by omega, fun h => ⟨constVal J.1, by omega, rfl⟩⟩
      rw [hfilter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> rfl
    · intro m₁ _ m₂ _ hne
      exact Finset.disjoint_left.mpr fun J h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

end TruthMines.Results.HigherRankBeyondEndoscopy
