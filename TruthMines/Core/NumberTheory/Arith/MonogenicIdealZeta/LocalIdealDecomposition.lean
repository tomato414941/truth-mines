-- SPDX-License-Identifier: MIT
module

public import TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta.LocalPolynomialIdeals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finite-colength monogenic ideal counts: polynomial quotient comparison, colon decomposition, characteristic-coefficient fibers, and finite residue-class averages. -/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

open Polynomial
open TruthMines.Core.NumberTheory.Arith.Local
open scoped BigOperators Classical Polynomial

/-! ### 1. Identification of `MonogenicOrder` with `R[X] ⧸ (P_{a,c})` & Uniformizer Scaling -/

/-- Canonical ring isomorphism `AdjoinRoot P ≃+* (R[X] ⧸ Ideal.span {P})`. -/
def adjoinRootEquivPolyQuot {R : Type*} [CommRing R] (P : R[X]) :
    AdjoinRoot P ≃+* (R[X] ⧸ Ideal.span {P}) := by
  let mkQ : R[X] →+* (R[X] ⧸ Ideal.span {P}) := Ideal.Quotient.mk (Ideal.span {P})
  have hroot : Polynomial.eval₂ (mkQ.comp Polynomial.C) (mkQ X) P = 0 := by
    rw [← Polynomial.hom_eval₂, Polynomial.eval₂_C_X]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  let fwd : AdjoinRoot P →+* (R[X] ⧸ Ideal.span {P}) :=
    AdjoinRoot.lift (mkQ.comp Polynomial.C) (mkQ X) hroot
  have hker : Ideal.span {P} ≤ RingHom.ker (AdjoinRoot.mk P) := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    exact AdjoinRoot.mk_self
  let bwd : (R[X] ⧸ Ideal.span {P}) →+* AdjoinRoot P :=
    Ideal.Quotient.lift (Ideal.span {P}) (AdjoinRoot.mk P) hker
  have hleft : bwd.comp fwd = RingHom.id (AdjoinRoot P) := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      change bwd (fwd (AdjoinRoot.of P r)) = AdjoinRoot.of P r
      rw [AdjoinRoot.lift_of]
      rfl
    · change bwd (fwd (AdjoinRoot.root P)) = AdjoinRoot.root P
      rw [AdjoinRoot.lift_root]
      rfl
  have hright : fwd.comp bwd = RingHom.id (R[X] ⧸ Ideal.span {P}) := by
    apply Ideal.Quotient.ringHom_ext
    apply Polynomial.ringHom_ext
    · intro r
      change fwd (AdjoinRoot.of P r) = mkQ (C r)
      rw [AdjoinRoot.lift_of]
      rfl
    · change fwd (AdjoinRoot.root P) = mkQ X
      exact AdjoinRoot.lift_root (h := hroot)
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := fun x => DFunLike.congr_fun hleft x
      right_inv := fun x => DFunLike.congr_fun hright x
      map_mul' := fwd.map_mul'
      map_add' := fwd.map_add' }

/-- Exact rewriting of `localIdealCount R n a c k` as the number of ideals `J ◁ R[X]` containing
`steinbergCharPoly n a c` of quotient cardinality `q ^ k`. -/
theorem localIdealCount_eq_polyIdeal_card {R : Type*} [CommRing R] [IsLocalRing R]
    (n : ℕ) (a : Fin (n - 1) → R) (c : R) (k : ℕ) :
    localIdealCount R n a c k =
      Nat.card {J : Ideal R[X] //
        steinbergCharPoly n a c ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} := by
  unfold localIdealCount MonogenicOrder
  let P := steinbergCharPoly n a c
  have h1 := Nat.card_congr
    (idealCardSubtypeEquivOfRingEquiv (adjoinRootEquivPolyQuot P) ((residueCard R) ^ k))
  rw [h1]
  have h2 := Nat.card_congr
    (idealAboveCardEquivQuotIdeal (Ideal.span {P}) ((residueCard R) ^ k)).symm
  rw [h2]
  refine Nat.card_congr
    { toFun := fun J => ⟨J.1, ⟨J.2.1 (Ideal.subset_span rfl), J.2.2⟩⟩
      invFun := fun J => ⟨J.1, ⟨by rw [Ideal.span_singleton_le_iff_mem]; exact J.2.1, J.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The scaled ideal `C ϖ · J' = {C ϖ * h | h ∈ J'}` inside `R[X]`. -/
def scaleUniformizer {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) : Ideal R[X] where
  carrier := {g : R[X] | ∃ h ∈ J', g = C ϖ * h}
  add_mem' {a b} ha hb := by
    rcases ha with ⟨h₁, hh₁, rfl⟩
    rcases hb with ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ + h₂, J'.add_mem hh₁ hh₂, (mul_add (C ϖ) h₁ h₂).symm⟩
  zero_mem' := ⟨0, J'.zero_mem, (mul_zero (C ϖ)).symm⟩
  smul_mem' p {g} hg := by
    rcases hg with ⟨h, hh, rfl⟩
    refine ⟨p * h, J'.mul_mem_left p hh, ?_⟩
    change p * (C ϖ * h) = C ϖ * (p * h)
    ring

@[simp]
theorem mem_scaleUniformizer_iff {R : Type*} [CommRing R] {ϖ : R} {J' : Ideal R[X]} {g : R[X]} :
    g ∈ scaleUniformizer ϖ J' ↔ ∃ h ∈ J', g = C ϖ * h :=
  Iff.rfl

theorem scaleUniformizer_le_self {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) :
    scaleUniformizer ϖ J' ≤ J' := by
  rintro _ ⟨h, hh, rfl⟩
  exact J'.mul_mem_left (C ϖ) hh

theorem scaleUniformizer_le_span {R : Type*} [CommRing R] (ϖ : R) (J' : Ideal R[X]) :
    scaleUniformizer ϖ J' ≤ Ideal.span {C ϖ} := by
  rintro _ ⟨h, _, rfl⟩
  exact Ideal.mem_span_singleton.mpr ⟨h, rfl⟩

/-! ### 2. Piece 1 (`monicDeg J = P.natDegree`): Exact `: ϖ` Colon Bijection -/

/-- If `J ◁ R[X]` contains a monic polynomial `P` of degree `n`, has `|R[X] ⧸ J| = q ^ k`, and
satisfies `monicDeg J = n`, then `n ≤ k`, `|R[X] ⧸ (J : ϖ)| = q ^ (k - n)`, and
`J = (P) ⊔ C ϖ · (J : ϖ)`. -/
theorem eq_span_sup_scale_colon_of_monicDeg_eq {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {P : R[X]} (hP : P.Monic) {J : Ideal R[X]} {k : ℕ}
    (hPJ : P ∈ J) (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k)
    (hdeg : monicDeg J = P.natDegree) :
    P.natDegree ≤ k ∧
      Nat.card (R[X] ⧸ colonUniformizer ϖ J) = (residueCard R) ^ (k - P.natDegree) ∧
      J = Ideal.span {P} ⊔ scaleUniformizer ϖ (colonUniformizer ϖ J) := by
  let n := P.natDegree
  have hq1 : 1 < residueCard R := residueCard_one_lt R
  have hq_pos : 0 < residueCard R := residueCard_pos R
  have hfin : Finite (R[X] ⧸ J) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (pow_pos hq_pos k).ne')
  have hcolon_eq := card_quot_eq_pow_monicDeg_mul_colon hϖ hfin
  rw [hcard, hdeg] at hcolon_eq
  have hcolon_pos : 0 < Nat.card (R[X] ⧸ colonUniformizer ϖ J) := by
    by_contra h0
    have hz : Nat.card (R[X] ⧸ colonUniformizer ϖ J) = 0 := by omega
    rw [hz, mul_zero] at hcolon_eq
    exact (pow_pos hq_pos k).ne' hcolon_eq
  have hnk : n ≤ k := by
    by_contra hlt
    have hpow_lt : (residueCard R) ^ k < (residueCard R) ^ P.natDegree :=
      Nat.pow_lt_pow_right hq1 (by dsimp only [n] at hlt; omega)
    have hle_mul : (residueCard R) ^ P.natDegree ≤
        (residueCard R) ^ P.natDegree * Nat.card (R[X] ⧸ colonUniformizer ϖ J) :=
      Nat.le_mul_of_pos_right _ hcolon_pos
    omega
  have hcolon_card : Nat.card (R[X] ⧸ colonUniformizer ϖ J) = (residueCard R) ^ (k - n) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hq_pos n)
    rw [← hcolon_eq, ← pow_add, Nat.add_sub_of_le hnk]
  refine ⟨hnk, hcolon_card, le_antisymm ?_ ?_⟩
  · -- First show `resIdeal J = Ideal.span {resPolyHom R P}`
    obtain ⟨_, gbar, hgbar_mon, hgbar_deg, hgbar_span⟩ := exists_monic_resIdeal_gen hfin
    have hP_res_mon : (resPolyHom R P).Monic := hP.map (IsLocalRing.residue R)
    have hP_res_deg : (resPolyHom R P).natDegree = n := hP.natDegree_map (IsLocalRing.residue R)
    have hP_res_mem : resPolyHom R P ∈ Ideal.span {gbar} := by
      rw [← hgbar_span]; exact Ideal.mem_map_of_mem (resPolyHom R) hPJ
    rw [Ideal.mem_span_singleton] at hP_res_mem
    rcases hP_res_mem with ⟨qbar, hqbar⟩
    have hqbar_ne : qbar ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hqbar; exact hP_res_mon.ne_zero hqbar
    have hdeg_sum : (resPolyHom R P).natDegree = gbar.natDegree + qbar.natDegree := by
      rw [hqbar, Polynomial.natDegree_mul hgbar_mon.ne_zero hqbar_ne]
    have hqbar_deg0 : qbar.natDegree = 0 := by
      rw [hP_res_deg, hgbar_deg, hdeg] at hdeg_sum
      omega
    have hqbar_mon : qbar.Monic := by
      rw [Polynomial.Monic.def]
      have hlc := congrArg Polynomial.leadingCoeff hqbar
      rw [hP_res_mon.leadingCoeff, Polynomial.leadingCoeff_mul, hgbar_mon.leadingCoeff,
        one_mul] at hlc
      exact hlc.symm
    have hqbar1 : qbar = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqbar_mon hqbar_deg0
    rw [hqbar1, mul_one] at hqbar
    have hres_eq : resIdeal J = Ideal.span {resPolyHom R P} := by
      rw [hgbar_span, hqbar]
    -- Now divide any `f ∈ J` by monic `P`
    intro f hfJ
    have hdiv := Polynomial.modByMonic_add_div f P
    have hrem_J : f %ₘ P ∈ J := by
      have heq_rem : f %ₘ P = f - P * (f /ₘ P) := by linear_combination hdiv
      rw [heq_rem]
      exact J.sub_mem hfJ (J.mul_mem_right _ hPJ)
    have hrem_res0 : resPolyHom R (f %ₘ P) = 0 := by
      by_contra hne0
      have hmem_res : resPolyHom R (f %ₘ P) ∈ Ideal.span {resPolyHom R P} := by
        rw [← hres_eq]; exact Ideal.mem_map_of_mem (resPolyHom R) hrem_J
      rw [Ideal.mem_span_singleton] at hmem_res
      have hdeg_le := Polynomial.natDegree_le_of_dvd hmem_res hne0
      have hrem_ne : f %ₘ P ≠ 0 := fun h0 => hne0 (by rw [h0, map_zero])
      have hlt_deg := Polynomial.degree_modByMonic_lt f hP
      rw [Polynomial.degree_eq_natDegree hrem_ne, Polynomial.degree_eq_natDegree hP.ne_zero] at hlt_deg
      have hnat_lt : (f %ₘ P).natDegree < n := Nat.cast_lt.mp hlt_deg
      have hmap_le : (resPolyHom R (f %ₘ P)).natDegree ≤ (f %ₘ P).natDegree := by
        unfold resPolyHom
        rw [Polynomial.coe_mapRingHom]
        exact Polynomial.natDegree_map_le
      omega
    have hrem_ker : f %ₘ P ∈ Ideal.span {C ϖ} := by
      rw [← ker_resPolyHom_eq_span_C hϖ]; exact hrem_res0
    rw [Ideal.mem_span_singleton] at hrem_ker
    rcases hrem_ker with ⟨h, hh⟩
    have hh_colon : h ∈ colonUniformizer ϖ J := by
      rw [mem_colonUniformizer_iff, ← hh]
      exact hrem_J
    have hrem_scale : f %ₘ P ∈ scaleUniformizer ϖ (colonUniformizer ϖ J) :=
      ⟨h, hh_colon, hh⟩
    have hquot_span : P * (f /ₘ P) ∈ Ideal.span {P} :=
      Ideal.mem_span_singleton.mpr ⟨f /ₘ P, rfl⟩
    rw [← hdiv, add_comm]
    exact Submodule.add_mem_sup hquot_span hrem_scale
  · refine sup_le ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem]; exact hPJ
    · rintro _ ⟨h, hh, rfl⟩
      exact hh

/-- Converse of `eq_span_sup_scale_colon_of_monicDeg_eq`: for any `J' ◁ R[X]` containing monic `P`
with `|R[X] ⧸ J'| = q ^ m`, `J = (P) ⊔ C ϖ · J'` satisfies `(J : ϖ) = J'`,
`|R[X] ⧸ J| = q ^ (m + P.natDegree)`, and `monicDeg J = P.natDegree`. -/
theorem span_sup_scale_properties {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {ϖ : R} (hϖ : Irreducible ϖ) {P : R[X]} (hP : P.Monic) {J' : Ideal R[X]} {m : ℕ}
    (hPJ' : P ∈ J') (hcard' : Nat.card (R[X] ⧸ J') = (residueCard R) ^ m) :
    let J := Ideal.span {P} ⊔ scaleUniformizer ϖ J'
    P ∈ J ∧
      colonUniformizer ϖ J = J' ∧
      Nat.card (R[X] ⧸ J) = (residueCard R) ^ (m + P.natDegree) ∧
      monicDeg J = P.natDegree := by
  let J := Ideal.span {P} ⊔ scaleUniformizer ϖ J'
  have hPJ : P ∈ J := Submodule.mem_sup_left (Ideal.subset_span rfl)
  have hcolon : colonUniformizer ϖ J = J' := by
    apply le_antisymm
    · intro f hf
      rw [mem_colonUniformizer_iff] at hf
      change C ϖ * f ∈ Ideal.span {P} ⊔ scaleUniformizer ϖ J' at hf
      rw [Submodule.mem_sup] at hf
      rcases hf with ⟨p_part, hp, s_part, hs, hsum⟩
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨Q, rfl⟩
      rcases hs with ⟨h, hhJ', rfl⟩
      -- Apply `resPolyHom R` to `(P * Q) + C ϖ * h = C ϖ * f`
      have hres0 : resPolyHom R (P * Q + C ϖ * h) = resPolyHom R (C ϖ * f) :=
        congrArg (resPolyHom R) hsum
      have hCϖ0 : resPolyHom R (C ϖ) = 0 := by
        rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]
        exact Ideal.subset_span rfl
      rw [map_add, map_mul, map_mul, map_mul, hCϖ0, zero_mul, zero_mul, add_zero] at hres0
      have hP_res_ne : resPolyHom R P ≠ 0 := (hP.map (IsLocalRing.residue R)).ne_zero
      have hQ_res0 : resPolyHom R Q = 0 :=
        (mul_eq_zero.mp hres0).resolve_left hP_res_ne
      have hQ_span : Q ∈ Ideal.span {C ϖ} := by
        rw [← ker_resPolyHom_eq_span_C hϖ]; exact hQ_res0
      rw [Ideal.mem_span_singleton] at hQ_span
      rcases hQ_span with ⟨Q', rfl⟩
      have hC_ne : (C ϖ : R[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hϖ.ne_zero
      have hf_eq : f = P * Q' + h := by
        apply mul_left_cancel₀ hC_ne
        calc
          C ϖ * f = P * (C ϖ * Q') + C ϖ * h := hsum.symm
          _ = C ϖ * (P * Q' + h) := by ring
      rw [hf_eq]
      exact J'.add_mem (J'.mul_mem_right Q' hPJ') hhJ'
    · intro h hhJ'
      rw [mem_colonUniformizer_iff]
      exact Submodule.mem_sup_right ⟨h, hhJ', rfl⟩
  -- Compute `J ⊔ Ideal.span {C ϖ} = Ideal.span {P} ⊔ Ideal.span {C ϖ}` and `resIdeal J`
  have hsup_eq : J ⊔ Ideal.span {C ϖ} = Ideal.span {P} ⊔ Ideal.span {C ϖ} := by
    dsimp only [J]
    rw [sup_assoc, sup_eq_right.mpr (scaleUniformizer_le_span ϖ J')]
  have hres_J : resIdeal J = Ideal.span {resPolyHom R P} := by
    apply le_antisymm
    · unfold resIdeal
      rw [Ideal.map_le_iff_le_comap]
      refine sup_le ?_ ?_
      · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        exact Ideal.subset_span rfl
      · rintro _ ⟨h, _, rfl⟩
        rw [Ideal.mem_comap, map_mul]
        have h0 : resPolyHom R (C ϖ) = 0 := by
          rw [← RingHom.mem_ker, ker_resPolyHom_eq_span_C hϖ]
          exact Ideal.subset_span rfl
        rw [h0, zero_mul]
        exact Submodule.zero_mem _
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.mem_map_of_mem (resPolyHom R) hPJ
  -- Compute `Nat.card (R[X] ⧸ J)` via Lagrange on `W = Ideal.map (mk J) (J ⊔ Ideal.span {C ϖ})`
  let M := R[X] ⧸ J
  let W : Ideal M := Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {C ϖ})
  have hle : J ≤ J ⊔ Ideal.span {C ϖ} := le_sup_left
  have hP_res_mon : (resPolyHom R P).Monic := hP.map (IsLocalRing.residue R)
  have hP_res_deg : (resPolyHom R P).natDegree = P.natDegree :=
    hP.natDegree_map (IsLocalRing.residue R)
  have hMW_card : Nat.card (M ⧸ W) = (residueCard R) ^ P.natDegree := by
    have heq1 := DoubleQuot.quotQuotEquivQuotOfLE hle
    have heq2 := quotSupUniformizerEquivResQuot hϖ J
    have hcard_res :
        Nat.card ((IsLocalRing.ResidueField R)[X] ⧸ resIdeal J) =
          (residueCard R) ^ P.natDegree := by
      rw [hres_J, card_quot_monic_span hP_res_mon, hP_res_deg]
      rfl
    exact (Nat.card_congr (heq1.trans heq2).toEquiv).trans hcard_res
  have hW_card : Nat.card W = (residueCard R) ^ m := by
    rw [Nat.card_congr (colonUniformizerQuotEquivImage ϖ J).symm, hcolon, hcard']
  have hM_card : Nat.card (R[X] ⧸ J) = (residueCard R) ^ (m + P.natDegree) := by
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup W.toAddSubgroup
    have hq_eq : Nat.card (M ⧸ W.toAddSubgroup) = Nat.card (M ⧸ W) := rfl
    have hw_eq : Nat.card W.toAddSubgroup = Nat.card W := rfl
    rw [hlag, hq_eq, hw_eq, hMW_card, hW_card, ← pow_add, add_comm]
  have hfin_J : Finite (R[X] ⧸ J) :=
    Nat.finite_of_card_ne_zero (by
      rw [hM_card]; exact (pow_pos (residueCard_pos R) _).ne')
  have hdeg_J : monicDeg J = P.natDegree := by
    have h1 := card_resQuot_eq_pow_monicDeg hfin_J
    rw [hres_J, card_quot_monic_span hP_res_mon, hP_res_deg] at h1
    exact Nat.pow_right_injective (residueCard_one_lt R) h1.symm
  exact ⟨hPJ, hcolon, hM_card, hdeg_J⟩

/-- Exact cardinality split of `{J ◁ R[X] : P ∈ J ∧ |R[X] ⧸ J| = q ^ k}` into
`monicDeg J ≤ P.natDegree - 1` and `monicDeg J = P.natDegree` (bijective with `k - P.natDegree`). -/
theorem polyIdealCard_monic_split {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {P : R[X]} (hP : P.Monic) (hn1 : 1 ≤ P.natDegree) (k : ℕ) :
    Nat.card {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} =
      Nat.card {J : Ideal R[X] //
          P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ P.natDegree - 1} +
        if P.natDegree ≤ k then
          Nat.card {J' : Ideal R[X] //
            P ∈ J' ∧ Nat.card (R[X] ⧸ J') = (residueCard R) ^ (k - P.natDegree)}
        else 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let n := P.natDegree
  have hfin_all : ∀ m : ℕ,
      Finite {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ m} := by
    intro m
    have := finite_polyIdeals_of_card_monicDeg (R := R) m n
    let embM : {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ m} →
        {J : Ideal R[X] // Nat.card (R[X] ⧸ J) = (residueCard R) ^ m ∧ monicDeg J ≤ n} :=
      fun J =>
        ⟨J.1, ⟨J.2.2, by
          have hfinJ : Finite (R[X] ⧸ J.1) :=
            Nat.finite_of_card_ne_zero (by rw [J.2.2]; exact (pow_pos (residueCard_pos R) m).ne')
          exact monicDeg_le_of_monic_mem hfinJ J.2.1 hP⟩⟩
    refine Finite.of_injective embM ?_
    intro x y h
    have h1 := congrArg Subtype.val h
    exact Subtype.ext h1
  have := hfin_all k
  -- Partition `{J // P ∈ J ∧ card = q ^ k}` by `monicDeg J ≤ n - 1` vs `monicDeg J = n`
  let S_le := {J : Ideal R[X] //
    P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J ≤ n - 1}
  let S_eq := {J : Ideal R[X] //
    P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k ∧ monicDeg J = n}
  have hequiv_sum :
      {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} ≃ (S_le ⊕ S_eq) :=
    { toFun := fun J =>
        if hle : monicDeg J.1 ≤ n - 1 then
          Sum.inl ⟨J.1, ⟨J.2.1, J.2.2, hle⟩⟩
        else
          Sum.inr ⟨J.1, ⟨J.2.1, J.2.2, by
            have hfinJ : Finite (R[X] ⧸ J.1) :=
              Nat.finite_of_card_ne_zero (by rw [J.2.2]; exact (pow_pos (residueCard_pos R) k).ne')
            have h1 := monicDeg_le_of_monic_mem hfinJ J.2.1 hP
            omega⟩⟩
      invFun := fun s =>
        match s with
        | Sum.inl J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
        | Sum.inr J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
      left_inv := fun J => by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s => by
        rcases s with J | J
        · dsimp only
          split_ifs with h
          · rfl
          · exact (h J.2.2.2).elim
        · dsimp only
          have hnot : ¬ monicDeg J.1 ≤ n - 1 := by have := J.2.2.2; omega
          by_cases hle : monicDeg J.1 ≤ n - 1
          · exact (hnot hle).elim
          · simp [hle] }
  let embLe : S_le → {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} :=
    fun J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
  have : Finite S_le := Finite.of_injective embLe (by
    intro x y h; have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  let embEq : S_eq → {J : Ideal R[X] // P ∈ J ∧ Nat.card (R[X] ⧸ J) = (residueCard R) ^ k} :=
    fun J => ⟨J.1, ⟨J.2.1, J.2.2.1⟩⟩
  have : Finite S_eq := Finite.of_injective embEq (by
    intro x y h; have h1 := congrArg Subtype.val h; exact Subtype.ext h1)
  rw [Nat.card_congr hequiv_sum, Nat.card_sum]
  congr 1
  split_ifs with hnk
  · refine Nat.card_congr
      { toFun := fun J =>
          ⟨colonUniformizer ϖ J.1,
            ⟨le_colonUniformizer ϖ J.1 J.2.1,
              (eq_span_sup_scale_colon_of_monicDeg_eq hϖ hP J.2.1 J.2.2.1 J.2.2.2).2.1⟩⟩
        invFun := fun J' =>
          let hprops := span_sup_scale_properties hϖ hP J'.2.1 J'.2.2
          ⟨Ideal.span {P} ⊔ scaleUniformizer ϖ J'.1,
            ⟨hprops.1, by simpa [n, Nat.sub_add_cancel hnk] using hprops.2.2.1, hprops.2.2.2⟩⟩
        left_inv := fun J => by
          apply Subtype.ext
          exact (eq_span_sup_scale_colon_of_monicDeg_eq hϖ hP J.2.1 J.2.2.1 J.2.2.2).2.2.symm
        right_inv := fun J' => by
          apply Subtype.ext
          exact (span_sup_scale_properties hϖ hP J'.2.1 J'.2.2).2.1 }
  · have hEmpty : IsEmpty S_eq :=
      ⟨fun J => hnk (eq_span_sup_scale_colon_of_monicDeg_eq hϖ hP J.2.1 J.2.2.1 J.2.2.2).1⟩
    exact @Nat.card_of_isEmpty S_eq hEmpty

/-! ### 3. Piece 2 (`monicDeg J ≤ n - 1`): Monic Shift Elimination & Linear Fiber Count -/

/-- Exact count of parameter tuples `α ∈ (R ⧸ 𝔪_R ^ k)^{n - 1}` whose characteristic polynomial
`P_{rep k ∘ α, c}` lies in a fixed ideal `J ◁ R[X]` of quotient cardinality `q ^ k` and
`monicDeg J ≤ n - 1`. -/
theorem steinbergFiberCard_of_monicDeg_le {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {n : ℕ} (hn : 2 ≤ n) {c : R} (hc : c ≠ 0) (k : ℕ)
    (repk : (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R)
    (hrepk : ∀ x, Ideal.Quotient.mk ((IsLocalRing.maximalIdeal R) ^ k) (repk x) = x)
    {J : Ideal R[X]} (hcard : Nat.card (R[X] ⧸ J) = (residueCard R) ^ k)
    (hdeg : monicDeg J ≤ n - 1) :
    Nat.card {α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) //
        steinbergCharPoly n (fun i => repk (α i)) c ∈ J} =
      if constVal J ≤ multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c}) then
        (residueCard R) ^ ((n - 1) * k + constVal J - k)
      else 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  let q := residueCard R
  let Ik : Ideal R := (IsLocalRing.maximalIdeal R) ^ k
  let e := multiplicity (IsLocalRing.maximalIdeal R) (Ideal.span {c})
  have hIk_J : Ideal.map (algebraMap R R[X]) Ik ≤ J :=
    dvr_maxIdeal_pow_le_of_quotient_card (R := R) (S := R[X]) le_rfl hcard
  have hcoeff_Ik_mem : ∀ p : R[X], (∀ m : ℕ, p.coeff m ∈ Ik) → p ∈ J := by
    intro p hp
    rw [Polynomial.as_sum_support_C_mul_X_pow p]
    refine Submodule.sum_mem J fun m _ => ?_
    exact J.mul_mem_right (X ^ m) (hIk_J (Ideal.mem_map_of_mem (algebraMap R R[X]) (hp m)))
  -- Pick a monic polynomial `G ∈ J` of exact degree `n - 1`
  obtain ⟨g, hgJ, hg_mon, hg_deg⟩ := exists_monic_mem_of_monicDeg hcard
  let G : R[X] := X ^ (n - 1 - monicDeg J) * g
  have hG_mon : G.Monic := (Polynomial.monic_X_pow _).mul hg_mon
  have hG_deg : G.natDegree = n - 1 := by
    dsimp only [G]
    rw [(Polynomial.monic_X_pow _).natDegree_mul hg_mon,
      Polynomial.natDegree_X_pow, hg_deg, Nat.sub_add_cancel hdeg]
  have hG_J : G ∈ J := J.mul_mem_left _ hgJ
  -- Decompose `steinbergCharPoly n a c = X * Q_a + C ((-1)^n * c)`
  let Qpoly (a : Fin (n - 1) → R) : R[X] :=
    X ^ (n - 1) +
      ∑ i : Fin (n - 1), C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 2 - (i : ℕ))
  have hP_decomp : ∀ a : Fin (n - 1) → R,
      steinbergCharPoly n a c = X * Qpoly a + C ((-1 : R) ^ n * c) := by
    intro a
    unfold steinbergCharPoly
    dsimp only [Qpoly]
    rw [mul_add, Finset.mul_sum]
    have hXn : X * X ^ (n - 1) = (X ^ n : R[X]) := by
      rw [← pow_succ', show (n - 1) + 1 = n from by omega]
    rw [hXn]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) < n - 1 := i.isLt
    have hexp : (n - 2 - (i : ℕ)) + 1 = n - 1 - (i : ℕ) := by omega
    calc
      C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 1 - (i : ℕ))
        = C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * (X * X ^ (n - 2 - (i : ℕ))) := by
            rw [← pow_succ', hexp]
      _ = X * (C ((-1 : R) ^ ((i : ℕ) + 1) * a i) * X ^ (n - 2 - (i : ℕ))) := by ring
  -- Bijection `α ↔ w` shifting `Q_{repk ∘ α}` by `G`
  let Wpoly (w : Fin (n - 1) → (R ⧸ Ik)) : R[X] :=
    ∑ j : Fin (n - 1), C (repk (w j)) * X ^ (j : ℕ)
  let revIdx (j : Fin (n - 1)) : Fin (n - 1) := ⟨n - 2 - (j : ℕ), by have := j.isLt; omega⟩
  have hrev_inv : ∀ j : Fin (n - 1), revIdx (revIdx j) = j := by
    intro j; apply Fin.ext; dsimp only [revIdx]; have := j.isLt; omega
  let αToW : (Fin (n - 1) → (R ⧸ Ik)) ≃ (Fin (n - 1) → (R ⧸ Ik)) :=
    { toFun := fun α j =>
        Ideal.Quotient.mk Ik ((-1 : R) ^ ((n - 2 - (j : ℕ)) + 1)) * α (revIdx j) -
          Ideal.Quotient.mk Ik (G.coeff (j : ℕ))
      invFun := fun w i =>
        Ideal.Quotient.mk Ik ((-1 : R) ^ ((i : ℕ) + 1)) *
          (w (revIdx i) + Ideal.Quotient.mk Ik (G.coeff (n - 2 - (i : ℕ))))
      left_inv := fun α => by
        funext i
        dsimp only [revIdx]
        have hi := i.isLt
        have hsub_eq : n - 2 - (n - 2 - (i : ℕ)) = (i : ℕ) := by omega
        simp only [hsub_eq, sub_add_cancel]
        have hidx : (⟨(i : ℕ), by omega⟩ : Fin (n - 1)) = i := Fin.ext rfl
        rw [hidx, ← mul_assoc, ← map_mul]
        have hsign : (-1 : R) ^ ((i : ℕ) + 1) * (-1 : R) ^ ((i : ℕ) + 1) = 1 := by
          rw [← pow_add, show ((i : ℕ) + 1) + ((i : ℕ) + 1) = 2 * ((i : ℕ) + 1) from by omega,
            pow_mul, neg_one_sq, one_pow]
        rw [hsign, map_one, one_mul]
      right_inv := fun w => by
        funext j
        dsimp only [revIdx]
        have hj := j.isLt
        have hsub_eq : n - 2 - (n - 2 - (j : ℕ)) = (j : ℕ) := by omega
        have hidx : (⟨(j : ℕ), by omega⟩ : Fin (n - 1)) = j := Fin.ext rfl
        have hidx' : (⟨n - 2 - (n - 2 - (j : ℕ)), by omega⟩ : Fin (n - 1)) = j := by
          apply Fin.ext; exact hsub_eq
        rw [hidx', ← mul_assoc, ← map_mul]
        have hsign : (-1 : R) ^ ((n - 2 - (j : ℕ)) + 1) *
            (-1 : R) ^ ((n - 2 - (j : ℕ)) + 1) = 1 := by
          rw [← pow_add,
            show ((n - 2 - (j : ℕ)) + 1) + ((n - 2 - (j : ℕ)) + 1) =
              2 * ((n - 2 - (j : ℕ)) + 1) from by omega,
            pow_mul, neg_one_sq, one_pow]
        rw [hsign, map_one, one_mul, hsub_eq, add_sub_cancel_right] }
  have hQW_diff : ∀ α : Fin (n - 1) → (R ⧸ Ik),
      Qpoly (fun i => repk (α i)) - G - Wpoly (αToW α) ∈ J := by
    intro α
    apply hcoeff_Ik_mem
    intro m
    rw [Polynomial.coeff_sub, Polynomial.coeff_sub]
    dsimp only [Qpoly, Wpoly]
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm_lt : m < n - 1
    · have hne : m ≠ n - 1 := by omega
      simp only [hne, ↓reduceIte, zero_add]
      let j : Fin (n - 1) := ⟨m, hm_lt⟩
      rw [Finset.sum_eq_single (revIdx j), Finset.sum_eq_single j]
      · have h1 : m = n - 2 - (revIdx j : ℕ) := by dsimp only [revIdx, j]; omega
        have h2 : m = (j : ℕ) := rfl
        simp only [← h1, ← h2, ↓reduceIte]
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, hrepk, hrepk]
        have hαw : αToW α j =
            Ideal.Quotient.mk Ik ((-1 : R) ^ ((revIdx j : ℕ) + 1)) * α (revIdx j) -
              Ideal.Quotient.mk Ik (G.coeff m) := rfl
        rw [hαw, sub_self]
      · intro j' _ hj'
        have hnej : m ≠ (j' : ℕ) := fun h => hj' (Fin.ext h.symm)
        simp [hnej]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
      · intro i' _ hi'
        have hnei : m ≠ n - 2 - (i' : ℕ) := by
          intro h
          apply hi'
          apply Fin.ext
          dsimp only [revIdx, j]
          have := i'.isLt
          omega
        simp [hnei]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hsum1 : (∑ i : Fin (n - 1),
          if m = n - 2 - (i : ℕ) then (-1 : R) ^ ((i : ℕ) + 1) * repk (α i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : m ≠ n - 2 - (i : ℕ) := by have := i.isLt; omega
        simp [hne]
      have hsum2 : (∑ j : Fin (n - 1),
          if m = (j : ℕ) then repk (αToW α j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : m ≠ (j : ℕ) := by have := j.isLt; omega
        simp [hne]
      rw [hsum1, hsum2, add_zero, sub_zero]
      by_cases hmeq : m = n - 1
      · subst hmeq
        simp only [↓reduceIte]
        rw [← hG_deg, ← Polynomial.leadingCoeff, hG_mon.leadingCoeff, sub_self]
        exact Ik.zero_mem
      · simp only [hmeq, ↓reduceIte]
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
        exact Ik.zero_mem
  -- Additive group homomorphisms `Ψ, Φ : (Fin (n - 1) → (R ⧸ Ik)) →+ (R[X] ⧸ J)`
  have hrep_hom : ∀ x y : R ⧸ Ik,
      Ideal.Quotient.mk J (C (repk (x + y))) =
        Ideal.Quotient.mk J (C (repk x)) + Ideal.Quotient.mk J (C (repk y)) := by
    intro x y
    rw [← map_add, ← map_add, Ideal.Quotient.eq]
    apply hIk_J
    have hmem : repk (x + y) - (repk x + repk y) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hrepk, hrepk, hrepk, sub_self]
    simpa using Ideal.mem_map_of_mem (algebraMap R R[X]) hmem
  have hrep_zero : Ideal.Quotient.mk J (C (repk 0)) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    apply hIk_J
    have hmem : repk 0 ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hrepk]
    exact Ideal.mem_map_of_mem (algebraMap R R[X]) hmem
  let Ψ : (Fin (n - 1) → (R ⧸ Ik)) →+ (R[X] ⧸ J) :=
    { toFun := fun w => Ideal.Quotient.mk J (Wpoly w)
      map_zero' := by
        dsimp only [Wpoly]
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        change Ideal.Quotient.mk J (C (repk 0) * X ^ (j : ℕ)) = 0
        rw [map_mul, hrep_zero, zero_mul]
      map_add' := fun w₁ w₂ => by
        dsimp only [Wpoly]
        rw [map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        change Ideal.Quotient.mk J (C (repk (w₁ j + w₂ j)) * X ^ (j : ℕ)) =
          Ideal.Quotient.mk J (C (repk (w₁ j)) * X ^ (j : ℕ)) +
            Ideal.Quotient.mk J (C (repk (w₂ j)) * X ^ (j : ℕ))
        rw [map_mul, map_mul, map_mul, hrep_hom, add_mul] }
  have hΨ_surj : Function.Surjective Ψ := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let rem := f %ₘ G
    let w : Fin (n - 1) → (R ⧸ Ik) := fun j => Ideal.Quotient.mk Ik (rem.coeff (j : ℕ))
    refine ⟨w, ?_⟩
    change Ideal.Quotient.mk J (Wpoly w) = Ideal.Quotient.mk J f
    have hdiv := Polynomial.modByMonic_add_div f G
    have hf_eq : Ideal.Quotient.mk J f = Ideal.Quotient.mk J rem := by
      rw [Ideal.Quotient.eq]
      have hsub : f - rem = G * (f /ₘ G) := by dsimp only [rem]; linear_combination -hdiv
      rw [hsub]
      exact J.mul_mem_right _ hG_J
    rw [hf_eq, Ideal.Quotient.eq]
    apply hcoeff_Ik_mem
    intro m
    rw [Polynomial.coeff_sub]
    dsimp only [Wpoly, w]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hm_lt : m < n - 1
    · rw [Finset.sum_eq_single ⟨m, hm_lt⟩]
      · simp only [↓reduceIte]
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hrepk, sub_self]
      · intro j _ hj
        have hne : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
        simp [hne]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · have hsum0 : (∑ j : Fin (n - 1),
          if m = (j : ℕ) then repk (Ideal.Quotient.mk Ik (rem.coeff (j : ℕ))) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : m ≠ (j : ℕ) := by have := j.isLt; omega
        simp [hne]
      rw [hsum0, zero_sub, Ik.neg_mem_iff]
      by_cases hrem0 : rem = 0
      · simp [hrem0]
      · have hlt := Polynomial.degree_modByMonic_lt f hG_mon
        change rem.degree < G.degree at hlt
        rw [Polynomial.degree_eq_natDegree hrem0, Polynomial.degree_eq_natDegree hG_mon.ne_zero,
          hG_deg] at hlt
        have hnat_lt : rem.natDegree < n - 1 := Nat.cast_lt.mp hlt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        exact Ik.zero_mem
  let Φ : (Fin (n - 1) → (R ⧸ Ik)) →+ (R[X] ⧸ J) :=
    { toFun := fun w => Ideal.Quotient.mk J X * Ψ w
      map_zero' := by rw [map_zero, mul_zero]
      map_add' := fun w₁ w₂ => by rw [map_add, mul_add] }
  let target : R[X] ⧸ J := Ideal.Quotient.mk J (C (-((-1 : R) ^ n * c)))
  -- Equivalence between `P_{repk ∘ α, c} ∈ J` and `Φ w = target`
  have hmem_iff : ∀ α : Fin (n - 1) → (R ⧸ Ik),
      steinbergCharPoly n (fun i => repk (α i)) c ∈ J ↔ Φ (αToW α) = target := by
    intro α
    rw [hP_decomp]
    have hdiff := hQW_diff α
    have hXdiff : X * Qpoly (fun i => repk (α i)) - X * Wpoly (αToW α) ∈ J := by
      have hrew : X * Qpoly (fun i => repk (α i)) - X * Wpoly (αToW α) =
          X * (Qpoly (fun i => repk (α i)) - G - Wpoly (αToW α)) + X * G := by ring
      rw [hrew]
      exact J.add_mem (J.mul_mem_left X hdiff) (J.mul_mem_left X hG_J)
    rw [← Ideal.Quotient.eq_zero_iff_mem] at hXdiff ⊢
    rw [map_sub] at hXdiff
    have hXeq : Ideal.Quotient.mk J (X * Qpoly (fun i => repk (α i))) =
        Ideal.Quotient.mk J (X * Wpoly (αToW α)) := sub_eq_zero.mp hXdiff
    rw [map_add, hXeq]
    change Ideal.Quotient.mk J (X * Wpoly (αToW α)) + Ideal.Quotient.mk J (C ((-1 : R) ^ n * c)) = 0 ↔
      Ideal.Quotient.mk J X * Ideal.Quotient.mk J (Wpoly (αToW α)) =
        Ideal.Quotient.mk J (C (-((-1 : R) ^ n * c)))
    rw [← map_mul, map_neg, map_neg, add_eq_zero_iff_eq_neg]
  have hcard_equiv :
      Nat.card {α : Fin (n - 1) → (R ⧸ Ik) // steinbergCharPoly n (fun i => repk (α i)) c ∈ J} =
      Nat.card {w : Fin (n - 1) → (R ⧸ Ik) // Φ w = target} :=
    Nat.card_congr
      { toFun := fun α => ⟨αToW α.1, (hmem_iff α.1).mp α.2⟩
        invFun := fun w => ⟨αToW.symm w.1, (hmem_iff (αToW.symm w.1)).mpr (by simpa using w.2)⟩
        left_inv := fun α => Subtype.ext (αToW.symm_apply_apply α.1)
        right_inv := fun w => Subtype.ext (αToW.apply_symm_apply w.1) }
  rw [hcard_equiv]
  -- Identify `Φ.range` with `XM = Ideal.map (mk J) (J ⊔ Ideal.span {X})`
  let XM : Ideal (R[X] ⧸ J) := Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {X})
  have hrange_eq : Φ.range = XM.toAddSubgroup := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩
      change Ideal.Quotient.mk J X * Ideal.Quotient.mk J (Wpoly w) ∈ XM
      rw [← map_mul]
      exact Ideal.mem_map_of_mem _ (Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨Wpoly w, rfl⟩))
    · intro hy
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hf_comap : f ∈ Ideal.comap (Ideal.Quotient.mk J) XM := hy
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr le_sup_left,
        Submodule.mem_sup] at hf_comap
      rcases hf_comap with ⟨j, hjJ, z, hz, rfl⟩
      rw [Ideal.mem_span_singleton] at hz
      rcases hz with ⟨h, rfl⟩
      obtain ⟨w, hw⟩ := hΨ_surj (Ideal.Quotient.mk J h)
      refine ⟨w, ?_⟩
      change Ideal.Quotient.mk J X * Ψ w = Ideal.Quotient.mk J (j + X * h)
      rw [hw, ← map_mul, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hjJ, zero_add]
  -- Characterize `target ∈ Φ.range ↔ constVal J ≤ e`
  have hev_pow := evalZeroIdeal_eq_maxIdeal_pow hcard
  have hc_mult := (dvr_multiplicity_maxIdeal_span_singleton hϖ hc).2
  have htarget_mem_iff : target ∈ Φ.range ↔ constVal J ≤ e := by
    rw [hrange_eq]
    change target ∈ XM ↔ constVal J ≤ e
    dsimp only [target]
    have hcomap_iff : Ideal.Quotient.mk J (C (-((-1 : R) ^ n * c))) ∈ XM ↔
        C (-((-1 : R) ^ n * c)) ∈ J ⊔ Ideal.span {X} := by
      constructor
      · intro hm
        have hc0 : C (-((-1 : R) ^ n * c)) ∈ Ideal.comap (Ideal.Quotient.mk J) XM := hm
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr le_sup_left] at hc0
        exact hc0
      · exact Ideal.mem_map_of_mem _
    rw [hcomap_iff, ← Ideal.Quotient.eq_zero_iff_mem]
    let hiso := quotSupXEquivEvalZeroQuot J
    have hzero_iff :
        (Ideal.Quotient.mk (J ⊔ Ideal.span {X}) (C (-((-1 : R) ^ n * c))) = 0) ↔
          hiso (Ideal.Quotient.mk (J ⊔ Ideal.span {X}) (C (-((-1 : R) ^ n * c)))) = 0 :=
      ⟨fun h => by rw [h, map_zero], fun h => hiso.injective (by rw [h, map_zero])⟩
    have hiso_val :
        hiso (Ideal.Quotient.mk (J ⊔ Ideal.span {X}) (C (-((-1 : R) ^ n * c)))) =
          Ideal.Quotient.mk (evalZeroIdeal J) (-((-1 : R) ^ n * c)) := by
      dsimp only [hiso]
      unfold quotSupXEquivEvalZeroQuot
      simp
    rw [hzero_iff, hiso_val]
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.neg_mem_iff, hev_pow.1]
    have hunit_mem : ((-1 : R) ^ n * c ∈ (IsLocalRing.maximalIdeal R) ^ constVal J) ↔
        c ∈ (IsLocalRing.maximalIdeal R) ^ constVal J := by
      constructor
      · intro hm
        have hmul := ((IsLocalRing.maximalIdeal R) ^ constVal J).mul_mem_left ((-1 : R) ^ n) hm
        have hsign : (-1 : R) ^ n * ((-1 : R) ^ n * c) = c := by
          rw [← mul_assoc, ← pow_add, show n + n = 2 * n from by omega, pow_mul, neg_one_sq,
            one_pow, one_mul]
        rwa [hsign] at hmul
      · exact ((IsLocalRing.maximalIdeal R) ^ constVal J).mul_mem_left ((-1 : R) ^ n)
    rw [hunit_mem]
    exact hc_mult (constVal J)
  split_ifs with hle_e
  · obtain ⟨w₀, hw₀⟩ := htarget_mem_iff.mpr hle_e
    have hfiber_eq : Nat.card {w : Fin (n - 1) → (R ⧸ Ik) // Φ w = target} = Nat.card Φ.ker :=
      Nat.card_congr
        { toFun := fun w => ⟨w.1 - w₀, by change Φ (w.1 - w₀) = 0; rw [map_sub, w.2, hw₀, sub_self]⟩
          invFun := fun z => ⟨z.1 + w₀, by
            have hz0 : Φ z.1 = 0 := z.2
            rw [map_add, hz0, zero_add, hw₀]⟩
          left_inv := fun w => Subtype.ext (sub_add_cancel w.1 w₀)
          right_inv := fun z => Subtype.ext (add_sub_cancel_right z.1 w₀) }
    rw [hfiber_eq]
    -- Compute `Nat.card XM` and `Nat.card Φ.ker` by Lagrange
    have hquot_XM : Nat.card ((R[X] ⧸ J) ⧸ XM) = q ^ constVal J := by
      have heq1 := DoubleQuot.quotQuotEquivQuotOfLE (le_sup_left : J ≤ J ⊔ Ideal.span {X})
      have heq2 := quotSupXEquivEvalZeroQuot J
      have hcard_ev : Nat.card (R ⧸ evalZeroIdeal J) = q ^ constVal J := by
        rw [hev_pow.1]; exact card_quot_maxIdeal_pow R (constVal J)
      exact (Nat.card_congr (heq1.trans heq2).toEquiv).trans hcard_ev
    have hXM_card : Nat.card XM = q ^ (k - constVal J) := by
      have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup XM.toAddSubgroup
      have hq_eq : Nat.card ((R[X] ⧸ J) ⧸ XM.toAddSubgroup) = Nat.card ((R[X] ⧸ J) ⧸ XM) := rfl
      have hsub_eq : Nat.card XM.toAddSubgroup = Nat.card XM := rfl
      rw [hcard, hq_eq, hsub_eq, hquot_XM] at hlag
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos R) (constVal J))
      dsimp only [q] at hlag ⊢
      rw [← hlag, ← pow_add, Nat.add_sub_of_le hev_pow.2]
    have hdom_card : Nat.card (Fin (n - 1) → (R ⧸ Ik)) = q ^ ((n - 1) * k) := by
      rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      dsimp only [Ik, q]
      rw [card_quot_maxIdeal_pow R k, ← pow_mul, mul_comm]
    have hker_lag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup Φ.ker
    have hquot_ker : Nat.card ((Fin (n - 1) → (R ⧸ Ik)) ⧸ Φ.ker) = q ^ (k - constVal J) := by
      have hiso_ker := QuotientAddGroup.quotientKerEquivRange Φ
      rw [Nat.card_congr hiso_ker.toEquiv, hrange_eq]
      exact hXM_card
    rw [hdom_card, hquot_ker] at hker_lag
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos R) (k - constVal J))
    dsimp only [q] at hker_lag ⊢
    rw [← hker_lag, ← pow_add]
    congr 1
    have hcv_le : constVal J ≤ k := hev_pow.2
    have hk_le : k ≤ (n - 1) * k := by
      have hn1 : 1 ≤ n - 1 := by omega
      simpa using Nat.mul_le_mul_right k hn1
    omega
  · have hEmpty : IsEmpty {w : Fin (n - 1) → (R ⧸ Ik) // Φ w = target} :=
      ⟨fun w => hle_e (htarget_mem_iff.mp ⟨w.1, w.2⟩)⟩
    exact @Nat.card_of_isEmpty _ hEmpty

/-! ### 4. Quotient Fiber Pullback & Power-Series Shift Equations -/

/-- Summing a function of `Fin m → (R ⧸ 𝔪_R ^ k)` pulled back along the canonical surjection
`(R ⧸ 𝔪_R ^ K) → (R ⧸ 𝔪_R ^ k)` (`k ≤ K`) multiplies the sum by `q ^ (m * (K - k))`. -/
theorem sum_pullback_quot_maxIdeal_pow {R : Type*}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (m : ℕ) {k K : ℕ} (hkK : k ≤ K)
    (F : (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k)) → ℂ) :
    let factorHom := Ideal.Quotient.factor (Ideal.pow_le_pow_right hkK :
      (IsLocalRing.maximalIdeal R) ^ K ≤ (IsLocalRing.maximalIdeal R) ^ k)
    letI : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) := Fintype.ofFinite _
    letI : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := Fintype.ofFinite _
    (∑ α : Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K), F (fun i => factorHom (α i))) =
      ((residueCard R : ℂ) ^ (m * (K - k))) *
        (∑ β : Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k), F β) := by
  intro factorHom
  let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) := Fintype.ofFinite _
  let _ : Fintype (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) := Fintype.ofFinite _
  let πm : (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K)) →+
      (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k)) :=
    { toFun := fun α i => factorHom (α i)
      map_zero' := by funext i; exact map_zero factorHom
      map_add' := fun α₁ α₂ => by funext i; exact map_add factorHom (α₁ i) (α₂ i) }
  have hπ_surj : Function.Surjective πm := by
    intro β
    have hfac_surj : Function.Surjective factorHom :=
      Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right hkK)
    choose g hg using fun i => hfac_surj (β i)
    exact ⟨g, funext hg⟩
  have hker_card : Fintype.card {α : Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K) // πm α = 0} =
      (residueCard R) ^ (m * (K - k)) := by
    rw [← Nat.card_eq_fintype_card]
    have hlag := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup πm.ker
    have hdom : Nat.card (Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K)) =
        (residueCard R) ^ (m * K) := by
      rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        card_quot_maxIdeal_pow R K, ← pow_mul, mul_comm]
    have hcod : Nat.card ((Fin m → (R ⧸ (IsLocalRing.maximalIdeal R) ^ K)) ⧸ πm.ker) =
        (residueCard R) ^ (m * k) := by
      have hiso := QuotientAddGroup.quotientKerEquivOfSurjective πm hπ_surj
      rw [Nat.card_congr hiso.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, card_quot_maxIdeal_pow R k, ← pow_mul, mul_comm]
    rw [hdom, hcod] at hlag
    have hker_eq : Nat.card πm.ker = (residueCard R) ^ (m * (K - k)) := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos (residueCard_pos R) (m * k))
      rw [← hlag, ← pow_add, ← mul_add, Nat.add_sub_of_le hkK]
    exact hker_eq
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α => πm α)
    (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hsum_const :
      (∑ α ∈ Finset.univ.filter (fun α => πm α = β), F (fun i => factorHom (α i))) =
        ((Finset.univ.filter (fun α => πm α = β)).card : ℂ) * F β := by
    calc
      (∑ α ∈ Finset.univ.filter (fun α => πm α = β), F (fun i => factorHom (α i)))
        = ∑ _α ∈ Finset.univ.filter (fun α => πm α = β), F β :=
            Finset.sum_congr rfl (fun α hα => congrArg F (Finset.mem_filter.mp hα).2)
      _ = ((Finset.univ.filter (fun α => πm α = β)).card : ℂ) * F β := by
            rw [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_const]
  congr 1
  obtain ⟨α₀, hα₀⟩ := hπ_surj β
  have hcard_fib :
      (Finset.univ.filter (fun α => πm α = β)).card =
        Fintype.card {α // πm α = 0} := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun α => ⟨α.1 - α₀, by
          have h1 : πm α.1 = β := (Finset.mem_filter.mp α.2).2
          rw [map_sub, h1, hα₀, sub_self]⟩
        invFun := fun z => ⟨z.1 + α₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_add, z.2, zero_add, hα₀]⟩⟩
        left_inv := fun α => Subtype.ext (sub_add_cancel α.1 α₀)
        right_inv := fun z => Subtype.ext (add_sub_cancel_right z.1 α₀) }
  rw [hcard_fib, hker_card]
  push_cast
  rfl

/-- Averaged local ideal count `B_k` and averaged reduced ideal coefficient `A_k`. -/
def averagedLocalIdealCount (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) (c : R)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R) (k : ℕ) : ℂ :=
  (((residueCard R : ℂ) ^ ((n - 1) * k))⁻¹) *
    ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      (localIdealCount R n (fun i => rep k (α i)) c k : ℂ)

def averagedLocalReducedIdealCoeff (R : Type*)
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    (n : ℕ) (c : R)
    (rep : ∀ k : ℕ, (R ⧸ (IsLocalRing.maximalIdeal R) ^ k) → R) (k : ℕ) : ℂ :=
  (((residueCard R : ℂ) ^ ((n - 1) * k))⁻¹) *
    ∑' α : Fin (n - 1) → (R ⧸ (IsLocalRing.maximalIdeal R) ^ k),
      (localReducedIdealCoeff R n (fun i => rep k (α i)) c k : ℂ)

end TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta
