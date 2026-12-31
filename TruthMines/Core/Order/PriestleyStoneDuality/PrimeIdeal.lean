/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.PrimeIdeal
import Mathlib.Order.Zorn

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Order.PriestleyStoneDuality

/-!
# The Birkhoff–Stone Prime Ideal Theorem and Boolean Ultrafilter Theorem

This module proves the **Birkhoff–Stone Prime Ideal Theorem** for arbitrary distributive lattices
and its specializations to bounded distributive lattices and Boolean algebras
(M. H. Stone, 1936; G. Birkhoff, 1937; Davey & Priestley, *Introduction to Lattices and Order*,
2nd ed., Ch. 10 Thm. 10.18; Johnstone, *Stone Spaces*, Ch. I §2.3):

- `primePairEquivBoolHom`: canonical bijection between `Order.Ideal.PrimePair L` and
  `BoundedLatticeHom L Bool` for any bounded lattice `L`, together with `primeIdealEquivBoolHom`
  and `primeFilterEquivBoolHom`.
- `exists_primePair_of_disjoint`: given disjoint `I : Order.Ideal L` and `F : Order.PFilter L` in
  any distributive lattice `L`, there exists `P : Order.Ideal.PrimePair L` with `I ≤ P.I` and
  `F ≤ P.F`.
- `exists_boolHom_of_disjoint`: equivalent separation by a `BoundedLatticeHom L Bool`.
- `exists_primePair_of_not_le` and `exists_boolHom_of_not_le`: separation of elements with
  `¬ a ≤ b`.
- `exists_prime_ideal_of_isProper`, `exists_maximal_ideal_of_isProper`,
  `exists_prime_pfilter_of_bot_notMem`, and `exists_boolHom_eq_true_of_ne_bot`:
  the **Boolean Ultrafilter Theorem**.
-/

universe u

section PrimePairBoolHom

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- The bounded lattice homomorphism `L → Bool` associated with a prime ideal/filter pair `P`,
mapping `a` to `true` iff `a ∈ P.F`. -/
noncomputable def primePairToBoolHom (P : Order.Ideal.PrimePair L) : BoundedLatticeHom L Bool where
  toFun a := open Classical in if a ∈ P.F then true else false
  map_sup' a b := by
    by_cases ha : a ∈ P.F
    · have hab : a ⊔ b ∈ P.F := Order.PFilter.mem_of_le le_sup_left ha
      simp [ha, hab]
    · by_cases hb : b ∈ P.F
      · have hab : a ⊔ b ∈ P.F := Order.PFilter.mem_of_le le_sup_right hb
        simp [ha, hb, hab]
      · have haI : a ∈ P.I := by
          rw [← SetLike.mem_coe, ← P.compl_F_eq_I]
          exact ha
        have hbI : b ∈ P.I := by
          rw [← SetLike.mem_coe, ← P.compl_F_eq_I]
          exact hb
        have habI : a ⊔ b ∈ P.I := Order.Ideal.sup_mem haI hbI
        have hab : a ⊔ b ∉ P.F := Set.disjoint_left.mp P.disjoint habI
        simp [ha, hb, hab]
  map_inf' a b := by
    by_cases ha : a ∈ P.F
    · by_cases hb : b ∈ P.F
      · have hab : a ⊓ b ∈ P.F := Order.PFilter.inf_mem ha hb
        simp [ha, hb, hab]
      · have hab : a ⊓ b ∉ P.F := fun h => hb (Order.PFilter.mem_of_le inf_le_right h)
        simp [ha, hb, hab]
    · have hab : a ⊓ b ∉ P.F := fun h => ha (Order.PFilter.mem_of_le inf_le_left h)
      simp [ha, hab]
  map_top' := by
    obtain ⟨w, hw⟩ := P.F.nonempty
    have htop : (⊤ : L) ∈ P.F := Order.PFilter.mem_of_le le_top hw
    simp [htop]
  map_bot' := by
    obtain ⟨w, hw⟩ := P.I.nonempty
    have hbotI : (⊥ : L) ∈ P.I := Order.Ideal.lower P.I bot_le hw
    have hbotF : (⊥ : L) ∉ P.F := Set.disjoint_left.mp P.disjoint hbotI
    simp [hbotF]

@[simp]
theorem primePairToBoolHom_eq_true_iff (P : Order.Ideal.PrimePair L) (a : L) :
    primePairToBoolHom P a = true ↔ a ∈ P.F := by
  classical
  change (if a ∈ P.F then true else false) = true ↔ a ∈ P.F
  by_cases h : a ∈ P.F <;> simp [h]

@[simp]
theorem primePairToBoolHom_eq_false_iff (P : Order.Ideal.PrimePair L) (a : L) :
    primePairToBoolHom P a = false ↔ a ∈ P.I := by
  rw [← Bool.not_eq_true, primePairToBoolHom_eq_true_iff]
  have h : (a ∉ (P.F : Set L)) ↔ a ∈ (P.I : Set L) := by
    rw [← P.compl_F_eq_I]
    rfl
  exact h

/-- The kernel ideal `{a | f a = false}` of a bounded lattice homomorphism `f : L → Bool`. -/
def boolHomIdeal (f : BoundedLatticeHom L Bool) : Order.Ideal L where
  carrier := {a | f a = false}
  lower' := fun {a b} hba ha => by
    have hle : f b ≤ f a := OrderHomClass.monotone f hba
    change f a = false at ha
    change f b = false
    rw [ha] at hle
    exact le_bot_iff.mp hle
  nonempty' := ⟨⊥, map_bot f⟩
  directed' := fun a ha b hb =>
    ⟨a ⊔ b, by
      change f (a ⊔ b) = false
      rw [map_sup, ha, hb]
      rfl, le_sup_left, le_sup_right⟩

/-- The support filter `{a | f a = true}` of a bounded lattice homomorphism `f : L → Bool`. -/
def boolHomPFilter (f : BoundedLatticeHom L Bool) : Order.PFilter L :=
  (Order.IsPFilter.of_def
    (F := {a | f a = true})
    ⟨⊤, map_top f⟩
    (fun a ha b hb => ⟨a ⊓ b, by
      change f (a ⊓ b) = true
      rw [map_inf, ha, hb]
      rfl, inf_le_left, inf_le_right⟩)
    (fun {a b} hab ha => by
      have hle : f a ≤ f b := OrderHomClass.monotone f hab
      change f a = true at ha
      change f b = true
      rw [ha] at hle
      exact top_le_iff.mp hle)).toPFilter

@[simp]
theorem mem_boolHomIdeal (f : BoundedLatticeHom L Bool) (a : L) :
    a ∈ boolHomIdeal f ↔ f a = false :=
  Iff.rfl

@[simp]
theorem mem_boolHomPFilter (f : BoundedLatticeHom L Bool) (a : L) :
    a ∈ boolHomPFilter f ↔ f a = true :=
  Iff.rfl

/-- The prime ideal/filter pair `(f⁻¹(false), f⁻¹(true))` associated with
`f : BoundedLatticeHom L Bool`. -/
def boolHomToPrimePair (f : BoundedLatticeHom L Bool) : Order.Ideal.PrimePair L where
  I := boolHomIdeal f
  F := boolHomPFilter f
  isCompl_I_F := by
    constructor
    · rw [Set.disjoint_left]
      intro a ha hf
      rw [SetLike.mem_coe, mem_boolHomIdeal] at ha
      rw [SetLike.mem_coe, mem_boolHomPFilter] at hf
      rw [ha] at hf
      exact Bool.false_ne_true hf
    · rw [codisjoint_iff]
      ext a
      simp only [Set.sup_eq_union, Set.mem_union, SetLike.mem_coe, mem_boolHomIdeal,
        mem_boolHomPFilter, Set.top_eq_univ, Set.mem_univ, iff_true]
      cases f a <;> simp

theorem boolHomIdeal_isPrime (f : BoundedLatticeHom L Bool) :
    Order.Ideal.IsPrime (boolHomIdeal f) :=
  (boolHomToPrimePair f).I_isPrime

theorem boolHomPFilter_isPrime (f : BoundedLatticeHom L Bool) :
    Order.PFilter.IsPrime (boolHomPFilter f) :=
  (boolHomToPrimePair f).F_isPrime

/-- Canonical equivalence between prime ideal/filter pairs of `L` and bounded lattice
homomorphisms `L → Bool`. -/
noncomputable def primePairEquivBoolHom :
    Order.Ideal.PrimePair L ≃ BoundedLatticeHom L Bool where
  toFun := primePairToBoolHom
  invFun := boolHomToPrimePair
  left_inv P := by
    cases P with
    | mk I F h =>
      have hI : boolHomIdeal (primePairToBoolHom ⟨I, F, h⟩) = I := by
        ext a
        exact primePairToBoolHom_eq_false_iff ⟨I, F, h⟩ a
      have hF : boolHomPFilter (primePairToBoolHom ⟨I, F, h⟩) = F := by
        ext a
        exact primePairToBoolHom_eq_true_iff ⟨I, F, h⟩ a
      change Order.Ideal.PrimePair.mk (boolHomIdeal _) (boolHomPFilter _) _ = ⟨I, F, h⟩
      congr 1
  right_inv f := by
    ext a
    cases h : f a
    · exact (primePairToBoolHom_eq_false_iff (boolHomToPrimePair f) a).mpr h
    · exact (primePairToBoolHom_eq_true_iff (boolHomToPrimePair f) a).mpr h

/-- Canonical equivalence between prime ideals of `L` and bounded lattice homomorphisms
`L → Bool`. -/
noncomputable def primeIdealEquivBoolHom :
    {I : Order.Ideal L // Order.Ideal.IsPrime I} ≃ BoundedLatticeHom L Bool where
  toFun I := primePairToBoolHom I.2.toPrimePair
  invFun f := ⟨boolHomIdeal f, boolHomIdeal_isPrime f⟩
  left_inv I := by
    ext a
    exact primePairToBoolHom_eq_false_iff I.2.toPrimePair a
  right_inv f := by
    ext a
    cases h : f a
    · exact (primePairToBoolHom_eq_false_iff (boolHomIdeal_isPrime f).toPrimePair a).mpr h
    · exact (primePairToBoolHom_eq_true_iff (boolHomIdeal_isPrime f).toPrimePair a).mpr
        (by
          change a ∉ (boolHomIdeal f : Set L)
          simp [h])

/-- Canonical equivalence between prime filters of `L` and bounded lattice homomorphisms
`L → Bool`. -/
noncomputable def primeFilterEquivBoolHom :
    {F : Order.PFilter L // Order.PFilter.IsPrime F} ≃ BoundedLatticeHom L Bool where
  toFun F := primePairToBoolHom F.2.toPrimePair
  invFun f := ⟨boolHomPFilter f, boolHomPFilter_isPrime f⟩
  left_inv F := by
    ext a
    exact primePairToBoolHom_eq_true_iff F.2.toPrimePair a
  right_inv f := by
    ext a
    cases h : f a
    · exact (primePairToBoolHom_eq_false_iff (boolHomPFilter_isPrime f).toPrimePair a).mpr
        (by
          change a ∉ (boolHomPFilter f : Set L)
          simp [h])
    · exact (primePairToBoolHom_eq_true_iff (boolHomPFilter_isPrime f).toPrimePair a).mpr h

end PrimePairBoolHom

section PrimeIdealTheorem

/-- **Birkhoff–Stone Prime Ideal Theorem**: in any distributive lattice `L`, if an ideal `I` and
a filter `F` are disjoint, there exists a prime ideal/filter pair `P` extending both `I` and `F`.
-/
theorem exists_primePair_of_disjoint {L : Type u} [DistribLattice L]
    (I : Order.Ideal L) (F : Order.PFilter L) (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ P : Order.Ideal.PrimePair L, I ≤ P.I ∧ F ≤ P.F := by
  let S : Set (Order.Ideal L) := {J | I ≤ J ∧ Disjoint (J : Set L) (F : Set L)}
  have hIS : I ∈ S := ⟨le_rfl, hdisj⟩
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc
    by_cases hne : c.Nonempty
    · obtain ⟨J₀, hJ₀⟩ := hne
      let U : Order.Ideal L :=
        { carrier := ⋃ J ∈ c, (J : Set L)
          lower' := by
            intro x y hxy hy
            simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hy ⊢
            obtain ⟨J, hJc, hyJ⟩ := hy
            exact ⟨J, hJc, J.lower hxy hyJ⟩
          nonempty' := by
            obtain ⟨w, hw⟩ := J₀.nonempty
            exact ⟨w, Set.mem_biUnion hJ₀ hw⟩
          directed' := by
            intro x hx y hy
            simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hx hy
            obtain ⟨J₁, hJ₁, hxJ₁⟩ := hx
            obtain ⟨J₂, hJ₂, hyJ₂⟩ := hy
            rcases hc.total hJ₁ hJ₂ with h12 | h21
            · exact ⟨x ⊔ y, Set.mem_biUnion hJ₂ (Order.Ideal.sup_mem (h12 hxJ₁) hyJ₂),
                le_sup_left, le_sup_right⟩
            · exact ⟨x ⊔ y, Set.mem_biUnion hJ₁ (Order.Ideal.sup_mem hxJ₁ (h21 hyJ₂)),
                le_sup_left, le_sup_right⟩ }
      refine ⟨U, ⟨?_, ?_⟩, ?_⟩
      · exact (hcS hJ₀).1.trans (fun x hx => Set.mem_biUnion hJ₀ hx)
      · rw [Set.disjoint_left]
        intro x hxU hxF
        change x ∈ ⋃ J ∈ c, (J : Set L) at hxU
        rw [Set.mem_iUnion₂] at hxU
        obtain ⟨J, hJc, hxJ⟩ := hxU
        exact Set.disjoint_left.mp (hcS hJc).2 hxJ hxF
      · intro J hJc x hxJ
        exact Set.mem_biUnion hJc hxJ
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨I, hIS, fun _ hz => False.elim hz⟩
  obtain ⟨M, hMS, hMmax⟩ := zorn_le₀ S hchain
  have hIM : I ≤ M := hMS.1
  have hMdisj : Disjoint (M : Set L) (F : Set L) := hMS.2
  have hMproper : Order.Ideal.IsProper M := by
    obtain ⟨w, hw⟩ := F.nonempty
    exact Order.Ideal.isProper_of_notMem (Set.disjoint_right.mp hMdisj hw)
  have hMprime : Order.Ideal.IsPrime M := by
    refine Order.Ideal.IsPrime.of_mem_or_mem (I := M) fun {x y} hxy => ?_
    by_contra hxy_not
    push Not at hxy_not
    obtain ⟨hxM, hyM⟩ := hxy_not
    have hnot_disj : ∀ z : L, z ∉ M → ∃ m ∈ M, m ⊔ z ∈ F := by
      intro z hzM
      let Mz : Order.Ideal L := M ⊔ Order.Ideal.principal z
      have hMlt : M < Mz := Order.Ideal.lt_sup_principal_of_notMem hzM
      have hMz_not_S : Mz ∉ S := fun hMzS =>
        not_le_of_gt hMlt (hMmax hMzS hMlt.le)
      have hnotDisj : ¬ Disjoint (Mz : Set L) (F : Set L) :=
        fun hd => hMz_not_S ⟨hIM.trans hMlt.le, hd⟩
      rw [Set.not_disjoint_iff] at hnotDisj
      obtain ⟨w, hwMz, hwF⟩ := hnotDisj
      rw [Order.Ideal.coe_sup_eq] at hwMz
      obtain ⟨m, hmM, b, hb, rfl⟩ := hwMz
      have hbz : b ≤ z := Order.Ideal.mem_principal.mp hb
      exact ⟨m, hmM, Order.PFilter.mem_of_le (sup_le_sup_left hbz m) hwF⟩
    obtain ⟨m₁, hm₁M, hm₁xF⟩ := hnot_disj x hxM
    obtain ⟨m₂, hm₂M, hm₂yF⟩ := hnot_disj y hyM
    let m : L := m₁ ⊔ m₂
    have hmM : m ∈ M := Order.Ideal.sup_mem hm₁M hm₂M
    have hmxF : m ⊔ x ∈ F :=
      Order.PFilter.mem_of_le (sup_le_sup_right le_sup_left x) hm₁xF
    have hmyF : m ⊔ y ∈ F :=
      Order.PFilter.mem_of_le (sup_le_sup_right le_sup_right y) hm₂yF
    have hinfF : (m ⊔ x) ⊓ (m ⊔ y) ∈ F := Order.PFilter.inf_mem hmxF hmyF
    rw [← sup_inf_left] at hinfF
    have hsupM : m ⊔ (x ⊓ y) ∈ M := Order.Ideal.sup_mem hmM hxy
    exact Set.disjoint_left.mp hMdisj hsupM hinfF
  refine ⟨hMprime.toPrimePair, hIM, ?_⟩
  intro x hxF
  change x ∈ (M : Set L)ᶜ
  exact Set.disjoint_right.mp hMdisj hxF

/-- Separation of disjoint ideals and filters in a bounded distributive lattice by a bounded
lattice homomorphism into `Bool`. -/
theorem exists_boolHom_of_disjoint {L : Type u} [DistribLattice L] [BoundedOrder L]
    (I : Order.Ideal L) (F : Order.PFilter L) (hdisj : Disjoint (I : Set L) (F : Set L)) :
    ∃ f : BoundedLatticeHom L Bool, (∀ a ∈ I, f a = false) ∧ (∀ b ∈ F, f b = true) := by
  obtain ⟨P, hIP, hFP⟩ := exists_primePair_of_disjoint I F hdisj
  refine ⟨primePairToBoolHom P, fun a ha => ?_, fun b hb => ?_⟩
  · exact (primePairToBoolHom_eq_false_iff P a).mpr (hIP ha)
  · exact (primePairToBoolHom_eq_true_iff P b).mpr (hFP hb)

/-- Element separation by prime ideal/filter pairs in a distributive lattice: if `¬ a ≤ b`, there
exists a prime pair `P` with `a ∈ P.F` and `b ∈ P.I`. -/
theorem exists_primePair_of_not_le {L : Type u} [DistribLattice L] {a b : L} (h : ¬ a ≤ b) :
    ∃ P : Order.Ideal.PrimePair L, a ∈ P.F ∧ b ∈ P.I := by
  have hdisj : Disjoint (Order.Ideal.principal b : Set L) (Order.PFilter.principal a : Set L) := by
    rw [Set.disjoint_left]
    intro x hxb hax
    exact h ((Order.PFilter.mem_principal.mp hax).trans (Order.Ideal.mem_principal.mp hxb))
  obtain ⟨P, hIP, hFP⟩ := exists_primePair_of_disjoint
    (Order.Ideal.principal b) (Order.PFilter.principal a) hdisj
  exact ⟨P, hFP (Order.PFilter.mem_principal.mpr le_rfl),
    hIP (Order.Ideal.mem_principal.mpr le_rfl)⟩

/-- Element separation by `Bool`-valued homomorphisms in a bounded distributive lattice: if
`¬ a ≤ b`, there exists `f : BoundedLatticeHom L Bool` with `f a = true` and `f b = false`. -/
theorem exists_boolHom_of_not_le {L : Type u} [DistribLattice L] [BoundedOrder L] {a b : L}
    (h : ¬ a ≤ b) :
    ∃ f : BoundedLatticeHom L Bool, f a = true ∧ f b = false := by
  obtain ⟨P, ha, hb⟩ := exists_primePair_of_not_le h
  exact ⟨primePairToBoolHom P,
    (primePairToBoolHom_eq_true_iff P a).mpr ha,
    (primePairToBoolHom_eq_false_iff P b).mpr hb⟩

/-- Distinct elements of a bounded distributive lattice are separated by a bounded lattice
homomorphism into `Bool`. -/
theorem exists_boolHom_ne_of_ne {L : Type u} [DistribLattice L] [BoundedOrder L] {a b : L}
    (h : a ≠ b) :
    ∃ f : BoundedLatticeHom L Bool, f a ≠ f b := by
  rcases h.not_le_or_not_ge with hab | hba
  · obtain ⟨f, ha, hb⟩ := exists_boolHom_of_not_le hab
    exact ⟨f, by rw [ha, hb]; decide⟩
  · obtain ⟨f, hb, ha⟩ := exists_boolHom_of_not_le hba
    exact ⟨f, by rw [ha, hb]; decide⟩

end PrimeIdealTheorem

section BooleanUltrafilter

variable {B : Type u} [BooleanAlgebra B]

/-- **Boolean Prime Ideal Theorem**: every proper ideal of a Boolean algebra is contained in a
prime ideal. -/
theorem exists_prime_ideal_of_isProper (I : Order.Ideal B) [hI : Order.Ideal.IsProper I] :
    ∃ M : Order.Ideal B, Order.Ideal.IsPrime M ∧ I ≤ M := by
  have htop : (⊤ : B) ∉ I := by
    intro htop
    apply hI.ne_univ
    ext x
    simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
    exact I.lower le_top htop
  have hdisj : Disjoint (I : Set B) (Order.PFilter.principal (⊤ : B) : Set B) := by
    rw [Set.disjoint_left]
    intro x hxI hxtop
    have hxt : x = ⊤ := top_le_iff.mp (Order.PFilter.mem_principal.mp hxtop)
    exact htop (hxt ▸ hxI)
  obtain ⟨P, hIP, _⟩ := exists_primePair_of_disjoint I (Order.PFilter.principal ⊤) hdisj
  exact ⟨P.I, P.I_isPrime, hIP⟩

/-- Every proper ideal of a Boolean algebra is contained in a maximal ideal. -/
theorem exists_maximal_ideal_of_isProper (I : Order.Ideal B) [Order.Ideal.IsProper I] :
    ∃ M : Order.Ideal B, Order.Ideal.IsMaximal M ∧ I ≤ M := by
  obtain ⟨M, hMp, hIM⟩ := exists_prime_ideal_of_isProper I
  exact ⟨M, hMp.isMaximal, hIM⟩

/-- **Boolean Ultrafilter Theorem**: every proper filter (`⊥ ∉ F`) of a Boolean algebra is
contained in a prime filter (ultrafilter). -/
theorem exists_prime_pfilter_of_bot_notMem (F : Order.PFilter B) (hbot : (⊥ : B) ∉ F) :
    ∃ U : Order.PFilter B, Order.PFilter.IsPrime U ∧ F ≤ U := by
  have hdisj : Disjoint (Order.Ideal.principal (⊥ : B) : Set B) (F : Set B) := by
    rw [Set.disjoint_left]
    intro x hxbot hxF
    have hxb : x = ⊥ := le_bot_iff.mp (Order.Ideal.mem_principal.mp hxbot)
    exact hbot (hxb ▸ hxF)
  obtain ⟨P, _, hFP⟩ := exists_primePair_of_disjoint (Order.Ideal.principal ⊥) F hdisj
  exact ⟨P.F, P.F_isPrime, hFP⟩

/-- Every nonzero element of a Boolean algebra is sent to `true` by some bounded lattice
homomorphism into `Bool`. -/
theorem exists_boolHom_eq_true_of_ne_bot {a : B} (ha : a ≠ ⊥) :
    ∃ f : BoundedLatticeHom B Bool, f a = true := by
  obtain ⟨f, hfa, _⟩ := exists_boolHom_of_not_le (show ¬ a ≤ (⊥ : B) from fun h => ha (le_bot_iff.mp h))
  exact ⟨f, hfa⟩

end BooleanUltrafilter

end TruthMines.Core.Order.PriestleyStoneDuality
