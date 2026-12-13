module

public import TruthMines.ZetaMultiplicity.BorelParity

/-!
# An exact multiplicity criterion for cosets of SL₂ in even characteristic

The permutation module has a repeated constituent precisely when the
stabilizer has fewer than q elements or lies between the translations
and the Borel, up to an automorphism, with strict upper inclusion.
Equivalently some coset contains no solution of x² = 1.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Artin
open scoped MatrixGroups Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] {K J : Subgroup G}

def SameParity (K J : Subgroup G) : Prop :=
  ∀ m : Subgroup G → ℤ, RespectsFixed m → 2 ∣ m K - m J

omit [Finite G] in
theorem RespectsFixed.comap {m : Subgroup G → ℤ} (hm : RespectsFixed m)
    {e : G →* G} (he : Function.Surjective e) :
    RespectsFixed (fun H => m (H.comap e)) := by
  intro A B C D a b c d h
  apply hm
  intro g
  simp only [fixed_comap e he]
  exact h (e g)

theorem SameParity.repeated [TopologicalSpace G] [DiscreteTopology G]
    (hp : SameParity K J) (hc : Nat.card K < Nat.card J) :
    ∃ i : Irr ℂ G, 2 ≤ (cosetRep K).mult i := by
  by_contra! h
  have he : (cosetRep K).mult ≤ (cosetRep J).mult := by
    intro i
    have hh := hp (fun H => ((cosetRep H).mult i:ℤ)) (by
      intro A B C D a b c d h
      dsimp only
      exact_mod_cast mult_identity A B C D a b c d h i)
    specialize h i
    change (cosetRep K).mult i ≤ (cosetRep J).mult i
    obtain ⟨k,hk⟩ := hh
    omega
  have hd : K.index ≤ J.index := by
    simpa only [cosetRep,dim_perm] using dim_le_of_mult_le _ _ he
  have hh := (Nat.mul_le_mul_left (Nat.card K) hd).trans_lt
    (Nat.mul_lt_mul_of_pos_right hc (Nat.pos_of_ne_zero J.index_ne_zero_of_finite))
  rw [K.card_mul_index,J.card_mul_index] at hh
  exact lt_irrefl _ hh

namespace Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {H : Subgroup SL(2,F)}

def BelowBorel (H : Subgroup SL(2,F)) : Prop :=
  ∃ e : MulAut SL(2,F), Odd.translations F ≤ H.map e.toMonoidHom ∧
    H.map e.toMonoidHom < borel F

theorem BelowBorel.parity (h : BelowBorel H) : ∃ J : Subgroup SL(2,F),
    Nat.card J = Fintype.card Fˣ * Fintype.card F ∧ Nat.card H < Nat.card J ∧ SameParity H J := by
  obtain ⟨e,hu,hb⟩ := h
  let f := e.toMonoidHom
  have hf : Function.Injective f := e.injective
  have hs : Function.Surjective f := e.surjective
  let J := (borel F).comap f
  have hc : Nat.card J = Nat.card (borel F) := by
    rw [← Subgroup.card_map_of_injective (K := J) hf, Subgroup.map_comap_eq_self_of_surjective hs]
  refine ⟨J,hc.trans (card_borel _),?_,?_⟩
  · rw [hc,← Subgroup.card_map_of_injective (K := H) hf]
    exact Subgroup.card_lt_of_lt hb
  intro m hm
  have hp := affine_parity (hm.comap hs) hu hb.le
  rwa [Subgroup.comap_map_eq_self_of_injective hf] at hp

variable [TopologicalSpace SL(2,F)] [DiscreteTopology SL(2,F)]

theorem repeated_iff :
    (∃ i : Irr ℂ SL(2,F), 2 ≤ (cosetRep H).mult i) ↔
      Nat.card H < Fintype.card F ∨ BelowBorel H := by
  constructor
  · rintro ⟨i,hi⟩
    exact or_iff_not_imp_left.mpr fun h =>
      large_subgroups (le_of_not_gt h) (fun hr => (hr.mult i).not_gt hi)
  rintro (h|h)
  · exact repeated_fixed H (fixed_gap (n := 1) Nat.one_pos (by simpa using h))
  · obtain ⟨J,_,hJ,hp⟩ := h.parity
    exact hp.repeated hJ

theorem repeated_iff_not_reflected :
    (∃ i : Irr ℂ SL(2,F), 2 ≤ (cosetRep H).mult i) ↔ ¬Reflected H := by
  refine ⟨fun ⟨i,hi⟩ h => (h.mult i).not_gt hi, fun h => repeated_iff.mpr ?_⟩
  exact or_iff_not_imp_left.mpr fun hn => large_subgroups (le_of_not_gt hn) h

end Split

end TruthMines.ZetaMultiplicity
