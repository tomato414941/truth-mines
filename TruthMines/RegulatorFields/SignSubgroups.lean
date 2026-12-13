module

public import TruthMines.RegulatorFields.Signs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Small subgroups avoiding a prescribed sign

Starting at the identity, adjoin signs one by one while excluding a
fixed nonidentity sign. At each step just two cosets are forbidden.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Signs

open scoped Classical

variable {G : Type} [Group G] {D : Subgroup G} {u : signs D}

structure Block (u : signs D) where
  S : Finset (signs D)
  unit : 1 ∈ S
  mul : ∀ {a b}, a ∈ S → b ∈ S → a*b ∈ S
  avoid : u ∉ S

lemma mul_twice (a b : signs D) : a * (a * b) = b := by rw [← mul_assoc,square,one_mul]

lemma mul_eq_one {a b : signs D} : a * b = 1 ↔ a = b := by
  constructor
  · intro h
    simpa only [mul_twice,mul_one] using (congrArg (a * ·) h).symm
  · rintro rfl
    exact square _

namespace Block

variable (B : Block u)

lemma outside {a : signs D} (h : a ∉ B.S) {b : signs D} (hb : b ∈ B.S) : a*b ∉ B.S := by
  intro hc
  have hh := B.mul hb hc
  rw [mul_comm a, mul_twice] at hh
  exact h hh

variable [Fintype (signs D)]

theorem fresh (h : 2 * B.S.card < Fintype.card (signs D)) :
    ∃ a : signs D, a ∉ B.S ∧ a * u ∉ B.S := by
  by_contra! hh
  let T := B.S ∪ B.S.image (u * ·)
  have he : T = Finset.univ := by
    refine Finset.eq_univ_of_forall fun a => Finset.mem_union.mpr ?_
    by_cases ha : a ∈ B.S
    · exact Or.inl ha
    exact Or.inr (Finset.mem_image.mpr ⟨a * u,hh a ha,by rw [mul_comm a,mul_twice]⟩)
  have hl : T.card ≤ 2 * B.S.card :=
    (Finset.card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left Finset.card_image_le _)
  rw [he,Finset.card_univ] at hl
  exact h.not_ge hl

theorem grow (h : 2 * B.S.card < Fintype.card (signs D)) :
    ∃ (C : Block u) (z : signs D), B.S ⊆ C.S ∧ z ∈ C.S ∧ z ∉ B.S ∧
      B.S.card < C.S.card ∧ C.S.card ≤ 2 * B.S.card := by
  obtain ⟨z,hz,hu⟩ := B.fresh h
  let T := B.S ∪ B.S.image (z * ·)
  have hl : B.S ⊆ T := Finset.subset_union_left
  have ht : z ∈ T := Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨1,B.unit,mul_one z⟩))
  have hi {x} (hx : x ∈ B.S) : z*x ∈ T := Finset.mem_union.mpr
    (Or.inr (Finset.mem_image.mpr ⟨_,hx,rfl⟩))
  have hm {a b} (ha : a ∈ T) (hb : b ∈ T) : a*b ∈ T := by
    simp only [T,Finset.mem_union,Finset.mem_image] at ha hb
    rcases ha with ha|⟨a,ha,rfl⟩ <;> rcases hb with hb|⟨b,hb,rfl⟩
    · exact hl (B.mul ha hb)
    · rw [mul_left_comm]
      exact hi (B.mul ha hb)
    · rw [mul_assoc]
      exact hi (B.mul ha hb)
    · rw [mul_mul_mul_comm,square,one_mul]
      exact hl (B.mul ha hb)
  have hno : u ∉ T := by
    intro he
    rcases (Finset.mem_union.mp he).resolve_left B.avoid |> Finset.mem_image.mp with ⟨a,ha,rfl⟩
    exact hu (by rw [mul_twice]; exact ha)
  refine ⟨⟨T,hl B.unit,hm,hno⟩,z,hl,ht,hz,Finset.card_lt_card ⟨hl,fun hm => hz (hm ht)⟩,?_⟩
  exact (Finset.card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left Finset.card_image_le _)

theorem build (hu : u ≠ 1) (n : ℕ) (h : 2 ^ n < Fintype.card (signs D)) :
    ∃ B : Block u, n + 1 ≤ B.S.card ∧ B.S.card ≤ 2 ^ n := by
  induction n with
  | zero =>
    exact ⟨⟨{1},by simp,by simp_all,by simpa using hu⟩,by simp,by simp⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨B,hb,hc⟩ := ih (by omega)
    obtain ⟨C,_,_,_,_,hl,ht⟩ := B.grow (by omega)
    exact ⟨C,by omega,by rw [pow_succ'];omega⟩

end Block
end TruthMines.RegulatorFields.Signs
