module

public import TruthMines.EDSUnitRigidity.Questions

/-! Finite rank and the pair-separation property used in the Green rectangle. -/

@[expose] public section

namespace TruthMines.EDSUnitRigidity

universe u

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

abbrev im (f : Function.End Q) : Finset Q := Finset.univ.image f

theorem im_mul (f g : Function.End Q) : im (f * g) = (im g).image f := by
  change Finset.image ((f : Q → Q) ∘ (g : Q → Q)) Finset.univ =
    Finset.image (f : Q → Q) (Finset.image (g : Q → Q) Finset.univ)
  exact Finset.image_image.symm

theorem im_mul_subset (f g : Function.End Q) : im (f * g) ⊆ im f := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_image.mpr ⟨g x,Finset.mem_univ _,rfl⟩

theorem rank_mul_le_left (f g : Function.End Q) :
    mapRank (f * g) ≤ mapRank f := Finset.card_le_card (im_mul_subset f g)

theorem rank_mul_le_right (f g : Function.End Q) :
    mapRank (f * g) ≤ mapRank g := by
  change (im (f*g)).card ≤ (im g).card
  rw [im_mul]
  exact Finset.card_image_le

theorem rank_ge_two_iff (f : Function.End Q) :
    2 ≤ mapRank f ↔ ∃ x y : Q, f x ≠ f y := by
  change 1 < (im f).card ↔ _
  rw [Finset.one_lt_card]
  constructor
  · rintro ⟨a,ha,b,hb,hab⟩
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hb
    exact ⟨x,y,hab⟩
  · rintro ⟨x,y,hxy⟩
    exact ⟨f x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,
      f y,Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,hxy⟩

theorem same_image_of_rank_eq_left {f g : Function.End Q}
    (h : mapRank (f*g) = mapRank f) : im (f*g) = im f := by
  exact Finset.eq_of_subset_of_card_le (im_mul_subset f g) h.ge

theorem same_kernel_of_rank_eq_right {f g : Function.End Q}
    (h : mapRank (f*g) = mapRank g) (x y : Q) :
    (f*g) x = (f*g) y ↔ g x = g y := by
  have hor : ((im g).image f).card = (im g).card := by
    simpa only [mapRank,im_mul] using h
  have hinj : Set.InjOn f (im g : Set Q) := Finset.card_image_iff.mp hor
  constructor
  · intro hxy
    apply hinj (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)
      (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
    exact hxy
  · exact congrArg f

omit [Fintype Q] [DecidableEq Q] in
theorem separate_in_primitive_orbit {G : Subgroup (Equiv.Perm Q)}
    (hG : Primitive G) (f : Q → Q) (hf : ∃ a b : Q, f a ≠ f b)
    {x y : Q} (hxy : x ≠ y) : ∃ g : G, f (g.val x) ≠ f (g.val y) := by
  classical
  let E : Setoid Q := {
    r := fun a b => ∀ g : G, f (g.val a) = f (g.val b)
    iseqv := ⟨fun _ _ => rfl,fun h g => (h g).symm,fun h k g => (h g).trans (k g)⟩ }
  have hE : Preserves G E := by
    intro k a b h g
    exact h (g*k)
  rcases hG.2 E hE with h | h
  · by_contra! hn
    exact hxy (h x y hn)
  · obtain ⟨a,b,hab⟩ := hf
    exact (hab (h a b (1:G))).elim

theorem cross_minimum_rank {M : Submonoid (Function.End Q)}
    {G : Subgroup (Equiv.Perm Q)} {r : ℕ}
    (hM : Inside G M) (hG : Primitive G) (hr : MinNonconstantRank M r)
    {p q : M} (hp : mapRank p.val = r) (hq : mapRank q.val = r) :
    ∃ s : M, mapRank s.val = r ∧
      im s.val = im q.val ∧
      ∀ x y : Q, s.val x = s.val y ↔ p.val x = p.val y := by
  obtain ⟨x,y,hxy⟩ := (rank_ge_two_iff p.val).mp (by simpa only [hp] using hr.1)
  have hq' := (rank_ge_two_iff q.val).mp (by simpa only [hq] using hr.1)
  obtain ⟨g,hg⟩ := separate_in_primitive_orbit hG q.val hq' hxy
  let a : M := ⟨(g.val : Q → Q),hM ⟨g,rfl⟩⟩
  let s := q*(a*p)
  have hsmall : 2 ≤ mapRank s.val := (rank_ge_two_iff s.val).mpr ⟨x,y,hg⟩
  have hrank := hr.2.2 s hsmall
  have hqp : mapRank s.val ≤ mapRank q.val := rank_mul_le_left _ _
  have hpp : mapRank s.val ≤ mapRank p.val := by
    change mapRank (q.val * (a.val * p.val)) ≤ mapRank p.val
    rw [← mul_assoc]
    exact rank_mul_le_right _ _
  have hs : mapRank s.val = r := le_antisymm (by simpa only [hq] using hqp) hrank
  refine ⟨s,hs,same_image_of_rank_eq_left (hs.trans hq.symm),fun x y => ?_⟩
  show (q.val * (a.val * p.val)) x = (q.val * (a.val * p.val)) y ↔ p.val x = p.val y
  rw [← mul_assoc]
  apply same_kernel_of_rank_eq_right
  rw [mul_assoc]
  exact hs.trans hp.symm

end TruthMines.EDSUnitRigidity
