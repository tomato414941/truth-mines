module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Set.Card

/-!
# An involution with centralizer of order two

Such an involution has conjugacy class J of size half the group.
Products of two members of J lie outside J. Thus multiplication by
a member interchanges J and its complement. The complement is an
abelian subgroup inverted by the involution.
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] {j : G}

omit [Finite G] in
private theorem conj_square (hj : j*j = 1) {x : G} (hx : x ∈ conjugatesOf j) :
    x*x = 1 := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hx
  change MulAut.conj g j * MulAut.conj g j = _
  rw [← map_mul,hj,map_one]

omit [Finite G] in
private theorem conj_ne (hn : j ≠ 1) {x : G} (hx : x ∈ conjugatesOf j) : x ≠ 1 := by
  obtain ⟨g,rfl⟩ := isConj_iff.mp hx
  exact (map_ne_one_iff (MulAut.conj g) (MulAut.conj g).injective).mpr hn

omit [Finite G] in
private theorem disjoint_products (hj : j*j = 1) (hn : j ≠ 1)
    (hc : ∀ x : G, Commute j x → x = 1 ∨ x = j) {a b : G}
    (ha : a ∈ conjugatesOf j) (hb : b ∈ conjugatesOf j) : a*b ∉ conjugatesOf j := by
  intro hab
  have he := mul_eq_one_iff_eq_inv.mp (conj_square hj hab)
  rw [mul_inv_rev, ← mul_eq_one_iff_eq_inv.mp (conj_square hj hb),
    ← mul_eq_one_iff_eq_inv.mp (conj_square hj ha)] at he
  have he : Commute a b := he
  obtain ⟨g,hg⟩ := isConj_iff.mp ha
  let e := (MulAut.conj g).symm
  have hu : e a = j := by rw [show e = (MulAut.conj g).symm from rfl, MulEquiv.symm_apply_eq]; exact hg.symm
  have hv := he.map e
  rw [hu] at hv
  rcases hc _ hv with h|h
  · exact conj_ne hn hb ((map_eq_one_iff e e.injective).mp h)
  · have := e.injective (h.trans hu.symm)
    exact conj_ne hn hab (by rw [this]; exact conj_square hj ha)

theorem small_centralizer (hj : j*j = 1) (hn : j ≠ 1)
    (hc : ∀ x : G, Commute j x → x = 1 ∨ x = j) :
    ∃ R : Subgroup G, 2 * Nat.card R = Nat.card G ∧
      (∀ a ∈ R, ∀ b ∈ R, Commute a b) ∧ (∀ a ∈ R, j*a = a⁻¹*j) ∧ j ∉ R := by
  let J := conjugatesOf j
  have hJ : 2 * J.ncard = Nat.card G := by
    have hh : Nat.card (Subgroup.centralizer ({j} : Set G)) = 2 := by
      change Nat.card (↥(Subgroup.centralizer ({j} : Set G) : Set G)) = 2
      rw [Nat.card_coe_set_eq, Set.ncard_eq_two]
      refine ⟨1,j,hn.symm,?_⟩
      ext x
      simp only [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun h => hc x h.symm, fun h => by rcases h with rfl|rfl <;> simp⟩
    rw [← Subgroup.index_centralizer_eq_ncard, ← hh, Subgroup.card_mul_index]
  have hs : (Jᶜ).ncard = J.ncard := by rw [Set.ncard_compl]; omega
  have hp (x : G) (hx : x ∈ Jᶜ) : j*x ∈ J := by
    have he : (j * ·) '' J = Jᶜ := by
      refine Set.eq_of_subset_of_ncard_le ?_ ?_
      · rintro _ ⟨y,hy,rfl⟩
        exact disjoint_products hj hn hc (IsConj.refl j) hy
      · rw [hs]
        exact Set.ncard_le_ncard_of_injOn (j * ·) (fun y hy => ⟨y,hy,rfl⟩)
          (mul_right_injective j).injOn
    rw [← he] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    rwa [← mul_assoc,hj,one_mul]
  have hr (x : G) (hx : x ∈ Jᶜ) : j*x = x⁻¹*j := by
    rw [mul_eq_one_iff_eq_inv.mp (conj_square hj (hp x hx)), mul_inv_rev,
      ← mul_eq_one_iff_eq_inv.mp hj]
  have hi {x : G} (hx : x ∈ Jᶜ) : x⁻¹ ∈ Jᶜ := by
    intro he
    have hh := mul_eq_one_iff_eq_inv.mp (conj_square hj he)
    rw [inv_inv] at hh
    exact hx (hh ▸ he)
  let R : Subgroup G :=
    { carrier := Jᶜ
      one_mem' := fun h => conj_ne hn h rfl
      mul_mem' := by
        intro a b ha hb
        have h := hp _ (hi ha)
        rw [hr _ (hi ha),inv_inv] at h
        have := disjoint_products hj hn hc h (hp _ hb)
        rwa [mul_assoc, ← mul_assoc j j, hj, one_mul] at this
      inv_mem' := hi }
  refine ⟨R,?_,?_,hr, fun h => h (IsConj.refl j)⟩
  · change 2 * Nat.card (↥(Jᶜ : Set G)) = _
    rw [Nat.card_coe_set_eq]
    rw [hs,hJ]
  · intro a ha b hb
    have h := hr (a*b) (R.mul_mem ha hb)
    rw [← mul_assoc, hr _ ha, mul_assoc, hr _ hb, ← mul_assoc,mul_inv_rev] at h
    exact inv_injective (by rw [mul_inv_rev, mul_inv_rev]; exact (mul_right_cancel h).symm)

end TruthMines.ZetaMultiplicity
