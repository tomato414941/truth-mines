module

public import TruthMines.GenericCubics.Scales

/-! Count exceptional samples and bound their rational descriptions on any fixed initial range of scales. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (residue_count count)

variable {L X M q r D R B t : ℕ} [NeZero L]

lemma numerator_count (q r D : ℕ) {S : Finset (ZMod L)}
    (h : ∀ k ∈ S, (residual k q r).natAbs ≤ D) :
    q * #S ≤ q + 2*D := by
  have hi : Set.InjOn (fun k : ZMod L ↦ (k.val:ℤ)) S :=
    fun k _ l _ he ↦ ZMod.val_injective _ ((Nat.cast_injective (R := ℤ)) he)
  rw [← card_image_of_injOn hi]
  have hc := residue_count (q := 1) (j := q) (D := 2*D)
    (s := S.image fun k ↦ (k.val:ℤ)) (fun _ _ _ _ ↦ Subsingleton.elim _ _) (by
      intro x hx y hy
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
      have := h k hk
      have := h l hl
      rw [show (q:ℤ) * (k.val - (l.val:ℤ)) = residual k q r - residual l q r by
        unfold residual; ring]
      omega)
  simpa only [one_mul] using hc

lemma denominator_count (hq : 0 < q) {S : Finset (ZMod L)}
    (h : ∀ k ∈ S, ∃ r ≤ q, (residual k q r).natAbs ≤ D) :
    #S ≤ 2*(q+2*D) := by
  choose! f hf he using h
  have hh : #S ≤ (q+2*D)/q * #(range (q+1)) := by
    apply count f (fun k hk ↦ mem_range.mpr (Nat.lt_succ_iff.mpr (hf k hk)))
    intro r _ s hs hr
    rw [Nat.le_div_iff_mul_le hq,mul_comm]
    exact numerator_count q r D (fun k hk ↦ by rw [← hr k hk]; exact he _ (hs hk))
  rw [card_range] at hh
  apply hh.trans
  calc
    _ ≤ (q+2*D)/q * (2*q) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((q+2*D)/q*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)

lemma known_count {S : Finset (ZMod L)} (h : ∀ k ∈ S, Known k R D) :
    #S ≤ 2*(R+2*D)*(R+1) := by
  have he (k) (hk : k ∈ S) :
      ∃ q, 0 < q ∧ q ≤ R ∧ ∃ r ≤ q, (residual k q r).natAbs ≤ D := by
    obtain ⟨q,r,hq,hq',hr,hd⟩ := h k hk
    exact ⟨q,hq,hq',r,hr,hd⟩
  choose! f hf hf' hh using he
  rw [← card_range (R+1)]
  apply count f (fun k hk ↦ mem_range.mpr (Nat.lt_succ_iff.mpr (hf' k hk)))
  intro q hq s hs heq
  by_cases hn : s.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨k,hk⟩ := hn
  have hp := hf _ (hs hk)
  rw [heq _ hk] at hp
  apply (denominator_count (D := D) hp (S := s) (fun l hl ↦ by
    rw [← heq l hl]; exact hh _ (hs hl))).trans
  have := mem_range.mp hq
  omega

def budget (M B : ℕ) := 4096*M*B^3 + 4*(1+2*B)

omit [NeZero L] in
lemma short_period (p : Period X (M*X^2) L) (h : X^2 < B*(t^2)^29) :
    L ≤ budget M B * t^87 := by
  have hx : X ≤ B*t^29 := by
    by_contra! h'
    have hb : 0 < B := Nat.pos_of_ne_zero (fun he ↦ by rw [he,zero_mul] at h; omega)
    have hh := Nat.pow_lt_pow_left h' (show 2 ≠ 0 by decide)
    rw [mul_pow,← pow_mul,mul_comm 29 2,pow_mul] at hh
    exact hh.not_ge (h.le.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)))
  calc
    _ = 4096*M*X^3 := by rw [p.eq]; ring
    _ ≤ 4096*M*(B*t^29)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
    _ = 4096*M*B^3*t^87 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

lemma exceptional_count (p : Period X (M*X^2) L) (ht : 0 < t)
    {S : Finset (ZMod L)} (h : ∀ k ∈ S, Exceptional B X (t^2) k) :
    #S ≤ budget M B * t^87 := by
  by_cases hx : X^2 < B*(t^2)^29
  · exact (card_le_univ _).trans ((ZMod.card L).le.trans (short_period p hx))
  apply (known_count (fun k hk ↦ (h k hk).resolve_left hx)).trans
  have h1 := Nat.pow_le_pow_right (pow_pos ht 2) (show 11 ≤ 30 by decide)
  calc
    _ ≤ 2*((t^2)^30 + 2*(B*(t^2)^30))*((t^2)^11+(t^2)^11) := by
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _))
        (Nat.add_le_add_left (pow_pos (pow_pos ht 2) 11) _)
    _ = 4*(1+2*B)*t^82 := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right ht (by decide))

lemma exceptional_known (p : Period X (M*X^2) L) (ht : 0 < t)
    {k : ZMod L} (h : Exceptional B X (t^2) k) :
    Known k (budget M B * t^87) (budget M B * t^87) := by
  rcases h with hx|⟨q,r,hq,hq',hr,hd⟩
  · refine ⟨L,k.val,p.l,short_period p hx,k.val_lt.le,?_⟩
    rw [residual,mul_comm,sub_self]; simp
  have hb : 1 ≤ budget M B ∧ B ≤ budget M B := by unfold budget; omega
  rw [← pow_mul] at hq' hd
  refine ⟨q,r,hq,hq'.trans ?_,hr,hd.trans ?_⟩
  · exact (Nat.pow_le_pow_right ht (by decide : 2*11 ≤ 87)).trans
      (Nat.le_mul_of_pos_left _ hb.1)
  exact Nat.mul_le_mul hb.2 (Nat.pow_le_pow_right ht (by decide))

end TruthMines.GenericCubics
