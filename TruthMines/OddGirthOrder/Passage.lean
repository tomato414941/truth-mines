module

public import TruthMines.OddGirthOrder.Layer
public import TruthMines.OddGirthOrder.Window

/-!
# Excluding runs near a changed ball

In a ball of radius 2t the reference run accounts for all but 3m
vertices of the original deletion set. Only indices to the left or
right of the deleted interval can survive. A sufficiently long new run
would have to pass between the two sides.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {S T : Finset V}
    {b : V → Bool} {g : ℕ → V} {x : V}

namespace Patch

variable (P : Patch G S b m x) (H : Small G S b m)
include P H

local notation "c₀" => 2000*m
local notation "u₀" => P.ref (1780*m)
local notation "v₀" => P.ref (2220*m)

private lemma extra {t : ℕ} (ht : t ≤ 220*m) :
    ((S ∩ disk G x (2*t)) \ ((Icc (c₀-t) (c₀+t)).image P.ref)).card ≤ 3*m := by
  have hin : (Icc (c₀-t) (c₀+t)).image P.ref ⊆ S ∩ disk G x (2*t) := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    have := mem_Icc.mp hi
    refine mem_inter.mpr ⟨P.run.mem i, mem_disk.mpr ?_⟩
    have hd := P.run.dist_of_interval (i := 2000*m) (j := i) (r := t) (by omega) (by omega)
    rwa [P.center] at hd
  rw [card_sdiff_of_subset hin, P.run.card_image (by omega)]
  have hr : Rich G S (1000*m) x := P.center ▸ P.run.rich (n := c₀) (by omega)
  have := H.sparse hr (j := 2*t) (by omega)
  omega

lemma no_passage (hg : Run G T (1000*m) g)
    {t s z : ℕ} (hl : 15*m ≤ t) (ht : t ≤ 220*m)
    (hlen : z ≤ s+1000*m) (D : Finset V) (hd : D ⊆ P.removed)
    (hsize : t-15*m+1 + 3*m + D.card < z+1-s)
    (hwin : ∀ l, s ≤ l → l ≤ z → g l ∈ disk G x (2*t) ∧
      ((g l ∈ S ∧ g l ∉ disk G x P.radius) ∨ g l ∈ D)) : False := by
  let A := (Icc (c₀-t) (c₀-15*m)).image P.ref
  let B := (Icc (c₀+15*m) (c₀+t)).image P.ref
  let E := (S ∩ disk G x (2*t)) \ ((Icc (c₀-t) (c₀+t)).image P.ref)
  have he : E.card ≤ 3*m := P.extra H ht
  have hw := (card_union_le E D).trans (Nat.add_le_add_right he D.card)
  have hd' := (card_le_card hd).trans P.size
  have ha : A.card ≤ t-15*m+1 := by
    unfold A
    rw [P.run.card_image (by omega)]
    omega
  have hb : B.card ≤ t-15*m+1 := by
    unfold B
    rw [P.run.card_image (by omega)]
    omega
  have hfew : ((E ∪ D) ∩ lens G m P.ref).card ≤ 5*m := by
    have hsub : (E ∪ D) ∩ lens G m P.ref ⊆ E ∪ (P.removed ∩ lens G m P.ref) := by
      intro w hw'
      obtain ⟨h₁, h₂⟩ := mem_inter.mp hw'
      rcases mem_union.mp h₁ with h | h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_inter.mpr ⟨hd h, h₂⟩)
    have := (card_le_card hsub).trans (card_union_le _ _)
    have := P.few
    omega
  refine no_window (A := A) (B := B) (W := E ∪ D) hg H.scale H.conn
    (H.separated P.run) ?_ ?_ (by omega) hfew hlen (by omega) (by omega) ?_
  · intro w hw'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw'
    have := mem_Icc.mp hi
    exact (P.run.dist_of_interval (r := 205*m) (by omega) (by omega)).trans (by omega)
  · intro w hw'
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw'
    have := mem_Icc.mp hi
    exact (P.run.dist_of_interval (r := 205*m) (by omega) (by omega)).trans (by omega)
  · intro l h₁ h₂
    obtain ⟨hlx, hold | hnew⟩ := hwin l h₁ h₂
    · by_cases h : g l ∈ (Icc (c₀-t) (c₀+t)).image P.ref
      · obtain ⟨i, hi, eq⟩ := mem_image.mp h
        have := mem_Icc.mp hi
        by_cases hleft : i ≤ c₀-15*m
        · exact .inl (mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, hleft⟩, eq⟩)
        by_cases hright : c₀+15*m ≤ i
        · exact .inr (.inl (mem_image.mpr ⟨i, mem_Icc.mpr ⟨hright, by omega⟩, eq⟩))
        apply (hold.2 _).elim
        apply mem_disk.mpr
        have hd := P.run.dist_of_interval (i := 2000*m) (j := i) (r := 15*m) (by omega) (by omega)
        rw [P.center, eq] at hd
        exact hd.trans (by have := P.lo; omega)
      · exact .inr (.inr (mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hold.1, hlx⟩, h⟩)))
    · exact .inr (.inr (mem_union_right _ hnew))

end Patch

end TruthMines.OddGirthOrder
