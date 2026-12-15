module

public import TruthMines.OddGirthOrder.Overlap
import Mathlib.Tactic.Linarith

/-!
# Choosing a layer for the exchange

Attach weight two to vertices in the overlap and weight one elsewhere.
The excess growth bound selects a layer which is cheap to exchange and
has only a few vertices in the overlap.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.OddGirthOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {m : ℕ} {S : Finset V}
    {b : V → Bool} {f : ℕ → V} {x : V}

def Center (G : SimpleGraph V) (S : Finset V) (m : ℕ) (x : V) : Prop :=
  ∃ f, Run G S (1000*m) f ∧ f (2000*m) = x

def lens (G : SimpleGraph V) (m : ℕ) (f : ℕ → V) : Finset V :=
  disk G (f (1780*m)) (470*m) ∩ disk G (f (2220*m)) (470*m)

/-- A local exchange at x, witnessed by a reference run. -/
structure Patch (G : SimpleGraph V) (S : Finset V) (b : V → Bool) (m : ℕ) (x : V) where
  ref : ℕ → V
  run : Run G S (1000*m) ref
  center : ref (2000*m) = x
  radius : ℕ
  lo : 30*m ≤ radius
  hi : radius < 38*m
  removed : Finset V
  near : removed ⊆ disk G x (38*m)
  size : removed.card ≤ 39*m
  few : (removed ∩ lens G m ref).card ≤ 2*m
  change : Exchange G S b (disk G x radius) removed

namespace Small

variable (H : Small G S b m) (hf : Run G S (1000*m) f)
include H

include hf in
private lemma good_layer :
    ∃ j, 30*m ≤ j ∧ j < 38*m ∧
      (disk G (f (2000*m)) (j+1) \ disk G (f (2000*m)) j).card +
        ((disk G (f (2000*m)) (j+1) \ disk G (f (2000*m)) j) ∩ lens G m f).card ≤ 2*(j+m) := by
  let L := lens G m f
  let B (r : ℕ) := disk G (f (2000*m)) r
  let g (r : ℕ) := (B r).card + (B r ∩ L).card
  have hm := H.scale
  by_contra! h
  have grow := growth (g := g) 1 m (p := 30*m) (q := 38*m) (by omega) (by
    intro j hj hj'
    have h₀ : B j ⊆ B (j+1) := disk_mono _ (by omega)
    have h₁ : B j ∩ L ⊆ B (j+1) ∩ L := inter_subset_inter_right h₀
    have h₂ : (B (j+1) \ B j) ∩ L = (B (j+1) ∩ L) \ (B j ∩ L) := by
      ext z
      simp only [mem_sdiff, mem_inter]
      tauto
    have h₃ : 2*(j+m) < (B (j+1) \ B j).card + ((B (j+1) \ B j) ∩ L).card :=
      h j hj hj'
    rw [h₂, card_sdiff_of_subset h₀, card_sdiff_of_subset h₁] at h₃
    have := card_le_card h₀
    have := card_le_card h₁
    unfold g
    omega)
  have hc : B (30*m) ⊆ L := by
    simpa [B, L, lens, show 30*m+440*m = 470*m by omega] using H.central_subset hf (30*m)
  have hL : L.card ≤ (B (30*m)).card + 9*m^2 := by
    simpa [B, L, lens, show 30*m+440*m = 470*m by omega] using
      H.overlap_bound hf (n := 30*m) le_rfl
  have hlo : (30*m)^2 ≤ (B (30*m)).card + 30*m :=
    H.ball_lower (hf.rich (by omega)) (by omega)
  have hhi : (B (38*m)).card + 38*m ≤ (38*m)^2 + 4*m^2 :=
    H.ball_upper (hf.rich (by omega)) (by omega)
  have hh : (B (38*m) ∩ L).card ≤ L.card := card_le_card inter_subset_right
  unfold g at grow
  rw [inter_eq_left.mpr hc] at grow
  nlinarith only [grow, hlo, hhi, hh, hL, hm]

theorem patch (hx : Center G S m x) : Nonempty (Patch G S b m x) := by
  obtain ⟨f, hf, rfl⟩ := hx
  obtain ⟨j, hj, hj', hl⟩ := H.good_layer hf
  let I := disk G (f (2000*m)) j
  let U := disk G (f (2000*m)) (j+1)
  have hi : I ⊆ U := disk_mono _ (Nat.le_succ j)
  obtain ⟨D, hs, hd, he⟩ := exists_exchange H.conn H.long S b I U (f (2000*m)) hi
    (fun z hz ↦ (mem_disk.mp hz).trans (by omega)) (fun _ _ e hy ↦ disk_step H.conn e hy)
  have hm := H.scale
  have h₁ : 2*j ≤ (U \ I).card := by
    have hg := H.ball_cost (f (2000*m)) (j := j) (by omega)
    have hr := hf.rich (n := 2000*m) (by omega) j (by omega)
    rw [card_sdiff_of_subset hi]
    unfold I U
    omega
  have h₂ : ((U \ I) \ S).card ≤ (U \ I).card := card_le_card sdiff_subset
  have h₃ : (U \ I).card + ((U \ I) ∩ lens G m f).card ≤ 2*(j+m) := hl
  have h₄ : D ⊆ U \ I := hs.trans sdiff_subset
  refine ⟨⟨f, hf, rfl, j, hj, hj', D, ?_, by omega, ?_, he⟩⟩
  · exact h₄.trans (sdiff_subset.trans (disk_mono _ (by omega)))
  · have hh : (D ∩ lens G m f).card ≤ ((U \ I) ∩ lens G m f).card :=
      card_le_card (inter_subset_inter_right h₄)
    omega

end Small

end TruthMines.OddGirthOrder
