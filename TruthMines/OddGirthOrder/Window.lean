module

public import TruthMines.OddGirthOrder.Growth

/-!
# A short passage between two groups of vertices

An interval of a run is covered by two small groups and a set W of
exceptional vertices. Passing between the groups in too few steps
forces too many vertices of W to lie in the overlap of two balls.
-/

@[expose] public noncomputable section

open SimpleGraph Finset
open scoped Classical

namespace TruthMines.OddGirthOrder

variable {V : Type*} {G : SimpleGraph V} {m : ℕ} {S : Finset V}
    {g : ℕ → V} {s z : ℕ} {A B W : Finset V}

private def Opposite (A B : Finset V) (x y : V) : Prop :=
  (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A)

private lemma closest_pair
    (he : ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j))
    (hall : ∀ l, s ≤ l → l ≤ z → g l ∈ A ∨ g l ∈ B ∨ g l ∈ W) :
    ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j) ∧
      ∀ l, i < l → l < j → g l ∈ W := by
  have hn : ∃ n, ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j) ∧ j-i = n := by
    obtain ⟨i, j, h⟩ := he
    exact ⟨_, i, j, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩
  obtain ⟨i, j, hsi, hij, hjz, hop, hj⟩ := Nat.find_spec hn
  refine ⟨i, j, hsi, hij, hjz, hop, ?_⟩
  intro l hil hlj
  have hp : ¬Opposite A B (g i) (g l) := by
    intro h
    have := Nat.find_min' hn ⟨i, l, hsi, hil, by omega, h, rfl⟩
    omega
  have hq : ¬Opposite A B (g l) (g j) := by
    intro h
    have := Nat.find_min' hn ⟨l, j, by omega, hlj, hjz, h, rfl⟩
    omega
  have := hall l (by omega) (by omega)
  unfold Opposite at *
  tauto

variable [Fintype V] {u v : V}

private lemma passage (hg : Run G S (1000*m) g) (hm : 10000 ≤ m) (hG : G.Connected)
    (huv : 870*m ≤ G.dist u v)
    (hw : W.card ≤ 42*m)
    (hfew : (W ∩ (disk G u (470*m) ∩ disk G v (470*m))).card ≤ 5*m)
    {i j : ℕ} (hij : i < j) (hlen : j ≤ i+1000*m)
    (hu : G.dist u (g i) ≤ 410*m) (hv : G.dist v (g j) ≤ 410*m)
    (hall : ∀ l, i < l → l < j → g l ∈ W) : False := by
  have hgap : i+25*m ≤ j := by
    have h₁ := hG.dist_triangle (u := u) (v := g i) (w := v)
    have h₂ := hG.dist_triangle (u := g i) (v := g j) (w := v)
    rw [dist_comm (u := g j)] at h₂
    have := hg.step i j hij.le
    omega
  have hshort : j ≤ i+42*m+1 := by
    have := hg.card_le (a := i+1) (z := j-1) (by omega) (U := W)
      (fun l hl hl' ↦ hall l (by omega) (by omega))
    omega
  have hh := hg.card_le (a := i+13*m) (z := i+21*m) (by omega)
    (U := W ∩ (disk G u (470*m) ∩ disk G v (470*m))) (by
      intro l hl hl'
      refine mem_inter.mpr ⟨hall l (by omega) (by omega), mem_inter.mpr
        ⟨mem_disk.mpr ?_, mem_disk.mpr ?_⟩⟩
      · have := hg.step i l (by omega)
        exact (hG.dist_triangle (v := g i)).trans (by omega)
      · have := hg.step l j (by omega)
        rw [dist_comm] at this
        exact (hG.dist_triangle (v := g j)).trans (by omega))
  omega

lemma no_window (hg : Run G S (1000*m) g) (hm : 10000 ≤ m) (hG : G.Connected)
    (huv : 870*m ≤ G.dist u v)
    (ha : ∀ x ∈ A, G.dist u x ≤ 410*m) (hb : ∀ x ∈ B, G.dist v x ≤ 410*m)
    (hw : W.card ≤ 42*m)
    (hfew : (W ∩ (disk G u (470*m) ∩ disk G v (470*m))).card ≤ 5*m)
    (hlen : z ≤ s+1000*m)
    (hsa : A.card + W.card < z+1-s) (hsb : B.card + W.card < z+1-s)
    (hall : ∀ l, s ≤ l → l ≤ z → g l ∈ A ∨ g l ∈ B ∨ g l ∈ W) : False := by
  have ha' : ∃ i, s ≤ i ∧ i ≤ z ∧ g i ∈ A := by
    by_contra! h
    apply hsb.not_ge
    apply (hg.card_le hlen (U := B ∪ W) ?_).trans (card_union_le _ _)
    intro l hl hl'
    exact mem_union.mpr ((hall l hl hl').resolve_left (h l hl hl'))
  have hb' : ∃ j, s ≤ j ∧ j ≤ z ∧ g j ∈ B := by
    by_contra! h
    apply hsa.not_ge
    apply (hg.card_le hlen (U := A ∪ W) ?_).trans (card_union_le _ _)
    intro l hl hl'
    exact mem_union.mpr ((hall l hl hl').imp_right fun hh ↦ hh.resolve_left (h l hl hl'))
  have h₀ : ∃ i j, s ≤ i ∧ i < j ∧ j ≤ z ∧ Opposite A B (g i) (g j) := by
    obtain ⟨i, hi, hi', hiA⟩ := ha'
    obtain ⟨j, hj, hj', hjB⟩ := hb'
    rcases lt_trichotomy i j with h | rfl | h
    · exact ⟨i, j, hi, h, hj', .inl ⟨hiA, hjB⟩⟩
    · have h₁ := hG.dist_triangle (u := u) (v := g i) (w := v)
      have := ha _ hiA
      have := hb _ hjB
      rw [dist_comm (u := g i)] at h₁
      omega
    · exact ⟨j, i, hj, h, hi', .inr ⟨hjB, hiA⟩⟩
  obtain ⟨i, j, hsi, hij, hjz, hop, hgap⟩ := closest_pair h₀ hall
  rcases hop with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact passage hg hm hG huv hw hfew hij (by omega) (ha _ hi) (hb _ hj) hgap
  · rw [dist_comm] at huv
    rw [inter_comm (disk G u (470*m))] at hfew
    exact passage hg hm hG huv hw hfew hij (by omega) (hb _ hi) (ha _ hj) hgap

end TruthMines.OddGirthOrder
