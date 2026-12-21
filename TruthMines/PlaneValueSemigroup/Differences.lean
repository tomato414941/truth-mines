import TruthMines.PlaneValueSemigroup.Defs

/-!
# Commuting differences of the indicator of a leading semigroup

All calculations take place in the nonnegative lattice. We evaluate a
translated indicator by asking for a preimage under addition.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup.Frame

open scoped Classical

variable {S : Set Exp} {B C : Finset Exp} {u v M w t N : Exp}

private def hit (A : Set Exp) (z x : Exp) : ℤ :=
  if ∃ y ∈ A, z = y + x then 1 else 0

private def strip (B : Finset Exp) (v : Exp) : Set Exp :=
  {z | ∃ b ∈ B, ∃ j : ℕ, z = b + j • v}

private theorem difference {A : Set Exp}
    (cover : ∀ y, y ∈ S ↔ y ∈ A ∨ ∃ d ∈ S, y = d + u)
    (sep : ∀ d ∈ S, d + u ∉ A) (z x : Exp) :
    hit A z x = hit S z x - hit S z (u + x) := by
  have he : (∃ y ∈ S, z = y + x) ↔
      (∃ y ∈ A, z = y + x) ∨ (∃ y ∈ S, z = y + (u + x)) := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (cover y).mp hy with h | ⟨d, hd, rfl⟩
      · exact .inl ⟨_, h, rfl⟩
      · exact .inr ⟨_, hd, add_assoc _ _ _⟩
    · rintro (⟨y, hy, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨_, (cover _).mpr (.inl hy), rfl⟩
      · exact ⟨_, (cover _).mpr (.inr ⟨_, hd, rfl⟩), (add_assoc _ _ _).symm⟩
  have hd : (∃ y ∈ A, z = y + x) → ¬∃ y ∈ S, z = y + (u + x) := by
    rintro ⟨y, hy, rfl⟩ ⟨d, hd, eq⟩
    rw [← add_assoc] at eq
    exact sep d hd ((add_right_cancel eq) ▸ hy)
  unfold hit
  rw [he]
  by_cases h : ∃ y ∈ A, z = y + x
  · simp [h, hd h]
  · simp [h]

private theorem strip_diff (f : Frame S u v B M) (z x : Exp) :
    hit (strip B v) z x = hit S z x - hit S z (u + x) := by
  apply difference
  · intro y
    rw [f.cover]
    constructor
    · rintro ⟨b, hb, i, j, rfl⟩
      cases i with
      | zero => exact .inl ⟨b, hb, j, by simp⟩
      | succ i =>
        refine .inr ⟨_, (f.cover _).mpr ⟨b, hb, i, j, rfl⟩, ?_⟩
        rw [succ_nsmul, ← add_assoc, add_right_comm _ u]
    · rintro (⟨b, hb, j, rfl⟩ | ⟨d, hd, rfl⟩)
      · exact ⟨b, hb, 0, j, by simp⟩
      · obtain ⟨b, hb, i, j, rfl⟩ := (f.cover d).mp hd
        exact ⟨b, hb, i+1, j, by rw [succ_nsmul, ← add_assoc, add_right_comm _ u]⟩
  · intro d hd
    obtain ⟨b, hb, i, j, rfl⟩ := (f.cover d).mp hd
    rintro ⟨c, hc, k, eq⟩
    have h : b + (i+1) • u + j • v = c + (0 : ℕ) • u + k • v := by
      rw [succ_nsmul, ← add_assoc, add_right_comm _ u, eq, zero_smul, add_zero]
    exact Nat.succ_ne_zero i (f.unique b hb c hc _ _ _ _ h).2.1

private theorem offset_diff (f : Frame S u v B M) (z x : Exp) :
    hit B z x = hit (strip B v) z x - hit (strip B v) z (v + x) := by
  apply difference
  · intro y
    constructor
    · rintro ⟨b, hb, j, rfl⟩
      cases j with
      | zero => exact .inl (by simpa using hb)
      | succ j => exact .inr ⟨_, ⟨b, hb, j, rfl⟩, by rw [succ_nsmul, add_assoc]⟩
    · rintro (hy | ⟨d, hd, rfl⟩)
      · exact ⟨y, hy, 0, by simp⟩
      · obtain ⟨b, hb, j, rfl⟩ := hd
        exact ⟨b, hb, j+1, by rw [succ_nsmul, add_assoc]⟩
  · rintro _ ⟨b, hb, j, rfl⟩ hc
    let c := b + j • v + v
    have he : b + (0 : ℕ) • u + (j+1) • v = c + (0 : ℕ) • u + (0 : ℕ) • v := by
      simp [c, succ_nsmul, add_assoc]
    exact Nat.succ_ne_zero j (f.unique b hb c hc _ _ _ _ he).2.2

private theorem commute (f : Frame S u v B M) (g : Frame S w t C N) (z : Exp) :
    hit B z 0 - hit B z w - (hit B z t - hit B z (w+t)) =
      hit C z 0 - hit C z u - (hit C z v - hit C z (u+v)) := by
  simp only [offset_diff f, offset_diff g, strip_diff f, strip_diff g,
    add_zero, add_comm, add_left_comm]
  ring

private theorem miss (f : Frame S u v B M) {z x : Exp} (hne : ¬ z ≤ M + x) :
    hit B z x = 0 := by
  apply ite_eq_right
  rintro ⟨y, hy, rfl⟩
  exact hne (add_le_add_left (f.greatest.2 hy) _)

theorem left_ne (f : Frame S u v B M) : u ≠ 0 := by
  intro h
  have := f.transverse
  simp [h] at this

theorem right_ne (f : Frame S u v B M) : v ≠ 0 := by
  intro h
  have := f.transverse
  simp [h] at this

private theorem shift_le (f : Frame S u v B M) (g : Frame S w t C N) :
    M + (w+t) ≤ N + (u+v) := by
  by_contra hn
  have h := commute f g (M + (w+t))
  have hw : w < w + t := lt_add_of_pos_right _ (lt_of_le_of_ne (by simp) g.right_ne.symm)
  have ht : t < w + t := lt_add_of_pos_left _ (lt_of_le_of_ne (by simp) g.left_ne.symm)
  have hz : (0 : Exp) < w + t := lt_of_le_of_lt (by simp) hw
  have htop : hit B (M + (w+t)) (w+t) = 1 := ite_eq_left ⟨M, f.greatest.1, rfl⟩
  have fou : ∀ x ≤ u+v, hit C (M + (w+t)) x = 0 :=
    fun x hx => miss g (fun he => hn (he.trans (add_le_add_right hx _)))
  rw [miss f (add_lt_add_right hz M).not_ge,
    miss f (add_lt_add_right hw M).not_ge, miss f (add_lt_add_right ht M).not_ge, htop,
    fou 0 (by simp), fou u (le_add_of_nonneg_right (by simp)),
    fou v (le_add_of_nonneg_left (by simp)), fou _ le_rfl] at h
  norm_num at h

/-- Uniqueness of the shift, formulated without subtraction of exponents. -/
theorem invariant (f : Frame S u v B M) (g : Frame S w t C N) :
    M + (w+t) = N + (u+v) :=
  le_antisymm (shift_le f g) (shift_le g f)

end TruthMines.PlaneValueSemigroup.Frame
