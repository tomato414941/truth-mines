import TruthMines.PlaneValueSemigroup.Gap

/-!
# The minimum at the degree of the first input

The residue block has width at least `d - g`. Combined with the exact jump,
this supplies a lower bound independent of the number of cancellations and
a strict gap for any proper Keller image.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture MonomialOrder

variable {K : Type*} [Field K] {P Q : Plane K}

theorem Block.width {d g r : ℕ} {s : ℕ → ℕ} (b : Block d g r s) :
    d ≤ s (r-1) + g := by
  have hg : g ∣ d := ⟨r, by rw [mul_comm, b.size]⟩
  obtain ⟨i, hi, he⟩ := b.lower (Nat.dvd_sub hg (dvd_refl g))
  have h : d - g ≤ s i := by
    change s i % d = (d - g) % d at he
    rw [Nat.mod_eq_of_lt (Nat.sub_lt b.dpos b.gpos)] at he
    rw [← he]
    exact Nat.mod_le _ _
  have := h.trans (b.top _ hi)
  omega

theorem unit_univ : UnitShift Set.univ := by
  refine ⟨xyExp 1 0, xyExp 0 1, {0}, 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro z
    refine iff_of_true (Set.mem_univ _) ⟨0, by simp, z 0, z 1, ?_⟩
    ext i
    fin_cases i <;> simp
  · intro b hb c hc i j k l h
    simp only [Finset.mem_singleton] at hb hc
    subst b c
    exact ⟨rfl, by simpa using DFunLike.congr_fun h 0, by simpa using DFunLike.congr_fun h 1⟩
  · ext i
    fin_cases i <;> simp

namespace Terminal

variable (D : Terminal degLex P Q)

theorem apos : 0 < Finsupp.degree D.a :=
  Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp D.ray.ne)

theorem vpos : 0 < Finsupp.degree D.v :=
  Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp D.frame.right_ne)

theorem exact_m :
    minDegree P Q P.totalDegree = D.g * Finsupp.degree D.a * Finsupp.degree D.v := by
  rw [D.minimum, D.blocks_count, pivot, Nat.mul_mod_left, Nat.mul_div_cancel _ D.rows.rpos,
    D.pivot_zero, zero_add, map_nsmul, smul_eq_mul]

theorem exact_prev :
    minDegree P Q (P.totalDegree-1) =
      D.s (D.r-1) * Finsupp.degree D.a +
        (D.g * Finsupp.degree D.a - 1) * Finsupp.degree D.v := by
  have hk := Nat.mul_pos D.rows.gpos D.apos
  obtain ⟨hr, hq⟩ := Block.last_index D.rows.rpos hk
  rw [D.minimum, D.blocks_count, pivot, hr, hq, map_add, map_nsmul, map_nsmul,
    smul_eq_mul, smul_eq_mul]

include D in
theorem prev_bound : P.totalDegree ≤ minDegree P Q (P.totalDegree-1) + 1 := by
  have hs := Nat.mul_le_mul_right (Finsupp.degree D.a) D.rows.width
  rw [Nat.add_mul] at hs
  have hv := Nat.le_mul_of_pos_right (D.g * Finsupp.degree D.a - 1) D.vpos
  have he : P.totalDegree = D.d * Finsupp.degree D.a := by
    rw [total_eq, D.ray.eq, map_nsmul, smul_eq_mul]
  rw [D.exact_prev]
  omega

include D in
theorem full_min (hfull : values degLex P Q = Set.univ) :
    minDegree P Q P.totalDegree = 1 := by
  have hu : UnitShift (values degLex P Q) := hfull.symm ▸ unit_univ
  have hdiag : xyExp 1 1 ∈ values degLex P Q := hfull.symm ▸ Set.mem_univ _
  have hn : xyExp 1 1 ≠ 0 := fun h => by simpa using DFunLike.congr_fun h 0
  have hs := D.small_of_diagonal hu hdiag hn (by simp)
  obtain ⟨hd, he⟩ := D.small_split hu hs
  have hg : D.g ∣ 1 := by
    have hgd : D.g ∣ D.d := ⟨D.r, by rw [mul_comm, D.rows.size]⟩
    rw [hd] at hgd
    exact (Nat.dvd_add_iff_right (D.rows.dvd _ (Nat.sub_lt D.rows.rpos Nat.one_pos))).mpr hgd
  have hsum : Finsupp.degree D.a + Finsupp.degree D.v = 2 := by
    rw [← map_add, he]
    simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  have := D.apos
  have := D.vpos
  rw [D.exact_m, Nat.eq_one_of_dvd_one hg,
    show Finsupp.degree D.a = 1 by omega, show Finsupp.degree D.v = 1 by omega]

include D in
theorem proper_bound (hu : UnitShift (values degLex P Q))
    (hn : values degLex P Q ≠ Set.univ) : P.totalDegree + 1 ≤ minDegree P Q (P.totalDegree-1) := by
  have hgt : D.d < D.s (D.r-1) := by
    rcases lt_or_gt_of_ne D.last_ne with h | h
    · exact (hn (D.full_of_small hu h)).elim
    · exact h
  have hl := Nat.mul_lt_mul_of_pos_right hgt D.apos
  have he : P.totalDegree = D.d * Finsupp.degree D.a := by
    rw [total_eq, D.ray.eq, map_nsmul, smul_eq_mul]
  rw [D.exact_prev]
  omega

end Terminal

end TruthMines.PlaneValueSemigroup
