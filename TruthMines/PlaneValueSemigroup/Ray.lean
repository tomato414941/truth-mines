import TruthMines.PlaneValueSemigroup.Defs

/-!
# Primitive directions of leading exponents
-/

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture
open scoped MonomialOrder

/-- A nonzero vector as a positive multiple of a primitive lattice vector. -/
structure Ray (p : Exp) (d : ℕ) (a : Exp) : Prop where
  pos : 0 < d
  ne : a ≠ 0
  cop : Nat.Coprime (a 0) (a 1)
  eq : p = d • a

theorem exists_ray {p : Exp} (hp : p ≠ 0) : ∃ d a, Ray p d a := by
  let d := Nat.gcd (p 0) (p 1)
  have hd : 0 < d := by
    by_cases h : p 0 = 0
    · apply Nat.gcd_pos_of_pos_right
      apply Nat.pos_of_ne_zero
      intro h'
      apply hp
      ext i
      fin_cases i <;> simp [h, h']
    · exact Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero h)
  let a := xyExp (p 0 / d) (p 1 / d)
  have he : p = d • a := by
    ext i
    fin_cases i
    · simpa [a, d] using (Nat.mul_div_cancel' (Nat.gcd_dvd_left (p 0) (p 1))).symm
    · simpa [a, d] using (Nat.mul_div_cancel' (Nat.gcd_dvd_right (p 0) (p 1))).symm
  refine ⟨d, a, hd, fun h => hp (he.trans (by rw [h, smul_zero])), ?_, he⟩
  simpa [a, d] using Nat.coprime_div_gcd_div_gcd hd

variable {p a v : Exp} {d : ℕ}

theorem Ray.parallel (h : Ray p d a) (e : p 0 * v 1 = p 1 * v 0) :
    ∃ t : ℕ, v = t • a := by
  rw [h.eq] at e
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc] at e
  have eq := Nat.mul_left_cancel h.pos e
  by_cases ha : a 0 = 0
  · have hb : a 1 = 1 := by simpa [ha] using h.cop
    have hz : v 0 = 0 := by simpa [ha, hb] using eq.symm
    refine ⟨v 1, ?_⟩
    ext i
    fin_cases i <;> simp [ha, hb, hz]
  · obtain ⟨t, ht⟩ := h.cop.dvd_of_dvd_mul_left (show a 0 ∣ a 1 * v 0 from
      eq ▸ dvd_mul_right _ _)
    have hv : v 1 = a 1 * t := by
      apply Nat.mul_left_cancel (Nat.pos_of_ne_zero ha)
      rw [eq, ht, mul_left_comm]
    refine ⟨t, ?_⟩
    ext i
    fin_cases i <;> simp [ht, hv, mul_comm]

theorem ray_strict (o : MonomialOrder (Fin 2)) (ha : a ≠ 0) :
    StrictMono fun n : ℕ => o.toSyn (n • a) := by
  intro i j hij
  simp only [map_nsmul]
  exact nsmul_lt_nsmul_left
    (o.toSyn_lt_iff_ne_zero.mpr (mt (o.toSyn_eq_zero_iff a).mp ha)) hij

private def area (a z : Exp) : ℤ := (a 0 : ℤ) * z 1 - (a 1 : ℤ) * z 0

private theorem area_sum (a v : Exp) (s k : ℕ) :
    area a (s • a + k • v) = k * area a v := by
  simp only [area, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem Ray.transverse_unique (h : Ray p d a) (o : MonomialOrder (Fin 2))
    (hv : p 0 * v 1 ≠ p 1 * v 0) {s t k l : ℕ}
    (e : s • a + k • v = t • a + l • v) : s = t ∧ k = l := by
  have hn : area a v ≠ 0 := by
    intro eq
    have he : a 0 * v 1 = a 1 * v 0 := by
      exact_mod_cast sub_eq_zero.mp eq
    apply hv
    rw [h.eq]
    simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc, he]
  have he := congrArg (area a) e
  rw [area_sum, area_sum] at he
  have hkl : k = l := by exact_mod_cast mul_right_cancel₀ hn he
  subst l
  exact ⟨(ray_strict o h.ne).injective (congrArg o.toSyn (add_right_cancel e)), rfl⟩

end TruthMines.PlaneValueSemigroup
