import TruthMines.PlaneValueSemigroup.Dependence
import TruthMines.PlaneValueSemigroup.Measurement

/-!
# Recovering the leading exponent of the plane Jacobian

The unmarked leading exponents detect a constant nonzero Jacobian. For such
a pair, a single nonzero diagonal leading exponent detects surjectivity.
A second test uses the minimum total degree at one prescribed outer degree
and applies to all pairs. The existence of a proper Keller image remains open.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture

variable {K : Type*} [Field K] [CharZero K]

/-- Existence of a finite disjoint decomposition and its intrinsic Jacobian shift. -/
theorem jacobian_shift (o : MonomialOrder (Fin 2)) (P Q : Plane K)
    (h : jacobianBracket P Q ≠ 0) :
    (∃ v B M, Frame (values o P Q) (o.degree P) v B M) ∧
    ∀ u v B M, Frame (values o P Q) u v B M →
      M + o.degree (jacobianBracket P Q) + xyExp 1 1 = u + v := by
  obtain ⟨D⟩ := exists_terminal o h
  refine ⟨⟨_, _, _, D.frame⟩, ?_⟩
  intro u v B M f
  have he := D.frame.invariant f
  rw [← D.shift] at he
  apply add_left_cancel (a := D.s (D.r-1) • D.a)
  rw [he]
  ac_rfl

/-- Exact change in the minimal total degree at the degree of the first polynomial. -/
theorem degree_at_first_degree (P Q : Plane K) (h : jacobianBracket P Q ≠ 0) :
    minDegree P Q P.totalDegree + P.totalDegree =
      minDegree P Q (P.totalDegree - 1) + (jacobianBracket P Q).totalDegree + 2 := by
  obtain ⟨D⟩ := exists_terminal MonomialOrder.degLex h
  exact D.degree_jump

/-- The unmarked value set for a single order detects the Keller condition. -/
theorem keller_iff_unitShift (o : MonomialOrder (Fin 2)) (P Q : Plane K) :
    IsPlanarKellerPair P Q ↔ UnitShift (values o P Q) := by
  constructor
  · rintro ⟨c, hc⟩
    have hj : jacobianBracket P Q ≠ 0 := by rw [hc]; exact MvPolynomial.C_ne_zero.mpr c.ne_zero
    obtain ⟨⟨v, B, M, f⟩, h⟩ := jacobian_shift o P Q hj
    refine ⟨_, _, _, _, f, ?_⟩
    simpa only [hc, o.degree_C, add_zero] using h _ _ _ _ f
  · rintro ⟨u, v, B, M, f, he⟩
    have h := (jacobian_shift o P Q f.nonzero).2 _ _ _ _ f
    rw [← he] at h
    have hz := add_eq_left.mp (add_right_cancel h)
    exact ⟨Units.mk0 _ (o.leadingCoeff_ne_zero_iff.mpr f.nonzero),
      o.eq_C_of_degree_eq_zero hz⟩

/-- One positive diagonal exponent in the image suffices. The expression attaining
it need not be a coordinate in the two generators, or admit a Jacobian mate. -/
theorem inverse_iff_diagonal (o : MonomialOrder (Fin 2)) {P Q : Plane K}
    (hk : IsPlanarKellerPair P Q) :
    Function.Surjective (sub P Q) ↔ ∃ n : ℕ, 0 < n ∧ xyExp n n ∈ values o P Q := by
  rw [surjective_iff_full o]
  constructor
  · intro h
    exact ⟨1, Nat.one_pos, by rw [h]; trivial⟩
  · rintro ⟨n, hn, he⟩
    apply full_of_diagonal ((keller_iff_unitShift o P Q).mp hk) he _ (by simp)
    intro h
    have := DFunLike.congr_fun h 0
    simp [hn.ne'] at this

/-- The Jacobian degree bounds the minimum at the first input degree from below.
The estimate applies even to nonmonic competitors of unbounded coefficient degree. -/
theorem minimum_bound {P Q : Plane K} (h : jacobianBracket P Q ≠ 0) :
    (jacobianBracket P Q).totalDegree + 1 ≤ minDegree P Q P.totalDegree := by
  obtain ⟨D⟩ := exists_terminal MonomialOrder.degLex h
  have := D.prev_bound
  have := degree_at_first_degree P Q h
  omega

/-- A proper Keller image leaves a gap above the inverse case. -/
theorem minimum_gap {P Q : Plane K} (hk : IsPlanarKellerPair P Q)
    (hn : ¬Function.Surjective (sub P Q)) : 3 ≤ minDegree P Q P.totalDegree := by
  have hu := (keller_iff_unitShift MonomialOrder.degLex P Q).mp hk
  obtain ⟨c, hc⟩ := hk
  have h : jacobianBracket P Q ≠ 0 := by rw [hc]; exact MvPolynomial.C_ne_zero.mpr c.ne_zero
  obtain ⟨D⟩ := exists_terminal MonomialOrder.degLex h
  have := D.proper_bound hu (mt (surjective_iff_full MonomialOrder.degLex P Q).mpr hn)
  have := degree_at_first_degree P Q h
  omega

/-- A single optimum distinguishes vanishing Jacobian from invertibility.
No hypothesis on either input or on the Jacobian is needed. -/
theorem minimum_test (P Q : Plane K) :
    (minDegree P Q P.totalDegree = 0 ↔ jacobianBracket P Q = 0) ∧
    (minDegree P Q P.totalDegree = 1 ↔ Function.Surjective (sub P Q)) := by
  have hz : minDegree P Q P.totalDegree = 0 ↔ jacobianBracket P Q = 0 := by
    refine ⟨fun he => ?_, zero_minimum⟩
    by_contra h
    have := minimum_bound h
    omega
  refine ⟨hz, ?_⟩
  constructor
  · intro he
    have h : jacobianBracket P Q ≠ 0 := mt hz.mpr (by omega)
    have hj := minimum_bound h
    have hd := MonomialOrder.degLex.degree_eq_zero_iff_totalDegree_eq_zero.mpr
      (show (jacobianBracket P Q).totalDegree = 0 by omega)
    have hk : IsPlanarKellerPair P Q :=
      ⟨Units.mk0 _ (MonomialOrder.degLex.leadingCoeff_ne_zero_iff.mpr h),
        MonomialOrder.degLex.eq_C_of_degree_eq_zero hd⟩
    by_contra hn
    have := minimum_gap hk hn
    omega
  · intro hs
    have hf := (surjective_iff_full MonomialOrder.degLex P Q).mp hs
    have hu : UnitShift (values MonomialOrder.degLex P Q) := hf.symm ▸ unit_univ
    obtain ⟨_, _, _, _, f, _⟩ := hu
    obtain ⟨D⟩ := exists_terminal MonomialOrder.degLex f.nonzero
    exact D.full_min hf

/-- The plane conjecture is equivalent to a realization problem for initial semigroups. -/
theorem plane_iff_realization (o : MonomialOrder (Fin 2)) :
    (∀ P Q : Plane K, IsPlanarKellerPair P Q → Function.Surjective (sub P Q)) ↔
    (∀ P Q : Plane K, UnitShift (values o P Q) → values o P Q = Set.univ) := by
  constructor
  · intro h P Q hunit
    exact (surjective_iff_full o P Q).mp (h P Q ((keller_iff_unitShift o P Q).mpr hunit))
  · intro h P Q hk
    exact (surjective_iff_full o P Q).mpr (h P Q ((keller_iff_unitShift o P Q).mp hk))

end TruthMines.PlaneValueSemigroup
