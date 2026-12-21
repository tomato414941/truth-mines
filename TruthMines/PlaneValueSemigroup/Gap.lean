import TruthMines.PlaneValueSemigroup.Frame
import TruthMines.PlaneValueSemigroup.Minimum
import TruthMines.PlaneValueSemigroup.Realization

/-!
# The break at the diagonal

For a unit shift the last radial number cannot equal the content of the first
exponent. If smaller, the two primitive axis directions are present. If larger,
every occupied position lies in a single cone strictly on one side of the diagonal.
The positions include leading terms of arbitrary elements of the subalgebra.
-/

noncomputable section

namespace TruthMines.PlaneValueSemigroup

open TruthMines.JacobianConjecture
open scoped MonomialOrder

variable {K : Type*} [Field K] {o : MonomialOrder (Fin 2)} {P Q : Plane K}

private theorem full_of_axes (hx : xyExp 1 0 ∈ values o P Q) (hy : xyExp 0 1 ∈ values o P Q) :
    values o P Q = Set.univ := by
  apply Set.eq_univ_of_forall
  intro z
  have hz : (0 : Exp) ∈ values o P Q := ⟨1, by simp, by simp⟩
  have he : z = 0 + z 0 • xyExp 1 0 + z 1 • xyExp 0 1 := by
    ext i
    fin_cases i <;> simp
  rw [he]
  exact value_add_multiple (value_add_multiple hz hx _) hy _

namespace Terminal

variable (D : Terminal o P Q)

theorem last_ne : D.s (D.r-1) ≠ D.d := by
  have hzero : D.s 0 = 0 := by
    apply (ray_strict o D.ray.ne).injective
    simp only [D.pivot_zero, zero_smul]
  intro h
  have hr := D.rows.sep _ (Nat.sub_lt D.rows.rpos Nat.one_pos) 0 D.rows.rpos
    (by rw [h, hzero]; simp [Nat.ModEq])
  rw [hr, hzero] at h
  exact D.ray.pos.ne h

theorem unit_eq (hu : UnitShift (values o P Q)) :
    D.s (D.r-1) • D.a + xyExp 1 1 = D.d • D.a + D.v := by
  obtain ⟨u, v, B, M, f, he⟩ := hu
  have eq := D.frame.invariant f
  rw [← he, D.ray.eq, ← add_assoc, add_comm _ M, add_assoc] at eq
  exact add_left_cancel eq

theorem small_split (hu : UnitShift (values o P Q)) (hlt : D.s (D.r-1) < D.d) :
    D.d = D.s (D.r-1) + 1 ∧ D.a + D.v = xyExp 1 1 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
  have he := D.unit_eq hu
  rw [hk, add_smul, add_smul, one_smul, add_assoc, add_assoc] at he
  have hh := add_left_cancel he
  have hne : ∃ i, D.a i ≠ 0 := by
    by_contra! h
    exact D.ray.ne (by ext i; simp [h])
  obtain ⟨i, hi⟩ := hne
  have hone : xyExp 1 1 i = 1 := by fin_cases i <;> simp
  have hc := DFunLike.congr_fun hh i
  simp only [hone, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hc
  have hl := Nat.le_mul_of_pos_right k (Nat.pos_of_ne_zero hi)
  have hz : k = 0 := by omega
  subst k
  exact ⟨by omega, by simpa using hh.symm⟩

theorem step_one (hd : D.d = D.s (D.r-1) + 1) : D.g ∣ 1 := by
  have hgd : D.g ∣ D.d := ⟨D.r, by rw [mul_comm, D.rows.size]⟩
  rw [hd] at hgd
  exact (Nat.dvd_add_iff_right (D.rows.dvd _ (Nat.sub_lt D.rows.rpos Nat.one_pos))).mpr hgd

theorem full_of_small (hu : UnitShift (values o P Q)) (hlt : D.s (D.r-1) < D.d) :
    values o P Q = Set.univ := by
  obtain ⟨hd, he⟩ := D.small_split hu hlt
  have hg := D.step_one hd
  obtain ⟨i, hi, k, hk⟩ := D.rows.correction hg (by omega)
  have ha : D.a ∈ values o P Q := by
    apply (D.frame.cover _).mpr
    refine ⟨_, D.mem_offsets.mpr ⟨_, hi, rfl⟩, k, 0, ?_⟩
    rw [zero_smul, add_zero, D.ray.eq, ← mul_smul, ← add_smul, ← hk, one_smul]
  have hv := D.frame.attained.2
  have h0 := DFunLike.congr_fun he 0
  have h1 := DFunLike.congr_fun he 1
  simp at h0 h1
  have hn : D.a 0 ≠ 0 ∨ D.a 1 ≠ 0 := by
    by_contra! h
    exact D.ray.ne (by ext i; fin_cases i <;> simp [h])
  have hm : D.v 0 ≠ 0 ∨ D.v 1 ≠ 0 := by
    by_contra! h
    exact D.frame.right_ne (by ext i; fin_cases i <;> simp [h])
  by_cases h : D.a 0 = 0
  · have ha' : D.a = xyExp 0 1 := by ext i; fin_cases i <;> simp <;> omega
    have hv' : D.v = xyExp 1 0 := by ext i; fin_cases i <;> simp <;> omega
    exact full_of_axes (hv' ▸ hv) (ha' ▸ ha)
  · have ha' : D.a = xyExp 1 0 := by ext i; fin_cases i <;> simp <;> omega
    have hv' : D.v = xyExp 0 1 := by ext i; fin_cases i <;> simp <;> omega
    exact full_of_axes (ha' ▸ ha) (hv' ▸ hv)

theorem cone (hu : UnitShift (values o P Q)) (hl : D.d < D.s (D.r-1)) :
    D.a 0 ≠ D.a 1 ∧
    ∀ z ∈ values o P Q, z ≠ 0 → ∃ n j : ℕ, 0 < n ∧ j ≤ n ∧ z = n • D.a + j • xyExp 1 1 := by
  let l := D.s (D.r-1) - D.d
  have hp : 0 < l := Nat.sub_pos_of_lt hl
  have he := D.unit_eq hu
  have heq : D.s (D.r-1) = D.d + l := by unfold l; omega
  rw [heq, add_smul, add_assoc] at he
  have hv := (add_left_cancel he).symm
  constructor
  · intro ha
    apply D.transverse
    rw [D.ray.eq, hv]
    simp [ha]
  intro z hz hne
  obtain ⟨b, hb, x, j, rfl⟩ := (D.frame.cover z).mp hz
  obtain ⟨i, hi, rfl⟩ := D.mem_offsets.mp hb
  rw [D.ray.eq, hv, smul_add, ← add_assoc, ← mul_smul, ← mul_smul,
    ← add_smul, ← add_smul] at hne ⊢
  have hj : j ≤ D.s i + x * D.d + j * l :=
    (Nat.le_mul_of_pos_right _ hp).trans (Nat.le_add_left _ _)
  refine ⟨_, j, ?_, hj, rfl⟩
  apply Nat.pos_of_ne_zero
  intro h
  have hjz : j = 0 := by omega
  exact hne (by rw [h, hjz, zero_smul, zero_smul, zero_add])

theorem small_of_diagonal (hu : UnitShift (values o P Q)) {z : Exp}
    (hz : z ∈ values o P Q) (hnz : z ≠ 0) (he : z 0 = z 1) :
    D.s (D.r-1) < D.d := by
  rcases lt_or_gt_of_ne D.last_ne with h | h
  · exact h
  exfalso
  obtain ⟨ha, hc⟩ := D.cone hu h
  obtain ⟨n, j, hpos, _, rfl⟩ := hc z hz hnz
  simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at he
  have hxy : xyExp 1 1 0 = xyExp 1 1 1 := by simp
  rw [hxy] at he
  exact ha (Nat.mul_left_cancel hpos (Nat.add_right_cancel he))

end Terminal

/-- The nonzero lattice points of a proper image with unit shift all avoid
the diagonal, including those obtained by polynomial cancellations. -/
theorem full_of_diagonal [CharZero K] (hu : UnitShift (values o P Q)) {z : Exp}
    (hz : z ∈ values o P Q) (hnz : z ≠ 0) (he : z 0 = z 1) :
    values o P Q = Set.univ := by
  have hj : jacobianBracket P Q ≠ 0 := by
    obtain ⟨_, _, _, _, f, _⟩ := hu
    exact f.nonzero
  obtain ⟨D⟩ := exists_terminal o hj
  exact D.full_of_small hu (D.small_of_diagonal hu hz hnz he)

end TruthMines.PlaneValueSemigroup
