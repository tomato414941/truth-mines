module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.CovariantLaplacian
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.CycleDeterminant
public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.SliceTrace
import Mathlib.Algebra.Order.Chebyshev

/-!
# The covariant Laplacian on a slice

The covariant Laplacian is the Laplacian of the cycle in direction `0` plus the covariant Laplacian
of a slice.  Because of the flux every Pauli component is antiperiodic in one of the two short
directions, so the eigenvalues of the slice Laplacian are bounded from below in terms of the short
extents only.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open Matrix TruthMines.Core.MeasureTheory.GaugeTheory
open scoped Kronecker

section Poincare

variable {Q : Type*} [Fintype Q]

/-- A signed permutation acting on functions. -/
def signedShift (π : Equiv.Perm Q) (σ : Q → ℝ) (u : Q → ℝ) : Q → ℝ := fun q => σ q * u (π q)

theorem sum_sq_signedShift {π : Equiv.Perm Q} {σ : Q → ℝ} (hσ : ∀ q, σ q * σ q = 1) (u : Q → ℝ) :
    ∑ q, signedShift π σ u q ^ 2 = ∑ q, u q ^ 2 := by
  rw [← Equiv.sum_comp π fun q => u q ^ 2]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [signedShift, mul_pow, sq (σ q), hσ, one_mul]

omit [Fintype Q] in
theorem signedShift_sub (π : Equiv.Perm Q) (σ u v : Q → ℝ) :
    signedShift π σ (u - v) = signedShift π σ u - signedShift π σ v := by
  funext q
  simp only [signedShift, Pi.sub_apply, mul_sub]

omit [Fintype Q] in
theorem iterate_signedShift_sub (π : Equiv.Perm Q) (σ u v : Q → ℝ) (n : ℕ) :
    (signedShift π σ)^[n] (u - v) = (signedShift π σ)^[n] u - (signedShift π σ)^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, signedShift_sub]

theorem sum_sq_iterate_signedShift {π : Equiv.Perm Q} {σ : Q → ℝ} (hσ : ∀ q, σ q * σ q = 1)
    (u : Q → ℝ) (n : ℕ) : ∑ q, (signedShift π σ)^[n] u q ^ 2 = ∑ q, u q ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', sum_sq_signedShift hσ, ih]

omit [Fintype Q] in
theorem iterate_signedShift_apply (π : Equiv.Perm Q) (σ u : Q → ℝ) (n : ℕ) (q : Q) :
    (signedShift π σ)^[n] u q = (∏ i ∈ Finset.range n, σ ((π ^ i) q)) * u ((π ^ n) q) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', signedShift, ih, Finset.prod_range_succ', pow_zero,
      Equiv.Perm.one_apply, mul_comm _ (σ q), mul_assoc]
    simp only [pow_succ, Equiv.Perm.mul_apply]

/-- Poincaré inequality for a signed permutation with `n`-th power `-1`. -/
theorem poincare_signedShift {π : Equiv.Perm Q} {σ : Q → ℝ} (hσ : ∀ q, σ q * σ q = 1) {n : ℕ}
    {u : Q → ℝ} (h : (signedShift π σ)^[n] u = -u) :
    4 * ∑ q, u q ^ 2 ≤ n ^ 2 * ∑ q, (u - signedShift π σ u) q ^ 2 := by
  have h1 : ∀ q, 2 * u q = ∑ i ∈ Finset.range n,
      (signedShift π σ)^[i] (u - signedShift π σ u) q := by
    intro q
    have h2 : ∀ i, (signedShift π σ)^[i] (u - signedShift π σ u) q =
        (signedShift π σ)^[i] u q - (signedShift π σ)^[i + 1] u q := fun i => by
      rw [iterate_signedShift_sub, Function.iterate_succ_apply]
      rfl
    rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_range_sub', h]
    simp
    ring
  have h3 : ∀ q, (2 * u q) ^ 2 ≤
      n * ∑ i ∈ Finset.range n, (signedShift π σ)^[i] (u - signedShift π σ u) q ^ 2 := by
    intro q
    rw [h1]
    have h4 := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun i => (signedShift π σ)^[i] (u - signedShift π σ u) q)
    rwa [Finset.card_range] at h4
  calc 4 * ∑ q, u q ^ 2 = ∑ q, (2 * u q) ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ ∑ q, n * ∑ i ∈ Finset.range n, (signedShift π σ)^[i] (u - signedShift π σ u) q ^ 2 :=
        Finset.sum_le_sum fun q _ => h3 q
    _ = n * ∑ i ∈ Finset.range n, ∑ q, (u - signedShift π σ u) q ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [sum_sq_iterate_signedShift hσ]
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end Poincare

variable {S : Fin 3 → ℕ}

/-- Shift by one site of the slice as a permutation. -/
def slicePerm (j : Fin 3) : Equiv.Perm (SliceSite S) where
  toFun w := sliceShift w j
  invFun w := Function.update w j (w j - 1)
  left_inv w := by simp [sliceShift]
  right_inv w := by simp [sliceShift]

/-- The signs of the covariant shifts of a slice. -/
def sliceSign (j c : Fin 3) (w : SliceSite S) : ℝ :=
  if w j = -1 then
    (![![1, 1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1]] : Fin 4 → Fin 3 → ℝ) j.succ c
  else 1

theorem sliceSign_mul_self (j c : Fin 3) (w : SliceSite S) :
    sliceSign j c w * sliceSign j c w = 1 := by
  unfold sliceSign
  split_ifs
  · fin_cases j <;> fin_cases c <;> simp
  · exact one_mul 1

theorem slicePerm_pow_apply (j : Fin 3) (w : SliceSite S) (n : ℕ) :
    ((slicePerm j) ^ n) w = Function.update w j (w j + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    change sliceShift _ j = _
    rw [sliceShift, Function.update_self, Function.update_idem, Nat.cast_succ, add_assoc]

theorem prod_range_zmod {n : ℕ} [NeZero n] (x : ZMod n) (g : ZMod n → ℝ) :
    ∏ i ∈ Finset.range n, g (x + i) = ∏ y, g y := by
  refine Finset.prod_bij (fun i _ => x + (i : ZMod n)) (fun _ _ => Finset.mem_univ _) ?_ ?_
    fun _ _ => rfl
  · intro i hi k hk h
    have h1 : (i : ZMod n) = k := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.mp hi), Nat.mod_eq_of_lt (Finset.mem_range.mp hk)] at h1
  · intro y _
    exact ⟨(y - x).val, Finset.mem_range.mpr (ZMod.val_lt _), by
      rw [ZMod.natCast_zmod_val, add_sub_cancel]⟩

variable [∀ j, NeZero (S j)]

/-- A component whose sign changes at the seam is antiperiodic. -/
theorem iterate_slice_eq_neg {j c : Fin 3}
    (h : (![![1, 1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1]] : Fin 4 → Fin 3 → ℝ) j.succ c = -1)
    (u : SliceSite S → ℝ) : (signedShift (slicePerm j) (sliceSign j c))^[S j] u = -u := by
  funext w
  rw [iterate_signedShift_apply]
  have h1 : ((slicePerm j) ^ (S j)) w = w := by
    rw [slicePerm_pow_apply, ZMod.natCast_self, add_zero, Function.update_eq_self]
  have h2 : ∏ i ∈ Finset.range (S j), sliceSign j c (((slicePerm j) ^ i) w) = -1 := by
    have h3 : ∀ i : ℕ, sliceSign j c (((slicePerm j) ^ i) w) =
        (fun y : ZMod (S j) => if y = -1 then (-1 : ℝ) else 1) (w j + i) := by
      intro i
      rw [slicePerm_pow_apply, sliceSign, Function.update_self, h]
    rw [Finset.prod_congr rfl fun i _ => h3 i, prod_range_zmod (w j)
      (fun y : ZMod (S j) => if y = -1 then (-1 : ℝ) else 1), Finset.prod_ite_eq']
    simp
  rw [h1, h2, neg_one_mul]
  rfl

/-- The covariant Laplacian of a slice. -/
def sliceLaplacian (S : Fin 3 → ℕ) :
    (SliceSite S × Fin 3 → ℝ) →ₗ[ℝ] (SliceSite S × Fin 3 → ℝ) where
  toFun u q := ∑ j, (2 * u q - sliceSign j q.2 q.1 * u (sliceShift q.1 j, q.2) -
    sliceSign j q.2 ((slicePerm j).symm q.1) * u ((slicePerm j).symm q.1, q.2))
  map_add' u v := by
    funext q
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  map_smul' r u := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem dotProduct_sliceLaplacian (u v : SliceSite S × Fin 3 → ℝ) :
    dotProduct u (sliceLaplacian S v) = ∑ j, ∑ c, ∑ w,
      (u (w, c) - sliceSign j c w * u (sliceShift w j, c)) *
        (v (w, c) - sliceSign j c w * v (sliceShift w j, c)) := by
  have h1 : dotProduct u (sliceLaplacian S v) = ∑ j, ∑ c, ∑ w,
      (2 * (u (w, c) * v (w, c)) - u (w, c) * (sliceSign j c w * v (sliceShift w j, c)) -
        u (w, c) * (sliceSign j c ((slicePerm j).symm w) * v ((slicePerm j).symm w, c))) := by
    have h : ∀ q, sliceLaplacian S v q = ∑ j, (2 * v q - sliceSign j q.2 q.1 *
        v (sliceShift q.1 j, q.2) - sliceSign j q.2 ((slicePerm j).symm q.1) *
          v ((slicePerm j).symm q.1, q.2)) := fun _ => rfl
    simp only [dotProduct, h, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => ?_
  have h2 := Equiv.sum_comp (slicePerm (S := S) j) fun w =>
    u (w, c) * (sliceSign j c ((slicePerm j).symm w) * v ((slicePerm j).symm w, c))
  have h3 := Equiv.sum_comp (slicePerm (S := S) j) fun w => u (w, c) * v (w, c)
  simp only [Equiv.symm_apply_apply] at h2
  have h4 : ∀ w : SliceSite S, slicePerm j w = sliceShift w j := fun _ => rfl
  simp only [h4] at h2 h3
  have h5 : ∀ w : SliceSite S, (u (w, c) - sliceSign j c w * u (sliceShift w j, c)) *
      (v (w, c) - sliceSign j c w * v (sliceShift w j, c)) =
        u (w, c) * v (w, c) + u (sliceShift w j, c) * v (sliceShift w j, c) -
          u (w, c) * (sliceSign j c w * v (sliceShift w j, c)) -
            u (sliceShift w j, c) * (sliceSign j c w * v (w, c)) := by
    intro w
    linear_combination (u (sliceShift w j, c) * v (sliceShift w j, c)) * sliceSign_mul_self j c w
  rw [Finset.sum_congr rfl fun w _ => h5 w]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [h2, h3]
  ring

/-- The matrix of the slice Laplacian. -/
noncomputable def sliceMatrix (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] :
    Matrix (SliceSite S × Fin 3) (SliceSite S × Fin 3) ℝ := LinearMap.toMatrix' (sliceLaplacian S)

theorem sliceMatrix_mulVec (u : SliceSite S × Fin 3 → ℝ) :
    sliceMatrix S *ᵥ u = sliceLaplacian S u := by
  rw [← Matrix.toLin'_apply, sliceMatrix, Matrix.toLin'_toMatrix']

theorem sliceMatrix_isHermitian : (sliceMatrix S).IsHermitian := by
  have h1 : ∀ i j, sliceMatrix S i j =
      dotProduct (Pi.single i 1) (sliceLaplacian S (Pi.single j 1)) := by
    intro i j
    rw [← sliceMatrix_mulVec, Matrix.mulVec_single_one, single_dotProduct, one_mul]
    rfl
  refine Matrix.ext fun i j => ?_
  rw [Matrix.conjTranspose_apply, star_trivial, h1, h1, dotProduct_sliceLaplacian,
    dotProduct_sliceLaplacian]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun w _ => mul_comm _ _

/-- The slice Laplacian is bounded from below in terms of the two short extents. -/
theorem sliceLaplacian_coercive (u : SliceSite S × Fin 3 → ℝ) :
    4 * dotProduct u u ≤ ((S 1 : ℝ) ^ 2 + (S 2 : ℝ) ^ 2) * dotProduct u (sliceLaplacian S u) := by
  obtain ⟨E, hEd⟩ : ∃ E : Fin 3 → Fin 3 → ℝ, ∀ j c, E j c =
      ∑ w, (u (w, c) - sliceSign j c w * u (sliceShift w j, c)) ^ 2 := ⟨_, fun _ _ => rfl⟩
  have hE : ∀ j c, 0 ≤ E j c := fun j c => by
    rw [hEd]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : ∀ j c : Fin 3, (![![1, 1, 1], ![1, 1, 1], ![-1, -1, 1], ![-1, 1, -1]] :
      Fin 4 → Fin 3 → ℝ) j.succ c = -1 → 4 * ∑ w, u (w, c) ^ 2 ≤ (S j : ℝ) ^ 2 * E j c := by
    intro j c h
    have h1 := poincare_signedShift (sliceSign_mul_self j c)
      (iterate_slice_eq_neg h fun w => u (w, c))
    rw [hEd]
    exact h1
  have h1 : dotProduct u u = ∑ c, ∑ w, u (w, c) ^ 2 := by
    rw [dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [sq]
  have h2 : dotProduct u (sliceLaplacian S u) = ∑ j, ∑ c, E j c := by
    rw [dotProduct_sliceLaplacian]
    simp only [hEd, sq]
  rw [h1, h2]
  simp only [Fin.sum_univ_three]
  have k0 := key 1 0 (by simp)
  have k1 := key 1 1 (by simp)
  have k2 := key 2 2 (by simp)
  have a1 := sq_nonneg (S 1 : ℝ)
  have a2 := sq_nonneg (S 2 : ℝ)
  have m : ∀ j c, 0 ≤ (S 1 : ℝ) ^ 2 * E j c ∧ 0 ≤ (S 2 : ℝ) ^ 2 * E j c := fun j c =>
    ⟨mul_nonneg a1 (hE j c), mul_nonneg a2 (hE j c)⟩
  nlinarith [m 0 0, m 0 1, m 0 2, m 1 0, m 1 1, m 1 2, m 2 0, m 2 1, m 2 2]

theorem le_eigenvalues_sliceMatrix (i : SliceSite S × Fin 3) :
    4 / ((S 1 : ℝ) ^ 2 + (S 2 : ℝ) ^ 2) ≤ (sliceMatrix_isHermitian (S := S)).eigenvalues i := by
  set hM := sliceMatrix_isHermitian (S := S)
  let v : SliceSite S × Fin 3 → ℝ := ⇑(hM.eigenvectorBasis i)
  have hv : sliceLaplacian S v = hM.eigenvalues i • v := by
    rw [← sliceMatrix_mulVec]
    exact hM.mulVec_eigenvectorBasis i
  have hn : dotProduct v v = 1 := by
    have h1 := hM.eigenvectorBasis.orthonormal.1 i
    have h2 := real_inner_self_eq_norm_sq (hM.eigenvectorBasis i)
    rw [h1, one_pow, EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa using h2
  have h := sliceLaplacian_coercive v
  rw [hv, dotProduct_smul, hn, smul_eq_mul, mul_one, mul_one] at h
  have h1 : (0 : ℝ) < S 1 := Nat.cast_pos.mpr (NeZero.pos _)
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact h

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
