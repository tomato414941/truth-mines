module

public import TruthMines.CompoundBilinearConvexity.Stabilization

/-! # Detecting a marked permutation by its scalar quadratic loss -/

@[expose] public section

namespace TruthMines.CompoundBilinearConvexity.Stabilization

open Matrix Finset
open scoped BigOperators

variable {D G : Type*} [Fintype D] [DecidableEq D] [Fintype G]

noncomputable def permForm (p : Equiv.Perm D) : LinearMap.BilinForm ℝ (D → ℝ) :=
  Matrix.toBilin' (fun i j => if j = p i then 1 else 0)

theorem permForm_apply (p : Equiv.Perm D) (x y : D → ℝ) :
    permForm p x y = ∑ i, x i * y (p i) := by
  calc
    _ = ∑ i, ∑ j, x i * (if j = p i then (1 : ℝ) else 0) * y j :=
      Matrix.toBilin'_apply (fun i j : D => if j = p i then (1 : ℝ) else 0) x y
    _ = _ := by simp [mul_ite, ite_mul]

private theorem perm_quadratic_loss (p : Equiv.Perm D) (s : D → ℝ) :
    ∑ i, (s i - s (p i))^2 = 2 * ((∑ i, (s i)^2) - permForm p s s) := by
  rw [permForm_apply]
  calc
    _ = ∑ i, (s i ^ 2 + s (p i)^2 - 2 * (s i * s (p i))) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Equiv.sum_comp p (fun i => s i^2)]
      ring

private theorem perm_loss_strict (p : Equiv.Perm D) (s : D → ℝ)
    (h : ¬ ∀ i, s (p i) = s i) :
    permForm p s s < ∑ i, (s i)^2 := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  have hp : 0 < ∑ i, (s i - s (p i))^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hi))⟩
  rw [perm_quadratic_loss] at hp
  linarith

/-- Whenever a physical table fixes a marker on both sides, testing against
all genuine permutation actions is equivalent to restricting every support
maximum to actions fixing that marker. -/
theorem permutation_support_iff_fixing (B : LinearMap.BilinForm ℝ (D → ℝ))
    (act : G → Equiv.Perm D) (s : D → ℝ)
    (hleft : ∀ x, B s x = ∑ i, s i*x i)
    (hright : ∀ x, B x s = ∑ i, x i*s i) :
    BilinearSupport B (fun g => permForm (act g)) ↔
      ∀ x y : D → ℝ, ∃ g : G, (∀ i, s (act g i) = s i) ∧ B x y ≤ permForm (act g) x y := by
  apply support_iff_on_marked_face B (fun g => permForm (act g)) s
    {g : G | ∀ i, s (act g i) = s i}
  · intro g hg x
    rw [hleft, permForm_apply]
    calc
      _ = ∑ i, s (act g i) * x (act g i) := (Equiv.sum_comp (act g) (fun i => s i*x i)).symm
      _ = _ := Finset.sum_congr rfl (fun i _ => by rw [hg i])
  · intro g hg x
    rw [hright, permForm_apply]
    exact Finset.sum_congr rfl (fun i _ => by rw [hg i])
  · intro g hg
    rw [hright]
    simpa only [sq] using perm_loss_strict (act g) s hg

/-- A real selector with nonzero, pairwise-distinct weights identifies every
selected coordinate individually, even in a larger permutation action. -/
private noncomputable def marker {J : Type*} [Fintype J]
    (e : J ↪ D) (w : J → ℝ) : D → ℝ :=
  ∑ j, w j • Pi.single (e j) 1

private theorem marker_at {J : Type*} [Fintype J] (e : J ↪ D) (w : J → ℝ) (j : J) :
    marker e w (e j) = w j := by
  classical
  simp [marker, Finset.sum_apply, Pi.single_apply, smul_eq_mul, Finsupp.single_apply,
    e.injective.eq_iff, mul_ite]

private theorem marker_outside {J : Type*} [Fintype J]
    (e : J ↪ D) (w : J → ℝ) (z : D) (hz : ∀ i, z ≠ e i) :
    marker e w z = 0 := by
  classical
  simp [marker, Finset.sum_apply, Pi.single_apply, smul_eq_mul, hz, Ne.symm, mul_ite]

private theorem marker_fixes_iff {J : Type*} [Fintype J]
    (e : J ↪ D) (w : J → ℝ) (hw : Function.Injective w) (hnz : ∀ j, w j ≠ 0)
    (p : Equiv.Perm D) :
    (∀ z, marker e w (p z) = marker e w z) ↔ ∀ i, p (e i) = e i := by
  classical
  constructor
  · intro h i
    have hi := h (e i)
    rw [marker_at] at hi
    by_cases he : ∃ j, p (e i) = e j
    · obtain ⟨j, hj⟩ := he
      rw [hj, marker_at] at hi
      exact hj.trans (congrArg e (hw hi))
    · rw [marker_outside e w _ (not_exists.mp he)] at hi
      exact (hnz i hi.symm).elim
  · intro hp z
    by_cases he : ∃ j, z = e j
    · obtain ⟨j, rfl⟩ := he
      rw [hp j]
    · have hz := not_exists.mp he
      have hpz : ∀ j, p z ≠ e j := by
        intro j hj
        exact hz j (p.injective (hj.trans (hp j).symm))
      rw [marker_outside _ _ _ hz, marker_outside _ _ _ hpz]

private theorem permForm_id_left (e : D) (x : D → ℝ) :
    permForm (Equiv.refl D) (Pi.single e 1) x = x e := by
  simp [permForm_apply, Pi.single_apply, ite_mul]

private theorem permForm_id_right (e : D) (x : D → ℝ) :
    permForm (Equiv.refl D) x (Pi.single e 1) = x e := by
  simp [permForm_apply, Pi.single_apply, mul_ite]

/-- Each fixed row and column on a set of basis coordinates can be imposed as
a pointwise stabilizer condition without weakening any bilinear support test. -/
theorem support_iff_fixing_points {J : Type*} [Fintype J]
    (B : LinearMap.BilinForm ℝ (D → ℝ)) (act : G → Equiv.Perm D)
    (e : J ↪ D) (w : J → ℝ) (hw : Function.Injective w) (hnz : ∀ j, w j ≠ 0)
    (hleft : ∀ i x, B (Pi.single (e i) 1) x = x (e i))
    (hright : ∀ i x, B x (Pi.single (e i) 1) = x (e i)) :
    BilinearSupport B (fun g => permForm (act g)) ↔
      ∀ x y : D → ℝ, ∃ g : G, (∀ j, act g (e j) = e j) ∧ B x y ≤ permForm (act g) x y := by
  have hl (x : D → ℝ) :
      B (marker e w) x = permForm (Equiv.refl D) (marker e w) x := by
    simp [marker, map_sum, hleft, permForm_id_left]
  have hr (x : D → ℝ) :
      B x (marker e w) = permForm (Equiv.refl D) x (marker e w) := by
    simp [marker, map_sum, hright, permForm_id_right]
  have hh := permutation_support_iff_fixing B act (marker e w)
    (fun x => by simpa only [permForm_apply, Equiv.refl_apply] using hl x)
    (fun x => by simpa only [permForm_apply, Equiv.refl_apply] using hr x)
  simpa only [marker_fixes_iff e w hw hnz] using hh

end TruthMines.CompoundBilinearConvexity.Stabilization
