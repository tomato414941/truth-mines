module

public import TruthMines.MahlerPeriods.Approximation
import TruthMines.MahlerPeriods.Pencil
import TruthMines.Core.NumberTheory.Transcendence.Proofs.CurvePeriodSubspace
import TruthMines.Core.NumberTheory.Transcendence.CurvePeriods.Projective.Integer

/-!
# Independence transfer to curve periods

Assume a dependence over the period field. Starting with a box of partial
degree `D`, multiplication by the proposed independent scalars increases
the ordinary degree budget by a fixed amount per step. At every step the
matrix pencil argument adds at least half the rational dimension of the
starting box to the dimension over the algebraic numbers. But even a
fixed dilation of the box has only a bounded multiple of that dimension.
We choose the number of steps first, and then choose the box large enough
to accommodate all those steps at the same precision.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Module Core.NumberTheory.Transcendence

variable {ι κ I : Type} [Fintype ι] [Fintype κ] [Fintype I] {x : ι → ℕ → ℚ}
    {y : I → ℂ} {c : I → Curves.periodField} {d D : ℕ} {w H : ℝ}

private theorem lower_steps (hD : 0 < D) (hH : 0 < H) (hw : 3 * (D * H) ≤ w)
    (hb : ∀ n : ℕ, HeightBound (fun a : Box ι n => monomial x a) (n * H))
    (e : κ → Box ι D) (hi : LinearIndependent ℚ (fun j => germ (monomial x (e j))))
    (ha : ∀ i, Approximates x d (y i)) (hy : LinearIndependent qbar y)
    (hc : c ≠ 0) (he : ∑ i, c i • y i = 0) (m : ℕ) :
    m * Fintype.card κ ≤ 2 * finrank qbar (observed x w (Fintype.card ι * D + m * d)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let k := Fintype.card ι * D + m * d
    have hg := generators_growth hb
    have hu := observed_finite hg w k
    have hv := observed_finite hg w (k + d)
    have hinc := rank_increment hy hc he (observed x w k) (observed x w (k + d))
      (fun i => (ha i).acts hg)
    have hsub := CurvePeriods.IQComplex.assemblyStep CurvePeriods.IntegerTheorem.assembled
    have hlo := observed_lower hsub hH hD hw
      (show Fintype.card ι * D ≤ k + d by unfold k; omega) hb e hi
    rw [Nat.succ_mul m, Nat.succ_mul m d, ← Nat.add_assoc]
    change m * Fintype.card κ + _ ≤ 2 * finrank qbar (observed x w (k + d))
    change _ ≤ 2 * finrank qbar (observed x w k) at ih
    omega

omit [Fintype I] in
private theorem basis_size_pos (x : ι → ℕ → ℚ) (e : κ → Box ι D)
    (hg : Submodule.span ℚ (Set.range fun j => germ (monomial x (e j))) =
      Submodule.span ℚ (Set.range fun a : Box ι D => germ (monomial x a))) :
    0 < Fintype.card κ := by
  by_contra! h
  have : IsEmpty κ := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
  have he : germ (monomial x (0 : Box ι D)) ∈
      Submodule.span ℚ (Set.range fun j => germ (monomial x (e j))) := by
    rw [hg]
    exact Submodule.subset_span (Set.mem_range_self _)
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot, monomial_zero, map_one] at he
  exact one_ne_zero he

/-- Linear independence over the algebraic numbers persists over the
field of iterated curve periods for any family admitting simultaneous
approximations of bounded filtered degree. -/
theorem independent_of_approximates (hx : ∀ i, Controlled (x i))
    (ha : ∀ i, Approximates x d (y i)) (hy : LinearIndependent qbar y) :
    LinearIndependent Curves.periodField y := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c he => ?_
  suffices c = 0 by simp [this]
  by_contra hc
  obtain ⟨H, hH, hb⟩ := height_monomials hx
  let M := Fintype.card ι + 1
  obtain ⟨J, hJ⟩ := exists_nat_ge (M * H + 3 * H)
  let L := M + J
  let N := 2 * Fintype.card (Box ι L) + 1
  let D := N * d + 1
  let w := 3 * (D * H)
  let k := Fintype.card ι * D + N * d
  have hD : 0 < D := Nat.succ_pos _
  obtain ⟨κ, e, hf, hg, hi⟩ :=
    exists_linearIndependent' ℚ (fun a : Box ι D => germ (monomial x a))
  let _ := Fintype.ofInjective e hf
  have hp := basis_size_pos x e hg
  have hl : N * Fintype.card κ ≤ 2 * finrank qbar (observed x w k) :=
    lower_steps hD hH le_rfl hb e hi ha hy hc he N
  have hk : k ≤ M * D := by
    unfold k M
    rw [Nat.succ_mul (Fintype.card ι) D]
    exact Nat.add_le_add_left (Nat.le_succ _) _
  have ht : k * H + w ≤ ((J * D : ℕ) : ℝ) := by
    have hkr : (k : ℝ) ≤ M * (D : ℝ) := by exact_mod_cast hk
    unfold w
    rw [Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg D),
      mul_le_mul_of_nonneg_right hkr hH.le]
  have hb' : k + J * D ≤ L * D := by
    rw [show L = M + J from rfl, Nat.add_mul]
    exact Nat.add_le_add_right hk _
  have hu := observed_upper e hD hg (generators_growth hb) (J * D) L ht hb'
  have h := hl.trans (Nat.mul_le_mul_left 2 hu)
  rw [← Nat.mul_assoc] at h
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp).not_ge h

end TruthMines.MahlerPeriods
