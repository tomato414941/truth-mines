module

public import TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson.Heisenberg

/-!
# The boundary-only Duhamel recurrence

Undo the true internal evolution, not a frozen-time approximation. The
external commutator then consists precisely of terms touching the boundary.
-/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a b : ℝ}

/-- Initial commutator indicator for observables with specified supports. -/
noncomputable def overlapIndicator (X Y : Finset ι) : ℝ :=
  if Disjoint X Y then 0 else 1

theorem commutator_sub_left (A C B : SpinOp d) :
    commutator (A - C) B = commutator A B - commutator C B := by
  simp only [commutator, sub_mul, mul_sub]
  abel

theorem commutator_sum_left {γ : Type*} (I : Finset γ) (A : γ → SpinOp d) (B : SpinOp d) :
    commutator (∑ i ∈ I, A i) B = ∑ i ∈ I, commutator (A i) B := by
  simp [commutator, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]

private theorem continuousOn_commutator {A B : ℝ → SpinOp d} {s : Set ℝ}
    (hA : ContinuousOn A s) (hB : ContinuousOn B s) :
    ContinuousOn (fun r => commutator (A r) (B r)) s :=
  (hA.mul hB).sub (hB.mul hA)

/-- Boundary-only Duhamel recurrence, with the initial commutator bounded by
the support-overlap indicator. All terms are evolved by the full propagator. -/
theorem Interaction.boundary_duhamel (Φ : Interaction d a b) (hab : a ≤ b)
    (hd : ∀ i, 0 < d i) {U : ℝ → ℝ → SpinOp d}
    (hU : IsPropagator Φ U) (hUc : ∀ s, Continuous (fun t => U t s))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t)
    {X Y : Finset ι} {A B : SpinOp d} (hA : SupportedOn X A) (hB : SupportedOn Y B) :
    ‖commutator (heisenberg U t s A) B‖ ≤ 2 * ‖A‖ * ‖B‖ * overlapIndicator X Y +
      2 * ‖A‖ * ∫ r in s..t,
        ∑ Z ∈ surface X, ‖commutator (heisenberg U r s (Φ.term Z r)) B‖ := by
  obtain ⟨V, hV, hVc, hVs⟩ := Φ.exists_internal_propagator hab hd X
  let A₀ := heisenberg V t s A
  have hA₀ : SupportedOn X A₀ :=
    supportedOn_mul (supportedOn_mul (supportedOn_adjoint (hVs t s)) hA) (hVs t s)
  have hA₀n : ‖A₀‖ = ‖A‖ := norm_unitary_conjugate (hV.unitary t ht s hs) A
  let P := fun r => V r s * A₀ * star (V r s)
  have hPs (r : ℝ) : SupportedOn X (P r) :=
    supportedOn_mul (supportedOn_mul (hVs r s) hA₀) (supportedOn_adjoint (hVs r s))
  have hPc : Continuous P := ((hVc s).mul continuous_const).mul (hVc s).star
  let Q := fun r => heisenberg U r s (P r)
  let J := fun r => ∑ Z ∈ surface X, Φ.term Z r
  let L := fun r => heisenberg U r s (J r)
  let F := fun r => commutator (Q r) B
  let G := fun r => Complex.I • commutator (commutator (L r) B) (Q r)
  have hconjCont {D : ℝ → SpinOp d} (hD : ContinuousOn D (Icc a b)) :
      ContinuousOn (fun r => heisenberg U r s (D r)) (Icc a b) :=
    ((hUc s).star.continuousOn.mul hD).mul (hUc s).continuousOn
  have hJc : ContinuousOn J (Icc a b) :=
    continuousOn_finsetSum _ fun Z _ => Φ.continuousOn_term Z
  have hLc : ContinuousOn L (Icc a b) := hconjCont hJc
  have hQc : ContinuousOn Q (Icc a b) := hconjCont hPc.continuousOn
  have hLh (r : ℝ) (hr : r ∈ Icc a b) : (L r).IsHermitian := by
    apply heisenberg_isHermitian
    change star (J r) = J r
    unfold J
    rw [star_sum]
    exact Finset.sum_congr rfl fun Z _ => Φ.isHermitian_term Z r hr
  have hBc : ContinuousOn (fun _ : ℝ => B) (Icc a b) := continuousOn_const
  have hIc : ContinuousOn (fun _ : ℝ => Complex.I) (Icc a b) := continuousOn_const
  have hGc : ContinuousOn G (Icc a b) :=
    hIc.smul (continuousOn_commutator (continuousOn_commutator hLc hBc) hQc)
  have hQ' (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt Q (Complex.I • commutator (L r) (Q r)) (Icc a b) r := by
    have hderiv := heisenberg_hasDerivWithinAt hU hr hs (Φ.isHermitian_hamiltonian r hr)
      (reverseHeisenberg_hasDerivWithinAt hV hr hs (Φ.isHermitian_internal X r hr) A₀)
    have h₁ :
        Complex.I • heisenberg U r s (commutator (Φ.hamiltonian r) (P r)) +
          heisenberg U r s ((-Complex.I) • commutator (Φ.internal X r) (P r)) =
        Complex.I • heisenberg U r s (commutator (Φ.hamiltonian r - Φ.internal X r) (P r)) := by
      rw [commutator_sub_left, heisenberg_smul, heisenberg_sub, smul_sub, neg_smul, sub_eq_add_neg]
    have h₂ : commutator (Φ.hamiltonian r - Φ.internal X r) (P r) = commutator (J r) (P r) := by
      rw [Φ.external_commutator (hPs r) hr]
      exact (commutator_sum_left _ _ _).symm
    rw [h₁, h₂, heisenberg_commutator hU hr hs] at hderiv
    exact hderiv
  have hF' (r : ℝ) (hr : r ∈ Icc a b) :
      HasDerivWithinAt F (Complex.I • commutator (L r) (F r) + G r) (Icc a b) r := by
    have hv := ((hQ' r hr).mul_const B).sub ((hQ' r hr).const_mul B)
    have heq :
        (Complex.I • commutator (L r) (Q r)) * B -
          B * (Complex.I • commutator (L r) (Q r)) =
        Complex.I • commutator (L r) (F r) + G r := by
      simp only [commutator, F, G, smul_sub, mul_sub, sub_mul, smul_mul_assoc,
        mul_smul_comm, mul_assoc]
      abel
    rw [heq] at hv
    exact hv
  have hstate : P t = A := by
    have hv : V t s * star (V t s) = 1 := Matrix.mem_unitaryGroup_iff.mp (hV.unitary t ht s hs)
    change V t s * (star (V t s) * A * V t s) * star (V t s) = A
    calc
      _ = (V t s * star (V t s)) * A * (V t s * star (V t s)) := by simp only [mul_assoc]
      _ = _ := by rw [hv, one_mul, mul_one]
  have hFt : F t = commutator (heisenberg U t s A) B := by
    dsimp only [F, Q]
    rw [hstate]
  have hFs : F s = commutator A₀ B := by
    simp [F, Q, P, heisenberg, hU.identity s hs, hV.identity s hs]
  have hFsB : ‖F s‖ ≤ 2 * ‖A‖ * ‖B‖ * overlapIndicator X Y := by
    by_cases hXY : Disjoint X Y
    · simp [hFs, overlapIndicator, hXY, commutator, (hA₀.commute hB hXY).eq]
    · rw [hFs, overlapIndicator, ite_eq_right hXY, mul_one]
      simpa only [hA₀n] using (norm_commutator_le A₀ B)
  let W : ℝ → ℝ := fun r => ∑ Z ∈ surface X, ‖commutator (heisenberg U r s (Φ.term Z r)) B‖
  have hWc : ContinuousOn W (Icc a b) :=
    continuousOn_finsetSum _ fun Z _ =>
      (continuousOn_commutator (hconjCont (Φ.continuousOn_term Z)) hBc).norm
  have hForce (r : ℝ) (hr : r ∈ Icc a b) : ‖G r‖ ≤ 2 * ‖A‖ * W r := by
    have hQn : ‖Q r‖ = ‖A‖ :=
      (norm_unitary_conjugate (hU.unitary r hr s hs) (P r)).trans <|
        (norm_reverse_unitary_conjugate (hV.unitary r hr s hs) A₀).trans hA₀n
    have hW : ‖commutator (L r) B‖ ≤ W r := by
      change ‖commutator (heisenberg U r s (∑ Z ∈ surface X, Φ.term Z r)) B‖ ≤ _
      rw [heisenberg_sum, commutator_sum_left]
      exact norm_sum_le _ _
    calc
      ‖G r‖ = ‖commutator (commutator (L r) B) (Q r)‖ := by simp [G, norm_smul]
      _ ≤ 2 * ‖commutator (L r) B‖ * ‖Q r‖ := norm_commutator_le _ _
      _ = 2 * ‖A‖ * ‖commutator (L r) B‖ := by rw [hQn]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have hForceI : (∫ r in s..t, ‖G r‖) ≤ 2 * ‖A‖ * ∫ r in s..t, W r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hst
      ((hGc.norm.mono hsub).intervalIntegrable_of_Icc hst)
      (((continuousOn_const.mul hWc).mono hsub).intervalIntegrable_of_Icc hst)
      (fun r hr => hForce r (hsub hr))
  rw [← hFt]
  exact (duhamel_norm_le hab L F G hLc hLh hGc hF' hs ht hst).trans (add_le_add hFsB hForceI)

end TruthMines.Core.OperatorTheory.ManyBody.LiebRobinson
