module

public import TruthMines.MarcusDeOliveiraOrderFour.Definite
public import TruthMines.MarcusDeOliveiraOrderFour.Questions
public import Mathlib.Topology.Instances.Matrix

/-! # Removing repeated spectral entries

A linear perturbation with distinct slopes has only finitely many collisions.
The projected pencil is continuous even when its spin normalization vanishes.
Any strict supporting separation can also be perturbed while keeping its
unitary matrix and its separating real direction fixed.
-/

@[expose] public section
namespace TruthMines.MarcusDeOliveiraOrderFour
open Matrix Filter
open scoped Topology

def perturbQuartet (a : Quartet) (t : ℂ) : Quartet := fun i => a i + (i.val : ℂ) * t

@[simp] theorem perturbQuartet_zero (a : Quartet) : perturbQuartet a 0 = a := by
  funext i
  simp [perturbQuartet]

private theorem avoid_collision (u v r s : ℂ) (hrs : r ≠ s) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), u + r*t ≠ v + s*t := by
  have havoid (z : ℂ) : ∀ᶠ t in 𝓝[≠] (0:ℂ), t ≠ z := by
    rcases eq_or_ne z 0 with rfl | hz
    · exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin hz.symm
  filter_upwards [havoid ((v-u)/(r-s))] with t ht h
  apply ht
  apply (eq_div_iff (sub_ne_zero.mpr hrs)).2
  linear_combination h

theorem eventually_quartetWeight_nonzero (a : Quartet) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), quartetWeight (perturbQuartet a t) ≠ 0 := by
  have hp (i j : Fin 4) (hij : (i.val : ℂ) ≠ (j.val : ℂ)) :
      ∀ᶠ t in 𝓝[≠] (0:ℂ), perturbQuartet a t i ≠ perturbQuartet a t j :=
    avoid_collision _ _ _ _ hij
  filter_upwards [hp 0 1 (by norm_num), hp 2 3 (by norm_num), hp 0 2 (by norm_num),
    hp 3 1 (by norm_num), hp 0 3 (by norm_num), hp 1 2 (by norm_num)]
    with t h01 h23 h02 h31 h03 h12
  simp [quartetWeight, splitWeight, sub_ne_zero, h01, h23, h02, h31, h03, h12]

theorem continuous_projectedPencil_perturb (a b : Quartet) (η : ℂ) :
    Continuous fun t => projectedPencil η (differenceProducts (perturbQuartet a t)
      (perturbQuartet b t)) := by
  apply continuous_matrix
  intro u v
  simp only [projectedPencil, vertexPencil, Matrix.of_apply]
  split_ifs <;> (try simp only [pairingEntry, signedEntry, reindexValues,
    differenceProducts, perturbQuartet]) <;> fun_prop

/-- No assumption on eigenvalue multiplicities remains in this vertex-height invariant. -/
theorem projectedPencil_det_zero (a b : Quartet) (η : ℂ) :
    (projectedPencil η (differenceProducts a b)).det = 0 := by
  let f := fun t => (projectedPencil η (differenceProducts (perturbQuartet a t)
    (perturbQuartet b t))).det
  have hf : Continuous f := (continuous_projectedPencil_perturb a b η).matrix_det
  have hz : f =ᶠ[𝓝[≠] (0:ℂ)] fun _ => 0 := by
    filter_upwards [eventually_quartetWeight_nonzero a, eventually_quartetWeight_nonzero b]
      with t ha hb
    exact projectedPencil_det_zero_of_nondegenerate _ _ _ (mul_ne_zero ha hb)
  have h₁ : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto f (𝓝[≠] (0:ℂ)) (𝓝 0) := tendsto_const_nhds.congr' hz.symm
  simpa [f] using tendsto_nhds_unique h₁ h₂

/-- All twenty-four strict inequalities persist, for the very same transition
matrix and the very same separating direction. Unitarity is not needed here. -/
theorem strict_separator_has_distinct_spectra (a b : Quartet)
    (U : Matrix (Fin 4) (Fin 4) ℂ) (η : ℂ)
    (hs : ∀ σ, (η * (diagonal a + U * diagonal b * U.conjTranspose).det).re <
      (η * vertex a b σ).re) :
    ∃ a' b' : Quartet, quartetWeight a' * quartetWeight b' ≠ 0 ∧
      ∀ σ, (η * (diagonal a' + U * diagonal b' * U.conjTranspose).det).re <
        (η * vertex a' b' σ).re := by
  let A := perturbQuartet a
  let B := perturbQuartet b
  have hd (c : Quartet) : Continuous fun t => diagonal (perturbQuartet c t) := by
    apply continuous_matrix
    intro i j
    by_cases h : i = j <;> simp [h, perturbQuartet] <;> fun_prop
  have hleft : Continuous fun t => (η * (diagonal (A t) +
      U * diagonal (B t) * U.conjTranspose).det).re := by
    dsimp only [A, B]
    fun_prop
  have hright (σ : Equiv.Perm (Fin 4)) : Continuous fun t => (η * vertex (A t) (B t) σ).re := by
    unfold vertex
    dsimp only [A, B, perturbQuartet]
    fun_prop
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ σ, (η * (diagonal (A t) +
      U * diagonal (B t) * U.conjTranspose).det).re < (η * vertex (A t) (B t) σ).re := by
    apply eventually_all.2
    intro σ
    have h0 : (η * (diagonal (A 0) + U * diagonal (B 0) * U.conjTranspose).det).re <
        (η * vertex (A 0) (B 0) σ).re := by simpa [A,B] using hs σ
    exact (hleft.continuousAt.tendsto.eventually_lt
      (hright σ).continuousAt.tendsto h0).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ha, hb, ht⟩ := ((eventually_quartetWeight_nonzero a).and
    ((eventually_quartetWeight_nonzero b).and he)).exists
  exact ⟨A t, B t, mul_ne_zero ha hb, ht⟩

end TruthMines.MarcusDeOliveiraOrderFour
