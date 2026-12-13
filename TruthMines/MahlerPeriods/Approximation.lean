module

public import TruthMines.MahlerPeriods.SampledLevels

/-!
# Approximation to arbitrary exponential precision

The degree budget is fixed *before* the requested precision. The cost-free
small parameters are what makes analytic expansions fit this condition.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Transcendence

variable {ι κ : Type} {x : ι → ℕ → ℚ} {y : κ → ℕ → ℚ}
    {d k l : ℕ} {a b : ℂ}

/-- For each requested precision there is a polynomial approximant of
filtered degree at most `k` along the chosen ultrafilter. -/
def Approximates (x : ι → ℕ → ℚ) (k : ℕ) (a : ℂ) : Prop :=
  ∀ w : ℝ, ∃ u ∈ level x k, (fun _ : ℕ => a) - u ∈ growth (-w)

theorem Approximates.mono (h : Approximates x k a) (hxy : Set.range x ⊆ Set.range y)
    (hkl : k ≤ l) : Approximates y l a := by
  intro w
  obtain ⟨u, hu, he⟩ := h w
  exact ⟨u, level_mono hkl (level_mono_coords hxy hu), he⟩

theorem Approximates.algebraic (x : ι → ℕ → ℚ) (a : qbar) :
    Approximates x 0 (a : ℂ) := by
  intro w
  refine ⟨fun _ => a, pow_le_level ?_, by rw [sub_self]; exact Submodule.zero_mem _⟩
  rw [pow_zero]
  exact Submodule.mem_one.mpr ⟨a, rfl⟩

theorem Approximates.add (ha : Approximates x k a) (hb : Approximates x l b) :
    Approximates x (max k l) (a + b) := by
  intro w
  obtain ⟨u, hu, he⟩ := ha w
  obtain ⟨v, hv, hf⟩ := hb w
  refine ⟨u + v, Submodule.add_mem _ (level_mono (le_max_left k l) hu)
    (level_mono (le_max_right k l) hv), ?_⟩
  convert (growth (-w)).add_mem he hf using 1
  ext n
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

theorem Approximates.mul (ha : Approximates x k a) (hb : Approximates x l b) :
    Approximates x (k + l) (a * b) := by
  intro w
  obtain ⟨u, hu, he⟩ := ha (max w 0)
  obtain ⟨v, hv, hf⟩ := hb w
  refine ⟨u * v, level_mul (Submodule.mul_mem_mul hu hv), ?_⟩
  have hu' : u ∈ growth 0 := by
    have := (growth 0).sub_mem (growth.const a)
      (growth.mono (neg_nonpos.mpr (le_max_right _ _)) he)
    rwa [sub_sub_cancel] at this
  have h₁ := growth.mul (growth.mono (neg_le_neg (le_max_left w 0)) he) (growth.const b)
  have h₂ := growth.mul hu' hf
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  convert (growth (-w)).add_mem h₁ h₂ using 1
  ext n
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  ring

/-- An approximable constant acts on the observed filtration with
bounded degree cost, independently of the precision and input degree. -/
theorem Approximates.acts {H w : ℝ}
    (hx : generators x ≤ (growth H).restrictScalars qbar) (h : Approximates x d a) :
    ∀ u ∈ observed x w k, a • u ∈ observed x w (k + d) := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨z, hz, he⟩ := h (w + k * H)
  refine ⟨v * z, level_mul (Submodule.mul_mem_mul hv hz), ?_⟩
  change sample w (v * z) = a • sample w v
  rw [← map_smul, eq_comm, sample_eq]
  have hmul := growth.mul he (show v ∈ growth (k * H) from level_growth hx k hv)
  rw [neg_add, neg_add_cancel_right, sub_mul, mul_comm z] at hmul
  exact hmul

end TruthMines.MahlerPeriods
