module

public import TruthMines.RegularSidorenko.Gluing
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

open scoped Classical
open Finset Filter Topology
noncomputable section
namespace RegularSidorenko

variable {X B : Type} [Fintype X] [Fintype B] {μ : X → ℝ} {d : ℕ}

private theorem compact_unit (hμ : ∀ x, 0 < μ x) (hd : 0 < d) :
    IsCompact (unitSet μ d) := by
  let bound := fun x => max 1 (1 / μ x)
  apply (isCompact_Icc (a := (0 : X → ℝ)) (b := bound)).of_isClosed_subset
  · have hc : Continuous (fun f : X → ℝ => ∑ x, μ x * f x ^ d) := by fun_prop
    exact (isClosed_Ici (a := (0 : X → ℝ))).inter (isClosed_eq hc continuous_const)
  · rintro f ⟨hf,hs⟩
    refine ⟨hf, fun x => ?_⟩
    rcases le_total (f x) 1 with h|h
    · exact le_max_of_le_left h
    apply le_max_of_le_right
    apply (le_self_pow₀ h hd.ne').trans
    rw [le_div_iff₀ (hμ _), mul_comm, ← hs]
    exact single_le_sum (f := fun x => μ x * f x ^ d)
      (fun i _ => mul_nonneg (hμ _).le (pow_nonneg (hf _) _)) (mem_univ x)

/-- A compactness argument chooses the number of isolated vertices per block
before choosing the number of blocks. -/
theorem amplify (hμ : ∀ x, 0 < μ x) (hp : ∑ x, μ x = 1) (hd : 0 < d)
    {A F : (B → X → ℝ) → ℝ} (ca : Continuous A) (cf : Continuous F)
    (an : ∀ f, (∀ b, f b ∈ unitSet μ d) → 0 ≤ A f)
    (fnn : ∀ f, (∀ b, f b ∈ unitSet μ d) → 0 ≤ F f)
    (hlt : ∀ f, (∀ b, f b ∈ unitSet μ d) → f ≠ 1 → F f < 1)
    (hbad : A 1 < 1) (hone : F 1 ≤ 1) :
    ∃ (m : ℕ) (ρ : ℝ), 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ f, (∀ b, f b ∈ unitSet μ d) → A f * F f ^ m ≤ ρ := by
  let K := Set.univ.pi (fun _ : B => unitSet μ d)
  have hk : IsCompact K := isCompact_univ_pi (fun _ => compact_unit hμ hd)
  have hk1 : (1 : B → X → ℝ) ∈ K := fun _ _ =>
    ⟨fun _ => zero_le_one, by simpa using hp⟩
  let T := fun n : ℕ => {f | A f * F f ^ n < 1} ∪ {f | F f > 1 ∨ F f < 0 ∨ A f < 0}
  have ct : K ⊆ ⋃ n, T n := by
    intro f hf
    apply Set.mem_iUnion.mpr
    by_cases h : f = 1
    · exact ⟨0, Or.inl (by simp [h, hbad])⟩
    have hu : ∀ b, f b ∈ unitSet μ d := fun b => hf b (Set.mem_univ _)
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (fnn f hu) (hlt f hu h)).const_mul (A f)
    rw [mul_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    exact ⟨n, Or.inl hn⟩
  have opT : ∀ n, IsOpen (T n) := fun n =>
    (isOpen_lt (ca.mul (cf.pow n)) continuous_const).union
      ((isOpen_lt continuous_const cf).union ((isOpen_lt cf continuous_const).union
        (isOpen_lt ca continuous_const)))
  have mt : Monotone T := by
    intro i j hij f hf
    rcases hf with h|h
    · by_cases hf' : F f > 1 ∨ F f < 0 ∨ A f < 0
      · exact Or.inr hf'
      push Not at hf'
      exact Or.inl (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hf'.2.1 hf'.1 hij) hf'.2.2) h)
    · exact Or.inr h
  obtain ⟨m, hm⟩ := hk.elim_directed_cover T opT ct mt.directed_le
  obtain ⟨f, hf, hmax⟩ := hk.exists_isMaxOn ⟨1,hk1⟩ ((ca.mul (cf.pow m)).continuousOn)
  have hu : ∀ b, f b ∈ unitSet μ d := fun b => hf b (Set.mem_univ _)
  have hh : A f * F f ^ m < 1 := by
    by_cases he : f = 1
    · subst f
      exact lt_of_le_of_lt (mul_le_of_le_one_right (an 1 hu)
        (pow_le_one₀ (fnn 1 hu) hone)) hbad
    exact (hm hf).resolve_right (not_or.mpr ⟨(hlt f hu he).not_gt,
      not_or.mpr ⟨(fnn f hu).not_gt,(an f hu).not_gt⟩⟩)
  exact ⟨m,_,mul_nonneg (an f hu) (pow_nonneg (fnn f hu) _),hh,
    fun g hg => hmax (show g ∈ K from fun b _ => hg b)⟩

lemma product_test (hμ : ∀ x, 0 < μ x) (hd : 0 < d) (v : Fin d → X → ℝ)
    (hn : ∀ i x, 0 ≤ v i x) :
    (∑ x, μ x * ∏ i, v i x) ≤
      ∑ i, (d : ℝ)⁻¹ * ∑ x, μ x * v i x ^ d := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  have h := Real.geom_mean_le_arith_mean_weighted univ (fun _ : Fin d => (d : ℝ)⁻¹)
    (fun i => v i x ^ d) (fun _ _ => by positivity) (by simp [hd.ne'])
    (fun i _ => pow_nonneg (hn i _) _)
  simp_rw [Real.pow_rpow_inv_natCast (hn _ _) hd.ne'] at h
  refine (mul_le_mul_of_nonneg_left h (hμ x).le).trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

end RegularSidorenko
