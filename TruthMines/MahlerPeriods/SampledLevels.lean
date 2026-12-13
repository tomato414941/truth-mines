module

public import TruthMines.MahlerPeriods.Boxes

/-!
# Dimensions of sampled levels

Choose a rational basis of the germs represented by one box. The size of
this basis is the correct scale for *both* dimension bounds, even if the
coordinates satisfy arbitrary polynomial relations along the ultrafilter.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Module Core.NumberTheory.Transcendence

variable {ι κ : Type} {x : ι → ℕ → ℚ} {w H : ℝ} {D k : ℕ}

def observed (x : ι → ℕ → ℚ) (w : ℝ) (k : ℕ) : Submodule qbar (Sample w) :=
  (level x k).map ((sample w).restrictScalars qbar)

theorem observed_mono {l : ℕ} (h : k ≤ l) : observed x w k ≤ observed x w l :=
  Submodule.map_mono (level_mono h)

variable [Fintype ι]

theorem observed_finite (hx : generators x ≤ (growth H).restrictScalars qbar)
    (w : ℝ) (k : ℕ) : Module.Finite qbar (observed x w k) := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (k * H + w)
  have he : observed x w k ≤ (boxSpan x (k + J)).map ((sample w).restrictScalars qbar) :=
    (truncate_level hx hJ).trans (Submodule.map_mono pow_le_boxSpan)
  have : Module.Finite qbar (boxSpan x (k + J)) :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  exact Module.Finite.of_injective (Submodule.inclusion he) (Submodule.inclusion_injective he)

theorem observed_lower (hsub : CurvePeriods.IQComplex) (hH : 0 < H)
    (hD : 0 < D) (hw : 3 * (D * H) ≤ w)
    (hk : Fintype.card ι * D ≤ k)
    (hb : ∀ d : ℕ, HeightBound (fun a : Box ι d => monomial x a) (d * H))
    [Fintype κ] (e : κ → Box ι D)
    (hi : LinearIndependent ℚ (fun j => germ (monomial x (e j)))) :
    Fintype.card κ ≤ 2 * finrank Curves.periodField
      (Submodule.span Curves.periodField (observed x w k : Set (Sample w))) := by
  let z := fun j => sample w (complexify (monomial x (e j)))
  have ht : Set.range z ⊆ (observed x w k : Set (Sample w)) := by
    rintro _ ⟨j, rfl⟩
    exact ⟨_, level_mono hk (pow_le_level (boxSpan_le_pow (mem_boxSpan x (e j)))), rfl⟩
  have hf := observed_finite (generators_growth hb) w k
  have hf' : Module.Finite Curves.periodField
      (Submodule.span Curves.periodField (observed x w k : Set (Sample w))) := by
    let b := finBasis qbar (observed x w k)
    have he : Submodule.span qbar (Set.range ((observed x w k).subtype ∘ b)) = observed x w k := by
      rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [← he, Submodule.span_span_of_tower]
    exact Module.Finite.span_of_finite _ (Set.finite_range _)
  exact (sample_rank hsub (by positivity) hw ((hb D).comp e) hi).trans
    (Nat.mul_le_mul_left 2 (Submodule.finrank_mono (Submodule.span_mono ht)))

omit [Fintype ι] in
private theorem translate_span [Fintype κ] (v : ℕ → ℚ) {y : ℕ → ℚ} {z : κ → ℕ → ℚ}
    (hy : germ y ∈ Submodule.span ℚ (Set.range (germ ∘ z)))
    (P : Submodule qbar (Sample w))
    (hz : ∀ i, sample w (complexify (v * z i)) ∈ P) :
    sample w (complexify (v * y)) ∈ P := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hy
  have he : germ (v * (y - ∑ i, c i • z i)) = 0 := by
    simp only [map_mul, map_sub, map_sum, germ_smul]
    exact mul_eq_zero_of_right _ (sub_eq_zero.mpr hc.symm)
  have h := sample_of_germ_eq_zero w he
  rw [mul_sub, map_sub, map_sub, sub_eq_zero] at h
  rw [h, Finset.mul_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [mul_smul_comm, map_smul, LinearMap.map_smul_of_tower]
  exact P.smul_of_tower_mem _ (hz i)

theorem observed_upper [Fintype κ] [DecidableEq ι] (e : κ → Box ι D) (hD : 0 < D)
    (hg : Submodule.span ℚ (Set.range fun j => germ (monomial x (e j))) =
      Submodule.span ℚ (Set.range fun a : Box ι D => germ (monomial x a)))
    (hx : generators x ≤ (growth H).restrictScalars qbar)
    (J L : ℕ) (hJ : k * H + w ≤ J) (hL : k + J ≤ L * D) :
    finrank qbar (observed x w k) ≤ Fintype.card (Box ι L) * Fintype.card κ := by
  classical
  let z : Box ι L × κ → Sample w := fun p =>
    sample w (complexify (monomial x p.1 ^ D * monomial x (e p.2)))
  let P := Submodule.span qbar (Set.range z)
  have hP : Module.Finite qbar P := Module.Finite.span_of_finite _ (Set.finite_range _)
  have he : observed x w k ≤ P := by
    refine (truncate_level hx hJ).trans ?_
    have hpow := (pow_le_pow_right' (one_le_generators (x := x)) hL).trans pow_le_boxSpan
    refine (Submodule.map_mono hpow).trans ?_
    rw [Submodule.map_le_iff_le_comap, boxSpan, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, r, hr⟩ := split_monomial x hD L b
    change sample w (complexify (monomial x b)) ∈ P
    rw [hr]
    have hm : germ (monomial x r) ∈ Submodule.span ℚ
        (Set.range fun j => germ (monomial x (e j))) := by
      rw [hg]
      exact Submodule.subset_span (Set.mem_range_self r)
    exact translate_span (z := fun j => monomial x (e j)) _ hm P
      (fun j => Submodule.subset_span (Set.mem_range_self (a, j)))
  exact (Submodule.finrank_mono he).trans ((finrank_range_le_card z).trans_eq
    (Fintype.card_prod ..))

end TruthMines.MahlerPeriods
