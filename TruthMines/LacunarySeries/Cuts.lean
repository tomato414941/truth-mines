module

public import TruthMines.LacunarySeries.Profile

/-!
# Cuts away from a finite union of lacunary supports

For each fixed clearance, every sufficiently late interval of some
bounded length admits a cut. Indeed an additional Hadamard support
cannot obstruct both of two well separated candidate cuts.
-/

@[expose] public section
noncomputable section

namespace TruthMines.LacunarySeries

open Filter
open scoped Classical

variable {ι : Type} {u : ι → ℕ → ℕ} {ρ : ι → ℝ} {D : ℝ}

/-- The cut is at least `D` away from each supported exponent. -/
def Clear (u : ι → ℕ → ℕ) (D x : ℝ) : Prop :=
  ∀ i k, D ≤ |(u i k : ℝ) - x|

private theorem two_cuts {v : ℕ → ℕ} {q : ℝ} (h : Hadamard v q) (L D : ℝ) :
    ∀ᶠ x in (atTop : Filter ℝ),
      ∀ a ∈ Set.Icc x (x + L), ∀ b ∈ Set.Icc (x + (L + 2*D)) (x + (L + 2*D) + L),
        (∀ k, D ≤ |(v k : ℝ) - a|) ∨ ∀ k, D ≤ |(v k : ℝ) - b| := by
  have hq := sub_pos.mpr h.gt
  filter_upwards [eventually_gt_atTop ((2*L + 4*D)/(q-1) + D)] with x hx
  rintro a ⟨ha,ha'⟩ b ⟨hb,hb'⟩
  by_contra! hbad
  obtain ⟨⟨k,hk⟩,l,hl⟩ := hbad
  obtain ⟨hk₁,hk₂⟩ := abs_lt.mp hk
  obtain ⟨hl₁,hl₂⟩ := abs_lt.mp hl
  have hkl : k < l := h.strictMono.lt_iff_lt.mp (Nat.cast_lt.mp
    (show (v k : ℝ) < v l by linarith))
  have hg := (div_lt_iff₀ hq).mp (show (2*L + 4*D)/(q-1) < (v k : ℝ) by linarith)
  linarith [h.gap hkl]

theorem clear_cuts [Finite ι] (hu : ∀ i, Hadamard (u i) (ρ i)) (hD : 0 ≤ D) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in (atTop : Filter ℝ),
      ∃ a ∈ Set.Icc x (x + L), Clear u D a := by
  let := Fintype.ofFinite ι
  suffices ∀ I : Finset ι, ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ x in (atTop : Filter ℝ),
      ∃ a ∈ Set.Icc x (x + L), ∀ i ∈ I, ∀ k, D ≤ |(u i k : ℝ) - a| by
    simpa [Clear] using this Finset.univ
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, .of_forall fun x => ⟨x,by simp,by simp⟩⟩
  | @insert i I _ ih =>
    obtain ⟨L,hL,hgood⟩ := ih
    refine ⟨2*L+2*D, by positivity, ?_⟩
    filter_upwards [hgood, (tendsto_atTop_add_const_right atTop (L+2*D) tendsto_id).eventually hgood,
      two_cuts (hu i) L D] with x hx hy hh
    obtain ⟨a,ha,ha'⟩ := hx
    obtain ⟨b,hb,hb'⟩ := hy
    change b ∈ Set.Icc (x + (L+2*D)) (x + (L+2*D) + L) at hb
    rcases hh a ha b hb with h | h
    · refine ⟨a,⟨ha.1, by linarith [ha.2]⟩,?_⟩
      simpa only [Finset.forall_mem_insert] using And.intro h ha'
    · refine ⟨b,⟨by linarith [hb.1], by linarith [hb.2]⟩,?_⟩
      simpa only [Finset.forall_mem_insert] using And.intro h hb'

end TruthMines.LacunarySeries
