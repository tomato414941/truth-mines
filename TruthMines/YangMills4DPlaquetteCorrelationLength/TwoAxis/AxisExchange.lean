module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis.SliceTrace

/-!
# Exchange of the two long axes

Reflecting the lattice in the diagonal of the directions `0, 1` maps the partition function with
extents `(a, b, ℓ, ℓ')` to the one with extents `(b, a, ℓ, ℓ')`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis

open MeasureTheory Matrix
open TruthMines.Core.MeasureTheory.GaugeTheory

variable {L : Fin 4 → ℕ}

/-- The exchange of the directions `0` and `1`. -/
def flip : Equiv.Perm (Fin 4) := Equiv.swap 0 1

@[simp] theorem flip_flip (μ : Fin 4) : flip (flip μ) = μ := Equiv.swap_apply_self 0 1 μ

/-- Relabel the coordinates of a site. -/
def flipSite (L : Fin 4 → ℕ) : Site4D L ≃ Site4D (L ∘ flip) where
  toFun x μ := x (flip μ)
  invFun y μ := cast (by simp) (y (flip μ))
  left_inv x := by
    funext μ
    have h : ∀ ν (e : ν = μ), cast (congrArg (fun i => ZMod (L i)) e) (x ν) = x μ := by
      rintro ν rfl; rfl
    exact h _ (flip_flip μ)
  right_inv y := by
    funext μ
    have h : ∀ ν (e : ν = μ) , cast (congrArg (fun i => ZMod ((L ∘ flip) i)) e) (y ν) = y μ := by
      rintro ν rfl; rfl
    exact h _ (flip_flip μ)

theorem flipSite_shift (x : Site4D L) (μ : Fin 4) :
    flipSite L (shiftSite x (flip μ)) = shiftSite (flipSite L x) μ := by
  funext ν
  change shiftSite x (flip μ) (flip ν) = _
  unfold shiftSite
  by_cases h : ν = μ
  · subst h
    rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (flip.injective h')]
    rfl

/-- Relabel links. -/
def flipLink (L : Fin 4 → ℕ) : Link4D L ≃ Link4D (L ∘ flip) :=
  (flipSite L).prodCongr flip

/-- Pull a gauge field on the flipped lattice back. -/
def flipField (U : GaugeConfig 2 (L ∘ flip)) : GaugeConfig 2 L := fun e => U (flipLink L e)

variable [∀ μ, NeZero (L μ)]

instance (μ : Fin 4) : NeZero ((L ∘ flip) μ) := inferInstanceAs (NeZero (L (flip μ)))

theorem measurePreserving_flipField :
    MeasurePreserving (flipField (L := L)) (configHaar 2 (L ∘ flip)) (configHaar 2 L) := by
  have h := measurePreserving_piCongrLeft (α := fun _ : Link4D L => SUN 2)
    (fun _ => sunHaar 2) (flipLink L).symm
  unfold configHaar
  convert h using 1
  funext U e
  obtain ⟨e, rfl⟩ := (flipLink L).symm.surjective e
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  change U (flipLink L ((flipLink L).symm e)) = U e
  rw [Equiv.apply_symm_apply]

/-- The defect of a pair of directions. -/
noncomputable def pairDefect (k : ZMod 2) (U : GaugeConfig 2 L) (x : Site4D L) (μ ν : Fin 4) : ℝ :=
  1 - (center ((if (μ, ν) = (2, 3) ∧ x 2 = -1 ∧ x 3 = -1 then 1 else 0) +
      (if (μ, ν) = (0, 1) ∧ x 0 = -1 ∧ x 1 = -1 then k else 0)) *
    (U (x, μ) * U (shiftSite x μ, ν) * (U (shiftSite x ν, μ))⁻¹ * (U (x, ν))⁻¹)).1.trace.re / 2

theorem twistedAction_eq_pairDefect (k : ZMod 2) (U : GaugeConfig 2 L) :
    twistedAction k U = ∑ x, (pairDefect k U x 0 1 + pairDefect k U x 0 2 + pairDefect k U x 0 3 +
      pairDefect k U x 1 2 + pairDefect k U x 1 3 + pairDefect k U x 2 3) := by
  refine (sum_plaquette (pairDefect k U)).trans (Finset.sum_congr rfl fun x _ => ?_)
  simp only [Fin.sum_univ_three]
  have h0 : (0 : Fin 3).succ = (1 : Fin 4) := rfl
  have h1 : (1 : Fin 3).succ = (2 : Fin 4) := rfl
  have h2 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  rw [h0, h1, h2]
  simp [show ¬ (1 : Fin 3) < 0 by decide, show ¬ (2 : Fin 3) < 0 by decide,
    show ¬ (2 : Fin 3) < 1 by decide]
  ring

omit [∀ μ, NeZero (L μ)] in
theorem pairDefect_flipField (k : ZMod 2) (U : GaugeConfig 2 (L ∘ flip)) (x : Site4D L)
    {μ ν : Fin 4} (h : (μ, ν) = (0, 2) ∨ (μ, ν) = (0, 3) ∨ (μ, ν) = (1, 2) ∨ (μ, ν) = (1, 3) ∨
      (μ, ν) = (2, 3)) :
    pairDefect k (flipField U) x μ ν = pairDefect k U (flipSite L x) (flip μ) (flip ν) := by
  have hs : ∀ μ, flipSite L (shiftSite x μ) = shiftSite (flipSite L x) (flip μ) := fun μ => by
    rw [← flipSite_shift, flip_flip]
  have hU : ∀ y ν, flipField U (y, ν) = U (flipSite L y, flip ν) := fun _ _ => rfl
  unfold pairDefect
  simp only [hU, hs]
  congr 6
  rcases h with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  all_goals simp [flip, Equiv.swap_apply_def]
  change _ = center (if ((2 : Fin 4), (3 : Fin 4)) = (2, 3) ∧ x 2 = -1 ∧ x 3 = -1 then 1 else 0)
  simp only [true_and]

omit [∀ μ, NeZero (L μ)] in
theorem pairDefect_flipField_zero_one (k : ZMod 2) (U : GaugeConfig 2 (L ∘ flip)) (x : Site4D L) :
    pairDefect k (flipField U) x 0 1 = pairDefect k U (flipSite L x) 0 1 := by
  have hs : ∀ μ, flipSite L (shiftSite x μ) = shiftSite (flipSite L x) (flip μ) := fun μ => by
    rw [← flipSite_shift, flip_flip]
  have hU : ∀ y ν, flipField U (y, ν) = U (flipSite L y, flip ν) := fun _ _ => rfl
  have f0 : flip 0 = 1 := rfl
  have f1 : flip 1 = 0 := rfl
  unfold pairDefect
  simp only [hU, hs, f0, f1]
  set A := U (flipSite L x, 0) * U (shiftSite (flipSite L x) 0, 1) *
    (U (shiftSite (flipSite L x) 1, 0))⁻¹ * (U (flipSite L x, 1))⁻¹ with hA
  have hinv : U (flipSite L x, 1) * U (shiftSite (flipSite L x) 1, 0) *
      (U (shiftSite (flipSite L x) 0, 1))⁻¹ * (U (flipSite L x, 0))⁻¹ = A⁻¹ := by
    rw [hA]; group
  rw [hinv, ← trace_inv_re, _root_.mul_inv_rev, inv_inv, center_inv, ← center_comm]
  congr 6
  change _ = center (_ + if True ∧ x 1 = -1 ∧ x 0 = -1 then k else 0)
  simp [and_comm]

theorem twistedAction_flipField (k : ZMod 2) (U : GaugeConfig 2 (L ∘ flip)) :
    twistedAction k (flipField U) = twistedAction k U := by
  rw [twistedAction_eq_pairDefect, twistedAction_eq_pairDefect, ← Equiv.sum_comp (flipSite L)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [pairDefect_flipField_zero_one, pairDefect_flipField k U x (by simp),
    pairDefect_flipField k U x (by simp), pairDefect_flipField k U x (by simp),
    pairDefect_flipField k U x (by simp), pairDefect_flipField k U x (by simp)]
  have f0 : flip 0 = 1 := rfl
  have f1 : flip 1 = 0 := rfl
  have f2 : flip 2 = 2 := rfl
  have f3 : flip 3 = 3 := rfl
  rw [f0, f1, f2, f3]
  ring

theorem twistedPartition_flip (β : ℝ) : twistedPartition (L ∘ flip) β = twistedPartition L β := by
  have h : ∀ k, fluxPartition (L ∘ flip) k β = fluxPartition L k β := by
    intro k
    unfold fluxPartition
    have hc : Continuous fun U : GaugeConfig 2 L => Real.exp (-(β * twistedAction k U)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_twistedAction k)).neg
    have h1 := integral_map (μ := configHaar 2 (L ∘ flip))
      (measurePreserving_flipField (L := L)).measurable.aemeasurable hc.aestronglyMeasurable
    rw [measurePreserving_flipField.map_eq] at h1
    simp only [twistedAction_flipField] at h1
    exact h1.symm
  rw [twistedPartition, twistedPartition, h, h]

end TruthMines.YangMills4DPlaquetteCorrelationLength.TwoAxis
