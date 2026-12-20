module

public import TruthMines.VacuumApparentHorizonPenrose.Defs

/-!
# Pure 4D Einstein Vacuum Counterexample to the Future-Only Outermost-MOTS Penrose Inequality

This module states the headline results of `TruthMines.VacuumApparentHorizonPenrose`:

1. **`schwarzschild_isotropic_saturates_apparent_horizon_penrose`** (Calibration & non-vacuity
   witness): For every `m > 0`, the time-symmetric isotropic Schwarzschild initial data
   `g_{ij}(x) = (1 + m / (2 ‖x‖))⁴ δ_{ij}`, `k = 0` on `ℝ³ \ {0}` satisfies
   `IsCompleteTwoEndedAFVacuumData3 g 0 m 0 m`, its minimal throat `{‖x‖ = m / 2}` is an
   outermost future MOTS (`IsOutermostFutureMOTSP3`) with carrier `Metric.sphere 0 (m / 2)`, and
   its intrinsic Riemannian area equals `16 * π * m²`, certifying the exact normalization of
   `admEnergySphere3` and `riemannianSurfaceAreaP3`.
2. **`exists_pure_vacuum_outermost_mots_violating_penrose_inequality`** (Main theorem):
   There exist a complete, smooth (`C^∞`), two-ended asymptotically flat 3D **Einstein vacuum**
   initial data set `(g, k)` on `ℝ³ \ {0}` with zero ADM linear momentum `P_ADM = 0` and strictly
   positive ADM mass `m_ADM = E_ADM > 0`, together with a smooth (`C^∞`) outermost future
   marginally outer trapped surface `S_H` (`IsOutermostFutureMOTSP3 g k S_H`, coinciding with the
   topological boundary `∂T_Σ⁺` of the future outer trapped region across *all* arbitrary `C²`
   bounding closed `2`-surfaces without symmetry or graphicality restrictions) such that
   `tr_{S_H,g} k > 0` and `H_g - tr_{S_H,g} k < 0` pointwise everywhere on `S_H`, and
   `16 * π * m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H`
   (equivalently `m_ADM < √(|S_H|_g / (16π))`).
3. **`pure_vacuum_apparent_horizon_penrose_conjecture_false`**: Direct negation of the pure-vacuum
   future-only outermost-MOTS (apparent-horizon) Penrose inequality `|∂T_Σ⁺|_g ≤ 16 * π * m_ADM²`
   (Mars, *Class. Quantum Grav.* **26** (2009), 193001, §3 eq. (23) in pure vacuum; Ben-Dov,
   *Phys. Rev. D* **70** (2004), 124031, eq. (4) extended from dust matter to pure 4D Einstein
   vacuum; and Karkowski–Malec, *Acta Phys. Pol. B* **36** (2005), 59–73, §I & §VIII). Because
   `H_g - tr_{S_H,g} k < 0` on `S_H` while large exterior spheres satisfy `H_g - tr_S k > 0`, an
   intervening past-MOTS / MITS (`H_g - tr_S k = 0`) lies outside `S_H`, distinguishing the
   future-only outermost-MOTS formulation from MITS-excluding formulations (such as Cabrera
   Pacheco–Wolff, *J. Math. Phys.* **65** (2024), 072501, §3 eq. (19)) and from single-ended
   formulations (such as Da Xu, `arXiv:2512.04137v5`, Assumption 2.10).
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

/-- Isotropic Schwarzschild spatial 3-metric `g_{ij}(x) = (1 + m / (2 ‖x‖))⁴ δ_{ij}` on `ℝ³ \ {0}`. -/
def isotropicSchwarzschildMetric3 (m : ℝ) : Sym2Field3 :=
  fun x => ((1 + m / (2 * ‖x‖)) ^ 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)

/-- Zero extrinsic curvature tensor `k ≡ 0` on `ℝ³`. -/
def zeroSym2Field3 : Sym2Field3 :=
  fun _ => (0 : Matrix (Fin 3) (Fin 3) ℝ)

/-- **Calibration & Non-Vacuity Theorem (Schwarzschild Saturation)**:
For every `m > 0`, the time-symmetric isotropic Schwarzschild initial data
`(isotropicSchwarzschildMetric3 m, zeroSym2Field3)` on `ℝ³ \ {0}` is a complete, two-ended
asymptotically flat 3D Einstein vacuum initial data set of ADM energy `m`, ADM momentum `0`, and
ADM mass `m`, admitting an outermost future MOTS `S_throat` (the minimal sphere `{‖x‖ = m / 2}`)
whose intrinsic Riemannian area saturates `|S_throat|_g = 16 * π * m ^ 2`. -/
theorem schwarzschild_isotropic_saturates_apparent_horizon_penrose
    {m : ℝ} (hm : 0 < m) :
    IsCompleteTwoEndedAFVacuumData3
      (isotropicSchwarzschildMetric3 m) zeroSym2Field3 m 0 m ∧
    ∃ S_throat : BoundingSurfaceP3,
      S_throat.carrier = Metric.sphere (0 : Vec3) (m / 2) ∧
      IsOutermostFutureMOTSP3 (isotropicSchwarzschildMetric3 m) zeroSym2Field3 S_throat ∧
      riemannianSurfaceAreaP3 (isotropicSchwarzschildMetric3 m) S_throat =
        16 * Real.pi * m ^ 2 := by
  sorry

/-- **Main Theorem (Pure 4D Einstein Vacuum Counterexample to the Outermost-MOTS Penrose
Inequality)**:
There exist a complete, `C^∞` smooth, two-ended asymptotically flat 3D Einstein vacuum initial data
set `(g, k)` on `ℝ³ \ {0}` (`R_g + (tr_g k)² - |k|_g² = 0`, `(div_g k)_i - ∂_i (tr_g k) = 0`
everywhere on `ℝ³ \ {0}`) with zero ADM linear momentum `P_ADM = 0` and strictly positive ADM mass
`m_ADM > 0`, and a `C^∞` smooth outermost future marginally outer trapped surface `S_H`
(`IsOutermostFutureMOTSP3 g k S_H`, enclosing every weakly future outer trapped `C²` bounding
closed `2`-surface without symmetry or graphicality restrictions and coinciding with `∂T_Σ⁺`) such
that:
1. `S_H.definingFn` is `C^∞` smooth on `ℝ³ \ {0}`;
2. The pointwise favorable trace condition `0 < tr_{S_H,g} k` holds everywhere on `S_H`
   (together with `H_g - tr_{S_H,g} k < 0` everywhere on `S_H`); and
3. `16 * π * m_ADM ^ 2 < |S_H|_g` (equivalently `m_ADM < √(|S_H|_g / (16π))`). -/
theorem exists_pure_vacuum_outermost_mots_violating_penrose_inequality :
    ∃ (g k : Sym2Field3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
      0 < m_ADM ∧
      IsCompleteTwoEndedAFVacuumData3 g k m_ADM 0 m_ADM ∧
      ContDiffOn ℝ (⊤ : ℕ∞) S_H.definingFn puncturedSpace3 ∧
      IsOutermostFutureMOTSP3 g k S_H ∧
      (∀ x ∈ S_H.carrier, 0 < surfaceTrace3 g k S_H.definingFn x) ∧
      (∀ x ∈ S_H.carrier,
        meanCurvature3 g S_H.definingFn x - surfaceTrace3 g k S_H.definingFn x < 0) ∧
      16 * Real.pi * m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H := by
  sorry

/-- Statement of the pure-vacuum Outermost-MOTS (Apparent-Horizon) Penrose Inequality with
favorable trace `tr_{S_H,g} k ≥ 0`: for every complete two-ended asymptotically flat 3D Einstein
vacuum initial data set `(g, k)` with ADM mass `m_ADM` and every outermost future MOTS `S_H`
satisfying `tr_{S_H,g} k ≥ 0`, `m_ADM ≥ √(|S_H|_g / (16π))`. -/
def PureVacuumOutermostMOTSPenroseInequality : Prop :=
  ∀ (g k : Sym2Field3) (E_ADM : ℝ) (P_ADM : Vec3) (m_ADM : ℝ) (S_H : BoundingSurfaceP3),
    IsCompleteTwoEndedAFVacuumData3 g k E_ADM P_ADM m_ADM →
    IsOutermostFutureMOTSP3 g k S_H →
    (∀ x ∈ S_H.carrier, 0 ≤ surfaceTrace3 g k S_H.definingFn x) →
    Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) ≤ m_ADM

/-- **Corollary**: The Outermost-MOTS (Apparent-Horizon) Penrose Inequality fails in pure 4D
Einstein vacuum, even when `P_ADM = 0` and the pointwise favorable trace condition
`tr_{S_H,g} k > 0` holds everywhere on the outermost MOTS `S_H = ∂T_Σ⁺`. -/
theorem pure_vacuum_apparent_horizon_penrose_conjecture_false :
    ¬ PureVacuumOutermostMOTSPenroseInequality := by
  intro hConj
  obtain ⟨g, k, m_ADM, S_H, hm_pos, hData, _, hMOTS, hTrPos, _, hAreaGt⟩ :=
    exists_pure_vacuum_outermost_mots_violating_penrose_inequality
  have hTrNonneg : ∀ x ∈ S_H.carrier, 0 ≤ surfaceTrace3 g k S_H.definingFn x :=
    fun x hx => le_of_lt (hTrPos x hx)
  have hLe : Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) ≤ m_ADM :=
    hConj g k m_ADM 0 m_ADM S_H hData hMOTS hTrNonneg
  have hPiPos : 0 < 16 * Real.pi := by positivity
  have hDivGt : m_ADM ^ 2 < riemannianSurfaceAreaP3 g S_H / (16 * Real.pi) :=
    (lt_div_iff₀ hPiPos).mpr (by linarith)
  have hSqLe : riemannianSurfaceAreaP3 g S_H / (16 * Real.pi) ≤ m_ADM ^ 2 := by
    have hNonneg : 0 ≤ riemannianSurfaceAreaP3 g S_H / (16 * Real.pi) :=
      le_trans (sq_nonneg m_ADM) (le_of_lt hDivGt)
    have hSqrtNn : 0 ≤ Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)) :=
      Real.sqrt_nonneg _
    calc riemannianSurfaceAreaP3 g S_H / (16 * Real.pi)
        = (Real.sqrt (riemannianSurfaceAreaP3 g S_H / (16 * Real.pi))) ^ 2 :=
          (Real.sq_sqrt hNonneg).symm
      _ ≤ m_ADM ^ 2 := pow_le_pow_left₀ hSqrtNn hLe 2
  exact (not_le_of_gt hDivGt) hSqLe

end TruthMines.VacuumApparentHorizonPenrose
