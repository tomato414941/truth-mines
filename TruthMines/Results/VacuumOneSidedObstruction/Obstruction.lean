module

public import TruthMines.Results.VacuumOneSidedObstruction.Statement
public import TruthMines.Results.VacuumOneSidedObstruction.FrozenProduction
public import TruthMines.Results.VacuumOneSidedObstruction.ClockProbe
public import TruthMines.Results.VacuumOneSidedObstruction.TurnProbe
public import TruthMines.Results.VacuumOneSidedObstruction.Samples
public import TruthMines.Results.VacuumOneSidedObstruction.Incompatibility
public import TruthMines.Results.VacuumOneSidedObstruction.Consequences

/-! # The obstruction on the exact expanding waves -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

open Wave

theorem probes {w : Profile} (h : Centered w) :
    Probes (metric w) (reference w) center :=
  ⟨ref_ready h,boost_probe h,turn_x h planeX,turn_y h planeY,
    turn_x h planeZ,turn_y h planeZ⟩

theorem incompatible (n : ℕ) {J : Data (n+1) → Vec} (hj : ContDiff ℝ 1 J)
    (h : ∀ d e : Mode, let w := sample n d e
      Test J (record (n+1) (metric w) (reference w) center)) : False := by
  have ht (d e : Mode) := h d e
  dsimp only at ht
  have hs (d e : Mode) := record_sample n d e (ref_center (sample_centered n d e))
  simp_rw [hs] at ht
  apply impossible (Nat.succ_pos _) hj
  · intro a t
    simpa using ht ⟨0,-t,0⟩ ⟨-a,0,0⟩
  · intro a t
    simpa using ht ⟨0,0,-t⟩ ⟨-a,0,0⟩
  · intro t
    simpa using ht ⟨t,0,0⟩ ⟨-1,0,0⟩

theorem obstruction : Claim.oneSidedObstruction := by
  intro k r hk J hj hd hb
  obtain ⟨H,hH⟩ := Clock.reduce k r J ⟨hj,hd,hb⟩
  obtain _|n := k
  · omega
  have hf := hH.diff.comp (Clock.fixed_smooth (n+1))
  exact incompatible n hf fun d e =>
    (probes (sample_centered n d e)).test hf hH.positive hH.bounded

end RT

end TruthMines.Results.VacuumOneSidedObstruction
