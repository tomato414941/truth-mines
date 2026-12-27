module

public import TruthMines.Results.VacuumOneSidedObstruction.Harmonics

/-! # Harmonic profiles with exactly two time powers -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace RT

def combine (m : ℕ) (d e : Mode) (F : Mode → Vec → ℝ) (q : Vec) :=
  mono m q * F d q + mono (m+1) q * F e q

variable (m : ℕ) (d e : Mode)

theorem combine_rate {F G : Mode → Vec → ℝ} {i : I} (hi : i ≠ 0)
    (h : ∀ d p, Rate p i (F d) (G d p)) :
    dx i (combine m d e F) = combine m d e G := by
  ext p
  have z := ((mono_stationary m p i hi).mul (h d p)).add
    ((mono_stationary (m+1) p i hi).mul (h e p))
  have hz := z.value
  simp only [zero_mul,zero_add] at hz
  exact hz

theorem combine_time : dx 0 (combine (m+1) d e angular) = combine m d e angular := by
  ext p
  have z := ((mono_rate m p 0).mul (angular_rate d p 0)).add
    ((mono_rate (m+1) p 0).mul (angular_rate e p 0))
  have hz := z.value
  simp [du] at hz
  exact hz

theorem combine_rad : dx 1 (combine m d e angular) = 0 := by
  have z := combine_rate m d e (F := angular) (G := fun _ _ => 0)
    (show (1:I) ≠ 0 by decide) (fun a p => by simpa using angular_rate a p 1)
  rw [z]
  ext
  simp [combine]

theorem combine_x : dx 2 (combine m d e angular) = combine m d e gx :=
  combine_rate m d e (by decide) fun a p => by simpa using angular_rate a p 2

theorem combine_y : dx 3 (combine m d e angular) = combine m d e gy :=
  combine_rate m d e (by decide) fun a p => by simpa using angular_rate a p 3

theorem combine_xx : dx 2 (combine m d e gx) = combine m d e realPart :=
  combine_rate m d e (by decide) fun a p => by simpa using gx_rate a p 2

theorem combine_xy : dx 3 (combine m d e gx) = combine m d e imagPart :=
  combine_rate m d e (by decide) fun a p => by simpa using gx_rate a p 3

theorem combine_yy : dx 3 (combine m d e gy) = -combine m d e realPart := by
  rw [combine_rate m d e (G := fun a p => -realPart a p)
    (by decide) (fun a p => by simpa using gy_rate a p 3)]
  ext p
  simp [combine,add_comm]

def sample : Profile where
  f := combine (m+1) d e angular
  smooth := ((mono_smooth _).mul (angular_smooth _)).add
    ((mono_smooth _).mul (angular_smooth _))
  independent := combine_rad _ _ _
  harmonic := by rw [combine_y,combine_x,combine_xx,combine_yy]

theorem sample_b : b (sample m d e) = combine m d e angular := combine_time m d e
theorem sample_u : u (sample m d e) = combine m d e gx := by rw [u,sample_b,combine_x]
theorem sample_v : v (sample m d e) = combine m d e gy := by rw [v,sample_b,combine_y]

end RT

end TruthMines.Results.VacuumOneSidedObstruction
