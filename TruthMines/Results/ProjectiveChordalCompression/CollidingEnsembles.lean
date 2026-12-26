module

public import TruthMines.Results.ProjectiveChordalCompression.Variance
public import TruthMines.Results.ProjectiveChordalCompression.ProjectorMoments
import Mathlib.Tactic

/-! Extract an actual positive-weight orthogonal pair from a collision of two
finite ensembles. The output is not a diagonal limit of secant ratios. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression

open scoped BigOperators InnerProductSpace

def lineOf {k : ℕ} (u : UnitVector k) : Lines k := ⟨projector u,u,rfl⟩

private theorem projEnergy {k : ℕ} {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∑ i, w i = 1) (u : ι → UnitVector k) :
    Moments.energy w (fun i => projector (u i)) = 1 := by simp [Moments.energy,projector_norm_sq,hw]

private theorem below_cross {ι κ H : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    [NormedAddCommGroup H] (w : ι → ℝ) (v : κ → ℝ) (u : ι → H) (z : κ → H)
    (wpos : ∀ i, 0<w i) (vpos : ∀ j, 0<v j) (hw : ∑ i, w i=1) (hv : ∑ j, v j=1) :
    ∃ i j, dist (u i) (z j)^2 ≤ Moments.cross w u v z := by
  by_contra! h
  let c := Moments.cross w u v z
  have hin (i) : c < ∑ j, v j * dist (u i) (z j)^2 := by
    calc
      c = ∑ j, v j * c := by rw [← Finset.sum_mul,hv,one_mul]
      _ < _ := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _ => mul_lt_mul_of_pos_left (h i j) (vpos j))
  have hh : c<c := calc
    c = ∑ i, w i*c := by rw [← Finset.sum_mul,hw,one_mul]
    _ < ∑ i, w i * ∑ j, v j * dist (u i) (z j)^2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun i _ => mul_lt_mul_of_pos_left (hin i) (wpos i))
    _ = c := rfl
  exact hh.false

/-- The actual metric core: a common image barycentre forces contraction at
maximum original distance, with the full mean-projector purity retained. -/
theorem orthogonal_collision_bound {k m : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] (f : Lines k → Coord m)
    (hf : ∀ x y, dist (f x) (f y) ≤ dist x y) (w : ι → ℝ) (v : κ → ℝ)
    (wpos : ∀ i, 0<w i) (vpos : ∀ j, 0<v j) (hw : ∑ i, w i=1) (hv : ∑ j, v j=1)
    (u : ι → UnitVector k) (z : κ → UnitVector k)
    (horth : ∀ i j, ⟪(u i : Coord k), (z j : Coord k)⟫_ℝ = 0)
    (hcol : Moments.mean w (fun i => f (lineOf (u i))) =
      Moments.mean v (fun j => f (lineOf (z j)))) :
    ∃ x y, dist x y ^ 2 = 2 ∧ dist (f x) (f y)^2 ≤
      2 - ‖Moments.mean w (fun i => projector (u i))‖^2 -
          ‖Moments.mean v (fun j => projector (z j))‖^2 := by
  let a := fun i => f (lineOf (u i))
  let b := fun j => f (lineOf (z j))
  have e := Moments.cross_mean_equal w hw a v hv b hcol
  have h₁ := Moments.cross_le w (fun i => (wpos i).le) w (fun i => (wpos i).le) a a
    (fun i => projector (u i)) (fun i => projector (u i))
    (fun i j => hf (lineOf (u i)) (lineOf (u j)))
  have h₂ := Moments.cross_le v (fun i => (vpos i).le) v (fun i => (vpos i).le) b b
    (fun i => projector (z i)) (fun i => projector (z i))
    (fun i j => hf (lineOf (z i)) (lineOf (z j)))
  rw [Moments.cross_eq w hw (fun i => projector (u i)) w hw (fun i => projector (u i)), projEnergy w hw u, real_inner_self_eq_norm_sq] at h₁
  rw [Moments.cross_eq v hv (fun i => projector (z i)) v hv (fun i => projector (z i)), projEnergy v hv z, real_inner_self_eq_norm_sq] at h₂
  obtain ⟨i,j,hij⟩ := below_cross w v a b wpos vpos hw hv
  refine ⟨lineOf (u i), lineOf (z j), projector_dist_sq_of_orthogonal _ _ (horth i j),?_⟩
  change dist (a i) (b j)^2 ≤ _
  linarith

end TruthMines.Results.ProjectiveChordalCompression
