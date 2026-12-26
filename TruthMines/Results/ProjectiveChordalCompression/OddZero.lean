module

public import TruthMines.Results.ProjectiveChordalCompression.DiscreteAntipode
public import TruthMines.Results.ProjectiveChordalCompression.GridCoordinates
import Mathlib.Tactic

/-! The antipodal zero theorem in arbitrary dimension. For a nowhere-zero odd
map, sign the largest coordinate after radial normalization. All corners in
a sufficiently small cell have images less than one unit apart, which forbids
complementary signed labels. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

private noncomputable def maxIndex {n : ℕ} [NeZero n] (a : Fin n → ℝ) : Fin n :=
  (Finset.univ.exists_max_image a Finset.univ_nonempty).choose

private theorem le_maxIndex {n : ℕ} [NeZero n] (a : Fin n → ℝ) (i : Fin n) :
    a i ≤ a (maxIndex a) :=
  (Finset.univ.exists_max_image a Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ _)

private noncomputable def peak {n : ℕ} [NeZero n] (x : CubeVector n) : Fin n :=
  maxIndex (fun i => |x i|)

private theorem peak_norm {n : ℕ} [NeZero n] (x : CubeVector n) : |x (peak x)| = ‖x‖ := by
  apply le_antisymm (norm_le_pi_norm x _)
  exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (le_maxIndex (fun i => |x i|))

private theorem peak_neg {n : ℕ} [NeZero n] (x : CubeVector n) : peak (-x) = peak x := by
  simp [peak]

private noncomputable def signedPeak {n : ℕ} [NeZero n] (x : CubeVector n) : Label n :=
  ⟨peak x, decide (0 < x (peak x))⟩

private theorem signedPeak_neg {n : ℕ} [NeZero n] (x : CubeVector n) (hx : ‖x‖=1) :
    signedPeak (-x) = flip (signedPeak x) := by
  have hn : x (peak x) ≠ 0 := by
    intro e
    have := peak_norm x
    rw [e,abs_zero,hx] at this
    norm_num at this
  by_cases he : 0 < x (peak x)
  · simp [signedPeak,flip,peak_neg,he,not_lt_of_ge he.le]
  · have e' : x (peak x) < 0 := lt_of_le_of_ne (le_of_not_gt he) hn
    simp [signedPeak,flip,peak_neg,he,e']

private theorem signedPeak_not_flip {n : ℕ} [NeZero n] {x y : CubeVector n}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : dist x y < 1) : flip (signedPeak x) ≠ signedPeak y := by
  intro he
  have hi : peak x = peak y := congrArg Prod.fst he
  have hs : Bool.not (decide (0 < x (peak x))) = decide (0 < y (peak y)) := congrArg Prod.snd he
  have e₁ := (peak_norm x).trans hx
  have e₂ := (peak_norm y).trans hy
  rw [← hi] at hs e₂
  have hdist := (norm_le_pi_norm (x-y) (peak x)).trans_lt (by simpa [dist_eq_norm] using hd)
  change |x (peak x)-y (peak x)| < 1 at hdist
  rcases abs_lt.mp hdist with ⟨lo,hi'⟩
  by_cases a : 0 < x (peak x) <;> by_cases b : 0 < y (peak x)
  · simp [a,b] at hs
  · rw [abs_of_pos a] at e₁
    rw [abs_of_nonpos (le_of_not_gt b)] at e₂
    linarith
  · rw [abs_of_nonpos (le_of_not_gt a)] at e₁
    rw [abs_of_pos b] at e₂
    linarith
  · simp [a,b] at hs

/-- Borsuk–Ulam on the boundary of an (n+1)-cube for an arbitrary continuous
odd map, with no regularity beyond continuity on the boundary. -/
theorem cube_odd_zero (n : ℕ) [NeZero n] (F : CubeVector (n+1) → CubeVector n)
    (hf : ContinuousOn F (Metric.sphere 0 1)) (ho : ∀ x, ‖x‖=1 → F (-x) = -F x) :
    ∃ x, ‖x‖ = 1 ∧ F x = 0 := by
  classical
  by_contra! hh
  let G (x : CubeVector (n+1)) : CubeVector n := (‖F x‖)⁻¹ • F x
  have hG : ContinuousOn G (Metric.sphere 0 1) :=
    (hf.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hh x (by simpa using hx)))).smul hf
  have hG1 (x) (hx : ‖x‖=1) : ‖G x‖=1 := by
    simp [G,norm_smul, norm_ne_zero_iff.mpr (hh x hx)]
  have hGo (x) (hx : ‖x‖=1) : G (-x) = -G x := by simp [G,ho x hx]
  have hu := (isCompact_sphere (0 : CubeVector (n+1)) 1).uniformContinuousOn_of_continuous hG
  obtain ⟨δ,hδ,hcl⟩ := Metric.uniformContinuousOn_iff.mp hu 1 zero_lt_one
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt hδ
  let L := N+1
  have hL : 0<L := Nat.zero_lt_succ N
  have small : (1:ℝ)/L < δ := by simpa [L] using hN
  let p (c : Box) : Label n := signedPeak (G (gridPoint (n+1) L c))
  apply no_rim_labels n L p
  refine ⟨?_,?_,?_⟩
  · intro c hc hr b hb e he
    have x := gridPoint_norm_eq_one (n+1) L hL hb hc hr
    have y := gridPoint_norm_eq_one (n+1) L hL he hc hr
    apply signedPeak_not_flip (hG1 _ x) (hG1 _ y)
    apply hcl (gridPoint (n+1) L b) (by simpa using x) (gridPoint (n+1) L e) (by simpa using y)
    exact (gridPoint_dist_le (n+1) L hL hb he).trans_lt small
  · intro c hc hr b hb
    have h := gridPoint_norm_eq_one (n+1) L hL hb hc hr
    change signedPeak (G (gridPoint (n+1) L (b.map Axis.neg))) = _
    rw [gridPoint_neg,hGo _ h,signedPeak_neg _ (hG1 _ h)]
  · intro b; simp [p]

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
