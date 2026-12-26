module

public import TruthMines.Results.ProjectiveChordalCompression.GridSupport
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Actual boundary-grid vertices of the sup-norm sphere. Coordinates are
read from the right, so successive flag equators are padded by zeros. -/

@[expose] public section

namespace TruthMines.Results.ProjectiveChordalCompression.Antipodal

def axisAt : Box → ℕ → Axis
  | [], _ => .vertex 0
  | a :: c, i => if i = c.length then a else axisAt c i

theorem axisAt_out {c : Box} {i : ℕ} (h : c.length ≤ i) : axisAt c i = .vertex 0 := by
  induction c with
  | nil => rfl
  | cons a c ih =>
    have hh : c.length < i := by simpa using h
    simp [axisAt,hh.ne',ih hh.le]

theorem axisAt_zero (c : Box) (i : ℕ) : axisAt (.vertex 0 :: c) i = axisAt c i := by
  by_cases e : i = c.length
  · subst i; simp [axisAt,axisAt_out (le_refl c.length)]
  · simp [axisAt,e]

theorem axisAt_neg (c : Box) (i : ℕ) : axisAt (c.map Axis.neg) i = (axisAt c i).neg := by
  induction c with
  | nil => simp [axisAt,Axis.neg]
  | cons a c ih => by_cases e : i=c.length <;> simp [axisAt,e,ih]

theorem axisAt_sub {b c : Box} (h : SubBox b c) (i : ℕ) :
    SubAxis (axisAt b i) (axisAt c i) := by
  induction h with
  | nil => exact .refl _
  | @cons a b s t ha h ih =>
    by_cases e : i=t.length
    · simp [axisAt,h.length_eq,e,ha]
    · simp [axisAt,h.length_eq,e,ih]

theorem axisAt_mem_or_zero (c : Box) (i : ℕ) :
    axisAt c i ∈ c ∨ axisAt c i = .vertex 0 := by
  induction c with
  | nil => exact Or.inr rfl
  | cons a c ih =>
    by_cases e : i=c.length
    · simp [axisAt,e]
    · simpa [axisAt,e] using (ih.imp (List.mem_cons_of_mem a) id)

theorem exists_axisAt_of_mem {c : Box} {a : Axis} (h : a ∈ c) :
    ∃ i, i<c.length ∧ axisAt c i = a := by
  induction c with
  | nil => simp at h
  | cons b c ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨c.length, by simp, by simp [axisAt]⟩
    · obtain ⟨i,hi,e⟩ := ih ht
      exact ⟨i, by simp; omega, by simp [axisAt,hi.ne,e]⟩

private theorem anchor_bounded {L : ℕ} {a b : Axis} (h : SubAxis b a) (ha : Admissible L a) :
    -(L:ℤ) ≤ b.anchor ∧ b.anchor ≤ L := by
  cases h with
  | refl a => cases a <;> simp only [Admissible,Axis.anchor] at * <;> (try split_ifs) <;> omega
  | left k => simp only [Admissible,Axis.anchor] at *; omega
  | right k => simp only [Admissible,Axis.anchor] at *; omega

private theorem anchor_close {a b c : Axis} (h : SubAxis b a) (g : SubAxis c a) :
    b.anchor ≤ c.anchor + 1 := by
  cases h <;> cases g <;> simp only [Axis.anchor] <;> (try split_ifs) <;> omega

abbrev CubeVector (n : ℕ) := Fin n → ℝ

noncomputable def gridPoint (n L : ℕ) (c : Box) : CubeVector n :=
  fun i => ((axisAt c i).anchor : ℝ) / L

@[simp] theorem gridPoint_zero (n L : ℕ) (c : Box) :
    gridPoint n L (.vertex 0 :: c) = gridPoint n L c := by
  funext i; simp [gridPoint,axisAt_zero]

@[simp] theorem gridPoint_neg (n L : ℕ) (c : Box) :
    gridPoint n L (c.map Axis.neg) = -gridPoint n L c := by
  funext i; simp [gridPoint,axisAt_neg,neg_div]

/-- Every corner sampled by the carrier on the outside grid belongs to the
unit sphere, even when its natural flag has fewer coordinates. -/
theorem gridPoint_norm_eq_one (n L : ℕ) (hL : 0<L) {b c : Box}
    (h : SubBox b c) (hl : c.length ≤ n) (hr : Rim L c) : ‖gridPoint n L b‖ = 1 := by
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hae : Admissible L (axisAt c i) :=
      (axisAt_mem_or_zero c i).elim (hr.1 _) (fun hh => by rw [hh]; simp [Admissible])
    obtain ⟨lo,hi⟩ := anchor_bounded (axisAt_sub h i) hae
    rw [Real.norm_eq_abs,abs_le]
    change -1 ≤ ((axisAt b i).anchor : ℝ)/L ∧ ((axisAt b i).anchor : ℝ)/L ≤ 1
    constructor
    · apply (le_div_iff₀ hL').mpr; simpa using (show -((L:ℕ):ℝ) ≤ _ by exact_mod_cast lo)
    · apply (div_le_iff₀ hL').mpr; simpa using (show _ ≤ ((L:ℕ):ℝ) by exact_mod_cast hi)
  · obtain ⟨u,hu,ha⟩ : ∃ u, Axis.vertex u ∈ c ∧ (u=(L:ℤ) ∨ u= -(L:ℤ)) :=
      hr.2.elim (fun h => ⟨_,h,Or.inl rfl⟩) (fun h => ⟨_,h,Or.inr rfl⟩)
    obtain ⟨i,hi,he⟩ := exists_axisAt_of_mem hu
    have hh := axisAt_sub h i
    rw [he] at hh
    have unique {x : Axis} (hx : SubAxis x (.vertex u)) : x = .vertex u := by cases hx; rfl
    have hb : axisAt b i = .vertex u := unique hh
    have hn : ‖gridPoint n L b ⟨i,lt_of_lt_of_le hi hl⟩‖ = 1 := by
      change |((axisAt b i).anchor : ℝ)/L| = 1
      rw [hb]
      rcases ha with rfl | rfl <;> simp [Axis.anchor,hL'.ne']
    exact hn ▸ norm_le_pi_norm (gridPoint n L b) ⟨i,lt_of_lt_of_le hi hl⟩

theorem gridPoint_dist_le (n L : ℕ) (hL : 0<L) {b e c : Box} (hb : SubBox b c)
    (he : SubBox e c) : dist (gridPoint n L b) (gridPoint n L e) ≤ (1:ℝ)/L := by
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have u := anchor_close (axisAt_sub hb i) (axisAt_sub he i)
  have v := anchor_close (axisAt_sub he i) (axisAt_sub hb i)
  change |((axisAt b i).anchor : ℝ)/L - ((axisAt e i).anchor : ℝ)/L| ≤ 1/L
  rw [← sub_div, abs_div, abs_of_pos hL', div_le_div_iff_of_pos_right hL',abs_le]
  constructor <;> exact_mod_cast (by omega : _)

end TruthMines.Results.ProjectiveChordalCompression.Antipodal
