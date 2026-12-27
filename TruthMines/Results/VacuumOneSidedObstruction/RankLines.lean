module

public import TruthMines.Results.VacuumOneSidedObstruction.Symbol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A causal current with vanishing clock symbol cannot depend on the top jet -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.VacuumOneSidedObstruction

namespace Clock

variable {m : ℕ} {S : Set (ArrayR m)} {F : ArrayR m → Vec}

/-- Differentiate the line identity *from the other endpoint*, so all
derivatives of F are taken at T. No second derivatives of F are needed. -/
theorem Symbol.affine (h : Symbol S F) {T : ArrayR m} (ht : T ∈ S) (v : Vec) (i : I) :
    ∃ c : ℝ, ∀ a : ℝ, F (T + a • power m v) i = F T i + a*c := by
  let l := fun y : ℝ => v + y • axis i
  have hl : HasDerivAt l (axis i) 0 := by
    simpa [l] using ((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add v
  have hl0 : l 0 = v := by simp [l]
  let w := fderiv ℝ (power m) (l 0) (axis i)
  have hw : HasDerivAt (fun y => power m (l y)) w 0 :=
    ((power_smooth m).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hl
  refine ⟨-contract v (fderiv ℝ F T w),?_⟩
  intro a
  let B := T + a • power m v
  let u := fun y : ℝ => B + (-a) • power m (l y)
  have hu : HasDerivAt u ((-a) • w) 0 := (hw.const_smul (-a)).const_add B
  have hu0 : u 0 = T := by simp [u,B,hl0]
  have hd := (h.diff (u 0)).hasFDerivAt.comp_hasDerivAt 0 hu
  have hh := contract_rate hl hd
  have hb : B ∈ S := h.stable _ ht v a
  have he : (fun y => contract (l y) ((F ∘ u) y)) = fun y => contract (l y) (F B) :=
    funext fun y => h.constant hb (l y) (-a)
  rw [he] at hh
  have hid := hh.unique (contract_rate hl (hasDerivAt_const (0:ℝ) (F B)))
  rw [Function.comp_apply,hu0,hl0,map_smul,contract_smul,contract_axis,contract_axis,
    show contract v 0 = 0 by simp [contract],add_zero] at hid
  change F B i = _
  rw [← hid]
  ring

private theorem bounded_affine {x a M : ℝ} (h : ∀ t : ℝ, -M ≤ x+t*a) : a = 0 := by
  by_contra ha
  have h₁ := h ((-M-x-1)/a)
  rw [div_mul_cancel₀ _ ha] at h₁
  linarith

theorem Symbol.line (h : Symbol S F) {T : ArrayR m} (ht : T ∈ S) (v : Vec) (a : ℝ) :
    F (T+a • power m v) = F T := by
  let B := fun t : ℝ => F (T+t • power m v)
  have hf (t : ℝ) : causal (B t) := h.future _ (h.stable _ ht v t)
  have h0 (t : ℝ) : B t 0 = F T 0 := by
    obtain ⟨c,hc⟩ := h.affine ht v 0
    have hz : c = 0 := bounded_affine (M := 0) fun s => by
      rw [← hc,neg_zero]
      exact (hf s).1
    simp [B,hc,hz]
  ext i
  refine Fin.cases (h0 a) (fun j => ?_) i
  obtain ⟨c,hc⟩ := h.affine ht v j.succ
  have hz : c = 0 := bounded_affine (M := F T 0) fun s => by
    rw [← hc,← h0 s]
    have h₁ := (hf s).1
    have h₂ := (hf s).2
    have h₃ : B s j.succ ^ 2 ≤ B s 0 ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun k : Fin 3 => B s k.succ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) h₂
    change -(B s 0) ≤ B s j.succ
    nlinarith
  simp [hc,hz]

theorem Symbol.strip (h : Symbol S F) {T : ArrayR m} (ht : T ∈ S)
    (hm : T ∈ Submodule.span ℝ (range (power m))) : F T = F 0 := by
  have shift (Z : ArrayR m) (hz : Z ∈ Submodule.span ℝ (range (power m))) :
      ∀ (B : ArrayR m), B ∈ S → ∀ a : ℝ, B + a • Z ∈ S ∧ F (B + a • Z) = F B := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v,rfl⟩ := hx
      exact fun B hb a => ⟨h.stable _ hb v a,h.line hb v a⟩
    | zero => intro B hb a; simp [hb]
    | add x y _ _ hx hy =>
      intro B hb a
      obtain ⟨hi,he⟩ := hx B hb a
      rw [smul_add,← add_assoc]
      exact ⟨(hy _ hi a).1,(hy _ hi a).2.trans he⟩
    | smul c x _ hx =>
      intro B hb a
      rw [smul_smul]
      exact hx B hb _
  simpa using (shift T hm T ht (-1)).2.symm

end Clock

end TruthMines.Results.VacuumOneSidedObstruction
