module

public import TruthMines.GenericCubics.Rational
public import TruthMines.GenericCubics.Scales

/-! Variation of the residual phase at a sample close to a fixed rational. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace TruthMines.GenericCubics

open SevenQuadratics (interval wave wave_change wave_norm wave_split)

variable {L X M q r R : ℕ} [NeZero L] {k : ZMod L} {δ : ℝ} {f : ℤ → ℂ}

omit [NeZero L] in
lemma Period.large (p : Period X (M*X^2) L) : X^3 ≤ L := by
  rw [p.eq,show 4096*(M*X^2)*X = 4096*M*X^3 by ring]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.mpos)

lemma residual_step (p : Period X (M*X^2) L) (Q : Form) {v : Vec W} (hv : v ∈ block W X)
    (i : W) {d : ℤ} (hd : d.natAbs ≤ R) (q : ℕ) [NeZero q] {a : ℕ} (ha : a ∈ range X) :
    ‖wave (d:ZMod (q*L)) (line Q v i (a+1)) - wave (d:ZMod (q*L)) (line Q v i a)‖ ≤
      16*(R:ℝ)*Q.lip/X := by
  let ψ := wave (d:ZMod (q*L))
  let x := line Q v i (a+1)
  let y := line Q v i a
  have he : ψ x - ψ y = (ψ (x-y)-1) * ψ y := by
    rw [sub_mul,one_mul,← AddChar.map_add_eq_mul,sub_add_cancel]
  change ‖ψ x - ψ y‖ ≤ _
  rw [he,norm_mul,show ‖ψ y‖ = 1 from wave_norm _ _,mul_one]
  apply (wave_change _ _).trans
  have hd' : |(d:ℝ)| ≤ R := by rw [← Int.cast_abs,← Int.natCast_natAbs]; exact_mod_cast hd
  have hv' : |((↑(x-y)):ℝ)| ≤ (Q.lip:ℝ)*X^2 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast Q.step hv i ha
  have hh : (X:ℝ)^3 ≤ (↑(q*L):ℝ) := by
    exact_mod_cast p.large.trans (Nat.le_mul_of_pos_left _ (NeZero.pos q))
  have hx := p.x
  calc
    _ ≤ 16*(R:ℝ)*(Q.lip* (X:ℝ)^2) / (X:ℝ)^3 := by gcongr
    _ = _ := by field_simp

def lineCost (Q : Form) (R : ℕ) := (R:ℝ) * (1+16*(R:ℝ)*Q.lip)

lemma lineCost_nn (Q : Form) (R : ℕ) : 0 ≤ lineCost Q R := by unfold lineCost; positivity

lemma Cancels.known (hf : Cancels X f δ) (hδ : 0 ≤ δ)
    (p : Period X (M*X^2) L) (Q : Form) (hk : Known k R R)
    {v : Vec W} (hv : v ∈ block W X) (i : W) :
    ‖∑ x ∈ interval X, f x * wave k (line Q v i x)‖ ≤ lineCost Q R * δ * X := by
  obtain ⟨q,r,hq,hq',_,hd⟩ := hk
  let : NeZero q := ⟨hq.ne'⟩
  let g (x) := f x * wave (r:ZMod q) (line Q v i x)
  let F (x) := wave (residual k q r:ZMod (q*L)) (line Q v i x)
  have he : (q:ℤ)*k.val = r*(L:ℤ) + residual k q r := by unfold residual; ring
  have hh := line_bound (C := (q:ℝ)*(δ*X)) (D := 16*(R:ℝ)*Q.lip) (by positivity) p.x g F
    (hf.rational Q v i (r:ZMod q)) (wave_norm _ _) (fun _ ha ↦ residual_step p Q hv i hd q ha)
  have h (x) : f x * wave k (line Q v i x) = g x * F x := by
    rw [wave_split k r (residual k q r) he,← mul_assoc]
  simp_rw [h]
  apply hh.trans
  calc
    _ ≤ (R:ℝ)*(δ*X)*(1+16*(R:ℝ)*Q.lip) := by gcongr
    _ = _ := by unfold lineCost; ring

end TruthMines.GenericCubics
