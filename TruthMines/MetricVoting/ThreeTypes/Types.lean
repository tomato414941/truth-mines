module

public import TruthMines.MetricVoting.ThreeTypes.Reduce
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compressing and expanding the electorate -/

@[expose] public section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {V C : Type} [Fintype V] [Nonempty V] [Fintype C]
  {P : V → C → ℕ} {Q : I → C → ℕ} {a : Vec} {L : ℝ} {g : V → I}

theorem types (hP : Valid P) (hc : (univ.image P).card ≤ 3) :
    ∃ (Q : I → C → ℕ) (g : V → I), (∀ v, P v = Q (g v)) ∧ ∀ i, Function.Injective (Q i) := by
  let S := univ.image P
  let j (v : V) : ↥S := ⟨P v,mem_image_of_mem P (mem_univ v)⟩
  have : Nonempty ↥S := ⟨j (Classical.arbitrary V)⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥S ≤ Fintype.card I by simpa [S,I] using hc)
  let Q (i : I) := (Function.invFun e i).val
  refine ⟨Q,fun v => e (j v),fun v => ?_,fun i => ?_⟩
  · have eq := Function.leftInverse_invFun e.injective (j v)
    exact (congrArg Subtype.val eq).symm
  obtain ⟨v,_,hv⟩ := mem_image.mp (Function.invFun e i).property
  change P v = Q i at hv
  rw [← hv]
  exact (hP v).1

theorem frequencies (g : V → I) :
    ∃ a : Vec, (∀ i, 0 ≤ a i) ∧ (∑ i, a i = 1) ∧ ∀ f : Vec,
      ∑ v, f (g v) = (Fintype.card V : ℝ) * ∑ i, a i * f i := by
  let w (i : I) := ∑ v, mark (g v = i)
  let n : ℝ := Fintype.card V
  have pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have eq (f : Vec) : ∑ i, w i * f i = ∑ v, f (g v) := by
    unfold w
    simp only [sum_mul]
    rw [sum_comm]
    simp [mark,ite_mul]
  have tot : ∑ i, w i = n := by simpa [n] using eq (fun _ => 1)
  refine ⟨fun i => w i/n,fun i => div_nonneg
    (sum_nonneg fun _ _ => mark_nonneg _) pos.le,?_,fun f => ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul,tot,mul_inv_cancel₀ pos.ne']
  change _ = n * _
  rw [← eq,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [← mul_assoc,mul_div_cancel₀ _ pos.ne']

omit [Nonempty V] in
theorem expand {p : Lottery C} (hp : Good Q a L p)
    (freq : ∀ F : Vec, ∑ v, F (g v) = (Fintype.card V : ℝ) * ∑ i, a i * F i)
    {x : C → ℝ} {D : Vec} {f : I → C → ℝ} (bias : Bias Q x D f) :
    (∑ j, p.prob j * (∑ v, (f (g v) j - L * D (g v)))) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left (hp x D f bias) (Nat.cast_nonneg (Fintype.card V) (α:=ℝ))
  have eq (j : C) :
      ∑ v, (f (g v) j - L * D (g v)) =
      (Fintype.card V : ℝ) * (∑ i, a i * f i j) -
        (Fintype.card V : ℝ) * (L * ∑ i, a i * D i) := by
    rw [sum_sub_distrib,← mul_sum,freq (fun i => f i j),freq D]
    ring
  simp only [eq,mul_sub,sum_sub_distrib,← sum_mul,p.total,one_mul,sub_nonpos]
  unfold expect at h
  rw [mul_sum] at h
  simpa only [mul_left_comm (Fintype.card V : ℝ) (p.prob _)] using h

end TruthMines.MetricVoting.ThreeTypes
