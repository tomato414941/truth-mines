module

public import TruthMines.AffineMisses.Interpolation
import Mathlib.Tactic.Ring

/-!
# A positive density of affine copies avoiding an arbitrary pattern
-/

@[expose] public section

namespace AffineMisses

open Finset Polynomial
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (A B : Finset (ZMod p)) {r : ℕ}

private def pairing : LinearMap.BilinForm (ZMod p) (↥(misses A B) → ZMod p) :=
  LinearMap.mk₂ (ZMod p)
    (fun f g : ↥(misses A B) → ZMod p => ∑ z, weight A B z.val * f z * g z)
    (by intros; simp [mul_add,add_mul,sum_add_distrib])
    (by intros; simp [mul_sum]; exact sum_congr rfl fun _ _ => by ring)
    (by intros; simp [mul_add,sum_add_distrib])
    (by intros; simp [mul_sum]; exact sum_congr rfl fun _ _ => by ring)

private lemma nondegenerate : (pairing A B).Nondegenerate := by
  constructor <;> intro f h <;> ext z
  all_goals
    have he := h (fun y => if y = z then 1 else 0)
    have hw := (on_misses A B z.val).mp z.prop
    simpa [pairing, hw] using he

private lemma mon_pair (ha : 2 ≤ A.card)
    (hr : A.card * (B.card + 1) + 2 * r ≤ 2 * p) (i j : Index r) :
    ∑ z : ↥(misses A B), weight A B z.val * mon i.1 i.2 z.val * mon j.1 j.2 z.val = 0 := by
  rw [sum_coe_sort (misses A B) (fun z => weight A B z * mon i.1 i.2 z * mon j.1 j.2 z)]
  rw [Nat.mul_add, Nat.mul_one] at hr
  have hlt : A.card * B.card + 1 + (i.1.val - i.2.val + (j.1.val - j.2.val)) +
      (i.2.val+j.2.val) < 2*(p-1) := by omega
  have he := moment A B _ _ hlt.le
  rw [ite_eq_right hlt.ne] at he
  apply Eq.trans _ he
  exact sum_congr rfl fun _ _ => by unfold mon; ring

private lemma values_eq (c : Index r → ZMod p) (z : ↥(misses A B)) :
    values A B r c z = ∑ i : Index r, c i * mon i.1 i.2 z.val := by
  rw [Fintype.sum_sigma]
  rfl

private lemma isotropic (ha : 2 ≤ A.card)
    (hr : A.card * (B.card + 1) + 2 * r ≤ 2 * p) :
    LinearMap.range (values A B r) ≤ (pairing A B).orthogonal (LinearMap.range (values A B r)) := by
  rintro _ ⟨g,rfl⟩
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  rintro _ ⟨f,rfl⟩
  change ∑ z : ↥(misses A B), weight A B z.val * values A B r f z * values A B r g z = 0
  simp_rw [values_eq, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  calc
    _ = f i * g j * ∑ z : ↥(misses A B),
          weight A B z.val * mon i.1 i.2 z.val * mon j.1 j.2 z.val := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ = 0 := by rw [mon_pair A B ha hr, mul_zero]

/-- A quantitative version of the dilate gap bound, with an arbitrary
forbidden set B. For an interval B, this counts pairs of dilates and
starting points of gaps, with overlapping gaps allowed. -/
theorem affine_misses (A B : Finset (ZMod p)) (ha : 2 ≤ A.card) (hb : B.Nonempty)
    (r : ℕ) (hr : A.card * (B.card + 1) + 2 * r ≤ 2 * p) :
    r * (r + 1) ≤ (misses A B).card := by
  have h := Submodule.finrank_mono (isotropic A B ha hr)
  rw [LinearMap.BilinForm.finrank_orthogonal (nondegenerate A B),
    LinearMap.finrank_range_of_inj (values_injective A B ha hb hr),
    Module.finrank_pi, Module.finrank_pi, Fintype.card_coe] at h
  rw [← count_index]
  omega

end

end AffineMisses
