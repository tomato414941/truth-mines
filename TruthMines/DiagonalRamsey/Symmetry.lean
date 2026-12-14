module

public import TruthMines.DiagonalRamsey.TwinProjection

/-!
# The extreme degree bands suffice by convexity

The partial cost is a relative entropy. Its affine supporting functions
and convexity of the exponential reduce the final numerical checks to
the endpoints of a single interval.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


variable {p q x y a b J u U τ η c r t : ℝ} {Γ : Set (ℝ × ℝ)}

private def minorant (p d : ℝ) :=
  (p + (1 - p) * 0.4) * (log d + 1) - p * d +
    (1 - p) * (1 - 0.4) * log (1 - 0.4)

private lemma minorant_le (hp : 0 < p) {d : ℝ} (hd : 0 < d) :
    minorant p d ≤ charge p 0.4 := by
  have hb := boost_pos hp (by norm_num : (0 : ℝ) ≤ 0.4) (by norm_num)
  have he : p * boost p 0.4 = p + (1 - p) * 0.4 := by unfold boost; field_simp; ring
  have hl := log_le_sub_one_of_pos (div_pos hd hb)
  rw [log_div hd.ne' hb.ne'] at hl
  have hh := mul_le_mul_of_nonneg_left hl (mul_pos hp hb).le
  rw [mul_sub, mul_sub, mul_assoc p (boost p 0.4) (d / _), mul_div_cancel₀ _ hb.ne'] at hh
  unfold minorant charge
  rw [← he]
  linarith only [hh]

theorem charge_convex (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (hx : x = a * p + b * q) (hx' : 0 < x) :
    charge x 0.4 ≤ a * charge p 0.4 + b * charge q 0.4 := by
  have hd := boost_pos hx' (by norm_num : (0 : ℝ) ≤ 0.4) (by norm_num)
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (minorant_le hp hd) ha)
    (mul_le_mul_of_nonneg_left (minorant_le hq hd) hb))
  have he : x * boost x 0.4 = x + (1 - x) * 0.4 := by unfold boost; field_simp; ring
  have hc : charge x 0.4 = minorant x (boost x 0.4) := by
    unfold charge minorant
    rw [he]; ring
  rw [hc]
  unfold minorant
  subst x
  rw [show b = 1 - a by linarith]
  exact le_of_eq (by ring)

private theorem move_convex (hp : 0 < p) (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a + b = 1) (hx : x = a * p + b * q) (hy : y = a * q + b * p)
    (hy' : 0 < y) (hj : 0 < J) (u : ℝ) :
    exp (-u + full x J + partialCost y J) ≤
      a * exp (-u + full p J + partialCost q J) + b * exp (-u + full q J + partialCost p J) := by
  have hl := strictConcaveOn_log_Ioi.concaveOn.2
    (Set.mem_Ioi.mpr hp) (Set.mem_Ioi.mpr hq) ha hb hs
  simp only [smul_eq_mul, ← hx] at hl
  have hd := charge_convex hq hp ha hb hs hy hy'
  refine le_trans ?_ (convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hs)
  rw [exp_le_exp]
  simp only [smul_eq_mul, full, partialCost]
  linarith only [mul_le_mul_of_nonneg_left hl hj.le, mul_le_mul_of_nonneg_left hd hj.le,
    congrArg (fun z ↦ z * (-u + 0.000003)) hs]

private theorem full_le (hp : 0 < p) (hx : p ≤ x) (hj : 0 < J) : full x J ≤ full p J :=
  add_le_add_left (mul_le_mul_of_nonpos_left (log_le_log hp hx) (neg_nonpos.mpr hj.le)) _

/-- A price check on the endpoints covers the entire segment, with the
two column powers and the two clique costs equal. -/
theorem Prices.between (h : Prices p q J J u u) (hp : 0 < p) (hpq : p < q) (hj : 0 < J)
    (hx : p ≤ x) (hy : p ≤ y) (hs : x + y = p + q) : Prices x y J J u u := by
  have hx' := hp.trans_le hx
  have hy' := hp.trans_le hy
  have hq := hp.trans hpq
  have hl := full_le hp hx hj
  have hr := full_le hp hy hj
  refine ⟨?_, (exp_le_exp.mpr hl).trans h.red, (exp_le_exp.mpr hr).trans h.red,
    (exp_le_exp.mpr (add_le_add_left hl _)).trans h.first, ?_, h.last⟩
  · let a := (q - x) / (q - p)
    let b := (x - p) / (q - p)
    have hden := sub_pos.mpr hpq
    have ha : 0 ≤ a := div_nonneg (by linarith) hden.le
    have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
    have he : a + b = 1 := by unfold a b; field_simp; ring
    have hx₀ : x = a * p + b * q := by unfold a b; field_simp; ring
    have hy₀ : y = a * q + b * p := by
      linarith only [hs, hx₀, congrArg (fun z ↦ z * (p + q)) he]
    have h₁ := move_convex hp hq ha hb he hx₀ hy₀ hy' hj u
    have h₂ := move_convex hq hp ha hb he hy₀ hx₀ hx' hj u
    linarith only [h₁, h₂, h.moves,
      congrArg (fun z ↦ z * (exp (-u + full p J + partialCost q J) +
        exp (-u + full q J + partialCost p J))) he]
  · rw [add_comm]
    exact (exp_le_exp.mpr (add_le_add_left hr _)).trans h.first

/-- Sweep the range of degrees between `p` and `q` in steps of size `e`. -/
theorem wide {e : ℝ} (hτ : 0 < τ) (hη : 0 < η) (he : 0 < e)
    (hp : 3 / 7 ≤ p) (hpq : p < q) (hgap : p + q + 3 * e < 1)
    (rates : Prices p q (τ + η) (τ + η) u u)
    (hbase : Supported Γ (u / τ) c) (hu : 0 ≤ U) (hcost : u + τ * c ≤ (1 + τ + τ) * U) :
    Band Γ (p + e) (p + e) U U := by
  have one : ∀ x y r t : ℝ, p ≤ x → p ≤ y → x + y = p + q → x < r → y < t →
      Band Γ r t U U := by
    intro x y r t hx hy hs hr ht
    exact joint_band hτ hτ hη hη (hp.trans hx) (by linarith) (hp.trans hy) (by linarith)
      hr ht hbase hbase (rates.between (by linarith) hpq (add_pos hτ hη) hx hy hs) hcost hcost
  obtain ⟨m, hm⟩ := exists_nat_gt ((q - p) / e)
  suffices ∀ x : ℝ, p ≤ x → x ≤ q → q - x ≤ m * e → Band Γ (x + e) (p + e) U U from
    this p le_rfl hpq.le ((div_lt_iff₀ he).mp hm).le
  clear hm
  induction m with
  | zero =>
    intro x hx hx' h
    simp only [Nat.cast_zero, zero_mul] at h
    exact one q p _ _ hpq.le le_rfl (add_comm _ _) (by linarith) (by linarith)
  | succ m ih =>
    intro x hx hx' h
    rcases lt_or_ge (q - x) e with hl | hl
    · exact one q p _ _ hpq.le le_rfl (add_comm _ _) (by linarith) (by linarith)
    push_cast at h
    exact (ih (x + e) (by linarith) (by linarith) (by linarith)).join
      (one x (p + q - x) _ (p + q - x + e) hx (by linarith) (by ring)
        (by linarith) (by linarith)) hu hu (by linarith)


end TruthMines.DiagonalRamsey.Twin
