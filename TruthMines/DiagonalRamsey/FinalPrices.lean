module

public import TruthMines.DiagonalRamsey.Symmetry
public import TruthMines.DiagonalRamsey.Fixed

/-!
# Checking prices for a two-colour degree interval

For the three unrestricted tests a uniform bound suffices.
Only the sum of the two move prices requires sharp estimates.
-/

@[expose] public section

namespace TruthMines.DiagonalRamsey.Cert

open Real Twin


/-- Small excess on each column power, in units of `1 / scale`. -/
def excess := 100000

theorem excess_val : val excess = 0.000001 := by norm_num [val, excess, scale]

private theorem budget {p q J K u v θ L : ℝ} (hz : Admissible θ L)
    (hp : 0.16 ≤ p) (hq : 0.16 ≤ q) (hj : 0 ≤ J) (hk : 0 ≤ K) (hj' : J ≤ 5.63) (hk' : K ≤ 5.63)
    (hm : exp (-u + full p J + partialCost q K θ) + exp (-v + full q K + partialCost p J θ) ≤ L) :
    Prices θ L p q J K u v := by
  have h₁ : -log 0.16 < 1.84 := by
    have hh := inv_log (n := 16000000000) (x := 184000000000) (by decide +kernel) (by decide)
    norm_num [val, scale] at hh
    norm_num
    exact hh
  have h₂ : log 1.19 ≤ 0.19 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.19)]
  have he : exp 11.45 ≤ 100000 := by
    have hh := diagonal_log (n := 100000) (d := 1) (x := 1145000000000)
      (by decide +kernel) (by decide) (by decide)
    norm_num [val, scale] at hh
    exact ((lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 100000)).mp (by norm_num; exact hh)).le
  have bound {x t : ℝ} (hx : 0.16 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 5.63) :
      full x t ≤ 5.63 * 1.84 + 0.000001 := by
    unfold full
    rw [neg_mul, ← mul_neg]
    exact add_le_add_left ((mul_le_mul_of_nonneg_left
      ((neg_le_neg (log_le_log (by norm_num) hx)).trans h₁.le) ht).trans
      (mul_le_mul_of_nonneg_right ht' (by norm_num))) _
  have ha := mul_le_mul_of_nonneg_left h₂ hj
  have hb := mul_le_mul_of_nonneg_left h₂ hk
  refine ⟨hz, hm, le_trans (exp_le_exp.mpr ?_) he, le_trans (exp_le_exp.mpr ?_) he,
    le_trans (exp_le_exp.mpr ?_) he⟩
  · linarith only [bound hp hj hj', hb, hk']
  · linarith only [bound hq hk hk', ha, hj']
  · linarith only [ha, hb, hj', hk']

/-- Upper bounds for the two logarithms depending on a density. -/
structure Logs where
  inv : ℕ
  boost : ℕ

def Logs.check (p z : ℕ) (d : Logs) :=
  decide (16000000000 ≤ p ∧ p < scale) && plus scale p d.inv &&
    plus (p * scale + (scale - p) * z) (p * scale) d.boost

structure Logs.Valid (p z : ℕ) (d : Logs) : Prop where
  lower : 0.16 ≤ val p
  upper : p < scale
  full : -log (val p) ≤ val d.inv
  partialLog : log (DiagonalRamsey.boost (val p) (val z)) ≤ val d.boost

theorem Logs.sound {p z : ℕ} {d : Logs} (h : d.check p z) (hz : z < scale) :
    d.Valid p z := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hp'⟩,hi⟩,hb⟩ := h
  have hp₀ : 0 < p := by omega
  exact ⟨(by norm_num [val, scale] : (0.16 : ℝ) ≤ val 16000000000).trans (val_mono hp),
    hp', (inv_log hi hp₀).le, (boost_log hb hp₀ hp' hz).le⟩

/-- A price r with exp(-d) < r. -/
structure Price where
  r : ℕ
  d : ℕ

/-- Clear four factors of the scale in the exponent comparison. -/
def Price.check (j k a q z ld : ℕ) (x y : Logs) (t : Price) : Bool :=
  decide (0 < t.r ∧
    (j + excess) * x.inv * scale ^ 2 +
      (k + excess) * (q * scale + (scale - q) * z) * y.boost +
      (3 * excess + t.d) * scale ^ 3 ≤
    j * a * scale ^ 2 + (k + excess) * (scale - q) * (scale - z) * ld) &&
    plus scale t.r t.d

private lemma Price.algebra {j k a q z ld : ℕ} {x y : Logs} {t : Price}
    (h : t.check j k a q z ld x y) (hq : q < scale) (hz : z < scale) :
    val (j + excess) * val x.inv +
      val (k + excess) * (val q + (1 - val q) * val z) * val y.boost +
      (3 * val excess + val t.d) ≤
    val j * val a + val (k + excess) * (1 - val q) * (1 - val z) * val ld := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hh := (Nat.cast_le (α := ℝ)).mpr h.1.2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hq.le,
    Nat.cast_sub hz.le] at hh
  have := scale_pos
  unfold val
  push_cast
  field_simp
  linarith only [hh]

theorem Price.sound {p q j k a z ld : ℕ} {x y : Logs} {t : Price}
    (h : t.check j k a q z ld x y) (hz : z < scale)
    (hd : minus (scale - z) scale ld) (hx : x.Valid p z) (hy : y.Valid q z) :
    exp (-(val j * val a) + full (val p) (val (j + excess)) +
      partialCost (val q) (val (k + excess)) (val z)) ≤ val t.r := by
  have hh := Price.algebra h hy.upper hz
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  have hq : 0 < val q := by linarith [hy.lower]
  have hq' := sub_pos.mpr (val_lt_one hy.upper)
  have hz' := sub_pos.mpr (val_lt_one hz)
  have hz₀ := val_nn z
  have he : val q * boost (val q) (val z) = val q + (1 - val q) * val z := by
    unfold boost
    field_simp
    ring
  have hd' := log_complement hd hz
  have hj := val_nn (j + excess)
  have hk := val_nn (k + excess)
  apply le_of_lt
  rw [← lt_log_iff_exp_lt (val_pos h.1.1)]
  unfold full partialCost charge
  rw [he]
  rw [excess_val] at hh
  linarith only [hh, inv_log h.2 h.1.1,
    mul_le_mul_of_nonneg_left hx.full hj,
    mul_le_mul_of_nonneg_left hy.partialLog
      (show 0 ≤ val (k + excess) * (val q + (1 - val q) * val z) by positivity),
    mul_le_mul_of_nonneg_left hd'.le
      (show 0 ≤ val (k + excess) * (1 - val q) * (1 - val z) by positivity)]


/-- The two prices evaluated at one extreme of a degree interval. -/
structure Endpoint where
  x : Logs
  y : Logs
  red : Price
  blue : Price

def Endpoint.check (p q j k a b z L ld : ℕ) (e : Endpoint) : Bool :=
  e.x.check p z && e.y.check q z && e.red.check j k a q z ld e.x e.y &&
    e.blue.check k j b p z ld e.y e.x && decide (e.red.r + e.blue.r ≤ L)

theorem Endpoint.sound {p q j k a b z L ld : ℕ} {e : Endpoint}
    (h : e.check p q j k a b z L ld) (hz : z < scale) (hd : minus (scale - z) scale ld)
    (hj : val (j + excess) ≤ 5.63) (hk : val (k + excess) ≤ 5.63)
    (had : Admissible (val z) (val L)) :
    0.16 ≤ val p ∧ 0.16 ≤ val q ∧
    Prices (val z) (val L) (val p) (val q) (val j + val excess) (val k + val excess)
      (val j * val a) (val k * val b) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hx,hy⟩,hr⟩,hb⟩,hs⟩ := h
  have ha := Logs.sound hx hz
  have hc := Logs.sound hy hz
  rw [← val_add, ← val_add]
  refine ⟨ha.lower, hc.lower, budget had ha.lower hc.lower (val_nn _) (val_nn _) hj hk ?_⟩
  refine (add_le_add (Price.sound hr hz hd ha hc) (Price.sound hb hz hd hc ha)).trans ?_
  rw [← val_add]
  exact val_mono hs

end TruthMines.DiagonalRamsey.Cert
