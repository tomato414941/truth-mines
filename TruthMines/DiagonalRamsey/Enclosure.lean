module

public import TruthMines.DiagonalRamsey.Kernels
public import TruthMines.DiagonalRamsey.Fixed

/-!
# Enclosing the two-colour correlation test

For s = x + y, bound the factor of xy on a short interval in s.
Use a tangent to the exponential. The residual is quadratic in x - y,
concave in s at fixed factor and affine in the factor at fixed s.
Thus four rational discriminant tests suffice per interval.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology


open TruthMines.DiagonalRamsey.Cert

/-- The main move and three unrestricted perturbations. -/
def combine (z : ℝ) (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x (z * y) + 1e-11 * (f x (-0.19 * y) + f (-0.19 * x) y) +
    1e-11 * f (-0.19 * x) (-0.19 * y)

def envelope (z x y : ℝ) : ℝ :=
  0.99999 * (exp (x + z * y) + 1e-11 * exp (-0.19 * (x + y)))

private def mix (t a b : ℝ) := t * a + (1 - t) * b

private theorem mix_of_between {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mix t a b := by
  rcases (ha.trans hb).eq_or_lt with he | he
  · exact ⟨1, zero_le_one, le_rfl, by simp [mix, ha.antisymm (hb.trans he.ge)]⟩
  have h := sub_pos.mpr he
  refine ⟨(b - x) / (b - a), div_nonneg (sub_nonneg.mpr hb) h.le,
    (div_le_one h).mpr (by linarith), ?_⟩
  unfold mix
  field_simp
  ring

def expQ (t : ℚ) : ℚ :=
  power ⌊(prec : ℚ) + t * scale⌋.toNat 11 / (prec : ℚ)

private theorem expQ_le (t : ℚ) : (expQ t : ℝ) ≤ exp t := by
  let k := ⌊(prec : ℚ) + t * scale⌋
  have he : expQ t = (power k.toNat 11 : ℚ) / prec := rfl
  rw [he, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rcases le_total 0 k with hk | hk
  · have hh : (k.toNat : ℝ) ≤ (prec : ℝ) + (t : ℝ) * scale := by
      have hp : (k.toNat : ℚ) ≤ (prec : ℚ) + t * scale := by
        have hcast : (k.toNat : ℚ) = (k : ℚ) := by
          exact_mod_cast Int.toNat_of_nonneg hk
        exact hcast.trans_le (Int.floor_le _)
      simpa using (Rat.cast_le (K := ℝ)).mpr hp
    have h : (k.toNat : ℝ) / prec ≤ 1 + (t : ℝ) / 16 ^ 11 := by
      apply (div_le_iff₀ prec_pos).mpr
      refine hh.trans_eq ?_
      unfold prec
      push_cast
      ring
    exact (power_le h 11).trans_eq (by congr 1; field_simp)
  have he0 : k.toNat = 0 := Int.toNat_eq_zero.mpr hk
  rw [he0, show power 0 11 = 0 by decide +kernel, Nat.cast_zero, zero_div]
  exact (exp_pos _).le

namespace Profile

private def slack (P : Profile) (c t y s k d : ℝ) : ℝ :=
  c * (1 - t + (1 + P.z) * s / 2) + y - P.C - P.A * s - k * s ^ 2 / 4 +
    c * (1 - P.z) * d / 2 + k * d ^ 2 / 4

private theorem between {P : Profile} {c t y a b r u s k d : ℝ}
    (hs : a ≤ s) (hs' : s ≤ b) (hk : r ≤ k) (hk' : k ≤ u) (hp : 0 ≤ k)
    (h₁ : 0 ≤ P.slack c t y a r d) (h₂ : 0 ≤ P.slack c t y a u d)
    (h₃ : 0 ≤ P.slack c t y b r d) (h₄ : 0 ≤ P.slack c t y b u d) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨v,hv,hv',he⟩ := mix_of_between hk hk'
  have step (x : ℝ) (h : 0 ≤ P.slack c t y x r d) (h' : 0 ≤ P.slack c t y x u d) :
      0 ≤ P.slack c t y x k d := by
    rw [he]
    refine (add_nonneg (mul_nonneg hv h) (mul_nonneg (sub_nonneg.mpr hv') h')).trans_eq ?_
    unfold slack mix
    ring
  obtain ⟨w,hw,hw',hs⟩ := mix_of_between hs hs'
  rw [hs]
  have hi := add_nonneg (mul_nonneg hw (step a h₁ h₂))
    (mul_nonneg (sub_nonneg.mpr hw') (step b h₃ h₄))
  refine hi.trans ?_
  unfold slack mix
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) hp)
    (sq_nonneg (a - b))]

def corner (P : Profile) (c t y s k : ℚ) : Bool :=
  let u := c * (1 - t + (1 + P.z) * s / 2) + y - P.C - P.A * s - k * s ^ 2 / 4
  decide (0 ≤ k ∧ 0 ≤ u ∧ c ^ 2 * (1 - P.z) ^ 2 ≤ 4 * k * u)

private theorem quadratic {u k b : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (he : b ^ 2 ≤ 4 * k * u) (d : ℝ) : 0 ≤ u + b * d / 2 + k * d ^ 2 / 4 := by
  rcases hk.eq_or_lt with h | h
  · have hb : b = 0 := by rw [← h] at he; nlinarith
    simpa [← h, hb] using hu
  apply nonneg_of_mul_nonneg_right _ (show 0 < 4 * k by positivity)
  linarith only [he, sq_nonneg (k * d + b)]

private theorem corner_le {P : Profile} {c t y s k : ℚ} (h : P.corner c t y s k) (d : ℝ) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨hk,hu,he⟩ := of_decide_eq_true h
  have hh := (Rat.cast_le (K := ℝ)).mpr he
  have hp := (Rat.cast_le (K := ℝ)).mpr hu
  simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_div, Rat.cast_pow] at hh hp
  rw [← mul_pow] at hh
  exact quadratic (Rat.cast_nonneg.mpr hk) hp hh d

def factorQ (P : Profile) (s : ℚ) : ℚ := P.B * (1 + P.w * s) ^ 16

def low (P : Profile) (a : ℚ) : ℚ :=
  if 0 ≤ 1 + P.w * a then P.factorQ a else 0

def high (P : Profile) (a b : ℚ) : ℚ := max (P.factorQ a) (P.factorQ b)

private lemma factor_cast (P : Profile) (s : ℚ) : (P.factorQ s : ℝ) = P.factor s := by
  simp [factorQ, factor]

private lemma factor_range {P : Profile} {a b : ℚ} {s : ℝ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hs : a ≤ s) (hs' : s ≤ b) :
    (P.low a : ℝ) ≤ P.factor s ∧ P.factor s ≤ P.high a b ∧ 0 ≤ P.factor s := by
  have hu : 0 ≤ P.factor s := mul_nonneg hb (Even.pow_nonneg (by decide : Even 16) _)
  have he (x : ℝ) : P.factor x = (P.B : ℝ) * |1 + P.w * x| ^ 16 := by
    rw [factor, (show Even (16 : ℕ) by decide).pow_abs]
  have hl := add_le_add_right (mul_le_mul_of_nonneg_left hs hw) (1 : ℝ)
  have hr := add_le_add_right (mul_le_mul_of_nonneg_left hs' hw) (1 : ℝ)
  refine ⟨?_, ?_, hu⟩
  · unfold low
    split
    · rename_i h
      rw [factor_cast, factor, factor]
      have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
      push_cast at h'
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h' hl _) hb
    simpa using hu
  · rw [high, Rat.cast_max, factor_cast, factor_cast, he, he, he]
    rcases le_total 0 (1 + P.w * s) with h | h
    · apply le_max_of_le_right
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg h).le.trans (hr.trans (le_abs_self _))) _) hb
    · apply le_max_of_le_left
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonpos h).le.trans
          ((neg_le_neg hl).trans (neg_le_abs _))) _) hb


/-- Search for a tangent near the minimizer at the midpoint. The proof
only needs the four corner tests to pass, irrespective of how t is chosen. -/
def search (P : Profile) (m a b : ℚ) : ℕ → ℚ
  | 0 => (a + b) / 2
  | n + 1 =>
    let t := (a + b) / 2
    if (t - (1 + P.z) * m / 2) * P.factorQ m + 0.99999 * (1 - P.z) ^ 2 * expQ t / 2 < 0
    then P.search m t b n else P.search m a t n

/-- A quadratic approximation avoids repeated exponential searches in the
densely subdivided central interval. Only the corner tests have to be exact. -/
def contact (P : Profile) (m : ℚ) : ℚ :=
  if m < -5 then 0
  else if m ≤ 5 then -0.364694 + 0.512325 * m - 0.01669 * m ^ 2
  else P.search m 0 65 8

def slope (m t : ℚ) := if m < -5 then 0 else 0.99999 * expQ t

def error (b : ℚ) := 0.99999 * 1e-11 * expQ (-0.19 * b)

def patch (P : Profile) (a b : ℚ) : Bool :=
  let m := (a + b) / 2
  let t := P.contact m
  let test := P.corner (slope m t) t (error b)
  test a (P.low a) && test a (P.high a b) && test b (P.low a) && test b (P.high a b)

private theorem tangent (m t : ℚ) (x : ℝ) :
    (slope m t : ℝ) * (1 - t + x) ≤ 0.99999 * exp x := by
  unfold slope
  split
  · rw [Rat.cast_zero, zero_mul]
    positivity
  have hp : (0 : ℝ) ≤ expQ t := by unfold expQ; positivity
  rw [Rat.cast_mul, Rat.cast_ofScientific, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (expQ t : ℝ) * exp (x - t) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (x - t)]) hp
    _ ≤ exp t * exp (x - t) := mul_le_mul_of_nonneg_right (expQ_le _) (exp_pos _).le
    _ = _ := by rw [← exp_add, add_sub_cancel]

private theorem error_le {b : ℚ} {s : ℝ} (h : s ≤ b) :
    (error b : ℝ) ≤ 0.99999 * 1e-11 * exp (-0.19 * s) := by
  simp only [error, Rat.cast_mul, Rat.cast_ofScientific]
  refine mul_le_mul_of_nonneg_left ((expQ_le _).trans ?_) (by norm_num)
  rw [exp_le_exp, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofScientific]
  linarith

private theorem patch_le {P : Profile} {x y : ℝ} {a b : ℚ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (h : P.patch a b)
    (hx : a ≤ x + y) (hy : x + y ≤ b) :
    P.C + P.poly x y ≤ envelope P.z x y := by
  simp only [patch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  obtain ⟨hk,hk',hp⟩ := factor_range hb hw hx hy
  have hu := between hx hy hk hk' hp (corner_le h₁ (x - y)) (corner_le h₂ _)
    (corner_le h₃ _) (corner_le h₄ _)
  let m := (a + b) / 2
  let t := P.contact m
  change 0 ≤ P.slack (slope m t) t (error b) (x + y) _ (x - y) at hu
  unfold poly envelope
  unfold slack at hu
  linarith only [hu, tangent m t (x + P.z * y), error_le hy]

def grid (P : Profile) (a b : ℚ) : ℕ → Bool
  | 0 => P.patch a b
  | n + 1 =>
    P.patch a b || (P.grid a ((a + b) / 2) n && P.grid ((a + b) / 2) b n)

private lemma grid_le {P : Profile} {x y : ℝ} {a b : ℚ} {n : ℕ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (h : P.grid a b n)
    (hx : a ≤ x + y) (hy : x + y ≤ b) :
    P.C + P.poly x y ≤ envelope P.z x y := by
  induction n generalizing a b
  · exact patch_le hb hw h hx hy
  rename_i n ih
  simp only [grid, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with hp | ⟨hl,hr⟩
  · exact patch_le hb hw hp hx hy
  rcases le_total (x + y) (((a + b) / 2 : ℚ) : ℝ) with h' | h'
  · exact ih hl hx h'
  · exact ih hr h' hy

/-- Conditions for the compact comparison and elementary growth bounds. -/
structure Valid (P : Profile) : Prop where
  zlo : (0.2 : ℝ) ≤ P.z
  zhi : (P.z : ℝ) < 1
  clo : (0 : ℝ) ≤ P.C
  chi : (P.C : ℝ) ≤ 1
  alo : (0 : ℝ) ≤ P.A
  ahi : (P.A : ℝ) ≤ 1
  blo : (0 : ℝ) ≤ P.B
  bhi : (P.B : ℝ) ≤ 1
  wlo : (0 : ℝ) ≤ P.w
  whi : (P.w : ℝ) ≤ 0.25
  compact : ∀ {x y : ℝ}, |x| ≤ 1024 → |y| ≤ 1024 →
    P.C + P.poly x y ≤ envelope P.z x y

def check (P : Profile) : Bool :=
  decide (0.2 ≤ P.z ∧ P.z < 1 ∧ 0 ≤ P.C ∧ P.C ≤ 1 ∧ 0 ≤ P.A ∧ P.A ≤ 1 ∧
    0 ≤ P.B ∧ P.B ≤ 1 ∧ 0 ≤ P.w ∧ P.w ≤ 0.25) && P.grid (-2048) 2048 22

theorem check_sound {P : Profile} (h : P.check) : P.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz,hz',hc,hc',ha,ha',hb,hb',hw,hw'⟩,ht⟩ := h
  have hb₀ : (0 : ℝ) ≤ P.B := by exact_mod_cast hb
  have hw₀ : (0 : ℝ) ≤ P.w := by exact_mod_cast hw
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb₀, ?_, hw₀, ?_, ?_⟩
  · simpa using (Rat.cast_le (K := ℝ)).mpr hz
  · exact_mod_cast hz'
  · exact_mod_cast hc
  · exact_mod_cast hc'
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb'
  · simpa using (Rat.cast_le (K := ℝ)).mpr hw'
  · intro x y hx hy
    obtain ⟨hl,hr⟩ := abs_le.mp hx
    obtain ⟨hd,hu⟩ := abs_le.mp hy
    apply grid_le hb₀ hw₀ ht <;> push_cast <;> linarith

end Profile

/-- A choice of the partial tilt and a certified budget for the two moves. -/
def Admissible (z L : ℝ) : Prop :=
  ∃ P : Profile, P.Valid ∧ (P.z : ℝ) = z ∧ L + 0.00002 ≤ P.C

theorem Admissible.bounds {z L : ℝ} (h : Admissible z L) : 0.2 ≤ z ∧ z < 1 := by
  obtain ⟨P,hP,rfl,_⟩ := h
  exact ⟨hP.zlo,hP.zhi⟩

end TruthMines.DiagonalRamsey.Twin
