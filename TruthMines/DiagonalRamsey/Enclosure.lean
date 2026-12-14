module

public import TruthMines.DiagonalRamsey.Kernels
public import TruthMines.DiagonalRamsey.Fixed

/-!
# Enclosing the two-colour correlation test

Write each cube as the difference of the cubes of the positive and
negative parts. On each rectangle replace any convex component with
negative coefficient by its tangent at the midpoint. This gives a
separately convex upper bound for the polynomial. Compare it at the
four corners with an affine lower bound for the exponential sum.
-/

@[expose] public section

noncomputable section
namespace TruthMines.DiagonalRamsey.Twin

open Finset Real Filter Topology

open TruthMines.DiagonalRamsey.Cert

/-- The main move and three unrestricted perturbations. -/
def combine (f : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  f x (0.38 * y) + 0.000002 * (f x (-0.75 * y) + f (-0.75 * x) y) +
    0.000002 * f (-0.75 * x) (-0.75 * y)

def envelope (x y : ℝ) : ℝ :=
  0.99999 * combine (fun a b ↦ exp (a + b)) x y

private def sqTest (c x y : ℝ) := if 0 ≤ y then x ^ 2 else 2 * c * x - c ^ 2

private def cube (x : ℝ) := max x 0 ^ 3

private def slope (c x : ℝ) := 3 * max c 0 ^ 2 * x - 2 * max c 0 ^ 3

private lemma slope_le (c x : ℝ) : slope c x ≤ cube x := by
  let d := max c 0
  let u := max x 0
  have hd : 0 ≤ d := le_max_right ..
  have hu : 0 ≤ u := le_max_right ..
  change 3 * d ^ 2 * x - 2 * d ^ 3 ≤ u ^ 3
  linarith only [mul_nonneg (sq_nonneg (u - d)) (show 0 ≤ u + 2 * d by positivity),
    mul_le_mul_of_nonneg_left (show x ≤ u from le_max_left ..) (sq_nonneg d)]

private def cbTest (c x y : ℝ) :=
  if 0 ≤ y then cube x - slope (-c) (-x) else slope c x - cube (-x)

private lemma cube_range (c x : ℝ) :
    slope c x - cube (-x) ≤ x ^ 3 ∧ x ^ 3 ≤ cube x - slope (-c) (-x) := by
  have h : cube x - cube (-x) = x ^ 3 := by
    unfold cube
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]
      ring
    rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring
  constructor <;> linarith only [h, slope_le c x, slope_le (-c) (-x)]

private def upper (c g x y : ℝ) :=
  0.570855 * (x + y) + 0.71058 * (x * y) +
    0.14385 * (sqTest c x y * y + sqTest g y x * x) +
    0.0044 * (cbTest c x y * y + cbTest g y x * x)

private lemma poly_le (c g x y : ℝ) : poly x y ≤ upper c g x y := by
  have he (a b t : ℝ) : a ^ 2 * b ≤ sqTest t a b * b := by
    unfold sqTest
    split
    · exact le_rfl
    exact mul_le_mul_of_nonpos_right (by nlinarith [sq_nonneg (a - t)]) (by linarith)
  have hc (a b t : ℝ) : a ^ 3 * b ≤ cbTest t a b * b := by
    unfold cbTest
    split
    · exact mul_le_mul_of_nonneg_right (cube_range t a).2 (by assumption)
    exact mul_le_mul_of_nonpos_right (cube_range t a).1 (by linarith)
  unfold poly upper
  linarith only [he x y c, he y x g, hc x y c, hc y x g]

private def mix (t a b : ℝ) := t * a + (1 - t) * b

private lemma mix_chord (t a b c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (y : ℝ) :
    sqTest c (mix t a b) y * y ≤ mix t (sqTest c a y * y) (sqTest c b y * y) := by
  by_cases hy : 0 ≤ y
  · simp only [sqTest, hy, ↓reduceIte, mix]
    linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht'))
      (sq_nonneg (a - b))) hy]
  simp only [sqTest, hy, ↓reduceIte]
  unfold mix
  exact le_of_eq (by ring)

private lemma mix_other (t a b c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    sqTest c y (mix t a b) * mix t a b ≤
      mix t (sqTest c y a * a) (sqTest c y b * b) := by
  have hh (u : ℝ) : sqTest c y (mix t a b) * u ≤ sqTest c y u * u := by
    have hu : 2 * c * y - c ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg (y - c)]
    unfold sqTest
    split <;> split
    · exact le_rfl
    · exact mul_le_mul_of_nonpos_right hu (by linarith)
    · exact mul_le_mul_of_nonneg_right hu (by assumption)
    · exact le_rfl
  have h := add_le_add (mul_le_mul_of_nonneg_left (hh a) ht)
    (mul_le_mul_of_nonneg_left (hh b) (sub_nonneg.mpr ht'))
  simpa only [mix, mul_add, mul_left_comm] using h

private lemma cube_chord (t a b : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    cube (mix t a b) ≤ mix t (cube a) (cube b) := by
  set x := mix t a b
  have h : slope x x = cube x := by
    unfold slope cube
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx]; ring
    rw [max_eq_right hx]; ring
  rw [← h]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (slope_le x a) ht)
    (mul_le_mul_of_nonneg_left (slope_le x b) (sub_nonneg.mpr ht')))
  unfold slope
  dsimp [x, mix]
  ring

private lemma cb_chord (t a b c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    cbTest c (mix t a b) y * y ≤ mix t (cbTest c a y * y) (cbTest c b y * y) := by
  by_cases hy : 0 ≤ y
  · have h := mul_le_mul_of_nonneg_right (cube_chord t a b ht ht') hy
    simp only [cbTest, hy, ↓reduceIte, mix, slope] at h ⊢
    linarith only [h]
  have h := mul_le_mul_of_nonpos_right (cube_chord t (-a) (-b) ht ht') (le_of_not_ge hy)
  rw [show mix t (-a) (-b) = -mix t a b by unfold mix; ring] at h
  simp only [cbTest, hy, ↓reduceIte, mix, slope] at h ⊢
  linarith only [h]

private lemma cb_other (t a b c : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) (y : ℝ) :
    cbTest c y (mix t a b) * mix t a b ≤
      mix t (cbTest c y a * a) (cbTest c y b * b) := by
  have hh (u : ℝ) : cbTest c y (mix t a b) * u ≤ cbTest c y u * u := by
    have hu := (cube_range c y).1.trans (cube_range c y).2
    unfold cbTest
    split <;> split
    · exact le_rfl
    · exact mul_le_mul_of_nonpos_right hu (by linarith)
    · exact mul_le_mul_of_nonneg_right hu (by assumption)
    · exact le_rfl
  have h := add_le_add (mul_le_mul_of_nonneg_left (hh a) ht)
    (mul_le_mul_of_nonneg_left (hh b) (sub_nonneg.mpr ht'))
  simpa only [mix, mul_add, mul_left_comm] using h

private theorem poly_first (c g t a b y : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    upper c g (mix t a b) y ≤ mix t (upper c g a y) (upper c g b y) := by
  have h₁ := mix_chord t a b c ht ht' y
  have h₂ := mix_other t a b g ht ht' y
  have h₃ := cb_chord t a b c ht ht' y
  have h₄ := cb_other t a b g ht ht' y
  unfold mix at h₁ h₂ h₃ h₄
  unfold upper mix
  linarith only [h₁, h₂, h₃, h₄]

private theorem poly_last (c g t a b x : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    upper c g x (mix t a b) ≤ mix t (upper c g x a) (upper c g x b) := by
  have h₁ := mix_chord t a b g ht ht' x
  have h₂ := mix_other t a b c ht ht' x
  have h₃ := cb_chord t a b g ht ht' x
  have h₄ := cb_other t a b c ht ht' x
  unfold mix at h₁ h₂ h₃ h₄
  unfold upper mix
  linarith only [h₁, h₂, h₃, h₄]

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

/-- Rational affine lower estimate. -/
private structure Sheet where
  x : ℚ
  y : ℚ
  c : ℚ

private def Sheet.atR (f : Sheet) (x y : ℝ) : ℝ :=
  f.x * x + f.y * y + f.c

private def Sheet.atQ (f : Sheet) (x y : ℚ) : ℚ :=
  f.x * x + f.y * y + f.c

private lemma between (f : Sheet) {a b d e c g x y : ℝ}
    (hx : a ≤ x) (hx' : x ≤ b) (hy : d ≤ y) (hy' : y ≤ e)
    (h₁ : 0.89065 + upper c g a d ≤ f.atR a d) (h₂ : 0.89065 + upper c g b d ≤ f.atR b d)
    (h₃ : 0.89065 + upper c g a e ≤ f.atR a e) (h₄ : 0.89065 + upper c g b e ≤ f.atR b e) :
    0.89065 + upper c g x y ≤ f.atR x y := by
  obtain ⟨u, hu, hu', rfl⟩ := mix_of_between hx hx'
  obtain ⟨v, hv, hv', rfl⟩ := mix_of_between hy hy'
  have row (z : ℝ) (l : 0.89065 + upper c g a z ≤ f.atR a z) (r : 0.89065 + upper c g b z ≤ f.atR b z) :
      0.89065 + upper c g (mix u a b) z ≤ f.atR (mix u a b) z := by
    have hc := poly_first c g u a b z hu hu'
    unfold mix at hc
    unfold Sheet.atR at l r ⊢
    unfold mix
    linarith only [hc, mul_le_mul_of_nonneg_left l hu,
      mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hu')]
  have hc := poly_last c g v d e (mix u a b) hv hv'
  have l := row d h₁ h₂
  have r := row e h₃ h₄
  unfold mix at hc
  unfold Sheet.atR at l r ⊢
  unfold mix at l r ⊢
  linarith only [hc, mul_le_mul_of_nonneg_left l hv,
    mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hv')]

private def expQ (t : ℚ) : ℚ :=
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

private def lower (a b t : ℚ) : Sheet :=
  let w := expQ t
  ⟨w * a, w * b, w * (1 - t)⟩

private theorem lower_le (a b t : ℚ) (x y : ℝ) :
    (lower a b t).atR x y ≤ exp (a * x + b * y) := by
  let z : ℝ := a * x + b * y - (t : ℝ)
  have h : (0 : ℝ) ≤ expQ t := by
    unfold expQ
    positivity
  calc
    _ = (expQ t : ℝ) * (z + 1) := by
      simp only [Sheet.atR, lower, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, z]
      ring
    _ ≤ (expQ t : ℝ) * exp z := mul_le_mul_of_nonneg_left (add_one_le_exp _) h
    _ ≤ exp t * exp z := mul_le_mul_of_nonneg_right (expQ_le _) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; unfold z; ring

private def addSheets (l₀ l₁ l₂ l₃ : Sheet) : Sheet :=
  let f (z : Sheet → ℚ) :=
    0.99999 * (z l₀ + 0.000002 * (z l₁ + z l₂) + 0.000002 * z l₃)
  ⟨f Sheet.x, f Sheet.y, f Sheet.c⟩

private def sheet (a b d e : ℚ) : Sheet :=
  let t (r s : ℚ) :=
    min ((r * (a + b) + s * (d + e)) / 2)
      (min (r * a) (r * b) + min (s * d) (s * e) + 1/2)
  let f (r s : ℚ) := lower r s (t r s)
  addSheets (f 1 0.38) (f 1 (-0.75)) (f (-0.75) 1) (f (-0.75) (-0.75))

private theorem sheet_le (a b d e : ℚ) (x y : ℝ) :
    (sheet a b d e).atR x y ≤ envelope x y := by
  let t (r s : ℚ) :=
    min ((r * (a + b) + s * (d + e)) / 2)
      (min (r * a) (r * b) + min (s * d) (s * e) + 1/2)
  let f (r s : ℚ) := lower r s (t r s)
  have he (m n k l : Sheet) : (addSheets m n k l).atR x y =
      0.99999 * (m.atR x y + 0.000002 * (n.atR x y + k.atR x y) + 0.000002 * l.atR x y) := by
    norm_num [Sheet.atR, addSheets]
    ring
  change (addSheets (f 1 0.38) (f 1 (-0.75)) (f (-0.75) 1) (f (-0.75) (-0.75))).atR x y ≤ _
  rw [he]
  have h (r s : ℚ) : (f r s).atR x y ≤ exp (r * x + s * y) :=
    lower_le _ _ _ _ _
  have hm := h 1 0.38
  have hn := h 1 (-0.75)
  have hk := h (-0.75) 1
  have hl := h (-0.75) (-0.75)
  simp only [Rat.cast_one, Rat.cast_neg, Rat.cast_ofScientific, one_mul] at hm hn hk hl
  unfold envelope combine
  gcongr

private def sqQ (c x y : ℚ) := if 0 ≤ y then x ^ 2 else 2 * c * x - c ^ 2

private def slopeQ (c x : ℚ) := 3 * max c 0 ^ 2 * x - 2 * max c 0 ^ 3

private def cbQ (c x y : ℚ) :=
  if 0 ≤ y then max x 0 ^ 3 - slopeQ (-c) (-x) else slopeQ c x - max (-x) 0 ^ 3

private def corner (f : Sheet) (c g x y : ℚ) : Bool :=
  decide (0.89065 + (0.570855 * (x + y) + 0.71058 * (x * y) +
    0.14385 * (sqQ c x y * y + sqQ g y x * x) + 0.0044 * (cbQ c x y * y + cbQ g y x * x)) ≤ f.atQ x y)

private theorem corner_le {f : Sheet} {a b c g : ℚ} (h : corner f c g a b) :
    0.89065 + upper c g a b ≤ f.atR a b := by
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h)
  simpa only [Sheet.atQ, Sheet.atR, upper, sqQ, sqTest, apply_ite Rat.cast, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_ofScientific, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_nonneg, cbQ, cbTest, cube, slopeQ, slope, Rat.cast_max, Rat.cast_neg,
    Rat.cast_zero] using ht

private def patch (a b d e : ℚ) : Bool :=
  let f := sheet a b d e
  let c := (a + b) / 2
  let g := (d + e) / 2
  corner f c g a d && corner f c g b d && corner f c g a e && corner f c g b e

private def grid (a b d e : ℚ) : ℕ → Bool
  | 0 => patch a b d e
  | n + 1 =>
    patch a b d e ||
      (let x := (a + b) / 2
       let y := (d + e) / 2
       grid a x d y n && grid x b d y n && grid a x y e n && grid x b y e n)

private lemma grid_le {x y : ℝ} {a b d e : ℚ} {n : ℕ} (h : grid a b d e n)
    (hx : a ≤ x) (hx' : x ≤ b) (hy : d ≤ y) (hy' : y ≤ e) :
    0.89065 + poly x y ≤ envelope x y := by
  induction n generalizing a b d e
  all_goals
    by_cases hp : patch a b d e
    · simp only [patch, Bool.and_eq_true] at hp
      obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := hp
      have hu := between _ hx hx' hy hy' (corner_le h₁) (corner_le h₂) (corner_le h₃) (corner_le h₄)
      exact (add_le_add_right (poly_le _ _ x y) _).trans (hu.trans (sheet_le _ _ _ _ _ _))
    simp only [grid, hp, Bool.false_or, Bool.and_eq_true, Bool.false_eq_true] at h
  rename_i n ih
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ := h
  rcases le_total x (((a + b) / 2 : ℚ) : ℝ) with h₅ | h₅ <;>
    rcases le_total y (((d + e) / 2 : ℚ) : ℝ) with h₆ | h₆
  · exact ih h₁ hx h₅ hy h₆
  · exact ih h₃ hx h₅ h₆ hy'
  · exact ih h₂ h₅ hx' hy h₆
  · exact ih h₄ h₅ hx' h₆ hy'


set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem compact_envelope {x y : ℝ} (hx : |x| ≤ 128) (hy : |y| ≤ 128) :
    0.89065 + poly x y ≤ envelope x y := by
  have hc : grid (-128) 128 (-128) 128 14 := by decide +kernel
  obtain ⟨hl, hr⟩ := abs_le.mp hx
  obtain ⟨hb, ht⟩ := abs_le.mp hy
  exact grid_le hc (by simpa) (by simpa) (by simpa) (by simpa)

end TruthMines.DiagonalRamsey.Twin
