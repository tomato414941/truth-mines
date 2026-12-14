module

public import TruthMines.DiagonalRamsey.Intervals
public import TruthMines.DiagonalRamsey.Regular

/-!
# Checking the rectangular and final degree intervals

The check on a rectangular column uses three references to the original
family, one per coordinate and one for the opposite colour. Only the
same endpoint price checks as in the two-colour argument are needed.
-/

@[expose] public section

namespace TruthMines.DiagonalRamsey.Cert

open Real Twin


namespace RectCheck

/-- Use a little more slack than in the global sweeps. This permits
exact multiplication of the two density thresholds on the fixed grid. -/
def target := 99999000000

def tilt := 28000000000
def limit := 82014314850
def discount := 32850406695

private theorem target_sum {p : ℕ} (h : p ≤ target) :
    val p + val (target - p) = val target := by
  rw [← val_add, Nat.add_sub_of_le h]

private theorem room : val target + 3 * val pad ≤ 0.999994 := by
  norm_num [val, target, pad, scale]

private theorem product_eq {p x r : ℕ} (h : scale * p = x * r) : val p = val x * val r := by
  have hh := Nat.cast_inj (R := ℝ) |>.mpr h
  simp only [Nat.cast_mul] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

private theorem lower_cost {j k a d u : ℕ} (h : (scale + j + k) * u ≤ j * a + k * d) :
    (1 + val j + val k) * val u ≤ val j * val a + val k * val d := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

private theorem credit {j k a f g d v R : ℕ}
    (h : j * (a + f + g) + k * d ≤ (scale + j + k) * v + j * R) :
    val j * (val a + val f + val g) + val k * val d ≤
      (1 + val j + val k) * val v + val j * val R := by
  have hh := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_add, Nat.cast_mul] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

def edge (p q j k a b : ℕ) (e : Endpoint) : Bool :=
  e.check p q j k a b tilt limit discount

private theorem edge_sound {p q j k a b : ℕ} {e : Endpoint}
    (hv : Admissible (val tilt) (val limit))
    (hj : j + excess ≤ 563000000000) (hk : k + excess ≤ 563000000000)
    (h : edge p q j k a b e) :
    0.16 ≤ val p ∧ 0.16 ≤ val q ∧
    Prices (val tilt) (val limit) (val p) (val q) (val j + val excess) (val k + val excess)
      (val j * val a) (val k * val b) := by
  have cap {k : ℕ} (h : k ≤ 563000000000) : val k ≤ 5.63 :=
    (val_mono h).trans (by norm_num [val, scale])
  exact Endpoint.sound h (by decide) (by decide +kernel) (cap hj) (cap hk) hv

/-- A segment of internal **blue** degrees. The red thresholds p and s
already include the external red degree factor. -/
structure Piece where
  w : ℕ
  p : ℕ
  s : ℕ
  j : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  f : ℕ
  red : Anchor
  blue : Anchor
  outer : Anchor
  lo : Endpoint
  hi : Endpoint

namespace Piece

def check (xs : List Line) (R r U E V q : ℕ) (x : Piece) : Bool :=
  decide (0 < r ∧ r ≤ scale ∧ U ≤ V ∧ q < x.w ∧ x.w ≤ target ∧
    scale * x.p = (target - q) * r ∧ scale * x.s = (target - x.w) * r ∧
    0 < x.j ∧ 0 < x.k ∧ x.j + excess ≤ 563000000000 ∧ x.k + excess ≤ 563000000000 ∧
    (scale + x.j + x.k) * U ≤ x.j * x.a + x.k * x.blue.c ∧
    x.j * x.red.c + x.k * x.b ≤ (scale + x.j + x.k) * E ∧
    x.j * (x.a + x.f + x.outer.c) + x.k * x.blue.c ≤ (scale + x.j + x.k) * V + x.j * R) &&
  x.red.check xs x.a && x.blue.check xs x.b && x.outer.check xs x.f &&
  edge x.p q x.j x.k (x.a + x.f) x.b x.lo && edge x.s x.w x.j x.k (x.a + x.f) x.b x.hi

theorem sound {xs : List Line} {R r U E V q : ℕ} {x : Piece}
    (hv : Admissible (val tilt) (val limit)) (h : x.check xs R r U E V q) :
    q ≤ target ∧ U ≤ V ∧ InnerBand (family xs) (val R) (val r) (val U) (val E) (val V)
      (val (target - x.w) + val pad) (val q + val pad) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hr,hr',huv,hq,hw,hp,hs,hj,hk,hj',hk',hu,he,hv'⟩,
    ha⟩,hb⟩,hf⟩,hlo⟩,hhi⟩ := h
  obtain ⟨_,hq',hl⟩ := edge_sound hv hj' hk' hlo
  obtain ⟨hs',_,hh⟩ := edge_sound hv hj' hk' hhi
  rw [product_eq hp, val_add] at hl
  rw [product_eq hs] at hs'
  rw [product_eq hs, val_add] at hh
  have hqt := hq.le.trans hw
  have hsum : val (target - x.w) + val x.w = val target := (add_comm ..).trans (target_sum hw)
  have heq : val (target - x.w) + val x.w = val (target - q) + val q := by
    linarith only [hsum, target_sum hqt]
  have hlt : val (target - x.w) < val (target - q) := by linarith only [heq, val_lt hq]
  have hex := val_pos (by decide : 0 < excess)
  exact ⟨hqt,huv,rectangular_wide (val_pos hj) (val_pos hk) hex hex pad_pos (val_pos hr)
    (val_le_one hr') hs' hq' hlt heq (by linarith only [hsum,room]) hh hl
    (Anchor.sound ha) (Anchor.sound hb) (Anchor.sound hf) (val_nn _) (val_mono huv) (val_nn _)
    (lower_cost hu) (costs he) (credit hv')⟩

end Piece


def pieces (xs : List Line) (R r U E V q w : ℕ) : List Piece → Bool
  | [] => false
  | x :: ps => x.check xs R r U E V q &&
      (if ps.isEmpty then x.w == w else pieces xs R r U E V x.w w ps)

theorem pieces_sound {xs : List Line} {R r U E V q w : ℕ} {ps : List Piece}
    (hv : Admissible (val tilt) (val limit)) (h : pieces xs R r U E V q w ps) :
    q ≤ target ∧ U ≤ V ∧ InnerBand (family xs) (val R) (val r) (val U) (val E) (val V)
      (val (target - w) + val pad) (val q + val pad) := by
  induction ps generalizing q with
  | nil => contradiction
  | cons x ps ih =>
    rw [pieces, Bool.and_eq_true] at h
    obtain ⟨hq,huv,hl⟩ := Piece.sound hv h.1
    refine ⟨hq,huv,?_⟩
    have hh := h.2
    split at hh
    · rwa [← eq_of_beq hh]
    obtain ⟨hw,_,hr⟩ := ih hh
    exact hl.join hr (val_nn _) (val_mono huv) (val_nn _)
      (by linarith only [target_sum hw, room, pad_pos])

/-- An ordinary global line or a conditional bound from product columns. -/
inductive Source where
  | basic (ref : Anchor)
  | inner (v q w : ℕ) (ps : List Piece)

namespace Source

def cost : Source → ℕ
  | .basic t => t.c
  | .inner v _ _ _ => v

def check (xs : List Line) (R r U E : ℕ) : Source → Bool
  | .basic t => t.check xs E
  | .inner V q w ps =>
    let p := target - w
    decide (q + pad < scale ∧ p + pad < scale) &&
    plus scale (scale - (q + pad)) U && plus scale (scale - (p + pad)) E &&
    pieces xs R r U E V q w ps

theorem sound {xs : List Line} {R r U E : ℕ} {x : Source}
    (hv : Admissible (val tilt) (val limit)) (h : x.check xs R r U E) :
    Inside (family xs) (val R) (val r) (val E) (val x.cost) := by
  cases x with
  | basic t => exact inside_of_supported (Anchor.sound h)
  | inner V q w ps =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hq,hp⟩,hu⟩,he⟩,hs⟩ := h
    obtain ⟨_,huv,hi⟩ := pieces_sound hv hs
    exact hi.inside (val_nn _) (val_mono huv) (val_nn _)
      (by rw [← val_add]; exact greedy_log hu hq)
      (by rw [← val_add]; exact greedy_log he hp)

end Source

/-- At the top level, each segment ends at red degree r. -/
structure Range where
  r : ℕ
  j : ℕ
  k : ℕ
  a : ℕ
  b : ℕ
  red : Source
  blue : Source
  lo : Endpoint
  hi : Endpoint

namespace Range

def check (xs : List Line) (R U p : ℕ) (x : Range) : Bool :=
  decide (p < x.r ∧ x.r ≤ target ∧ 0 < x.j ∧ 0 < x.k ∧
    x.j + excess ≤ 563000000000 ∧ x.k + excess ≤ 563000000000 ∧
    x.j * (x.a + x.red.cost) + x.k * (x.b + x.blue.cost) ≤ (scale + x.j + x.k) * R) &&
  x.red.check xs R (target - x.r) U x.a && x.blue.check xs R p U x.b &&
  edge p (target - p) x.j x.k x.a x.b x.lo &&
  edge x.r (target - x.r) x.j x.k x.a x.b x.hi

theorem sound {xs : List Line} {R U p : ℕ} {x : Range}
    (hv : Admissible (val tilt) (val limit)) (h : x.check xs R U p) :
    x.r ≤ target ∧ Ceiling (family xs) (val R) 0.999994
      (val p + val pad) (val (target - x.r) + val pad) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hpr,hr,hj,hk,hj',hk',hc⟩,ha⟩,hb⟩,hlo⟩,hhi⟩ := h
  obtain ⟨hp,_,hl⟩ := edge_sound hv hj' hk' hlo
  obtain ⟨_,ht,hh⟩ := edge_sound hv hj' hk' hhi
  have he := target_sum (hpr.le.trans hr)
  have he' := costs hc
  rw [val_add, val_add] at he'
  have hex := val_pos (by decide : 0 < excess)
  exact ⟨hr,ceiling_wide (val_pos hj) (val_pos hk) hex hex pad_pos hp ht (val_lt hpr)
    (he.trans (target_sum hr).symm) (by rw [he]; exact room) (by norm_num) hl hh
    (Source.sound hv ha) (Source.sound hv hb) he'⟩

end Range


/-- The last interval is covered by a single ordinary density estimate. -/
def ranges (xs : List Line) (R U p : ℕ) (b : Block) : List Range → Bool
  | [] => b.check xs && decide (b.top.out.p ≤ p ∧ b.top.out.u + b.top.out.v ≤ R)
  | x :: rs => x.check xs R U p && ranges xs R U x.r b rs

theorem ranges_sound {xs : List Line} {R U p : ℕ} {b : Block} {rs : List Range}
    (hv : Admissible (val tilt) (val limit)) (h : ranges xs R U p b rs) :
    Ceiling (family xs) (val R) 0.999994 (val p + val pad) 0 := by
  induction rs generalizing p with
  | nil =>
    simp only [ranges, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hb,hp,hc⟩ := h
    exact ceiling_of_density (Block.sound hb) (by rw [← val_add]; exact val_mono hc)
      ((val_mono hp).trans (le_add_of_nonneg_right pad_pos.le))
  | cons x rs ih =>
    rw [ranges, Bool.and_eq_true] at h
    obtain ⟨hr,hs⟩ := Range.sound hv h.1
    exact (ih h.2).join hs (by linarith only [target_sum hr,room,pad_pos])

theorem ceiling {xs : List Line} {R U : ℕ} {b : Block} {rs : List Range}
    (hv : Admissible (val tilt) (val limit)) (h : ranges xs R U 49999500000 b rs) :
    Ceiling (family xs) (val R) 0.999994 0.499996 0 := by
  filter_upwards [ranges_sound hv h] with C hh
  intro n G W N hf hk hm x y hs hx
  exact hh G W N hf hk hm x y hs ((by norm_num [val,scale,pad] :
    val 49999500000 + val pad ≤ 0.499996).trans hx)

end RectCheck

end TruthMines.DiagonalRamsey.Cert
