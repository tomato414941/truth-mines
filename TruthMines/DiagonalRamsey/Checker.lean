module

public import TruthMines.DiagonalRamsey.Rates

/-!
# Checking a finite proof of affine Ramsey estimates

Each density claim starts from an interpolation of two global lines, applies
a sequence of increases in row weight, and projects onto one vertex set.
An increase may cite only an earlier density claim. The global lines may
depend on one another via the uniform constant argument in `Closure`.
-/

@[expose] public section

namespace TruthMines.DiagonalRamsey.Cert

/-- Two coefficients of a proposed global estimate. -/
structure Line where
  a : ℕ
  b : ℕ

noncomputable def Line.real (x : Line) := (val x.a, val x.b)

noncomputable def family (xs : List Line) : Set (ℝ × ℝ) :=
  {x | x ∈ xs.map Line.real}

private theorem mem_family {xs : List Line} {x : Line} (h : x ∈ xs) :
    (val x.a, val x.b) ∈ family xs := List.mem_map.mpr ⟨x, h, rfl⟩

private theorem get_mem {α : Type} {xs : List α} {i : ℕ} (h : i < xs.length) (x : α) :
    xs.getD i x ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

/-- The low bit reverses the order of the colours. -/
def ref (xs : List Line) (i : ℕ) : Line :=
  let x := xs.getD (i / 2) ⟨0,0⟩
  if i % 2 = 0 then x else ⟨x.b,x.a⟩

private theorem ref_sound {xs : List Line} {i : ℕ} (h : i / 2 < xs.length) :
    Supported (family xs) (val (ref xs i).a) (val (ref xs i).b) := by
  have ht := supported_of_mem (mem_family (get_mem h ⟨0,0⟩))
  unfold ref
  split
  · exact ht
  · exact ht.swap

private theorem mix_le {θ x y z : ℕ} (ht : θ ≤ scale)
    (h : θ * x + (scale - θ) * y ≤ scale * z) :
    val θ * val x + (1 - val θ) * val y ≤ val z := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub ht] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

/-- Initial support, interpolating two lines from the family. -/
structure Anchor where
  i : ℕ
  j : ℕ
  θ : ℕ
  c : ℕ

def Anchor.check (xs : List Line) (a : ℕ) (s : Anchor) : Bool :=
  let x := ref xs s.i
  let y := ref xs s.j
  decide (s.i / 2 < xs.length ∧ s.j / 2 < xs.length ∧ s.θ ≤ scale ∧
    s.θ * x.a + (scale - s.θ) * y.a ≤ scale * a ∧
    s.θ * x.b + (scale - s.θ) * y.b ≤ scale * s.c)

theorem Anchor.sound {xs : List Line} {a : ℕ} {s : Anchor} (h : s.check xs a) :
    Supported (family xs) (val a) (val s.c) := by
  obtain ⟨hi, hj, ht, ha, hc⟩ := of_decide_eq_true h
  exact (ref_sound hi).mix (ref_sound hj) (val_nn _) (val_le_one ht) (mix_le ht ha) (mix_le ht hc)

/-- Coefficients and density threshold of a previously proved line. -/
structure Claim where
  p : ℕ
  u : ℕ
  v : ℕ

def Claim.Valid (xs : List Line) (x : Claim) : Prop :=
  Density (family xs) (val x.p) (val x.u) (val x.v)

/-- Increase the weight by citing a proved density estimate. -/
structure Jump where
  index : ℕ
  next : Term

def Jump.cut (r : ℕ) := scale - r - 1

def Jump.check (ds : List Claim) (p : ℕ) (t : Term) (j : Jump) : Bool :=
  let x := ds.getD j.index ⟨0,0,0⟩
  let f := j.next
  decide (j.index < ds.length ∧ x.p < scale ∧ t.w < f.w ∧
    scale * t.a + (f.w - t.w) * x.u ≤ scale * f.a ∧
    scale * t.b + (f.w - t.w) * x.v ≤ scale * f.b) &&
  f.check p (cut x.p)

private theorem add_le {x y u w w₀ : ℕ} (hw : w₀ < w)
    (h : scale * x + (w - w₀) * u ≤ scale * y) :
    val x + (val w - val w₀) * val u ≤ val y := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hw.le] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

/-- Invariant propagated along a sequence of increases in weight. -/
structure Stage (xs : List Line) (p c : ℕ) (t : Term) : Prop where
  hw : 0 < val t.w
  base : Supported (family xs) (val t.a) (val c)
  bound : Weighted (family xs) (val p) (val t.w) (val t.a) (val t.b) (val c)

theorem Jump.sound {xs : List Line} {ds : List Claim} {p c : ℕ} {t : Term} {j : Jump}
    (hd : ∀ x ∈ ds, Claim.Valid xs x) (old : Stage xs p c t) (h : j.check ds p t) :
    Stage xs p c j.next := by
  obtain ⟨hi, ht⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hj, hr, hw, ha, hb⟩ := of_decide_eq_true hi
  obtain ⟨hp, _, hQ, hw', hfe⟩ := Term.sound ht
  let x := ds.getD j.index ⟨0,0,0⟩
  have hx : x.Valid xs := hd _ (get_mem hj _)
  have hc : val (cut x.p) < 1 - val x.p := by
    have hu : cut x.p < scale - x.p := Nat.sub_lt (Nat.sub_pos_of_lt hr) one_pos
    have hlt := val_lt hu
    rwa [val_sub hr.le, val_scale] at hlt
  have ha' := add_le hw ha
  have ht' := (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (val_lt hw).le) (val_nn x.u))).trans ha'
  have hs := old.base.mono ht' le_rfl
  exact ⟨hw', hs, old.bound.raise hx hp hw' (val_lt hw) (val_nn _) (val_lt_one hr)
    (val_nn _) hQ hc hs hfe ha' (add_le hw hb)⟩

private theorem project_le {a w u : ℕ} (h : scale * a ≤ (scale + w) * u) :
    val a ≤ (1 + val w) * val u := by
  have hh := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_mul, Nat.cast_add] at hh
  have := scale_pos
  unfold val
  field_simp
  linarith only [hh]

def chain (ds : List Claim) (x : Claim) (c : ℕ) (t : Term) : List Jump → Bool
  | [] => decide (scale * t.a ≤ (scale + t.w) * x.u ∧
            scale * (t.b + c) ≤ (scale + t.w) * x.v)
  | j :: js => j.check ds x.p t && chain ds x c j.next js

theorem chain_sound {xs : List Line} {ds : List Claim} {x : Claim} {c : ℕ} {t : Term}
    {js : List Jump} (hd : ∀ d ∈ ds, Claim.Valid xs d) (old : Stage xs x.p c t)
    (h : chain ds x c t js) : x.Valid xs := by
  induction js generalizing t with
  | nil =>
    obtain ⟨ha, hb⟩ := of_decide_eq_true h
    exact old.bound.project old.hw (val_nn _) (val_nn _) (project_le ha)
      (by rw [← val_add]; exact project_le hb)
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ih (Jump.sound hd old hj) hjs

/-- A proof of one density estimate. -/
structure Row where
  out : Claim
  seed : Anchor
  first : Term
  jumps : List Jump

def Row.check (xs : List Line) (ds : List Claim) (r : Row) : Bool :=
  r.seed.check xs r.first.a && r.first.check r.out.p 0 &&
  chain ds r.out r.seed.c r.first r.jumps

theorem Row.sound {xs : List Line} {ds : List Claim} {r : Row}
    (hd : ∀ d ∈ ds, Claim.Valid xs d) (h : r.check xs ds) : r.out.Valid xs := by
  simp only [Row.check, Bool.and_eq_true] at h
  obtain ⟨⟨hs, ht⟩, hc⟩ := h
  obtain ⟨hp, _, _, hw, hf⟩ := Term.sound ht
  have base := Anchor.sound hs
  have hz : val 0 = 0 := by simp [val]
  rw [hz] at hf
  exact chain_sound hd ⟨hw, base, Weighted.start hp hw (val_nn _) base hf⟩ hc

/-- Rows in reverse dependency order. A reference can only see the tail. -/
def rows (xs : List Line) : List Row → Bool
  | [] => true
  | r :: rs => r.check xs (rs.map Row.out) && rows xs rs

theorem rows_sound {xs : List Line} {rs : List Row} (h : rows xs rs) :
    ∀ x ∈ rs.map Row.out, Claim.Valid xs x := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := Bool.and_eq_true _ _ |>.mp h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Row.sound (ih ht) hr
    · exact ih ht x hx

/-- Local proof block with an explicitly designated conclusion. -/
structure Block where
  top : Row
  deps : List Row

def Block.check (xs : List Line) (b : Block) : Bool := rows xs (b.top :: b.deps)

theorem Block.sound {xs : List Line} {b : Block} (h : b.check xs) : b.top.out.Valid xs :=
  rows_sound h _ List.mem_cons_self

/-- A density bound interpolated with an existing line of the family. -/
structure Blend where
  i : ℕ
  θ : ℕ
  block : Block

def Blend.p (z : Blend) := z.block.top.out.p

def Blend.check (xs : List Line) (x : Line) (z : Blend) : Bool :=
  let d := z.block.top.out
  let y := ref xs z.i
  decide (z.i / 2 < xs.length ∧ 0 < z.θ ∧ z.θ ≤ scale ∧
    z.θ * d.u + (scale - z.θ) * y.a ≤ scale * x.a ∧
    z.θ * d.v + (scale - z.θ) * y.b ≤ scale * x.b) && z.block.check xs

theorem Blend.sound {xs : List Line} {x : Line} {z : Blend} (h : z.check xs x) :
    Density (family xs) (val z.p) (val x.a) (val x.b) := by
  simp only [Blend.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hi, ht, ht', ha, hb⟩, hc⟩ := h
  exact Density.mix (Block.sound hc) (ref_sound hi) (val_pos ht)
    (val_le_one ht') (mix_le ht' ha) (mix_le ht' hb)

/-- With low red density either use a second estimate with the colours
reversed, or certify the cost of a single blue choice. -/
structure Cover where
  red : Blend
  blue : Option Blend

def Cover.check (xs : List Line) (x : Line) (z : Cover) : Bool :=
  z.red.check xs x && match z.blue with
    | none => decide (z.red.p < scale) && plus scale (scale - z.red.p) x.b
    | some t => decide (z.red.p + t.p = scale) && t.check xs ⟨x.b,x.a⟩

theorem Cover.sound {xs : List Line} {x : Line} {z : Cover} (hx : x ∈ xs)
    (h : z.check xs x) : Improves (family xs) (val x.a) (val x.b) := by
  rcases z with ⟨r, _ | t⟩
  · simp only [Cover.check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact (Blend.sound h.1).improves (mem_family hx) (greedy_log h.2.2 h.2.1)
  · simp only [Cover.check, Bool.and_eq_true, decide_eq_true_eq] at h
    have hc : val r.p + val t.p = 1 := by rw [← val_add, h.2.1, val_scale]
    apply (Blend.sound h.1).pair
    rw [show 1 - val r.p = val t.p by linarith]
    exact Blend.sound (xs := xs) (z := t) (x := ⟨x.b,x.a⟩) h.2.2

/-- Separate chunks can be checked independently and concatenated. -/
def covers (xs : List Line) : List Line → List Cover → Bool
  | [], [] => true
  | x :: ys, z :: zs => z.check xs x && covers xs ys zs
  | _, _ => false

def Covered (xs ys : List Line) : Prop :=
  ∀ x ∈ ys, x ∈ xs → Improves (family xs) (val x.a) (val x.b)

theorem covered_of_check {xs ys : List Line} {zs : List Cover} (h : covers xs ys zs) :
    Covered xs ys := by
  induction ys generalizing zs with
  | nil => simp [Covered]
  | cons y ys ih =>
    cases zs with
    | nil => contradiction
    | cons z zs =>
      obtain ⟨hz, ht⟩ := Bool.and_eq_true _ _ |>.mp h
      intro x hx hm
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Cover.sound hm hz
      · exact ih ht x hx hm

theorem Covered.append {xs us vs : List Line} (hu : Covered xs us) (hv : Covered xs vs) :
    Covered xs (us ++ vs) := by
  intro x hx h
  rcases List.mem_append.mp hx with hx | hx
  · exact hu x hx h
  · exact hv x hx h

theorem Covered.close {xs : List Line} (h : Covered xs xs) : ClosedFamily (family xs) := by
  refine ⟨List.finite_toSet _, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨val_nn _, val_nn _⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact h y hy hy

def diagonal (xs : List Line) (n d : ℕ) (b : Block) : Bool :=
  let x := b.top.out
  decide (0 < n ∧ 0 < d ∧ x.p * 2 = scale) &&
    minus d n (x.u + x.v) && b.check xs

theorem finish {xs : List Line} {n d : ℕ} {b : Block} (hc : Covered xs xs)
    (hd : diagonal xs n d b) : EventualUpper ((n : ℝ) / d) := by
  simp only [diagonal, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨⟨⟨hn, hd, he⟩, hg⟩, hb⟩ := hd
  have hp : val b.top.out.p = 1 / 2 := by
    have hh := Nat.cast_inj (R := ℝ) |>.mpr he
    push_cast at hh
    unfold val
    have := scale_pos
    field_simp
    linarith
  have ht := Block.sound hb
  unfold Claim.Valid at ht
  rw [hp] at ht
  exact hc.close.eventual ht (val_nn _) (val_nn _) (by positivity)
    (by rw [← val_add]; exact diagonal_log hg hn hd)

end TruthMines.DiagonalRamsey.Cert
