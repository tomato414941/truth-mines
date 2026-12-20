import TruthMines.RadoBoundedness.CubicRatioColouring

/-!
# Certificates for first-digit colourings

A row gives a normalized coefficient pair and four bits for the colour of
each nonzero residue. The verifier checks the equation within each colour,
allowing zero in every class. Permuting or scaling its coefficients preserves
this check, so one row suffices per projective permutation orbit.
-/

set_option autoImplicit false
namespace TruthMines.RadoBoundedness.AuxiliaryDigitCertificate

/-- A colouring of the nonzero residues for the coefficients `(1,b,c)`. -/
structure Row where
  b : ℕ
  c : ℕ
  digits : ℕ
  deriving Inhabited

private def colour (digits n : ℕ) : Fin 11 :=
  ⟨((digits >>> (4*(n-1)))%16)%11, Nat.mod_lt _ (by decide)⟩

private def block (p digits i : ℕ) : List ℕ :=
  0 :: ((List.range p).filter fun n => n != 0 && (colour digits n).val == i)

private def safeBlock (p b c : ℕ) (D : List ℕ) : Bool :=
  let neg := D.map fun u => (p-u%p)%p
  D.all fun v => D.all fun w => (v==0 && w==0) || !neg.contains ((b*v+c*w)%p)

/-- Checks all eleven zero-padded digit classes for a single row. -/
def safeRow (p : ℕ) (r : Row) : Bool :=
  (List.range 11).all fun i => safeBlock p r.b r.c (block p r.digits i)

/-- A row together with its checked digit classes. -/
structure CheckedRow (p : ℕ) where
  row : Row
  checked : safeRow p row = true

private def Safe {p : ℕ} (a b c : ZMod p) : Prop :=
  ∃ f : ZMod p → Fin 11, ∀ i x y z,
    (x=0 ∨ f x=i) → (y=0 ∨ f y=i) → (z=0 ∨ f z=i) →
    (x≠0 ∨ y≠0 ∨ z≠0) → a*x+b*y+c*z ≠ 0

private theorem safe_of_row {p : ℕ} [NeZero p] {r : Row} (h : safeRow p r=true) :
    Safe (1 : ZMod p) r.b r.c := by
  let f (x : ZMod p) := colour r.digits x.val
  refine ⟨f,?_⟩
  intro i x y z hx hy hz hn h₀
  have mem {t : ZMod p} (ht : t=0 ∨ f t=i) : t.val ∈ block p r.digits i.val := by
    by_cases e : t=0
    · simp [e,block]
    · have H := congrArg Fin.val (ht.resolve_left e)
      have hval : t.val ≠ 0 := by simpa using e
      simp [block,hval,f] at H ⊢
      exact ⟨t.val_lt,H⟩
  simp only [safeRow,List.all_eq_true,List.mem_range] at h
  have h' := h i.val i.isLt
  simp only [safeBlock,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
    Bool.not_eq_true'] at h'
  rcases h' y.val (mem hy) z.val (mem hz) with ⟨hy0,hz0⟩ | missing
  · have Y : y=0 := by simpa using hy0
    have Z : z=0 := by simpa using hz0
    simp [Y,Z] at h₀
    simp [h₀,Y,Z] at hn
  · apply Bool.noConfusion ((List.contains_iff_mem.mpr ?_).symm.trans missing)
    apply List.mem_map.mpr
    refine ⟨x.val,mem hx,?_⟩
    have E : -x = ↑(r.b*y.val+r.c*z.val) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      linear_combination -h₀
    simpa only [ZMod.neg_val',ZMod.val_natCast,Nat.mod_eq_of_lt x.val_lt] using congrArg ZMod.val E

private theorem swapFirst {p : ℕ} {a b c : ZMod p} (h : Safe a b c) : Safe b a c := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i y x z hy hx hz (by tauto) ?_⟩
  linear_combination e

private theorem swapLast {p : ℕ} {a b c : ZMod p} (h : Safe a b c) : Safe a c b := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i x z y hx hz hy (by tauto) ?_⟩
  linear_combination e

private theorem unscale {p : ℕ} {a b c k : ZMod p} (h : Safe (k*a) (k*b) (k*c)) :
    Safe a b c := by
  obtain ⟨f,h⟩ := h
  refine ⟨f,fun i x y z hx hy hz hn e => h i x y z hx hy hz hn ?_⟩
  linear_combination k*e

private def matchesOrder (p b c u v w : ℕ) : Bool :=
  (u*b)%p == v%p && (u*c)%p == w%p

private def matchesRow (p b c : ℕ) (r : Row) : Bool :=
  matchesOrder p b c 1 r.b r.c || matchesOrder p b c 1 r.c r.b ||
  matchesOrder p b c r.b 1 r.c || matchesOrder p b c r.b r.c 1 ||
  matchesOrder p b c r.c 1 r.b || matchesOrder p b c r.c r.b 1

private theorem from_order {p b c u v w : ℕ} [NeZero p] (h : matchesOrder p b c u v w=true)
    (H : Safe (u : ZMod p) v w) : Safe (1 : ZMod p) b c := by
  simp only [matchesOrder,Bool.and_eq_true,beq_iff_eq] at h
  have eqn {i j : ℕ} (e : i%p=j%p) : (i : ZMod p)=j :=
    ZMod.val_injective p (by simpa only [ZMod.val_natCast] using e)
  have e := eqn h.1
  have e' := eqn h.2
  push_cast at e e'
  apply unscale (k := (u : ZMod p))
  simpa only [mul_one,e,e'] using H

private theorem from_row {p b c : ℕ} [NeZero p] {r : Row} (check : safeRow p r=true)
    (m : matchesRow p b c r=true) : Safe (1 : ZMod p) b c := by
  have H := safe_of_row check
  simp only [matchesRow,Bool.or_eq_true] at m
  rcases m with (((((m|m)|m)|m)|m)|m)
  · exact from_order m (by simpa using H)
  · exact from_order m (by simpa using swapLast H)
  · exact from_order m (by simpa using swapFirst H)
  · exact from_order m (by simpa using swapLast (swapFirst H))
  · exact from_order m (by simpa using swapFirst (swapLast H))
  · exact from_order m (by simpa using swapFirst (swapLast (swapFirst H)))

private def select {p : ℕ} (rows : Array (CheckedRow p)) (h : 0<rows.size) (hints : Array ℕ) (b c : ℕ) : Fin rows.size :=
  ⟨(((hints[b]?.getD 0) >>> (11*c))%2048)%rows.size,Nat.mod_lt _ h⟩

/-- Checks the projective orbit hint for each third coefficient, with the
second coefficient fixed. -/
def coversAt (p : ℕ) (rows : Array (CheckedRow p)) (h : 0<rows.size) (hints : Array ℕ) (b : ℕ) : Bool :=
  (List.range p).all fun c =>
    (b*c*(1+b)*(1+c)*(b+c)*(1+b+c))%p == 0 ||
      matchesRow p b c rows[select rows h hints b c].row

/-- Each normalized pair is degenerate or belongs to a checked orbit. -/
def covers (p : ℕ) (rows : Array (CheckedRow p)) (h : 0<rows.size) (hints : Array ℕ) : Bool :=
  (List.range p).all (coversAt p rows h hints)

/-- Separate kernel checks at each second coefficient certify the full table. -/
theorem covers_of_each {p : ℕ} {rows : Array (CheckedRow p)} {h : 0<rows.size} {hints : Array ℕ}
    (H : ∀ b : Fin p, coversAt p rows h hints b.val=true) : covers p rows h hints=true := by
  apply List.all_eq_true.mpr
  intro b hb
  exact H ⟨b,List.mem_range.mp hb⟩

/-- Kernel-checked rows and projective coverage prove the auxiliary prime criterion. -/
theorem avoids_of_tables {p : ℕ} (hp : p.Prime) (rows : Array (CheckedRow p)) (nr : 0<rows.size)
    (hints : Array ℕ)
    (cover : covers p rows nr hints=true) {a b c : ℤ}
    (good : ¬(p : ℤ) ∣ a*b*c*(a+b)*(a+c)*(b+c)*(a+b+c)) : AvoidsThree a b c 11 := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b/A
  let C : ZMod p := c/A
  have prod : A*(b : ZMod p)*c*(A+b)*(A+c)*(b+c)*(A+b+c) ≠ 0 := by
    intro H
    apply good
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact H
  have ha : A ≠ 0 := by intro H; simp [H] at prod
  have hb : B*A=b := div_mul_cancel₀ _ ha
  have hc : C*A=c := div_mul_cancel₀ _ ha
  have h : (B.val*C.val*(1+B.val)*(1+C.val)*(B.val+C.val)*(1+B.val+C.val)) % p ≠ 0 := by
    intro h₀
    apply prod
    rw [←hb,←hc]
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h₀)
    push_cast at e
    simp only [ZMod.natCast_zmod_val] at e
    linear_combination A^7*e
  simp only [covers,coversAt,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq] at cover
  have m := (cover B.val B.val_lt C.val C.val_lt).resolve_left h
  obtain ⟨f,H⟩ := from_row (rows[select rows nr hints B.val C.val].checked) m
  apply avoidsThree_of_first_digit hp f
  intro i x y z hx hy hz hn eqn
  apply H i x y z hx hy hz hn
  simp only [ZMod.natCast_zmod_val,one_mul]
  apply (mul_eq_zero.mp (show (x+B*y+C*z)*A=0 from ?_)).resolve_right ha
  change A*x+(b : ZMod p)*y+(c : ZMod p)*z=0 at eqn
  rw [←hb,←hc] at eqn
  linear_combination eqn

/-- A multiplicative tile covering the nonzero residues modulo `p` in at most eleven colours. -/
structure Tile where
  digits : List ℕ
  scales : List ℕ
  deriving Inhabited

/-- A certificate for one projective orbit `(1, b, c)`: either a tile index or an explicit colouring row. -/
inductive OrbitCert where
  | tile (b c idx : ℕ)
  | row (b c digits : ℕ)
  deriving Inhabited

def OrbitCert.b : OrbitCert → ℕ
  | .tile b _ _ => b
  | .row b _ _ => b

def OrbitCert.c : OrbitCert → ℕ
  | .tile _ c _ => c
  | .row _ c _ => c

private def negMaskOf (p : ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => negMaskOf p us ||| (1 <<< ((p - u % p) % p))

private theorem testBit_negMaskOf {p : ℕ} {ds : List ℕ} {u : ℕ} (hu : u ∈ ds) :
    (negMaskOf p ds).testBit ((p - u % p) % p) = true := by
  induction ds with
  | nil => simp at hu
  | cons a ds ih =>
    simp only [negMaskOf, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hu with rfl | hmem
    · right
      rw [Nat.testBit_shiftLeft]
      simp
    · left; exact ih hmem

/-- Checks that a tile uses at most eleven nonzero scales and covers all nonzero residues modulo `p`. -/
def tileCovers (p : ℕ) (T : Tile) : Bool :=
  T.scales.length ≤ 11 &&
  T.scales.all (fun s => s % p != 0) &&
  T.digits.all (fun u => u % p != 0) &&
  let cov := T.scales.flatMap fun s => T.digits.map fun u => (s * u) % p
  (List.range (p - 1)).all fun r => cov.contains (r + 1)

private def safeBlockMask (p b c : ℕ) (D : List ℕ) (nmask : ℕ) : Bool :=
  D.all fun v => D.all fun w => (v == 0 && w == 0) || !nmask.testBit ((b * v + c * w) % p)

private theorem safe_of_tile {p b c : ℕ} (hp : p.Prime) {T : Tile}
    (hcov : tileCovers p T = true)
    (hsafe : safeBlockMask p b c (0 :: T.digits) (negMaskOf p (0 :: T.digits)) = true) :
    Safe (1 : ZMod p) b c := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  simp only [tileCovers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, bne_iff_ne] at hcov
  obtain ⟨⟨⟨hlen, hsnz⟩, hdnz⟩, hcover⟩ := hcov
  have hfind : ∀ x : ZMod p, x ≠ 0 →
      ∃ i : Fin 11, ∃ u ∈ T.digits, x = (T.scales.getD i.val 1 : ZMod p) * u := by
    intro x hx
    have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun hv => hx ((ZMod.val_eq_zero x).mp hv))
    have hlt : x.val - 1 < p - 1 := by have := x.val_lt; omega
    have hmem := List.contains_iff_mem.mp (hcover (x.val - 1) hlt)
    rw [Nat.sub_add_cancel hpos] at hmem
    obtain ⟨s, hs, hu⟩ := List.mem_flatMap.mp hmem
    obtain ⟨u, hu', heq⟩ := List.mem_map.mp hu
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    refine ⟨⟨j, by omega⟩, u, hu', ?_⟩
    have hget : T.scales.getD j 1 = T.scales[j] := by simp [List.getD, hj]
    rw [hget]
    have hcast := congrArg (Nat.cast : ℕ → ZMod p) heq
    simp only [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val] at hcast
    exact hcast.symm
  have hsc_nz : ∀ i : Fin 11, (T.scales.getD i.val 1 : ZMod p) ≠ 0 := by
    intro i h0
    by_cases hi : i.val < T.scales.length
    · have hget : T.scales.getD i.val 1 = T.scales[i.val] := by simp [List.getD, hi]
      rw [hget] at h0
      exact hsnz _ (List.getElem_mem hi)
        (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp h0))
    · have hget : T.scales.getD i.val 1 = 1 := by simp [List.getD, hi]
      rw [hget, Nat.cast_one] at h0
      exact one_ne_zero h0
  let f (x : ZMod p) : Fin 11 := if h : x = 0 then 0 else (hfind x h).choose
  have hmem (i : Fin 11) (x : ZMod p) (hx : x = 0 ∨ f x = i) :
      ∃ u ∈ 0 :: T.digits, x = (T.scales.getD i.val 1 : ZMod p) * u := by
    by_cases h0 : x = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    · have hi := hx.resolve_left h0
      have hspec := (hfind x h0).choose_spec
      have heq : (hfind x h0).choose = i := by simpa [f, h0] using hi
      rw [heq] at hspec
      obtain ⟨u, hu, hxu⟩ := hspec
      exact ⟨u, List.mem_cons_of_mem _ hu, hxu⟩
  simp only [safeBlockMask, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hsafe
  refine ⟨f, fun i x y z hx hy hz hn eqn => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hmem i x hx
  obtain ⟨v, hv, rfl⟩ := hmem i y hy
  obtain ⟨w, hw, rfl⟩ := hmem i z hz
  have hsum : (u : ZMod p) + (b : ZMod p) * v + (c : ZMod p) * w = 0 := by
    have H : (T.scales.getD i.val 1 : ZMod p) * ((u : ZMod p) + b * v + c * w) = 0 := by
      linear_combination eqn
    exact (mul_eq_zero.mp H).resolve_left (hsc_nz i)
  rcases hsafe v hv w hw with ⟨rfl, rfl⟩ | hbit
  · simp only [Nat.cast_zero, mul_zero, add_zero] at hsum
    rcases List.mem_cons.mp hu with rfl | hu'
    · simp at hn
    · exact hdnz u hu' (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff u p).mp hsum))
  · have H : -(u : ZMod p) = ↑(b * v + c * w) := by
      push_cast
      linear_combination -hsum
    have hval : (p - u % p) % p = (b * v + c * w) % p := by
      simpa only [ZMod.neg_val', ZMod.val_natCast] using congrArg ZMod.val H
    have htrue := testBit_negMaskOf (p := p) hu
    rw [hval] at htrue
    exact Bool.noConfusion (htrue.symm.trans hbit)

private def colourList (digits : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, r => (r, (digits % 16) % 11) :: colourList (digits >>> 4) k (r + 1)

private theorem mem_colourList (digits k r n : ℕ) (hn1 : r ≤ n) (hn2 : n < r + k) :
    (n, ((digits >>> (4 * (n - r))) % 16) % 11) ∈ colourList digits k r := by
  induction k generalizing digits r with
  | zero => omega
  | succ k ih =>
    unfold colourList
    by_cases h : n = r
    · subst h; simp
    · right
      have := ih (digits >>> 4) (r + 1) (by omega) (by omega)
      have hsh : (digits >>> 4) >>> (4 * (n - (r + 1))) = digits >>> (4 * (n - r)) := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; omega
      rwa [hsh] at this

private def fastSafeRow (p b c digits : ℕ) : Bool :=
  let cs := colourList digits (p - 1) 1
  (List.range 11).all fun i =>
    let D := 0 :: (cs.filter fun x => x.2 == i).map Prod.fst
    safeBlockMask p b c D (negMaskOf p D)

private theorem safe_of_fastSafeRow {p b c digits : ℕ} [NeZero p]
    (h : fastSafeRow p b c digits = true) : Safe (1 : ZMod p) b c := by
  let f (x : ZMod p) := colour digits x.val
  refine ⟨f, fun i x y z hx hy hz hn h₀ => ?_⟩
  let cs := colourList digits (p - 1) 1
  let D := 0 :: (cs.filter fun x => x.2 == i.val).map Prod.fst
  have mem {t : ZMod p} (ht : t = 0 ∨ f t = i) : t.val ∈ D := by
    by_cases e : t = 0
    · simp [e, D]
    · right
      have hval : t.val ≠ 0 := by simpa using e
      have hlt : t.val < 1 + (p - 1) := by have := t.val_lt; omega
      have hcol : ((digits >>> (4 * (t.val - 1))) % 16) % 11 = i.val := by
        simpa [f, colour] using congrArg Fin.val (ht.resolve_left e)
      refine List.mem_map.mpr ⟨(t.val, i.val), ?_, rfl⟩
      refine List.mem_filter.mpr ⟨?_, by simp⟩
      rw [← hcol]
      exact mem_colourList digits (p - 1) 1 t.val (by omega) hlt
  simp only [fastSafeRow, List.all_eq_true, List.mem_range] at h
  have hi := h i.val i.isLt
  simp only [safeBlockMask, List.all_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true'] at hi
  rcases hi y.val (mem hy) z.val (mem hz) with ⟨hy0, hz0⟩ | hbit
  · have Y : y = 0 := by simpa using hy0
    have Z : z = 0 := by simpa using hz0
    simp [Y, Z] at h₀
    simp [h₀, Y, Z] at hn
  · have E : -x = ↑(b * y.val + c * z.val) := by
      push_cast
      simp only [ZMod.natCast_zmod_val]
      linear_combination -h₀
    have hval : (p - x.val % p) % p = (b * y.val + c * z.val) % p := by
      simpa only [ZMod.neg_val', ZMod.val_natCast, Nat.mod_eq_of_lt x.val_lt] using congrArg ZMod.val E
    have htrue := testBit_negMaskOf (p := p) (mem hx)
    rw [hval] at htrue
    exact Bool.noConfusion (htrue.symm.trans hbit)

/-- Checks a batch `[lo, hi)` of orbit-certificate chunks against precomputed tile masks. -/
def checkCertChunks (p : ℕ) (tiles : Array Tile) (chunks : Array (Array OrbitCert)) (lo hi : ℕ) : Bool :=
  let tdata := tiles.map fun T => (0 :: T.digits, negMaskOf p (0 :: T.digits))
  (List.range (hi - lo)).all fun j =>
    match chunks[lo + j]? with
    | none => true
    | some chunk =>
      chunk.toList.all fun cert =>
        match cert with
        | .tile b c idx =>
          match tdata[idx]? with
          | none => false
          | some (D, nmask) => safeBlockMask p b c D nmask
        | .row b c digits => fastSafeRow p b c digits

/-- Combines two adjacent verified batches of orbit-certificate chunks. -/
theorem checkCertChunks_append {p : ℕ} {tiles : Array Tile} {chunks : Array (Array OrbitCert)}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : checkCertChunks p tiles chunks a b = true)
    (h2 : checkCertChunks p tiles chunks b c = true) :
    checkCertChunks p tiles chunks a c = true := by
  simp only [checkCertChunks, List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro j hj
  by_cases hlt : a + j < b
  · exact h1 j (by omega)
  · have h := h2 (a + j - b) (by omega)
    rwa [show b + (a + j - b) = a + j by omega] at h

private theorem safe_of_checkCertChunks {p : ℕ} (hp : p.Prime)
    {tiles : Array Tile} {chunks : Array (Array OrbitCert)} {ci oi : ℕ}
    (htiles : tiles.toList.all (tileCovers p) = true)
    (hall : checkCertChunks p tiles chunks 0 chunks.size = true)
    (hci : ci < chunks.size) (hoi : oi < chunks[ci].size) :
    Safe (1 : ZMod p) chunks[ci][oi].b chunks[ci][oi].c := by
  let : NeZero p := ⟨hp.ne_zero⟩
  simp only [checkCertChunks, List.all_eq_true, List.mem_range] at hall
  have h1 := hall ci (by omega)
  simp only [Nat.zero_add, getElem?_pos chunks ci hci] at h1
  have h2 := List.all_eq_true.mp h1 chunks[ci][oi] (Array.getElem_mem_toList hoi)
  cases hc : chunks[ci][oi] with
  | tile b c tidx =>
    rw [hc] at h2
    dsimp only at h2
    simp only [OrbitCert.b, OrbitCert.c]
    by_cases ht : tidx < tiles.size
    · have ht' : tidx < (tiles.map fun T => (0 :: T.digits, negMaskOf p (0 :: T.digits))).size := by
        simpa using ht
      rw [getElem?_pos _ tidx ht'] at h2
      simp only [Array.getElem_map] at h2
      have htcov := List.all_eq_true.mp htiles tiles[tidx] (Array.getElem_mem_toList ht)
      exact safe_of_tile hp htcov h2
    · have ht' : ¬ tidx < (tiles.map fun T => (0 :: T.digits, negMaskOf p (0 :: T.digits))).size := by
        simpa using ht
      rw [getElem?_neg _ tidx ht'] at h2
      exact Bool.noConfusion h2
  | row b c digits =>
    rw [hc] at h2
    simp only [OrbitCert.b, OrbitCert.c]
    exact safe_of_fastSafeRow h2

private def matchesPair (p b c u v : ℕ) : Bool :=
  matchesOrder p b c 1 u v || matchesOrder p b c 1 v u ||
  matchesOrder p b c u 1 v || matchesOrder p b c u v 1 ||
  matchesOrder p b c v 1 u || matchesOrder p b c v u 1

private theorem from_pair {p b c u v : ℕ} [NeZero p] (H : Safe (1 : ZMod p) u v)
    (m : matchesPair p b c u v = true) : Safe (1 : ZMod p) b c := by
  simp only [matchesPair, Bool.or_eq_true] at m
  rcases m with (((((m | m) | m) | m) | m) | m)
  · exact from_order m (by simpa using H)
  · exact from_order m (by simpa using swapLast H)
  · exact from_order m (by simpa using swapFirst H)
  · exact from_order m (by simpa using swapLast (swapFirst H))
  · exact from_order m (by simpa using swapFirst (swapLast H))
  · exact from_order m (by simpa using swapFirst (swapLast (swapFirst H)))

private def coversRow (p : ℕ) (chunks : Array (Array OrbitCert)) (b : ℕ) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, c, row =>
    let ok :=
      (b * c * (1 + b) * (1 + c) * (b + c) * (1 + b + c)) % p == 0 ||
        let idx := row % 2048
        match chunks[idx / 64]? with
        | none => false
        | some chunk =>
          match chunk[idx % 64]? with
          | none => false
          | some cert => matchesPair p b c cert.b cert.c
    ok && coversRow p chunks b k (c + 1) (row >>> 11)

private theorem safe_of_coversRow {p : ℕ} [NeZero p] {chunks : Array (Array OrbitCert)}
    (hsafe : ∀ ci (hci : ci < chunks.size) oi (hoi : oi < chunks[ci].size),
      Safe (1 : ZMod p) chunks[ci][oi].b chunks[ci][oi].c)
    {b k c0 row c : ℕ}
    (hcov : coversRow p chunks b k c0 row = true)
    (hc1 : c0 ≤ c) (hc2 : c < c0 + k)
    (hgood : (b * c * (1 + b) * (1 + c) * (b + c) * (1 + b + c)) % p ≠ 0) :
    Safe (1 : ZMod p) b c := by
  induction k generalizing c0 row with
  | zero => omega
  | succ k ih =>
    unfold coversRow at hcov
    simp only [Bool.and_eq_true] at hcov
    by_cases h : c = c0
    · subst h
      have h1 := hcov.1
      simp only [Bool.or_eq_true, beq_iff_eq] at h1
      have h2 := h1.resolve_left hgood
      by_cases hci : (row % 2048) / 64 < chunks.size
      · rw [getElem?_pos chunks _ hci] at h2
        dsimp only at h2
        by_cases hoi : (row % 2048) % 64 < chunks[(row % 2048) / 64].size
        · rw [getElem?_pos chunks[(row % 2048) / 64] _ hoi] at h2
          exact from_pair (hsafe _ hci _ hoi) h2
        · rw [getElem?_neg chunks[(row % 2048) / 64] _ hoi] at h2
          exact Bool.noConfusion h2
      · rw [getElem?_neg chunks _ hci] at h2
        exact Bool.noConfusion h2
    · exact ih hcov.2 (by omega) (by omega)

/-- Checks projective orbit coverage for all ordered pairs `(b, c)` with `lo ≤ b < hi` and `b ≤ c < p`. -/
def coversPairsRange (p : ℕ) (chunks : Array (Array OrbitCert)) (hints : Array ℕ) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun j =>
    let b := lo + j
    coversRow p chunks b (p - b) b (hints[b]?.getD 0)

/-- Combines two adjacent verified ranges of projective orbit coverage. -/
theorem coversPairsRange_append {p : ℕ} {chunks : Array (Array OrbitCert)} {hints : Array ℕ}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : coversPairsRange p chunks hints a b = true)
    (h2 : coversPairsRange p chunks hints b c = true) :
    coversPairsRange p chunks hints a c = true := by
  simp only [coversPairsRange, List.all_eq_true, List.mem_range] at h1 h2 ⊢
  intro j hj
  by_cases hlt : a + j < b
  · exact h1 j (by omega)
  · have h := h2 (a + j - b) (by omega)
    rwa [show b + (a + j - b) = a + j by omega] at h

/-- Hybrid tile and first-digit colouring certificates prove the auxiliary prime criterion. -/
theorem avoids_of_hybrid {p : ℕ} (hp : p.Prime)
    (tiles : Array Tile) (chunks : Array (Array OrbitCert)) (hints : Array ℕ)
    (htiles : tiles.toList.all (tileCovers p) = true)
    (hcerts : checkCertChunks p tiles chunks 0 chunks.size = true)
    (hcov : coversPairsRange p chunks hints 0 p = true) {a b c : ℤ}
    (good : ¬ (p : ℤ) ∣ a * b * c * (a + b) * (a + c) * (b + c) * (a + b + c)) :
    AvoidsThree a b c 11 := by
  let : Fact p.Prime := ⟨hp⟩
  let A : ZMod p := a
  let B : ZMod p := b / A
  let C : ZMod p := c / A
  have prod : A * (b : ZMod p) * c * (A + b) * (A + c) * (b + c) * (A + b + c) ≠ 0 := by
    intro H
    apply good
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    exact H
  have ha : A ≠ 0 := by intro H; simp [H] at prod
  have hb : B * A = b := div_mul_cancel₀ _ ha
  have hc : C * A = c := div_mul_cancel₀ _ ha
  have hsafe : ∀ ci (hci : ci < chunks.size) oi (hoi : oi < chunks[ci].size),
      Safe (1 : ZMod p) chunks[ci][oi].b chunks[ci][oi].c :=
    fun _ hci _ hoi => safe_of_checkCertChunks hp htiles hcerts hci hoi
  have hsafePair : ∀ X Y : ZMod p,
      (X.val * Y.val * (1 + X.val) * (1 + Y.val) * (X.val + Y.val) * (1 + X.val + Y.val)) % p ≠ 0 →
      X.val ≤ Y.val → Safe (1 : ZMod p) X.val Y.val := by
    intro X Y hne hle
    simp only [coversPairsRange, List.all_eq_true, List.mem_range] at hcov
    have hrow := hcov X.val (by have := X.val_lt; omega)
    simp only [Nat.zero_add] at hrow
    exact safe_of_coversRow hsafe hrow hle (by have := Y.val_lt; omega) hne
  have hBC : (B.val * C.val * (1 + B.val) * (1 + C.val) * (B.val + C.val) * (1 + B.val + C.val)) % p ≠ 0 := by
    intro h₀
    apply prod
    rw [← hb, ← hc]
    have e := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero h₀)
    push_cast at e
    simp only [ZMod.natCast_zmod_val] at e
    linear_combination A ^ 7 * e
  have hSafeBC : Safe (1 : ZMod p) B.val C.val := by
    by_cases hle : B.val ≤ C.val
    · exact hsafePair B C hBC hle
    · have hCB : (C.val * B.val * (1 + C.val) * (1 + B.val) * (C.val + B.val) * (1 + C.val + B.val)) % p ≠ 0 := by
        intro h0; apply hBC
        have : B.val * C.val * (1 + B.val) * (1 + C.val) * (B.val + C.val) * (1 + B.val + C.val) =
            C.val * B.val * (1 + C.val) * (1 + B.val) * (C.val + B.val) * (1 + C.val + B.val) := by ring
        rwa [this]
      exact swapLast (hsafePair C B hCB (by omega))
  obtain ⟨f, H⟩ := hSafeBC
  apply avoidsThree_of_first_digit hp f
  intro i x y z hx hy hz hn eqn
  apply H i x y z hx hy hz hn
  simp only [ZMod.natCast_zmod_val, one_mul]
  apply (mul_eq_zero.mp (show (x + B * y + C * z) * A = 0 from ?_)).resolve_right ha
  change A * x + (b : ZMod p) * y + (c : ZMod p) * z = 0 at eqn
  rw [← hb, ← hc] at eqn
  linear_combination eqn

end TruthMines.RadoBoundedness.AuxiliaryDigitCertificate
