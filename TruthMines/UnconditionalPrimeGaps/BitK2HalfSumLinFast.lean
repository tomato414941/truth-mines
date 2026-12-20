import TruthMines.UnconditionalPrimeGaps.BitK2PrepackInputs

set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Pure-`Init` Fast `O(N)` Linear Chebyshev Multiply & 1-Shot Half-Sum Equivalences -/

def IsNormBS : BSInt → Prop
  | .pos _ => True
  | .neg 0 => False
  | .neg (_ + 1) => True

private theorem bsConsStrict_eq0 {α : Type} (x : α) (xs : List α) :
    bsConsStrict x xs = x :: xs := by
  cases xs <;> rfl

private theorem bsRevPlain_eq0 {α : Type} (xs acc : List α) :
    bsRevPlain xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
      change bsRevPlain tl (x :: acc) = (x :: tl).reverse ++ acc
      rw [ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl

private theorem toIntBS_pos0 (n : Nat) : toIntBS (.pos n) = (n : Int) := rfl

private theorem toIntBS_neg0 (n : Nat) : toIntBS (.neg n) = -(n : Int) := by
  cases n <;> rfl

private theorem toIntBS_bsNormNeg0 (n : Nat) : toIntBS (bsNormNeg n) = -(n : Int) := by
  cases n with
  | zero => rfl
  | succ k => exact toIntBS_neg0 (k + 1)

private theorem toIntBS_bsMkNeg0 (n : Nat) : toIntBS (bsMkNeg n) = -(n : Int) := by
  cases n with
  | zero => rfl
  | succ k => exact toIntBS_neg0 (k + 1)

private theorem isNormBS_bsNorm (x : BSInt) : IsNormBS (bsNorm x) := by
  cases x with
  | pos _ => trivial
  | neg n => cases n <;> trivial

private theorem toIntBS_bsNorm0 (x : BSInt) : toIntBS (bsNorm x) = toIntBS x := by
  cases x with
  | pos _ => rfl
  | neg n => cases n <;> rfl

private theorem eq_of_isNormBS_toIntBS {x y : BSInt} (hx : IsNormBS x) (hy : IsNormBS y)
    (h : toIntBS x = toIntBS y) : x = y := by
  cases x with
  | pos a =>
      cases y with
      | pos b => rw [toIntBS_pos0, toIntBS_pos0] at h; congr 1; omega
      | neg b =>
          cases b with
          | zero => contradiction
          | succ b' => rw [toIntBS_pos0, toIntBS_neg0] at h; omega
  | neg a =>
      cases a with
      | zero => contradiction
      | succ a' =>
          cases y with
          | pos b => rw [toIntBS_neg0, toIntBS_pos0] at h; omega
          | neg b =>
              cases b with
              | zero => contradiction
              | succ b' => rw [toIntBS_neg0, toIntBS_neg0] at h; congr 1; omega

private theorem bsIsZero_iff_toIntBS (x : BSInt) : bsIsZero x = true ↔ toIntBS x = 0 := by
  cases x with
  | pos n => dsimp [bsIsZero]; rw [toIntBS_pos0, Nat.beq_eq]; omega
  | neg n => dsimp [bsIsZero]; rw [toIntBS_neg0, Nat.beq_eq]; omega

private theorem toIntBS_bsAdd0 (x y : BSInt) : toIntBS (bsAdd x y) = toIntBS x + toIntBS y := by
  cases x with
  | pos a =>
      cases y with
      | pos b => rfl
      | neg b =>
          rw [toIntBS_neg0]
          by_cases h : b ≤ a
          · have hb : Nat.ble b a = true := Nat.ble_eq.mpr h
            change toIntBS (if Nat.ble b a then .pos (a - b) else .neg (b - a)) = (a : Int) + -(b : Int)
            rw [hb]; simp only [↓reduceIte, toIntBS_pos0]; omega
          · have hb : Nat.ble b a = false := Bool.eq_false_iff.mpr (fun hc => h (Nat.ble_eq.mp hc))
            change toIntBS (if Nat.ble b a then .pos (a - b) else .neg (b - a)) = (a : Int) + -(b : Int)
            rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, toIntBS_neg0]; omega
  | neg a =>
      cases y with
      | pos b =>
          rw [toIntBS_neg0]
          by_cases h : a ≤ b
          · have hb : Nat.ble a b = true := Nat.ble_eq.mpr h
            change toIntBS (if Nat.ble a b then .pos (b - a) else .neg (a - b)) = -(a : Int) + (b : Int)
            rw [hb]; simp only [↓reduceIte, toIntBS_pos0]; omega
          · have hb : Nat.ble a b = false := Bool.eq_false_iff.mpr (fun hc => h (Nat.ble_eq.mp hc))
            change toIntBS (if Nat.ble a b then .pos (b - a) else .neg (a - b)) = -(a : Int) + (b : Int)
            rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte, toIntBS_neg0]; omega
      | neg b =>
          dsimp [bsAdd]; rw [toIntBS_bsNormNeg0, toIntBS_neg0, toIntBS_neg0]; omega

private theorem toIntBS_bsMul0 (x y : BSInt) : toIntBS (bsMul x y) = toIntBS x * toIntBS y := by
  cases x with
  | pos a =>
      cases y with
      | pos b => change ((a * b : Nat) : Int) = (a : Int) * (b : Int); simp [Int.natCast_mul]
      | neg b =>
          change toIntBS (bsNormNeg (a * b)) = (a : Int) * toIntBS (.neg b)
          rw [toIntBS_bsNormNeg0, toIntBS_neg0]; simp [Int.natCast_mul, Int.mul_neg]
  | neg a =>
      cases y with
      | pos b =>
          change toIntBS (bsNormNeg (a * b)) = toIntBS (.neg a) * (b : Int)
          rw [toIntBS_bsNormNeg0, toIntBS_neg0]; simp [Int.natCast_mul, Int.neg_mul]
      | neg b =>
          change ((a * b : Nat) : Int) = toIntBS (.neg a) * toIntBS (.neg b)
          rw [toIntBS_neg0, toIntBS_neg0]; simp [Int.natCast_mul, Int.neg_mul_neg]

private theorem bsNormList_eq_map0 (xs : List BSInt) : bsNormList xs = xs.map bsNorm := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      have h1 : bsNormList (x :: tl) = bsNorm x :: bsNormList tl := by
        cases x with
        | pos _ => exact bsConsStrict_eq0 _ _
        | neg n => cases n <;> exact bsConsStrict_eq0 _ _
      rw [h1, ih]; rfl

private theorem list_eq_of_isNorm_getD :
    ∀ {xs ys : List BSInt},
      (∀ x ∈ xs, IsNormBS x) → (∀ y ∈ ys, IsNormBS y) →
      xs.length = ys.length →
      (∀ i : Nat, toIntBS (xs.getD i (BSInt.pos 0)) = toIntBS (ys.getD i (BSInt.pos 0))) →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | x :: xs, y :: ys, hxs, hys, hlen, hget => by
      have hx := hxs x List.mem_cons_self
      have hy := hys y List.mem_cons_self
      have h0 := eq_of_isNormBS_toIntBS hx hy (hget 0)
      have htl := list_eq_of_isNorm_getD
        (fun a ha => hxs a (List.mem_cons_of_mem x ha))
        (fun b hb => hys b (List.mem_cons_of_mem y hb))
        (Nat.succ.inj hlen)
        (fun i => hget (i + 1))
      rw [h0, htl]

/-! ### Section 2: `O(N)` 1-Pass Linear Chebyshev Multiply (`bsChebMulLin2Fast_eq`) -/

def bsChebMulLinTail (twoA0 a1 : BSInt) (prev : BSInt) (curRest : List BSInt) (acc : List BSInt) : List BSInt :=
  @List.rec BSInt (fun _ => BSInt → List BSInt → List BSInt)
    (fun prv ac => bsRevPlain (bsNorm (bsMul a1 prv) :: ac) [])
    (fun cur tl ih prv ac =>
      let nxt : BSInt := match tl with | [] => .pos 0 | nx :: _ => nx
      let v := bsNorm (bsAdd (bsMul twoA0 cur) (bsAdd (bsMul a1 prv) (bsMul a1 nxt)))
      ih cur (bsConsStrict v ac))
    curRest prev acc

def bsChebMulLin2Fast (a0 a1 : BSInt) (bs : List BSInt) : List BSInt :=
  match bs with
  | [] => []
  | [b0] =>
      match bsIsZero b0 with
      | true => []
      | false => bsTrimZeros (bsVecScale (bsMul (.pos 2) b0) [a0, a1])
  | _ =>
      let bs' := bsTrimZeros bs
      match bs' with
      | [] => []
      | b0 :: rest =>
          match bsIsZero a1 with
          | true =>
              match bsIsZero a0 with
              | true => []
              | false => bsNormList (bsVecScale (bsMul (.pos 2) a0) bs')
          | false =>
              let twoA0 := bsNorm (bsMul (.pos 2) a0)
              match rest with
              | [] =>
                  [bsNorm (bsMul twoA0 b0), bsNorm (bsMul (.pos 2) (bsMul a1 b0))]
              | b1 :: tl =>
                  let c0 := bsNorm (bsAdd (bsMul twoA0 b0) (bsMul a1 b1))
                  let b2 : BSInt := match tl with | [] => .pos 0 | x :: _ => x
                  let c1 := bsNorm (bsAdd (bsMul twoA0 b1) (bsAdd (bsMul (.pos 2) (bsMul a1 b0)) (bsMul a1 b2)))
                  bsChebMulLinTail twoA0 a1 b1 tl [c1, c0]

private theorem bsChebAddAt_zero (v : BSInt) (xs : List BSInt) :
    bsChebAddAt 0 v xs = match xs with | [] => [v] | a :: as => bsAdd a v :: as := rfl

private theorem bsChebAddAt_succ (k : Nat) (v : BSInt) (xs : List BSInt) :
    bsChebAddAt (k + 1) v xs = match xs with | [] => BSInt.pos 0 :: bsChebAddAt k v [] | a :: as => a :: bsChebAddAt k v as := rfl

private theorem getD_cons_zero {α : Type} (x : α) (xs : List α) (d : α) :
    (x :: xs).getD 0 d = x := rfl

private theorem getD_cons_succ {α : Type} (x : α) (xs : List α) (k : Nat) (d : α) :
    (x :: xs).getD (k + 1) d = xs.getD k d := rfl

private theorem getD_nil_bs (k : Nat) : ([] : List BSInt).getD k (BSInt.pos 0) = BSInt.pos 0 := by
  cases k <;> rfl

private theorem length_bsChebAddAt (idx : Nat) (v : BSInt) (xs : List BSInt) :
    (bsChebAddAt idx v xs).length = max xs.length (idx + 1) := by
  induction idx generalizing xs with
  | zero =>
      rw [bsChebAddAt_zero]
      cases xs with
      | nil => rfl
      | cons _ as => change as.length + 1 = max (as.length + 1) 1; omega
  | succ k ih =>
      rw [bsChebAddAt_succ]
      cases xs with
      | nil => rw [List.length_cons, ih]; dsimp; omega
      | cons _ as => rw [List.length_cons, List.length_cons, ih]; omega

private theorem getD_bsChebAddAt (idx : Nat) (v : BSInt) (xs : List BSInt) (i : Nat) :
    toIntBS ((bsChebAddAt idx v xs).getD i (BSInt.pos 0)) =
      toIntBS (xs.getD i (BSInt.pos 0)) + (if i = idx then toIntBS v else 0) := by
  induction idx generalizing xs i with
  | zero =>
      rw [bsChebAddAt_zero]
      cases xs with
      | nil =>
          cases i <;> simp [getD_cons_zero, getD_cons_succ, getD_nil_bs, toIntBS_pos0]
      | cons a as =>
          cases i with
          | zero => simp [getD_cons_zero, toIntBS_bsAdd0]
          | succ j => simp [getD_cons_succ]
  | succ k ih =>
      rw [bsChebAddAt_succ]
      cases xs with
      | nil =>
          cases i with
          | zero => simp [getD_cons_zero, getD_nil_bs, toIntBS_pos0]
          | succ j =>
              rw [getD_cons_succ, ih [] j, getD_nil_bs, getD_nil_bs]; simp
      | cons a as =>
          cases i with
          | zero => simp [getD_cons_zero]
          | succ j =>
              rw [getD_cons_succ, getD_cons_succ, ih as j]; simp

private theorem bsTrimZerosAux_cons (x : BSInt) (xs : List BSInt) :
    bsTrimZerosAux (x :: xs) =
      match bsIsZero x with
      | true => bsTrimZerosAux xs
      | false => bsRevPlain (x :: xs) [] := rfl

private theorem bsTrimZerosAux_spec (rev : List BSInt) :
    (∃ zs : List BSInt, (∀ z ∈ zs, bsIsZero z = true) ∧ rev.reverse = bsTrimZerosAux rev ++ zs) ∧
    (∀ h tl, bsTrimZerosAux rev = h :: tl →
      bsIsZero ((h :: tl).getD tl.length (BSInt.pos 0)) = false) := by
  refine ⟨?_, ?_⟩
  · induction rev with
    | nil => exact ⟨[], by simp, rfl⟩
    | cons x xs ih =>
        rcases ih with ⟨zs, hzs, heq⟩
        rw [bsTrimZerosAux_cons]
        cases hx : bsIsZero x
        · rw [bsRevPlain_eq0, List.append_nil]
          exact ⟨[], by simp, by simp⟩
        · refine ⟨zs ++ [x], ?_, ?_⟩
          · intro z hz
            rcases List.mem_append.mp hz with h1 | h2
            · exact hzs z h1
            · simp at h2; subst h2; exact hx
          · rw [List.reverse_cons, heq, List.append_assoc]
  · induction rev with
    | nil => intro h tl hc; simp [bsTrimZerosAux] at hc
    | cons x xs ih =>
        rw [bsTrimZerosAux_cons]
        cases hx : bsIsZero x
        · dsimp only
          rw [bsRevPlain_eq0, List.append_nil]
          intro h tl hc
          have hlen : (x :: xs).reverse.length = tl.length + 1 := by rw [hc]; rfl
          have hget : (h :: tl).getD tl.length (BSInt.pos 0) = x := by
            rw [← hc, List.reverse_cons]
            have hxs_len : xs.reverse.length = tl.length := by
              rw [List.length_reverse] at hlen ⊢; simp at hlen; exact hlen
            rw [← hxs_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self]; rfl
          rw [hget]; exact hx
        · exact ih

private theorem bsChebMulRow_nil (m : Nat) (a : BSInt) (n : Nat) (acc : List BSInt) :
    bsChebMulRow m a n [] acc = acc := rfl

private theorem bsChebMulRow_cons (m : Nat) (a b : BSInt) (n : Nat) (btl acc : List BSInt) :
    bsChebMulRow m a n (b :: btl) acc =
      match bsIsZero b with
      | true => bsChebMulRow m a (n + 1) btl acc
      | false =>
          let p := bsNorm (bsMul a b)
          bsChebMulRow m a (n + 1) btl (bsChebAddAt (m + n) p (bsChebAddAt (bNatDist m n) p acc)) := rfl

private theorem bsChebMulRow_append_zeros (m : Nat) (a : BSInt) (n : Nat)
    (bs zs : List BSInt) (hzs : ∀ z ∈ zs, bsIsZero z = true) (acc : List BSInt) :
    bsChebMulRow m a n (bs ++ zs) acc = bsChebMulRow m a n bs acc := by
  induction bs generalizing n acc with
  | nil =>
      dsimp only [List.nil_append]
      induction zs generalizing n acc with
      | nil => rfl
      | cons z ztl ihz =>
          rw [bsChebMulRow_cons, hzs z List.mem_cons_self]
          exact ihz (fun w hw => hzs w (List.mem_cons_of_mem z hw)) (n + 1) acc
  | cons b btl ih =>
      dsimp only [List.cons_append]
      rw [bsChebMulRow_cons, bsChebMulRow_cons]
      cases bsIsZero b <;> exact ih (n + 1) _

private theorem bsChebMulRow_trimZeros (m : Nat) (a : BSInt) (bs acc : List BSInt) :
    bsChebMulRow m a 0 bs acc = bsChebMulRow m a 0 (bsTrimZeros bs) acc := by
  unfold bsTrimZeros
  rw [bsRevPlain_eq0, List.append_nil]
  rcases (bsTrimZerosAux_spec bs.reverse).1 with ⟨zs, hzs, heq⟩
  rw [List.reverse_reverse] at heq
  conv => lhs; rw [heq]
  exact bsChebMulRow_append_zeros m a 0 _ zs hzs acc

private theorem bNatDist_zero_left (n : Nat) : bNatDist 0 n = n := by
  change Nat.add (Nat.sub 0 n) (Nat.sub n 0) = n
  change (0 - n) + (n - 0) = n; omega

private theorem bNatDist_one_succ (m : Nat) : bNatDist 1 (m + 1) = m := by
  change Nat.add (Nat.sub 1 (m + 1)) (Nat.sub (m + 1) 1) = m
  change (1 - (m + 1)) + ((m + 1) - 1) = m; omega

private theorem bsChebMulRow0_spec (a : BSInt) (ha : bsIsZero a = false) :
    ∀ (bs : List BSInt) (n : Nat) (acc : List BSInt),
      (∀ i, toIntBS ((bsChebMulRow 0 a n bs acc).getD i (BSInt.pos 0)) =
        toIntBS (acc.getD i (BSInt.pos 0)) +
          (if n ≤ i then 2 * toIntBS a * toIntBS (bs.getD (i - n) (BSInt.pos 0)) else 0)) ∧
      (∀ h tl, bs = h :: tl → bsIsZero (bs.getD tl.length (BSInt.pos 0)) = false →
        (bsChebMulRow 0 a n bs acc).length = max acc.length (n + tl.length + 1))
  | [], _, acc => by
      refine ⟨fun i => ?_, fun _ _ hc => by cases hc⟩
      have h0 : toIntBS (BSInt.pos 0) = 0 := rfl; rw [bsChebMulRow_nil]; simp only [getD_nil_bs, h0, Int.mul_zero, ite_self, Int.add_zero]
  | b :: btl, n, acc => by
      rw [bsChebMulRow_cons]
      cases hb : bsIsZero b
      · dsimp only
        rw [bNatDist_zero_left, Nat.zero_add]
        let p := bsNorm (bsMul a b)
        let acc1 := bsChebAddAt n p (bsChebAddAt n p acc)
        rcases bsChebMulRow0_spec a ha btl (n + 1) acc1 with ⟨ihGet, ihLen⟩
        refine ⟨fun i => ?_, fun h tl hc hlast => ?_⟩
        · change toIntBS ((bsChebMulRow 0 a (n + 1) btl acc1).getD i (BSInt.pos 0)) = _
          rw [ihGet i]
          dsimp [acc1]
          rw [getD_bsChebAddAt, getD_bsChebAddAt]
          dsimp [p]
          rw [toIntBS_bsNorm0, toIntBS_bsMul0]
          by_cases hni : i = n
          · subst hni
            have h1 : ¬ (i + 1 ≤ i) := by omega
            have h2 : i ≤ i := Nat.le_refl i
            simp [h1, Nat.sub_self, getD_cons_zero, Int.mul_assoc]; omega
          · by_cases hle : n ≤ i
            · have hle1 : n + 1 ≤ i := by omega
              have hsub : i - n = (i - (n + 1)) + 1 := by omega
              simp [hni, hle, hle1, hsub, List.getD]
            · have hle1 : ¬ (n + 1 ≤ i) := by omega
              simp [hni, hle, hle1]
        · injection hc with hh htl; subst hh htl
          have hacc1_len : acc1.length = max acc.length (n + 1) := by
            dsimp [acc1]; rw [length_bsChebAddAt, length_bsChebAddAt]; omega
          change (bsChebMulRow 0 a (n + 1) btl acc1).length = _
          cases btl with
          | nil =>
              rw [bsChebMulRow_nil, hacc1_len]; simp
          | cons b2 tl2 =>
              rw [ihLen b2 tl2 rfl hlast, hacc1_len]; simp; omega
      · dsimp only
        have hbz : toIntBS b = 0 := (bsIsZero_iff_toIntBS b).mp hb
        rcases bsChebMulRow0_spec a ha btl (n + 1) acc with ⟨ihGet, ihLen⟩
        refine ⟨fun i => ?_, fun h tl hc hlast => ?_⟩
        · rw [ihGet i]
          by_cases hni : i = n
          · subst hni
            have h1 : ¬ (i + 1 ≤ i) := by omega
            simp [h1, Nat.sub_self, List.getD, hbz]
          · by_cases hle : n ≤ i
            · have hle1 : n + 1 ≤ i := by omega
              have hsub : i - n = (i - (n + 1)) + 1 := by omega
              simp [hle, hle1, hsub, List.getD]
            · have hle1 : ¬ (n + 1 ≤ i) := by omega
              simp [hle, hle1]
        · injection hc with hh htl; subst hh htl
          cases btl with
          | nil => simp [List.getD, hb] at hlast
          | cons b2 tl2 =>
              rw [ihLen b2 tl2 rfl hlast]; simp; omega

private theorem bsChebMulRow1_spec (a : BSInt) (ha : bsIsZero a = false) :
    ∀ (bs : List BSInt) (n : Nat) (acc : List BSInt),
      (∀ i, toIntBS ((bsChebMulRow 1 a n bs acc).getD i (BSInt.pos 0)) =
        toIntBS (acc.getD i (BSInt.pos 0)) +
          toIntBS a * (
            (if n = 0 then
              toIntBS (bs.getD (i + 1) (BSInt.pos 0)) +
              (if i = 1 then 2 * toIntBS (bs.getD 0 (BSInt.pos 0))
               else if 2 ≤ i then toIntBS (bs.getD (i - 1) (BSInt.pos 0)) else 0)
             else 0) +
            (if 1 ≤ n then
              (if n ≤ i + 1 then toIntBS (bs.getD (i + 1 - n) (BSInt.pos 0)) else 0) +
              (if n + 1 ≤ i then toIntBS (bs.getD (i - (n + 1)) (BSInt.pos 0)) else 0)
             else 0))) ∧
      (∀ h tl, bs = h :: tl → bsIsZero (bs.getD tl.length (BSInt.pos 0)) = false →
        (bsChebMulRow 1 a n bs acc).length = max acc.length (n + tl.length + 2))
  | [], n, acc => by
      refine ⟨fun i => ?_, fun _ _ hc => by cases hc⟩
      have h0 : toIntBS (BSInt.pos 0) = 0 := rfl; rw [bsChebMulRow_nil]; simp only [getD_nil_bs, h0, Int.mul_zero, ite_self, Int.add_zero]
  | b :: btl, n, acc => by
      rw [bsChebMulRow_cons]
      cases hb : bsIsZero b
      · dsimp only
        have h1n : 1 + n = n + 1 := Nat.add_comm 1 n
        rw [h1n]
        let p := bsNorm (bsMul a b)
        let acc1 := bsChebAddAt (n + 1) p (bsChebAddAt (bNatDist 1 n) p acc)
        rcases bsChebMulRow1_spec a ha btl (n + 1) acc1 with ⟨ihGet, ihLen⟩
        refine ⟨fun i => ?_, fun h tl hc hlast => ?_⟩
        · change toIntBS ((bsChebMulRow 1 a (n + 1) btl acc1).getD i (BSInt.pos 0)) = _
          rw [ihGet i]
          dsimp [acc1]
          rw [getD_bsChebAddAt, getD_bsChebAddAt]
          dsimp [p]
          rw [toIntBS_bsNorm0, toIntBS_bsMul0]
          cases n with
          | zero =>
              have hd0 : bNatDist 1 0 = 1 := rfl
              rw [hd0]
              rcases i with _ | _ | j
              · simp [getD_cons_zero, getD_cons_succ]
              · simp [getD_cons_zero, getD_cons_succ]; rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (toIntBS a) 2, Int.mul_assoc]; omega
              · have hj2 : 2 ≤ j + 2 := by omega
                simp [hj2, getD_cons_succ]
          | succ m =>
              rw [bNatDist_one_succ]
              have hm1 : 1 ≤ m + 1 := by omega
              have hm2 : 1 ≤ m + 2 := by omega
              have hmn0 : m + 1 ≠ 0 := by omega
              have hmn0' : m + 2 ≠ 0 := by omega
              simp only [hmn0, hm1, false_and, ↓reduceIte]
              by_cases h1 : i = m
              · subst h1
                have c1 : ¬ (i + 2 ≤ i + 1) := by omega
                have c2 : ¬ (i + 3 ≤ i) := by omega
                have c3 : i + 1 ≤ i + 1 := Nat.le_refl _
                have c4 : ¬ (i + 2 ≤ i) := by omega
                have c5 : i ≠ i + 2 := by omega
                simp [c1, c2, c4, c5, Nat.sub_self, getD_cons_zero]
              · by_cases h2 : i = m + 2
                · subst h2
                  have c1 : m + 2 ≤ m + 3 := by omega
                  have c2 : ¬ (m + 3 ≤ m + 2) := by omega
                  have c3 : m + 1 ≤ m + 3 := by omega
                  have c4 : m + 2 ≤ m + 2 := Nat.le_refl _
                  have s1 : m + 3 - (m + 2) = 1 := by omega
                  have s2 : m + 3 - (m + 1) = 2 := by omega
                  simp [c1, c2, c3, s1, s2, Nat.sub_self, getD_cons_zero, getD_cons_succ, Int.mul_add]; omega
                · by_cases hleA : m + 1 ≤ i + 1
                  · have hleA' : m + 2 ≤ i + 1 := by omega
                    have sA : i + 1 - (m + 1) = (i + 1 - (m + 2)) + 1 := by omega
                    by_cases hleB : m + 2 ≤ i
                    · have hleB' : m + 3 ≤ i := by omega
                      have sB : i - (m + 2) = (i - (m + 3)) + 1 := by omega
                      simp [h1, h2, hleA, hleA', hleB, hleB', sA, sB, getD_cons_succ]
                    · have hleB' : ¬ (m + 3 ≤ i) := by omega
                      simp [h1, h2, hleA, hleA', hleB, hleB', sA, getD_cons_succ]
                  · have hleA' : ¬ (m + 2 ≤ i + 1) := by omega
                    have hleB : ¬ (m + 2 ≤ i) := by omega
                    have hleB' : ¬ (m + 3 ≤ i) := by omega
                    simp [h1, h2, hleA, hleA', hleB, hleB']
        · injection hc with hh htl; subst hh htl
          have hdist_le : bNatDist 1 n ≤ n + 1 := by
            cases n with
            | zero => decide
            | succ m => rw [bNatDist_one_succ]; omega
          have hacc1_len : acc1.length = max acc.length (n + 2) := by
            dsimp [acc1]; rw [length_bsChebAddAt, length_bsChebAddAt]; omega
          change (bsChebMulRow 1 a (n + 1) btl acc1).length = _
          cases btl with
          | nil => rw [bsChebMulRow_nil, hacc1_len]; simp
          | cons b2 tl2 => rw [ihLen b2 tl2 rfl hlast, hacc1_len]; simp; omega
      · dsimp only
        have hbz : toIntBS b = 0 := (bsIsZero_iff_toIntBS b).mp hb
        rcases bsChebMulRow1_spec a ha btl (n + 1) acc with ⟨ihGet, ihLen⟩
        refine ⟨fun i => ?_, fun h tl hc hlast => ?_⟩
        · rw [ihGet i]
          cases n with
          | zero =>
              rcases i with _ | _ | j
              · simp [getD_cons_zero, getD_cons_succ]
              · simp [getD_cons_zero, getD_cons_succ, hbz]
              · have hj1 : j + 2 ≠ 1 := by omega
                have hj2 : 2 ≤ j + 2 := by omega
                cases j <;> simp [hj1, hj2, getD_cons_zero, getD_cons_succ, hbz]
          | succ m =>
              have hm1 : 1 ≤ m + 1 := by omega
              have hm2 : 1 ≤ m + 2 := by omega
              have hmn0 : m + 1 ≠ 0 := by omega
              have hmn0' : m + 2 ≠ 0 := by omega
              simp only [hmn0, hm1, false_and, ↓reduceIte]
              by_cases h1 : i = m
              · subst h1
                have c1 : ¬ (i + 2 ≤ i + 1) := by omega
                have c2 : ¬ (i + 3 ≤ i) := by omega
                have c3 : ¬ (i + 2 ≤ i) := by omega
                simp [c1, c2, c3, Nat.sub_self, List.getD, hbz]
              · by_cases h2 : i = m + 2
                · subst h2
                  have c1 : m + 2 ≤ m + 3 := by omega
                  have c2 : ¬ (m + 3 ≤ m + 2) := by omega
                  have c3 : m + 1 ≤ m + 3 := by omega
                  have s1 : m + 3 - (m + 2) = 1 := by omega
                  have s2 : m + 3 - (m + 1) = 2 := by omega
                  simp [c1, c2, c3, s1, s2, Nat.sub_self, List.getD, hbz]
                · by_cases hleA : m + 1 ≤ i + 1
                  · have hleA' : m + 2 ≤ i + 1 := by omega
                    have sA : i + 1 - (m + 1) = (i + 1 - (m + 2)) + 1 := by omega
                    by_cases hleB : m + 2 ≤ i
                    · have hleB' : m + 3 ≤ i := by omega
                      have sB : i - (m + 2) = (i - (m + 3)) + 1 := by omega
                      simp [hleA, hleA', hleB, hleB', sA, sB, List.getD]
                    · have hleB' : ¬ (m + 3 ≤ i) := by omega
                      simp [hleA, hleA', hleB, hleB', sA, List.getD]
                  · have hleA' : ¬ (m + 2 ≤ i + 1) := by omega
                    have hleB : ¬ (m + 2 ≤ i) := by omega
                    have hleB' : ¬ (m + 3 ≤ i) := by omega
                    simp [hleA, hleA', hleB, hleB']
        · injection hc with hh htl; subst hh htl
          cases btl with
          | nil => simp [List.getD, hb] at hlast
          | cons b2 tl2 => rw [ihLen b2 tl2 rfl hlast]; simp; omega

private theorem bsVecScale_eq_map0 (k : BSInt) (xs : List BSInt) :
    bsVecScale k xs = xs.map (bsMul k) := by
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (bsMul k x :: ·) ih

private theorem bsChebMulLinTail_acc (twoA0 a1 : BSInt) :
    ∀ (tl : List BSInt) (prv : BSInt) (ac : List BSInt),
      bsChebMulLinTail twoA0 a1 prv tl ac = ac.reverse ++ bsChebMulLinTail twoA0 a1 prv tl []
  | [], prv, ac => by
      change bsRevPlain (bsNorm (bsMul a1 prv) :: ac) [] =
        ac.reverse ++ bsRevPlain [bsNorm (bsMul a1 prv)] []
      rw [bsRevPlain_eq0, bsRevPlain_eq0]; simp
  | cur :: rest, prv, ac => by
      let nxt : BSInt := match rest with | [] => .pos 0 | nx :: _ => nx
      let v := bsNorm (bsAdd (bsMul twoA0 cur) (bsAdd (bsMul a1 prv) (bsMul a1 nxt)))
      have h1 : bsChebMulLinTail twoA0 a1 prv (cur :: rest) ac =
          bsChebMulLinTail twoA0 a1 cur rest (v :: ac) := by
        change bsChebMulLinTail twoA0 a1 cur rest (bsConsStrict v ac) = _
        rw [bsConsStrict_eq0]
      have h2 : bsChebMulLinTail twoA0 a1 prv (cur :: rest) [] =
          bsChebMulLinTail twoA0 a1 cur rest [v] := by
        change bsChebMulLinTail twoA0 a1 cur rest (bsConsStrict v []) = _
        rw [bsConsStrict_eq0]
      rw [h1, h2, bsChebMulLinTail_acc twoA0 a1 rest cur (v :: ac),
          bsChebMulLinTail_acc twoA0 a1 rest cur [v]]
      simp [List.reverse_cons, List.append_assoc]

private theorem bsChebMulLinTail_nil_spec (twoA0 a1 : BSInt) :
    ∀ (tl : List BSInt) (prv : BSInt),
      (∀ x ∈ bsChebMulLinTail twoA0 a1 prv tl [], IsNormBS x) ∧
      (bsChebMulLinTail twoA0 a1 prv tl []).length = tl.length + 1 ∧
      ∀ k : Nat,
        toIntBS ((bsChebMulLinTail twoA0 a1 prv tl []).getD k (BSInt.pos 0)) =
          if k < tl.length then
            toIntBS twoA0 * toIntBS (tl.getD k (BSInt.pos 0)) +
              toIntBS a1 * toIntBS ((prv :: tl).getD k (BSInt.pos 0)) +
              toIntBS a1 * toIntBS (tl.getD (k + 1) (BSInt.pos 0))
          else if k = tl.length then
            toIntBS a1 * toIntBS ((prv :: tl).getD tl.length (BSInt.pos 0))
          else 0
  | [], prv => by
      have h0 : bsChebMulLinTail twoA0 a1 prv [] [] = [bsNorm (bsMul a1 prv)] := rfl
      rw [h0]
      refine ⟨?_, rfl, fun k => ?_⟩
      · intro x hx; simp at hx; subst hx; exact isNormBS_bsNorm _
      · cases k with
        | zero => simp [getD_cons_zero, toIntBS_bsNorm0, toIntBS_bsMul0]
        | succ k' => simp [getD_cons_succ, getD_nil_bs, toIntBS_pos0]
  | cur :: rest, prv => by
      let nxt : BSInt := match rest with | [] => .pos 0 | nx :: _ => nx
      let v := bsNorm (bsAdd (bsMul twoA0 cur) (bsAdd (bsMul a1 prv) (bsMul a1 nxt)))
      have hstep : bsChebMulLinTail twoA0 a1 prv (cur :: rest) [] =
          v :: bsChebMulLinTail twoA0 a1 cur rest [] := by
        change bsChebMulLinTail twoA0 a1 cur rest (bsConsStrict v []) = _
        rw [bsConsStrict_eq0, bsChebMulLinTail_acc twoA0 a1 rest cur [v]]
        rfl
      rw [hstep]
      rcases bsChebMulLinTail_nil_spec twoA0 a1 rest cur with ⟨hN, hL, hG⟩
      refine ⟨?_, by simp [hL], fun k => ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hm
        · exact isNormBS_bsNorm _
        · exact hN x hm
      · cases k with
        | zero =>
            rw [getD_cons_zero, getD_cons_zero, getD_cons_zero, getD_cons_succ]
            have hlt : 0 < (cur :: rest).length := by simp
            have hnxt : nxt = rest.getD 0 (BSInt.pos 0) := by cases rest <;> rfl
            simp only [hlt, ↓reduceIte]
            dsimp [v]
            rw [toIntBS_bsNorm0, toIntBS_bsAdd0, toIntBS_bsAdd0,
                toIntBS_bsMul0, toIntBS_bsMul0, toIntBS_bsMul0, hnxt]
            omega
        | succ k' =>
            rw [getD_cons_succ, hG k']
            by_cases hk : k' < rest.length
            · have hk1 : k' + 1 < (cur :: rest).length := by simp; omega
              simp only [hk, hk1, ↓reduceIte]
              rw [getD_cons_succ, getD_cons_succ, getD_cons_succ]
            · by_cases hke : k' = rest.length
              · subst hke
                have hk1 : ¬ ((cur :: rest).length < (cur :: rest).length) := Nat.lt_irrefl _
                have hk2 : rest.length + 1 = (cur :: rest).length := by simp
                rw [hk2]; simp only [hk, hk1, ↓reduceIte]; rfl
              · have hk1 : ¬ (k' + 1 < (cur :: rest).length) := by simp; omega
                have hk2 : k' + 1 ≠ (cur :: rest).length := by simp; omega
                simp only [hk, hke, hk1, hk2, ↓reduceIte]

private theorem bsChebMulAux_two (bs : List BSInt) (a0 a1 : BSInt) :
    bsChebMulAux bs 0 [a0, a1] [] =
      let acc0 := match bsIsZero a0 with
        | true => []
        | false => bsNormList (bsChebMulRow 0 a0 0 bs [])
      match bsIsZero a1 with
      | true => acc0
      | false => bsNormList (bsChebMulRow 1 a1 0 bs acc0) := by
  change (match bsIsZero a0 with
    | true =>
        match bsIsZero a1 with
        | true => []
        | false => bsNormList (bsChebMulRow 1 a1 0 bs [])
    | false =>
        let acc' := bsNormList (bsChebMulRow 0 a0 0 bs [])
        match bsIsZero a1 with
        | true => acc'
        | false => bsNormList (bsChebMulRow 1 a1 0 bs acc')) = _
  cases bsIsZero a0 <;> cases bsIsZero a1 <;> rfl

private theorem getD_map_bsNorm (L : List BSInt) (i : Nat) :
    toIntBS ((L.map bsNorm).getD i (BSInt.pos 0)) = toIntBS (L.getD i (BSInt.pos 0)) := by
  by_cases hi : i < L.length
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hi]
    dsimp; exact toIntBS_bsNorm0 _
  · have hi2 : (L.map bsNorm).length ≤ i := by simp; omega
    have hi1 : L.length ≤ i := by omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none hi2, List.getElem?_eq_none hi1]

private def bsHeadOrZero (xs : List BSInt) : BSInt :=
  match xs with | [] => BSInt.pos 0 | x :: _ => x

private theorem bsChebMulLin2_rest_cons (twoA0 a1 b0 b1 : BSInt) (tl : List BSInt) :
    (match b1 :: tl with
      | [] => [bsNorm (bsMul twoA0 b0), bsNorm (bsMul (BSInt.pos 2) (bsMul a1 b0))]
      | y1 :: ytl =>
          let c0 := bsNorm (bsAdd (bsMul twoA0 b0) (bsMul a1 y1))
          let b2 : BSInt := match ytl with | [] => BSInt.pos 0 | x :: _ => x
          let c1 := bsNorm (bsAdd (bsMul twoA0 y1) (bsAdd (bsMul (BSInt.pos 2) (bsMul a1 b0)) (bsMul a1 b2)))
          bsChebMulLinTail twoA0 a1 y1 ytl [c1, c0]) =
    bsChebMulLinTail twoA0 a1 b1 tl
      [bsNorm (bsAdd (bsMul twoA0 b1) (bsAdd (bsMul (BSInt.pos 2) (bsMul a1 b0)) (bsMul a1 (bsHeadOrZero tl)))),
       bsNorm (bsAdd (bsMul twoA0 b0) (bsMul a1 b1))] := rfl

theorem bsChebMulLin2Fast_eq (a0 a1 : BSInt) (bs : List BSInt) :
    bsChebMulLin2Fast a0 a1 bs = bsChebMul [a0, a1] bs := by
  rw [← bsChebMulFastSmall_eq]
  cases bs with
  | nil => rfl
  | cons x0 bs1 =>
      cases bs1 with
      | nil => rfl
      | cons x1 bs2 =>
          have hRhs : bsChebMulFastSmall [a0, a1] (x0 :: x1 :: bs2) =
              bsChebMulAux (x0 :: x1 :: bs2) 0 [a0, a1] [] := rfl
          rw [hRhs, bsChebMulAux_two]
          dsimp only [bsChebMulLin2Fast]
          have hTrimLast := (bsTrimZerosAux_spec (x0 :: x1 :: bs2).reverse).2
          have hTrimDef : bsTrimZeros (x0 :: x1 :: bs2) = bsTrimZerosAux (x0 :: x1 :: bs2).reverse := by
            unfold bsTrimZeros; rw [bsRevPlain_eq0, List.append_nil]
          cases hbs' : bsTrimZeros (x0 :: x1 :: bs2) with
          | nil =>
              have hRow : ∀ m a acc, bsChebMulRow m a 0 (x0 :: x1 :: bs2) acc = acc := by
                intro m a acc; rw [bsChebMulRow_trimZeros, hbs']; rfl
              cases bsIsZero a0 <;> cases bsIsZero a1 <;> simp [hRow, bsNormList]
          | cons b0 rest =>
              have hlast : bsIsZero ((b0 :: rest).getD rest.length (BSInt.pos 0)) = false :=
                hTrimLast b0 rest (hTrimDef ▸ hbs')
              have hRowEq : ∀ m a acc, bsChebMulRow m a 0 (x0 :: x1 :: bs2) acc =
                  bsChebMulRow m a 0 (b0 :: rest) acc := by
                intro m a acc; rw [bsChebMulRow_trimZeros, hbs']
              cases ha1 : bsIsZero a1 with
              | true =>
                  cases ha0 : bsIsZero a0 with
                  | true => rfl
                  | false =>
                      dsimp only
                      rw [hRowEq]
                      apply list_eq_of_isNorm_getD
                      · rw [bsNormList_eq_map0]
                        intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact isNormBS_bsNorm _
                      · rw [bsNormList_eq_map0]
                        intro z hz; rcases List.mem_map.mp hz with ⟨_, _, rfl⟩; exact isNormBS_bsNorm _
                      · rw [bsNormList_eq_map0, bsNormList_eq_map0, bsVecScale_eq_map0,
                            List.length_map, List.length_map, List.length_map,
                            (bsChebMulRow0_spec a0 ha0 (b0 :: rest) 0 []).2 b0 rest rfl hlast]
                        simp
                      · intro i
                        rw [bsNormList_eq_map0, bsNormList_eq_map0, bsVecScale_eq_map0,
                            getD_map_bsNorm, getD_map_bsNorm,
                            (bsChebMulRow0_spec a0 ha0 (b0 :: rest) 0 []).1 i,
                            getD_nil_bs, toIntBS_pos0]
                        have hz0 : ((0 : Nat) : Int) = 0 := rfl; rw [hz0, Int.zero_add]
                        simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
                        by_cases hi : i < (b0 :: rest).length
                        · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                              List.getElem?_map, List.getElem?_eq_getElem hi]
                          dsimp
                          rw [toIntBS_bsMul0, toIntBS_bsMul0, toIntBS_pos0]; rfl
                        · have hi1 : (b0 :: rest).length ≤ i := by omega
                          have hi2 : ((b0 :: rest).map (bsMul (bsMul (BSInt.pos 2) a0))).length ≤ i := by
                            simp; omega
                          rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                              List.getElem?_eq_none hi2, List.getElem?_eq_none hi1]
                          dsimp [toIntBS_pos0]; omega
              | false =>
                  dsimp only
                  let acc0 := match bsIsZero a0 with
                    | true => ([] : List BSInt)
                    | false => bsNormList (bsChebMulRow 0 a0 0 (b0 :: rest) [])
                  have hAcc0Eq : (match bsIsZero a0 with
                      | true => ([] : List BSInt)
                      | false => bsNormList (bsChebMulRow 0 a0 0 (x0 :: x1 :: bs2) [])) = acc0 := by
                    dsimp [acc0]; cases bsIsZero a0 <;> simp [hRowEq]
                  rw [hAcc0Eq, hRowEq]
                  have hAcc0Len : acc0.length ≤ rest.length + 1 := by
                    dsimp [acc0]
                    cases ha0 : bsIsZero a0
                    · rw [bsNormList_eq_map0, List.length_map,
                          (bsChebMulRow0_spec a0 ha0 (b0 :: rest) 0 []).2 b0 rest rfl hlast]
                      simp
                    · simp
                  have hAcc0Get : ∀ i, toIntBS (acc0.getD i (BSInt.pos 0)) =
                      2 * toIntBS a0 * toIntBS ((b0 :: rest).getD i (BSInt.pos 0)) := by
                    intro i; dsimp [acc0]
                    cases ha0 : bsIsZero a0
                    · rw [bsNormList_eq_map0, getD_map_bsNorm,
                          (bsChebMulRow0_spec a0 ha0 (b0 :: rest) 0 []).1 i,
                          getD_nil_bs, toIntBS_pos0]
                      simp
                    · have h0 : toIntBS a0 = 0 := (bsIsZero_iff_toIntBS a0).mp ha0
                      rw [getD_nil_bs, toIntBS_pos0, h0]; omega
                  have hRhsNorm : ∀ y ∈ bsNormList (bsChebMulRow 1 a1 0 (b0 :: rest) acc0), IsNormBS y := by
                    rw [bsNormList_eq_map0]
                    intro y hy; rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; exact isNormBS_bsNorm _
                  have hRhsLen : (bsNormList (bsChebMulRow 1 a1 0 (b0 :: rest) acc0)).length = rest.length + 2 := by
                    rw [bsNormList_eq_map0, List.length_map,
                        (bsChebMulRow1_spec a1 ha1 (b0 :: rest) 0 acc0).2 b0 rest rfl hlast]
                    omega
                  have hRhsGet : ∀ i, toIntBS ((bsNormList (bsChebMulRow 1 a1 0 (b0 :: rest) acc0)).getD i (BSInt.pos 0)) =
                      2 * toIntBS a0 * toIntBS ((b0 :: rest).getD i (BSInt.pos 0)) +
                      toIntBS a1 * (
                        toIntBS ((b0 :: rest).getD (i + 1) (BSInt.pos 0)) +
                        (if i = 1 then 2 * toIntBS b0
                         else if 2 ≤ i then toIntBS ((b0 :: rest).getD (i - 1) (BSInt.pos 0)) else 0)) := by
                    intro i
                    rw [bsNormList_eq_map0, getD_map_bsNorm,
                        (bsChebMulRow1_spec a1 ha1 (b0 :: rest) 0 acc0).1 i, hAcc0Get i]
                    simp [List.getD]
                  cases rest with
                  | nil =>
                      dsimp only
                      apply list_eq_of_isNorm_getD
                      · intro x hx
                        simp at hx
                        rcases hx with rfl | rfl <;> exact isNormBS_bsNorm _
                      · exact hRhsNorm
                      · rw [hRhsLen]; rfl
                      · intro i
                        rw [hRhsGet i]
                        rcases i with _ | _ | j
                        · rw [getD_cons_zero, getD_cons_zero, getD_cons_succ, getD_nil_bs]
                          rw [toIntBS_bsNorm0, toIntBS_bsMul0, toIntBS_bsNorm0, toIntBS_bsMul0,
                              toIntBS_pos0, toIntBS_pos0]
                          simp
                        · rw [getD_cons_succ, getD_cons_zero, getD_cons_succ, getD_nil_bs,
                              getD_cons_succ, getD_nil_bs]
                          rw [toIntBS_bsNorm0, toIntBS_bsMul0, toIntBS_bsMul0]
                          have h2 : toIntBS (BSInt.pos 2) = 2 := rfl
                          have h0 : toIntBS (BSInt.pos 0) = 0 := rfl
                          rw [h2, h0]; simp; rw [← Int.mul_assoc, Int.mul_comm 2 (toIntBS a1), Int.mul_assoc]
                        · rw [getD_cons_succ, getD_cons_succ, getD_nil_bs]
                          have hj1 : j + 2 ≠ 1 := by omega
                          have hj2 : 2 ≤ j + 2 := by omega
                          cases j <;> simp [hj1, hj2, toIntBS_pos0]
                  | cons b1 tl =>
                      rw [bsChebMulLin2_rest_cons, bsChebMulLinTail_acc]
                      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
                      rcases bsChebMulLinTail_nil_spec (bsNorm (bsMul (BSInt.pos 2) a0)) a1 tl b1 with ⟨hTN, hTL, hTG⟩
                      apply list_eq_of_isNorm_getD
                      · intro x hx
                        rcases List.mem_cons.mp hx with rfl | hx1
                        · exact isNormBS_bsNorm _
                        · rcases List.mem_cons.mp hx1 with rfl | hx2
                          · exact isNormBS_bsNorm _
                          · exact hTN x hx2
                      · exact hRhsNorm
                      · rw [hRhsLen]; simp [hTL]
                      · intro i
                        rw [hRhsGet i]
                        have hTwoA0 : toIntBS (bsNorm (bsMul (BSInt.pos 2) a0)) = 2 * toIntBS a0 := by
                          rw [toIntBS_bsNorm0, toIntBS_bsMul0, toIntBS_pos0]; rfl
                        rcases i with _ | _ | k
                        · rw [getD_cons_zero, getD_cons_zero, getD_cons_succ, getD_cons_zero]
                          rw [toIntBS_bsNorm0, toIntBS_bsAdd0, toIntBS_bsMul0, toIntBS_bsMul0, hTwoA0]
                          simp
                        · rw [getD_cons_succ, getD_cons_zero, getD_cons_succ, getD_cons_zero]
                          have hb2 : bsHeadOrZero tl = tl.getD 0 (BSInt.pos 0) := by
                            cases tl <;> rfl
                          rw [toIntBS_bsNorm0, toIntBS_bsAdd0, toIntBS_bsAdd0, toIntBS_bsMul0,
                              toIntBS_bsMul0, toIntBS_bsMul0, toIntBS_bsMul0, hTwoA0, hb2, toIntBS_pos0]
                          simp [Int.mul_add, Int.mul_left_comm, Int.mul_comm]; omega
                        · rw [getD_cons_succ, getD_cons_succ, hTG k, hTwoA0]
                          have hne1 : k + 2 ≠ 1 := by omega
                          have hge2 : 2 ≤ k + 2 := by omega
                          simp only [hne1, hge2, ↓reduceIte, Nat.add_sub_cancel]
                          rw [getD_cons_succ, getD_cons_succ, getD_cons_succ, getD_cons_succ,
                              getD_cons_succ]
                          by_cases hk : k < tl.length
                          · simp [hk, Int.mul_add]; omega
                          · by_cases hke : k = tl.length
                            · subst hke
                              have h1 : tl.getD tl.length (BSInt.pos 0) = BSInt.pos 0 := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _)]; rfl
                              have h2 : tl.getD (tl.length + 1) (BSInt.pos 0) = BSInt.pos 0 := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                              rw [h1, h2, toIntBS_pos0]; simp [hk]
                            · have h1 : tl.getD k (BSInt.pos 0) = BSInt.pos 0 := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                              have h2 : tl.getD (k + 1) (BSInt.pos 0) = BSInt.pos 0 := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
                              have h3 : (b1 :: tl).getD k (BSInt.pos 0) = BSInt.pos 0 := by
                                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
                              rw [h1, h2, h3, toIntBS_pos0]; simp [hk, hke]

def bsTubeMul88Lin2 (nKeep : Nat) (t1 t2 : List BSInt × Nat) : List BSInt × Nat :=
  match t1, t2 with
  | ([a0, a1], e1), (c2, e2) =>
      let c12 := bsChebMulLin2Fast a0 a1 c2
      let l1_1 := bsL1 [a0, a1]
      let l1_2 := bsL1 c2
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add l1_2 e2)) (Nat.mul l1_1 e2))
      match bsTakeDivTailL1 nKeep c12 [] 0 with
      | (cLo, remL1) =>
          fOptBind (bsForceTube1DOpt (cLo, bsCeilDiv (Nat.add e177 remL1) bsP2_89)) ([], 0) fun r => r
  | _, _ => bsTubeMul88 nKeep t1 t2

theorem bsTubeMul88Lin2_eq (nKeep : Nat) (t1 t2 : List BSInt × Nat) :
    bsTubeMul88Lin2 nKeep t1 t2 = bsTubeMul88 nKeep t1 t2 := by
  rcases t1 with ⟨c1, e1⟩; rcases t2 with ⟨c2, e2⟩
  cases c1 with
  | nil => rfl
  | cons a0 tl1 =>
      cases tl1 with
      | nil => rfl
      | cons a1 tl2 =>
          cases tl2 with
          | cons _ _ => rfl
          | nil =>
              dsimp only [bsTubeMul88Lin2, bsTubeMul88]
              rw [bsChebMulLin2Fast_eq]

def bsMulMatColsByLin2Fast (nKeep : Nat) (ttA : List BSInt × Nat)
    (cols0 accCols0 : List (List BSInt)) (eAcc0 : Nat) : List (List BSInt) × Nat :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun accCols eAcc => (bsRevPlain accCols [], eAcc))
    (fun col _ ih accCols eAcc =>
      match Nat.beq (bsL1 col) 0 with
      | true => ih (bsMkZeroRow nKeep [] :: accCols) eAcc
      | false =>
          match bsTubeMul88Lin2 nKeep ttA (col, 0) with
          | (tc, etc) =>
              let tc' := bsNormList (bsPadTake nKeep tc)
              match bsForceNatOpt (Nat.add eAcc etc) with
              | some eAcc' => ih (tc' :: accCols) eAcc'
              | none => ([], 0))
    cols0 accCols0 eAcc0

theorem bsMulMatColsByLin2Fast_eq (nKeep : Nat) (ttA : List BSInt × Nat)
    (cols accCols : List (List BSInt)) (eAcc : Nat) :
    bsMulMatColsByLin2Fast nKeep ttA cols accCols eAcc =
      bsMulMatColsByLinN nKeep ttA cols accCols eAcc := by
  induction cols generalizing accCols eAcc with
  | nil => rfl
  | cons col tl ih =>
      dsimp only [bsMulMatColsByLin2Fast, bsMulMatColsByLinN]
      cases Nat.beq (bsL1 col) 0
      · dsimp only
        rw [bsTubeMul88Lin2_eq]
        rcases bsTubeMul88 nKeep ttA (col, 0) with ⟨tc, etc⟩
        dsimp only
        cases bsForceNatOpt (Nat.add eAcc etc)
        · rfl
        · exact ih _ _
      · exact ih _ _

def bsL2D1OuterLoop56Pre44Fast (s112 : BSSplit208) (intCmNum : BSInt) (trCm : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (pUBp0 : List BSPacked1D) (accT2d0 : List (List (List BSInt) × Nat)) (accGII0 : List (List BSInt × Nat)) :
    List (List (List BSInt) × Nat) × List (List BSInt × Nat) :=
  @List.rec BSPacked1D
    (fun _ => List (List (List BSInt) × Nat) → List (List BSInt × Nat) →
              List (List (List BSInt) × Nat) × List (List BSInt × Nat))
    (fun accT2d accGII => (bsRevPlain accT2d [], bsRevPlain accGII []))
    (fun ubpK _ ih accT2d accGII =>
      let inner := @List.rec (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D))
        (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → (List BSInt × Nat) →
                  List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
        (fun pairsAcc gIIAcc => (pairsAcc, gIIAcc))
        (fun (uepL, (vepLA, pvEpLA)) _ ihIn pairsAcc gIIAcc =>
          let prod := bsTubeMul44To88Pre s112 72 ubpK uepL
          let pr0  := bsPolyIntTube intCmNum 125 prod
          let pr1  := bsPolyIntTube intCmNum 125 (bsTubeMul88Lin2 72 trCm prod)
          let pr0End := bsTubeEvalAtEnd pr0
          let pr1End := bsTubeEvalAtEnd pr1
          let myI  := bsTubeAdd pr1 (bsTubeMul88Lin2 56 trCm (bsTubeSub pr0End pr0))
          match bsPushPair1D vepLA myI pairsAcc,
                bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 gIIAcc pr1End pvEpLA) with
          | [], some gII1 => ihIn [] gII1
          | pH :: pT, some gII1 => ihIn (pH :: pT) gII1
          | _, none => ([], ([], 0)))
        zEp [] ([], 0)
      match inner with
      | (pairsL2, gIIOut) =>
          match bsForceTube2DOpt (bsOuterSum2D 56 56 pairsL2), bsForceTube1DOpt gIIOut with
          | some gT2d, some gIIF => ih (bsConsStrict gT2d accT2d) (bsConsStrict gIIF accGII)
          | _, _ => ([], []))
    pUBp0 accT2d0 accGII0

private theorem bsL2D1InnerFast_eq (s112 : BSSplit208) (intCmNum : BSInt) (trCm : List BSInt × Nat)
    (ubpK : BSPacked1D) (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (pairsAcc : List ((List BSInt × Nat) × (List BSInt × Nat))) (gIIAcc : List BSInt × Nat) :
    @List.rec (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → (List BSInt × Nat) →
                List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
      (fun p g => (p, g))
      (fun (uepL, (vepLA, pvEpLA)) _ ihIn p g =>
        let prod := bsTubeMul44To88Pre s112 72 ubpK uepL
        let pr0  := bsPolyIntTube intCmNum 125 prod
        let pr1  := bsPolyIntTube intCmNum 125 (bsTubeMul88Lin2 72 trCm prod)
        let pr0End := bsTubeEvalAtEnd pr0
        let pr1End := bsTubeEvalAtEnd pr1
        let myI  := bsTubeAdd pr1 (bsTubeMul88Lin2 56 trCm (bsTubeSub pr0End pr0))
        match bsPushPair1D vepLA myI p,
              bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 g pr1End pvEpLA) with
        | [], some gII1 => ihIn [] gII1
        | pH :: pT, some gII1 => ihIn (pH :: pT) gII1
        | _, none => ([], ([], 0))) zEp pairsAcc gIIAcc =
    @List.rec (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D))
      (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → (List BSInt × Nat) →
                List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
      (fun p g => (p, g))
      (fun (uepL, (vepLA, pvEpLA)) _ ihIn p g =>
        let prod := bsTubeMul44To88Pre s112 72 ubpK uepL
        let pr0  := bsPolyIntTube intCmNum 125 prod
        let pr1  := bsPolyIntTube intCmNum 125 (bsTubeMul88 72 trCm prod)
        let pr0End := bsTubeEvalAtEnd pr0
        let pr1End := bsTubeEvalAtEnd pr1
        let myI  := bsTubeAdd pr1 (bsTubeMul88 56 trCm (bsTubeSub pr0End pr0))
        match bsPushPair1D vepLA myI p,
              bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 g pr1End pvEpLA) with
        | [], some gII1 => ihIn [] gII1
        | pH :: pT, some gII1 => ihIn (pH :: pT) gII1
        | _, none => ([], ([], 0))) zEp pairsAcc gIIAcc := by
  induction zEp generalizing pairsAcc gIIAcc with
  | nil => rfl
  | cons item tl ih =>
      rcases item with ⟨uepL, ⟨vepLA, pvEpLA⟩⟩
      dsimp only
      rw [bsTubeMul88Lin2_eq, bsTubeMul88Lin2_eq]
      cases bsPushPair1D vepLA _ pairsAcc <;>
        cases bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 gIIAcc _ pvEpLA) <;>
        try rfl
      · exact ih _ _
      · exact ih _ _

theorem bsL2D1OuterLoop56Pre44Fast_eq (s112 : BSSplit208) (intCmNum : BSInt) (trCm : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (pUBp : List BSPacked1D) (accT2d : List (List (List BSInt) × Nat)) (accGII : List (List BSInt × Nat)) :
    bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCm zEp pUBp accT2d accGII =
      bsL2D1OuterLoop56Pre44 s112 intCmNum trCm zEp pUBp accT2d accGII := by
  unfold bsL2D1OuterLoop56Pre44Fast bsL2D1OuterLoop56Pre44
  induction pUBp generalizing accT2d accGII with
  | nil => rfl
  | cons ubpK tl ih =>
      dsimp only
      rw [bsL2D1InnerFast_eq]
      rcases @List.rec (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D))
        (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → (List BSInt × Nat) →
                  List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
        (fun p g => (p, g))
        (fun (uepL, (vepLA, pvEpLA)) _ ihIn p g =>
          let prod := bsTubeMul44To88Pre s112 72 ubpK uepL
          let pr0  := bsPolyIntTube intCmNum 125 prod
          let pr1  := bsPolyIntTube intCmNum 125 (bsTubeMul88 72 trCm prod)
          let pr0End := bsTubeEvalAtEnd pr0
          let pr1End := bsTubeEvalAtEnd pr1
          let myI  := bsTubeAdd pr1 (bsTubeMul88 56 trCm (bsTubeSub pr0End pr0))
          match bsPushPair1D vepLA myI p,
                bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 g pr1End pvEpLA) with
          | [], some gII1 => ihIn [] gII1
          | pH :: pT, some gII1 => ihIn (pH :: pT) gII1
          | _, none => ([], ([], 0))) zEp [] ([], 0) with ⟨pairsL2, gIIOut⟩
      dsimp only
      cases bsForceTube2DOpt (bsOuterSum2D 56 56 pairsL2) <;>
        cases bsForceTube1DOpt gIIOut <;>
        try rfl
      exact ih _ _


/-! ### Section 3: Base-`B` Carry-Free Packing & `bsApplyHalfSum1ShotSafe_eq` -/

private theorem bsForceNatOpt_eq0 (n : Nat) : bsForceNatOpt n = some n :=
  bsForceNatOpt_eq n

private theorem fastPow_helper0 (b M s : Nat) :
    ((b ^ M) ^ M) ^ (s / (M * M)) * (b ^ M) ^ ((s / M) % M) * b ^ (s % M) = b ^ s := by
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  congr 1
  have h1 := Nat.div_add_mod (s / M) M
  have h2 := Nat.div_add_mod s M
  rw [Nat.div_div_eq_div_mul] at h1
  rw [← Nat.left_distrib, h1, h2]

private theorem bsFastPow2_eq_pow (s : Nat) : bsFastPow2 s = 2 ^ s := by
  have hGen : ∀ (p256 k65 : Nat), p256 = 2 ^ 256 → k65 = 256 * 256 →
      (if Nat.ble s 256 then Nat.pow 2 s
       else if Nat.blt s k65 then
         Nat.mul (Nat.pow p256 (Nat.div s 256)) (Nat.pow 2 (Nat.mod s 256))
       else
         Nat.mul (Nat.mul (Nat.pow (Nat.pow p256 256) (Nat.div s k65))
                          (Nat.pow p256 (Nat.mod (Nat.div s 256) 256)))
                 (Nat.pow 2 (Nat.mod s 256))) = 2 ^ s := by
    intro p256 k65 hp hk
    cases Nat.ble s 256
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.blt s k65
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hp, hk]; exact fastPow_helper0 2 256 s
      · simp only [↓reduceIte]
        rw [hp]; change (2 ^ 256) ^ (s / 256) * 2 ^ (s % 256) = 2 ^ s
        rw [← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
    · rfl
  exact hGen (Nat.pow 2 256) 65536 rfl (by decide)

private theorem bsNormPairList_id (xs : List (Nat × Nat)) : bsNormPairList xs = xs := by
  induction xs with
  | nil => rfl
  | cons p tl ih =>
      rcases p with ⟨a, b⟩
      change (match bsForceNatOpt a, bsForceNatOpt b with
              | some va, some vb => bsConsStrict (va, vb) (bsNormPairList tl)
              | _, _ => bsNormPairList tl) = (a, b) :: tl
      rw [bsForceNatOpt_eq0 a, bsForceNatOpt_eq0 b]
      dsimp only
      rw [bsConsStrict_eq0, ih]

private def packNat0 (B : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => d + B * packNat0 B ds

private def sumNat0 : List Nat → Nat
  | [] => 0
  | d :: ds => d + sumNat0 ds

private def getNat0 : List Nat → Nat → Nat
  | [], _ => 0
  | d :: _, 0 => d
  | _ :: ds, i + 1 => getNat0 ds i

private theorem getNat0_le_sumNat0 : ∀ (ds : List Nat) (i : Nat), getNat0 ds i ≤ sumNat0 ds
  | [], _ => Nat.zero_le 0
  | d :: ds, 0 => by dsimp [getNat0, sumNat0]; omega
  | d :: ds, i + 1 => by
      dsimp [getNat0, sumNat0]
      have := getNat0_le_sumNat0 ds i
      omega

private def DigitSum (B v s : Nat) : Prop :=
  ∃ ds : List Nat, v = packNat0 B ds ∧ sumNat0 ds ≤ s

private def AllMods (B v s : Nat) : Prop :=
  ∀ j : Nat, (v / B ^ j) % B ≤ s

private theorem DigitSum.mono {B v s1 s2 : Nat} (h : DigitSum B v s1) (hle : s1 ≤ s2) :
    DigitSum B v s2 := by
  rcases h with ⟨ds, hv, hs⟩
  exact ⟨ds, hv, Nat.le_trans hs hle⟩

private theorem DigitSum.zero (B : Nat) : DigitSum B 0 0 :=
  ⟨[], rfl, Nat.le_refl 0⟩

private def vecAddNat0 : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAddNat0 xs ys

private theorem packNat0_vecAddNat0 (B : Nat) :
    ∀ (xs ys : List Nat), packNat0 B (vecAddNat0 xs ys) = packNat0 B xs + packNat0 B ys
  | [], ys => by simp [vecAddNat0, packNat0]
  | x :: xs, [] => by simp [vecAddNat0, packNat0]
  | x :: xs, y :: ys => by
      dsimp [vecAddNat0, packNat0]
      rw [packNat0_vecAddNat0 B xs ys, Nat.left_distrib]
      omega

private theorem sumNat0_vecAddNat0 :
    ∀ (xs ys : List Nat), sumNat0 (vecAddNat0 xs ys) = sumNat0 xs + sumNat0 ys
  | [], ys => by simp [vecAddNat0, sumNat0]
  | x :: xs, [] => by simp [vecAddNat0, sumNat0]
  | x :: xs, y :: ys => by
      dsimp [vecAddNat0, sumNat0]
      rw [sumNat0_vecAddNat0 xs ys]; omega

private theorem packNat0_map_mul (B m : Nat) :
    ∀ (ds : List Nat), packNat0 B (List.map (fun x => m * x) ds) = m * packNat0 B ds
  | [] => by simp [packNat0]
  | d :: ds => by
      dsimp [List.map, packNat0]
      rw [packNat0_map_mul B m ds, Nat.left_distrib, ← Nat.mul_assoc, Nat.mul_comm B m, Nat.mul_assoc]

private theorem sumNat0_map_mul (m : Nat) :
    ∀ (ds : List Nat), sumNat0 (List.map (fun x => m * x) ds) = m * sumNat0 ds
  | [] => by simp [sumNat0]
  | d :: ds => by
      dsimp [List.map, sumNat0]
      rw [sumNat0_map_mul m ds, Nat.left_distrib]

private theorem packNat0_div_pow_mod {B : Nat} (hB : 0 < B) :
    ∀ (j : Nat) (ds : List Nat), sumNat0 ds < B →
      (packNat0 B ds / B ^ j) % B = getNat0 ds j
  | 0, [], _ => by simp [packNat0, getNat0, Nat.zero_mod]
  | 0, d :: ds, hlt => by
      dsimp [sumNat0] at hlt
      have hd : d < B := by omega
      dsimp [packNat0, getNat0]
      rw [Nat.div_one, Nat.mul_comm B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
  | j + 1, [], _ => by simp [packNat0, getNat0]
  | j + 1, d :: ds, hlt => by
      dsimp [sumNat0] at hlt
      have hd : d < B := by omega
      have hds : sumNat0 ds < B := by omega
      have hdiv1 : (d + B * packNat0 B ds) / B = packNat0 B ds := by
        rw [Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr hd),
          Nat.zero_add]
      dsimp [packNat0, getNat0]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv1]
      exact packNat0_div_pow_mod hB j ds hds

private theorem DigitSum.toAllMods {B v s : Nat} (h : DigitSum B v s) (hs : s < B) :
    AllMods B v s := by
  have hB : 0 < B := by omega
  rcases h with ⟨ds, rfl, hsum⟩
  intro j
  rw [packNat0_div_pow_mod hB j ds (Nat.lt_of_le_of_lt hsum hs)]
  exact Nat.le_trans (getNat0_le_sumNat0 ds j) hsum

private def mul2ZList0 (ds : List Nat) : List Nat :=
  vecAddNat0 (vecAddNat0 (0 :: ds) ds.tail) [0, ds.headD 0]

private theorem packNat0_mul2ZList0 {B : Nat} {ds : List Nat} (hlt : sumNat0 ds < B) :
    packNat0 B (mul2ZList0 ds) = bsMul2ZPacked B (packNat0 B ds) := by
  unfold mul2ZList0 bsMul2ZPacked
  rw [packNat0_vecAddNat0, packNat0_vecAddNat0]
  cases ds with
  | nil =>
      dsimp [packNat0, List.headD]
      change 0 = 0 * B + 0 / B + (0 % B) * B
      simp
  | cons d0 tl =>
      dsimp [sumNat0] at hlt
      have hd0 : d0 < B := by omega
      have hB : 0 < B := by omega
      have hmod : (d0 + B * packNat0 B tl) % B = d0 := by
        rw [Nat.mul_comm B, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd0]
      have hdiv : (d0 + B * packNat0 B tl) / B = packNat0 B tl := by
        rw [Nat.mul_comm B, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr hd0),
          Nat.zero_add]
      let X := d0 + B * packNat0 B tl
      change (0 + B * X) + packNat0 B tl + (0 + B * (d0 + B * 0)) =
        X * B + X / B + (X % B) * B
      have hXmod : X % B = d0 := hmod
      have hXdiv : X / B = packNat0 B tl := hdiv
      rw [hXmod, hXdiv]
      simp [Nat.mul_comm]

private theorem sumNat0_mul2ZList0 (ds : List Nat) :
    sumNat0 (mul2ZList0 ds) = 2 * sumNat0 ds := by
  unfold mul2ZList0
  rw [sumNat0_vecAddNat0, sumNat0_vecAddNat0]
  cases ds with
  | nil => simp [sumNat0, List.headD]
  | cons d0 tl => dsimp [sumNat0, List.tail, List.headD]; omega

private theorem div_mod_add_no_carry {B a b : Nat} (h : a % B + b % B < B) :
    (a + b) / B = a / B + b / B ∧ (a + b) % B = a % B + b % B := by
  have hB : 0 < B := by omega
  have ha := (Nat.div_add_mod a B).symm
  have hb := (Nat.div_add_mod b B).symm
  have hab : a + b = (a % B + b % B) + (a / B + b / B) * B := by
    conv => lhs; rw [ha, hb]
    rw [Nat.mul_comm B (a / B), Nat.mul_comm B (b / B), Nat.right_distrib]
    omega
  refine ⟨?_, ?_⟩
  · rw [hab, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr h), Nat.zero_add]
  · rw [hab, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem div_mod_mul_no_carry {B m a : Nat} (h : m * (a % B) < B) :
    (m * a) / B = m * (a / B) ∧ (m * a) % B = m * (a % B) := by
  have hB : 0 < B := by omega
  have ha := (Nat.div_add_mod a B).symm
  have hma : m * a = m * (a % B) + (m * (a / B)) * B := by
    conv => lhs; rw [ha]
    rw [Nat.left_distrib, Nat.mul_comm B (a / B), ← Nat.mul_assoc]
    omega
  refine ⟨?_, ?_⟩
  · rw [hma, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr h), Nat.zero_add]
  · rw [hma, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]

private theorem AllMods.zero {B a s : Nat} (h : AllMods B a s) : a % B ≤ s := by
  have := h 0; rw [Nat.pow_zero, Nat.div_one] at this; exact this

private theorem AllMods.div_pow_add {B a b s1 s2 : Nat}
    (ha : AllMods B a s1) (hb : AllMods B b s2) (hs : s1 + s2 < B) :
    ∀ j : Nat, (a + b) / B ^ j = a / B ^ j + b / B ^ j ∧
               ((a + b) / B ^ j) % B = (a / B ^ j) % B + (b / B ^ j) % B
  | 0 => by
      rw [Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one]
      have h0 : a % B + b % B < B := by have := ha.zero; have := hb.zero; omega
      exact ⟨rfl, (div_mod_add_no_carry h0).2⟩
  | j + 1 => by
      rcases AllMods.div_pow_add ha hb hs j with ⟨hdiv, _⟩
      have hj : (a / B ^ j) % B + (b / B ^ j) % B < B := by
        have := ha j; have := hb j; omega
      rcases div_mod_add_no_carry hj with ⟨hd1, _⟩
      have hdiv1 : (a + b) / B ^ (j + 1) = a / B ^ (j + 1) + b / B ^ (j + 1) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            ← Nat.div_div_eq_div_mul, hdiv, hd1]
      have hj1 : (a / B ^ (j + 1)) % B + (b / B ^ (j + 1)) % B < B := by
        have := ha (j + 1); have := hb (j + 1); omega
      exact ⟨hdiv1, by rw [hdiv1, (div_mod_add_no_carry hj1).2]⟩

private theorem AllMods.div_pow_mul {B m a s : Nat}
    (ha : AllMods B a s) (hs : m * s < B) :
    ∀ j : Nat, (m * a) / B ^ j = m * (a / B ^ j) ∧
               ((m * a) / B ^ j) % B = m * ((a / B ^ j) % B)
  | 0 => by
      rw [Nat.pow_zero, Nat.div_one, Nat.div_one]
      have h0 : m * (a % B) < B := by
        calc m * (a % B) ≤ m * s := Nat.mul_le_mul_left m ha.zero
          _ < B := hs
      exact ⟨rfl, (div_mod_mul_no_carry h0).2⟩
  | j + 1 => by
      rcases AllMods.div_pow_mul ha hs j with ⟨hdiv, _⟩
      have hj : m * ((a / B ^ j) % B) < B := by
        calc m * ((a / B ^ j) % B) ≤ m * s := Nat.mul_le_mul_left m (ha j)
          _ < B := hs
      rcases div_mod_mul_no_carry hj with ⟨hd1, _⟩
      have hdiv1 : (m * a) / B ^ (j + 1) = m * (a / B ^ (j + 1)) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv, hd1]
      have hj1 : m * ((a / B ^ (j + 1)) % B) < B := by
        calc m * ((a / B ^ (j + 1)) % B) ≤ m * s := Nat.mul_le_mul_left m (ha (j + 1))
          _ < B := hs
      exact ⟨hdiv1, by rw [hdiv1, (div_mod_mul_no_carry hj1).2]⟩

private theorem bsMul2ZPacked_zero (B : Nat) : bsMul2ZPacked B 0 = 0 := by
  unfold bsMul2ZPacked
  change 0 * B + 0 / B + (0 % B) * B = 0
  simp

private theorem bsMul2ZPacked_add {B a b s1 s2 : Nat}
    (ha : DigitSum B a s1) (hb : DigitSum B b s2) (hs : s1 + s2 < B) :
    bsMul2ZPacked B (a + b) = bsMul2ZPacked B a + bsMul2ZPacked B b := by
  have haM := ha.toAllMods (by omega)
  have hbM := hb.toAllMods (by omega)
  have h0 : a % B + b % B < B := by have := haM.zero; have := hbM.zero; omega
  rcases div_mod_add_no_carry h0 with ⟨hd, hm⟩
  unfold bsMul2ZPacked
  dsimp only
  change (a + b) * B + (a + b) / B + ((a + b) % B) * B =
    (a * B + a / B + (a % B) * B) + (b * B + b / B + (b % B) * B)
  rw [hd, hm, Nat.right_distrib, Nat.right_distrib]
  omega

private theorem bsMul2ZPacked_mul {B m a s : Nat}
    (ha : DigitSum B a s) (hs : m * s < B) :
    bsMul2ZPacked B (m * a) = m * bsMul2ZPacked B a := by
  by_cases hm0 : m = 0
  · subst hm0; simp [bsMul2ZPacked_zero]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hsB : s < B := by
      calc s = 1 * s := (Nat.one_mul s).symm
        _ ≤ m * s := Nat.mul_le_mul_right s hm_pos
        _ < B := hs
    have haM := ha.toAllMods hsB
    have h0 : m * (a % B) < B := by
      calc m * (a % B) ≤ m * s := Nat.mul_le_mul_left m haM.zero
        _ < B := hs
    rcases div_mod_mul_no_carry h0 with ⟨hd, hmd⟩
    unfold bsMul2ZPacked
    change (m * a) * B + (m * a) / B + ((m * a) % B) * B =
      m * (a * B + a / B + (a % B) * B)
    rw [hd, hmd, Nat.left_distrib, Nat.left_distrib, Nat.mul_assoc, Nat.mul_assoc]

/-! #### `AllMods` for `bsMkSaltUnit` and `bsUnpackPowSalted` (Zero Large-Numeral WHNF) -/

private theorem AllMods.push_digit {B acc sig C : Nat}
    (hacc : AllMods B acc C) (hsig : sig ≤ C) (hCB : C < B) :
    AllMods B (acc * B + sig) C := by
  have hB : 0 < B := by omega
  have hsig_lt : sig < B := Nat.lt_of_le_of_lt hsig hCB
  intro j
  cases j with
  | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsig_lt]
      exact hsig
  | succ k =>
      have hdiv1 : (acc * B + sig) / B = acc := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_zero_iff.mpr (Or.inr hsig_lt),
          Nat.zero_add]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv1]
      exact hacc k

private theorem natRec2_allMods {B M : Nat}
    (step : Nat → (Nat → Nat → Nat) → Nat → Nat → Nat)
    (hStep : ∀ n (ih : Nat → Nat → Nat) idx acc,
      (∀ i a, AllMods B a M → AllMods B (ih i a) M) →
      AllMods B acc M → AllMods B (step n ih idx acc) M) :
    ∀ k idx acc, AllMods B acc M →
      AllMods B (@Nat.rec (fun _ => Nat → Nat → Nat) (fun _ a => a) step k idx acc) M
  | 0, _, _, h => h
  | k + 1, idx, acc, h =>
      hStep k _ idx acc (fun i a ha => natRec2_allMods step hStep k i a ha) h

private theorem bsMkSaltUnit_allMods {B : Nat} (hB : 1073741789 < B) (maxSalt : Nat) :
    AllMods B (bsMkSaltUnit B maxSalt) 1073741789 := by
  delta bsMkSaltUnit
  apply natRec2_allMods
  · intro _ ih idx acc hih hacc
    have hBody : ∀ sig : Nat, sig ≤ 1073741789 →
        AllMods B (bsFoldlNat.match_1 (fun _ => Nat)
          (bsForceNatOpt (Nat.add (Nat.mul acc B) sig))
          (fun acc' => ih (Nat.add idx 1) acc') (fun _ => 0)) 1073741789 := by
      intro sig hsig
      rw [bsForceNatOpt_eq0]
      exact hih (Nat.add idx 1) (acc * B + sig) (hacc.push_digit hsig hB)
    exact hBody _ (Nat.succ_le_of_lt (Nat.mod_lt _ (by decide)))
  · intro _; simp [Nat.zero_mod]

private theorem bsMixSeed_le0 (a b : Nat) : bsMixSeed a b ≤ 1073741789 := by
  delta bsMixSeed
  exact Nat.succ_le_of_lt (Nat.mod_lt _ (by decide))

private theorem h_salt_prod_le_p64 : 1073741789 * 1073741789 ≤ bsP2_64 := by
  decide +kernel

private theorem h_modulus_lt_p64 : 1073741789 < bsP2_64 := by
  decide +kernel

/-! #### Exact `bsUnpack1DFast`, `bsUnpack1DBlock16`, `bsUnpackPowSalted` Digit Characterization -/

private def bsDiffDigit (dP dN : Nat) : BSInt :=
  if Nat.ble dN dP then bsMkPos (dP - dN) else bsMkNeg (dN - dP)

private theorem isNormBS_bsDiffDigit (dP dN : Nat) : IsNormBS (bsDiffDigit dP dN) := by
  unfold bsDiffDigit
  cases h : Nat.ble dN dP
  · dsimp [bsMkNeg]
    have hgt : dP < dN := by
      cases Nat.lt_or_ge dP dN with
      | inl hlt => exact hlt
      | inr hge => rw [Nat.ble_eq.mpr hge] at h; cases h
    have hne : Nat.beq (dN - dP) 0 = false := Bool.eq_false_iff.mpr (by simp; omega)
    rw [hne]
    cases hsub : dN - dP with
    | zero => omega
    | succ _ => trivial
  · trivial

private theorem toIntBS_bsDiffDigit (dP dN : Nat) :
    toIntBS (bsDiffDigit dP dN) = (dP : Int) - (dN : Int) := by
  unfold bsDiffDigit
  by_cases hle : dN ≤ dP
  · rw [Nat.ble_eq.mpr hle]; dsimp [bsMkPos]; rw [toIntBS_pos0]; omega
  · have hbf : Nat.ble dN dP = false := Bool.eq_false_iff.mpr (fun hc => hle (Nat.ble_eq.mp hc))
    rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [toIntBS_bsMkNeg0]; omega

private theorem natRec1_eq {α : Type} (z : α) (step1 step2 : α → α)
    (h : ∀ s, step1 s = step2 s) :
    ∀ m, @Nat.rec (fun _ => α) z (fun _ ih => step1 ih) m =
         @Nat.rec (fun _ => α) z (fun _ ih => step2 ih) m
  | 0 => rfl
  | m + 1 => by dsimp only; rw [natRec1_eq z step1 step2 h m, h]

private theorem bsUnpack1DFast_eq_range (B k nP0 nN0 : Nat) :
    bsUnpack1DFast B k nP0 nN0 =
      (List.range k).map (fun i => bsDiffDigit ((nP0 / B ^ i) % B) ((nN0 / B ^ i) % B)) := by
  let step (s : BSUnp1DSt) : BSUnp1DSt :=
    BSUnp1DSt.mk (s.pP / B) (s.pN / B) (bsDiffDigit (s.pP % B) (s.pN % B) :: s.acc)
  let recSt (m : Nat) : BSUnp1DSt :=
    @Nat.rec (fun _ => BSUnp1DSt) (BSUnp1DSt.mk nP0 nN0 []) (fun _ ih => step ih) m
  have hSpec : ∀ (m : Nat),
      (recSt m).pP = nP0 / B ^ m ∧
      (recSt m).pN = nN0 / B ^ m ∧
      (recSt m).acc.reverse =
        (List.range m).map (fun i => bsDiffDigit ((nP0 / B ^ i) % B) ((nN0 / B ^ i) % B)) := by
    intro m; induction m with
    | zero =>
        change nP0 = nP0 / B ^ 0 ∧ nN0 = nN0 / B ^ 0 ∧ ([] : List BSInt).reverse = _
        simp
    | succ m ih =>
        rcases ih with ⟨hpP, hpN, hacc⟩
        change (step (recSt m)).pP = _ ∧ (step (recSt m)).pN = _ ∧ (step (recSt m)).acc.reverse = _
        dsimp only [step]
        refine ⟨by rw [hpP, Nat.div_div_eq_div_mul, ← Nat.pow_succ],
                by rw [hpN, Nat.div_div_eq_div_mul, ← Nat.pow_succ], ?_⟩
        rw [List.reverse_cons, hacc, List.range_succ, List.map_append, List.map_singleton, hpP, hpN]
  have hMain : ∀ (f : BSUnp1DSt → List BSInt),
      (∀ s, f s = bsRevPlain s.acc []) →
      bsUnpack1DFast B k nP0 nN0 = f (recSt k) := by
    intro f hf
    delta bsUnpack1DFast
    have hR : @Nat.rec (fun _ => BSUnp1DSt) (BSUnp1DSt.mk nP0 nN0 [])
        (fun _ ih =>
          match ih with
          | BSUnp1DSt.mk nP nN acc =>
              match bsForceNatOpt (Nat.div nP B), bsForceNatOpt (Nat.mod nP B),
                    bsForceNatOpt (Nat.div nN B), bsForceNatOpt (Nat.mod nN B) with
              | some hiP, some loP, some hiN, some loN =>
                  match Nat.ble loN loP with
                  | true =>
                      match bsMkPos (Nat.sub loP loN) with
                      | .pos v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.pos v) acc)
                      | .neg v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.neg v) acc)
                  | false =>
                      match bsMkNeg (Nat.sub loN loP) with
                      | .pos v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.pos v) acc)
                      | .neg v => BSUnp1DSt.mk hiP hiN (bsConsStrict (.neg v) acc)
              | _, _, _, _ => BSUnp1DSt.mk 0 0 []) k = recSt k := by
      apply natRec1_eq
      intro s; rcases s with ⟨nP, nN, acc⟩
      dsimp only [step]
      rw [bsForceNatOpt_eq0, bsForceNatOpt_eq0, bsForceNatOpt_eq0, bsForceNatOpt_eq0]
      dsimp only [bsDiffDigit]
      cases Nat.ble (Nat.mod nN B) (Nat.mod nP B)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases bsMkNeg (Nat.sub (Nat.mod nN B) (Nat.mod nP B)) <;> (dsimp only; rw [bsConsStrict_eq0]; rfl)
      · simp only [↓reduceIte]
        cases bsMkPos (Nat.sub (Nat.mod nP B) (Nat.mod nN B)) <;> (dsimp only; rw [bsConsStrict_eq0]; rfl)
    exact Eq.trans (congrArg (fun st => match st with | BSUnp1DSt.mk _ _ ac => bsRevPlain ac []) hR)
                   (by rcases recSt k with ⟨p1, p2, ac⟩; exact (hf (BSUnp1DSt.mk p1 p2 ac)).symm)
  rw [hMain (fun s => bsRevPlain s.acc []) (fun _ => rfl), bsRevPlain_eq0, List.append_nil]
  exact (hSpec k).2.2

private theorem mod_pow16_div_mod0 {B j : Nat} (hj : j < 16) (n : Nat) :
    ((n % B ^ 16) / B ^ j) % B = (n / B ^ j) % B := by
  by_cases hB : B = 0
  · subst hB
    have h16 : (0 : Nat) ^ 16 = 0 := rfl
    rw [h16]; cases j <;> simp [Nat.mod_zero]
  · have hBpos : 0 < B := Nat.pos_of_ne_zero hB
    have h16 : 16 = j + (1 + (15 - j)) := by omega
    have hpow : B ^ 16 = B ^ j * (B * B ^ (15 - j)) := by
      rw [h16, Nat.pow_add, Nat.pow_add, Nat.pow_one]
    have hdecomp := (Nat.div_add_mod n (B ^ 16)).symm
    conv => rhs; rw [hdecomp, hpow]
    have hBjPos : 0 < B ^ j := Nat.pow_pos hBpos
    let Q := n / (B ^ j * (B * B ^ (15 - j)))
    let R := n % (B ^ j * (B * B ^ (15 - j)))
    change ((n % B ^ 16) / B ^ j) % B = ((B ^ j * (B * B ^ (15 - j)) * Q + R) / B ^ j) % B
    have hcomm : B ^ j * (B * B ^ (15 - j)) * Q + R = R + ((B * B ^ (15 - j)) * Q) * B ^ j := by
      rw [Nat.add_comm]; congr 1; rw [Nat.mul_assoc, Nat.mul_comm (B ^ j), Nat.mul_assoc]
    rw [hcomm, Nat.add_mul_div_right _ _ hBjPos, Nat.mul_assoc B, Nat.add_mul_mod_self_left]
    dsimp only [R]; rw [← hpow]

private theorem bsRevStrict_eq0 (xs acc : List BSInt) :
    bsRevStrict xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
      change bsRevStrict tl (bsConsStrict x acc) = (x :: tl).reverse ++ acc
      rw [bsConsStrict_eq0, ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl

private theorem bsUnpack1DBlock16_eq_gen (B B16 k nP0 nN0 : Nat) (hB16 : B16 = B ^ 16) :
    bsUnpack1DBlock16 B B16 k nP0 nN0 = bsUnpack1DFast B k nP0 nN0 := by
  delta bsUnpack1DBlock16
  by_cases hle : k ≤ 16
  · rw [Nat.ble_eq.mpr hle]; rfl
  · have hbf : Nat.ble k 16 = false := Bool.eq_false_iff.mpr (fun hc => hle (Nat.ble_eq.mp hc))
    rw [hbf]
    change (match @Nat.rec (fun _ => BSUnpBlk16St) (BSUnpBlk16St.mk k nP0 nN0 []) _ (bsCeilDiv k 16) with
            | BSUnpBlk16St.mk _ _ _ acc => bsRevPlain acc []) = _
    let stepB (s : BSUnpBlk16St) : BSUnpBlk16St :=
      if s.rem = 0 then BSUnpBlk16St.mk 0 0 0 s.acc
      else
        let take := if Nat.ble s.rem 16 then s.rem else 16
        BSUnpBlk16St.mk (s.rem - take) (s.pP / B16) (s.pN / B16)
          ((bsUnpack1DFast B take (s.pP % B16) (s.pN % B16)).reverse ++ s.acc)
    let recB (b : Nat) : BSUnpBlk16St :=
      @Nat.rec (fun _ => BSUnpBlk16St) (BSUnpBlk16St.mk k nP0 nN0 []) (fun _ ih => stepB ih) b
    have hRecEq : @Nat.rec (fun _ => BSUnpBlk16St) (BSUnpBlk16St.mk k nP0 nN0 [])
        (fun _ ih =>
          match ih with
          | BSUnpBlk16St.mk rem nP nN acc =>
              match Nat.beq rem 0 with
              | true => BSUnpBlk16St.mk 0 0 0 acc
              | false =>
                  let take := if Nat.ble rem 16 then rem else 16
                  match bsForceNatOpt (Nat.sub rem take),
                        bsForceNatOpt (Nat.div nP B16), bsForceNatOpt (Nat.mod nP B16),
                        bsForceNatOpt (Nat.div nN B16), bsForceNatOpt (Nat.mod nN B16) with
                  | some rem', some hiP, some loP, some hiN, some loN =>
                      let chunk := bsUnpack1DFast B take loP loN
                      BSUnpBlk16St.mk rem' hiP hiN (bsRevStrict chunk acc)
                  | _, _, _, _, _ => BSUnpBlk16St.mk 0 0 0 []) (bsCeilDiv k 16) =
        recB (bsCeilDiv k 16) := by
      apply natRec1_eq
      intro s; rcases s with ⟨rem, nP, nN, acc⟩
      dsimp only [stepB]
      by_cases hr0 : rem = 0
      · subst hr0; rfl
      · have hrb : Nat.beq rem 0 = false := Bool.eq_false_iff.mpr (fun hc => hr0 (Nat.beq_eq.mp hc))
        simp only [hr0, ↓reduceIte]
        rw [hrb]; dsimp only
        rw [bsForceNatOpt_eq0, bsForceNatOpt_eq0, bsForceNatOpt_eq0, bsForceNatOpt_eq0, bsForceNatOpt_eq0]
        dsimp only
        rw [bsRevStrict_eq0]; rfl
    have hSpec : ∀ (b : Nat),
        (recB b).rem = k - min k (16 * b) ∧
        ((recB b).rem > 0 → (recB b).pP = nP0 / B ^ min k (16 * b) ∧
                            (recB b).pN = nN0 / B ^ min k (16 * b)) ∧
        (recB b).acc.reverse =
          (List.range (min k (16 * b))).map (fun i => bsDiffDigit ((nP0 / B ^ i) % B) ((nN0 / B ^ i) % B)) := by
      intro b; induction b with
      | zero =>
          have hm0 : min k (16 * 0) = 0 := Nat.min_eq_right (Nat.zero_le k)
          have h0rem : (recB 0).rem = k := rfl
          have h0pP : (recB 0).pP = nP0 := rfl
          have h0pN : (recB 0).pN = nN0 := rfl
          have h0ac : (recB 0).acc = [] := rfl
          rw [h0rem, h0pP, h0pN, h0ac, hm0]
          exact ⟨by omega, fun _ => ⟨by simp, by simp⟩, rfl⟩
      | succ b ih =>
          rcases ih with ⟨hrem, hpPN, hacc⟩
          let st := recB b
          let done := min k (16 * b)
          have hrem' : st.rem = k - done := hrem
          change (stepB st).rem = k - min k (16 * (b + 1)) ∧
            ((stepB st).rem > 0 → (stepB st).pP = nP0 / B ^ min k (16 * (b + 1)) ∧
                                  (stepB st).pN = nN0 / B ^ min k (16 * (b + 1))) ∧
            (stepB st).acc.reverse =
              (List.range (min k (16 * (b + 1)))).map (fun i => bsDiffDigit ((nP0 / B ^ i) % B) ((nN0 / B ^ i) % B))
          dsimp only [stepB]
          by_cases hr0 : st.rem = 0
          · have hnd : min k (16 * (b + 1)) = done := by dsimp [done] at hrem' ⊢; omega
            simp only [hr0, ↓reduceIte, hnd]
            exact ⟨by omega, fun h => by omega, hacc⟩
          · simp only [hr0, ↓reduceIte]
            rcases hpPN (Nat.pos_of_ne_zero hr0) with ⟨hpP, hpN⟩
            let take := if Nat.ble st.rem 16 then st.rem else 16
            have htv : take = min st.rem 16 := by
              dsimp [take]
              by_cases hs16 : st.rem ≤ 16
              · rw [Nat.ble_eq.mpr hs16]; simp [Nat.min_eq_left hs16]
              · have hf : Nat.ble st.rem 16 = false := Bool.eq_false_iff.mpr (fun hc => hs16 (Nat.ble_eq.mp hc))
                rw [hf]; simp; omega
            have hnd : min k (16 * (b + 1)) = done + take := by
              change min k (16 * (b + 1)) = min k (16 * b) + take
              dsimp [done] at hrem'
              omega
            change st.rem - take = k - min k (16 * (b + 1)) ∧
              (st.rem - take > 0 → st.pP / B16 = nP0 / B ^ min k (16 * (b + 1)) ∧
                                   st.pN / B16 = nN0 / B ^ min k (16 * (b + 1))) ∧
              ((bsUnpack1DFast B take (st.pP % B16) (st.pN % B16)).reverse ++ st.acc).reverse = _
            rw [hnd]
            refine ⟨by dsimp [done] at hrem' ⊢; omega, fun hpos => ?_, ?_⟩
            · have ht16 : take = 16 := by omega
              dsimp only [done]; rw [hB16, ht16, hpP, hpN, Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add]
              exact ⟨rfl, rfl⟩
            · rw [List.reverse_append, List.reverse_reverse, hacc, List.range_add,
                  List.map_append, List.map_map, bsUnpack1DFast_eq_range]
              congr 1
              apply List.map_congr_left
              intro j hj
              have hj16 : j < 16 := by have := List.mem_range.mp hj; omega
              dsimp only [Function.comp, done]
              rw [hB16, mod_pow16_div_mod0 hj16, mod_pow16_div_mod0 hj16, hpP, hpN,
                  Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_add]
    have hOut := congrArg (fun st => match st with | BSUnpBlk16St.mk _ _ _ ac => bsRevPlain ac []) hRecEq
    refine Eq.trans hOut ?_
    have hsp := (hSpec (bsCeilDiv k 16)).2.2
    have hmin : min k (16 * bsCeilDiv k 16) = k := by
      unfold bsCeilDiv
      have : k ≤ 16 * ((k + 16 - 1) / 16) := by omega
      exact Nat.min_eq_left this
    rw [hmin] at hsp
    rcases hRB : recB (bsCeilDiv k 16) with ⟨r1, r2, r3, ac⟩
    dsimp only
    rw [bsRevPlain_eq0, List.append_nil]
    rw [hRB] at hsp
    rw [hsp, ← bsUnpack1DFast_eq_range]

private theorem bsMkSplitPowCapOpt_eq (B maxSalt : Nat) :
    bsMkSplitPowCapOpt B maxSalt =
      some (BSSplit208.mk B (Nat.pow B 16) maxSalt (bsMkSaltUnit B maxSalt)) := by
  unfold bsMkSplitPowCapOpt fOptBind
  rw [bsForceNatOpt_eq0 B]; dsimp only
  rw [bsForceNatOpt_eq0 (Nat.pow B 16)]; dsimp only
  rw [bsForceNatOpt_eq0 maxSalt]; dsimp only
  rw [bsForceNatOpt_eq0 (bsMkSaltUnit B maxSalt)]

private theorem bsUnpackPowSalted_eq_fast {B maxSalt : Nat} (hB : 1073741789 < B)
    {s : BSSplit208} (hs : bsMkSplitPowCapOpt B maxSalt = some s)
    {nP nN cap : Nat} (hP : AllMods B nP cap) (hN : AllMods B nN cap)
    (canSalt : Bool) (seed k : Nat)
    (hSalt : canSalt = true → cap + bsP2_64 < B ∧ seed ≤ 1073741789) :
    bsUnpackPowSalted s canSalt seed k nP nN = bsUnpack1DFast B k nP nN := by
  rw [bsMkSplitPowCapOpt_eq] at hs
  injection hs with hsEq; subst hsEq
  unfold bsUnpackPowSalted fOptBind
  dsimp only
  rw [bsForceNatOpt_eq0 B, bsForceNatOpt_eq0 (Nat.pow B 16)]
  dsimp only
  cases hc : (canSalt && Nat.ble k maxSalt)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact bsUnpack1DBlock16_eq_gen B (Nat.pow B 16) k nP nN rfl
  · simp only [↓reduceIte]
    have hcs : canSalt = true := (Bool.and_eq_true _ _).mp hc |>.1
    rcases hSalt hcs with ⟨hcap64, hseed⟩
    rw [bsForceNatOpt_eq0]; dsimp only
    rw [bsForceNatOpt_eq0]; dsimp only
    rw [bsForceNatOpt_eq0]; dsimp only
    rw [bsUnpack1DBlock16_eq_gen B (Nat.pow B 16) k _ _ rfl,
        bsUnpack1DFast_eq_range, bsUnpack1DFast_eq_range]
    apply List.map_congr_left
    intro i _
    have hSaltM := bsMkSaltUnit_allMods hB maxSalt
    have hMaskCap : seed * 1073741789 ≤ bsP2_64 :=
      Nat.le_trans (Nat.mul_le_mul_right _ hseed) h_salt_prod_le_p64
    have hMaskLt : seed * 1073741789 < B :=
      Nat.lt_of_le_of_lt hMaskCap (Nat.lt_of_le_of_lt (Nat.le_add_left _ cap) hcap64)
    have hMaskAll : AllMods B (seed * bsMkSaltUnit B maxSalt) (seed * 1073741789) := by
      intro j; rw [(AllMods.div_pow_mul hSaltM hMaskLt j).2]
      exact Nat.mul_le_mul_left seed (hSaltM j)
    have hSumLt : cap + seed * 1073741789 < B :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hMaskCap cap) hcap64
    change bsDiffDigit (((nP + seed * bsMkSaltUnit B maxSalt) / B ^ i) % B) (((nN + seed * bsMkSaltUnit B maxSalt) / B ^ i) % B) = _
    rw [(AllMods.div_pow_add hP hMaskAll hSumLt i).2,
        (AllMods.div_pow_add hN hMaskAll hSumLt i).2]
    let dP := (nP / B ^ i) % B
    let dN := (nN / B ^ i) % B
    let dM := ((seed * bsMkSaltUnit B maxSalt) / B ^ i) % B
    change bsDiffDigit (dP + dM) (dN + dM) = bsDiffDigit dP dN
    apply eq_of_isNormBS_toIntBS (isNormBS_bsDiffDigit _ _) (isNormBS_bsDiffDigit _ _)
    rw [toIntBS_bsDiffDigit, toIntBS_bsDiffDigit]; omega

private theorem bsDiffDigit_double (dP dN : Nat) :
    bsDiffDigit (2 * dP) (2 * dN) = bsNorm (bsMul (BSInt.pos 2) (bsDiffDigit dP dN)) := by
  apply eq_of_isNormBS_toIntBS (isNormBS_bsDiffDigit _ _) (isNormBS_bsNorm _)
  rw [toIntBS_bsNorm0, toIntBS_bsMul0, toIntBS_pos0, toIntBS_bsDiffDigit, toIntBS_bsDiffDigit]
  omega

/-! #### 2x Cancelation in `bsTakeDivTailL1Gen`, `bsL1`, and `bsCeilDiv` -/

private theorem div_2x_plus_1 {X S : Nat} (hS : 0 < S) :
    (2 * X + 1) / (2 * S) = X / S := by
  have h2S : 0 < 2 * S := by omega
  have hX := (Nat.div_add_mod X S).symm
  have hlt : 2 * (X % S) + 1 < 2 * S := by have := Nat.mod_lt X hS; omega
  have hEq : 2 * X + 1 = (2 * (X % S) + 1) + (X / S) * (2 * S) := by
    conv => lhs; rw [hX]
    rw [Nat.left_distrib]
    have : 2 * (S * (X / S)) = (X / S) * (2 * S) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (2 * S) (X / S)]
    omega
  rw [hEq, Nat.add_mul_div_right _ _ h2S, Nat.div_eq_zero_iff.mpr (Or.inr hlt), Nat.zero_add]

private theorem bsCeilDiv_double (R S : Nat) (hS : 0 < S) :
    bsCeilDiv (2 * R) (2 * S) = bsCeilDiv R S := by
  unfold bsCeilDiv
  change (2 * R + 2 * S - 1) / (2 * S) = (R + S - 1) / S
  have hnum : 2 * R + 2 * S - 1 = 2 * (R + S - 1) + 1 := by omega
  rw [hnum, div_2x_plus_1 hS]

private theorem bsL1_map_double (xs : List BSInt) :
    bsL1 (xs.map (fun x => bsNorm (bsMul (BSInt.pos 2) x))) = 2 * bsL1 xs := by
  let loop := @List.rec BSInt (fun _ => Nat → Nat) (fun a => a)
    (fun x _ ih a =>
      match bsForceNatOpt (Nat.add a (bsMag x)) with
      | some a' => ih a'
      | none => 0)
  have hS : ∀ z ztl acc, loop (z :: ztl) acc = loop ztl (acc + bsMag z) := by
    intro z ztl acc; change (match bsForceNatOpt (Nat.add acc (bsMag z)) with | some a' => loop ztl a' | none => 0) = _
    rw [bsForceNatOpt_eq0]; rfl
  have hLoop : ∀ (zs : List BSInt) (a : Nat), loop zs a = a + loop zs 0 := by
    intro zs; induction zs with
    | nil => intro a; exact (Nat.add_zero a).symm
    | cons z ztl ih =>
        intro a; rw [hS z ztl a, hS z ztl 0, Nat.zero_add, ih (a + bsMag z), ih (bsMag z), Nat.add_assoc]
  have hMag2 : ∀ x : BSInt, bsMag (bsNorm (bsMul (BSInt.pos 2) x)) = 2 * bsMag x := by
    intro x
    cases x with
    | pos n => rfl
    | neg n =>
        cases n with
        | zero => rfl
        | succ m =>
            have hk : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
            change bsMag (bsNorm (bsNormNeg (2 * (m + 1)))) = 2 * (m + 1)
            rw [hk]; rfl
  change loop (xs.map (fun x => bsNorm (bsMul (BSInt.pos 2) x))) 0 = 2 * loop xs 0
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      rw [List.map_cons]
      have h1 : loop (bsNorm (bsMul (BSInt.pos 2) x) :: tl.map (fun y => bsNorm (bsMul (BSInt.pos 2) y))) 0 =
          bsMag (bsNorm (bsMul (BSInt.pos 2) x)) + loop (tl.map (fun y => bsNorm (bsMul (BSInt.pos 2) y))) 0 := by
        rw [hS, Nat.zero_add, hLoop]
      have h2 : loop (x :: tl) 0 = bsMag x + loop tl 0 := by
        rw [hS, Nat.zero_add, hLoop]
      rw [h1, h2, hMag2, ih]; omega

private theorem bsTakeDivTailL1Gen_double (S : Nat) (hS : 0 < S) :
    ∀ (cs : List BSInt) (k : Nat) (accLo : List BSInt) (remAcc : Nat),
      bsTakeDivTailL1Gen (2 * S) k (cs.map (fun x => bsNorm (bsMul (BSInt.pos 2) x))) accLo (2 * remAcc) =
        let r := bsTakeDivTailL1Gen S k cs accLo remAcc
        (r.1, 2 * r.2)
  | [], k, accLo, remAcc => rfl
  | x :: cs, k, accLo, remAcc => by
      rw [List.map_cons]
      let x2 := bsNorm (bsMul (BSInt.pos 2) x)
      have hStepL : ∀ sc kk (y : BSInt) ys ac rm,
          bsTakeDivTailL1Gen sc kk (y :: ys) ac rm =
            match Nat.beq kk 0 with
            | true => (bsRevPlain ac [], rm + bsL1 (y :: ys))
            | false =>
                let k' := kk - 1
                match y with
                | .pos m =>
                    let q := m / sc
                    let rem' := rm + m % sc
                    bsTakeDivTailL1Gen sc k' ys (bsMkPos q :: ac) rem'
                | .neg m =>
                    match Nat.beq m 0 with
                    | true => bsTakeDivTailL1Gen sc k' ys (BSInt.pos 0 :: ac) rm
                    | false =>
                        let q := (m + sc - 1) / sc
                        let rem' := rm + (q * sc - m)
                        bsTakeDivTailL1Gen sc k' ys (bsMkNeg q :: ac) rem' := by
        intro sc kk y ys ac rm
        change (match Nat.beq kk 0 with
                | true => (bsRevPlain ac [], Nat.add rm (bsL1 (y :: ys)))
                | false =>
                    let k' := Nat.sub kk 1
                    match y with
                    | .pos a =>
                        let q := Nat.div a sc
                        match bsMkPos q, bsForceNatOpt (Nat.add rm (Nat.mod a sc)) with
                        | .pos v, some rem' => bsTakeDivTailL1Gen sc k' ys (bsConsStrict (.pos v) ac) rem'
                        | _, _ => ([], 0)
                    | .neg a =>
                        match Nat.beq a 0 with
                        | true => bsTakeDivTailL1Gen sc k' ys (bsConsStrict (.pos 0) ac) rm
                        | false =>
                            let q := Nat.div (Nat.sub (Nat.add a sc) 1) sc
                            match bsMkNeg q, bsForceNatOpt (Nat.add rm (Nat.sub (Nat.mul q sc) a)) with
                            | .pos v, some rem' => bsTakeDivTailL1Gen sc k' ys (bsConsStrict (.pos v) ac) rem'
                            | .neg v, some rem' => bsTakeDivTailL1Gen sc k' ys (bsConsStrict (.neg v) ac) rem'
                            | _, _ => ([], 0)) = _
        cases Nat.beq kk 0
        · dsimp only
          cases y with
          | pos m =>
              (try dsimp only); rw [bsMkPos_eq, bsForceNatOpt_eq0]; dsimp only; rw [bsConsStrict_eq0]; rfl
          | neg m =>
              (try dsimp only)
              cases Nat.beq m 0
              · rw [bsForceNatOpt_eq0]; (try dsimp only)
                cases bsMkNeg ((m + sc - 1) / sc) <;> ((try dsimp only); rw [bsConsStrict_eq0]; rfl)
              · rw [bsConsStrict_eq0]; rfl
        · rfl
      rw [hStepL (2 * S) k x2, hStepL S k x]
      cases hk : Nat.beq k 0
      · dsimp only
        cases x with
        | pos m =>
            have hx2 : x2 = BSInt.pos (2 * m) := rfl
            rw [hx2]; dsimp only
            have hq : (2 * m) / (2 * S) = m / S := Nat.mul_div_mul_left m S (by decide)
            have hm : (2 * m) % (2 * S) = 2 * (m % S) := Nat.mul_mod_mul_left 2 m S
            rw [hq, hm, show 2 * remAcc + 2 * (m % S) = 2 * (remAcc + m % S) by omega]
            exact bsTakeDivTailL1Gen_double S hS cs (k - 1) _ _
        | neg m =>
            cases m with
            | zero =>
                have hx2 : x2 = BSInt.pos 0 := rfl
                rw [hx2]; dsimp only
                have hq0 : 0 / (2 * S) = 0 := Nat.zero_div _
                have hm0 : 0 % (2 * S) = 0 := Nat.zero_mod _
                rw [hq0, hm0, Nat.add_zero]
                exact bsTakeDivTailL1Gen_double S hS cs (k - 1) (BSInt.pos 0 :: accLo) remAcc
            | succ m' =>
                have hne1 : Nat.beq (2 * (m' + 1)) 0 = false := Bool.eq_false_iff.mpr (by simp)
                have hne2 : Nat.beq (m' + 1) 0 = false := Bool.eq_false_iff.mpr (by simp)
                have hx2 : x2 = BSInt.neg (2 * (m' + 1)) := by
                  dsimp [x2, bsMul, bsNormNeg]
                  change bsNorm (if Nat.beq (2 * (m' + 1)) 0 then BSInt.pos 0 else BSInt.neg (2 * (m' + 1))) = _
                  rw [hne1]; rfl
                rw [hx2]; dsimp only; rw [hne1, hne2]; dsimp only
                have hnum : 2 * (m' + 1) + 2 * S - 1 = 2 * (m' + 1 + S - 1) + 1 := by omega
                have hq : (2 * (m' + 1) + 2 * S - 1) / (2 * S) = (m' + 1 + S - 1) / S := by
                  rw [hnum, div_2x_plus_1 hS]
                rw [hq]
                let q := (m' + 1 + S - 1) / S
                have hrem : 2 * remAcc + (q * (2 * S) - 2 * (m' + 1)) = 2 * (remAcc + (q * S - (m' + 1))) := by
                  have hqm : q * (2 * S) = 2 * (q * S) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2, Nat.mul_assoc]
                  omega
                rw [hrem]
                exact bsTakeDivTailL1Gen_double S hS cs (k - 1) (bsMkNeg q :: accLo) _
      · dsimp only
        have hmc : x2 :: cs.map (fun y => bsNorm (bsMul (BSInt.pos 2) y)) = (x :: cs).map (fun y => bsNorm (bsMul (BSInt.pos 2) y)) := rfl
        rw [hmc, bsL1_map_double]; congr 1; omega

private theorem bsTruncHalfSumDirect_double (rKeep cKeep S : Nat) (hS : 0 < S) :
    ∀ (rs : List (List BSInt)) (i : Nat) (accM : List (List BSInt)) (remL1 : Nat),
      bsTruncHalfSumDirect rKeep cKeep (2 * S) i
        (rs.map (List.map (fun x => bsNorm (bsMul (BSInt.pos 2) x)))) accM (2 * remL1) =
      let r := bsTruncHalfSumDirect rKeep cKeep S i rs accM remL1
      (r.1, 2 * r.2)
  | [], i, accM, remL1 => rfl
  | rowHi :: rs, i, accM, remL1 => by
      rw [List.map_cons]
      have hStep : ∀ sc r (tl : List (List BSInt)) ii ac rm,
          bsTruncHalfSumDirect rKeep cKeep sc ii (r :: tl) ac rm =
            match Nat.ble rKeep ii with
            | false =>
                match bsTakeDivTailL1Gen sc cKeep r [] 0 with
                | (rowLoRaw, remRow) =>
                    bsTruncHalfSumDirect rKeep cKeep sc (ii + 1) tl (bsPadTake cKeep rowLoRaw :: ac) (rm + remRow)
            | true =>
                bsTruncHalfSumDirect rKeep cKeep sc (ii + 1) tl ac (rm + bsL1 r) := by
        intro sc r tl ii ac rm; rfl
      rw [hStep (2 * S), hStep S]
      cases Nat.ble rKeep i
      · dsimp only
        have hT := bsTakeDivTailL1Gen_double S hS rowHi cKeep [] 0
        rw [Nat.mul_zero] at hT
        rw [hT]
        rcases bsTakeDivTailL1Gen S cKeep rowHi [] 0 with ⟨rowLoRaw, remRow⟩
        dsimp only
        rw [show 2 * remL1 + 2 * remRow = 2 * (remL1 + remRow) by omega]
        exact bsTruncHalfSumDirect_double rKeep cKeep S hS rs (i + 1) _ _
      · dsimp only
        rw [bsL1_map_double, show 2 * remL1 + 2 * bsL1 rowHi = 2 * (remL1 + bsL1 rowHi) by omega]
        exact bsTruncHalfSumDirect_double rKeep cKeep S hS rs (i + 1) accM _

/-! #### Exact Clenshaw (`bsHSClenshawLoop`) = `2 * bsHSAccumBasisChecked` Equivalence -/

private def getPair0 : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | r :: _, 0 => r
  | _ :: rs, i + 1 => getPair0 rs i

private def NoTrailingZeroPair : List (Nat × Nat) → Prop
  | [] => True
  | p :: tl => NoTrailingZeroPair tl ∧ (tl = [] → p ≠ (0, 0))

private theorem eq_of_getPair0 :
    ∀ {xs ys : List (Nat × Nat)},
      NoTrailingZeroPair xs → NoTrailingZeroPair ys →
      (∀ i, getPair0 xs i = getPair0 ys i) → xs = ys
  | [], [], _, _, _ => rfl
  | p :: xs, [], hxs, _, h => by
      have hp0 : p = (0, 0) := h 0
      subst hp0
      have hxsNil : xs = [] := @eq_of_getPair0 xs [] hxs.1 trivial (fun i => h (i + 1))
      exact False.elim (hxs.2 hxsNil rfl)
  | [], q :: ys, _, hys, h => by
      have hq0 : q = (0, 0) := (h 0).symm
      subst hq0
      have hysNil : ys = [] := (@eq_of_getPair0 [] ys trivial hys.1 (fun i => h (i + 1))).symm
      exact False.elim (hys.2 hysNil rfl)
  | p :: xs, q :: ys, hxs, hys, h => by
      rw [show p = q from h 0, eq_of_getPair0 hxs.1 hys.1 (fun i => h (i + 1))]

private theorem noTrailingZeroPair_map2x :
    ∀ {xs : List (Nat × Nat)}, NoTrailingZeroPair xs →
      NoTrailingZeroPair (xs.map (fun z => (2 * z.1, 2 * z.2)))
  | [], _ => trivial
  | (a, b) :: tl, ⟨htl, hlast⟩ => by
      refine ⟨noTrailingZeroPair_map2x htl, fun hnil h0 => ?_⟩
      have htlNil : tl = [] := by cases tl <;> simp at hnil; rfl
      apply hlast htlNil
      injection h0 with ha hb
      have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0; rfl

private theorem getPair0_map2x (xs : List (Nat × Nat)) (i : Nat) :
    getPair0 (xs.map (fun z => (2 * z.1, 2 * z.2))) i =
      (2 * (getPair0 xs i).1, 2 * (getPair0 xs i).2) := by
  induction xs generalizing i with
  | nil => simp [getPair0]
  | cons p tl ih =>
      cases i with
      | zero => rfl
      | succ j => exact ih j

private def pAdd0 (a b : Nat × Nat) : Nat × Nat :=
  (a.1 + b.1, a.2 + b.2)

private def seqMul2X (f : Nat → Nat × Nat) : Nat → Nat × Nat
  | 0 => f 1
  | 1 => pAdd0 (2 * (f 0).1, 2 * (f 0).2) (f 2)
  | i + 2 => pAdd0 (f (i + 1)) (f (i + 3))

private def seqOp (B : Nat) (f : Nat → Nat × Nat) (i : Nat) : Nat × Nat :=
  ((seqMul2X f i).1 + bsMul2ZPacked B (f i).1,
   (seqMul2X f i).2 + bsMul2ZPacked B (f i).2)

private def seqSwap4 (g : Nat → Nat × Nat) (i : Nat) : Nat × Nat :=
  (4 * (g i).2, 4 * (g i).1)

private theorem bsHS2XStep_eq (rest : List (Nat × Nat)) (prev : Nat × Nat) (acc : List (Nat × Nat)) :
    ∀ (_hNe : rest ≠ []),
      bsHS2XStep rest prev acc = acc.reverse ++
        @List.rec (Nat × Nat) (fun _ => (Nat × Nat) → List (Nat × Nat))
          (fun pr => [pr])
          (fun cur tl ih pr =>
            match tl with
            | [] => [pr, cur]
            | nxt :: _ => (pr.1 + nxt.1, pr.2 + nxt.2) :: ih cur)
          rest prev := by
  induction rest generalizing prev acc with
  | nil => intro h; exact False.elim (h rfl)
  | cons cur tl ih =>
      intro _
      cases tl with
      | nil =>
          change bsRevPlain (cur :: prev :: acc) [] = acc.reverse ++ [prev, cur]
          rw [bsRevPlain_eq0]; simp [List.reverse_cons, List.append_assoc]
      | cons nxt tl' =>
          have hStep : bsHS2XStep (cur :: nxt :: tl') prev acc =
              bsHS2XStep (nxt :: tl') cur ((prev.1 + nxt.1, prev.2 + nxt.2) :: acc) := rfl
          rw [hStep, ih cur _ (by simp)]
          simp [List.reverse_cons, List.append_assoc]

private theorem bsHSMul2XPacked_spec (xs : List (Nat × Nat)) :
    (∀ i, getPair0 (bsHSMul2XPacked xs) i = seqMul2X (getPair0 xs) i) ∧
    (xs ≠ [] → (bsHSMul2XPacked xs).length = xs.length + 1) ∧
    (NoTrailingZeroPair xs → NoTrailingZeroPair (bsHSMul2XPacked xs)) := by
  let body := @List.rec (Nat × Nat) (fun _ => (Nat × Nat) → List (Nat × Nat))
    (fun pr => [pr])
    (fun cur tl ih pr =>
      match tl with
      | [] => [pr, cur]
      | nxt :: _ => (pr.1 + nxt.1, pr.2 + nxt.2) :: ih cur)
  have hBody : ∀ (tl : List (Nat × Nat)) (pr : Nat × Nat),
      tl ≠ [] →
      (body tl pr).length = tl.length + 1 ∧
      (NoTrailingZeroPair tl → NoTrailingZeroPair (body tl pr)) ∧
      (∀ j, getPair0 (body tl pr) j =
        pAdd0 (getPair0 (pr :: tl) j) (getPair0 (pr :: tl) (j + 2))) := by
    intro tl; induction tl with
    | nil => intro _ h; exact False.elim (h rfl)
    | cons cur tl' ih =>
        intro pr _
        cases tl' with
        | nil =>
            refine ⟨rfl, fun hcur => ⟨hcur, by simp⟩, ?_⟩
            intro j; cases j with
            | zero => simp [body, getPair0, pAdd0]
            | succ j1 => cases j1 <;> simp [body, getPair0, pAdd0]
        | cons nxt tl'' =>
            rcases ih cur (by simp) with ⟨hlen, hntz, hget⟩
            have hB : body (cur :: nxt :: tl'') pr =
                (pr.1 + nxt.1, pr.2 + nxt.2) :: body (nxt :: tl'') cur := rfl
            rw [hB]
            refine ⟨by simp [hlen], fun hcur => ⟨hntz hcur.1, ?_⟩, ?_⟩
            · intro hnil
              have : (body (nxt :: tl'') cur).length = 0 := by rw [hnil]; rfl
              simp at hlen; omega
            · intro j; cases j with
              | zero => rfl
              | succ j1 => exact hget j1
  cases xs with
  | nil =>
      refine ⟨fun i => by cases i with | zero => rfl | succ j => cases j <;> rfl,
              fun h => False.elim (h rfl), fun _ => trivial⟩
  | cons p0 tl1 =>
      cases tl1 with
      | nil =>
          refine ⟨fun i => ?_, fun _ => rfl, fun hp0 => ?_⟩
          · cases i with
            | zero => simp [bsHSMul2XPacked, seqMul2X, getPair0]
            | succ j => cases j <;> simp [bsHSMul2XPacked, seqMul2X, getPair0, pAdd0]
          · refine ⟨⟨trivial, fun _ h0 => ?_⟩, by simp⟩
            apply hp0.2 rfl
            cases p0 with | mk a b =>
              dsimp at h0; injection h0 with ha hb
              have ha0 : a = 0 := by omega
              have hb0 : b = 0 := by omega
              subst ha0; subst hb0; rfl
      | cons p1 tl2 =>
          cases tl2 with
          | nil =>
              refine ⟨fun i => ?_, fun _ => rfl, fun hp => ?_⟩
              · cases i with
                | zero => rfl
                | succ j =>
                    cases j with
                    | zero => simp [bsHSMul2XPacked, seqMul2X, getPair0, pAdd0]
                    | succ k =>
                        cases k with
                        | zero => simp [bsHSMul2XPacked, seqMul2X, getPair0, pAdd0]
                        | succ m => simp [bsHSMul2XPacked, seqMul2X, getPair0, pAdd0]
              · refine ⟨⟨⟨trivial, fun _ => hp.1.2 rfl⟩, by simp⟩, by simp⟩
          | cons p2 tl3 =>
              have hUnf : bsHSMul2XPacked (p0 :: p1 :: p2 :: tl3) =
                  p1 :: (2 * p0.1 + p2.1, 2 * p0.2 + p2.2) :: body (p2 :: tl3) p1 := by
                change p1 :: bsHS2XStep (p2 :: tl3) p1 [(2 * p0.1 + p2.1, 2 * p0.2 + p2.2)] = _
                rw [bsHS2XStep_eq (p2 :: tl3) p1 _ (by simp)]
                rfl
              rw [hUnf]
              rcases hBody (p2 :: tl3) p1 (by simp) with ⟨hlen, hntz, hget⟩
              refine ⟨fun i => ?_, fun _ => by simp [hlen], fun hp => ?_⟩
              · cases i with
                | zero => rfl
                | succ j =>
                    cases j with
                    | zero => rfl
                    | succ k => exact hget k
              · have hneB : body (p2 :: tl3) p1 ≠ [] := by
                  intro hnil; rw [hnil] at hlen; simp at hlen
                exact ⟨⟨hntz hp.1.1, fun h => False.elim (hneB h)⟩, by simp⟩

private theorem bsHSNextTk_acc (B : Nat) :
    ∀ (lX lY l0 acc : List (Nat × Nat)),
      bsHSNextTk B lX lY l0 acc = acc.reverse ++ bsHSNextTk B lX lY l0 []
  | [], _, _, acc => by
      change bsRevPlain acc [] = acc.reverse ++ []
      rw [bsRevPlain_eq0]
  | x :: xs, lY, l0, acc => by
      cases lY <;> cases l0 <;>
      · change bsHSNextTk B xs _ _ (_ :: acc) = acc.reverse ++ bsHSNextTk B xs _ _ [_]
        rw [bsHSNextTk_acc B xs _ _ (_ :: acc), bsHSNextTk_acc B xs _ _ [_]]
        simp [List.reverse_cons, List.append_assoc]

private theorem bsHSNextTk_spec (B : Nat) :
    ∀ (lX lY l0 : List (Nat × Nat)),
      lY.length ≤ lX.length → l0.length ≤ lX.length →
      (bsHSNextTk B lX lY l0 []).length = lX.length ∧
      (NoTrailingZeroPair lX → lY.length < lX.length → l0.length < lX.length →
        NoTrailingZeroPair (bsHSNextTk B lX lY l0 [])) ∧
      (∀ i, getPair0 (bsHSNextTk B lX lY l0 []) i =
        ((getPair0 lX i).1 + bsMul2ZPacked B (getPair0 lY i).1 + 4 * (getPair0 l0 i).2,
         (getPair0 lX i).2 + bsMul2ZPacked B (getPair0 lY i).2 + 4 * (getPair0 l0 i).1))
  | [], lY, l0, hY, h0 => by
      have hY0 : lY = [] := by simpa using hY
      have h00 : l0 = [] := by simpa using h0
      subst hY0; subst h00
      refine ⟨rfl, fun _ hlt _ => by simp at hlt, fun _ => by change (0, 0) = (0 + bsMul2ZPacked B 0 + 0, 0 + bsMul2ZPacked B 0 + 0); rw [bsMul2ZPacked_zero]⟩
  | x :: xs, lY, l0, hY, h0 => by
      cases lY with
      | nil =>
          cases l0 with
          | nil =>
              have hHead : bsHSNextTk B (x :: xs) [] [] [] = x :: bsHSNextTk B xs [] [] [] := by
                change bsHSNextTk B xs [] [] [x] = _; rw [bsHSNextTk_acc]; rfl
              rw [hHead]
              rcases bsHSNextTk_spec B xs [] [] (by simp) (by simp) with ⟨hlen, hntz, hget⟩
              refine ⟨by simp [hlen], fun hx _ _ => ⟨?_, fun hnil => hx.2 (List.eq_nil_of_length_eq_zero (by rw [← hlen, hnil]; rfl))⟩, ?_⟩
              · cases xs with
                | nil => rw [List.eq_nil_of_length_eq_zero hlen]; trivial
                | cons _ _ => exact hntz hx.1 (by simp) (by simp)
              · intro i; cases i with
                | zero => simp [getPair0, bsMul2ZPacked_zero]
                | succ j => exact hget j
          | cons z zs =>
              have hHead : bsHSNextTk B (x :: xs) [] (z :: zs) [] =
                  (x.1 + 4 * z.2, x.2 + 4 * z.1) :: bsHSNextTk B xs [] zs [] := by
                change bsHSNextTk B xs [] zs [_] = _; rw [bsHSNextTk_acc]; rfl
              rw [hHead]
              simp at h0
              rcases bsHSNextTk_spec B xs [] zs (by simp) h0 with ⟨hlen, hntz, hget⟩
              refine ⟨by simp [hlen], fun hx _ hlt0 => ?_, ?_⟩
              · simp at hlt0
                have hxsNe : xs ≠ [] := by intro h; subst h; simp at hlt0
                have hOutNe : bsHSNextTk B xs [] zs [] ≠ [] := by
                  intro h; rw [h] at hlen; exact hxsNe (List.eq_nil_of_length_eq_zero hlen.symm)
                exact ⟨hntz hx.1 ((by cases xs with | nil => exact False.elim (hxsNe rfl) | cons _ _ => simp)) hlt0, fun h => False.elim (hOutNe h)⟩
              · intro i; cases i with
                | zero => simp [getPair0, bsMul2ZPacked_zero]
                | succ j => exact hget j
      | cons y ys =>
          cases l0 with
          | nil =>
              have hHead : bsHSNextTk B (x :: xs) (y :: ys) [] [] =
                  (x.1 + bsMul2ZPacked B y.1, x.2 + bsMul2ZPacked B y.2) :: bsHSNextTk B xs ys [] [] := by
                change bsHSNextTk B xs ys [] [_] = _; rw [bsHSNextTk_acc]; rfl
              rw [hHead]
              simp at hY
              rcases bsHSNextTk_spec B xs ys [] hY (by simp) with ⟨hlen, hntz, hget⟩
              refine ⟨by simp [hlen], fun hx hltY _ => ?_, ?_⟩
              · simp at hltY
                have hxsNe : xs ≠ [] := by intro h; subst h; simp at hltY
                have hOutNe : bsHSNextTk B xs ys [] [] ≠ [] := by
                  intro h; rw [h] at hlen; exact hxsNe (List.eq_nil_of_length_eq_zero hlen.symm)
                exact ⟨hntz hx.1 hltY ((by cases xs with | nil => exact False.elim (hxsNe rfl) | cons _ _ => simp)), fun h => False.elim (hOutNe h)⟩
              · intro i; cases i with
                | zero => simp [getPair0]
                | succ j => exact hget j
          | cons z zs =>
              have hHead : bsHSNextTk B (x :: xs) (y :: ys) (z :: zs) [] =
                  (x.1 + bsMul2ZPacked B y.1 + 4 * z.2, x.2 + bsMul2ZPacked B y.2 + 4 * z.1) ::
                    bsHSNextTk B xs ys zs [] := by
                change bsHSNextTk B xs ys zs [_] = _; rw [bsHSNextTk_acc]; rfl
              rw [hHead]
              simp at hY h0
              rcases bsHSNextTk_spec B xs ys zs hY h0 with ⟨hlen, hntz, hget⟩
              refine ⟨by simp [hlen], fun hx hltY hlt0 => ?_, ?_⟩
              · simp at hltY hlt0
                have hxsNe : xs ≠ [] := by intro h; subst h; simp at hltY
                have hOutNe : bsHSNextTk B xs ys zs [] ≠ [] := by
                  intro h; rw [h] at hlen; exact hxsNe (List.eq_nil_of_length_eq_zero hlen.symm)
                exact ⟨hntz hx.1 hltY hlt0, fun h => False.elim (hOutNe h)⟩
              · intro i; cases i with
                | zero => simp [getPair0]
                | succ j => exact hget j

/-! #### Row-Digit-Sum Tracking (`HasRowDigits`) -/

private def sumPairDigits : List (List Nat × List Nat) → Nat
  | [] => 0
  | (dp, dn) :: tl => sumNat0 dp + sumNat0 dn + sumPairDigits tl

private def evalPairDigits (B : Nat) : List (List Nat × List Nat) → List (Nat × Nat)
  | [] => []
  | (dp, dn) :: tl => (packNat0 B dp, packNat0 B dn) :: evalPairDigits B tl

private def HasRowDigits (B : Nat) (xs : List (Nat × Nat)) (S : Nat) : Prop :=
  ∃ dss : List (List Nat × List Nat),
    (∀ i, getPair0 xs i = getPair0 (evalPairDigits B dss) i) ∧
    sumPairDigits dss ≤ S

private theorem HasRowDigits.mono {B : Nat} {xs : List (Nat × Nat)} {S1 S2 : Nat}
    (h : HasRowDigits B xs S1) (hle : S1 ≤ S2) : HasRowDigits B xs S2 := by
  rcases h with ⟨dss, hev, hsum⟩
  exact ⟨dss, hev, Nat.le_trans hsum hle⟩

private theorem HasRowDigits.nil (B : Nat) : HasRowDigits B [] 0 :=
  ⟨[], fun _ => rfl, Nat.le_refl 0⟩

private theorem HasRowDigits.rowDigitSum {B : Nat} {xs : List (Nat × Nat)} {S : Nat}
    (h : HasRowDigits B xs S) (i : Nat) :
    DigitSum B (getPair0 xs i).1 S ∧ DigitSum B (getPair0 xs i).2 S := by
  rcases h with ⟨dss, hev, hsum⟩
  rw [hev i]
  have hAux : ∀ (L : List (List Nat × List Nat)) (j : Nat),
      DigitSum B (getPair0 (evalPairDigits B L) j).1 (sumPairDigits L) ∧
      DigitSum B (getPair0 (evalPairDigits B L) j).2 (sumPairDigits L) := by
    intro L; induction L with
    | nil => intro _; exact ⟨⟨[], rfl, Nat.zero_le _⟩, ⟨[], rfl, Nat.zero_le _⟩⟩
    | cons r tl ih =>
        rcases r with ⟨dp, dn⟩
        intro j; cases j with
        | zero =>
            dsimp [evalPairDigits, getPair0, sumPairDigits]
            exact ⟨⟨dp, rfl, by omega⟩, ⟨dn, rfl, by omega⟩⟩
        | succ k =>
            dsimp [evalPairDigits, getPair0, sumPairDigits]
            rcases ih k with ⟨h1, h2⟩
            exact ⟨h1.mono (by omega), h2.mono (by omega)⟩
  rcases hAux dss i with ⟨h1, h2⟩
  exact ⟨h1.mono hsum, h2.mono hsum⟩

private def zipAddDigits : List (List Nat × List Nat) → List (List Nat × List Nat) →
    List (List Nat × List Nat)
  | [], ys => ys
  | xs, [] => xs
  | (p1, n1) :: xs, (p2, n2) :: ys =>
      (vecAddNat0 p1 p2, vecAddNat0 n1 n2) :: zipAddDigits xs ys

private theorem getPair0_eval_zipAdd (B : Nat) :
    ∀ (xs ys : List (List Nat × List Nat)) (i : Nat),
      getPair0 (evalPairDigits B (zipAddDigits xs ys)) i =
        pAdd0 (getPair0 (evalPairDigits B xs) i) (getPair0 (evalPairDigits B ys) i)
  | [], ys, i => by
      dsimp [zipAddDigits, evalPairDigits]
      cases h : getPair0 (evalPairDigits B ys) i
      simp [getPair0, pAdd0, h]
  | (p1, n1) :: xs, [], i => by
      dsimp [zipAddDigits]
      cases i <;> simp [evalPairDigits, getPair0, pAdd0]
  | (p1, n1) :: xs, (p2, n2) :: ys, 0 => by
      dsimp [zipAddDigits, evalPairDigits, getPair0, pAdd0]
      rw [packNat0_vecAddNat0, packNat0_vecAddNat0]
  | (p1, n1) :: xs, (p2, n2) :: ys, i + 1 =>
      getPair0_eval_zipAdd B xs ys i

private theorem sumPairDigits_zipAdd :
    ∀ (xs ys : List (List Nat × List Nat)),
      sumPairDigits (zipAddDigits xs ys) = sumPairDigits xs + sumPairDigits ys
  | [], ys => by simp [zipAddDigits, sumPairDigits]
  | (p1, n1) :: xs, [] => by simp [zipAddDigits, sumPairDigits]
  | (p1, n1) :: xs, (p2, n2) :: ys => by
      dsimp [zipAddDigits, sumPairDigits]
      rw [sumNat0_vecAddNat0, sumNat0_vecAddNat0, sumPairDigits_zipAdd xs ys]
      omega

private def scalePairDigits (c : BSInt) : List (List Nat × List Nat) → List (List Nat × List Nat)
  | [] => []
  | (dp, dn) :: tl =>
      (match c with
       | .pos m => (dp.map (fun x => m * x), dn.map (fun x => m * x))
       | .neg m => (dn.map (fun x => m * x), dp.map (fun x => m * x))) :: scalePairDigits c tl

private theorem getPair0_eval_scale (B : Nat) (c : BSInt) :
    ∀ (dss : List (List Nat × List Nat)) (i : Nat),
      getPair0 (evalPairDigits B (scalePairDigits c dss)) i =
        bsScaleBSIntPacked c (getPair0 (evalPairDigits B dss) i).1
                             (getPair0 (evalPairDigits B dss) i).2
  | [], _ => by cases c <;> simp [scalePairDigits, evalPairDigits, getPair0, bsScaleBSIntPacked]
  | (dp, dn) :: tl, 0 => by
      cases c <;> dsimp [scalePairDigits, evalPairDigits, getPair0, bsScaleBSIntPacked] <;>
        rw [packNat0_map_mul, packNat0_map_mul]
  | (dp, dn) :: tl, i + 1 => getPair0_eval_scale B c tl i

private theorem sumPairDigits_scale (c : BSInt) :
    ∀ (dss : List (List Nat × List Nat)),
      sumPairDigits (scalePairDigits c dss) = bsMag c * sumPairDigits dss
  | [] => by simp [scalePairDigits, sumPairDigits]
  | (dp, dn) :: tl => by
      cases c with
      | pos m =>
          dsimp [scalePairDigits, sumPairDigits, bsMag]
          rw [sumNat0_map_mul, sumNat0_map_mul, sumPairDigits_scale (.pos m) tl]
          dsimp [bsMag]; rw [Nat.left_distrib, Nat.left_distrib]
      | neg m =>
          dsimp [scalePairDigits, sumPairDigits, bsMag]
          rw [sumNat0_map_mul, sumNat0_map_mul, sumPairDigits_scale (.neg m) tl]
          dsimp [bsMag]; rw [Nat.left_distrib, Nat.left_distrib]; omega

private def mul2XDigits : List (List Nat × List Nat) → List (List Nat × List Nat)
  | [] => []
  | (p0, n0) :: tl =>
      zipAddDigits (([], []) :: (p0.map (fun x => 2 * x), n0.map (fun x => 2 * x)) :: tl) tl

private theorem getPair0_eval_mul2XDigits (B : Nat) (dss : List (List Nat × List Nat)) (i : Nat) :
    getPair0 (evalPairDigits B (mul2XDigits dss)) i =
      seqMul2X (getPair0 (evalPairDigits B dss)) i := by
  cases dss with
  | nil =>
      cases i with
      | zero => rfl
      | succ j => cases j <;> rfl
  | cons r0 tl =>
      rcases r0 with ⟨p0, n0⟩
      dsimp [mul2XDigits]
      rw [getPair0_eval_zipAdd]
      cases i with
      | zero =>
          dsimp [evalPairDigits, getPair0, seqMul2X, pAdd0, packNat0]
          cases h : getPair0 (evalPairDigits B tl) 0
          simp
      | succ j =>
          cases j with
          | zero =>
              dsimp [evalPairDigits, getPair0, seqMul2X, pAdd0]
              rw [packNat0_map_mul, packNat0_map_mul]
          | succ k =>
              dsimp [evalPairDigits, getPair0, seqMul2X]

private theorem sumPairDigits_mul2XDigits (dss : List (List Nat × List Nat)) :
    sumPairDigits (mul2XDigits dss) = 2 * sumPairDigits dss := by
  cases dss with
  | nil => rfl
  | cons r0 tl =>
      rcases r0 with ⟨p0, n0⟩
      dsimp [mul2XDigits]
      rw [sumPairDigits_zipAdd]
      dsimp [sumPairDigits, sumNat0]
      rw [sumNat0_map_mul, sumNat0_map_mul]; omega

private def mul2ZDigits (dss : List (List Nat × List Nat)) : List (List Nat × List Nat) :=
  dss.map (fun r => (mul2ZList0 r.1, mul2ZList0 r.2))

private theorem getPair0_eval_mul2ZDigits {B : Nat} :
    ∀ (dss : List (List Nat × List Nat)), sumPairDigits dss < B →
      ∀ i, getPair0 (evalPairDigits B (mul2ZDigits dss)) i =
        (bsMul2ZPacked B (getPair0 (evalPairDigits B dss) i).1,
         bsMul2ZPacked B (getPair0 (evalPairDigits B dss) i).2)
  | [], _, _ => by simp [mul2ZDigits, evalPairDigits, getPair0, bsMul2ZPacked_zero]
  | (dp, dn) :: tl, hlt, 0 => by
      dsimp [sumPairDigits] at hlt
      dsimp [List.map, mul2ZDigits, evalPairDigits, getPair0]
      rw [packNat0_mul2ZList0 (by omega), packNat0_mul2ZList0 (by omega)]
  | (dp, dn) :: tl, hlt, i + 1 => by
      dsimp [sumPairDigits] at hlt
      exact getPair0_eval_mul2ZDigits tl (by omega) i

private theorem sumPairDigits_mul2ZDigits :
    ∀ (dss : List (List Nat × List Nat)),
      sumPairDigits (mul2ZDigits dss) = 2 * sumPairDigits dss
  | [] => rfl
  | (dp, dn) :: tl => by
      have hih := sumPairDigits_mul2ZDigits tl
      dsimp [mul2ZDigits, List.map, sumPairDigits] at hih ⊢
      rw [sumNat0_mul2ZList0, sumNat0_mul2ZList0, hih]; omega

private def swap4Digits (dss : List (List Nat × List Nat)) : List (List Nat × List Nat) :=
  dss.map (fun r => (r.2.map (fun x => 4 * x), r.1.map (fun x => 4 * x)))

private theorem getPair0_eval_swap4Digits (B : Nat) :
    ∀ (dss : List (List Nat × List Nat)) (i : Nat),
      getPair0 (evalPairDigits B (swap4Digits dss)) i =
        seqSwap4 (getPair0 (evalPairDigits B dss)) i
  | [], _ => by simp [swap4Digits, evalPairDigits, getPair0, seqSwap4]
  | (dp, dn) :: tl, 0 => by
      dsimp [List.map, swap4Digits, evalPairDigits, getPair0, seqSwap4]
      rw [packNat0_map_mul, packNat0_map_mul]
  | (dp, dn) :: tl, i + 1 => getPair0_eval_swap4Digits B tl i

private theorem sumPairDigits_swap4Digits :
    ∀ (dss : List (List Nat × List Nat)),
      sumPairDigits (swap4Digits dss) = 4 * sumPairDigits dss
  | [] => rfl
  | (dp, dn) :: tl => by
      have hih := sumPairDigits_swap4Digits tl
      dsimp [swap4Digits, List.map, sumPairDigits] at hih ⊢
      rw [sumNat0_map_mul, sumNat0_map_mul, hih]; omega

private theorem HasRowDigits.nextTk {B : Nat} {lY l0 : List (Nat × Nat)} {sY s0 : Nat}
    (hY : HasRowDigits B lY sY) (h0 : HasRowDigits B l0 s0) (hsYB : sY < B)
    (hlen : (lY = [] ∧ l0 = []) ∨ (0 < lY.length ∧ l0.length ≤ lY.length)) :
    HasRowDigits B (bsHSNextTk B (bsHSMul2XPacked lY) lY l0 []) (4 * sY + 4 * s0) := by
  rcases hY with ⟨dY, hevY, hsumY⟩
  rcases h0 with ⟨d0, hev0, hsum0⟩
  have hLenX : lY.length ≤ (bsHSMul2XPacked lY).length ∧ l0.length ≤ (bsHSMul2XPacked lY).length := by
    rcases hlen with ⟨rfl, rfl⟩ | ⟨hpos, hle⟩
    · exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
    · have h1 := (bsHSMul2XPacked_spec lY).2.1 (List.ne_nil_of_length_pos hpos)
      omega
  refine ⟨zipAddDigits (zipAddDigits (mul2XDigits dY) (mul2ZDigits dY)) (swap4Digits d0), ?_, ?_⟩
  · intro i
    rw [(bsHSNextTk_spec B _ lY l0 hLenX.1 hLenX.2).2.2 i,
        (bsHSMul2XPacked_spec lY).1 i,
        getPair0_eval_zipAdd, getPair0_eval_zipAdd,
        getPair0_eval_mul2XDigits,
        getPair0_eval_mul2ZDigits dY (Nat.lt_of_le_of_lt hsumY hsYB) i,
        getPair0_eval_swap4Digits,
        ← funext hevY, ← funext hev0]
    rfl
  · rw [sumPairDigits_zipAdd, sumPairDigits_zipAdd, sumPairDigits_mul2XDigits,
        sumPairDigits_mul2ZDigits, sumPairDigits_swap4Digits]
    omega

private theorem bsHSAddConstRow0_spec (B : Nat) (c : BSInt) (p2 : Nat)
    (rows : List (Nat × Nat)) {S : Nat} (hR : HasRowDigits B rows S) :
    (∀ i, getPair0 (bsHSAddConstRow0 c p2 rows) i =
      if i = 0 then
        pAdd0 (getPair0 rows 0) (bsScaleBSIntPacked c p2 0)
      else getPair0 rows i) ∧
    HasRowDigits B (bsHSAddConstRow0 c p2 rows) (bsMag c * p2 + S) ∧
    (NoTrailingZeroPair rows → 0 < p2 →
      (rows = [] → (bsIsZero c = true → bsHSAddConstRow0 c p2 rows = []) ∧
                   (bsIsZero c = false → (bsHSAddConstRow0 c p2 rows).length = 1 ∧
                                        NoTrailingZeroPair (bsHSAddConstRow0 c p2 rows))) ∧
      (0 < rows.length → (bsHSAddConstRow0 c p2 rows).length = rows.length ∧
                         NoTrailingZeroPair (bsHSAddConstRow0 c p2 rows))) := by
  rcases hR with ⟨dR, hevR, hsumR⟩
  let dC : List (List Nat × List Nat) :=
    match c with
    | .pos m => if Nat.beq m 0 then [] else [([m * p2], [])]
    | .neg m => if Nat.beq m 0 then [] else [([], [m * p2])]
  have hdCEval : ∀ i, getPair0 (evalPairDigits B dC) i =
      if i = 0 then bsScaleBSIntPacked c p2 0 else (0, 0) := by
    intro i; cases c with
    | pos m =>
        cases m with
        | zero => cases i <;> simp [dC, evalPairDigits, getPair0, bsScaleBSIntPacked]
        | succ m' => cases i <;> simp [dC, evalPairDigits, getPair0, bsScaleBSIntPacked, packNat0]
    | neg m =>
        cases m with
        | zero => cases i <;> simp [dC, evalPairDigits, getPair0, bsScaleBSIntPacked]
        | succ m' => cases i <;> simp [dC, evalPairDigits, getPair0, bsScaleBSIntPacked, packNat0]
  have hdCSum : sumPairDigits dC ≤ bsMag c * p2 := by
    cases c with
    | pos m => cases m <;> simp [dC, sumPairDigits, sumNat0, bsMag]
    | neg m => cases m <;> simp [dC, sumPairDigits, sumNat0, bsMag]
  have hGet : ∀ i, getPair0 (bsHSAddConstRow0 c p2 rows) i =
      if i = 0 then pAdd0 (getPair0 rows 0) (bsScaleBSIntPacked c p2 0) else getPair0 rows i := by
    intro i
    cases c with
    | pos m =>
        cases m with
        | zero => cases i <;> simp [bsHSAddConstRow0, getPair0, bsScaleBSIntPacked, pAdd0]
        | succ m' =>
            have hmb : Nat.beq (m' + 1) 0 = false := rfl
            cases rows with
            | nil => cases i <;> (dsimp [bsHSAddConstRow0]; rw [hmb]; simp [getPair0, bsScaleBSIntPacked, pAdd0])
            | cons r tl => cases i <;> (dsimp [bsHSAddConstRow0]; rw [hmb]; simp [getPair0, bsScaleBSIntPacked, pAdd0])
    | neg m =>
        cases m with
        | zero => cases i <;> simp [bsHSAddConstRow0, getPair0, bsScaleBSIntPacked, pAdd0]
        | succ m' =>
            have hmb : Nat.beq (m' + 1) 0 = false := rfl
            cases rows with
            | nil => cases i <;> (dsimp [bsHSAddConstRow0]; rw [hmb]; simp [getPair0, bsScaleBSIntPacked, pAdd0])
            | cons r tl => cases i <;> (dsimp [bsHSAddConstRow0]; rw [hmb]; simp [getPair0, bsScaleBSIntPacked, pAdd0])
  refine ⟨hGet, ⟨zipAddDigits dR dC, fun i => ?_, ?_⟩, fun hntz hp2 => ⟨?_, ?_⟩⟩
  · rw [hGet i, getPair0_eval_zipAdd, ← hevR i, hdCEval i]
    cases i <;> simp [pAdd0]
  · rw [sumPairDigits_zipAdd]; omega
  · intro hnil; subst hnil
    refine ⟨fun hz => ?_, fun hnz => ?_⟩
    · cases c with
      | pos m => dsimp [bsIsZero] at hz; simp [bsHSAddConstRow0, hz]
      | neg m => dsimp [bsIsZero] at hz; simp [bsHSAddConstRow0, hz]
    · cases c with
      | pos m =>
          dsimp [bsIsZero] at hnz
          have hm : 0 < m := by cases m with | zero => simp at hnz | succ _ => omega
          dsimp [bsHSAddConstRow0]; rw [hnz]; dsimp only
          refine ⟨rfl, ⟨trivial, fun _ h0 => ?_⟩⟩
          injection h0 with h1 _; have : m * p2 > 0 := Nat.mul_pos hm hp2; omega
      | neg m =>
          dsimp [bsIsZero] at hnz
          have hm : 0 < m := by cases m with | zero => simp at hnz | succ _ => omega
          dsimp [bsHSAddConstRow0]; rw [hnz]; dsimp only
          refine ⟨rfl, ⟨trivial, fun _ h0 => ?_⟩⟩
          injection h0 with _ h2; have : m * p2 > 0 := Nat.mul_pos hm hp2; omega
  · intro hpos
    cases rows with
    | nil => simp at hpos
    | cons r tl =>
        rcases r with ⟨rp, rn⟩
        cases c with
        | pos m =>
            cases hm0 : Nat.beq m 0
            · dsimp [bsHSAddConstRow0]; rw [hm0]; dsimp only
              refine ⟨rfl, ⟨hntz.1, fun htl h0 => ?_⟩⟩
              apply hntz.2 htl
              injection h0 with h1 h2
              have hrp : rp = 0 := by omega
              subst hrp; subst h2; rfl
            · dsimp [bsHSAddConstRow0]; rw [hm0]; exact ⟨rfl, hntz⟩
        | neg m =>
            cases hm0 : Nat.beq m 0
            · dsimp [bsHSAddConstRow0]; rw [hm0]; dsimp only
              refine ⟨rfl, ⟨hntz.1, fun htl h0 => ?_⟩⟩
              apply hntz.2 htl
              injection h0 with h1 h2
              have hrn : rn = 0 := by omega
              subst h1; subst hrn; rfl
            · dsimp [bsHSAddConstRow0]; rw [hm0]; exact ⟨rfl, hntz⟩

/-! #### Algebraic `seqT` & `seqU` Basis Sequences -/

private def seqT (B : Nat) : Nat → (Nat → Nat × Nat)
  | 0 => fun i => if i = 0 then (1, 0) else (0, 0)
  | 1 => fun i => if i = 0 then (B, 0) else if i = 1 then (1, 0) else (0, 0)
  | k + 2 => fun i => pAdd0 (seqOp B (seqT B (k + 1)) i) (seqSwap4 (seqT B k) i)

private def seqU (B : Nat) : Nat → (Nat → Nat × Nat)
  | 0 => fun i => if i = 0 then (1, 0) else (0, 0)
  | 1 => fun i => seqOp B (seqU B 0) i
  | k + 2 => fun i => pAdd0 (seqOp B (seqU B (k + 1)) i) (seqSwap4 (seqU B k) i)

private def tWeight : Nat → Nat
  | 0 => 1
  | 1 => 1
  | k + 2 => 4 * tWeight (k + 1) + 4 * tWeight k

private def uWeight : Nat → Nat
  | 0 => 1
  | 1 => 4
  | k + 2 => 4 * uWeight (k + 1) + 4 * uWeight k

private theorem tWeight_mono (k : Nat) : tWeight k ≤ tWeight (k + 1) := by
  induction k with
  | zero => decide
  | succ k _ => dsimp [tWeight]; omega

private theorem tWeight_le_of_le {j k : Nat} (h : j ≤ k) : tWeight j ≤ tWeight k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => exact Nat.le_trans ih (tWeight_mono m)

private def wWeight : Nat → Nat
  | 0 => 4
  | j + 1 => 4 * uWeight (j + 1) + 8 * uWeight j

private theorem wWeight_rec (j : Nat) :
    wWeight (j + 2) = 4 * wWeight (j + 1) + 4 * wWeight j := by
  cases j with
  | zero => decide
  | succ j' => dsimp [wWeight, uWeight]; omega

private theorem two_tWeight_le_wWeight : ∀ j : Nat, 2 * tWeight (j + 1) ≤ wWeight j
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by
      have h1 : 2 * tWeight (j + 2) ≤ wWeight (j + 1) := two_tWeight_le_wWeight (j + 1)
      have h2 : 2 * tWeight (j + 1) ≤ wWeight j := two_tWeight_le_wWeight j
      rw [wWeight_rec]; change 2 * (4 * tWeight (j + 2) + 4 * tWeight (j + 1)) ≤ _; omega

private def dssT (B : Nat) : Nat → List (List Nat × List Nat)
  | 0 => [([1], [])]
  | 1 => [([0, 1], []), ([1], [])]
  | k + 2 => zipAddDigits (zipAddDigits (mul2XDigits (dssT B (k + 1))) (mul2ZDigits (dssT B (k + 1))))
                          (swap4Digits (dssT B k))

private theorem sumPairDigits_dssT (B : Nat) :
    ∀ k : Nat, sumPairDigits (dssT B k) ≤ 2 * tWeight k
  | 0 => by dsimp [dssT, sumPairDigits, sumNat0, tWeight]; omega
  | 1 => by dsimp [dssT, sumPairDigits, sumNat0, tWeight]; omega
  | k + 2 => by
      have h1 := sumPairDigits_dssT B (k + 1)
      have h0 := sumPairDigits_dssT B k
      dsimp [dssT, tWeight]
      rw [sumPairDigits_zipAdd, sumPairDigits_zipAdd, sumPairDigits_mul2XDigits,
          sumPairDigits_mul2ZDigits, sumPairDigits_swap4Digits]
      omega

private theorem eval_dssT_eq_seqT (B : Nat) :
    ∀ (k : Nat), 2 * tWeight k < B →
      ∀ i, getPair0 (evalPairDigits B (dssT B k)) i = seqT B k i
  | 0, _, i => by cases i <;> simp [dssT, evalPairDigits, getPair0, packNat0, seqT]
  | 1, _, i => by
      cases i with
      | zero => simp [dssT, evalPairDigits, getPair0, packNat0, seqT]
      | succ j => cases j <;> simp [dssT, evalPairDigits, getPair0, packNat0, seqT]
  | k + 2, hlt, i => by
      have hk1 : 2 * tWeight (k + 1) < B := by dsimp [tWeight] at hlt; omega
      have hk0 : 2 * tWeight k < B := by dsimp [tWeight] at hlt; omega
      have ih1 := eval_dssT_eq_seqT B (k + 1) hk1
      have ih0 := eval_dssT_eq_seqT B k hk0
      have hsum1 : sumPairDigits (dssT B (k + 1)) < B :=
        Nat.lt_of_le_of_lt (sumPairDigits_dssT B (k + 1)) hk1
      dsimp [dssT, seqT]
      rw [getPair0_eval_zipAdd, getPair0_eval_zipAdd, getPair0_eval_mul2XDigits,
          getPair0_eval_mul2ZDigits _ hsum1, getPair0_eval_swap4Digits, funext ih1, funext ih0]
      rfl

private def dssU (B : Nat) : Nat → List (List Nat × List Nat)
  | 0 => [([1], [])]
  | 1 => zipAddDigits (mul2XDigits [([1], [])]) (mul2ZDigits [([1], [])])
  | k + 2 => zipAddDigits (zipAddDigits (mul2XDigits (dssU B (k + 1))) (mul2ZDigits (dssU B (k + 1))))
                          (swap4Digits (dssU B k))

private theorem sumPairDigits_dssU (B : Nat) :
    ∀ k : Nat, sumPairDigits (dssU B k) = uWeight k
  | 0 => rfl
  | 1 => by
      dsimp [dssU, uWeight]
      rw [sumPairDigits_zipAdd, sumPairDigits_mul2XDigits, sumPairDigits_mul2ZDigits]
      rfl
  | k + 2 => by
      dsimp [dssU, uWeight]
      rw [sumPairDigits_zipAdd, sumPairDigits_zipAdd, sumPairDigits_mul2XDigits,
          sumPairDigits_mul2ZDigits, sumPairDigits_swap4Digits,
          sumPairDigits_dssU B (k + 1), sumPairDigits_dssU B k]; omega

private theorem eval_dssU_eq_seqU (B : Nat) :
    ∀ (k : Nat), uWeight k < B →
      ∀ i, getPair0 (evalPairDigits B (dssU B k)) i = seqU B k i
  | 0, _, i => by cases i <;> simp [dssU, evalPairDigits, getPair0, packNat0, seqU]
  | 1, hlt, i => by
      have h0 : uWeight 0 < B := by dsimp [uWeight] at hlt ⊢; omega
      have ih0 := eval_dssU_eq_seqU B 0 h0
      have hsum0 : sumPairDigits (dssU B 0) < B := by rw [sumPairDigits_dssU]; exact h0
      dsimp [dssU, seqU]
      rw [getPair0_eval_zipAdd, getPair0_eval_mul2XDigits]
      change pAdd0 (seqMul2X (getPair0 (evalPairDigits B (dssU B 0))) i)
                   (getPair0 (evalPairDigits B (mul2ZDigits (dssU B 0))) i) = _
      rw [getPair0_eval_mul2ZDigits _ hsum0, funext ih0]; rfl
  | k + 2, hlt, i => by
      have hk1 : uWeight (k + 1) < B := by dsimp [uWeight] at hlt; omega
      have hk0 : uWeight k < B := by dsimp [uWeight] at hlt; omega
      have ih1 := eval_dssU_eq_seqU B (k + 1) hk1
      have ih0 := eval_dssU_eq_seqU B k hk0
      have hsum1 : sumPairDigits (dssU B (k + 1)) < B := by rw [sumPairDigits_dssU]; exact hk1
      dsimp [dssU, seqU]
      rw [getPair0_eval_zipAdd, getPair0_eval_zipAdd, getPair0_eval_mul2XDigits,
          getPair0_eval_mul2ZDigits _ hsum1, getPair0_eval_swap4Digits, funext ih1, funext ih0]
      rfl

private theorem seqOp_add {B s1 s2 : Nat} {f g : Nat → Nat × Nat}
    (hf : ∀ i, DigitSum B (f i).1 s1 ∧ DigitSum B (f i).2 s1)
    (hg : ∀ i, DigitSum B (g i).1 s2 ∧ DigitSum B (g i).2 s2)
    (hs : s1 + s2 < B) (i : Nat) :
    seqOp B (fun j => pAdd0 (f j) (g j)) i = pAdd0 (seqOp B f i) (seqOp B g i) := by
  have hMx : seqMul2X (fun j => pAdd0 (f j) (g j)) i = pAdd0 (seqMul2X f i) (seqMul2X g i) := by
    cases i with
    | zero => rfl
    | succ j =>
        cases j with
        | zero => dsimp [seqMul2X, pAdd0]; ext <;> dsimp <;> omega
        | succ k => dsimp [seqMul2X, pAdd0]; ext <;> dsimp <;> omega
  dsimp [seqOp]
  rw [hMx]; dsimp [pAdd0]
  rw [bsMul2ZPacked_add (hf i).1 (hg i).1 hs, bsMul2ZPacked_add (hf i).2 (hg i).2 hs]
  ext <;> dsimp <;> omega

private theorem seqOp_mul {B m s : Nat} {f : Nat → Nat × Nat}
    (hf : ∀ i, DigitSum B (f i).1 s ∧ DigitSum B (f i).2 s)
    (hs : m * s < B) (i : Nat) :
    seqOp B (fun j => (m * (f j).1, m * (f j).2)) i =
      (m * (seqOp B f i).1, m * (seqOp B f i).2) := by
  have hMx : seqMul2X (fun j => (m * (f j).1, m * (f j).2)) i =
      (m * (seqMul2X f i).1, m * (seqMul2X f i).2) := by
    cases i with
    | zero => rfl
    | succ j =>
        cases j with
        | zero =>
            dsimp [seqMul2X, pAdd0]
            ext <;> dsimp <;> rw [Nat.left_distrib, ← Nat.mul_assoc, Nat.mul_comm 2 m, Nat.mul_assoc]
        | succ k =>
            dsimp [seqMul2X, pAdd0]
            rw [Nat.left_distrib, Nat.left_distrib]
  dsimp [seqOp]
  rw [hMx, bsMul2ZPacked_mul (hf i).1 hs, bsMul2ZPacked_mul (hf i).2 hs,
      ← Nat.left_distrib, ← Nat.left_distrib]

private theorem seqOp_scale {B s : Nat} (c : BSInt) {f : Nat → Nat × Nat}
    (hf : ∀ i, DigitSum B (f i).1 s ∧ DigitSum B (f i).2 s)
    (hs : bsMag c * s < B) (i : Nat) :
    seqOp B (fun j => bsScaleBSIntPacked c (f j).1 (f j).2) i =
      bsScaleBSIntPacked c (seqOp B f i).1 (seqOp B f i).2 := by
  cases c with
  | pos m => exact seqOp_mul hf hs i
  | neg m =>
      have hSwap : seqOp B (fun j => ((f j).2, (f j).1)) i = ((seqOp B f i).2, (seqOp B f i).1) := by
        have hMxS : seqMul2X (fun j => ((f j).2, (f j).1)) i = ((seqMul2X f i).2, (seqMul2X f i).1) := by
          cases i with
          | zero => rfl
          | succ j => cases j <;> rfl
        dsimp [seqOp]; rw [hMxS]
      have hfS : ∀ j, DigitSum B (f j).2 s ∧ DigitSum B (f j).1 s := fun j => ⟨(hf j).2, (hf j).1⟩
      have := seqOp_mul (f := fun j => ((f j).2, (f j).1)) hfS hs i
      rw [hSwap] at this
      exact this

private theorem seqOp_swap4 {B s : Nat} {f : Nat → Nat × Nat}
    (hf : ∀ i, DigitSum B (f i).1 s ∧ DigitSum B (f i).2 s)
    (hs : 4 * s < B) (i : Nat) :
    seqOp B (seqSwap4 f) i = seqSwap4 (seqOp B f) i := by
  change seqOp B (fun j => bsScaleBSIntPacked (.neg 4) (f j).1 (f j).2) i =
    bsScaleBSIntPacked (.neg 4) (seqOp B f i).1 (seqOp B f i).2
  exact seqOp_scale (.neg 4) hf hs i

private theorem seqU_digitSum {B k : Nat} (hk : uWeight k < B) (i : Nat) :
    DigitSum B (seqU B k i).1 (uWeight k) ∧ DigitSum B (seqU B k i).2 (uWeight k) := by
  have hHR : HasRowDigits B (evalPairDigits B (dssU B k)) (uWeight k) :=
    ⟨dssU B k, fun _ => rfl, by rw [sumPairDigits_dssU]; exact Nat.le_refl _⟩
  rcases hHR.rowDigitSum i with ⟨h1, h2⟩
  rw [eval_dssU_eq_seqU B k hk i] at h1 h2
  exact ⟨h1, h2⟩

private theorem seqT_digitSum {B k : Nat} (hk : 2 * tWeight k < B) (i : Nat) :
    DigitSum B (seqT B k i).1 (2 * tWeight k) ∧ DigitSum B (seqT B k i).2 (2 * tWeight k) := by
  have hHR : HasRowDigits B (evalPairDigits B (dssT B k)) (2 * tWeight k) :=
    ⟨dssT B k, fun _ => rfl, sumPairDigits_dssT B k⟩
  rcases hHR.rowDigitSum i with ⟨h1, h2⟩
  rw [eval_dssT_eq_seqT B k hk i] at h1 h2
  exact ⟨h1, h2⟩

private theorem seqU_to_two_seqT (B : Nat) :
    ∀ (j : Nat), wWeight j < B →
      ∀ i, (if j = 0 then seqOp B (seqU B 0) i
            else pAdd0 (seqOp B (seqU B j) i) (seqSwap4 (fun r => (2 * (seqU B (j - 1) r).1, 2 * (seqU B (j - 1) r).2)) i)) =
           (2 * (seqT B (j + 1) i).1, 2 * (seqT B (j + 1) i).2)
  | 0, hB, i => by
      simp only [↓reduceIte]
      dsimp only [seqOp, seqU, seqT]
      have h1 : bsMul2ZPacked B 1 = 2 * B := by
        have hBpos : 1 < B := by dsimp [wWeight] at hB; omega
        change 1 * B + 1 / B + (1 % B) * B = 2 * B
        rw [Nat.div_eq_zero_iff.mpr (Or.inr hBpos), Nat.mod_eq_of_lt hBpos]; omega
      cases i with
      | zero => simp [seqMul2X, h1, bsMul2ZPacked_zero]
      | succ k =>
          cases k with
          | zero => simp [seqMul2X, pAdd0, bsMul2ZPacked_zero]
          | succ m => simp [seqMul2X, pAdd0, bsMul2ZPacked_zero]
  | 1, hB, i => by
      dsimp [wWeight, uWeight] at hB
      have hT1 : seqU B 1 = fun r => (2 * (seqT B 1 r).1, 2 * (seqT B 1 r).2) := by
        funext r; exact seqU_to_two_seqT B 0 (by dsimp [wWeight]; omega) r
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [hT1]
      have hD1 := seqT_digitSum (B := B) (k := 1) (by dsimp [tWeight]; omega)
      rw [seqOp_mul hD1 (by dsimp [tWeight]; omega)]
      dsimp [seqT, seqU, seqSwap4, pAdd0]; ext <;> dsimp <;> omega
  | j + 2, hB, i => by
      have hwRec := wWeight_rec j
      have hw1 : wWeight (j + 1) < B := by omega
      have hw0 : wWeight j < B := by omega
      have ih1 := seqU_to_two_seqT B (j + 1) hw1
      have ih0 := seqU_to_two_seqT B j hw0
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at ih1 ⊢
      have hu1B : uWeight (j + 1) < B := by dsimp [wWeight] at hw1; omega
      have hu0B : uWeight j < B := by dsimp [wWeight] at hw1; omega
      have hDu1 := seqU_digitSum (B := B) (k := j + 1) hu1B
      have hDu0 := seqU_digitSum (B := B) (k := j) hu0B
      have hDsw0 : ∀ r, DigitSum B (seqSwap4 (seqU B j) r).1 (4 * uWeight j) ∧
                        DigitSum B (seqSwap4 (seqU B j) r).2 (4 * uWeight j) := by
        intro r
        have hHR : HasRowDigits B (evalPairDigits B (swap4Digits (dssU B j))) (4 * uWeight j) :=
          ⟨swap4Digits (dssU B j), fun _ => rfl, by rw [sumPairDigits_swap4Digits, sumPairDigits_dssU]; exact Nat.le_refl _⟩
        rcases hHR.rowDigitSum r with ⟨h1, h2⟩
        rw [getPair0_eval_swap4Digits, funext (eval_dssU_eq_seqU B j hu0B)] at h1 h2
        exact ⟨h1, h2⟩
      have hDOp1 : ∀ r, DigitSum B (seqOp B (seqU B (j + 1)) r).1 (4 * uWeight (j + 1)) ∧
                        DigitSum B (seqOp B (seqU B (j + 1)) r).2 (4 * uWeight (j + 1)) := by
        intro r
        have hHR : HasRowDigits B (evalPairDigits B (zipAddDigits (mul2XDigits (dssU B (j + 1))) (mul2ZDigits (dssU B (j + 1))))) (4 * uWeight (j + 1)) := by
          refine ⟨_, fun _ => rfl, ?_⟩
          rw [sumPairDigits_zipAdd, sumPairDigits_mul2XDigits, sumPairDigits_mul2ZDigits, sumPairDigits_dssU]; omega
        rcases hHR.rowDigitSum r with ⟨ha, hb⟩
        have heq : getPair0 (evalPairDigits B (zipAddDigits (mul2XDigits (dssU B (j + 1))) (mul2ZDigits (dssU B (j + 1))))) r = seqOp B (seqU B (j + 1)) r := by
          rw [getPair0_eval_zipAdd, getPair0_eval_mul2XDigits, getPair0_eval_mul2ZDigits _ (by rw [sumPairDigits_dssU]; exact hu1B), funext (eval_dssU_eq_seqU B (j + 1) hu1B)]
          rfl
        rw [heq] at ha hb; exact ⟨ha, hb⟩
      have hU2 : seqU B (j + 2) = fun r => pAdd0 (seqOp B (seqU B (j + 1)) r) (seqSwap4 (seqU B j) r) := rfl
      have h4u1_4u0 : 4 * uWeight (j + 1) + 4 * uWeight j < B := by
        change uWeight (j + 2) < B
        have : 4 * uWeight (j + 2) + 8 * uWeight (j + 1) < B := hB
        omega
      rw [show j + 2 - 1 = j + 1 from rfl, hU2, seqOp_add hDOp1 hDsw0 h4u1_4u0,
          seqOp_swap4 hDu0 (by dsimp [wWeight] at hw1; omega)]
      have hSwRearr :
          pAdd0 (pAdd0 (seqOp B (seqOp B (seqU B (j + 1))) i) (seqSwap4 (seqOp B (seqU B j)) i))
                (seqSwap4 (fun r => (2 * (seqU B (j + 1) r).1, 2 * (seqU B (j + 1) r).2)) i) =
          pAdd0 (pAdd0 (seqOp B (seqOp B (seqU B (j + 1))) i)
                       (seqSwap4 (fun r => (2 * (seqOp B (seqU B j) r).1, 2 * (seqOp B (seqU B j) r).2)) i))
                (seqSwap4 (fun r =>
                  if j = 0 then (seqOp B (seqU B 0) r)
                  else pAdd0 (seqOp B (seqU B j) r)
                             (seqSwap4 (fun q => (2 * (seqU B (j - 1) q).1, 2 * (seqU B (j - 1) q).2)) r)) i) := by
        cases j with
        | zero =>
            simp only [↓reduceIte]; dsimp only [seqSwap4, pAdd0, seqU]
            ext <;> dsimp <;> omega
        | succ j' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; dsimp only [seqSwap4, pAdd0, seqU]
            ext <;> dsimp [pAdd0, seqSwap4] <;> omega
      rw [hSwRearr]
      have hTerm2 : seqSwap4 (fun r => (2 * (seqOp B (seqU B j) r).1, 2 * (seqOp B (seqU B j) r).2)) i =
          seqOp B (seqSwap4 (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2))) i := by
        have hD2u0 : ∀ r, DigitSum B (2 * (seqU B j r).1) (2 * uWeight j) ∧
                          DigitSum B (2 * (seqU B j r).2) (2 * uWeight j) := by
          intro r
          rcases hDu0 r with ⟨⟨d1, hd1, hs1⟩, ⟨d2, hd2, hs2⟩⟩
          exact ⟨⟨d1.map (fun x => 2 * x), by rw [packNat0_map_mul, ← hd1], by rw [sumNat0_map_mul]; omega⟩,
                 ⟨d2.map (fun x => 2 * x), by rw [packNat0_map_mul, ← hd2], by rw [sumNat0_map_mul]; omega⟩⟩
        have hmul : (fun r => (2 * (seqOp B (seqU B j) r).1, 2 * (seqOp B (seqU B j) r).2)) =
                    seqOp B (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2)) := by
          funext r; exact (seqOp_mul (m := 2) hDu0 (by dsimp [wWeight] at hw1; omega) r).symm
        rw [hmul, ← seqOp_swap4 hD2u0 (by dsimp [wWeight] at hw1; omega)]
      rw [hTerm2]
      have hD2sw : ∀ r, DigitSum B (seqSwap4 (fun q => (2 * (seqU B j q).1, 2 * (seqU B j q).2)) r).1 (8 * uWeight j) ∧
                        DigitSum B (seqSwap4 (fun q => (2 * (seqU B j q).1, 2 * (seqU B j q).2)) r).2 (8 * uWeight j) := by
        intro r
        rcases hDu0 r with ⟨⟨d1, hd1, hs1⟩, ⟨d2, hd2, hs2⟩⟩
        dsimp [seqSwap4]
        exact ⟨⟨d2.map (fun x => 8 * x), by rw [packNat0_map_mul, ← hd2]; omega, by rw [sumNat0_map_mul]; omega⟩,
               ⟨d1.map (fun x => 8 * x), by rw [packNat0_map_mul, ← hd1]; omega, by rw [sumNat0_map_mul]; omega⟩⟩

      rw [← seqOp_add hDOp1 hD2sw hw1 i]
      have hFun1 : (fun j_1 => pAdd0 (seqOp B (seqU B (j + 1)) j_1)
                     (seqSwap4 (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2)) j_1)) =
                   (fun j_1 => (2 * (seqT B (j + 2) j_1).1, 2 * (seqT B (j + 2) j_1).2)) := by
        funext r; exact ih1 r
      have hFun0 : (fun r =>
                     if j = 0 then seqOp B (seqU B 0) r
                     else pAdd0 (seqOp B (seqU B j) r)
                       (seqSwap4 (fun q => (2 * (seqU B (j - 1) q).1, 2 * (seqU B (j - 1) q).2)) r)) =
                   (fun r => (2 * (seqT B (j + 1) r).1, 2 * (seqT B (j + 1) r).2)) := by
        funext r; exact ih0 r
      rw [hFun1, hFun0]
      have h2t2B : 2 * (2 * tWeight (j + 2)) < B := by
        have htw : 2 * tWeight (j + 2) ≤ wWeight (j + 1) := two_tWeight_le_wWeight (j + 1)
        have hwb : 4 * wWeight (j + 1) + 4 * wWeight j < B := by rw [← hwRec]; exact hB
        omega
      have hDT2 := seqT_digitSum (B := B) (k := j + 2) (by omega)
      rw [seqOp_mul hDT2 h2t2B]
      dsimp [seqT, seqSwap4, pAdd0]; ext <;> dsimp <;> omega


/-! #### Clenshaw & Basis Linear Combination Equivalences -> `bsApplyHalfSum1ShotSafe_eq` -/

private theorem mul_const_mid (M c W : Nat) : M * (c * W) = c * (M * W) := by
  rw [← Nat.mul_assoc, Nat.mul_comm M c, Nat.mul_assoc]

private theorem bsScale_norm_mul_pow2 (c : BSInt) (e x y : Nat) :
    (if bsIsZero c then (0, 0)
     else bsScaleBSIntPacked (bsNorm (bsMul c (.pos (2 ^ e)))) x y) =
    bsScaleBSIntPacked c (2 ^ e * x) (2 ^ e * y) := by
  have hp : 0 < 2 ^ e := Nat.pow_pos (by decide)
  cases c with
  | pos m =>
      cases m with
      | zero => simp [bsIsZero, bsScaleBSIntPacked]
      | succ m' =>
          have hbz : bsIsZero (.pos (m' + 1)) = false := rfl
          rw [hbz]; simp only [Bool.false_eq_true, ↓reduceIte]
          change (((m' + 1) * 2 ^ e) * x, ((m' + 1) * 2 ^ e) * y) =
                 ((m' + 1) * (2 ^ e * x), (m' + 1) * (2 ^ e * y))
          rw [Nat.mul_assoc, Nat.mul_assoc]
  | neg m =>
      cases m with
      | zero => simp [bsIsZero, bsScaleBSIntPacked]
      | succ m' =>
          have hbz : bsIsZero (.neg (m' + 1)) = false := rfl
          rw [hbz]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hpos : 0 < (m' + 1) * 2 ^ e := Nat.mul_pos (Nat.succ_pos m') hp
          have hk : (m' + 1) * 2 ^ e = ((m' + 1) * 2 ^ e - 1) + 1 := by omega
          have hnorm : bsNorm (bsMul (.neg (m' + 1)) (.pos (2 ^ e))) = .neg ((m' + 1) * 2 ^ e) := by
            change bsNorm (bsNormNeg ((m' + 1) * 2 ^ e)) = .neg ((m' + 1) * 2 ^ e)
            rw [hk]; rfl
          rw [hnorm]
          dsimp [bsScaleBSIntPacked]
          rw [Nat.mul_assoc, Nat.mul_assoc]

private theorem bsMag_norm_mul_pow2 (c : BSInt) (e : Nat) :
    (if bsIsZero c then 0 else bsMag (bsNorm (bsMul c (.pos (2 ^ e))))) =
    bsMag c * 2 ^ e := by
  have hp : 0 < 2 ^ e := Nat.pow_pos (by decide)
  cases c with
  | pos m =>
      cases m with
      | zero => simp [bsIsZero, bsMag]
      | succ m' => rfl
  | neg m =>
      cases m with
      | zero => simp [bsIsZero, bsMag]
      | succ m' =>
          have hbz : bsIsZero (.neg (m' + 1)) = false := rfl
          rw [hbz]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hpos : 0 < (m' + 1) * 2 ^ e := Nat.mul_pos (Nat.succ_pos m') hp
          have hk : (m' + 1) * 2 ^ e = ((m' + 1) * 2 ^ e - 1) + 1 := by omega
          change bsMag (bsNorm (bsNormNeg ((m' + 1) * 2 ^ e))) = (m' + 1) * 2 ^ e
          rw [hk]; rfl

private theorem bsScale_pAdd0 (c : BSInt) (a b : Nat × Nat) :
    bsScaleBSIntPacked c (pAdd0 a b).1 (pAdd0 a b).2 =
      pAdd0 (bsScaleBSIntPacked c a.1 a.2) (bsScaleBSIntPacked c b.1 b.2) := by
  cases c <;> (dsimp [bsScaleBSIntPacked, pAdd0]; rw [Nat.left_distrib, Nat.left_distrib])

private theorem bsScale_pAdd0_mul (c : BSInt) (m : Nat) (a b : Nat × Nat) :
    pAdd0 (bsScaleBSIntPacked c (m * a.1) (m * a.2)) (bsScaleBSIntPacked c (m * b.1) (m * b.2)) =
      bsScaleBSIntPacked c (m * (pAdd0 a b).1) (m * (pAdd0 a b).2) := by
  cases c with
  | pos v =>
      dsimp [bsScaleBSIntPacked, pAdd0]
      rw [Nat.left_distrib, Nat.left_distrib, Nat.left_distrib, Nat.left_distrib]
  | neg v =>
      dsimp [bsScaleBSIntPacked, pAdd0]
      rw [Nat.left_distrib, Nat.left_distrib, Nat.left_distrib, Nat.left_distrib]

private theorem bsScale_swap4 (c : BSInt) (m : Nat) (a : Nat × Nat) :
    seqSwap4 (fun _ => bsScaleBSIntPacked c (m * a.1) (m * a.2)) 0 =
      bsScaleBSIntPacked c (m * (seqSwap4 (fun _ => a) 0).1) (m * (seqSwap4 (fun _ => a) 0).2) := by
  cases c with
  | pos v =>
      dsimp [seqSwap4, bsScaleBSIntPacked]
      ext <;> dsimp <;>
        (rw [← Nat.mul_assoc, Nat.mul_comm 4 v, Nat.mul_assoc]; congr 1;
         rw [← Nat.mul_assoc, Nat.mul_comm 4 m, Nat.mul_assoc])
  | neg v =>
      dsimp [seqSwap4, bsScaleBSIntPacked]
      ext <;> dsimp <;>
        (rw [← Nat.mul_assoc, Nat.mul_comm 4 v, Nat.mul_assoc]; congr 1;
         rw [← Nat.mul_assoc, Nat.mul_comm 4 m, Nat.mul_assoc])

private def seqBasisSum (B : Nat) : Nat → List BSInt → (Nat → Nat × Nat)
  | _, [] => fun _ => (0, 0)
  | k, c :: cs => fun i =>
      pAdd0 (bsScaleBSIntPacked c (2 ^ cs.length * (seqT B k i).1) (2 ^ cs.length * (seqT B k i).2))
            (seqBasisSum B (k + 1) cs i)

private def sAccModel : Nat → List BSInt → Nat
  | _, [] => 0
  | k, c :: cs => bsMag c * 2 ^ cs.length * tWeight k + sAccModel (k + 1) cs

private def seqUSum (B : Nat) : Nat → List BSInt → (Nat → Nat × Nat)
  | _, [] => fun _ => (0, 0)
  | j, d :: tl => fun i =>
      pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqU B j i).1) (2 ^ tl.length * (seqU B j i).2))
            (seqUSum B (j + 1) tl i)

private def sClen1 : Nat → List BSInt → Nat
  | _, [] => 0
  | j, d :: tl => bsMag d * 2 ^ tl.length * uWeight j + sClen1 (j + 1) tl

private def seqU2Sum (B : Nat) : List BSInt → (Nat → Nat × Nat)
  | [] => fun _ => (0, 0)
  | _ :: tl => seqUSum B 0 tl

private def sClen2 : List BSInt → Nat
  | [] => 0
  | _ :: tl => sClen1 0 tl

private def wClenSum : Nat → List BSInt → Nat
  | _, [] => 0
  | j, d :: tl => bsMag d * 2 ^ tl.length * wWeight j + wClenSum (j + 1) tl

private theorem sClen1_tail_lt {j : Nat} {d : BSInt} {tl : List BSInt} {B : Nat}
    (h : sClen1 j (d :: tl) < B) : sClen1 (j + 1) tl < B := by
  dsimp [sClen1] at h; omega

private theorem wClenSum_tail_lt {j : Nat} {d : BSInt} {tl : List BSInt} {B : Nat}
    (h : wClenSum j (d :: tl) < B) : wClenSum (j + 1) tl < B := by
  dsimp [wClenSum] at h; omega

private theorem sClen1_rec (j : Nat) :
    ∀ (tl : List BSInt), sClen1 (j + 2) tl = 4 * sClen1 (j + 1) tl + 4 * sClen1 j tl
  | [] => rfl
  | d :: tl => by
      have ih : sClen1 ((j + 1) + 2) tl = 4 * sClen1 ((j + 1) + 1) tl + 4 * sClen1 (j + 1) tl :=
        sClen1_rec (j + 1) tl
      change (bsMag d * 2 ^ tl.length) * (4 * uWeight (j + 1) + 4 * uWeight j) + sClen1 ((j + 1) + 2) tl =
        4 * ((bsMag d * 2 ^ tl.length) * uWeight (j + 1) + sClen1 ((j + 1) + 1) tl) +
        4 * ((bsMag d * 2 ^ tl.length) * uWeight j + sClen1 (j + 1) tl)
      rw [ih, Nat.left_distrib, mul_const_mid _ 4, mul_const_mid _ 4]
      omega

private theorem sClen1_step0 (ds : List BSInt) :
    sClen1 1 ds = 4 * sClen1 0 ds + 4 * sClen2 ds := by
  cases ds with
  | nil => rfl
  | cons d tl =>
      have h0 : sClen1 2 tl = 4 * sClen1 1 tl + 4 * sClen1 0 tl := sClen1_rec 0 tl
      change (bsMag d * 2 ^ tl.length) * 4 + sClen1 2 tl =
        4 * ((bsMag d * 2 ^ tl.length) * 1 + sClen1 1 tl) + 4 * sClen1 0 tl
      rw [h0]; omega

private theorem wClenSum_eq (ds : List BSInt) :
    wClenSum 0 ds = 4 * sClen1 0 ds + 8 * sClen2 ds := by
  have hAux : ∀ (j : Nat) (tl : List BSInt),
      wClenSum (j + 1) tl = 4 * sClen1 (j + 1) tl + 8 * sClen1 j tl := by
    intro j tl; induction tl generalizing j with
    | nil => rfl
    | cons d tl' ih =>
        have ih1 : wClenSum ((j + 1) + 1) tl' = 4 * sClen1 ((j + 1) + 1) tl' + 8 * sClen1 (j + 1) tl' :=
          ih (j + 1)
        change (bsMag d * 2 ^ tl'.length) * (4 * uWeight (j + 1) + 8 * uWeight j) + wClenSum ((j + 1) + 1) tl' =
          4 * ((bsMag d * 2 ^ tl'.length) * uWeight (j + 1) + sClen1 ((j + 1) + 1) tl') +
          8 * ((bsMag d * 2 ^ tl'.length) * uWeight j + sClen1 (j + 1) tl')
        rw [ih1, Nat.left_distrib, mul_const_mid _ 4, mul_const_mid _ 8]
        omega
  cases ds with
  | nil => rfl
  | cons d tl =>
      have h0 : wClenSum 1 tl = 4 * sClen1 1 tl + 8 * sClen1 0 tl := hAux 0 tl
      change (bsMag d * 2 ^ tl.length) * 4 + wClenSum 1 tl =
        4 * ((bsMag d * 2 ^ tl.length) * 1 + sClen1 1 tl) + 8 * sClen1 0 tl
      rw [h0]; omega

private theorem four_sClen1_le_wClenSum :
    ∀ (j : Nat) (tl : List BSInt), 4 * sClen1 (j + 1) tl ≤ wClenSum (j + 1) tl
  | _, [] => Nat.zero_le 0
  | j, d :: tl => by
      have h := wClenSum_eq (d :: tl)
      -- Even simpler: direct from hAux formula!
      have hAux : ∀ (k : Nat) (L : List BSInt), wClenSum (k + 1) L = 4 * sClen1 (k + 1) L + 8 * sClen1 k L := by
        intro k L; induction L generalizing k with
        | nil => rfl
        | cons x xs ih =>
            have ih1 := ih (k + 1)
            change (bsMag x * 2 ^ xs.length) * (4 * uWeight (k + 1) + 8 * uWeight k) + wClenSum ((k + 1) + 1) xs =
              4 * ((bsMag x * 2 ^ xs.length) * uWeight (k + 1) + sClen1 ((k + 1) + 1) xs) +
              8 * ((bsMag x * 2 ^ xs.length) * uWeight k + sClen1 (k + 1) xs)
            rw [ih1, Nat.left_distrib, mul_const_mid _ 4, mul_const_mid _ 8]; omega
      rw [hAux j (d :: tl)]; omega

private theorem two_sAccModel_le_wClenSum :
    ∀ (j : Nat) (ds : List BSInt), 2 * sAccModel (j + 1) ds ≤ wClenSum j ds
  | _, [] => Nat.zero_le 0
  | j, d :: tl => by
      have h1 := two_tWeight_le_wWeight j
      have h2 := two_sAccModel_le_wClenSum (j + 1) tl
      have hm : (bsMag d * 2 ^ tl.length) * (2 * tWeight (j + 1)) ≤
                (bsMag d * 2 ^ tl.length) * wWeight j :=
        Nat.mul_le_mul_left _ h1
      rw [mul_const_mid _ 2] at hm
      change 2 * ((bsMag d * 2 ^ tl.length) * tWeight (j + 1) + sAccModel ((j + 1) + 1) tl) ≤
             (bsMag d * 2 ^ tl.length) * wWeight j + wClenSum (j + 1) tl
      omega

private theorem bsScale_zero_mag {c : BSInt} (hc : bsMag c = 0) (x y : Nat) :
    bsScaleBSIntPacked c x y = (0, 0) := by
  cases c <;> (dsimp [bsMag] at hc; subst hc; simp [bsScaleBSIntPacked])

private theorem seqOp_zero (B i : Nat) : seqOp B (fun _ => (0, 0)) i = (0, 0) := by
  cases i with
  | zero => simp [seqOp, seqMul2X, bsMul2ZPacked_zero]
  | succ j => cases j <;> simp [seqOp, seqMul2X, pAdd0, bsMul2ZPacked_zero]

private theorem scale_seqU_digitSum {B j : Nat} (d : BSInt) (p2 : Nat) (hp2 : 0 < p2)
    (hlt : (bsMag d * p2) * uWeight j < B) (r : Nat) :
    DigitSum B (bsScaleBSIntPacked d (p2 * (seqU B j r).1) (p2 * (seqU B j r).2)).1 ((bsMag d * p2) * uWeight j) ∧
    DigitSum B (bsScaleBSIntPacked d (p2 * (seqU B j r).1) (p2 * (seqU B j r).2)).2 ((bsMag d * p2) * uWeight j) := by
  by_cases hd0 : bsMag d = 0
  · rw [bsScale_zero_mag hd0]; exact ⟨⟨[], rfl, Nat.zero_le _⟩, ⟨[], rfl, Nat.zero_le _⟩⟩
  · have huB : uWeight j < B := by
      have : 1 * uWeight j ≤ (bsMag d * p2) * uWeight j :=
        Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hd0) hp2)
      omega
    rcases seqU_digitSum (B := B) (k := j) huB r with ⟨⟨dp, hdp, hsp⟩, ⟨dn, hdn, hsn⟩⟩
    cases d with
    | pos m =>
        dsimp [bsScaleBSIntPacked, bsMag]
        exact ⟨⟨dp.map (fun x => (m * p2) * x), by rw [packNat0_map_mul, ← hdp, Nat.mul_assoc],
                by rw [sumNat0_map_mul]; exact Nat.mul_le_mul_left _ hsp⟩,
               ⟨dn.map (fun x => (m * p2) * x), by rw [packNat0_map_mul, ← hdn, Nat.mul_assoc],
                by rw [sumNat0_map_mul]; exact Nat.mul_le_mul_left _ hsn⟩⟩
    | neg m =>
        dsimp [bsScaleBSIntPacked, bsMag]
        exact ⟨⟨dn.map (fun x => (m * p2) * x), by rw [packNat0_map_mul, ← hdn, Nat.mul_assoc],
                by rw [sumNat0_map_mul]; exact Nat.mul_le_mul_left _ hsn⟩,
               ⟨dp.map (fun x => (m * p2) * x), by rw [packNat0_map_mul, ← hdp, Nat.mul_assoc],
                by rw [sumNat0_map_mul]; exact Nat.mul_le_mul_left _ hsp⟩⟩

private theorem seqUSum_digitSum {B : Nat} :
    ∀ (j : Nat) (tl : List BSInt), sClen1 j tl < B →
      ∀ i, DigitSum B (seqUSum B j tl i).1 (sClen1 j tl) ∧
           DigitSum B (seqUSum B j tl i).2 (sClen1 j tl)
  | _, [], _, _ => ⟨DigitSum.zero B, DigitSum.zero B⟩
  | j, d :: tl, hlt, i => by
      have htlB : sClen1 (j + 1) tl < B := sClen1_tail_lt hlt
      rcases seqUSum_digitSum (j + 1) tl htlB i with ⟨⟨dt1, hdt1, hst1⟩, ⟨dt2, hdt2, hst2⟩⟩
      have hHdLt : (bsMag d * 2 ^ tl.length) * uWeight j < B := by dsimp [sClen1] at hlt; omega
      rcases scale_seqU_digitSum d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHdLt i with
        ⟨⟨da1, hda1, hsa1⟩, ⟨da2, hda2, hsa2⟩⟩
      dsimp [seqUSum, sClen1, pAdd0]
      exact ⟨⟨vecAddNat0 da1 dt1, by rw [packNat0_vecAddNat0, ← hda1, ← hdt1],
              by rw [sumNat0_vecAddNat0]; omega⟩,
             ⟨vecAddNat0 da2 dt2, by rw [packNat0_vecAddNat0, ← hda2, ← hdt2],
              by rw [sumNat0_vecAddNat0]; omega⟩⟩

private theorem seqOp_bsScale_term {B j : Nat} (d : BSInt) (p2 : Nat) (hp2 : 0 < p2)
    (hlt : (bsMag d * p2) * uWeight j < B) (i : Nat) :
    seqOp B (fun r => bsScaleBSIntPacked d (p2 * (seqU B j r).1) (p2 * (seqU B j r).2)) i =
      bsScaleBSIntPacked d (p2 * (seqOp B (seqU B j) i).1) (p2 * (seqOp B (seqU B j) i).2) := by
  by_cases hd0 : bsMag d = 0
  · have hfn : (fun r => bsScaleBSIntPacked d (p2 * (seqU B j r).1) (p2 * (seqU B j r).2)) =
               (fun _ => (0, 0)) := by funext _; exact bsScale_zero_mag hd0 _ _
    rw [hfn, seqOp_zero, bsScale_zero_mag hd0]
  · have hdPos : 1 ≤ bsMag d := Nat.pos_of_ne_zero hd0
    have huB : uWeight j < B := by
      have : 1 * uWeight j ≤ (bsMag d * p2) * uWeight j :=
        Nat.mul_le_mul_right (uWeight j) (Nat.mul_pos hdPos hp2)
      omega
    have hDu := seqU_digitSum (B := B) (k := j) huB
    have hltAssoc : bsMag d * (p2 * uWeight j) < B := by rw [← Nat.mul_assoc]; exact hlt
    have hp2B : p2 * uWeight j < B := by
      have : 1 * (p2 * uWeight j) ≤ bsMag d * (p2 * uWeight j) := Nat.mul_le_mul_right _ hdPos
      omega
    let fScaled : Nat → Nat × Nat := fun r => (p2 * (seqU B j r).1, p2 * (seqU B j r).2)
    have hDp2 : ∀ r, DigitSum B (fScaled r).1 (p2 * uWeight j) ∧
                     DigitSum B (fScaled r).2 (p2 * uWeight j) := by
      intro r; rcases hDu r with ⟨⟨d1, hd1, hs1⟩, ⟨d2, hd2, hs2⟩⟩
      exact ⟨⟨d1.map (fun x => p2 * x), by rw [packNat0_map_mul, ← hd1], by rw [sumNat0_map_mul]; exact Nat.mul_le_mul_left _ hs1⟩,
             ⟨d2.map (fun x => p2 * x), by rw [packNat0_map_mul, ← hd2], by rw [sumNat0_map_mul]; exact Nat.mul_le_mul_left _ hs2⟩⟩
    change seqOp B (fun r => bsScaleBSIntPacked d (fScaled r).1 (fScaled r).2) i = _
    rw [seqOp_scale d hDp2 hltAssoc i]
    dsimp only [fScaled]
    rw [seqOp_mul hDu hp2B i]

private theorem seqUSum_rec_step {B : Nat} :
    ∀ (j : Nat) (tl : List BSInt), sClen1 (j + 2) tl < B →
      ∀ i, pAdd0 (seqOp B (seqUSum B (j + 1) tl) i) (seqSwap4 (seqUSum B j tl) i) =
           seqUSum B (j + 2) tl i
  | _, [], _, i => by dsimp [seqUSum]; rw [seqOp_zero]; rfl
  | j, d :: tl, hlt, i => by
      have hRec := sClen1_rec j (d :: tl)
      have htlB : sClen1 ((j + 1) + 2) tl < B := sClen1_tail_lt hlt
      have ih := seqUSum_rec_step (j + 1) tl htlB i
      have hs1B : sClen1 (j + 1) (d :: tl) < B := by omega
      have htl2B : sClen1 (j + 2) tl < B := sClen1_tail_lt hs1B
      have hHd1Lt : (bsMag d * 2 ^ tl.length) * uWeight (j + 1) < B := by dsimp [sClen1] at hs1B; omega
      have hTermD := scale_seqU_digitSum d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHd1Lt
      have hRestD := seqUSum_digitSum (j + 2) tl htl2B
      have hSum1B : (bsMag d * 2 ^ tl.length) * uWeight (j + 1) + sClen1 (j + 2) tl < B := hs1B
      change pAdd0 (seqOp B (fun r => pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqU B (j + 1) r).1) (2 ^ tl.length * (seqU B (j + 1) r).2)) (seqUSum B (j + 2) tl r)) i)
                   (seqSwap4 (fun r => pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqU B j r).1) (2 ^ tl.length * (seqU B j r).2)) (seqUSum B (j + 1) tl r)) i) = _
      rw [seqOp_add hTermD hRestD hSum1B i,
          seqOp_bsScale_term d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHd1Lt i]
      have hSw : seqSwap4 (fun r => pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqU B j r).1) (2 ^ tl.length * (seqU B j r).2)) (seqUSum B (j + 1) tl r)) i =
          pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqSwap4 (seqU B j) i).1) (2 ^ tl.length * (seqSwap4 (seqU B j) i).2))
                (seqSwap4 (seqUSum B (j + 1) tl) i) := by
        have h1 := congrArg Prod.fst (bsScale_swap4 d (2 ^ tl.length) (seqU B j i))
        have h2 := congrArg Prod.snd (bsScale_swap4 d (2 ^ tl.length) (seqU B j i))
        dsimp [seqSwap4, pAdd0] at h1 h2 ⊢
        rw [Nat.left_distrib, Nat.left_distrib, h1, h2]
      rw [hSw]
      have hRearr : ∀ a b c e : Nat × Nat, pAdd0 (pAdd0 a b) (pAdd0 c e) = pAdd0 (pAdd0 a c) (pAdd0 b e) := by
        intro a b c e; dsimp [pAdd0]; ext <;> dsimp <;> omega
      rw [hRearr, ih, bsScale_pAdd0_mul]
      rfl

private theorem seqUSum_step0 {B : Nat} (ds : List BSInt) (hlt : sClen1 1 ds < B) (i : Nat) :
    pAdd0 (seqOp B (seqUSum B 0 ds) i) (seqSwap4 (seqU2Sum B ds) i) = seqUSum B 1 ds i := by
  cases ds with
  | nil => dsimp [seqUSum, seqU2Sum]; rw [seqOp_zero]; rfl
  | cons d tl =>
      have htl2 : sClen1 2 tl < B := sClen1_tail_lt hlt
      have hRec := seqUSum_rec_step 0 tl htl2 i
      have h0B : sClen1 0 (d :: tl) < B := by have := sClen1_step0 (d :: tl); omega
      have htl1 : sClen1 1 tl < B := sClen1_tail_lt h0B
      have hHd0Lt : (bsMag d * 2 ^ tl.length) * uWeight 0 < B := by dsimp [sClen1] at h0B; omega
      have hTermD := scale_seqU_digitSum d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHd0Lt
      have hRestD := seqUSum_digitSum 1 tl htl1
      change pAdd0 (seqOp B (fun r => pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqU B 0 r).1) (2 ^ tl.length * (seqU B 0 r).2)) (seqUSum B 1 tl r)) i)
                   (seqSwap4 (seqUSum B 0 tl) i) = _
      rw [seqOp_add hTermD hRestD h0B i,
          seqOp_bsScale_term d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHd0Lt i]
      have hAssoc : ∀ a b c : Nat × Nat, pAdd0 (pAdd0 a b) c = pAdd0 a (pAdd0 b c) := by
        intro a b c; dsimp [pAdd0]; ext <;> dsimp <;> omega
      rw [hAssoc, hRec]; rfl

private theorem seqUSum_final_two_seqT {B : Nat} (ds : List BSInt) (hlt : wClenSum 0 ds < B) (i : Nat) :
    pAdd0 (seqOp B (seqUSum B 0 ds) i)
          (seqSwap4 (fun r => (2 * (seqU2Sum B ds r).1, 2 * (seqU2Sum B ds r).2)) i) =
      (2 * (seqBasisSum B 1 ds i).1, 2 * (seqBasisSum B 1 ds i).2) := by
  have hTail : ∀ (j : Nat) (tl : List BSInt), wClenSum (j + 1) tl < B →
      pAdd0 (seqOp B (seqUSum B (j + 1) tl) i)
            (seqSwap4 (fun r => (2 * (seqUSum B j tl r).1, 2 * (seqUSum B j tl r).2)) i) =
        (2 * (seqBasisSum B (j + 2) tl i).1, 2 * (seqBasisSum B (j + 2) tl i).2) := by
    intro j tl; induction tl generalizing j with
    | nil => intro _; dsimp [seqUSum, seqBasisSum]; rw [seqOp_zero]; rfl
    | cons d tl' ih =>
        intro hwB
        have ih' := ih (j + 1) (wClenSum_tail_lt hwB)
        have hs1B : sClen1 (j + 1) (d :: tl') < B := by
          have := four_sClen1_le_wClenSum j (d :: tl'); omega
        have htl2B : sClen1 (j + 2) tl' < B := sClen1_tail_lt hs1B
        have hHd1Lt : (bsMag d * 2 ^ tl'.length) * uWeight (j + 1) < B := by dsimp [sClen1] at hs1B; omega
        have hTermD := scale_seqU_digitSum d (2 ^ tl'.length) (Nat.pow_pos (by decide)) hHd1Lt
        have hRestD := seqUSum_digitSum (j + 2) tl' htl2B
        change pAdd0 (seqOp B (fun r => pAdd0 (bsScaleBSIntPacked d (2 ^ tl'.length * (seqU B (j + 1) r).1) (2 ^ tl'.length * (seqU B (j + 1) r).2)) (seqUSum B (j + 2) tl' r)) i)
                     (seqSwap4 (fun r => (2 * (pAdd0 (bsScaleBSIntPacked d (2 ^ tl'.length * (seqU B j r).1) (2 ^ tl'.length * (seqU B j r).2)) (seqUSum B (j + 1) tl' r)).1,
                                          2 * (pAdd0 (bsScaleBSIntPacked d (2 ^ tl'.length * (seqU B j r).1) (2 ^ tl'.length * (seqU B j r).2)) (seqUSum B (j + 1) tl' r)).2)) i) = _
        rw [seqOp_add hTermD hRestD hs1B i,
            seqOp_bsScale_term d (2 ^ tl'.length) (Nat.pow_pos (by decide)) hHd1Lt i]
        have hSw2 : seqSwap4 (fun r => (2 * (pAdd0 (bsScaleBSIntPacked d (2 ^ tl'.length * (seqU B j r).1) (2 ^ tl'.length * (seqU B j r).2)) (seqUSum B (j + 1) tl' r)).1,
                                        2 * (pAdd0 (bsScaleBSIntPacked d (2 ^ tl'.length * (seqU B j r).1) (2 ^ tl'.length * (seqU B j r).2)) (seqUSum B (j + 1) tl' r)).2)) i =
            pAdd0 (bsScaleBSIntPacked d (2 ^ tl'.length * (seqSwap4 (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2)) i).1)
                                        (2 ^ tl'.length * (seqSwap4 (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2)) i).2))
                  (seqSwap4 (fun r => (2 * (seqUSum B (j + 1) tl' r).1, 2 * (seqUSum B (j + 1) tl' r).2)) i) := by
          have h42 : ∀ a b c : Nat, 4 * (2 * (a * (b * c))) = a * (b * (4 * (2 * c))) := by
            intro a b c
            rw [← Nat.mul_assoc, show 4 * 2 = 8 from rfl, ← Nat.mul_assoc,
                Nat.mul_comm 8 a, Nat.mul_assoc]
            congr 1
            rw [← Nat.mul_assoc, Nat.mul_comm 8 b, Nat.mul_assoc, ← Nat.mul_assoc 4 2 c]
          cases d with
          | pos m =>
              dsimp [seqSwap4, bsScaleBSIntPacked, pAdd0]; ext <;> dsimp <;>
                (rw [Nat.left_distrib, Nat.left_distrib]; congr 1; exact h42 m _ _)
          | neg m =>
              dsimp [seqSwap4, bsScaleBSIntPacked, pAdd0]; ext <;> dsimp <;>
                (rw [Nat.left_distrib, Nat.left_distrib]; congr 1; exact h42 m _ _)
        rw [hSw2]
        have hRearr : ∀ a b c e : Nat × Nat, pAdd0 (pAdd0 a b) (pAdd0 c e) = pAdd0 (pAdd0 a c) (pAdd0 b e) := by
          intro a b c e; dsimp [pAdd0]; ext <;> dsimp <;> omega
        rw [hRearr, ih', bsScale_pAdd0_mul]
        have hHeadEq : bsScaleBSIntPacked d (2 ^ tl'.length * (pAdd0 (seqOp B (seqU B (j + 1)) i) (seqSwap4 (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2)) i)).1)
                                            (2 ^ tl'.length * (pAdd0 (seqOp B (seqU B (j + 1)) i) (seqSwap4 (fun r => (2 * (seqU B j r).1, 2 * (seqU B j r).2)) i)).2) =
                       (2 * (bsScaleBSIntPacked d (2 ^ tl'.length * (seqT B (j + 2) i).1) (2 ^ tl'.length * (seqT B (j + 2) i).2)).1,
                        2 * (bsScaleBSIntPacked d (2 ^ tl'.length * (seqT B (j + 2) i).1) (2 ^ tl'.length * (seqT B (j + 2) i).2)).2) := by
          by_cases hd0 : bsMag d = 0
          · rw [bsScale_zero_mag hd0, bsScale_zero_mag hd0]; simp
          · have hwjB : wWeight (j + 1) < B := by
              dsimp [wClenSum] at hwB
              have : 1 * wWeight (j + 1) ≤ (bsMag d * 2 ^ tl'.length) * wWeight (j + 1) :=
                Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pow_pos (by decide)))
              omega
            have hu2t := seqU_to_two_seqT B (j + 1) hwjB i
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hu2t
            rw [hu2t]
            cases d <;> (dsimp [bsScaleBSIntPacked]; ext <;> dsimp <;>
              rw [mul_const_mid _ 2, mul_const_mid _ 2])
        rw [hHeadEq, show (j + 1) + 2 = (j + 2) + 1 by omega]
        dsimp [seqBasisSum, pAdd0]; ext <;> dsimp <;> omega
  cases ds with
  | nil => dsimp [seqUSum, seqU2Sum, seqBasisSum]; rw [seqOp_zero]; rfl
  | cons d tl =>
      have hTail' := hTail 0 tl (wClenSum_tail_lt hlt)
      have h0B : sClen1 0 (d :: tl) < B := by have := wClenSum_eq (d :: tl); omega
      have htl1 : sClen1 1 tl < B := sClen1_tail_lt h0B
      have hHd0Lt : (bsMag d * 2 ^ tl.length) * uWeight 0 < B := by dsimp [sClen1] at h0B; omega
      have hTermD := scale_seqU_digitSum d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHd0Lt
      have hRestD := seqUSum_digitSum 1 tl htl1
      change pAdd0 (seqOp B (fun r => pAdd0 (bsScaleBSIntPacked d (2 ^ tl.length * (seqU B 0 r).1) (2 ^ tl.length * (seqU B 0 r).2)) (seqUSum B 1 tl r)) i)
                   (seqSwap4 (fun r => (2 * (seqUSum B 0 tl r).1, 2 * (seqUSum B 0 tl r).2)) i) = _
      rw [seqOp_add hTermD hRestD h0B i,
          seqOp_bsScale_term d (2 ^ tl.length) (Nat.pow_pos (by decide)) hHd0Lt i]
      have hAssoc : ∀ a b c : Nat × Nat, pAdd0 (pAdd0 a b) c = pAdd0 a (pAdd0 b c) := by
        intro a b c; dsimp [pAdd0]; ext <;> dsimp <;> omega
      rw [hAssoc, hTail']
      have hHead0 : bsScaleBSIntPacked d (2 ^ tl.length * (seqOp B (seqU B 0) i).1)
                                         (2 ^ tl.length * (seqOp B (seqU B 0) i).2) =
                    (2 * (bsScaleBSIntPacked d (2 ^ tl.length * (seqT B 1 i).1) (2 ^ tl.length * (seqT B 1 i).2)).1,
                     2 * (bsScaleBSIntPacked d (2 ^ tl.length * (seqT B 1 i).1) (2 ^ tl.length * (seqT B 1 i).2)).2) := by
        by_cases hd0 : bsMag d = 0
        · rw [bsScale_zero_mag hd0, bsScale_zero_mag hd0]; simp
        · have hw0B : wWeight 0 < B := by
            dsimp [wClenSum] at hlt
            have : 1 * wWeight 0 ≤ (bsMag d * 2 ^ tl.length) * wWeight 0 :=
              Nat.mul_le_mul_right _ (Nat.mul_pos (Nat.pos_of_ne_zero hd0) (Nat.pow_pos (by decide)))
            omega
          have hu2t := seqU_to_two_seqT B 0 hw0B i
          simp only [↓reduceIte] at hu2t
          rw [hu2t]
          cases d <;> (dsimp [bsScaleBSIntPacked]; ext <;> dsimp <;>
            rw [mul_const_mid _ 2, mul_const_mid _ 2])
      rw [hHead0]
      dsimp [seqBasisSum, pAdd0]; ext <;> dsimp <;> omega

private theorem bsHSClenshawLoop_append (B : Nat) (xs ys : List BSInt)
    (p2 : Nat) (b1 b2 : List (Nat × Nat)) (s1 s2 : Nat) :
    bsHSClenshawLoop B (xs ++ ys) p2 b1 b2 s1 s2 =
      match bsHSClenshawLoop B xs p2 b1 b2 s1 s2 with
      | (b1', b2', p2', s1', s2') => bsHSClenshawLoop B ys p2' b1' b2' s1' s2' := by
  induction xs generalizing p2 b1 b2 s1 s2 with
  | nil => rfl
  | cons ck tl ih => exact ih (2 * p2) _ b1 _ s1

private theorem bsHSClenshawLoop_scalars (B : Nat) :
    ∀ (ds : List BSInt),
      let r := bsHSClenshawLoop B ds.reverse 1 [] [] 0 0
      r.2.2.1 = 2 ^ ds.length ∧ r.2.2.2.1 = sClen1 0 ds ∧ r.2.2.2.2 = sClen2 ds
  | [] => ⟨rfl, rfl, rfl⟩
  | d :: tl => by
      rcases hRec : bsHSClenshawLoop B tl.reverse 1 [] [] 0 0 with ⟨b1, b2, p2, s1, s2⟩
      have ih := bsHSClenshawLoop_scalars B tl
      rw [hRec] at ih
      rcases ih with ⟨hp2, hs1, hs2⟩
      dsimp only at hp2 hs1 hs2 ⊢
      rw [List.reverse_cons, bsHSClenshawLoop_append, hRec]
      dsimp only [bsHSClenshawLoop]
      subst hp2; subst hs1; subst hs2
      refine ⟨by rw [List.length_cons, Nat.pow_succ']; rfl, ?_, rfl⟩
      dsimp [sClen1, uWeight]; rw [sClen1_step0]; omega

private theorem bsHSClenshawLoop_spec {B : Nat} :
    ∀ (ds : List BSInt), sClen1 0 ds < B → sClen2 ds < B →
      let r := bsHSClenshawLoop B ds.reverse 1 [] [] 0 0
      let b1 := r.1
      let b2 := r.2.1
      NoTrailingZeroPair b1 ∧ NoTrailingZeroPair b2 ∧
      ((b1 = [] ∧ b2 = []) ∨ (0 < b1.length ∧ b2.length < b1.length)) ∧
      HasRowDigits B b1 (sClen1 0 ds) ∧
      HasRowDigits B b2 (sClen2 ds) ∧
      (∀ i, getPair0 b1 i = seqUSum B 0 ds i) ∧
      (∀ i, getPair0 b2 i = seqU2Sum B ds i)
  | [], _, _ =>
      ⟨trivial, trivial, Or.inl ⟨rfl, rfl⟩, HasRowDigits.nil B, HasRowDigits.nil B,
       fun _ => rfl, fun _ => rfl⟩
  | d :: tl, hs1B, hs2B => by
      have htl1B : sClen1 0 tl < B := hs2B
      have htl2B : sClen2 tl < B := by
        cases tl with
        | nil => dsimp [sClen2]; omega
        | cons d1 tl1 =>
            have h1tl : sClen1 1 (d1 :: tl1) < B := sClen1_tail_lt hs1B
            have h1 := sClen1_step0 (d1 :: tl1)
            dsimp [sClen2] at h1 ⊢; omega
      have ih := bsHSClenshawLoop_spec tl htl1B htl2B
      have hSc := bsHSClenshawLoop_scalars B tl
      rcases hRec : bsHSClenshawLoop B tl.reverse 1 [] [] 0 0 with ⟨b1, b2, p2, s1, s2⟩
      rw [hRec] at ih hSc
      rcases ih with ⟨hntz1, hntz2, hlen12, hHR1, hHR2, hget1, hget2⟩
      rcases hSc with ⟨hp2, _, _⟩
      dsimp only at hntz1 hntz2 hlen12 hHR1 hHR2 hget1 hget2 hp2 ⊢
      rw [List.reverse_cons, bsHSClenshawLoop_append, hRec]
      dsimp only [bsHSClenshawLoop]
      rw [bsNormPairList_id]
      let bk0 := bsHSNextTk B (bsHSMul2XPacked b1) b1 b2 []
      let bk := bsHSAddConstRow0 d p2 bk0
      have hlenWeak : (b1 = [] ∧ b2 = []) ∨ (0 < b1.length ∧ b2.length ≤ b1.length) := by
        rcases hlen12 with h | ⟨hp, hlt⟩
        · exact Or.inl h
        · exact Or.inr ⟨hp, Nat.le_of_lt hlt⟩
      have hHRbk0 : HasRowDigits B bk0 (4 * sClen1 0 tl + 4 * sClen2 tl) :=
        hHR1.nextTk hHR2 htl1B hlenWeak
      rcases bsHSAddConstRow0_spec B d p2 bk0 hHRbk0 with ⟨hBkGet, hHRbk, hBkShape⟩
      have hntzBk0_len :
          (b1 = [] → bk0 = []) ∧
          (0 < b1.length → bk0.length = b1.length + 1 ∧ NoTrailingZeroPair bk0) := by
        refine ⟨fun hb1 => ?_, fun hpos => ?_⟩
        · rcases hlen12 with ⟨_, hb2⟩ | ⟨hp, _⟩
          · subst hb1; subst hb2; rfl
          · subst hb1; simp at hp
        · rcases hlen12 with ⟨hb1, _⟩ | ⟨_, hlt2⟩
          · subst hb1; simp at hpos
          · have hne1 : b1 ≠ [] := by intro h; subst h; simp at hpos
            have hX := bsHSMul2XPacked_spec b1
            have hXlen : (bsHSMul2XPacked b1).length = b1.length + 1 := hX.2.1 hne1
            have hNtk := bsHSNextTk_spec B (bsHSMul2XPacked b1) b1 b2 (by omega) (by omega)
            exact ⟨by dsimp [bk0]; rw [hNtk.1, hXlen],
                   hNtk.2.1 (hX.2.2 hntz1) (by omega) (by omega)⟩
      have hp2Pos : 0 < p2 := by rw [hp2]; exact Nat.pow_pos (by decide)
      have hShapeNext : NoTrailingZeroPair bk ∧
          ((bk = [] ∧ b1 = []) ∨ (0 < bk.length ∧ b1.length < bk.length)) := by
        rcases hlen12 with ⟨hb1, _⟩ | ⟨hpos1, _⟩
        · have hbk0Nil : bk0 = [] := hntzBk0_len.1 hb1
          rcases (hBkShape (by rw [hbk0Nil]; trivial) hp2Pos).1 hbk0Nil with ⟨hZ, hNZ⟩
          by_cases hdz : bsIsZero d = true
          · have hbkNil : bk = [] := hZ hdz
            exact ⟨by rw [hbkNil]; trivial, Or.inl ⟨hbkNil, hb1⟩⟩
          · have hdzF : bsIsZero d = false := Bool.eq_false_iff.mpr hdz
            rcases hNZ hdzF with ⟨hl1, hntzBk⟩
            exact ⟨hntzBk, Or.inr ⟨by dsimp [bk]; omega, by subst hb1; dsimp [bk, List.length]; omega⟩⟩
        · rcases hntzBk0_len.2 hpos1 with ⟨hbk0Len, hbk0Ntz⟩
          rcases (hBkShape hbk0Ntz hp2Pos).2 (by omega) with ⟨hbkLen, hbkNtz⟩
          exact ⟨hbkNtz, Or.inr ⟨by dsimp [bk]; omega, by dsimp [bk]; omega⟩⟩
      have hHRbk' : HasRowDigits B bk (sClen1 0 (d :: tl)) := by
        apply hHRbk.mono
        rw [hp2]; dsimp [sClen1, uWeight]; rw [sClen1_step0]; omega
      have hGetBk : ∀ i, getPair0 bk i = seqUSum B 0 (d :: tl) i := by
        intro i
        rw [hBkGet i]
        have hLenX : b1.length ≤ (bsHSMul2XPacked b1).length ∧ b2.length ≤ (bsHSMul2XPacked b1).length := by
          rcases hlenWeak with ⟨rfl, rfl⟩ | ⟨hp, hle⟩
          · exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
          · have := (bsHSMul2XPacked_spec b1).2.1 (by intro h; subst h; simp at hp)
            omega
        have hbk0Get : getPair0 bk0 i = pAdd0 (seqOp B (seqUSum B 0 tl) i) (seqSwap4 (seqU2Sum B tl) i) := by
          dsimp [bk0]
          rw [(bsHSNextTk_spec B _ b1 b2 hLenX.1 hLenX.2).2.2 i,
              (bsHSMul2XPacked_spec b1).1 i,
              funext hget1, funext hget2]
          rfl
        have hs1tlB : sClen1 1 tl < B := sClen1_tail_lt hs1B
        have hRec0 := seqUSum_step0 tl hs1tlB i
        by_cases hi0 : i = 0
        · subst hi0
          simp only [↓reduceIte]
          have hbk0_0 : getPair0 bk0 0 = seqUSum B 1 tl 0 := by
            rw [← seqUSum_step0 tl hs1tlB 0]
            dsimp [bk0]
            rw [(bsHSNextTk_spec B _ b1 b2 hLenX.1 hLenX.2).2.2 0,
                (bsHSMul2XPacked_spec b1).1 0, funext hget1, funext hget2]
            rfl
          rw [hbk0_0, hp2]
          dsimp [seqUSum, seqU, pAdd0]
          cases d <;> (dsimp [bsScaleBSIntPacked]; (try rw [Nat.mul_one]); (try rw [Nat.mul_zero]); ext <;> dsimp <;> omega)
        · simp only [hi0, ↓reduceIte]
          rw [hbk0Get, hRec0]
          dsimp [seqUSum, seqU, pAdd0]
          simp only [hi0, ↓reduceIte, Nat.mul_zero]
          cases d <;> simp [bsScaleBSIntPacked]
      exact ⟨hShapeNext.1, hntz1, hShapeNext.2, hHRbk', hHR1, hGetBk, hget1⟩

/-! #### Basis Construction (`bsBuildHSBasisAux`) & Accumulation (`bsHSAccumBasisChecked`) -/

private def rawTk (B : Nat) : Nat → List (Nat × Nat)
  | 0 => [(1, 0)]
  | 1 => [(B, 0), (1, 0)]
  | k + 2 => bsNormPairList (bsHSNextTk B (bsHSMul2XPacked (rawTk B (k + 1))) (rawTk B (k + 1)) (rawTk B k) [])

private theorem rawTk_len_and_lead (B : Nat) :
    ∀ k : Nat, (rawTk B k).length = k + 1 ∧ getPair0 (rawTk B k) k = (1, 0)
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩
  | k + 2 => by
      rcases rawTk_len_and_lead B (k + 1) with ⟨hl1, hg1⟩
      rcases rawTk_len_and_lead B k with ⟨hl0, _⟩
      dsimp [rawTk]; rw [bsNormPairList_id]
      have hne1 : rawTk B (k + 1) ≠ [] := by intro h; rw [h] at hl1; simp at hl1
      have hX := bsHSMul2XPacked_spec (rawTk B (k + 1))
      have hXlen : (bsHSMul2XPacked (rawTk B (k + 1))).length = k + 3 := by rw [hX.2.1 hne1, hl1]
      have hNtk := bsHSNextTk_spec B (bsHSMul2XPacked (rawTk B (k + 1))) (rawTk B (k + 1)) (rawTk B k)
        (by omega) (by omega)
      refine ⟨by rw [hNtk.1, hXlen], ?_⟩
      have hGt1 : ∀ r m, r.length ≤ m → getPair0 r m = (0, 0) := by
        intro r; induction r with
        | nil => intro _ _; rfl
        | cons _ tl ih => intro m hm; cases m with | zero => simp at hm | succ m' => exact ih m' (by simp at hm; omega)
      rw [hNtk.2.2 (k + 2), hX.1 (k + 2)]
      dsimp [seqMul2X, pAdd0]
      rw [hg1, hGt1 (rawTk B (k + 1)) (k + 3) (by omega),
          hGt1 (rawTk B (k + 1)) (k + 2) (by omega),
          hGt1 (rawTk B k) (k + 2) (by omega),
          bsMul2ZPacked_zero]
      rfl

private theorem rawTk_spec {B : Nat} :
    ∀ (k : Nat), 2 * tWeight k < B →
      HasRowDigits B (rawTk B k) (2 * tWeight k) ∧
      (∀ i, getPair0 (rawTk B k) i = seqT B k i)
  | 0, _ =>
      ⟨⟨[([1], [])], fun i => by cases i <;> simp [rawTk, evalPairDigits, getPair0, packNat0],
        by dsimp [sumPairDigits, sumNat0, tWeight]; omega⟩,
       fun i => by cases i <;> simp [rawTk, getPair0, seqT]⟩
  | 1, _ =>
      ⟨⟨[([0, 1], []), ([1], [])], fun i => by
          cases i with
          | zero => simp [rawTk, evalPairDigits, getPair0, packNat0]
          | succ j => cases j <;> simp [rawTk, evalPairDigits, getPair0, packNat0],
        by dsimp [sumPairDigits, sumNat0, tWeight]; omega⟩,
       fun i => by
          cases i with
          | zero => simp [rawTk, getPair0, seqT]
          | succ j => cases j <;> simp [rawTk, getPair0, seqT]⟩
  | k + 2, hlt => by
      have hk1 : 2 * tWeight (k + 1) < B := by dsimp [tWeight] at hlt; omega
      have hk0 : 2 * tWeight k < B := by dsimp [tWeight] at hlt; omega
      rcases rawTk_spec (k + 1) hk1 with ⟨hHR1, hget1⟩
      rcases rawTk_spec k hk0 with ⟨hHR0, hget0⟩
      rcases rawTk_len_and_lead B (k + 1) with ⟨hl1, _⟩
      rcases rawTk_len_and_lead B k with ⟨hl0, _⟩
      dsimp [rawTk]; rw [bsNormPairList_id]
      have hlenW : (rawTk B (k + 1) = [] ∧ rawTk B k = []) ∨
                   (0 < (rawTk B (k + 1)).length ∧ (rawTk B k).length ≤ (rawTk B (k + 1)).length) :=
        Or.inr ⟨by omega, by omega⟩
      have hHR2 := hHR1.nextTk hHR0 hk1 hlenW
      have hne1 : rawTk B (k + 1) ≠ [] := by intro h; rw [h] at hl1; simp at hl1
      have hX := bsHSMul2XPacked_spec (rawTk B (k + 1))
      have hNtk := bsHSNextTk_spec B (bsHSMul2XPacked (rawTk B (k + 1))) (rawTk B (k + 1)) (rawTk B k)
        (by rw [hX.2.1 hne1]; omega) (by rw [hX.2.1 hne1]; omega)
      refine ⟨hHR2.mono (by dsimp [tWeight]; omega), fun i => ?_⟩
      rw [hNtk.2.2 i, hX.1 i, funext hget1, funext hget0]
      rfl

private theorem bsBuildHSBasisAux_eq_range (B : Nat) :
    ∀ (m j : Nat) (acc : List (List (Nat × Nat) × Nat)),
      acc.reverse = (List.range (j + 2)).map (fun k => (rawTk B k, tWeight k)) →
      bsBuildHSBasisAux B m (rawTk B j) (tWeight j) (rawTk B (j + 1)) (tWeight (j + 1)) acc =
        (List.range (j + 2 + m)).map (fun k => (rawTk B k, tWeight k))
  | 0, j, acc, hacc => by
      change bsRevPlain acc [] = _
      rw [bsRevPlain_eq0, List.append_nil, Nat.add_zero, hacc]
  | m + 1, j, acc, hacc => by
      have hStep : bsBuildHSBasisAux B (m + 1) (rawTk B j) (tWeight j) (rawTk B (j + 1)) (tWeight (j + 1)) acc =
          bsBuildHSBasisAux B m (rawTk B (j + 1)) (tWeight (j + 1)) (rawTk B (j + 2)) (tWeight (j + 2))
            ((rawTk B (j + 2), tWeight (j + 2)) :: acc) := by
        change (match bsForceNatOpt (Nat.add (Nat.mul 4 (tWeight (j + 1))) (Nat.mul 4 (tWeight j))) with
                | some sk2 => bsBuildHSBasisAux B m (rawTk B (j + 1)) (tWeight (j + 1)) (rawTk B (j + 2)) sk2 ((rawTk B (j + 2), sk2) :: acc)
                | none => []) = _
        rw [bsForceNatOpt_eq0]; rfl
      rw [hStep]
      have hacc' : ((rawTk B (j + 2), tWeight (j + 2)) :: acc).reverse =
          (List.range ((j + 2) + 1)).map (fun k => (rawTk B k, tWeight k)) := by
        conv => rhs; rw [List.range_succ, List.map_append, List.map_singleton]
        rw [List.reverse_cons, hacc]
      rw [bsBuildHSBasisAux_eq_range B m (j + 1) _ hacc']
      congr 2; omega

private theorem bsHSAddScaledRows_acc (sc : BSInt) :
    ∀ (fuel : Nat) (lA lT acc : List (Nat × Nat)),
      bsHSAddScaledRows sc fuel lA lT acc = acc.reverse ++ bsHSAddScaledRows sc fuel lA lT []
  | 0, lA, lT, acc => by
      change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
      rw [bsRevPlain_eq0]; rfl
  | fuel + 1, [], [], acc => by
      change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
      rw [bsRevPlain_eq0]; rfl
  | fuel + 1, (ap, an) :: as, [], acc => by
      change bsHSAddScaledRows sc fuel as [] ((ap, an) :: acc) =
        acc.reverse ++ bsHSAddScaledRows sc fuel as [] [(ap, an)]
      rw [bsHSAddScaledRows_acc sc fuel as [] ((ap, an) :: acc),
          bsHSAddScaledRows_acc sc fuel as [] [(ap, an)]]
      simp [List.reverse_cons, List.append_assoc]
  | fuel + 1, [], (tp, tn) :: ts, acc => by
      change bsHSAddScaledRows sc fuel [] ts (bsScaleBSIntPacked sc tp tn :: acc) =
        acc.reverse ++ bsHSAddScaledRows sc fuel [] ts [bsScaleBSIntPacked sc tp tn]
      rw [bsHSAddScaledRows_acc sc fuel [] ts (_ :: acc),
          bsHSAddScaledRows_acc sc fuel [] ts [_]]
      simp [List.reverse_cons, List.append_assoc]
  | fuel + 1, (ap, an) :: as, (tp, tn) :: ts, acc => by
      let d := bsScaleBSIntPacked sc tp tn
      change bsHSAddScaledRows sc fuel as ts ((ap + d.1, an + d.2) :: acc) =
        acc.reverse ++ bsHSAddScaledRows sc fuel as ts [(ap + d.1, an + d.2)]
      rw [bsHSAddScaledRows_acc sc fuel as ts (_ :: acc),
          bsHSAddScaledRows_acc sc fuel as ts [_]]
      simp [List.reverse_cons, List.append_assoc]

private theorem bsHSAddScaledRows_spec (B : Nat) (sc : BSInt) :
    ∀ (fuel : Nat) (lA lT : List (Nat × Nat)),
      lA.length < lT.length → lT.length ≤ fuel →
      (bsHSAddScaledRows sc fuel lA lT []).length = lT.length ∧
      (∀ i, getPair0 (bsHSAddScaledRows sc fuel lA lT []) i =
        pAdd0 (getPair0 lA i) (bsScaleBSIntPacked sc (getPair0 lT i).1 (getPair0 lT i).2)) ∧
      (∀ {sA sT : Nat}, HasRowDigits B lA sA → HasRowDigits B lT sT →
        HasRowDigits B (bsHSAddScaledRows sc fuel lA lT []) (sA + bsMag sc * sT)) ∧
      (bsIsZero sc = false → getPair0 lT (lT.length - 1) = (1, 0) →
        NoTrailingZeroPair (bsHSAddScaledRows sc fuel lA lT []))
  | 0, _, _, _, hle => by omega
  | fuel + 1, _, [], hlt, _ => by simp at hlt
  | fuel + 1, [], (tp, tn) :: ts, _, hle => by
      have hHead : bsHSAddScaledRows sc (fuel + 1) [] ((tp, tn) :: ts) [] =
          bsScaleBSIntPacked sc tp tn :: bsHSAddScaledRows sc fuel [] ts [] := by
        change bsHSAddScaledRows sc fuel [] ts [bsScaleBSIntPacked sc tp tn] = _
        rw [bsHSAddScaledRows_acc]; rfl
      rw [hHead]
      cases ts with
      | nil =>
          have hNil : bsHSAddScaledRows sc fuel [] [] [] = [] := by cases fuel <;> rfl
          rw [hNil]
          refine ⟨rfl, fun i => ?_, fun {sA sT} hA hT => ?_, fun hsc hlead => ?_⟩
          · cases i <;> (cases sc <;> simp [getPair0, pAdd0, bsScaleBSIntPacked])
          · rcases hA with ⟨dA, _, hsA⟩; rcases hT with ⟨dT, hevT, hsT⟩
            have hmle : bsMag sc * sumPairDigits dT ≤ bsMag sc * sT := Nat.mul_le_mul_left _ hsT
            refine ⟨scalePairDigits sc dT, fun i => ?_, by rw [sumPairDigits_scale]; omega⟩
            rw [getPair0_eval_scale, ← hevT i]
            cases i <;> (cases sc <;> simp [getPair0, bsScaleBSIntPacked])
          · dsimp [getPair0] at hlead
            injection hlead with h1 h2; subst h1; subst h2
            refine ⟨trivial, fun _ h0 => ?_⟩
            cases sc with
            | pos m =>
                dsimp [bsIsZero] at hsc; dsimp [bsScaleBSIntPacked] at h0
                injection h0 with hm _; have : m ≠ 0 := by intro h; subst h; simp at hsc
                omega
            | neg m =>
                dsimp [bsIsZero] at hsc; dsimp [bsScaleBSIntPacked] at h0
                injection h0 with _ hm; have : m ≠ 0 := by intro h; subst h; simp at hsc
                omega
      | cons t2 ts' =>
          have hle' : (t2 :: ts').length ≤ fuel := by simp at hle ⊢; omega
          rcases bsHSAddScaledRows_spec B sc fuel [] (t2 :: ts') (by simp) hle' with
            ⟨hlen, hget, hHR, hntz⟩
          refine ⟨by simp [hlen], fun i => ?_, fun {sA sT} hA hT => ?_, fun hsc hlead => ?_⟩
          · cases i with
            | zero => simp [getPair0, pAdd0]
            | succ j => simpa [getPair0] using hget j
          · rcases hA with ⟨dA, hevA, hsA⟩; rcases hT with ⟨dT, hevT, hsT⟩
            have hmle : bsMag sc * sumPairDigits dT ≤ bsMag sc * sT := Nat.mul_le_mul_left _ hsT
            refine ⟨zipAddDigits dA (scalePairDigits sc dT), fun i => ?_,
                    by rw [sumPairDigits_zipAdd, sumPairDigits_scale]; omega⟩
            rw [getPair0_eval_zipAdd, getPair0_eval_scale, ← hevA i, ← hevT i]
            cases i with
            | zero =>
                have : getPair0 ([] : List (Nat × Nat)) 0 = (0, 0) := rfl
                rw [this]; simp [getPair0, pAdd0]
            | succ j => simpa [getPair0] using hget j
          · have hOutNe : bsHSAddScaledRows sc fuel [] (t2 :: ts') [] ≠ [] := by
              intro h; rw [h] at hlen; simp at hlen
            exact ⟨hntz hsc (by simpa [getPair0] using hlead), fun h => False.elim (hOutNe h)⟩
  | fuel + 1, (ap, an) :: as, (tp, tn) :: ts, hlt, hle => by
      simp only [List.length_cons] at hlt hle
      let d := bsScaleBSIntPacked sc tp tn
      have hHead : bsHSAddScaledRows sc (fuel + 1) ((ap, an) :: as) ((tp, tn) :: ts) [] =
          (ap + d.1, an + d.2) :: bsHSAddScaledRows sc fuel as ts [] := by
        change bsHSAddScaledRows sc fuel as ts [(ap + d.1, an + d.2)] = _
        rw [bsHSAddScaledRows_acc]; rfl
      rw [hHead]
      have htsNe : ts ≠ [] := by intro h; subst h; simp at hlt
      rcases bsHSAddScaledRows_spec B sc fuel as ts (by omega) (by omega) with
        ⟨hlen, hget, hHR, hntz⟩
      refine ⟨by simp [hlen], fun i => ?_, fun {sA sT} hA hT => ?_, fun hsc hlead => ?_⟩
      · cases i with
        | zero => rfl
        | succ j => exact hget j
      · rcases hA with ⟨dA, hevA, hsA⟩; rcases hT with ⟨dT, hevT, hsT⟩
        have hmle : bsMag sc * sumPairDigits dT ≤ bsMag sc * sT := Nat.mul_le_mul_left _ hsT
        refine ⟨zipAddDigits dA (scalePairDigits sc dT), fun i => ?_,
                by rw [sumPairDigits_zipAdd, sumPairDigits_scale]; omega⟩
        rw [getPair0_eval_zipAdd, getPair0_eval_scale, ← hevA i, ← hevT i]
        cases i with
        | zero => rfl
        | succ j => exact hget j
      · have hOutNe : bsHSAddScaledRows sc fuel as ts [] ≠ [] := by
          intro h; rw [h] at hlen; exact htsNe (List.eq_nil_of_length_eq_zero hlen.symm)
        have hlead' : getPair0 ts (ts.length - 1) = (1, 0) := by
          cases ts with
          | nil => exact False.elim (htsNe rfl)
          | cons _ _ => simpa [getPair0] using hlead
        exact ⟨hntz hsc hlead', fun h => False.elim (hOutNe h)⟩

private theorem list_range_eq_append_range' :
    ∀ (k rem : Nat), List.range (k + rem) = List.range k ++ List.range' k rem
  | k, 0 => by simp
  | k, rem + 1 => by
      rw [show k + (rem + 1) = (k + rem) + 1 by omega, List.range_succ,
          list_range_eq_append_range' k rem, List.append_assoc]
      simp [List.range'_1_concat]

private theorem bsHSAccumBasisChecked_spec {B nMax : Nat} :
    ∀ (cs : List BSInt) (k rem : Nat) (acc : List (Nat × Nat)) (sAcc : Nat),
      cs.length ≤ rem → k + cs.length ≤ nMax →
      acc.length ≤ k → NoTrailingZeroPair acc →
      HasRowDigits B acc (2 * sAcc) →
      2 * (sAcc + sAccModel k cs) < B →
      let res := bsHSAccumBasisChecked (nMax + 4) cs
        ((List.range' k rem).map (fun r => (rawTk B r, tWeight r))) acc sAcc
      res.2 = sAcc + sAccModel k cs ∧
      NoTrailingZeroPair res.1 ∧
      HasRowDigits B res.1 (2 * (sAcc + sAccModel k cs)) ∧
      (∀ i, getPair0 res.1 i = pAdd0 (getPair0 acc i) (seqBasisSum B k cs i))
  | [], k, rem, acc, sAcc, _, _, _, hntz, hHR, _ => by
      dsimp [bsHSAccumBasisChecked, sAccModel, seqBasisSum]
      refine ⟨by omega, hntz, by simpa using hHR, fun i => ?_⟩
      cases h : getPair0 acc i; simp [pAdd0]
  | c :: cs, k, 0, _, _, hrem, _, _, _, _, _ => by simp at hrem
  | c :: cs, k, rem + 1, acc, sAcc, hrem, hkMax, haccLen, hntz, hHR, hB => by
      simp only [List.length_cons] at hrem hkMax
      have hStepAcc : ∀ (tk : List (Nat × Nat)) (sk : Nat) (tks : List (List (Nat × Nat) × Nat)),
          bsHSAccumBasisChecked (nMax + 4) (c :: cs) ((tk, sk) :: tks) acc sAcc =
            match bsIsZero c with
            | true => bsHSAccumBasisChecked (nMax + 4) cs tks acc sAcc
            | false =>
                let sc := bsNorm (bsMul c (.pos (bsFastPow2 cs.length)))
                bsHSAccumBasisChecked (nMax + 4) cs tks
                  (bsNormPairList (bsHSAddScaledRows sc (nMax + 4) acc tk []))
                  (Nat.add sAcc (Nat.mul (bsMag sc) sk)) := fun _ _ _ => rfl
      dsimp only
      rw [List.range'_succ, List.map_cons, hStepAcc]
      cases hcz : bsIsZero c
      · dsimp only
        let sc := bsNorm (bsMul c (.pos (bsFastPow2 cs.length)))
        let sAcc' := sAcc + bsMag sc * tWeight k
        let acc' := bsNormPairList (bsHSAddScaledRows sc (nMax + 4) acc (rawTk B k) [])
        have hpow : bsFastPow2 cs.length = 2 ^ cs.length := bsFastPow2_eq_pow cs.length
        have hscMag : bsMag sc = bsMag c * 2 ^ cs.length := by
          have := bsMag_norm_mul_pow2 c cs.length
          rw [hcz] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this
          dsimp [sc]; rw [hpow]; exact this
        have hcPos : 1 ≤ bsMag c := by
          cases c with
          | pos m => dsimp [bsIsZero] at hcz; cases m with | zero => simp at hcz | succ _ => dsimp [bsMag]; omega
          | neg m => dsimp [bsIsZero] at hcz; cases m with | zero => simp at hcz | succ _ => dsimp [bsMag]; omega
        have h2tkB : 2 * tWeight k < B := by
          dsimp [sAccModel] at hB
          have : 1 * tWeight k ≤ (bsMag c * 2 ^ cs.length) * tWeight k :=
            Nat.mul_le_mul_right _ (Nat.mul_pos hcPos (Nat.pow_pos (by decide)))
          omega
        rcases rawTk_len_and_lead B k with ⟨htkLen, htkLead⟩
        rcases rawTk_spec k h2tkB with ⟨hHRtk, htkGet⟩
        have hscNz : bsIsZero sc = false := by
          have hmp : 0 < bsMag sc := by rw [hscMag]; exact Nat.mul_pos hcPos (Nat.pow_pos (by decide))
          cases hsc : sc with
          | pos m => rw [hsc] at hmp; dsimp [bsMag] at hmp; dsimp [bsIsZero]; exact Bool.eq_false_iff.mpr (by simp; omega)
          | neg m => rw [hsc] at hmp; dsimp [bsMag] at hmp; dsimp [bsIsZero]; exact Bool.eq_false_iff.mpr (by simp; omega)
        rcases bsHSAddScaledRows_spec B sc (nMax + 4) acc (rawTk B k)
          (by rw [htkLen]; omega) (by rw [htkLen]; omega) with
          ⟨hAddLen, hAddGet, hAddHR, hAddNtz⟩
        have hacc'Eq : acc' = bsHSAddScaledRows sc (nMax + 4) acc (rawTk B k) [] := bsNormPairList_id _
        have hsAccEq : sAcc' + sAccModel (k + 1) cs = sAcc + sAccModel k (c :: cs) := by
          dsimp [sAcc', sAccModel]; rw [hscMag]; omega
        have hHR' : HasRowDigits B acc' (2 * sAcc') := by
          rw [hacc'Eq]
          exact (hAddHR hHR hHRtk).mono (by dsimp [sAcc']; rw [mul_const_mid _ 2]; omega)
        have hNtz' : NoTrailingZeroPair acc' := by
          rw [hacc'Eq]
          exact hAddNtz hscNz (by rw [htkLen, Nat.add_sub_cancel]; exact htkLead)
        have hLen' : acc'.length ≤ k + 1 := by rw [hacc'Eq, hAddLen, htkLen]; exact Nat.le_refl _
        rcases bsHSAccumBasisChecked_spec (B := B) (nMax := nMax) cs (k + 1) rem acc' sAcc' (by omega) (by omega) hLen' hNtz' hHR'
          (by rw [hsAccEq]; exact hB) with ⟨hResS, hResNtz, hResHR, hResGet⟩
        rw [hsAccEq] at hResS hResHR
        refine ⟨hResS, hResNtz, hResHR, fun i => ?_⟩
        change getPair0 (bsHSAccumBasisChecked (nMax + 4) cs (List.map (fun r => (rawTk B r, tWeight r)) (List.range' (k + 1) rem)) acc' sAcc').1 i = _
        rw [hResGet i, hacc'Eq, hAddGet i, htkGet i]
        have hscScale : bsScaleBSIntPacked sc (seqT B k i).1 (seqT B k i).2 =
            bsScaleBSIntPacked c (2 ^ cs.length * (seqT B k i).1) (2 ^ cs.length * (seqT B k i).2) := by
          have := bsScale_norm_mul_pow2 c cs.length (seqT B k i).1 (seqT B k i).2
          rw [hcz] at this; simp only [Bool.false_eq_true, ↓reduceIte] at this
          dsimp [sc]; rw [hpow]; exact this
        rw [hscScale]
        dsimp [seqBasisSum, pAdd0]; ext <;> dsimp <;> omega
      · dsimp only
        have hcMag0 : bsMag c = 0 := by
          cases c <;> (dsimp [bsIsZero] at hcz; rw [Nat.beq_eq] at hcz; subst hcz; rfl)
        have hsAccEq : sAcc + sAccModel (k + 1) cs = sAcc + sAccModel k (c :: cs) := by
          dsimp [sAccModel]; rw [hcMag0]; simp
        rcases bsHSAccumBasisChecked_spec (B := B) (nMax := nMax) cs (k + 1) rem acc sAcc (by omega) (by omega) (by omega) hntz hHR
          (by rw [hsAccEq]; exact hB) with ⟨hResS, hResNtz, hResHR, hResGet⟩
        rw [hsAccEq] at hResS hResHR
        refine ⟨hResS, hResNtz, hResHR, fun i => ?_⟩
        rw [hResGet i]
        dsimp [seqBasisSum]; rw [bsScale_zero_mag hcMag0]; dsimp [pAdd0]; simp

/-! #### `bsHSUnpackRowsFast` Doubling & Top-Level `bsApplyHalfSum1ShotSafe_eq` -/

private theorem bsHSUnpackRowsFast_double {B : Nat} (hB : 1073741789 < B)
    {sp : BSSplit208} (hsp : bsMkSplitPowCapOpt B 192 = some sp)
    (canSalt2 : Bool) (seed1 seed2 nRowsHi : Nat)
    {cap : Nat} (hcap : 2 * cap + bsP2_64 < B) :
    ∀ (rows : List (Nat × Nat)) (i : Nat) (acc1 acc2 : List (List BSInt)),
      acc1 = acc2.map (List.map (fun x => bsNorm (bsMul (.pos 2) x))) →
      (∀ r ∈ rows, AllMods B r.1 cap ∧ AllMods B r.2 cap) →
      bsHSUnpackRowsFast sp true seed1 nRowsHi i (rows.map (fun r => (2 * r.1, 2 * r.2))) acc1 =
        (bsHSUnpackRowsFast sp canSalt2 seed2 nRowsHi i rows acc2).map
          (List.map (fun x => bsNorm (bsMul (.pos 2) x)))
  | [], _, acc1, acc2, hacc, _ => by
      change bsRevPlain acc1 [] = (bsRevPlain acc2 []).map _
      rw [bsRevPlain_eq0, bsRevPlain_eq0, List.append_nil, List.append_nil, hacc, List.map_reverse]
  | (rp, rn) :: tl, i, acc1, acc2, hacc, hAll => by
      rcases hAll (rp, rn) (List.Mem.head _) with ⟨hP, hN⟩
      have h2capB : 2 * cap < B := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hcap
      have hcap64 : cap + bsP2_64 < B :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _) hcap
      have h2P : AllMods B (2 * rp) (2 * cap) := fun j => by
        rw [(AllMods.div_pow_mul hP h2capB j).2]; exact Nat.mul_le_mul_left 2 (hP j)
      have h2N : AllMods B (2 * rn) (2 * cap) := fun j => by
        rw [(AllMods.div_pow_mul hN h2capB j).2]; exact Nat.mul_le_mul_left 2 (hN j)
      let rowLen := nRowsHi - i
      let rSeed1 := bsMixSeed ((2 * rp) + (i + 1)) ((2 * rn) + seed1)
      let rSeed2 := bsMixSeed (rp + (i + 1)) (rn + seed2)
      have hRow1 := bsUnpackPowSalted_eq_fast hB hsp h2P h2N true rSeed1 rowLen
        (fun _ => ⟨hcap, bsMixSeed_le0 _ _⟩)
      have hRow2 := bsUnpackPowSalted_eq_fast hB hsp hP hN canSalt2 rSeed2 rowLen
        (fun _ => ⟨hcap64, bsMixSeed_le0 _ _⟩)
      have hRowDbl : bsUnpack1DFast B rowLen (2 * rp) (2 * rn) =
          (bsUnpack1DFast B rowLen rp rn).map (fun x => bsNorm (bsMul (.pos 2) x)) := by
        rw [bsUnpack1DFast_eq_range, bsUnpack1DFast_eq_range, List.map_map]
        apply List.map_congr_left
        intro j _
        dsimp only [Function.comp]
        rw [(AllMods.div_pow_mul hP h2capB j).2, (AllMods.div_pow_mul hN h2capB j).2, bsDiffDigit_double]
      change bsHSUnpackRowsFast sp true seed1 nRowsHi (i + 1) (tl.map (fun r => (2 * r.1, 2 * r.2)))
               (bsUnpackPowSalted sp true rSeed1 rowLen (2 * rp) (2 * rn) :: acc1) =
             (bsHSUnpackRowsFast sp canSalt2 seed2 nRowsHi (i + 1) tl
               (bsUnpackPowSalted sp canSalt2 rSeed2 rowLen rp rn :: acc2)).map _
      rw [hRow1, hRow2, hRowDbl]
      exact bsHSUnpackRowsFast_double hB hsp canSalt2 seed1 seed2 nRowsHi hcap tl (i + 1) _ _
        (by rw [List.map_cons, hacc]) (fun r hr => hAll r (List.Mem.tail _ hr))

private theorem list_rec_double_eq_map (xs : List (Nat × Nat)) :
    @List.rec (Nat × Nat) (fun _ => List (Nat × Nat)) []
      (fun z _ ih => (Nat.mul 2 z.1, Nat.mul 2 z.2) :: ih) xs =
    xs.map (fun z => (2 * z.1, 2 * z.2)) := by
  induction xs with
  | nil => rfl
  | cons z tl ih => exact congrArg ((2 * z.1, 2 * z.2) :: ·) ih

private theorem ite_bool_true0 {α : Type} {c : Bool} (a b : α) (hc : c = true) :
    (if c = true then a else b) = a := by
  subst hc; rfl

private theorem ite_bool_false0 {α : Type} {c : Bool} (a b : α) (hc : c = false) :
    (if c = true then a else b) = b := by
  subst hc; rfl

private theorem bsMkSplitPowCapOpt_isSome (B cap : Nat) :
    ∃ sp : BSSplit208, bsMkSplitPowCapOpt B cap = some sp :=
  ⟨_, bsMkSplitPowCapOpt_eq B cap⟩

private theorem bsApplyHalfSumFast_some_ok (ctx : BSHalfSumCtx)
    (nMax rKeep cKeep : Nat) (t2aIn : List BSInt × Nat) (c0 : BSInt) (rest : List BSInt) (eps : Nat)
    (hTr : bsTubeTrunc nMax t2aIn = (c0 :: rest, eps))
    (hL : Nat.ble (Nat.add rest.length 1) ctx.nMax = true)
    {packedRows : List (Nat × Nat)} {sAcc : Nat}
    (hAcc : bsHSAccumBasisChecked ctx.fuelR (c0 :: rest) ctx.basis [] 0 = (packedRows, sAcc))
    (hLt : Nat.blt sAcc ctx.limY = true) :
    bsApplyHalfSumFast (some ctx) nMax rKeep cKeep t2aIn =
      let L := Nat.add rest.length 1
      let scNat := bsFastPow2 rest.length
      let canSalt := Nat.blt (Nat.add sAcc bsP2_64) ctx.limY
      let seedBase := bsMixSeed sAcc eps
      let MHi := bsHSUnpackRowsFast ctx.splitY canSalt seedBase L 0 packedRows []
      match bsTruncHalfSumDirect rKeep cKeep scNat 0 MHi [] 0 with
      | (MOut, remL1) =>
          fOptBind (bsForceTube2DOpt (MOut, Nat.add eps (bsCeilDiv remL1 scNat))) ([], 0) fun r => r := by
  unfold bsApplyHalfSumFast
  rw [hTr]
  dsimp only
  rw [ite_bool_true0 _ _ hL, hAcc]
  dsimp only
  rw [ite_bool_true0 _ _ hLt]

/-- Fast 1-shot row-packed Clenshaw 2D half-sum (`~6.5s` vs `111s` per row, `< 1.9 GiB` RSS),
    bit-for-bit provably equal to `bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nInMax)`. -/
def bsApplyHalfSum1ShotSafe (bBitsY nInMax rKeep cKeep : Nat) (t2aIn : List BSInt × Nat) :
    List (List BSInt) × Nat :=
  match bsTubeTrunc nInMax t2aIn with
  | ([], eps) => (bsMat2DZero rKeep cKeep, eps)
  | (c0 :: rest, eps) =>
      let L := Nat.add rest.length 1
      if Nat.ble 2 L && Nat.ble L nInMax then
        fOptBind (bsForceNatOpt (bsFastPow2 bBitsY)) ([], 0) fun limY =>
        fOptBind (bsMkSplitPowOpt limY) ([], 0) fun sp =>
        match bsHSClenshawLoop limY (bsRevPlain rest []) 1 [] [] 0 0 with
        | (b1, b2, p2L1, s1, s2) =>
            let b2Double := @List.rec (Nat × Nat) (fun _ => List (Nat × Nat)) []
                              (fun z _ ih => (Nat.mul 2 z.1, Nat.mul 2 z.2) :: ih) b2
            let twoMHiP := bsNormPairList (bsHSAddConstRow0 c0 (Nat.mul 2 p2L1)
                             (bsHSNextTk limY (bsHSMul2XPacked b1) b1 b2Double []))
            let sTot := Nat.add (Nat.mul (bsMag c0) (Nat.mul 2 p2L1))
                                (Nat.add (Nat.mul 4 s1) (Nat.mul 8 s2))
            if Nat.blt (Nat.add (Nat.mul 2 sTot) bsP2_64) limY then
              let twoSc := Nat.mul 2 p2L1
              let seedBase := bsMixSeed sTot eps
              let twoMHi := bsHSUnpackRowsFast sp true seedBase L 0 twoMHiP []
              match bsTruncHalfSumDirect rKeep cKeep twoSc 0 twoMHi [] 0 with
              | (MOut, remL1) =>
                  fOptBind (bsForceTube2DOpt (MOut, Nat.add eps (bsCeilDiv remL1 twoSc))) ([], 0) fun r => r
            else
              bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nInMax) nInMax rKeep cKeep t2aIn
      else
        bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nInMax) nInMax rKeep cKeep t2aIn

private theorem bsApplyHalfSum1ShotSafe_nil (bBitsY nMax rKeep cKeep : Nat)
    (t2aIn : List BSInt × Nat) (eps : Nat) (hTr : bsTubeTrunc nMax t2aIn = ([], eps)) :
    bsApplyHalfSum1ShotSafe bBitsY nMax rKeep cKeep t2aIn = (bsMat2DZero rKeep cKeep, eps) := by
  delta bsApplyHalfSum1ShotSafe
  rw [hTr]

private theorem bsApplyHalfSum1ShotSafe_cons (bBitsY nMax rKeep cKeep : Nat)
    (t2aIn : List BSInt × Nat) (c0 : BSInt) (rest : List BSInt) (eps : Nat)
    (hTr : bsTubeTrunc nMax t2aIn = (c0 :: rest, eps)) :
    bsApplyHalfSum1ShotSafe bBitsY nMax rKeep cKeep t2aIn =
      (let L := Nat.add rest.length 1
       if Nat.ble 2 L && Nat.ble L nMax then
         fOptBind (bsForceNatOpt (bsFastPow2 bBitsY)) ([], 0) fun limY =>
         fOptBind (bsMkSplitPowOpt limY) ([], 0) fun sp =>
         match bsHSClenshawLoop limY (bsRevPlain rest []) 1 [] [] 0 0 with
         | (b1, b2, p2L1, s1, s2) =>
             let b2Double := @List.rec (Nat × Nat) (fun _ => List (Nat × Nat)) []
                               (fun z _ ih => (Nat.mul 2 z.1, Nat.mul 2 z.2) :: ih) b2
             let twoMHiP := bsNormPairList (bsHSAddConstRow0 c0 (Nat.mul 2 p2L1)
                              (bsHSNextTk limY (bsHSMul2XPacked b1) b1 b2Double []))
             let sTot := Nat.add (Nat.mul (bsMag c0) (Nat.mul 2 p2L1))
                                 (Nat.add (Nat.mul 4 s1) (Nat.mul 8 s2))
             if Nat.blt (Nat.add (Nat.mul 2 sTot) bsP2_64) limY then
               let twoSc := Nat.mul 2 p2L1
               let seedBase := bsMixSeed sTot eps
               let twoMHi := bsHSUnpackRowsFast sp true seedBase L 0 twoMHiP []
               match bsTruncHalfSumDirect rKeep cKeep twoSc 0 twoMHi [] 0 with
               | (MOut, remL1) =>
                   fOptBind (bsForceTube2DOpt (MOut, Nat.add eps (bsCeilDiv remL1 twoSc))) ([], 0) fun r => r
             else
               bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nMax) nMax rKeep cKeep t2aIn
       else
         bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nMax) nMax rKeep cKeep t2aIn) := by
  delta bsApplyHalfSum1ShotSafe
  rw [hTr]

private theorem fOptBind_some0 {α β : Type} (x : α) (dflt : β) (k : α → β) :
    fOptBind (some x) dflt k = k x := rfl

theorem bsApplyHalfSum1ShotSafe_eq (bBitsY nMax rKeep cKeep : Nat) (t2aIn : List BSInt × Nat) :
    bsApplyHalfSum1ShotSafe bBitsY nMax rKeep cKeep t2aIn =
      bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nMax) nMax rKeep cKeep t2aIn := by
  cases hTr : bsTubeTrunc nMax t2aIn with
  | mk cs eps =>
      cases cs with
      | nil =>
          rw [bsApplyHalfSum1ShotSafe_nil _ _ _ _ _ eps hTr]
          delta bsApplyHalfSumFast
          rw [hTr]
      | cons c0 rest =>
          rw [bsApplyHalfSum1ShotSafe_cons _ _ _ _ _ c0 rest eps hTr]
          generalize hRhs : bsApplyHalfSumFast (bsMkHalfSumCtxOpt bBitsY nMax) nMax rKeep cKeep t2aIn = rhs
          dsimp only
          cases hLenB : (Nat.ble 2 (Nat.add rest.length 1) && Nat.ble (Nat.add rest.length 1) nMax)
          · rw [ite_bool_false0 _ _ rfl]
          · rw [ite_bool_true0 _ _ rfl]
            rcases Bool.and_eq_true _ _ |>.mp hLenB with ⟨h2L, hLnMax⟩
            have h2L' : 2 ≤ rest.length + 1 := Nat.ble_eq.mp h2L
            have hLnMax' : rest.length + 1 ≤ nMax := Nat.ble_eq.mp hLnMax
            have hnMax2 : 2 ≤ nMax := Nat.le_trans h2L' hLnMax'
            let limY := bsFastPow2 bBitsY
            rcases bsMkSplitPowCapOpt_isSome limY 192 with ⟨sp0, hspCap⟩
            have hspOpt : bsMkSplitPowOpt limY = some sp0 := hspCap
            rw [bsForceNatOpt_eq0 (bsFastPow2 bBitsY), fOptBind_some0]
            change fOptBind (bsMkSplitPowOpt limY) ([], 0) _ = _
            rw [hspOpt, fOptBind_some0]
            (try dsimp only)
            rw [bsRevPlain_eq0, List.append_nil]
            have hSc := bsHSClenshawLoop_scalars limY rest
            rcases hCl : bsHSClenshawLoop limY rest.reverse 1 [] [] 0 0 with ⟨b1, b2, p2L1, s1, s2⟩
            rw [hCl] at hSc
            rcases hSc with ⟨hp2, hs1, hs2⟩
            dsimp only at hp2 hs1 hs2 ⊢
            let sTot := Nat.add (Nat.mul (bsMag c0) (Nat.mul 2 p2L1))
                                (Nat.add (Nat.mul 4 s1) (Nat.mul 8 s2))
            cases hGuard : Nat.blt (Nat.add (Nat.mul 2 sTot) bsP2_64) limY
            · rw [ite_bool_false0 _ _ rfl]
            · rw [ite_bool_true0 _ _ rfl]
              have hGuardLt : 2 * sTot + bsP2_64 < limY := Nat.blt_eq.mp hGuard
              have hsTotLt : sTot < limY :=
                Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) (Nat.le_add_right _ _)) hGuardLt
              have hModLt : 1073741789 < limY :=
                Nat.lt_of_lt_of_le h_modulus_lt_p64 (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_lt hGuardLt))
              have hCtx : bsMkHalfSumCtxOpt bBitsY nMax =
                  some { nMax := nMax, limY := limY, splitY := sp0, fuelR := nMax + 4,
                         basis := (List.range nMax).map (fun k => (rawTk limY k, tWeight k)) } := by
                delta bsMkHalfSumCtxOpt
                rw [bsForceNatOpt_eq0 (bsFastPow2 bBitsY), fOptBind_some0]
                change fOptBind (bsMkSplitPowOpt limY) none _ = _
                rw [hspOpt, fOptBind_some0]
                dsimp only
                have hne0 : Nat.beq nMax 0 = false := Bool.eq_false_iff.mpr (by simp; omega)
                have hne1 : Nat.beq nMax 1 = false := Bool.eq_false_iff.mpr (by simp; omega)
                rw [hne0, ite_bool_false0 _ _ rfl, hne1, ite_bool_false0 _ _ rfl]
                have hBld := bsBuildHSBasisAux_eq_range limY (nMax - 2) 0
                  [(rawTk limY 1, tWeight 1), (rawTk limY 0, tWeight 0)] rfl
                rw [show 0 + 2 + (nMax - 2) = nMax by omega] at hBld
                change (match bsBuildHSBasisAux limY (nMax - 2) (rawTk limY 0) (tWeight 0)
                                (rawTk limY 1) (tWeight 1) [(rawTk limY 1, tWeight 1), (rawTk limY 0, tWeight 0)] with
                        | [] => _ | h :: tl => _) = _
                rw [hBld]
                cases hR : (List.range nMax).map (fun k => (rawTk limY k, tWeight k)) with
                | nil =>
                    have : ((List.range nMax).map (fun k => (rawTk limY k, tWeight k))).length = nMax := by simp
                    rw [hR] at this; simp at this; omega
                | cons hd tl => rfl
              have h2sAcc_le_sTot : 2 * sAccModel 0 (c0 :: rest) ≤ sTot := by
                change 2 * (bsMag c0 * 2 ^ rest.length * 1 + sAccModel 1 rest) ≤
                       bsMag c0 * (2 * p2L1) + (4 * s1 + 8 * s2)
                rw [hp2, hs1, hs2, ← wClenSum_eq rest, mul_const_mid (bsMag c0) 2]
                have h2s := two_sAccModel_le_wClenSum 0 rest
                rw [Nat.zero_add] at h2s
                omega
              have hBasisRange : (List.range nMax).map (fun k => (rawTk limY k, tWeight k)) =
                  (List.range' 0 nMax).map (fun k => (rawTk limY k, tWeight k)) := by
                rw [show List.range nMax = List.range' 0 nMax by simpa using list_range_eq_append_range' 0 nMax]
              have hBasisSpec := bsHSAccumBasisChecked_spec (B := limY) (nMax := nMax)
                (c0 :: rest) 0 nMax [] 0
                (by simp; exact hLnMax') (by simp; exact hLnMax')
                (Nat.zero_le 0) trivial (HasRowDigits.nil limY)
                (by rw [Nat.zero_add]; exact Nat.lt_of_le_of_lt h2sAcc_le_sTot hsTotLt)
              rcases hAcc : bsHSAccumBasisChecked (nMax + 4) (c0 :: rest)
                ((List.range' 0 nMax).map (fun k => (rawTk limY k, tWeight k))) [] 0 with ⟨packedRows, sAcc⟩
              rw [hAcc] at hBasisSpec
              rcases hBasisSpec with ⟨hsAccVal, hNtzPR, hHRPR, hGetPR⟩
              dsimp only at hsAccVal hNtzPR hHRPR hGetPR
              rw [Nat.zero_add] at hsAccVal hHRPR
              have hsAccLtVal : sAcc < limY := by
                have : sAcc ≤ sTot := by rw [hsAccVal]; omega
                exact Nat.lt_of_le_of_lt this hsTotLt
              have hsAccLt : Nat.blt sAcc limY = true := Nat.blt_eq.mpr hsAccLtVal
              have hAccRange : bsHSAccumBasisChecked (nMax + 4) (c0 :: rest)
                  ((List.range nMax).map (fun k => (rawTk limY k, tWeight k))) [] 0 = (packedRows, sAcc) := by
                rw [hBasisRange]; exact hAcc
              subst hRhs
              rw [hCtx, bsApplyHalfSumFast_some_ok _ nMax rKeep cKeep t2aIn c0 rest eps hTr hLnMax hAccRange hsAccLt]
              have hsTotVal : sTot = bsMag c0 * (2 * p2L1) + (4 * sClen1 0 rest + 8 * sClen2 rest) := by
                change bsMag c0 * (2 * p2L1) + (4 * s1 + 8 * s2) = _; rw [hs1, hs2]
              have hs1B : sClen1 0 rest < limY := by
                have : sClen1 0 rest ≤ sTot := by rw [hsTotVal]; omega
                exact Nat.lt_of_le_of_lt this hsTotLt
              have hs2B : sClen2 rest < limY := by
                have : sClen2 rest ≤ sTot := by rw [hsTotVal]; omega
                exact Nat.lt_of_le_of_lt this hsTotLt
              have hwRestB : wClenSum 0 rest < limY := by
                have : wClenSum 0 rest ≤ sTot := by rw [wClenSum_eq, hsTotVal]; omega
                exact Nat.lt_of_le_of_lt this hsTotLt
              have hClSpec := bsHSClenshawLoop_spec (B := limY) rest hs1B hs2B
              rw [hCl] at hClSpec
              rcases hClSpec with ⟨hntz1, hntz2, hlen12, hHR1, hHR2, hget1, hget2⟩
              dsimp only at hntz1 hntz2 hlen12 hHR1 hHR2 hget1 hget2
              rw [list_rec_double_eq_map, bsNormPairList_id]
              let b2D := b2.map (fun z => (2 * z.1, 2 * z.2))
              let fin0 := bsHSNextTk limY (bsHSMul2XPacked b1) b1 b2D []
              let twoMHiP := bsHSAddConstRow0 c0 (2 * p2L1) fin0
              have hb2DLen : b2D.length = b2.length := by simp [b2D]
              have hlenFin : (b1 = [] ∧ b2D = []) ∨ (0 < b1.length ∧ b2D.length ≤ b1.length) := by
                rcases hlen12 with ⟨hb1, hb2⟩ | ⟨hp1, hlt12⟩
                · exact Or.inl ⟨hb1, by dsimp [b2D]; rw [hb2]; rfl⟩
                · exact Or.inr ⟨hp1, by rw [hb2DLen]; omega⟩
              have hHRb2D : HasRowDigits limY b2D (2 * sClen2 rest) := by
                rcases hHR2 with ⟨d2, hev2, hsum2⟩
                refine ⟨scalePairDigits (.pos 2) d2, fun i => ?_, by rw [sumPairDigits_scale]; dsimp [bsMag]; omega⟩
                rw [getPair0_eval_scale, ← hev2 i]; dsimp [b2D]; rw [getPair0_map2x]; rfl
              have hHRfin0 : HasRowDigits limY fin0 (4 * sClen1 0 rest + 4 * (2 * sClen2 rest)) :=
                hHR1.nextTk hHRb2D hs1B hlenFin
              have h2p2Pos : 0 < 2 * p2L1 := by rw [hp2]; have := Nat.pow_pos (n := rest.length) (by decide : 0 < 2); omega
              rcases bsHSAddConstRow0_spec limY c0 (2 * p2L1) fin0 hHRfin0 with ⟨hTwoGet, _, hTwoShape⟩
              have hNtzTwo : NoTrailingZeroPair twoMHiP := by
                rcases hlen12 with ⟨hb1, hb2⟩ | ⟨hp1, hlt12⟩
                · have hfin0Nil : fin0 = [] := by
                    have hb2DNil : b2D = [] := by dsimp [b2D]; rw [hb2]; rfl
                    dsimp [fin0]; rw [hb1, hb2DNil]; rfl
                  rcases (hTwoShape (by rw [hfin0Nil]; trivial) h2p2Pos).1 hfin0Nil with ⟨hZ, hNZ⟩
                  by_cases hcz : bsIsZero c0 = true
                  · have hNil : twoMHiP = [] := hZ hcz
                    rw [hNil]; trivial
                  · exact (hNZ (Bool.eq_false_iff.mpr hcz)).2
                · have hne1 : b1 ≠ [] := by intro h; subst h; simp at hp1
                  have hX := bsHSMul2XPacked_spec b1
                  have hXlen : (bsHSMul2XPacked b1).length = b1.length + 1 := hX.2.1 hne1
                  have hNtk := bsHSNextTk_spec limY (bsHSMul2XPacked b1) b1 b2D (by omega) (by omega)
                  have hfin0Len : fin0.length = b1.length + 1 := by dsimp [fin0]; rw [hNtk.1, hXlen]
                  have hfin0Ntz : NoTrailingZeroPair fin0 := hNtk.2.1 (hX.2.2 hntz1) (by omega) (by omega)
                  exact ((hTwoShape hfin0Ntz h2p2Pos).2 (by omega)).2
              have hTwoEqPR : twoMHiP = packedRows.map (fun z => (2 * z.1, 2 * z.2)) := by
                apply eq_of_getPair0 hNtzTwo (noTrailingZeroPair_map2x hNtzPR)
                intro i
                rw [getPair0_map2x, hGetPR i, hTwoGet i]
                have hLenX : b1.length ≤ (bsHSMul2XPacked b1).length ∧ b2D.length ≤ (bsHSMul2XPacked b1).length := by
                  rcases hlenFin with ⟨rfl, hnil⟩ | ⟨hp1, hle⟩
                  · rw [hnil]; exact ⟨Nat.le_refl 0, Nat.le_refl 0⟩
                  · have := (bsHSMul2XPacked_spec b1).2.1 (by intro h; subst h; simp at hp1)
                    omega
                have hfin0Get : getPair0 fin0 i =
                    (2 * (seqBasisSum limY 1 rest i).1, 2 * (seqBasisSum limY 1 rest i).2) := by
                  rw [← seqUSum_final_two_seqT rest hwRestB i]
                  dsimp [fin0]
                  rw [(bsHSNextTk_spec limY _ b1 b2D hLenX.1 hLenX.2).2.2 i,
                      (bsHSMul2XPacked_spec b1).1 i]
                  have hb2DGet : getPair0 b2D = fun r => (2 * (seqU2Sum limY rest r).1, 2 * (seqU2Sum limY rest r).2) := by
                    funext r; dsimp [b2D]; rw [getPair0_map2x, hget2 r]
                  rw [funext hget1, hb2DGet]
                  rfl
                have hNil0 : getPair0 ([] : List (Nat × Nat)) i = (0, 0) := rfl
                rw [hNil0]
                by_cases hi0 : i = 0
                · subst hi0; simp only [↓reduceIte]
                  have hf0 : getPair0 fin0 0 = (2 * (seqBasisSum limY 1 rest 0).1, 2 * (seqBasisSum limY 1 rest 0).2) := hfin0Get
                  rw [hf0, hp2]
                  dsimp [seqBasisSum, seqT, pAdd0]
                  cases c0 with
                  | pos m =>
                      dsimp [bsScaleBSIntPacked]; simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
                      refine Prod.ext ?_ rfl
                      dsimp; rw [Nat.left_distrib, mul_const_mid m 2]; omega
                  | neg m =>
                      dsimp [bsScaleBSIntPacked]; simp only [Nat.mul_one, Nat.mul_zero, Nat.zero_add, Nat.add_zero]
                      refine Prod.ext rfl ?_
                      dsimp; rw [Nat.left_distrib, mul_const_mid m 2]; omega
                · simp only [hi0, ↓reduceIte]
                  rw [hfin0Get]
                  dsimp [seqBasisSum, seqT, pAdd0]
                  simp only [hi0, ↓reduceIte, Nat.mul_zero]
                  cases c0 <;> simp [bsScaleBSIntPacked]
              change (match bsTruncHalfSumDirect rKeep cKeep (2 * p2L1) 0
                        (bsHSUnpackRowsFast sp0 true (bsMixSeed sTot eps) (rest.length + 1) 0 twoMHiP []) [] 0 with
                      | (MOut, remL1) =>
                          fOptBind (bsForceTube2DOpt (MOut, Nat.add eps (bsCeilDiv remL1 (2 * p2L1)))) ([], 0) fun r => r) = _
              rw [hTwoEqPR]
              have hMemAll : ∀ r ∈ packedRows, AllMods limY r.1 sTot ∧ AllMods limY r.2 sTot := by
                have hIdx : ∀ (L : List (Nat × Nat)),
                    (∀ j, DigitSum limY (getPair0 L j).1 sTot ∧ DigitSum limY (getPair0 L j).2 sTot) →
                    ∀ r ∈ L, AllMods limY r.1 sTot ∧ AllMods limY r.2 sTot := by
                  intro L; induction L with
                  | nil => intro _ _ h; cases h
                  | cons hd tl ih =>
                      intro hD r hr
                      cases hr with
                      | head =>
                          rcases hD 0 with ⟨h1, h2⟩
                          exact ⟨h1.toAllMods hsTotLt, h2.toAllMods hsTotLt⟩
                      | tail _ htl =>
                          exact ih (fun j => hD (j + 1)) r htl
                apply hIdx packedRows
                intro j
                exact (hHRPR.mono h2sAcc_le_sTot).rowDigitSum j
              have hUnpDbl := bsHSUnpackRowsFast_double hModLt hspCap
                (Nat.blt (Nat.add sAcc bsP2_64) limY) (bsMixSeed sTot eps) (bsMixSeed sAcc eps)
                (rest.length + 1) hGuardLt packedRows 0 [] [] rfl hMemAll
              rw [hUnpDbl]
              have hp2Pos : 0 < p2L1 := by rw [hp2]; exact Nat.pow_pos (by decide)
              have hScEq : bsFastPow2 rest.length = p2L1 := by rw [bsFastPow2_eq_pow, hp2]
              dsimp only
              rw [hScEq]
              have hTruncDbl := bsTruncHalfSumDirect_double rKeep cKeep p2L1 hp2Pos
                (bsHSUnpackRowsFast sp0 (Nat.blt (Nat.add sAcc bsP2_64) limY) (bsMixSeed sAcc eps)
                  (rest.length + 1) 0 packedRows []) 0 [] 0
              rw [Nat.mul_zero] at hTruncDbl
              rw [hTruncDbl]
              rcases bsTruncHalfSumDirect rKeep cKeep p2L1 0
                (bsHSUnpackRowsFast sp0 (Nat.blt (Nat.add sAcc bsP2_64) limY) (bsMixSeed sAcc eps)
                  (rest.length + 1) 0 packedRows []) [] 0 with ⟨MOut, remL1⟩
              dsimp only
              rw [bsCeilDiv_double remL1 p2L1 hp2Pos]

end

end TruthMines.UnconditionalPrimeGaps
