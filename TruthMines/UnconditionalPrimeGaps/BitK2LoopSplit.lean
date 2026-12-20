import TruthMines.UnconditionalPrimeGaps.BitK2SurrogateFast

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Column-Loop Splitting Helpers for Low-RSS `decide +kernel` Certificates

Splits `bsMonomConvColsLoop` (`80 = 16 × 5` or `56 = 14 × 4` columns) across separate
top-level `private theorem` declarations inside each shard file so Lean's C++ kernel
frees `m_whnf_cache` after every 14–16 columns (< 4 GiB Peak RSS per file), without
modifying `BitK2SurrogateFast.lean`. -/

def bBSIntEq (a b : BSInt) : Bool :=
  match a, b with
  | .pos x, .pos y => Nat.beq x y
  | .neg x, .neg y => Nat.beq x y
  | _, _ => false

theorem eq_of_bBSIntEq {a b : BSInt} (h : bBSIntEq a b = true) : a = b := by
  cases a <;> cases b <;> simp [bBSIntEq] at h <;> subst h <;> rfl

def bBSListEq (xs0 ys0 : List BSInt) : Bool :=
  @List.rec BSInt (fun _ => List BSInt → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun x _ ih ys =>
      match ys with
      | [] => false
      | y :: ys' => bBSIntEq x y && ih ys')
    xs0 ys0

theorem eq_of_bBSListEq {xs : List BSInt} :
    ∀ {ys : List BSInt}, bBSListEq xs ys = true → xs = ys := by
  induction xs with
  | nil =>
      intro ys h
      cases ys with
      | nil => rfl
      | cons _ _ => simp [bBSListEq] at h
  | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => simp [bBSListEq] at h
      | cons y ys' =>
          dsimp [bBSListEq] at h
          rw [Bool.and_eq_true] at h
          rw [eq_of_bBSIntEq h.1, ih h.2]

def bBSMatEq (A0 B0 : List (List BSInt)) : Bool :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → Bool)
    (fun B => match B with | [] => true | _ :: _ => false)
    (fun r _ ih B =>
      match B with
      | [] => false
      | s :: ss => bBSListEq r s && ih ss)
    A0 B0

theorem eq_of_bBSMatEq {A : List (List BSInt)} :
    ∀ {B : List (List BSInt)}, bBSMatEq A B = true → A = B := by
  induction A with
  | nil =>
      intro B h
      cases B with
      | nil => rfl
      | cons _ _ => simp [bBSMatEq] at h
  | cons r rs ih =>
      intro B h
      cases B with
      | nil => simp [bBSMatEq] at h
      | cons s ss =>
          dsimp [bBSMatEq] at h
          rw [Bool.and_eq_true] at h
          rw [eq_of_bBSListEq h.1, ih h.2]

def bBSTube2DEq (got exp : List (List BSInt) × Nat) : Bool :=
  bBSMatEq got.1 exp.1 && Nat.beq got.2 exp.2

theorem eq_of_bBSTube2DEq {got exp : List (List BSInt) × Nat}
    (h : bBSTube2DEq got exp = true) : got = exp := by
  rcases got with ⟨m1, e1⟩; rcases exp with ⟨m2, e2⟩
  simp only [bBSTube2DEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [eq_of_bBSMatEq h.1, h.2]

def bsDropCols (k0 : Nat) (items0 : List (BSMonomPM × List (List BSInt))) :
    List (BSMonomPM × List (List BSInt)) :=
  @Nat.rec (fun _ => List (BSMonomPM × List (List BSInt)) → List (BSMonomPM × List (List BSInt)))
    (fun items => items)
    (fun _ ih items => ih (bsPeelMonomCols items [] []).2)
    k0 items0

private theorem bsDropCols_add (a b : Nat) (items : List (BSMonomPM × List (List BSInt))) :
    bsDropCols (a + b) items = bsDropCols a (bsDropCols b items) := by
  induction b generalizing items with
  | zero => rfl
  | succ b ih =>
      change bsDropCols (a + b) (bsPeelMonomCols items [] []).2 =
        bsDropCols a (bsDropCols b (bsPeelMonomCols items [] []).2)
      exact ih _

private theorem bsRevPlain_eq_rev_append {α : Type} (xs acc : List α) :
    bsRevPlain xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
      change bsRevPlain xs (x :: acc) = (x :: xs).reverse ++ acc
      rw [ih, List.reverse_cons, List.append_assoc]
      rfl

private theorem bsAppendPlain_eq_append {α : Type} (xs ys : List α) :
    bsAppendPlain xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change x :: bsAppendPlain xs ys = x :: (xs ++ ys)
      rw [ih]

theorem bsMonomConvColsLoop_acc (ctx : BSMonomFastCtx) (nRowsOut rem : Nat)
    (pmMts : List (BSMonomPM × List (List BSInt)))
    (accCols : List (List BSInt)) (eAcc : Nat) :
    bsMonomConvColsLoop ctx nRowsOut rem pmMts accCols eAcc =
      (accCols.reverse ++ (bsMonomConvColsLoop ctx nRowsOut rem pmMts [] 0).1,
       eAcc + (bsMonomConvColsLoop ctx nRowsOut rem pmMts [] 0).2) := by
  induction rem generalizing pmMts accCols eAcc with
  | zero =>
      change (bsRevPlain accCols [], eAcc) =
        (accCols.reverse ++ bsRevPlain [] [], eAcc + 0)
      rw [bsRevPlain_eq_rev_append, bsRevPlain_eq_rev_append]
      simp
  | succ rem ih =>
      have hStep : ∀ pm ac ea,
          bsMonomConvColsLoop ctx nRowsOut (rem + 1) pm ac ea =
            match bsPeelMonomCols pm [] [] with
            | (pairs, nextPm) =>
                match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
                | (cCol, eCol) =>
                    bsMonomConvColsLoop ctx nRowsOut rem nextPm
                      (bsNormList (bsPadTake nRowsOut cCol) :: ac) (ea + eCol) := by
        intro pm ac ea
        change
          (match bsPeelMonomCols pm [] [] with
           | (pairs, nextPm) =>
               match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
               | (cCol, eCol) =>
                   let cCol' := bsNormList (bsPadTake nRowsOut cCol)
                   match bsForceNatOpt (Nat.add ea eCol) with
                   | some eAcc' => bsMonomConvColsLoop ctx nRowsOut rem nextPm (cCol' :: ac) eAcc'
                   | none => ([], 0)) = _
        rcases bsPeelMonomCols pm [] [] with ⟨pairs, nextPm⟩
        rcases bsApplyMonomSumFast ctx 1 nRowsOut pairs with ⟨cCol, eCol⟩
        simp only [bsForceNatOpt_eq, Nat.add_eq]
      rw [hStep pmMts accCols eAcc, hStep pmMts [] 0]
      cases hPeel : bsPeelMonomCols pmMts [] [] with
      | mk pairs nextPm =>
        dsimp only
        cases hApp : bsApplyMonomSumFast ctx 1 nRowsOut pairs with
        | mk cCol eCol =>
          dsimp only
          rw [Nat.zero_add, ih nextPm _ (eAcc + eCol), ih nextPm [_] eCol]
          simp [List.reverse_cons, List.append_assoc, Nat.add_assoc]

theorem bsMonomConvColsLoop_add (ctx : BSMonomFastCtx) (nRowsOut a b : Nat)
    (pmMts : List (BSMonomPM × List (List BSInt))) :
    bsMonomConvColsLoop ctx nRowsOut (a + b) pmMts [] 0 =
      ((bsMonomConvColsLoop ctx nRowsOut b pmMts [] 0).1 ++
       (bsMonomConvColsLoop ctx nRowsOut a (bsDropCols b pmMts) [] 0).1,
       (bsMonomConvColsLoop ctx nRowsOut b pmMts [] 0).2 +
       (bsMonomConvColsLoop ctx nRowsOut a (bsDropCols b pmMts) [] 0).2) := by
  induction b generalizing pmMts with
  | zero =>
      change bsMonomConvColsLoop ctx nRowsOut a pmMts [] 0 =
        ([] ++ (bsMonomConvColsLoop ctx nRowsOut a pmMts [] 0).1,
         0 + (bsMonomConvColsLoop ctx nRowsOut a pmMts [] 0).2)
      simp
  | succ b ih =>
      have hStep : ∀ k,
          bsMonomConvColsLoop ctx nRowsOut (k + 1) pmMts [] 0 =
            match bsPeelMonomCols pmMts [] [] with
            | (pairs, nextPm) =>
                match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
                | (cCol, eCol) =>
                    bsMonomConvColsLoop ctx nRowsOut k nextPm
                      [bsNormList (bsPadTake nRowsOut cCol)] eCol := by
        intro k
        change
          (match bsPeelMonomCols pmMts [] [] with
           | (pairs, nextPm) =>
               match bsApplyMonomSumFast ctx 1 nRowsOut pairs with
               | (cCol, eCol) =>
                   let cCol' := bsNormList (bsPadTake nRowsOut cCol)
                   match bsForceNatOpt (Nat.add 0 eCol) with
                   | some eAcc' => bsMonomConvColsLoop ctx nRowsOut k nextPm [cCol'] eAcc'
                   | none => ([], 0)) = _
        rcases bsPeelMonomCols pmMts [] [] with ⟨pairs, nextPm⟩
        rcases bsApplyMonomSumFast ctx 1 nRowsOut pairs with ⟨cCol, eCol⟩
        simp only [bsForceNatOpt_eq, Nat.add_eq, Nat.zero_add]
      change bsMonomConvColsLoop ctx nRowsOut ((a + b) + 1) pmMts [] 0 = _
      rw [hStep (a + b), hStep b]
      have hDrop : bsDropCols (b + 1) pmMts = bsDropCols b (bsPeelMonomCols pmMts [] []).2 := rfl
      rw [hDrop]
      cases hPeel : bsPeelMonomCols pmMts [] [] with
      | mk pairs nextPm =>
        dsimp only
        cases hApp : bsApplyMonomSumFast ctx 1 nRowsOut pairs with
        | mk cCol eCol =>
          dsimp only
          rw [bsMonomConvColsLoop_acc ctx nRowsOut (a + b) nextPm _ eCol,
              bsMonomConvColsLoop_acc ctx nRowsOut b nextPm _ eCol,
              ih nextPm]
          simp [Nat.add_assoc]

theorem bsApplyMonomConvColsBatched_split5 (ctx : BSMonomFastCtx) (nRowsIn nRowsOut : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (c0 c1 c2 c3 c4 : List (List BSInt)) (de0 de1 de2 de3 de4 : Nat)
    (h0 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 0  (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c0, de0))
    (h1 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 16 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c1, de1))
    (h2 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 32 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c2, de2))
    (h3 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 48 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c3, de3))
    (h4 : bsMonomConvColsLoop ctx nRowsOut 16 (bsDropCols 64 (bsPrepMonomConvCols nRowsIn 80 items 0 []).2) [] 0 = (c4, de4)) :
    bsApplyMonomConvColsBatched ctx nRowsIn 80 nRowsOut 10 items =
      let eBase := (bsPrepMonomConvCols nRowsIn 80 items 0 []).1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 (bsAppendPlain c3 c4)))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4))))
      fOptBind (bsForceTube2DOpt (bsMat2DTranspose 80 nRowsOut cols, eTot)) ([], 0) fun r => r := by
  unfold bsApplyMonomConvColsBatched
  rcases hPrep : bsPrepMonomConvCols nRowsIn 80 items 0 [] with ⟨eBase, pmMts⟩
  rw [hPrep] at h0 h1 h2 h3 h4
  dsimp only at h0 h1 h2 h3 h4 ⊢
  rw [bsMonomConvColsLoop_acc ctx nRowsOut 80 pmMts [] eBase]
  have h80 : (80 : Nat) = ((((16 + 16) + 16) + 16) + 16) := rfl
  rw [h80,
      bsMonomConvColsLoop_add ctx nRowsOut (((16 + 16) + 16) + 16) 16 pmMts,
      bsMonomConvColsLoop_add ctx nRowsOut ((16 + 16) + 16) 16 (bsDropCols 16 pmMts),
      bsMonomConvColsLoop_add ctx nRowsOut (16 + 16) 16 (bsDropCols 16 (bsDropCols 16 pmMts)),
      bsMonomConvColsLoop_add ctx nRowsOut 16 16 (bsDropCols 16 (bsDropCols 16 (bsDropCols 16 pmMts)))]
  simp only [← bsDropCols_add] at *
  rw [show (16 + 16 : Nat) = 32 from rfl,
      show (16 + 32 : Nat) = 48 from rfl,
      show (16 + 48 : Nat) = 64 from rfl]
  have hDrop0 : bsDropCols 0 pmMts = pmMts := rfl
  rw [hDrop0] at h0
  rw [h0, h1, h2, h3, h4]
  dsimp only
  simp only [bsAppendPlain_eq_append, List.reverse_nil, List.nil_append, Nat.add_eq]

theorem bsApplyMonomConvColsBatched_split4_56 (ctx : BSMonomFastCtx) (nRowsIn nRowsOut : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (c0 c1 c2 c3 : List (List BSInt)) (de0 de1 de2 de3 : Nat)
    (h0 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 0  (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c0, de0))
    (h1 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 14 (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c1, de1))
    (h2 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 28 (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c2, de2))
    (h3 : bsMonomConvColsLoop ctx nRowsOut 14 (bsDropCols 42 (bsPrepMonomConvCols nRowsIn 56 items 0 []).2) [] 0 = (c3, de3)) :
    bsApplyMonomConvColsBatched ctx nRowsIn 56 nRowsOut 10 items =
      let eBase := (bsPrepMonomConvCols nRowsIn 56 items 0 []).1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 c3))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 de3)))
      fOptBind (bsForceTube2DOpt (bsMat2DTranspose 56 nRowsOut cols, eTot)) ([], 0) fun r => r := by
  unfold bsApplyMonomConvColsBatched
  rcases hPrep : bsPrepMonomConvCols nRowsIn 56 items 0 [] with ⟨eBase, pmMts⟩
  rw [hPrep] at h0 h1 h2 h3
  dsimp only at h0 h1 h2 h3 ⊢
  rw [bsMonomConvColsLoop_acc ctx nRowsOut 56 pmMts [] eBase]
  have h56 : (56 : Nat) = (((14 + 14) + 14) + 14) := rfl
  rw [h56,
      bsMonomConvColsLoop_add ctx nRowsOut ((14 + 14) + 14) 14 pmMts,
      bsMonomConvColsLoop_add ctx nRowsOut (14 + 14) 14 (bsDropCols 14 pmMts),
      bsMonomConvColsLoop_add ctx nRowsOut 14 14 (bsDropCols 14 (bsDropCols 14 pmMts))]
  simp only [← bsDropCols_add] at *
  rw [show (14 + 14 : Nat) = 28 from rfl,
      show (14 + 28 : Nat) = 42 from rfl]
  have hDrop0 : bsDropCols 0 pmMts = pmMts := rfl
  rw [hDrop0] at h0
  rw [h0, h1, h2, h3]
  dsimp only
  simp only [bsAppendPlain_eq_append, List.reverse_nil, List.nil_append, Nat.add_eq]

/-! ### Stage-Specific Split Checkers (`BCx`, `C2`, `E1L2G`, `E1L3`) -/

private theorem fOptBind_map {α β γ : Type} (g : β → γ) (opt : Option α) (d : β) (k : α → β) :
    g (fOptBind opt d k) = fOptBind opt (g d) (fun a => g (k a)) := by
  cases opt <;> rfl

private theorem bsWithSplit112_map {α β : Type} (g : α → β) (k : BSSplit208 → α) :
    g (bsWithSplit112 k) = bsWithSplit112 (fun s => g (k s)) :=
  fOptBind_map g (bsMkSplitPowCapOpt bsP2_112 256) (k (BSSplit208.mk 1 1 0 0)) k

def bsExpCols (nRowsOut nCols2D cOff cLen : Nat) (expM : List (List Int)) : List (List BSInt) :=
  bsSlice cOff cLen (bsNormMat (bsMat2DTranspose nRowsOut nCols2D (bsMatOfInt expM)))

def bsCheckConv80Slice (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (expDe : Nat) : Bool :=
  match prep with
  | none => false
  | some (ctx, items) =>
      let pmMts := (bsPrepMonomConvCols 56 80 items 0 []).2
      bBSTube2DEq (bsMonomConvColsLoop ctx 80 16 (bsDropCols cOff pmMts) [] 0)
                  (bsExpCols 80 80 cOff 16 expM, expDe)

def bsCheckConv80Join (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat) : Bool :=
  match prep with
  | none => false
  | some (_, items) =>
      let eBase := (bsPrepMonomConvCols 56 80 items 0 []).1
      let c0 := bsExpCols 80 80 0  16 exp.1
      let c1 := bsExpCols 80 80 16 16 exp.1
      let c2 := bsExpCols 80 80 32 16 exp.1
      let c3 := bsExpCols 80 80 48 16 exp.1
      let c4 := bsExpCols 80 80 64 16 exp.1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 (bsAppendPlain c3 c4)))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4))))
      let out := bsTube2DToInt (fOptBind (bsForceTube2DOpt (bsMat2DTranspose 80 80 cols, eTot)) ([], 0) fun r => r)
      bTube2DEq out exp

theorem cert_conv80_of_slices
    (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hs0 : bsCheckConv80Slice prep 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice prep 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice prep 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice prep 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice prep 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join prep exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq
      (fOptBind prep ([], 0) fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2))
      exp = true := by
  cases prep with
  | none => simp [bsCheckConv80Slice] at hs0
  | some p =>
      rcases p with ⟨ctx, items⟩
      dsimp only [fOptBind]
      dsimp [bsCheckConv80Slice] at hs0 hs1 hs2 hs3 hs4
      dsimp [bsCheckConv80Join] at hj
      rw [bsApplyMonomConvColsBatched_split5 ctx 56 80 items _ _ _ _ _ de0 de1 de2 de3 de4
            (eq_of_bBSTube2DEq hs0) (eq_of_bBSTube2DEq hs1) (eq_of_bBSTube2DEq hs2)
            (eq_of_bBSTube2DEq hs3) (eq_of_bBSTube2DEq hs4)]
      exact hj

def bsCheckConv56Slice (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (expDe : Nat) : Bool :=
  match prep with
  | none => false
  | some (ctx, items) =>
      let pmMts := (bsPrepMonomConvCols 56 56 items 0 []).2
      bBSTube2DEq (bsMonomConvColsLoop ctx 56 14 (bsDropCols cOff pmMts) [] 0)
                  (bsExpCols 56 56 cOff 14 expM, expDe)

def bsCheckConv56Join (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat) : Bool :=
  match prep with
  | none => false
  | some (_, items) =>
      let eBase := (bsPrepMonomConvCols 56 56 items 0 []).1
      let c0 := bsExpCols 56 56 0  14 exp.1
      let c1 := bsExpCols 56 56 14 14 exp.1
      let c2 := bsExpCols 56 56 28 14 exp.1
      let c3 := bsExpCols 56 56 42 14 exp.1
      let cols := bsAppendPlain c0 (bsAppendPlain c1 (bsAppendPlain c2 c3))
      let eTot := Nat.add eBase (Nat.add de0 (Nat.add de1 (Nat.add de2 de3)))
      let out := bsTube2DToInt (fOptBind (bsForceTube2DOpt (bsMat2DTranspose 56 56 cols, eTot)) ([], 0) fun r => r)
      bTube2DEq out exp

theorem cert_conv56_of_slices
    (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat)
    (hs0 : bsCheckConv56Slice prep 0  exp.1 de0 = true)
    (hs1 : bsCheckConv56Slice prep 14 exp.1 de1 = true)
    (hs2 : bsCheckConv56Slice prep 28 exp.1 de2 = true)
    (hs3 : bsCheckConv56Slice prep 42 exp.1 de3 = true)
    (hj  : bsCheckConv56Join prep exp de0 de1 de2 de3 = true) :
    bTube2DEq
      (fOptBind prep ([], 0) fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 56 56 10 p.2))
      exp = true := by
  cases prep with
  | none => simp [bsCheckConv56Slice] at hs0
  | some p =>
      rcases p with ⟨ctx, items⟩
      dsimp only [fOptBind]
      dsimp [bsCheckConv56Slice] at hs0 hs1 hs2 hs3
      dsimp [bsCheckConv56Join] at hj
      rw [bsApplyMonomConvColsBatched_split4_56 ctx 56 56 items _ _ _ _ de0 de1 de2 de3
            (eq_of_bBSTube2DEq hs0) (eq_of_bBSTube2DEq hs1)
            (eq_of_bBSTube2DEq hs2) (eq_of_bBSTube2DEq hs3)]
      exact hj

def bsPrepBCx (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let seSub := bsSlice off len seC2aUvs
  if seSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seSub) [] [] with
    | (_, vE56Sub) =>
        let vBp104 := bsExtractV88 104 sbpC2aUvs
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
        bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
        bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vE56Sub []) fun pmVE56 =>
        let t2dCxSub := bsMap2D (fun ueK =>
          let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
            let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
            bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
          bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []
        some (mctx56, bsZipMonomPMs pmVE56 t2dCxSub [])

private theorem bsBindOpt_map {α β γ : Type} (g : β → γ) (opt : Option α) (k : Option α → β) :
    g (bsBindOpt opt k) = bsBindOpt opt (fun a => g (k a)) := by
  cases opt <;> rfl

private theorem bsWithSpine_map {α β γ : Type} (g : β → γ) (xs : List α) (k : List α → β) :
    g (bsWithSpine xs k) = bsWithSpine xs (fun ys => g (k ys)) := by
  cases xs <;> rfl

private theorem bsWithSplit112_congr {α : Type} {f1 f2 : BSSplit208 → α}
    (h : ∀ s, f1 s = f2 s) : bsWithSplit112 f1 = bsWithSplit112 f2 :=
  congrArg bsWithSplit112 (funext h)

private theorem bsBindOpt_congr {α β : Type} (opt : Option α) {f1 f2 : Option α → β}
    (h : ∀ a, f1 a = f2 a) : bsBindOpt opt f1 = bsBindOpt opt f2 :=
  congrArg (bsBindOpt opt) (funext h)

private theorem bsWithSpine_congr {α β : Type} (xs : List α) {f1 f2 : List α → β}
    (h : ∀ ys, f1 ys = f2 ys) : bsWithSpine xs f1 = bsWithSpine xs f2 :=
  congrArg (bsWithSpine xs) (funext h)

private theorem fOptBind_congr {α β : Type} (opt : Option α) (d : β) {f1 f2 : α → β}
    (h : ∀ a, f1 a = f2 a) : fOptBind opt d f1 = fOptBind opt d f2 :=
  congrArg (fOptBind opt d) (funext h)

private theorem ite_false_eq_true {α : Type} (t e : α) :
    (if false = true then t else e) = e := rfl

theorem fStageBCxChunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    fStageBCxChunk isCL off len sbpC2aUvs seC2aUvs =
      fOptBind (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) ([], 0)
        (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2)) := by
  unfold fStageBCxChunk bsPrepBCx
  let runOpt : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) → List (List Int) × Nat :=
    fun o => fOptBind o ([], 0) (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2))
  change (if (bsSlice off len seC2aUvs).isEmpty then ([], 0) else _) =
    runOpt (if (bsSlice off len seC2aUvs).isEmpty then none else _)
  cases (bsSlice off len seC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [bsWithSplit112_map runOpt]; apply bsWithSplit112_congr; intro s112
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro hsCtx104
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUE
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUBp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pvBp104
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro zBp
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

theorem cert_fStageBCxChunk_split5 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hs0 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join  (bsPrepBCx isCL off len sbpC2aUvs seC2aUvs) exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq (fStageBCxChunk isCL off len sbpC2aUvs seC2aUvs) exp = true := by
  rw [fStageBCxChunk_eq_prep]
  exact cert_conv80_of_slices _ exp de0 de1 de2 de3 de4 hs0 hs1 hs2 hs3 hs4 hj

def bsPrepC2 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        let vEp104 := bsExtractV88 104 sepC2aUvs
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
        bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
        bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
        let w2Sub := bsMap1D (fun ubpK =>
          bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
            let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
            bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
        fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) none fun ttA =>
        let negVBp56 := bsMap1D (bsTubeScale (.neg 1)) vBp56Sub []
        bsWithSpine (bsBuildMonomPMListFast mctx56 negVBp56 []) fun pmNegVBp =>
        let t2dCtCols := bsMap2D (fun w2 =>
          match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
          | (mHs, eHs) =>
              let mHsT := bsMat2DTranspose 56 80 mHs
              match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
              | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []
        some (mctx56, bsZipMonomPMs pmNegVBp t2dCtCols [])

theorem fStageC2Chunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    fStageC2Chunk isCL off len sbpC2aUvs sepC2aUvs =
      fOptBind (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) ([], 0)
        (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2)) := by
  unfold fStageC2Chunk bsPrepC2
  let runOpt : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) → List (List Int) × Nat :=
    fun o => fOptBind o ([], 0) (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 80 80 10 p.2))
  change (if (bsSlice off len sbpC2aUvs).isEmpty then ([], 0) else _) =
    runOpt (if (bsSlice off len sbpC2aUvs).isEmpty then none else _)
  cases (bsSlice off len sbpC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [bsWithSplit112_map runOpt]; apply bsWithSplit112_congr; intro s112
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro hsCtx104
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUBp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUEp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pvEp104
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro zEp
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro ttA
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

theorem cert_fStageC2Chunk_split5 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hs0 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join  (bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs) exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq (fStageC2Chunk isCL off len sbpC2aUvs sepC2aUvs) exp = true := by
  rw [fStageC2Chunk_eq_prep]
  exact cert_conv80_of_slices _ exp de0 de1 de2 de3 de4 hs0 hs1 hs2 hs3 hs4 hj

def bsPrepE1L2G (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    fOptBind (bsForceTube1DOpt (bsMkLinT (if isCL then 96 else 48) 125)) none fun trCm =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
          bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with
    | (_, vBp56Sub), (_, vEp56) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        match bsL2D1OuterLoop5644 intCmNum trCm (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 sbpSub) [] [] with
        | (t2dL2Sub, gIISub) =>
            let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
            some ((mctx56, bsZipMonomPMs pmVBp t2dL2Sub []), bsTube1DToInt convSub)

theorem fStageE1L2GChunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs =
      fOptBind (bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs) (([], 0), ([], 0))
        (fun p => (bsTube2DToInt (bsApplyMonomConvColsBatched p.1.1 56 56 56 10 p.1.2), p.2)) := by
  unfold fStageE1L2GChunk bsPrepE1L2G
  let runOpt : Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)) →
      (List (List Int) × Nat) × (List Int × Nat) :=
    fun o => fOptBind o (([], 0), ([], 0))
      (fun p => (bsTube2DToInt (bsApplyMonomConvColsBatched p.1.1 56 56 56 10 p.1.2), p.2))
  change (if (bsSlice off len sbpC2aUvs).isEmpty then (([], 0), ([], 0)) else _) =
    runOpt (if (bsSlice off len sbpC2aUvs).isEmpty then none else _)
  cases (bsSlice off len sbpC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro trCm
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

def bsCheckE1L2GJoin (prep : Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)))
    (exp : (List (List Int) × Nat) × (List Int × Nat)) (de0 de1 de2 de3 : Nat) : Bool :=
  bsCheckConv56Join (prep.map Prod.fst) exp.1 de0 de1 de2 de3 &&
  match prep with
  | none => false
  | some (_, conv1D) => bTube1DEq conv1D exp.2

theorem cert_fStageE1L2GChunk_split4 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (exp : (List (List Int) × Nat) × (List Int × Nat)) (de0 de1 de2 de3 : Nat)
    (hs0 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 0  exp.1.1 de0 = true)
    (hs1 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 14 exp.1.1 de1 = true)
    (hs2 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 28 exp.1.1 de2 = true)
    (hs3 : bsCheckConv56Slice ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst) 42 exp.1.1 de3 = true)
    (hj  : bsCheckE1L2GJoin   (bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs) exp de0 de1 de2 de3 = true) :
    bTube2D1DEq (fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs) exp = true := by
  rw [fStageE1L2GChunk_eq_prep]
  unfold bsCheckE1L2GJoin at hj
  rw [Bool.and_eq_true] at hj
  have h2d := cert_conv56_of_slices ((bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs).map Prod.fst)
    exp.1 de0 de1 de2 de3 hs0 hs1 hs2 hs3 hj.1
  cases hP : bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs with
  | none => rw [hP] at hj; simp at hj
  | some p =>
      rcases p with ⟨⟨ctx, items⟩, conv1D⟩
      rw [hP] at h2d hj
      dsimp only [Option.map, fOptBind] at h2d hj ⊢
      unfold bTube2D1DEq
      dsimp only
      rw [h2d, hj.2]
      rfl

def bsPrepE1L3 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
    bsWithSplit112 fun s112 =>
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
          bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] [] with
    | (_, vBp56Sub), (_, vE56) =>
        bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
        bsWithSpine (bsPrepack44List true  (bsExtractU44_72 seC2aUvs)) fun pUE =>
        bsWithSpine (bsZipPlain pUE vE56 []) fun zE =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        let t2dL3Sub := bsMap2D (fun u1K =>
          let pairsL3 := @List.rec (BSPacked1D × (List BSInt × Nat))
            (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
            (fun (u2L, v2L56) _ ih =>
              let pr0 := bsPolyIntTube intCmNum 125 (bsTubeMul44To88Pre s112 72 u1K u2L)
              let myI := bsTubeSub (bsTubeEvalAtEnd pr0) pr0
              bsPushPair1D v2L56 myI ih)
            zE
          bsOuterSum2D 56 56 pairsL3) pUBp []
        some (mctx56, bsZipMonomPMs pmVBp t2dL3Sub [])

theorem fStageE1L3Chunk_eq_prep (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs =
      fOptBind (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) ([], 0)
        (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 56 56 10 p.2)) := by
  unfold fStageE1L3Chunk bsPrepE1L3
  let runOpt : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) → List (List Int) × Nat :=
    fun o => fOptBind o ([], 0) (fun p => bsTube2DToInt (bsApplyMonomConvColsBatched p.1 56 56 56 10 p.2))
  change (if (bsSlice off len sbpC2aUvs).isEmpty then ([], 0) else _) =
    runOpt (if (bsSlice off len sbpC2aUvs).isEmpty then none else _)
  cases (bsSlice off len sbpC2aUvs).isEmpty
  · rw [ite_false_eq_true, ite_false_eq_true]
    rw [bsWithSplit112_map runOpt]; apply bsWithSplit112_congr; intro s112
    rw [fOptBind_map runOpt]; apply fOptBind_congr; intro mctx56
    rw [bsBindOpt_map runOpt]; apply bsBindOpt_congr; intro aff2aToA
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUBp
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro pUE
    rw [bsWithSpine_map runOpt]; apply bsWithSpine_congr; intro zE
    rw [bsWithSpine_map runOpt]
    rfl
  · rfl

theorem cert_fStageE1L3Chunk_split4 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat)
    (hs0 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 14 exp.1 de1 = true)
    (hs2 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 28 exp.1 de2 = true)
    (hs3 : bsCheckConv56Slice (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) 42 exp.1 de3 = true)
    (hj  : bsCheckConv56Join  (bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs) exp de0 de1 de2 de3 = true) :
    bTube2DEq (fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs) exp = true := by
  rw [fStageE1L3Chunk_eq_prep]
  exact cert_conv56_of_slices _ exp de0 de1 de2 de3 hs0 hs1 hs2 hs3 hj

/-! ### Pre-Certified 1-Time / 2+2 Preparation Split (Zero Duplication, `< 6 GiB` RSS) -/

set_option maxHeartbeats 200000

def bBSTube1DEq (got exp : List BSInt × Nat) : Bool :=
  bBSListEq got.1 exp.1 && Nat.beq got.2 exp.2

theorem eq_of_bBSTube1DEq {got exp : List BSInt × Nat}
    (h : bBSTube1DEq got exp = true) : got = exp := by
  rcases got with ⟨c1, e1⟩; rcases exp with ⟨c2, e2⟩
  simp only [bBSTube1DEq, Bool.and_eq_true, Nat.beq_eq] at h
  rw [eq_of_bBSListEq h.1, h.2]

def bBSTube1DListEq (xs0 ys0 : List (List BSInt × Nat)) : Bool :=
  @List.rec (List BSInt × Nat) (fun _ => List (List BSInt × Nat) → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun x _ ih ys =>
      match ys with
      | [] => false
      | y :: ys' => bBSTube1DEq x y && ih ys')
    xs0 ys0

theorem eq_of_bBSTube1DListEq {xs : List (List BSInt × Nat)} :
    ∀ {ys : List (List BSInt × Nat)}, bBSTube1DListEq xs ys = true → xs = ys := by
  induction xs with
  | nil =>
      intro ys h; cases ys with | nil => rfl | cons _ _ => simp [bBSTube1DListEq] at h
  | cons x xs ih =>
      intro ys h; cases ys with
      | nil => simp [bBSTube1DListEq] at h
      | cons y ys' =>
          dsimp [bBSTube1DListEq] at h; rw [Bool.and_eq_true] at h
          rw [eq_of_bBSTube1DEq h.1, ih h.2]

def bBSTube2DListEq (xs0 ys0 : List (List (List BSInt) × Nat)) : Bool :=
  @List.rec (List (List BSInt) × Nat) (fun _ => List (List (List BSInt) × Nat) → Bool)
    (fun ys => match ys with | [] => true | _ :: _ => false)
    (fun x _ ih ys =>
      match ys with
      | [] => false
      | y :: ys' => bBSTube2DEq x y && ih ys')
    xs0 ys0

theorem eq_of_bBSTube2DListEq {xs : List (List (List BSInt) × Nat)} :
    ∀ {ys : List (List (List BSInt) × Nat)}, bBSTube2DListEq xs ys = true → xs = ys := by
  induction xs with
  | nil =>
      intro ys h; cases ys with | nil => rfl | cons _ _ => simp [bBSTube2DListEq] at h
  | cons x xs ih =>
      intro ys h; cases ys with
      | nil => simp [bBSTube2DListEq] at h
      | cons y ys' =>
          dsimp [bBSTube2DListEq] at h; rw [Bool.and_eq_true] at h
          rw [eq_of_bBSTube2DEq h.1, ih h.2]

def bsT1DListOfInt (xs0 : List (List Int × Nat)) : List (List BSInt × Nat) :=
  @List.rec (List Int × Nat) (fun _ => List (List BSInt × Nat))
    []
    (fun p _ ih => bsConsStrict (bsListOfInt p.1, p.2) ih)
    xs0

def bsT2DListOfInt (xs0 : List (List (List Int) × Nat)) : List (List (List BSInt) × Nat) :=
  @List.rec (List (List Int) × Nat) (fun _ => List (List (List BSInt) × Nat))
    []
    (fun p _ ih => bsConsStrict (bsMatOfInt p.1, p.2) ih)
    xs0

theorem bsT2DListOfInt_append (xs ys : List (List (List Int) × Nat)) :
    bsT2DListOfInt (xs ++ ys) = bsT2DListOfInt xs ++ bsT2DListOfInt ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change bsConsStrict (bsMatOfInt x.1, x.2) (bsT2DListOfInt (xs ++ ys)) =
        bsConsStrict (bsMatOfInt x.1, x.2) (bsT2DListOfInt xs) ++ bsT2DListOfInt ys
      rw [bsConsStrict_eq, bsConsStrict_eq, List.cons_append, ih]

private theorem bsListDrop_eq_drop {α : Type} (n : Nat) (xs : List α) :
    bsListDrop n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons _ tl => exact ih tl

private theorem bsListTake_eq_take {α : Type} (n : Nat) (xs : List α) :
    bsListTake n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x tl => exact congrArg (x :: ·) (ih tl)

private theorem bsSlice_four {α : Type} (off : Nat) (xs : List α) :
    bsSlice off 4 xs = bsSlice off 2 xs ++ bsSlice (off + 2) 2 xs := by
  simp only [bsSlice, bsListTake_eq_take, bsListDrop_eq_drop]
  have h4 : (4 : Nat) = 2 + 2 := rfl
  rw [h4, List.take_add, List.drop_drop]

private theorem bsForceTube1DOpt_eq (t : List BSInt × Nat) :
    bsForceTube1DOpt t = some (bsNormList t.1, t.2) := by
  rcases t with ⟨cs, e⟩
  unfold bsForceTube1DOpt; dsimp only; rw [bsForceNatOpt_eq]
  cases bsNormList cs <;> rfl

private theorem bsForceTube1DOpt_isSome (t : List BSInt × Nat) :
    ∃ r, bsForceTube1DOpt t = some r :=
  ⟨(bsNormList t.1, t.2), bsForceTube1DOpt_eq t⟩

private theorem bsWithSplit112_append {β : Type} (f1 f2 : BSSplit208 → List β) :
    bsWithSplit112 (fun s => f1 s ++ f2 s) = bsWithSplit112 f1 ++ bsWithSplit112 f2 := by
  have h : ∀ (optS : Option BSSplit208),
      fOptBind optS (f1 (BSSplit208.mk 1 1 0 0) ++ f2 (BSSplit208.mk 1 1 0 0)) (fun s => f1 s ++ f2 s) =
      fOptBind optS (f1 (BSSplit208.mk 1 1 0 0)) f1 ++ fOptBind optS (f2 (BSSplit208.mk 1 1 0 0)) f2 := by
    intro optS; cases optS <;> rfl
  exact h (bsMkSplitPowCapOpt bsP2_112 256)

private theorem bsWithSplit112_opt_swap {α β : Type} (opt : Option α) (f : BSSplit208 → α → Option β) :
    (bsWithSplit112 fun s => fOptBind opt none (f s)) =
    fOptBind opt none (fun a => bsWithSplit112 fun s => f s a) := by
  have h : ∀ (optS : Option BSSplit208),
      fOptBind optS (fOptBind opt none (f (BSSplit208.mk 1 1 0 0))) (fun s => fOptBind opt none (f s)) =
      fOptBind opt none (fun a => fOptBind optS (f (BSSplit208.mk 1 1 0 0) a) (fun s => f s a)) := by
    intro optS; cases optS <;> cases opt <;> rfl
  exact h (bsMkSplitPowCapOpt bsP2_112 256)

private theorem bsForceTube2DOpt_eq (T : List (List BSInt) × Nat) :
    bsForceTube2DOpt T = some (bsNormMat T.1, T.2) := by
  rcases T with ⟨M, e⟩
  unfold bsForceTube2DOpt; dsimp only; rw [bsForceNatOpt_eq]
  cases bsNormMat M <;> rfl

private theorem bsMap1D_eq_map {β : Type} (f : β → List BSInt × Nat)
    (xs : List β) (acc : List (List BSInt × Nat)) :
    bsMap1D f xs acc = acc.reverse ++ xs.map (fun x => (bsNormList (f x).1, (f x).2)) := by
  induction xs generalizing acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ []
      rw [bsRevPlain_eq_rev_append]
  | cons x xs ih =>
      have hStep : bsMap1D f (x :: xs) acc = bsMap1D f xs ((bsNormList (f x).1, (f x).2) :: acc) := by
        unfold bsMap1D; dsimp only; rw [bsForceTube1DOpt_eq]
      rw [hStep, ih]; simp [List.reverse_cons, List.append_assoc]

private theorem bsMap1D_append {β : Type} (f : β → List BSInt × Nat) (xs ys : List β) :
    bsMap1D f (xs ++ ys) [] = bsMap1D f xs [] ++ bsMap1D f ys [] := by
  simp [bsMap1D_eq_map]

private theorem bsMap2D_eq_map {β : Type} (f : β → List (List BSInt) × Nat)
    (xs : List β) (acc : List (List (List BSInt) × Nat)) :
    bsMap2D f xs acc = acc.reverse ++ xs.map (fun x => (bsNormMat (f x).1, (f x).2)) := by
  induction xs generalizing acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ []
      rw [bsRevPlain_eq_rev_append]
  | cons x xs ih =>
      have hStep : bsMap2D f (x :: xs) acc = bsMap2D f xs ((bsNormMat (f x).1, (f x).2) :: acc) := by
        unfold bsMap2D; dsimp only; rw [bsForceTube2DOpt_eq]
      rw [hStep, ih]; simp [List.reverse_cons, List.append_assoc]

private theorem bsMap2D_append {β : Type} (f : β → List (List BSInt) × Nat) (xs ys : List β) :
    bsMap2D f (xs ++ ys) [] = bsMap2D f xs [] ++ bsMap2D f ys [] := by
  simp [bsMap2D_eq_map]

private theorem bsExtractU44_72_append (xs ys : List (List Int × List Int)) :
    bsExtractU44_72 (xs ++ ys) = bsExtractU44_72 xs ++ bsExtractU44_72 ys := by
  let step : (List Int × List Int) → List BSInt × Nat := fun p =>
    let u44 := bsNormList (bsListOfInt p.1)
    (bsNormList (bsListTake 72 u44), bsL1 (bsListDrop 72 u44))
  let loop := @List.rec (List Int × List Int) (fun _ => List (List BSInt × Nat) → List (List BSInt × Nat))
    (fun acc => bsRevPlain acc [])
    (fun p _ ih acc =>
      match bsForceTube1DOpt (bsNormList (bsListTake 72 (bsNormList (bsListOfInt p.1))),
                              bsL1 (bsListDrop 72 (bsNormList (bsListOfInt p.1)))) with
      | some t => ih (bsConsStrict t acc)
      | none => [])
  have hAux : ∀ (zs : List (List Int × List Int)) (acc : List (List BSInt × Nat)),
      loop zs acc = acc.reverse ++ zs.map (fun p => (bsNormList (step p).1, (step p).2)) := by
    intro zs; induction zs with
    | nil => intro acc; change bsRevPlain acc [] = acc.reverse ++ []; rw [bsRevPlain_eq_rev_append]
    | cons p zs ih =>
        intro acc
        have hS : loop (p :: zs) acc = loop zs ((bsNormList (step p).1, (step p).2) :: acc) := by
          dsimp only [loop, step]; rw [bsForceTube1DOpt_eq]; dsimp only; rw [bsConsStrict_eq]
        rw [hS, ih]; simp [List.reverse_cons, List.append_assoc]
  change loop (xs ++ ys) [] = loop xs [] ++ loop ys []
  rw [hAux (xs ++ ys) [], hAux xs [], hAux ys []]
  simp

private theorem bsPrepack44List_append (needRev : Bool) (xs ys : List (List BSInt × Nat)) :
    bsPrepack44List needRev (xs ++ ys) = bsPrepack44List needRev xs ++ bsPrepack44List needRev ys := by
  let loop := @List.rec (List BSInt × Nat) (fun _ => List BSPacked1D → List BSPacked1D)
    (fun acc => bsRevPlain acc [])
    (fun t _ ih acc =>
      match bsPrepack44 needRev t with
      | BSPacked1D.mk r e m l a1 a2 r1 r2 =>
          ih (bsConsStrict (BSPacked1D.mk r e m l a1 a2 r1 r2) acc))
  have hAux : ∀ (zs : List (List BSInt × Nat)) (acc : List BSPacked1D),
      loop zs acc = acc.reverse ++ zs.map (bsPrepack44 needRev) := by
    intro zs; induction zs with
    | nil => intro acc; change bsRevPlain acc [] = acc.reverse ++ []; rw [bsRevPlain_eq_rev_append]
    | cons t zs ih =>
        intro acc
        cases hP : bsPrepack44 needRev t with
        | mk r e m l a1 a2 r1 r2 =>
            have hS : loop (t :: zs) acc = loop zs (BSPacked1D.mk r e m l a1 a2 r1 r2 :: acc) := by
              dsimp only [loop]; rw [hP]; dsimp only; rw [bsConsStrict_eq]
            rw [hS, ih]; simp [hP, List.reverse_cons, List.append_assoc]
  change loop (xs ++ ys) [] = loop xs [] ++ loop ys []
  rw [hAux (xs ++ ys) [], hAux xs [], hAux ys []]
  simp

private theorem bsWithSplit112_some_zip {α : Type} (c : α) (pms : List BSMonomPM)
    (f : BSSplit208 → List (List (List BSInt) × Nat)) :
    (bsWithSplit112 fun s => some (c, bsZipMonomPMs pms (f s) [])) =
      some (c, bsZipMonomPMs pms (bsWithSplit112 f) []) :=
  (bsWithSplit112_map (fun t2d => some (c, bsZipMonomPMs pms t2d [])) f).symm

def bsBCxT2DSub (isCL : Bool) (seSub sbpC2aUvs : List (List Int × List Int)) :
    List (List (List BSInt) × Nat) :=
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsWithSplit112 fun s112 =>
  bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
  let vBp104 := bsExtractV88 104 sbpC2aUvs
  bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
  bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
  bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
  bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
  bsMap2D (fun ueK =>
    let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
      let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
      bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
    bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []

theorem bsBCxT2DSub_append (isCL : Bool) (s1 s2 sbpC2aUvs : List (List Int × List Int)) :
    bsBCxT2DSub isCL (s1 ++ s2) sbpC2aUvs =
      bsBCxT2DSub isCL s1 sbpC2aUvs ++ bsBCxT2DSub isCL s2 sbpC2aUvs := by
  have hGen : ∀ (optH : Option BSHalfSumCtx),
      (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
       bsWithSplit112 fun s112 =>
       bsBindOpt optH fun hsCtx104 =>
       let vBp104 := bsExtractV88 104 sbpC2aUvs
       bsWithSpine (bsPrepack44List false (bsExtractU44_72 (s1 ++ s2))) fun pUE =>
       bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
       bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
       bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
       bsMap2D (fun ueK =>
         let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
           let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
           bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
         bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []) =
      (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
       bsWithSplit112 fun s112 =>
       bsBindOpt optH fun hsCtx104 =>
       let vBp104 := bsExtractV88 104 sbpC2aUvs
       bsWithSpine (bsPrepack44List false (bsExtractU44_72 s1)) fun pUE =>
       bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
       bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
       bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
       bsMap2D (fun ueK =>
         let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
           let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
           bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
         bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []) ++
      (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
       bsWithSplit112 fun s112 =>
       bsBindOpt optH fun hsCtx104 =>
       let vBp104 := bsExtractV88 104 sbpC2aUvs
       bsWithSpine (bsPrepack44List false (bsExtractU44_72 s2)) fun pUE =>
       bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
       bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
       bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
       bsMap2D (fun ueK =>
         let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
           let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
           bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
         bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []) := by
    intro optH
    dsimp only
    rw [← bsWithSplit112_append]
    apply bsWithSplit112_congr; intro s112
    repeat rw [bsBindOpt_eq]
    repeat rw [bsWithSpine_eq]
    rw [bsExtractU44_72_append, bsPrepack44List_append, bsMap2D_append]
  exact hGen (bsMkHalfSumCtxOpt 480 104)

def bsPrepBCxFromT2D (off len : Nat) (seC2aUvs : List (List Int × List Int))
    (t2d : List (List (List BSInt) × Nat)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let seSub := bsSlice off len seC2aUvs
  if seSub.isEmpty then none
  else
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seSub) [] [] with
    | (_, vE56Sub) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vE56Sub []) fun pmVE56 =>
        some (mctx56, bsZipMonomPMs pmVE56 t2d [])

theorem bsPrepBCx_eq_fromT2D (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    bsPrepBCx isCL off len sbpC2aUvs seC2aUvs =
      bsPrepBCxFromT2D off len seC2aUvs (bsBCxT2DSub isCL (bsSlice off len seC2aUvs) sbpC2aUvs) := by
  have hGen : ∀ (optM : Option BSMonomFastCtx) (optH : Option BSHalfSumCtx)
      (optA : Option BSAffFastCtx),
      (let seSub := bsSlice off len seC2aUvs
       if seSub.isEmpty then none
       else
         let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
         bsWithSplit112 fun s112 =>
         fOptBind optM none fun mctx56 =>
         bsBindOpt optH fun hsCtx104 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seSub) [] [] with
         | (_, vE56Sub) =>
             let vBp104 := bsExtractV88 104 sbpC2aUvs
             bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
             bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
             bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
             bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vE56Sub []) fun pmVE56 =>
             let t2dCxSub := bsMap2D (fun ueK =>
               let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
                 let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
                 bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
               bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []
             some (mctx56, bsZipMonomPMs pmVE56 t2dCxSub [])) =
      (let seSub := bsSlice off len seC2aUvs
       if seSub.isEmpty then none
       else
         fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seSub) [] [] with
         | (_, vE56Sub) =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vE56Sub []) fun pmVE56 =>
             some (mctx56, bsZipMonomPMs pmVE56
               (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
                bsWithSplit112 fun s112 =>
                bsBindOpt optH fun hsCtx104 =>
                let vBp104 := bsExtractV88 104 sbpC2aUvs
                bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
                bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sbpC2aUvs)) fun pUBp =>
                bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
                bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
                bsMap2D (fun ueK =>
                  let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
                    let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
                    bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
                  bsApplyHalfSumFast hsCtx104 104 56 80 w2_2a) pUE []) [])) := by
    intro optM optH optA
    dsimp only
    cases (bsSlice off len seC2aUvs).isEmpty
    · rw [ite_false_eq_true, ite_false_eq_true, bsWithSplit112_opt_swap]
      apply fOptBind_congr; intro mctx56
      rw [bsBindOpt_eq]
      rcases hSp : bsSplitU72VA optA 56 (bsUvs44ToT88 (bsSlice off len seC2aUvs)) [] [] with ⟨_, vE56Sub⟩
      dsimp only
      rw [bsWithSpine_eq, ← bsWithSplit112_some_zip]
      apply bsWithSplit112_congr; intro s112
      repeat rw [bsBindOpt_eq]
      rw [hSp]
      dsimp only
      repeat rw [bsWithSpine_eq]
    · rfl
  exact hGen (bsMkMonomFastCtxOpt 56 1120 928) (bsMkHalfSumCtxOpt 480 104)
    (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2)

theorem cert_fStageBCxChunk_fast (isCL : Bool) (off : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (rawA rawB : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hpA : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice off 2 seC2aUvs) sbpC2aUvs) (bsT2DListOfInt rawA) = true)
    (hpB : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice (off + 2) 2 seC2aUvs) sbpC2aUvs) (bsT2DListOfInt rawB) = true)
    (hs0 : bsCheckConv80Slice (bsPrepBCxFromT2D off 4 seC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice (bsPrepBCxFromT2D off 4 seC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice (bsPrepBCxFromT2D off 4 seC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice (bsPrepBCxFromT2D off 4 seC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice (bsPrepBCxFromT2D off 4 seC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join  (bsPrepBCxFromT2D off 4 seC2aUvs (bsT2DListOfInt (rawA ++ rawB))) exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq (fStageBCxChunk isCL off 4 sbpC2aUvs seC2aUvs) exp = true := by
  have hT2D : bsBCxT2DSub isCL (bsSlice off 4 seC2aUvs) sbpC2aUvs = bsT2DListOfInt (rawA ++ rawB) := by
    rw [bsSlice_four, bsBCxT2DSub_append, eq_of_bBSTube2DListEq hpA, eq_of_bBSTube2DListEq hpB,
        ← bsT2DListOfInt_append]
  rw [fStageBCxChunk_eq_prep, bsPrepBCx_eq_fromT2D, hT2D]
  exact cert_conv80_of_slices _ exp de0 de1 de2 de3 de4 hs0 hs1 hs2 hs3 hs4 hj

def bsC2T2DSub (isCL : Bool) (sbpSub sepC2aUvs : List (List Int × List Int)) :
    List (List (List BSInt) × Nat) :=
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsWithSplit112 fun s112 =>
  bsBindOpt (bsMkHalfSumCtxOpt 480 104) fun hsCtx104 =>
  let vEp104 := bsExtractV88 104 sepC2aUvs
  bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
  bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
  bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
  bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
  let w2Sub := bsMap1D (fun ubpK =>
    bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
      let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
      bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
  fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) [] fun ttA =>
  bsMap2D (fun w2 =>
    match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
    | (mHs, eHs) =>
        let mHsT := bsMat2DTranspose 56 80 mHs
        match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
        | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []

theorem bsC2T2DSub_append (isCL : Bool) (s1 s2 sepC2aUvs : List (List Int × List Int)) :
    bsC2T2DSub isCL (s1 ++ s2) sepC2aUvs =
      bsC2T2DSub isCL s1 sepC2aUvs ++ bsC2T2DSub isCL s2 sepC2aUvs := by
  let post : Option BSHalfSumCtx → (List BSInt × Nat) → (List BSInt × Nat) → (List (List BSInt) × Nat) :=
    fun hsCtx104 ttA w2 =>
      match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
      | (mHs, eHs) =>
          let mHsT := bsMat2DTranspose 56 80 mHs
          match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
          | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)
  have hGen : ∀ (optH : Option BSHalfSumCtx) (optT : Option (List BSInt × Nat))
      (postFn : Option BSHalfSumCtx → (List BSInt × Nat) → (List BSInt × Nat) → (List (List BSInt) × Nat)),
      (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
       bsWithSplit112 fun s112 =>
       bsBindOpt optH fun hsCtx104 =>
       let vEp104 := bsExtractV88 104 sepC2aUvs
       bsWithSpine (bsPrepack44List false (bsExtractU44_72 (s1 ++ s2))) fun pUBp =>
       bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
       bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
       bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
       let w2Sub := bsMap1D (fun ubpK =>
         bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
           let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
           bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
       fOptBind optT [] fun ttA =>
       bsMap2D (postFn hsCtx104 ttA) w2Sub []) =
      (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
       bsWithSplit112 fun s112 =>
       bsBindOpt optH fun hsCtx104 =>
       let vEp104 := bsExtractV88 104 sepC2aUvs
       bsWithSpine (bsPrepack44List false (bsExtractU44_72 s1)) fun pUBp =>
       bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
       bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
       bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
       let w2Sub := bsMap1D (fun ubpK =>
         bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
           let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
           bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
       fOptBind optT [] fun ttA =>
       bsMap2D (postFn hsCtx104 ttA) w2Sub []) ++
      (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
       bsWithSplit112 fun s112 =>
       bsBindOpt optH fun hsCtx104 =>
       let vEp104 := bsExtractV88 104 sepC2aUvs
       bsWithSpine (bsPrepack44List false (bsExtractU44_72 s2)) fun pUBp =>
       bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
       bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
       bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
       let w2Sub := bsMap1D (fun ubpK =>
         bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
           let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
           bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
       fOptBind optT [] fun ttA =>
       bsMap2D (postFn hsCtx104 ttA) w2Sub []) := by
    intro optH optT postFn
    dsimp only
    rw [← bsWithSplit112_append]
    apply bsWithSplit112_congr; intro s112
    cases optT with
    | none =>
        repeat rw [bsBindOpt_eq]
        repeat rw [bsWithSpine_eq]
        dsimp only [fOptBind]
        rfl
    | some ttA =>
        repeat rw [bsBindOpt_eq]
        repeat rw [bsWithSpine_eq]
        dsimp only [fOptBind]
        rw [bsExtractU44_72_append, bsPrepack44List_append, bsMap1D_append, bsMap2D_append]
  exact hGen (bsMkHalfSumCtxOpt 480 104) (bsForceTube1DOpt (bsMkLinT 132 125)) post

def bsPrepC2FromT2D (off len : Nat) (sbpC2aUvs : List (List Int × List Int))
    (t2d : List (List (List BSInt) × Nat)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        let negVBp56 := bsMap1D (bsTubeScale (.neg 1)) vBp56Sub []
        bsWithSpine (bsBuildMonomPMListFast mctx56 negVBp56 []) fun pmNegVBp =>
        some (mctx56, bsZipMonomPMs pmNegVBp t2d [])

theorem bsPrepC2_eq_fromT2D (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    bsPrepC2 isCL off len sbpC2aUvs sepC2aUvs =
      bsPrepC2FromT2D off len sbpC2aUvs (bsC2T2DSub isCL (bsSlice off len sbpC2aUvs) sepC2aUvs) := by
  let post : Option BSHalfSumCtx → (List BSInt × Nat) → (List BSInt × Nat) → (List (List BSInt) × Nat) :=
    fun hsCtx104 ttA w2 =>
      match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
      | (mHs, eHs) =>
          let mHsT := bsMat2DTranspose 56 80 mHs
          match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
          | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)
  have hGen : ∀ (optM : Option BSMonomFastCtx) (optH : Option BSHalfSumCtx)
      (optA : Option BSAffFastCtx) (tLin : List BSInt × Nat)
      (postFn : Option BSHalfSumCtx → (List BSInt × Nat) → (List BSInt × Nat) → (List (List BSInt) × Nat)),
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else
         let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
         bsWithSplit112 fun s112 =>
         fOptBind optM none fun mctx56 =>
         bsBindOpt optH fun hsCtx104 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
         | (_, vBp56Sub) =>
             let vEp104 := bsExtractV88 104 sepC2aUvs
             bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
             bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
             bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
             bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
             let w2Sub := bsMap1D (fun ubpK =>
               bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
                 let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
                 bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
             fOptBind (bsForceTube1DOpt tLin) none fun ttA =>
             let negVBp56 := bsMap1D (bsTubeScale (.neg 1)) vBp56Sub []
             bsWithSpine (bsBuildMonomPMListFast mctx56 negVBp56 []) fun pmNegVBp =>
             let t2dCtCols := bsMap2D (postFn hsCtx104 ttA) w2Sub []
             some (mctx56, bsZipMonomPMs pmNegVBp t2dCtCols [])) =
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else
         fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
         | (_, vBp56Sub) =>
             let negVBp56 := bsMap1D (bsTubeScale (.neg 1)) vBp56Sub []
             bsWithSpine (bsBuildMonomPMListFast mctx56 negVBp56 []) fun pmNegVBp =>
             some (mctx56, bsZipMonomPMs pmNegVBp
               (let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
                bsWithSplit112 fun s112 =>
                bsBindOpt optH fun hsCtx104 =>
                let vEp104 := bsExtractV88 104 sepC2aUvs
                bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
                bsWithSpine (bsPrepack44List true  (bsExtractU44_72 sepC2aUvs)) fun pUEp =>
                bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
                bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
                let w2Sub := bsMap1D (fun ubpK =>
                  bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
                    let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
                    bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
                fOptBind (bsForceTube1DOpt tLin) [] fun ttA =>
                bsMap2D (postFn hsCtx104 ttA) w2Sub []) [])) := by
    intro optM optH optA tLin postFn
    rcases bsForceTube1DOpt_isSome tLin with ⟨ttA, httA⟩
    rw [httA]
    dsimp only
    cases (bsSlice off len sbpC2aUvs).isEmpty
    · rw [ite_false_eq_true, ite_false_eq_true, bsWithSplit112_opt_swap]
      apply fOptBind_congr; intro mctx56
      rw [bsBindOpt_eq]
      rcases hSp : bsSplitU72VA optA 56 (bsUvs44ToT88 (bsSlice off len sbpC2aUvs)) [] [] with ⟨_, vBp56Sub⟩
      dsimp only
      rw [bsWithSpine_eq, ← bsWithSplit112_some_zip]
      apply bsWithSplit112_congr; intro s112
      repeat rw [bsBindOpt_eq]
      rw [hSp]
      dsimp only [fOptBind]
      repeat rw [bsWithSpine_eq]
    · rfl
  exact hGen (bsMkMonomFastCtxOpt 56 1120 928) (bsMkHalfSumCtxOpt 480 104)
    (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) (bsMkLinT 132 125) post

theorem cert_fStageC2Chunk_fast (isCL : Bool) (off : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (rawA rawB : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (hpA : bBSTube2DListEq (bsC2T2DSub isCL (bsSlice off 2 sbpC2aUvs) sepC2aUvs) (bsT2DListOfInt rawA) = true)
    (hpB : bBSTube2DListEq (bsC2T2DSub isCL (bsSlice (off + 2) 2 sbpC2aUvs) sepC2aUvs) (bsT2DListOfInt rawB) = true)
    (hs0 : bsCheckConv80Slice (bsPrepC2FromT2D off 4 sbpC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv80Slice (bsPrepC2FromT2D off 4 sbpC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 16 exp.1 de1 = true)
    (hs2 : bsCheckConv80Slice (bsPrepC2FromT2D off 4 sbpC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 32 exp.1 de2 = true)
    (hs3 : bsCheckConv80Slice (bsPrepC2FromT2D off 4 sbpC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 48 exp.1 de3 = true)
    (hs4 : bsCheckConv80Slice (bsPrepC2FromT2D off 4 sbpC2aUvs (bsT2DListOfInt (rawA ++ rawB))) 64 exp.1 de4 = true)
    (hj  : bsCheckConv80Join  (bsPrepC2FromT2D off 4 sbpC2aUvs (bsT2DListOfInt (rawA ++ rawB))) exp de0 de1 de2 de3 de4 = true) :
    bTube2DEq (fStageC2Chunk isCL off 4 sbpC2aUvs sepC2aUvs) exp = true := by
  have hT2D : bsC2T2DSub isCL (bsSlice off 4 sbpC2aUvs) sepC2aUvs = bsT2DListOfInt (rawA ++ rawB) := by
    rw [bsSlice_four, bsC2T2DSub_append, eq_of_bBSTube2DListEq hpA, eq_of_bBSTube2DListEq hpB,
        ← bsT2DListOfInt_append]
  rw [fStageC2Chunk_eq_prep, bsPrepC2_eq_fromT2D, hT2D]
  exact cert_conv80_of_slices _ exp de0 de1 de2 de3 de4 hs0 hs1 hs2 hs3 hs4 hj

def bsE1L2GT2DSub (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    List (List (List BSInt) × Nat) × List (List BSInt × Nat) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
  fOptBind (bsForceTube1DOpt (bsMkLinT (if isCL then 96 else 48) 125)) ([], []) fun trCm =>
  match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with
  | (_, vEp56) =>
      bsL2D1OuterLoop5644 intCmNum trCm (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 sbpSub) [] []

def bBSTube2D1DListsEq (got exp : List (List (List BSInt) × Nat) × List (List BSInt × Nat)) : Bool :=
  bBSTube2DListEq got.1 exp.1 && bBSTube1DListEq got.2 exp.2

theorem eq_of_bBSTube2D1DListsEq
    {got exp : List (List (List BSInt) × Nat) × List (List BSInt × Nat)}
    (h : bBSTube2D1DListsEq got exp = true) : got = exp := by
  rcases got with ⟨a1, b1⟩; rcases exp with ⟨a2, b2⟩
  simp only [bBSTube2D1DListsEq, Bool.and_eq_true] at h
  rw [eq_of_bBSTube2DListEq h.1, eq_of_bBSTube1DListEq h.2]

def bsPrepE1L2GFromPair (off len : Nat) (sbpC2aUvs : List (List Int × List Int))
    (pair : List (List (List BSInt) × Nat) × List (List BSInt × Nat)) :
    Option ((BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) × (List Int × Nat)) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        match pair with
        | (t2dL2Sub, gIISub) =>
            let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
            some ((mctx56, bsZipMonomPMs pmVBp t2dL2Sub []), bsTube1DToInt convSub)

def bsPrepE1L2GConvOnly (off len : Nat) (sbpC2aUvs : List (List Int × List Int))
    (t2dL2Sub : List (List (List BSInt) × Nat)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        some (mctx56, bsZipMonomPMs pmVBp t2dL2Sub [])

private theorem bsPrepE1L2GFromPair_fst (off len : Nat) (sbpC2aUvs : List (List Int × List Int))
    (t2d : List (List (List BSInt) × Nat)) (gII : List (List BSInt × Nat)) :
    (bsPrepE1L2GFromPair off len sbpC2aUvs (t2d, gII)).map Prod.fst =
      bsPrepE1L2GConvOnly off len sbpC2aUvs t2d := by
  have h : ∀ (optM : Option BSMonomFastCtx) (optA : Option BSAffFastCtx),
      Option.map Prod.fst
        (let sbpSub := bsSlice off len sbpC2aUvs
         if sbpSub.isEmpty then none
         else fOptBind optM none fun mctx56 =>
           bsBindOpt optA fun aff2aToA =>
           match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
           | (_, vBp56Sub) =>
               bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
               let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gII [])
               some ((mctx56, bsZipMonomPMs pmVBp t2d []), bsTube1DToInt convSub)) =
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
         | (_, vBp56Sub) =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
             some (mctx56, bsZipMonomPMs pmVBp t2d [])) := by
    intro optM optA
    dsimp (config := { iota := false }) only
    cases (bsSlice off len sbpC2aUvs).isEmpty
    · rw [ite_false_eq_true, ite_false_eq_true]
      cases optM
      · rfl
      · dsimp only [fOptBind]
        rw [bsBindOpt_eq, bsBindOpt_eq]
        rcases bsSplitU72VA optA 56 (bsUvs44ToT88 (bsSlice off len sbpC2aUvs)) [] [] with ⟨_, vBp56Sub⟩
        rw [bsWithSpine_eq, bsWithSpine_eq]
        rfl
    · rfl
  exact h (bsMkMonomFastCtxOpt 56 1120 928) (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2)

private def bsMatchPairE1 {γ : Type}
    (p : List (List (List BSInt) × Nat) × List (List BSInt × Nat))
    (k : List (List (List BSInt) × Nat) → List (List BSInt × Nat) → γ) : γ :=
  match p with
  | (a, b) => k a b

private theorem bsPrepE1L2GFromPair_eq_aux (off len : Nat) (sbpC2aUvs : List (List Int × List Int))
    (pair : List (List (List BSInt) × Nat) × List (List BSInt × Nat)) :
    bsPrepE1L2GFromPair off len sbpC2aUvs pair =
      let sbpSub := bsSlice off len sbpC2aUvs
      if sbpSub.isEmpty then none
      else
        fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
        bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
        match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
        | (_, vBp56Sub) =>
            bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
            bsMatchPairE1 pair fun t2dL2Sub gIISub =>
              let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
              some ((mctx56, bsZipMonomPMs pmVBp t2dL2Sub []), bsTube1DToInt convSub) := by
  rcases pair with ⟨a, b⟩
  rfl

theorem bsPrepE1L2G_eq_fromPair (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int)) :
    bsPrepE1L2G isCL off len sbpC2aUvs sepC2aUvs =
      bsPrepE1L2GFromPair off len sbpC2aUvs (bsE1L2GT2DSub isCL off len sbpC2aUvs sepC2aUvs) := by
  rw [bsPrepE1L2GFromPair_eq_aux]
  have hGen : ∀ (optM : Option BSMonomFastCtx) (optA : Option BSAffFastCtx)
      (tLin : List BSInt × Nat),
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else
         let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
         fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         fOptBind (bsForceTube1DOpt tLin) none fun trCm =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
               bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with
         | (_, vBp56Sub), (_, vEp56) =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
             match bsL2D1OuterLoop5644 intCmNum trCm
                     (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 sbpSub) [] [] with
             | (t2dL2Sub, gIISub) =>
                 let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
                 some ((mctx56, bsZipMonomPMs pmVBp t2dL2Sub []), bsTube1DToInt convSub)) =
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else
         fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
         | (_, vBp56Sub) =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
             bsMatchPairE1
               (let sbpSub := bsSlice off len sbpC2aUvs
                let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
                bsBindOpt optA fun aff2aToA =>
                fOptBind (bsForceTube1DOpt tLin) ([], []) fun trCm =>
                match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with
                | (_, vEp56) =>
                    bsL2D1OuterLoop5644 intCmNum trCm
                      (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 sbpSub) [] [])
               fun t2dL2Sub gIISub =>
                 let convSub := bsApplyMonomSumFast mctx56 1 56 (bsZipMonomPM1D pmVBp gIISub [])
                 some ((mctx56, bsZipMonomPMs pmVBp t2dL2Sub []), bsTube1DToInt convSub)) := by
    intro optM optA tLin
    have hOptSome : ∀ {α β : Type} (x : α) (d : β) (f : α → β), fOptBind (some x) d f = f x :=
      fun _ _ _ => rfl
    rcases bsForceTube1DOpt_isSome tLin with ⟨trCm, htrCm⟩
    rw [htrCm]
    dsimp (config := { iota := false }) only
    cases (bsSlice off len sbpC2aUvs).isEmpty
    · rw [ite_false_eq_true, ite_false_eq_true]
      cases optM
      · rfl
      · rw [hOptSome, hOptSome, bsBindOpt_eq, bsBindOpt_eq, bsBindOpt_eq, hOptSome]
        rcases bsSplitU72VA optA 56 (bsUvs44ToT88 (bsSlice off len sbpC2aUvs)) [] [] with ⟨_, vBp56Sub⟩
        rcases bsSplitU72VA optA 56 (bsUvs44ToT88 sepC2aUvs) [] [] with ⟨_, vEp56⟩
        rcases bsL2D1OuterLoop5644 (if isCL then .pos 48 else .pos 24) trCm
          (bsExtractU44_72 sepC2aUvs) vEp56 (bsExtractU44_72 (bsSlice off len sbpC2aUvs)) [] [] with ⟨t2dL2Sub, gIISub⟩
        rfl
    · rfl
  exact hGen (bsMkMonomFastCtxOpt 56 1120 928) (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2)
    (bsMkLinT (if isCL then 96 else 48) 125)

theorem cert_fStageE1L2GChunk_fast (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (rawT2D : List (List (List Int) × Nat)) (rawGII : List (List Int × Nat))
    (exp : (List (List Int) × Nat) × (List Int × Nat)) (de0 de1 de2 de3 : Nat)
    (hp  : bBSTube2D1DListsEq (bsE1L2GT2DSub isCL off len sbpC2aUvs sepC2aUvs)
             (bsT2DListOfInt rawT2D, bsT1DListOfInt rawGII) = true)
    (hs0 : bsCheckConv56Slice (bsPrepE1L2GConvOnly off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 0  exp.1.1 de0 = true)
    (hs1 : bsCheckConv56Slice (bsPrepE1L2GConvOnly off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 14 exp.1.1 de1 = true)
    (hs2 : bsCheckConv56Slice (bsPrepE1L2GConvOnly off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 28 exp.1.1 de2 = true)
    (hs3 : bsCheckConv56Slice (bsPrepE1L2GConvOnly off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 42 exp.1.1 de3 = true)
    (hj  : bsCheckE1L2GJoin (bsPrepE1L2GFromPair off len sbpC2aUvs (bsT2DListOfInt rawT2D, bsT1DListOfInt rawGII)) exp de0 de1 de2 de3 = true) :
    bTube2D1DEq (fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs) exp = true := by
  have hPair := eq_of_bBSTube2D1DListsEq hp
  apply cert_fStageE1L2GChunk_split4 isCL off len sbpC2aUvs sepC2aUvs exp de0 de1 de2 de3
  · rw [bsPrepE1L2G_eq_fromPair, hPair, bsPrepE1L2GFromPair_fst]; exact hs0
  · rw [bsPrepE1L2G_eq_fromPair, hPair, bsPrepE1L2GFromPair_fst]; exact hs1
  · rw [bsPrepE1L2G_eq_fromPair, hPair, bsPrepE1L2GFromPair_fst]; exact hs2
  · rw [bsPrepE1L2G_eq_fromPair, hPair, bsPrepE1L2GFromPair_fst]; exact hs3
  · rw [bsPrepE1L2G_eq_fromPair, hPair]; exact hj

def bsE1L3T2DSub (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    List (List (List BSInt) × Nat) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsWithSplit112 fun s112 =>
  bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
  match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] [] with
  | (_, vE56) =>
      bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
      bsWithSpine (bsPrepack44List true  (bsExtractU44_72 seC2aUvs)) fun pUE =>
      bsWithSpine (bsZipPlain pUE vE56 []) fun zE =>
      bsMap2D (fun u1K =>
        let pairsL3 := @List.rec (BSPacked1D × (List BSInt × Nat))
          (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
          (fun (u2L, v2L56) _ ih =>
            let pr0 := bsPolyIntTube intCmNum 125 (bsTubeMul44To88Pre s112 72 u1K u2L)
            let myI := bsTubeSub (bsTubeEvalAtEnd pr0) pr0
            bsPushPair1D v2L56 myI ih)
          zE
        bsOuterSum2D 56 56 pairsL3) pUBp []

def bsPrepE1L3FromT2D (off len : Nat) (sbpC2aUvs : List (List Int × List Int))
    (t2d : List (List (List BSInt) × Nat)) :
    Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))) :=
  let sbpSub := bsSlice off len sbpC2aUvs
  if sbpSub.isEmpty then none
  else
    fOptBind (bsMkMonomFastCtxOpt 56 1120 928) none fun mctx56 =>
    bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
    match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
    | (_, vBp56Sub) =>
        bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
        some (mctx56, bsZipMonomPMs pmVBp t2d [])

theorem bsPrepE1L3_eq_fromT2D (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int)) :
    bsPrepE1L3 isCL off len sbpC2aUvs seC2aUvs =
      bsPrepE1L3FromT2D off len sbpC2aUvs (bsE1L3T2DSub isCL off len sbpC2aUvs seC2aUvs) := by
  have hGen : ∀ (optM : Option BSMonomFastCtx) (optA : Option BSAffFastCtx),
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else
         let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
         bsWithSplit112 fun s112 =>
         fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [],
               bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] [] with
         | (_, vBp56Sub), (_, vE56) =>
             bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
             bsWithSpine (bsPrepack44List true  (bsExtractU44_72 seC2aUvs)) fun pUE =>
             bsWithSpine (bsZipPlain pUE vE56 []) fun zE =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
             let t2dL3Sub := bsMap2D (fun u1K =>
               let pairsL3 := @List.rec (BSPacked1D × (List BSInt × Nat))
                 (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
                 (fun (u2L, v2L56) _ ih =>
                   let pr0 := bsPolyIntTube intCmNum 125 (bsTubeMul44To88Pre s112 72 u1K u2L)
                   let myI := bsTubeSub (bsTubeEvalAtEnd pr0) pr0
                   bsPushPair1D v2L56 myI ih)
                 zE
               bsOuterSum2D 56 56 pairsL3) pUBp []
             some (mctx56, bsZipMonomPMs pmVBp t2dL3Sub [])) =
      (let sbpSub := bsSlice off len sbpC2aUvs
       if sbpSub.isEmpty then none
       else
         fOptBind optM none fun mctx56 =>
         bsBindOpt optA fun aff2aToA =>
         match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sbpSub) [] [] with
         | (_, vBp56Sub) =>
             bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) fun pmVBp =>
             some (mctx56, bsZipMonomPMs pmVBp
               (let sbpSub := bsSlice off len sbpC2aUvs
                let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
                bsWithSplit112 fun s112 =>
                bsBindOpt optA fun aff2aToA =>
                match bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] [] with
                | (_, vE56) =>
                    bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
                    bsWithSpine (bsPrepack44List true  (bsExtractU44_72 seC2aUvs)) fun pUE =>
                    bsWithSpine (bsZipPlain pUE vE56 []) fun zE =>
                    bsMap2D (fun u1K =>
                      let pairsL3 := @List.rec (BSPacked1D × (List BSInt × Nat))
                        (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat))) []
                        (fun (u2L, v2L56) _ ih =>
                          let pr0 := bsPolyIntTube intCmNum 125 (bsTubeMul44To88Pre s112 72 u1K u2L)
                          let myI := bsTubeSub (bsTubeEvalAtEnd pr0) pr0
                          bsPushPair1D v2L56 myI ih)
                        zE
                      bsOuterSum2D 56 56 pairsL3) pUBp []) [])) := by
    intro optM optA
    dsimp (config := { iota := false }) only
    cases (bsSlice off len sbpC2aUvs).isEmpty
    · rw [ite_false_eq_true, ite_false_eq_true, bsWithSplit112_opt_swap]
      apply fOptBind_congr; intro mctx56
      rw [bsBindOpt_eq]
      rcases hSp : bsSplitU72VA optA 56 (bsUvs44ToT88 (bsSlice off len sbpC2aUvs)) [] [] with ⟨_, vBp56Sub⟩
      rcases hE56 : bsSplitU72VA optA 56 (bsUvs44ToT88 seC2aUvs) [] [] with ⟨_, vE56⟩
      change _ = bsWithSpine (bsBuildMonomPMListFast mctx56 vBp56Sub []) _
      rw [bsWithSpine_eq, ← bsWithSplit112_some_zip]
      apply bsWithSplit112_congr; intro s112
      repeat rw [bsBindOpt_eq]
      rw [hSp, hE56]
      change bsWithSpine _ _ = some (mctx56, bsZipMonomPMs _ (bsWithSpine _ _) [])
      repeat rw [bsWithSpine_eq]
    · rfl
  exact hGen (bsMkMonomFastCtxOpt 56 1120 928) (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2)

theorem cert_fStageE1L3Chunk_fast (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (rawT2D : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat)
    (hp  : bBSTube2DListEq (bsE1L3T2DSub isCL off len sbpC2aUvs seC2aUvs) (bsT2DListOfInt rawT2D) = true)
    (hs0 : bsCheckConv56Slice (bsPrepE1L3FromT2D off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 0  exp.1 de0 = true)
    (hs1 : bsCheckConv56Slice (bsPrepE1L3FromT2D off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 14 exp.1 de1 = true)
    (hs2 : bsCheckConv56Slice (bsPrepE1L3FromT2D off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 28 exp.1 de2 = true)
    (hs3 : bsCheckConv56Slice (bsPrepE1L3FromT2D off len sbpC2aUvs (bsT2DListOfInt rawT2D)) 42 exp.1 de3 = true)
    (hj  : bsCheckConv56Join  (bsPrepE1L3FromT2D off len sbpC2aUvs (bsT2DListOfInt rawT2D)) exp de0 de1 de2 de3 = true) :
    bTube2DEq (fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs) exp = true := by
  rw [fStageE1L3Chunk_eq_prep, bsPrepE1L3_eq_fromT2D, eq_of_bBSTube2DListEq hp]
  exact cert_conv56_of_slices _ exp de0 de1 de2 de3 hs0 hs1 hs2 hs3 hj

end

end TruthMines.UnconditionalPrimeGaps
