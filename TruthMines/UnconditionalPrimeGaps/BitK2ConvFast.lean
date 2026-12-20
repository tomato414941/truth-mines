import TruthMines.UnconditionalPrimeGaps.BitK2Mctx56Fast
import TruthMines.UnconditionalPrimeGaps.BitK2HalfSumLinFast
import TruthMines.UnconditionalPrimeGaps.BitK2PrepackInputs

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## O(Slice) Pre-Sliced Column Convolution & Zero-Transpose Join Certifiers

Eliminates the `11×` full-matrix `bsT2DListOfInt` + `bsPrepMonomConvCols` transpositions
and `15×` full-matrix `bsExpCols` transpositions in `80`-column (`BCx`, `C2`) and `56`-column
(`E1L2G`, `E1L3`) shard certificates by slicing rows on `List (List Int)` *before* `bsMatOfInt`
and `bsMat2DTranspose`, and replacing the `10`-transpose `bsCheckConv*Join` with an `O(1)`
shape + `eBase` check. Does not modify `BitK2SurrogateFast.lean` or `BitK2Mctx56Fast.lean`. -/

private def bsHead0 (r : List BSInt) : BSInt :=
  match r with
  | [] => .pos 0
  | x :: _ => x

private theorem bsRevPlain_eq' {α : Type} (xs acc : List α) :
    bsRevPlain xs acc = xs.reverse ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x tl ih =>
      change bsRevPlain tl (x :: acc) = (x :: tl).reverse ++ acc
      rw [ih (x :: acc), List.reverse_cons, List.append_assoc]; rfl

private theorem bsAppendPlain_eq' {α : Type} (xs ys : List α) :
    bsAppendPlain xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x tl ih => exact congrArg (x :: ·) ih

private theorem bsListTake_eq' {α : Type} (n : Nat) (xs : List α) :
    bsListTake n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x tl => exact congrArg (x :: ·) (ih tl)

private theorem bsListDrop_eq' {α : Type} (n : Nat) (xs : List α) :
    bsListDrop n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons _ tl => exact ih tl

private theorem bsSlice_eq' {α : Type} (cOff len : Nat) (xs : List α) :
    bsSlice cOff len xs = (xs.drop cOff).take len := by
  simp [bsSlice, bsListTake_eq', bsListDrop_eq']

private theorem bsMapPlain_eq' {α β : Type} (f : α → β) (xs : List α) (acc : List β) :
    bsMapPlain f xs acc = acc.reverse ++ xs.map f := by
  induction xs generalizing acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ []
      rw [bsRevPlain_eq', List.append_nil]
  | cons x tl ih =>
      change bsMapPlain f tl (f x :: acc) = acc.reverse ++ (f x :: tl.map f)
      rw [ih (f x :: acc), List.reverse_cons, List.append_assoc]; rfl

private theorem bsPeelHeads_spec (rs : List (List BSInt)) (accH : List BSInt) (accT : List (List BSInt)) :
    bsPeelHeads rs accH accT = (accH.reverse ++ rs.map bsHead0, accT.reverse ++ rs.map List.tail) := by
  induction rs generalizing accH accT with
  | nil =>
      change (bsRevPlain accH [], bsRevPlain accT []) = _
      rw [bsRevPlain_eq', bsRevPlain_eq']; simp
  | cons r tl ih =>
      cases r with
      | nil =>
          change bsPeelHeads tl (.pos 0 :: accH) ([] :: accT) = _
          rw [ih]; simp [bsHead0, List.reverse_cons, List.append_assoc]
      | cons x xs =>
          change bsPeelHeads tl (x :: accH) (xs :: accT) = _
          rw [ih]; simp [bsHead0, List.reverse_cons, List.append_assoc]

private theorem bsMat2DTransposeLoop_acc (k : Nat) (M acc : List (List BSInt)) :
    bsMat2DTransposeLoop k M acc = acc.reverse ++ bsMat2DTransposeLoop k M [] := by
  induction k generalizing M acc with
  | zero =>
      change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
      rw [bsRevPlain_eq', bsRevPlain_eq']; simp
  | succ k ih =>
      have hStep : ∀ A, bsMat2DTransposeLoop (k + 1) M A =
          match bsPeelHeads M [] [] with | (col, tails) => bsMat2DTransposeLoop k tails (col :: A) :=
        fun _ => rfl
      rw [hStep acc, hStep []]
      rw [bsPeelHeads_spec M [] []]; dsimp only [List.reverse_nil, List.nil_append]
      rw [ih (M.map List.tail) (M.map bsHead0 :: acc), ih (M.map List.tail) [M.map bsHead0]]
      simp [List.reverse_cons, List.append_assoc]

private theorem bsMat2DTransposeLoop_succ (k : Nat) (M : List (List BSInt)) :
    bsMat2DTransposeLoop (k + 1) M [] =
      M.map bsHead0 :: bsMat2DTransposeLoop k (M.map List.tail) [] := by
  change (match bsPeelHeads M [] [] with | (col, tails) => bsMat2DTransposeLoop k tails [col]) = _
  rw [bsPeelHeads_spec M [] []]; dsimp only [List.reverse_nil, List.nil_append]
  rw [bsMat2DTransposeLoop_acc k (M.map List.tail) [M.map bsHead0]]
  rfl

private theorem bsMat2DTransposeLoop_drop (cOff rem : Nat) (M : List (List BSInt)) :
    (bsMat2DTransposeLoop (cOff + rem) M []).drop cOff =
      bsMat2DTransposeLoop rem (M.map (List.drop cOff)) [] := by
  induction cOff generalizing M with
  | zero =>
      have hmap : M.map (List.drop 0) = M := by
        induction M with
        | nil => rfl
        | cons r tl ihr => exact congrArg (r :: ·) ihr
      rw [Nat.zero_add, List.drop_zero, hmap]
  | succ c ih =>
      rw [show c + 1 + rem = (c + rem) + 1 by omega, bsMat2DTransposeLoop_succ, List.drop_succ_cons, ih]
      have htl : (M.map List.tail).map (List.drop c) = M.map (List.drop (c + 1)) := by
        induction M with
        | nil => rfl
        | cons r tl ihr =>
            cases r <;> simp [ihr]
      rw [htl]

private theorem bsMat2DTransposeLoop_take (len extra : Nat) (M : List (List BSInt)) :
    (bsMat2DTransposeLoop (len + extra) M []).take len =
      bsMat2DTransposeLoop len M [] := by
  induction len generalizing M with
  | zero => rfl
  | succ l ih =>
      rw [show l + 1 + extra = (l + extra) + 1 by omega,
          bsMat2DTransposeLoop_succ, bsMat2DTransposeLoop_succ, List.take_succ_cons, ih]

private theorem bsMat2DTransposeLoop_map_take :
    ∀ (k len : Nat) (M : List (List BSInt)), k ≤ len →
      bsMat2DTransposeLoop k (M.map (List.take len)) [] = bsMat2DTransposeLoop k M []
  | 0, _, _, _ => rfl
  | k + 1, 0, _, hk => by omega
  | k + 1, len + 1, M, hk => by
      rw [bsMat2DTransposeLoop_succ, bsMat2DTransposeLoop_succ]
      have hHd : (M.map (List.take (len + 1))).map bsHead0 = M.map bsHead0 := by
        rw [List.map_map]; congr 1; funext r; cases r <;> simp [bsHead0]
      have hTl : (M.map (List.take (len + 1))).map List.tail = (M.map List.tail).map (List.take len) := by
        rw [List.map_map, List.map_map]; congr 1; funext r; cases r <;> simp
      rw [hHd, hTl, bsMat2DTransposeLoop_map_take k len (M.map List.tail) (by omega)]

private theorem bsMat2DZeroAux_zero_map (f : List BSInt → List BSInt) (hf : f [] = [])
    (r : Nat) (acc : List (List BSInt)) :
    (bsMat2DZeroAux 0 r acc).map f = bsMat2DZeroAux 0 r (acc.map f) := by
  induction r generalizing acc with
  | zero => rfl
  | succ r ih =>
      change (bsMat2DZeroAux 0 r ([] :: acc)).map f = bsMat2DZeroAux 0 r ([] :: acc.map f)
      rw [ih ([] :: acc)]; simp [hf]

theorem bsMat2DTranspose_slice (nRows nCols cOff len : Nat) (M : List (List BSInt))
    (hle : cOff + len ≤ nCols) :
    bsSlice cOff len (bsMat2DTranspose nRows nCols M) =
      bsMat2DTranspose nRows len (M.map (bsSlice cOff len)) := by
  rw [bsSlice_eq']
  unfold bsMat2DTranspose
  dsimp only
  rw [bsAppendPlain_eq', bsAppendPlain_eq', bsListTake_eq', bsListTake_eq']
  let Mpad := M.take nRows ++ bsMat2DZero (Nat.sub nRows (Nat.min nRows M.length)) 0
  have hpad_map : Mpad.map (bsSlice cOff len) =
      (M.map (bsSlice cOff len)).take nRows ++
        bsMat2DZero (Nat.sub nRows (Nat.min nRows (M.map (bsSlice cOff len)).length)) 0 := by
    dsimp only [Mpad, bsMat2DZero]
    rw [List.map_append, List.map_take, List.length_map,
        bsMat2DZeroAux_zero_map (bsSlice cOff len) (by simp [bsSlice_eq']) _ []]
    rfl
  change ((bsMat2DTransposeLoop nCols Mpad []).drop cOff).take len =
    bsMat2DTransposeLoop len
      ((M.map (bsSlice cOff len)).take nRows ++
        bsMat2DZero (Nat.sub nRows (Nat.min nRows (M.map (bsSlice cOff len)).length)) 0) []
  rw [← hpad_map]
  have hsplit : nCols = cOff + (len + (nCols - cOff - len)) := by omega
  rw [hsplit, bsMat2DTransposeLoop_drop, bsMat2DTransposeLoop_take,
      ← bsMat2DTransposeLoop_map_take len len (Mpad.map (List.drop cOff)) (Nat.le_refl len)]
  have hcomp : (Mpad.map (List.drop cOff)).map (List.take len) = Mpad.map (bsSlice cOff len) := by
    rw [List.map_map]; congr 1; funext r; simp [Function.comp, bsSlice_eq']
  rw [hcomp]

def bsSliceMatInt (cOff len : Nat) (M : List (List Int)) : List (List Int) :=
  bsMapPlain (bsSlice cOff len) M []

private theorem bsConsStrict_eq' {α : Type} (x : α) (xs : List α) :
    bsConsStrict x xs = x :: xs := by
  cases xs <;> rfl

private theorem bsNormList_cons' (x : BSInt) (tl : List BSInt) :
    bsNormList (x :: tl) = bsNorm x :: bsNormList tl := by
  cases x with
  | pos _ => exact bsConsStrict_eq' _ _
  | neg n => cases n <;> exact bsConsStrict_eq' _ _

private theorem bsNormMat_cons' (r : List BSInt) (tl : List (List BSInt)) :
    bsNormMat (r :: tl) = bsNormList r :: bsNormMat tl := by
  change (match bsNormList r with
    | [] => bsConsStrict [] (bsNormMat tl)
    | h :: t => bsConsStrict (h :: t) (bsNormMat tl)) = bsNormList r :: bsNormMat tl
  cases bsNormList r <;> exact bsConsStrict_eq' _ _

private theorem bsNormMat_eq_map (X : List (List BSInt)) :
    bsNormMat X = X.map bsNormList := by
  induction X with
  | nil => rfl
  | cons r tl ih => rw [bsNormMat_cons', ih]; rfl

private theorem bsListOfInt_cons' (z : Int) (tl : List Int) :
    bsListOfInt (z :: tl) = ofIntBS z :: bsListOfInt tl := by
  cases z <;> exact bsConsStrict_eq' _ _

private theorem bsListOfInt_eq_map (zs : List Int) :
    bsListOfInt zs = zs.map ofIntBS := by
  induction zs with
  | nil => rfl
  | cons z tl ih => rw [bsListOfInt_cons', ih]; rfl

private theorem bsMatOfInt_cons' (r : List Int) (tl : List (List Int)) :
    bsMatOfInt (r :: tl) = bsListOfInt r :: bsMatOfInt tl := by
  change (match bsListOfInt r with
    | [] => bsConsStrict [] (bsMatOfInt tl)
    | h :: t => bsConsStrict (h :: t) (bsMatOfInt tl)) = bsListOfInt r :: bsMatOfInt tl
  cases bsListOfInt r <;> exact bsConsStrict_eq' _ _

private theorem bsMatOfInt_eq_map (M : List (List Int)) :
    bsMatOfInt M = M.map (List.map ofIntBS) := by
  induction M with
  | nil => rfl
  | cons r tl ih => rw [bsMatOfInt_cons', bsListOfInt_eq_map, ih]; rfl

private theorem bsNormMat_slice (cOff len : Nat) (X : List (List BSInt)) :
    bsSlice cOff len (bsNormMat X) = bsNormMat (bsSlice cOff len X) := by
  simp [bsSlice_eq', bsNormMat_eq_map, List.map_take, List.map_drop]

private theorem bsMatOfInt_slice (cOff len : Nat) (M : List (List Int)) :
    bsMatOfInt (bsSliceMatInt cOff len M) = (bsMatOfInt M).map (bsSlice cOff len) := by
  simp only [bsSliceMatInt, bsMapPlain_eq', List.reverse_nil, List.nil_append,
    bsMatOfInt_eq_map, List.map_map]
  congr 1; funext r
  simp [Function.comp, bsSlice_eq', List.map_take, List.map_drop]

theorem bsExpCols_fast_eq (nRowsOut nCols2D cOff len : Nat) (expM : List (List Int))
    (hle : cOff + len ≤ nCols2D) :
    bsExpCols nRowsOut nCols2D cOff len expM =
      bsNormMat (bsMat2DTranspose nRowsOut len (bsMatOfInt (bsSliceMatInt cOff len expM))) := by
  unfold bsExpCols
  rw [bsNormMat_slice, bsMat2DTranspose_slice nRowsOut nCols2D cOff len _ hle, ← bsMatOfInt_slice]

def bsPrepColsFast (nRowsIn cOff len : Nat)
    (pms0 : List BSMonomPM) (raw0 : List (List (List Int) × Nat))
    (acc0 : List (BSMonomPM × List (List BSInt))) :
    List (BSMonomPM × List (List BSInt)) :=
  @List.rec BSMonomPM
    (fun _ => List (List (List Int) × Nat) → List (BSMonomPM × List (List BSInt)) →
              List (BSMonomPM × List (List BSInt)))
    (fun _ acc => bsRevPlain acc [])
    (fun pm _ ih raw acc =>
      match raw with
      | [] => bsRevPlain acc []
      | (M, _) :: raw' =>
          let Mt := bsNormMat (bsMat2DTranspose nRowsIn len (bsMatOfInt (bsSliceMatInt cOff len M)))
          ih raw' ((pm, Mt) :: acc))
    pms0 raw0 acc0

def bsPrepEBaseFast (pms0 : List BSMonomPM) (raw0 : List (List (List Int) × Nat)) (eBase0 : Nat) : Nat :=
  @List.rec BSMonomPM (fun _ => List (List (List Int) × Nat) → Nat → Nat)
    (fun _ eBase => eBase)
    (fun pm _ ih raw eBase =>
      match raw with
      | [] => eBase
      | (_, eM) :: raw' =>
          let eTerm := bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) 125)) eM)
                                 bsP2_88
          ih raw' (Nat.add eBase eTerm))
    pms0 raw0 eBase0

private theorem bsPeelMonomCols_spec (items : List (BSMonomPM × List (List BSInt)))
    (accP : List (BSMonomPM × (List BSInt × Nat)))
    (accR : List (BSMonomPM × List (List BSInt))) :
    bsPeelMonomCols items accP accR =
      (accP.reverse ++ items.map (fun (pm, Mt) =>
         match Mt with | [] => (pm, ([], 0)) | col :: _ => (pm, (col, 0))),
       accR.reverse ++ items.map (fun (pm, Mt) => (pm, Mt.tail))) := by
  induction items generalizing accP accR with
  | nil =>
      change (bsRevPlain accP [], bsRevPlain accR []) = _
      rw [bsRevPlain_eq', bsRevPlain_eq']; simp
  | cons item tl ih =>
      rcases item with ⟨pm, Mt⟩
      cases Mt with
      | nil =>
          change bsPeelMonomCols tl ((pm, ([], 0)) :: accP) ((pm, []) :: accR) = _
          rw [ih]; simp [List.reverse_cons, List.append_assoc]
      | cons col cols =>
          change bsPeelMonomCols tl ((pm, (col, 0)) :: accP) ((pm, cols) :: accR) = _
          rw [ih]; simp [List.reverse_cons, List.append_assoc]

private theorem bsDropCols_eq_map (cOff : Nat) (items : List (BSMonomPM × List (List BSInt))) :
    bsDropCols cOff items = items.map (fun (pm, Mt) => (pm, Mt.drop cOff)) := by
  induction cOff generalizing items with
  | zero =>
      change items = items.map (fun (pm, Mt) => (pm, Mt.drop 0))
      induction items with
      | nil => rfl
      | cons it tl ih =>
          rcases it with ⟨pm, Mt⟩
          exact congrArg ((pm, Mt) :: ·) ih
  | succ c ih =>
      change bsDropCols c (bsPeelMonomCols items [] []).2 = _
      rw [bsPeelMonomCols_spec items [] []]; dsimp only [List.reverse_nil, List.nil_append]
      rw [ih, List.map_map]
      congr 1; funext ⟨pm, Mt⟩; cases Mt <;> simp

private theorem bsForceNatOpt_eq0 (n : Nat) : bsForceNatOpt n = some n := by
  cases n <;> rfl

private theorem bsMonomConvColsLoop_step_aux (k : Nat) (ctx : BSMonomFastCtx) (nOut : Nat)
    (p1 : List (BSMonomPM × (List BSInt × Nat)) × List (BSMonomPM × List (List BSInt)))
    (p2 : List BSInt × Nat)
    (hp2 : bsApplyMonomSumFast ctx 1 nOut p1.1 = p2)
    (acc : List (List BSInt)) (eAcc : Nat) :
    (match p1 with
      | (pairs, nextPmMts) =>
          match bsApplyMonomSumFast ctx 1 nOut pairs with
          | (cCol, eCol) =>
              let cCol' := bsNormList (bsPadTake nOut cCol)
              match bsForceNatOpt (Nat.add eAcc eCol) with
              | some eAcc' => bsMonomConvColsLoop ctx nOut k nextPmMts (cCol' :: acc) eAcc'
              | none => ([], 0)) =
      bsMonomConvColsLoop ctx nOut k p1.2
        (bsNormList (bsPadTake nOut p2.1) :: acc) (Nat.add eAcc p2.2) := by
  cases p1 with
  | mk pairs nextPmMts =>
      dsimp only at hp2 ⊢
      rw [hp2]
      cases p2 with
      | mk cCol eCol =>
          dsimp only
          rw [bsForceNatOpt_eq0]

private theorem bsMonomConvColsLoop_step (k : Nat) (ctx : BSMonomFastCtx) (nOut : Nat)
    (its : List (BSMonomPM × List (List BSInt))) (acc : List (List BSInt)) (eAcc : Nat) :
    bsMonomConvColsLoop ctx nOut (k + 1) its acc eAcc =
      let p1 := bsPeelMonomCols its [] []
      let p2 := bsApplyMonomSumFast ctx 1 nOut p1.1
      bsMonomConvColsLoop ctx nOut k p1.2
        (bsNormList (bsPadTake nOut p2.1) :: acc) (Nat.add eAcc p2.2) :=
  bsMonomConvColsLoop_step_aux k ctx nOut (bsPeelMonomCols its [] [])
    (bsApplyMonomSumFast ctx 1 nOut (bsPeelMonomCols its [] []).1) rfl acc eAcc

private theorem bsMonomConvColsLoop_map_take :
    ∀ (k len : Nat) (ctx : BSMonomFastCtx) (nOut : Nat)
      (items : List (BSMonomPM × List (List BSInt)))
      (acc : List (List BSInt)) (eAcc : Nat), k ≤ len →
      bsMonomConvColsLoop ctx nOut k (items.map (fun (pm, Mt) => (pm, Mt.take len))) acc eAcc =
        bsMonomConvColsLoop ctx nOut k items acc eAcc
  | 0, _, _, _, _, _, _, _ => rfl
  | k + 1, 0, _, _, _, _, _, hk => by omega
  | k + 1, len + 1, ctx, nOut, items, acc, eAcc, hk => by
      rw [bsMonomConvColsLoop_step, bsMonomConvColsLoop_step]
      dsimp only
      have hP1 : (bsPeelMonomCols (items.map (fun (pm, Mt) => (pm, Mt.take (len + 1)))) [] []).1 =
          (bsPeelMonomCols items [] []).1 := by
        rw [bsPeelMonomCols_spec, bsPeelMonomCols_spec]
        dsimp only [List.reverse_nil, List.nil_append]
        rw [List.map_map]; congr 1; funext ⟨pm, Mt⟩; cases Mt <;> simp
      have hP2 : (bsPeelMonomCols (items.map (fun (pm, Mt) => (pm, Mt.take (len + 1)))) [] []).2 =
          ((bsPeelMonomCols items [] []).2).map (fun (pm, Mt) => (pm, Mt.take len)) := by
        rw [bsPeelMonomCols_spec, bsPeelMonomCols_spec]
        dsimp only [List.reverse_nil, List.nil_append]
        rw [List.map_map, List.map_map]; congr 1; funext ⟨pm, Mt⟩; cases Mt <;> simp
      rw [hP1, hP2]
      exact bsMonomConvColsLoop_map_take k len ctx nOut _ _ _ (by omega)

private theorem bsZipMonomPMs_acc (ps : List BSMonomPM) (ms : List (List (List BSInt) × Nat))
    (acc : List (BSMonomPM × (List (List BSInt) × Nat))) :
    bsZipMonomPMs ps ms acc = acc.reverse ++ bsZipMonomPMs ps ms [] := by
  induction ps generalizing ms acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
      rw [bsRevPlain_eq', bsRevPlain_eq']; simp
  | cons p tl ih =>
      cases ms with
      | nil =>
          change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
          rw [bsRevPlain_eq', bsRevPlain_eq']; simp
      | cons m ms' =>
          change bsZipMonomPMs tl ms' ((p, m) :: acc) = acc.reverse ++ bsZipMonomPMs tl ms' [(p, m)]
          rw [ih ms' ((p, m) :: acc), ih ms' [(p, m)]]
          simp [List.reverse_cons, List.append_assoc]

private def bsPrepMonomConvColsGen (P Q : Nat) (nRowsIn nCols2D : Nat)
    (items0 : List (BSMonomPM × (List (List BSInt) × Nat)))
    (eBase0 : Nat) (acc0 : List (BSMonomPM × List (List BSInt))) :
    Nat × List (BSMonomPM × List (List BSInt)) :=
  @List.rec (BSMonomPM × (List (List BSInt) × Nat))
    (fun _ => Nat → List (BSMonomPM × List (List BSInt)) → Nat × List (BSMonomPM × List (List BSInt)))
    (fun eBase acc => (eBase, bsRevPlain acc []))
    (fun item _ ih eBase acc =>
      match item with
      | (pm, (M, eM)) =>
          let eTerm := bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) Q)) eM) P
          let Mt := bsNormMat (bsMat2DTranspose nRowsIn nCols2D M)
          match bsForceNatOpt (Nat.add eBase eTerm) with
          | some eBase' => ih eBase' ((pm, Mt) :: acc)
          | none => (0, []))
    items0 eBase0 acc0

private def bsPrepEBaseFastGen (P Q : Nat) (pms0 : List BSMonomPM)
    (raw0 : List (List (List Int) × Nat)) (eBase0 : Nat) : Nat :=
  @List.rec BSMonomPM (fun _ => List (List (List Int) × Nat) → Nat → Nat)
    (fun _ eBase => eBase)
    (fun pm _ ih raw eBase =>
      match raw with
      | [] => eBase
      | (_, eM) :: raw' =>
          let eTerm := bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) Q)) eM) P
          ih raw' (Nat.add eBase eTerm))
    pms0 raw0 eBase0

private theorem bsPrepMonomConvCols_eq_gen (nIn nCols : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (eb : Nat) (ac : List (BSMonomPM × List (List BSInt))) :
    bsPrepMonomConvCols nIn nCols items eb ac =
      bsPrepMonomConvColsGen bsP2_88 125 nIn nCols items eb ac := rfl

private theorem bsPrepEBaseFast_eq_gen (pms : List BSMonomPM)
    (raw : List (List (List Int) × Nat)) (eb : Nat) :
    bsPrepEBaseFast pms raw eb = bsPrepEBaseFastGen bsP2_88 125 pms raw eb := rfl

private theorem bsPrepMonomConvColsGen_cons (P Q nIn nCols : Nat)
    (pm : BSMonomPM) (M : List (List BSInt)) (eM : Nat)
    (tl : List (BSMonomPM × (List (List BSInt) × Nat)))
    (eb : Nat) (ac : List (BSMonomPM × List (List BSInt))) :
    bsPrepMonomConvColsGen P Q nIn nCols ((pm, (M, eM)) :: tl) eb ac =
      bsPrepMonomConvColsGen P Q nIn nCols tl
        (eb + bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) Q)) eM) P)
        ((pm, bsNormMat (bsMat2DTranspose nIn nCols M)) :: ac) := by
  conv => lhs; unfold bsPrepMonomConvColsGen; dsimp only
  rw [bsForceNatOpt_eq0]; rfl

private theorem bsPrepMonomConvColsGen_acc (P Q nIn nCols : Nat)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (eBase : Nat) (acc : List (BSMonomPM × List (List BSInt))) :
    bsPrepMonomConvColsGen P Q nIn nCols items eBase acc =
      (eBase + (bsPrepMonomConvColsGen P Q nIn nCols items 0 []).1,
       acc.reverse ++ (bsPrepMonomConvColsGen P Q nIn nCols items 0 []).2) := by
  induction items generalizing eBase acc with
  | nil =>
      change (eBase, bsRevPlain acc []) = (eBase + 0, acc.reverse ++ bsRevPlain [] [])
      rw [bsRevPlain_eq', bsRevPlain_eq']; simp
  | cons it tl ih =>
      rcases it with ⟨pm, ⟨M, eM⟩⟩
      rw [bsPrepMonomConvColsGen_cons, bsPrepMonomConvColsGen_cons, Nat.zero_add,
          ih (eBase + _) ((pm, _) :: acc), ih _ [(pm, _)]]
      simp [List.reverse_cons, List.append_assoc, Nat.add_assoc]

private theorem bsPrepColsFast_acc (nIn cOff len : Nat)
    (pms : List BSMonomPM) (raw : List (List (List Int) × Nat))
    (acc : List (BSMonomPM × List (List BSInt))) :
    bsPrepColsFast nIn cOff len pms raw acc =
      acc.reverse ++ bsPrepColsFast nIn cOff len pms raw [] := by
  induction pms generalizing raw acc with
  | nil =>
      change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
      rw [bsRevPlain_eq', bsRevPlain_eq']; simp
  | cons pm tl ih =>
      cases raw with
      | nil =>
          change bsRevPlain acc [] = acc.reverse ++ bsRevPlain [] []
          rw [bsRevPlain_eq', bsRevPlain_eq']; simp
      | cons r raw' =>
          rcases r with ⟨M, eM⟩
          let Mt := bsNormMat (bsMat2DTranspose nIn len (bsMatOfInt (bsSliceMatInt cOff len M)))
          change bsPrepColsFast nIn cOff len tl raw' ((pm, Mt) :: acc) =
            acc.reverse ++ bsPrepColsFast nIn cOff len tl raw' [(pm, Mt)]
          rw [ih raw' ((pm, Mt) :: acc), ih raw' [(pm, Mt)]]
          simp [List.reverse_cons, List.append_assoc]

private theorem bsNorm_ofIntBS (z : Int) : bsNorm (ofIntBS z) = ofIntBS z := by
  cases z <;> rfl

private theorem bsNormList_map_ofIntBS (zs : List Int) :
    bsNormList (zs.map ofIntBS) = zs.map ofIntBS := by
  induction zs with
  | nil => rfl
  | cons z tl ih => rw [List.map_cons, bsNormList_cons', bsNorm_ofIntBS, ih]

private theorem bsNormMat_bsMatOfInt (M : List (List Int)) :
    bsNormMat (bsMatOfInt M) = bsMatOfInt M := by
  rw [bsNormMat_eq_map, bsMatOfInt_eq_map, List.map_map]
  congr 1; funext r; exact bsNormList_map_ofIntBS r

private theorem bsT2DListOfInt_cons (x : List (List Int) × Nat) (tl : List (List (List Int) × Nat)) :
    bsT2DListOfInt (x :: tl) = (bsMatOfInt x.1, x.2) :: bsT2DListOfInt tl :=
  bsConsStrict_eq' _ _

private theorem bsPrepEBaseFastGen_acc (P Q : Nat)
    (pms : List BSMonomPM) (raw : List (List (List Int) × Nat)) (eb : Nat) :
    bsPrepEBaseFastGen P Q pms raw eb = eb + bsPrepEBaseFastGen P Q pms raw 0 := by
  induction pms generalizing raw eb with
  | nil => exact (Nat.add_zero eb).symm
  | cons pm tl ih =>
      cases raw with
      | nil => exact (Nat.add_zero eb).symm
      | cons r raw' =>
          rcases r with ⟨M, eM⟩
          let eT := bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) Q)) eM) P
          change bsPrepEBaseFastGen P Q tl raw' (eb + eT) = eb + bsPrepEBaseFastGen P Q tl raw' (0 + eT)
          rw [Nat.zero_add, ih raw' (eb + eT), ih raw' eT, Nat.add_assoc]

private theorem bsPrepMonomConvColsGen_raw_spec (P Q nIn nCols cOff len : Nat)
    (pms : List BSMonomPM) (raw : List (List (List Int) × Nat))
    (hle : cOff + len ≤ nCols) :
    (bsPrepMonomConvColsGen P Q nIn nCols (bsZipMonomPMs pms (bsT2DListOfInt raw) []) 0 []).1 =
      bsPrepEBaseFastGen P Q pms raw 0 ∧
    ((bsPrepMonomConvColsGen P Q nIn nCols (bsZipMonomPMs pms (bsT2DListOfInt raw) []) 0 []).2).map
      (fun (pm, Mt) => (pm, bsSlice cOff len Mt)) =
      bsPrepColsFast nIn cOff len pms raw [] := by
  induction pms generalizing raw with
  | nil => exact ⟨rfl, rfl⟩
  | cons pm tl ih =>
      cases raw with
      | nil => exact ⟨rfl, rfl⟩
      | cons r raw' =>
          rcases r with ⟨M, eM⟩
          rw [bsT2DListOfInt_cons]
          change (bsPrepMonomConvColsGen P Q nIn nCols (bsZipMonomPMs tl (bsT2DListOfInt raw') [(pm, (bsMatOfInt M, eM))]) 0 []).1 = _ ∧
                 ((bsPrepMonomConvColsGen P Q nIn nCols (bsZipMonomPMs tl (bsT2DListOfInt raw') [(pm, (bsMatOfInt M, eM))]) 0 []).2).map _ = _
          rw [bsZipMonomPMs_acc tl (bsT2DListOfInt raw') [(pm, (bsMatOfInt M, eM))],
              List.reverse_singleton, List.singleton_append]
          rw [bsPrepMonomConvColsGen_cons, Nat.zero_add, bsPrepMonomConvColsGen_acc]
          rcases ih raw' with ⟨ih1, ih2⟩
          refine ⟨?_, ?_⟩
          · dsimp only
            rw [ih1]
            let eT := bsCeilDiv (Nat.mul (Nat.add pm.l1J (bsCeilDiv (Nat.mul 132 pm.eJ) Q)) eM) P
            change eT + bsPrepEBaseFastGen P Q tl raw' 0 = bsPrepEBaseFastGen P Q tl raw' (0 + eT)
            rw [Nat.zero_add, ← bsPrepEBaseFastGen_acc]
          · rw [List.reverse_singleton, List.singleton_append, List.map_cons]
            dsimp only
            have hMt : bsSlice cOff len (bsNormMat (bsMat2DTranspose nIn nCols (bsMatOfInt M))) =
                bsNormMat (bsMat2DTranspose nIn len (bsMatOfInt (bsSliceMatInt cOff len M))) := by
              rw [bsNormMat_slice, bsMat2DTranspose_slice nIn nCols cOff len _ hle, ← bsMatOfInt_slice]
            rw [hMt, ih2]
            change (pm, _) :: bsPrepColsFast nIn cOff len tl raw' [] =
              bsPrepColsFast nIn cOff len tl raw' [(pm, _)]
            rw [bsPrepColsFast_acc nIn cOff len tl raw' [(pm, _)], List.reverse_singleton, List.singleton_append]

theorem bsPrepMonomConvCols_raw_spec (nIn nCols cOff len : Nat)
    (pms : List BSMonomPM) (raw : List (List (List Int) × Nat))
    (hle : cOff + len ≤ nCols) :
    (bsPrepMonomConvCols nIn nCols (bsZipMonomPMs pms (bsT2DListOfInt raw) []) 0 []).1 =
      bsPrepEBaseFast pms raw 0 ∧
    ((bsPrepMonomConvCols nIn nCols (bsZipMonomPMs pms (bsT2DListOfInt raw) []) 0 []).2).map
      (fun (pm, Mt) => (pm, bsSlice cOff len Mt)) =
      bsPrepColsFast nIn cOff len pms raw [] :=
  bsPrepMonomConvColsGen_raw_spec bsP2_88 125 nIn nCols cOff len pms raw hle

def bsCheckSliceFastCtx (ctx : BSMonomFastCtx) (nIn nOut len cOff : Nat)
    (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (expM : List (List Int)) (expDe : Nat) : Bool :=
  bBSTube2DEq
    (bsMonomConvColsLoop ctx nOut len (bsPrepColsFast nIn cOff len pms rawT2D []) [] 0)
    (bsNormMat (bsMat2DTranspose nOut len (bsMatOfInt (bsSliceMatInt cOff len expM))), expDe)

theorem bsCheckConv80Slice8_of_fastCtx (ctx : BSMonomFastCtx) (cOff : Nat)
    (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (expM : List (List Int)) (expDe : Nat) (hle : cOff + 8 ≤ 80)
    (h : bsCheckSliceFastCtx ctx 56 80 8 cOff pms rawT2D expM expDe = true) :
    bsCheckConv80Slice8 (some (ctx, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []))
      cOff expM expDe = true := by
  dsimp only [bsCheckConv80Slice8]
  rw [bsExpCols_fast_eq 80 80 cOff 8 expM hle]
  have hSpec := (bsPrepMonomConvCols_raw_spec 56 80 cOff 8 pms rawT2D hle).2
  dsimp only [bsCheckSliceFastCtx] at h
  rw [← hSpec] at h
  have hLoop :
      bsMonomConvColsLoop ctx 80 8
        (bsDropCols cOff (bsPrepMonomConvCols 56 80 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2) [] 0 =
      bsMonomConvColsLoop ctx 80 8
        (((bsPrepMonomConvCols 56 80 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2).map
          (fun (pm, Mt) => (pm, bsSlice cOff 8 Mt))) [] 0 := by
    rw [bsDropCols_eq_map, ← bsMonomConvColsLoop_map_take 8 8 ctx 80 _ [] 0 (Nat.le_refl 8), List.map_map]
    have hMap :
        List.map ((fun (pm, Mt) => (pm, List.take 8 Mt)) ∘ fun (pm, Mt) => (pm, List.drop cOff Mt))
          (bsPrepMonomConvCols 56 80 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2 =
        List.map (fun (pm, Mt) => (pm, bsSlice cOff 8 Mt))
          (bsPrepMonomConvCols 56 80 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2 := by
      congr 1; funext ⟨pm, Mt⟩; simp [Function.comp, bsSlice_eq']
    rw [hMap]
  rw [hLoop]; exact h

theorem bsCheckConv56Slice7_of_fastCtx (ctx : BSMonomFastCtx) (cOff : Nat)
    (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (expM : List (List Int)) (expDe : Nat) (hle : cOff + 7 ≤ 56)
    (h : bsCheckSliceFastCtx ctx 56 56 7 cOff pms rawT2D expM expDe = true) :
    bsCheckConv56Slice7 (some (ctx, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []))
      cOff expM expDe = true := by
  dsimp only [bsCheckConv56Slice7]
  rw [bsExpCols_fast_eq 56 56 cOff 7 expM hle]
  have hSpec := (bsPrepMonomConvCols_raw_spec 56 56 cOff 7 pms rawT2D hle).2
  dsimp only [bsCheckSliceFastCtx] at h
  rw [← hSpec] at h
  have hLoop :
      bsMonomConvColsLoop ctx 56 7
        (bsDropCols cOff (bsPrepMonomConvCols 56 56 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2) [] 0 =
      bsMonomConvColsLoop ctx 56 7
        (((bsPrepMonomConvCols 56 56 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2).map
          (fun (pm, Mt) => (pm, bsSlice cOff 7 Mt))) [] 0 := by
    rw [bsDropCols_eq_map, ← bsMonomConvColsLoop_map_take 7 7 ctx 56 _ [] 0 (Nat.le_refl 7), List.map_map]
    have hMap :
        List.map ((fun (pm, Mt) => (pm, List.take 7 Mt)) ∘ fun (pm, Mt) => (pm, List.drop cOff Mt))
          (bsPrepMonomConvCols 56 56 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2 =
        List.map (fun (pm, Mt) => (pm, bsSlice cOff 7 Mt))
          (bsPrepMonomConvCols 56 56 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).2 := by
      congr 1; funext ⟨pm, Mt⟩; simp [Function.comp, bsSlice_eq']
    rw [hMap]
  rw [hLoop]; exact h

def bIsRectInt (nRows nCols : Nat) (M : List (List Int)) : Bool :=
  Nat.beq M.length nRows &&
  bsAllPlain (fun r => Nat.beq r.length nCols) M

private theorem bsPeelHeads_norm_transpose (row : List BSInt) (rows : List (List BSInt)) :
    bsPeelHeads (bsNormMat (bsMat2DTransposeLoop row.length (row :: rows) [])) [] [] =
      (bsNormList row, bsNormMat (bsMat2DTransposeLoop row.length rows [])) := by
  induction row generalizing rows with
  | nil => rfl
  | cons x xs ih =>
      rw [List.length_cons, bsMat2DTransposeLoop_succ, bsMat2DTransposeLoop_succ,
          bsNormMat_cons', bsPeelHeads_spec]; dsimp only [List.reverse_nil, List.nil_append]
      simp only [List.map_cons, bsHead0, List.tail_cons, bsNormList_cons']
      have hsub := ih (rows.map List.tail)
      rw [bsPeelHeads_spec] at hsub; dsimp only [List.reverse_nil, List.nil_append] at hsub
      have h1 := congrArg Prod.fst hsub
      have h2 := congrArg Prod.snd hsub
      dsimp only at h1 h2
      rw [h1, h2, bsNormMat_cons']

private theorem bsTransposeLoop_double_norm (c : Nat) :
    ∀ (M : List (List BSInt)), (∀ r ∈ M, r.length = c) →
      bsMat2DTransposeLoop M.length (bsNormMat (bsMat2DTransposeLoop c M [])) [] = bsNormMat M
  | [], _ => rfl
  | row :: rows, hM => by
      have hrow : row.length = c := hM row List.mem_cons_self
      have hrows : ∀ r ∈ rows, r.length = c := fun r hr => hM r (List.mem_cons_of_mem _ hr)
      subst hrow
      rw [List.length_cons, bsMat2DTransposeLoop_succ, bsNormMat_cons']
      have hp := bsPeelHeads_norm_transpose row rows
      rw [bsPeelHeads_spec] at hp; dsimp only [List.reverse_nil, List.nil_append] at hp
      have hp1 := congrArg Prod.fst hp
      have hp2 := congrArg Prod.snd hp
      dsimp only at hp1 hp2
      rw [hp1, hp2, bsTransposeLoop_double_norm row.length rows hrows]

private theorem bsMat2DTranspose_of_len_eq (nRows nCols : Nat) (M : List (List BSInt))
    (h : M.length = nRows) :
    bsMat2DTranspose nRows nCols M = bsMat2DTransposeLoop nCols M [] := by
  subst h
  unfold bsMat2DTranspose
  rw [bsAppendPlain_eq', bsListTake_eq', List.take_length]
  have h0 : Nat.sub M.length (Nat.min M.length M.length) = 0 := by
    change M.length - min M.length M.length = 0; omega
  rw [h0]
  change bsMat2DTransposeLoop nCols (M ++ []) [] = _
  rw [List.append_nil]

private theorem length_bsMat2DTransposeLoop (k : Nat) (M : List (List BSInt)) :
    (bsMat2DTransposeLoop k M []).length = k := by
  induction k generalizing M with
  | zero => rfl
  | succ k ih => rw [bsMat2DTransposeLoop_succ, List.length_cons, ih]

private theorem bsAllPlain_eq_all' {α : Type} (p : α → Bool) (xs : List α) :
    bsAllPlain p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (if p x then bsAllPlain p tl else false) = (x :: tl).all p
      cases hp : p x <;> simp [hp, ih]

private theorem bsListToInt_ofIntBS (zs : List Int) :
    bsListToInt (zs.map ofIntBS) = zs := by
  induction zs with
  | nil => rfl
  | cons z tl ih =>
      cases z with
      | ofNat n =>
          change bsConsStrict (Int.ofNat n) (bsListToInt (tl.map ofIntBS)) = Int.ofNat n :: tl
          rw [bsConsStrict_eq', ih]
      | negSucc k =>
          change bsConsStrict (Int.negSucc k) (bsListToInt (tl.map ofIntBS)) = Int.negSucc k :: tl
          rw [bsConsStrict_eq', ih]

private theorem bsMatToInt_bsMatOfInt (M : List (List Int)) :
    bsMatToInt (bsMatOfInt M) = M := by
  induction M with
  | nil => rfl
  | cons r tl ih =>
      rw [bsMatOfInt_cons']
      change (match bsListToInt (bsListOfInt r) with
        | [] => bsConsStrict [] (bsMatToInt (bsMatOfInt tl))
        | h :: t => bsConsStrict (h :: t) (bsMatToInt (bsMatOfInt tl))) = r :: tl
      rw [bsListOfInt_eq_map, bsListToInt_ofIntBS, ih]
      cases r <;> exact bsConsStrict_eq' _ _

private theorem bsTube2DToInt_double_transpose (nOut nCols eTot : Nat) (expM : List (List Int))
    (hRect : bIsRectInt nOut nCols expM = true) :
    bsTube2DToInt
      (fOptBind (bsForceTube2DOpt
        (bsMat2DTranspose nCols nOut (bsNormMat (bsMat2DTranspose nOut nCols (bsMatOfInt expM))), eTot))
        ([], 0) fun r => r) = (expM, eTot) := by
  simp only [bIsRectInt, Bool.and_eq_true, Nat.beq_eq, bsAllPlain_eq_all', List.all_eq_true] at hRect
  rcases hRect with ⟨hLen, hRows⟩
  have hM_len : (bsMatOfInt expM).length = nOut := by
    rw [bsMatOfInt_eq_map, List.length_map, hLen]
  have hM_rows : ∀ r ∈ bsMatOfInt expM, r.length = nCols := by
    rw [bsMatOfInt_eq_map]
    intro r hr
    rcases List.mem_map.mp hr with ⟨r0, hr0, rfl⟩
    rw [List.length_map, hRows r0 hr0]
  rw [bsMat2DTranspose_of_len_eq nOut nCols _ hM_len]
  have hCols_len : (bsNormMat (bsMat2DTransposeLoop nCols (bsMatOfInt expM) [])).length = nCols := by
    rw [bsNormMat_eq_map, List.length_map, length_bsMat2DTransposeLoop]
  rw [bsMat2DTranspose_of_len_eq nCols nOut _ hCols_len, ← hM_len,
      bsTransposeLoop_double_norm nCols (bsMatOfInt expM) hM_rows, bsNormMat_bsMatOfInt]
  dsimp [bsForceTube2DOpt, fOptBind, bsTube2DToInt]
  rw [bsNormMat_bsMatOfInt]
  cases h : bsMatOfInt expM with
  | nil =>
      have hm := bsMatToInt_bsMatOfInt expM
      rw [h] at hm; simp [← hm, bsMatToInt]
  | cons r rs =>
      dsimp only
      have hm := bsMatToInt_bsMatOfInt expM
      rw [h] at hm
      rw [hm]
      cases expM <;> rfl

private theorem bTube2DEq_self (t : List (List Int) × Nat) : bTube2DEq t t = true := by
  rcases t with ⟨M, e⟩
  have hList : ∀ xs : List Int, bsListIntEqRec xs xs = true := by
    intro xs; induction xs with
    | nil => rfl
    | cons x tl ih =>
        have hx : bIntEq x x = true := by cases x <;> simp [bIntEq]
        change (bIntEq x x && bsListIntEqRec tl tl) = true
        rw [hx, ih]; rfl
  have hMat : ∀ A : List (List Int), bsMat2DEqRec A A = true := by
    intro A; induction A with
    | nil => rfl
    | cons r tl ih =>
        change (bsListIntEqRec r r && bsMat2DEqRec tl tl) = true
        rw [hList r, ih]; rfl
  simp [bTube2DEq, hMat]

def bsCheckConv80JoinFast (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat) : Bool :=
  bIsRectInt 80 80 exp.1 &&
  Nat.beq (Nat.add (bsPrepEBaseFast pms rawT2D 0)
                   (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4))))) exp.2

private theorem cols_join_80 (T : List (List BSInt)) (hTlen : T.length = 80) :
    bsAppendPlain (bsSlice 0 16 T)
      (bsAppendPlain (bsSlice 16 16 T)
        (bsAppendPlain (bsSlice 32 16 T)
          (bsAppendPlain (bsSlice 48 16 T) (bsSlice 64 16 T)))) = T := by
  simp only [bsAppendPlain_eq', bsSlice_eq']
  have h48 : (T.drop 48).take 16 ++ (T.drop 64).take 16 = (T.drop 48).take 32 := by
    have := List.take_add (l := T.drop 48) (i := 16) (j := 16)
    rw [List.drop_drop] at this; exact this.symm
  have h32 : (T.drop 32).take 16 ++ (T.drop 48).take 32 = (T.drop 32).take 48 := by
    have := List.take_add (l := T.drop 32) (i := 16) (j := 32)
    rw [List.drop_drop] at this; exact this.symm
  have h16 : (T.drop 16).take 16 ++ (T.drop 32).take 48 = (T.drop 16).take 64 := by
    have := List.take_add (l := T.drop 16) (i := 16) (j := 48)
    rw [List.drop_drop] at this; exact this.symm
  have h0 : (T.drop 0).take 16 ++ (T.drop 16).take 64 = T.take 80 := by
    rw [List.drop_zero]
    exact (List.take_add (l := T) (i := 16) (j := 64)).symm
  rw [h48, h32, h16, h0, ← hTlen, List.take_length]

private theorem cols_join_56 (T : List (List BSInt)) (hTlen : T.length = 56) :
    bsAppendPlain (bsSlice 0 14 T)
      (bsAppendPlain (bsSlice 14 14 T)
        (bsAppendPlain (bsSlice 28 14 T) (bsSlice 42 14 T))) = T := by
  simp only [bsAppendPlain_eq', bsSlice_eq']
  have h28 : (T.drop 28).take 14 ++ (T.drop 42).take 14 = (T.drop 28).take 28 := by
    have := List.take_add (l := T.drop 28) (i := 14) (j := 14)
    rw [List.drop_drop] at this; exact this.symm
  have h14 : (T.drop 14).take 14 ++ (T.drop 28).take 28 = (T.drop 14).take 42 := by
    have := List.take_add (l := T.drop 14) (i := 14) (j := 28)
    rw [List.drop_drop] at this; exact this.symm
  have h0 : (T.drop 0).take 14 ++ (T.drop 14).take 42 = T.take 56 := by
    rw [List.drop_zero]
    exact (List.take_add (l := T) (i := 14) (j := 42)).symm
  rw [h28, h14, h0, ← hTlen, List.take_length]

private theorem bsExpCols_def (nRowsOut nCols2D cOff cLen : Nat) (expM : List (List Int)) :
    bsExpCols nRowsOut nCols2D cOff cLen expM =
      bsSlice cOff cLen (bsNormMat (bsMat2DTranspose nRowsOut nCols2D (bsMatOfInt expM))) := rfl

private theorem bsCheckConv80Join_some (ctx : BSMonomFastCtx)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat) :
    bsCheckConv80Join (some (ctx, items)) exp de0 de1 de2 de3 de4 =
      bTube2DEq (bsTube2DToInt (fOptBind (bsForceTube2DOpt
        (bsMat2DTranspose 80 80
          (bsAppendPlain (bsExpCols 80 80 0 16 exp.1)
            (bsAppendPlain (bsExpCols 80 80 16 16 exp.1)
              (bsAppendPlain (bsExpCols 80 80 32 16 exp.1)
                (bsAppendPlain (bsExpCols 80 80 48 16 exp.1) (bsExpCols 80 80 64 16 exp.1))))),
         Nat.add (bsPrepMonomConvCols 56 80 items 0 []).1
           (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4)))))) ([], 0) fun r => r)) exp := rfl

private theorem bsCheckConv56Join_some (ctx : BSMonomFastCtx)
    (items : List (BSMonomPM × (List (List BSInt) × Nat)))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat) :
    bsCheckConv56Join (some (ctx, items)) exp de0 de1 de2 de3 =
      bTube2DEq (bsTube2DToInt (fOptBind (bsForceTube2DOpt
        (bsMat2DTranspose 56 56
          (bsAppendPlain (bsExpCols 56 56 0 14 exp.1)
            (bsAppendPlain (bsExpCols 56 56 14 14 exp.1)
              (bsAppendPlain (bsExpCols 56 56 28 14 exp.1) (bsExpCols 56 56 42 14 exp.1)))),
         Nat.add (bsPrepMonomConvCols 56 56 items 0 []).1
           (Nat.add de0 (Nat.add de1 (Nat.add de2 de3))))) ([], 0) fun r => r)) exp := rfl

theorem bsCheckConv80Join_of_fastCtx (ctx : BSMonomFastCtx)
    (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 de4 : Nat)
    (h : bsCheckConv80JoinFast pms rawT2D exp de0 de1 de2 de3 de4 = true) :
    bsCheckConv80Join (some (ctx, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []))
      exp de0 de1 de2 de3 de4 = true := by
  simp only [bsCheckConv80JoinFast, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨hRect, hE⟩
  have hEb := (bsPrepMonomConvCols_raw_spec 56 80 0 0 pms rawT2D (by omega)).1
  have hE' : Nat.add (bsPrepMonomConvCols 56 80 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).1
      (Nat.add de0 (Nat.add de1 (Nat.add de2 (Nat.add de3 de4)))) = exp.2 := by
    rw [hEb]; exact hE
  have hTlen : (bsNormMat (bsMat2DTranspose 80 80 (bsMatOfInt exp.1))).length = 80 := by
    rw [bsNormMat_eq_map, List.length_map]; unfold bsMat2DTranspose; rw [length_bsMat2DTransposeLoop]
  have hCols := cols_join_80 (bsNormMat (bsMat2DTranspose 80 80 (bsMatOfInt exp.1))) hTlen
  have hOut : bsTube2DToInt (fOptBind (bsForceTube2DOpt
      (bsMat2DTranspose 80 80 (bsNormMat (bsMat2DTranspose 80 80 (bsMatOfInt exp.1))), exp.2)) ([], 0) fun r => r) = exp := by
    rw [bsTube2DToInt_double_transpose 80 80 exp.2 exp.1 hRect]
  rw [bsCheckConv80Join_some, bsExpCols_def, bsExpCols_def, bsExpCols_def, bsExpCols_def, bsExpCols_def,
      hCols, hE', hOut]
  exact bTube2DEq_self exp

def bsCheckConv56JoinFast (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat) : Bool :=
  bIsRectInt 56 56 exp.1 &&
  Nat.beq (Nat.add (bsPrepEBaseFast pms rawT2D 0)
                   (Nat.add de0 (Nat.add de1 (Nat.add de2 de3)))) exp.2

theorem bsCheckConv56Join_of_fastCtx (ctx : BSMonomFastCtx)
    (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (exp : List (List Int) × Nat) (de0 de1 de2 de3 : Nat)
    (h : bsCheckConv56JoinFast pms rawT2D exp de0 de1 de2 de3 = true) :
    bsCheckConv56Join (some (ctx, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []))
      exp de0 de1 de2 de3 = true := by
  simp only [bsCheckConv56JoinFast, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨hRect, hE⟩
  have hEb := (bsPrepMonomConvCols_raw_spec 56 56 0 0 pms rawT2D (by omega)).1
  have hE' : Nat.add (bsPrepMonomConvCols 56 56 (bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []) 0 []).1
      (Nat.add de0 (Nat.add de1 (Nat.add de2 de3))) = exp.2 := by
    rw [hEb]; exact hE
  have hTlen : (bsNormMat (bsMat2DTranspose 56 56 (bsMatOfInt exp.1))).length = 56 := by
    rw [bsNormMat_eq_map, List.length_map]; unfold bsMat2DTranspose; rw [length_bsMat2DTransposeLoop]
  have hCols := cols_join_56 (bsNormMat (bsMat2DTranspose 56 56 (bsMatOfInt exp.1))) hTlen
  have hOut : bsTube2DToInt (fOptBind (bsForceTube2DOpt
      (bsMat2DTranspose 56 56 (bsNormMat (bsMat2DTranspose 56 56 (bsMatOfInt exp.1))), exp.2)) ([], 0) fun r => r) = exp := by
    rw [bsTube2DToInt_double_transpose 56 56 exp.2 exp.1 hRect]
  rw [bsCheckConv56Join_some, bsExpCols_def, bsExpCols_def, bsExpCols_def, bsExpCols_def,
      hCols, hE', hOut]
  exact bTube2DEq_self exp

def bsCheckSliceFast (nIn nOut len cOff : Nat)
    (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (expM : List (List Int)) (expDe : Nat) : Bool :=
  bsCheckSliceFastCtx litMctx56 nIn nOut len cOff pms rawT2D expM expDe

def bsCheckE1L2GJoinFast (pms : List BSMonomPM) (rawT2D : List (List (List Int) × Nat))
    (rawGII : List (List Int × Nat))
    (exp : (List (List Int) × Nat) × (List Int × Nat)) (de0 de1 de2 de3 : Nat) : Bool :=
  bsCheckConv56JoinFast pms rawT2D exp.1 de0 de1 de2 de3 &&
  bTube1DEq (bsTube1DToInt (bsApplyMonomSumFast litMctx56 1 56 (bsZipMonomPM1D pms (bsT1DListOfInt rawGII) []))) exp.2

/-! ### Top-Level Fast `BCx`, `C2`, `E1L2G`, `E1L3` Certifiers -/

theorem cert_fStageBCxChunk_fast10 (isCL : Bool) (off : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (r0 r1 r2 r3 : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
    (hne : (bsSlice off 4 seC2aUvs).isEmpty = false)
    (hp0 : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice off 1 seC2aUvs) sbpC2aUvs) (bsT2DListOfInt r0) = true)
    (hp1 : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice (off + 1) 1 seC2aUvs) sbpC2aUvs) (bsT2DListOfInt r1) = true)
    (hp2 : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice (off + 2) 1 seC2aUvs) sbpC2aUvs) (bsT2DListOfInt r2) = true)
    (hp3 : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice ((off + 2) + 1) 1 seC2aUvs) sbpC2aUvs) (bsT2DListOfInt r3) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off 4 seC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 80 8 0  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 80 8 8  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 80 8 16 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 80 8 24 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 80 8 32 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 80 8 40 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 80 8 48 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 80 8 56 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d7 = true)
    (hs8 : bsCheckSliceFast 56 80 8 64 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d8 = true)
    (hs9 : bsCheckSliceFast 56 80 8 72 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d9 = true)
    (hj  : bsCheckConv80JoinFast pms ((r0 ++ r1) ++ (r2 ++ r3)) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) = true) :
    bTube2DEq (fStageBCxChunk isCL off 4 sbpC2aUvs seC2aUvs) exp = true :=
  cert_fStageBCxChunk_mctx10 isCL off sbpC2aUvs seC2aUvs r0 r1 r2 r3 pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hne hp0 hp1 hp2 hp3 hpm
    (bsCheckConv80Slice8_of_fastCtx litMctx56 0  pms _ exp.1 d0 (by omega) hs0)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 8  pms _ exp.1 d1 (by omega) hs1)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 16 pms _ exp.1 d2 (by omega) hs2)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 24 pms _ exp.1 d3 (by omega) hs3)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 32 pms _ exp.1 d4 (by omega) hs4)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 40 pms _ exp.1 d5 (by omega) hs5)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 48 pms _ exp.1 d6 (by omega) hs6)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 56 pms _ exp.1 d7 (by omega) hs7)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 64 pms _ exp.1 d8 (by omega) hs8)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 72 pms _ exp.1 d9 (by omega) hs9)
    (bsCheckConv80Join_of_fastCtx litMctx56 pms _ exp _ _ _ _ _ hj)

theorem cert_fStageC2Chunk_fast10 (isCL : Bool) (off : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (r0 r1 r2 r3 : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
    (hne : (bsSlice off 4 sbpC2aUvs).isEmpty = false)
    (hp0 : bBSTube2DListEq (bsC2T2DSubFast isCL (bsSlice off 1 sbpC2aUvs) sepC2aUvs) (bsT2DListOfInt r0) = true)
    (hp1 : bBSTube2DListEq (bsC2T2DSubFast isCL (bsSlice (off + 1) 1 sbpC2aUvs) sepC2aUvs) (bsT2DListOfInt r1) = true)
    (hp2 : bBSTube2DListEq (bsC2T2DSubFast isCL (bsSlice (off + 2) 1 sbpC2aUvs) sepC2aUvs) (bsT2DListOfInt r2) = true)
    (hp3 : bBSTube2DListEq (bsC2T2DSubFast isCL (bsSlice ((off + 2) + 1) 1 sbpC2aUvs) sepC2aUvs) (bsT2DListOfInt r3) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsNeg litMctx56 off 4 sbpC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 80 8 0  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 80 8 8  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 80 8 16 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 80 8 24 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 80 8 32 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 80 8 40 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 80 8 48 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 80 8 56 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d7 = true)
    (hs8 : bsCheckSliceFast 56 80 8 64 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d8 = true)
    (hs9 : bsCheckSliceFast 56 80 8 72 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d9 = true)
    (hj  : bsCheckConv80JoinFast pms ((r0 ++ r1) ++ (r2 ++ r3)) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) = true) :
    bTube2DEq (fStageC2Chunk isCL off 4 sbpC2aUvs sepC2aUvs) exp = true :=
  cert_fStageC2Chunk_mctx10 isCL off sbpC2aUvs sepC2aUvs r0 r1 r2 r3 pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hne hp0 hp1 hp2 hp3 hpm
    (bsCheckConv80Slice8_of_fastCtx litMctx56 0  pms _ exp.1 d0 (by omega) hs0)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 8  pms _ exp.1 d1 (by omega) hs1)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 16 pms _ exp.1 d2 (by omega) hs2)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 24 pms _ exp.1 d3 (by omega) hs3)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 32 pms _ exp.1 d4 (by omega) hs4)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 40 pms _ exp.1 d5 (by omega) hs5)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 48 pms _ exp.1 d6 (by omega) hs6)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 56 pms _ exp.1 d7 (by omega) hs7)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 64 pms _ exp.1 d8 (by omega) hs8)
    (bsCheckConv80Slice8_of_fastCtx litMctx56 72 pms _ exp.1 d9 (by omega) hs9)
    (bsCheckConv80Join_of_fastCtx litMctx56 pms _ exp _ _ _ _ _ hj)

theorem cert_fStageE1L2GChunk_fast8 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (rawT2D : List (List (List Int) × Nat)) (rawGII : List (List Int × Nat)) (pms : List BSMonomPM)
    (exp : (List (List Int) × Nat) × (List Int × Nat))
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (hne : (bsSlice off len sbpC2aUvs).isEmpty = false)
    (hp  : bBSTube2D1DListsEq (bsE1L2GT2DSub isCL off len sbpC2aUvs sepC2aUvs)
             (bsT2DListOfInt rawT2D, bsT1DListOfInt rawGII) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off len sbpC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 56 7 0  pms rawT2D exp.1.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 56 7 7  pms rawT2D exp.1.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 56 7 14 pms rawT2D exp.1.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 56 7 21 pms rawT2D exp.1.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 56 7 28 pms rawT2D exp.1.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 56 7 35 pms rawT2D exp.1.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 56 7 42 pms rawT2D exp.1.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 56 7 49 pms rawT2D exp.1.1 d7 = true)
    (hj  : bsCheckE1L2GJoinFast pms rawT2D rawGII exp (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true) :
    bTube2D1DEq (fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs) exp = true := by
  have hjCtx : ∀ ctx,
      bsCheckConv56JoinFast pms rawT2D exp.1 (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true →
      bTube1DEq (bsTube1DToInt (bsApplyMonomSumFast ctx 1 56 (bsZipMonomPM1D pms (bsT1DListOfInt rawGII) []))) exp.2 = true →
      bsCheckE1L2GJoin
        (some ((ctx, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []),
          bsTube1DToInt (bsApplyMonomSumFast ctx 1 56 (bsZipMonomPM1D pms (bsT1DListOfInt rawGII) []))))
        exp (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true := by
    intro ctx h1 h2
    dsimp only [bsCheckE1L2GJoin]
    rw [Bool.and_eq_true]
    exact ⟨bsCheckConv56Join_of_fastCtx ctx pms rawT2D exp.1 _ _ _ _ h1, h2⟩
  have hjAnd :
      bsCheckConv56JoinFast pms rawT2D exp.1 (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true ∧
      bTube1DEq (bsTube1DToInt (bsApplyMonomSumFast litMctx56 1 56 (bsZipMonomPM1D pms (bsT1DListOfInt rawGII) []))) exp.2 = true :=
    Bool.and_eq_true _ _ |>.mp hj
  exact cert_fStageE1L2GChunk_mctx8 isCL off len sbpC2aUvs sepC2aUvs rawT2D rawGII pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 hne hp hpm
    (bsCheckConv56Slice7_of_fastCtx litMctx56 0  pms rawT2D exp.1.1 d0 (by omega) hs0)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 7  pms rawT2D exp.1.1 d1 (by omega) hs1)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 14 pms rawT2D exp.1.1 d2 (by omega) hs2)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 21 pms rawT2D exp.1.1 d3 (by omega) hs3)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 28 pms rawT2D exp.1.1 d4 (by omega) hs4)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 35 pms rawT2D exp.1.1 d5 (by omega) hs5)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 42 pms rawT2D exp.1.1 d6 (by omega) hs6)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 49 pms rawT2D exp.1.1 d7 (by omega) hs7)
    (hjCtx litMctx56 hjAnd.1 hjAnd.2)

theorem cert_fStageE1L3Chunk_fast8 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (rawT2D : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (hne : (bsSlice off len sbpC2aUvs).isEmpty = false)
    (hp  : bBSTube2DListEq (bsE1L3T2DSub isCL off len sbpC2aUvs seC2aUvs) (bsT2DListOfInt rawT2D) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off len sbpC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 56 7 0  pms rawT2D exp.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 56 7 7  pms rawT2D exp.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 56 7 14 pms rawT2D exp.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 56 7 21 pms rawT2D exp.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 56 7 28 pms rawT2D exp.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 56 7 35 pms rawT2D exp.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 56 7 42 pms rawT2D exp.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 56 7 49 pms rawT2D exp.1 d7 = true)
    (hj  : bsCheckConv56JoinFast pms rawT2D exp (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true) :
    bTube2DEq (fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs) exp = true :=
  cert_fStageE1L3Chunk_mctx8 isCL off len sbpC2aUvs seC2aUvs rawT2D pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 hne hp hpm
    (bsCheckConv56Slice7_of_fastCtx litMctx56 0  pms rawT2D exp.1 d0 (by omega) hs0)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 7  pms rawT2D exp.1 d1 (by omega) hs1)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 14 pms rawT2D exp.1 d2 (by omega) hs2)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 21 pms rawT2D exp.1 d3 (by omega) hs3)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 28 pms rawT2D exp.1 d4 (by omega) hs4)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 35 pms rawT2D exp.1 d5 (by omega) hs5)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 42 pms rawT2D exp.1 d6 (by omega) hs6)
    (bsCheckConv56Slice7_of_fastCtx litMctx56 49 pms rawT2D exp.1 d7 (by omega) hs7)
    (bsCheckConv56Join_of_fastCtx litMctx56 pms rawT2D exp _ _ _ _ hj)

/-! ### `v10` Prepacked & 1-Shot Row-Packed Clenshaw Fast Certifiers (`< 2.5 GiB` RSS) -/

private theorem bsForceNatOpt_eq' (n : Nat) : bsForceNatOpt n = some n := rfl

private theorem bsForceTube1DOpt_eq' (t : List BSInt × Nat) :
    bsForceTube1DOpt t = some (bsNormList t.1, t.2) := by
  rcases t with ⟨cs, e⟩
  unfold bsForceTube1DOpt; dsimp only; rw [bsForceNatOpt_eq']
  cases bsNormList cs <;> rfl

private theorem bsForceTube2DOpt_eq' (T : List (List BSInt) × Nat) :
    bsForceTube2DOpt T = some (bsNormMat T.1, T.2) := by
  rcases T with ⟨M, e⟩
  unfold bsForceTube2DOpt; dsimp only; rw [bsForceNatOpt_eq']
  cases bsNormMat M <;> rfl

private theorem bBSIntEq_self' (x : BSInt) : bBSIntEq x x = true := by
  cases x <;> simp [bBSIntEq]

private theorem bBSListEq_self' (xs : List BSInt) : bBSListEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bBSIntEq x x && bBSListEq tl tl) = true
      rw [bBSIntEq_self', ih]; rfl

private theorem bBSMatEq_self' (M : List (List BSInt)) : bBSMatEq M M = true := by
  induction M with
  | nil => rfl
  | cons r tl ih =>
      change (bBSListEq r r && bBSMatEq tl tl) = true
      rw [bBSListEq_self', ih]; rfl

private theorem bBSTube1DEq_self' (t : List BSInt × Nat) : bBSTube1DEq t t = true := by
  rcases t with ⟨cs, e⟩
  simp [bBSTube1DEq, bBSListEq_self']

private theorem bBSTube1DListEq_self' (xs : List (List BSInt × Nat)) :
    bBSTube1DListEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bBSTube1DEq x x && bBSTube1DListEq tl tl) = true
      rw [bBSTube1DEq_self', ih]; rfl

private theorem bBSTube2DEq_self' (t : List (List BSInt) × Nat) : bBSTube2DEq t t = true := by
  rcases t with ⟨M, e⟩
  simp [bBSTube2DEq, bBSMatEq_self']

private theorem bBSTube2DListEq_self' (xs : List (List (List BSInt) × Nat)) :
    bBSTube2DListEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bBSTube2DEq x x && bBSTube2DListEq tl tl) = true
      rw [bBSTube2DEq_self', ih]; rfl

private theorem bBSTube2D1DListsEq_self'
    (p : List (List (List BSInt) × Nat) × List (List BSInt × Nat)) :
    bBSTube2D1DListsEq p p = true := by
  rcases p with ⟨a, b⟩
  simp [bBSTube2D1DListsEq, bBSTube2DListEq_self', bBSTube1DListEq_self']

private theorem bsT1DListOfInt_append' (xs ys : List (List Int × Nat)) :
    bsT1DListOfInt (xs ++ ys) = bsT1DListOfInt xs ++ bsT1DListOfInt ys := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change bsConsStrict (bsListOfInt x.1, x.2) (bsT1DListOfInt (tl ++ ys)) =
        bsConsStrict (bsListOfInt x.1, x.2) (bsT1DListOfInt tl) ++ bsT1DListOfInt ys
      rw [bsConsStrict_eq', bsConsStrict_eq', List.cons_append, ih]

private theorem bsSlice_four_1' {α : Type} (off : Nat) (xs : List α) :
    bsSlice off 4 xs =
      (bsSlice off 1 xs ++ bsSlice (off + 1) 1 xs) ++
      (bsSlice (off + 2) 1 xs ++ bsSlice ((off + 2) + 1) 1 xs) := by
  simp only [bsSlice_eq']
  have h2a : (xs.drop off).take 1 ++ (xs.drop (off + 1)).take 1 = (xs.drop off).take 2 := by
    have := List.take_add (l := xs.drop off) (i := 1) (j := 1)
    rw [List.drop_drop] at this; exact this.symm
  have h2b : (xs.drop (off + 2)).take 1 ++ (xs.drop ((off + 2) + 1)).take 1 = (xs.drop (off + 2)).take 2 := by
    have := List.take_add (l := xs.drop (off + 2)) (i := 1) (j := 1)
    rw [List.drop_drop] at this; exact this.symm
  rw [h2a, h2b]
  have h4 := List.take_add (l := xs.drop off) (i := 2) (j := 2)
  rw [List.drop_drop] at h4; exact h4

private theorem bsExtractU44_72_append' (xs ys : List (List Int × List Int)) :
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
    | nil => intro acc; change bsRevPlain acc [] = acc.reverse ++ []; rw [bsRevPlain_eq', List.append_nil]
    | cons p zs ih =>
        intro acc
        have hS : loop (p :: zs) acc = loop zs ((bsNormList (step p).1, (step p).2) :: acc) := by
          dsimp only [loop, step]; rw [bsForceTube1DOpt_eq']; dsimp only; rw [bsConsStrict_eq']
        rw [hS, ih]; simp [List.reverse_cons, List.append_assoc]
  change loop (xs ++ ys) [] = loop xs [] ++ loop ys []
  rw [hAux (xs ++ ys) [], hAux xs [], hAux ys []]
  simp

private theorem bsPrepack44List_append' (needRev : Bool) (xs ys : List (List BSInt × Nat)) :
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
    | nil => intro acc; change bsRevPlain acc [] = acc.reverse ++ []; rw [bsRevPlain_eq', List.append_nil]
    | cons t zs ih =>
        intro acc
        have hS : loop (t :: zs) acc = loop zs (bsPrepack44 needRev t :: acc) := by
          dsimp only [loop]
          cases hP : bsPrepack44 needRev t with
          | mk r e m l a1 a2 r1 r2 => dsimp only; rw [bsConsStrict_eq']
        rw [hS, ih]; simp [List.reverse_cons, List.append_assoc]
  change loop (xs ++ ys) [] = loop xs [] ++ loop ys []
  rw [hAux (xs ++ ys) [], hAux xs [], hAux ys []]
  simp

private theorem bsMap2D_append' {β : Type} (f : β → List (List BSInt) × Nat) (xs ys : List β) :
    bsMap2D f (xs ++ ys) [] = bsMap2D f xs [] ++ bsMap2D f ys [] := by
  have hAux : ∀ (zs : List β) (acc : List (List (List BSInt) × Nat)),
      bsMap2D f zs acc = acc.reverse ++ zs.map (fun x => (bsNormMat (f x).1, (f x).2)) := by
    intro zs; induction zs with
    | nil => intro acc; change bsRevPlain acc [] = acc.reverse ++ []; rw [bsRevPlain_eq', List.append_nil]
    | cons x zs ih =>
        intro acc
        have hStep : bsMap2D f (x :: zs) acc = bsMap2D f zs ((bsNormMat (f x).1, (f x).2) :: acc) := by
          unfold bsMap2D; dsimp only; rw [bsForceTube2DOpt_eq']
        rw [hStep, ih]; simp [List.reverse_cons, List.append_assoc]
  rw [hAux (xs ++ ys) [], hAux xs [], hAux ys []]
  simp

private theorem bsWithSplit112_append' {β : Type} (f1 f2 : BSSplit208 → List β) :
    bsWithSplit112 (fun s => f1 s ++ f2 s) = bsWithSplit112 f1 ++ bsWithSplit112 f2 := by
  have h : ∀ (optS : Option BSSplit208),
      fOptBind optS (f1 (BSSplit208.mk 1 1 0 0) ++ f2 (BSSplit208.mk 1 1 0 0)) (fun s => f1 s ++ f2 s) =
      fOptBind optS (f1 (BSSplit208.mk 1 1 0 0)) f1 ++ fOptBind optS (f2 (BSSplit208.mk 1 1 0 0)) f2 := by
    intro optS; cases optS <;> rfl
  exact h (bsMkSplitPowCapOpt bsP2_112 256)

private theorem match_snd_eq0 {α β γ : Type} (p : α × β) (g : β → γ) :
    (match p with | (_, y) => g y) = g p.2 := by
  rcases p with ⟨_, _⟩; rfl

def bsBCxT2DSubFast10 (isCL : Bool) (seSub sbpC2aUvs : List (List Int × List Int))
    (pUBp : List BSPacked1D) : List (List (List BSInt) × Nat) :=
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsWithSplit112 fun s112 =>
  let vBp104 := bsExtractV88 104 sbpC2aUvs
  bsWithSpine (bsPrepack44List false (bsExtractU44_72 seSub)) fun pUE =>
  bsWithSpine (bsPrepackVecListFast vBp104 []) fun pvBp104 =>
  bsWithSpine (bsZipPlain pUBp pvBp104 []) fun zBp =>
  bsMap2D (fun ueK =>
    let w2_2a := bsFoldl1DPready (fun wAcc (ubpL, vbpL104) =>
      let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ueK ubpL)
      bsTubeAddMul88ScalarPre 104 wAcc iv vbpL104) ([], 0) zBp
    bsApplyHalfSum1ShotSafe 480 104 56 80 w2_2a) pUE []

theorem bsBCxT2DSubFast10_eq (isCL : Bool) (seSub sbpC2aUvs : List (List Int × List Int))
    (pUBp : List BSPacked1D)
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 sbpC2aUvs)) pUBp = true) :
    bsBCxT2DSubFast10 isCL seSub sbpC2aUvs pUBp = bsBCxT2DSub isCL seSub sbpC2aUvs := by
  rw [← eq_of_bBSPacked1DListEq hPU]
  delta bsBCxT2DSubFast10 bsBCxT2DSub
  apply congrArg bsWithSplit112; funext s112
  rw [bsBindOpt_eq]
  repeat rw [bsWithSpine_eq]
  apply congrArg (fun f => bsMap2D f (bsPrepack44List false (bsExtractU44_72 seSub)) [])
  funext ueK
  exact bsApplyHalfSum1ShotSafe_eq 480 104 56 80 _

def bsC2T2DSubFast10 (isCL : Bool) (sbpSub sepC2aUvs : List (List Int × List Int))
    (pUEp : List BSPacked1D) : List (List (List BSInt) × Nat) :=
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsWithSplit112 fun s112 =>
  let vEp104 := bsExtractV88 104 sepC2aUvs
  bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
  bsWithSpine (bsPrepackVecListFast vEp104 []) fun pvEp104 =>
  bsWithSpine (bsZipPlain pUEp pvEp104 []) fun zEp =>
  let w2Sub := bsMap1D (fun ubpK =>
    bsFoldl1DPready (fun wAcc (uepL, vepL104) =>
      let iv := bsPolyIntEndTube intCmNum 125 (bsTubeMul44To88Pre s112 72 ubpK uepL)
      bsTubeAddMul88ScalarPre 104 wAcc iv vepL104) ([], 0) zEp) pUBp []
  fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) [] fun ttA =>
  bsMap2D (fun w2 =>
    match bsApplyHalfSum1ShotSafe 480 104 56 80 w2 with
    | (mHs, eHs) =>
        let mHsT := bsMat2DTranspose 56 80 mHs
        match bsMulMatColsByLin2Fast 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
        | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []

theorem bsC2T2DSubFast10_eq (isCL : Bool) (sbpSub sepC2aUvs : List (List Int × List Int))
    (pUEp : List BSPacked1D)
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 sepC2aUvs)) pUEp = true) :
    bsC2T2DSubFast10 isCL sbpSub sepC2aUvs pUEp = bsC2T2DSubFast isCL sbpSub sepC2aUvs := by
  rw [← eq_of_bBSPacked1DListEq hPU]
  delta bsC2T2DSubFast10 bsC2T2DSubFast
  apply congrArg bsWithSplit112; funext s112
  rw [bsBindOpt_eq]
  repeat rw [bsWithSpine_eq]
  apply congrArg (fOptBind (bsForceTube1DOpt (bsMkLinT 132 125)) [])
  funext ttA
  apply congrArg (fun f => bsMap2D f _ [])
  funext w2
  rw [bsApplyHalfSum1ShotSafe_eq 480 104 56 80 w2]
  have hPair : ∀ (p : List (List BSInt) × Nat),
      (match p with
       | (mHs, eHs) =>
           let mHsT := bsMat2DTranspose 56 80 mHs
           match bsMulMatColsByLin2Fast 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
           | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) =
      (match p with
       | (mHs, eHs) =>
           let mHsT := bsMat2DTranspose 56 80 mHs
           match bsMulMatColsByLinNFast 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
           | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) := by
    intro p; rcases p with ⟨mHs, eHs⟩
    dsimp only
    rw [bsMulMatColsByLin2Fast_eq, bsMulMatColsByLinNFast_eq]
  exact hPair _

def bsE1L2GT2DSubFast10 (isCL : Bool) (sbpSub : List (List Int × List Int))
    (pUEp : List BSPacked1D) (vEp56 : List (List BSInt × Nat)) :
    List (List (List BSInt) × Nat) × List (List BSInt × Nat) :=
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  fOptBind (bsForceTube1DOpt (bsMkLinT (if isCL then 96 else 48) 125)) ([], []) fun trCm =>
  bsWithSplit112 fun s112 =>
  fOptBind (bsForceTube1DOpt trCm) ([], []) fun trCmF =>
  bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
  bsWithSpine (bsPrepackVecListFast vEp56 []) fun pvEpA =>
  bsWithSpine (bsZipPlain pUEp (bsZipPlain vEp56 pvEpA []) []) fun zEp =>
    bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp pUBp [] []

theorem bsE1L2GT2DSubFast10_eq (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (pUEp : List BSPacked1D) (vEp56 : List (List BSInt × Nat))
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 sepC2aUvs)) pUEp = true)
    (hV  : bBSTube1DListEq
             (bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
              (bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] []).2) vEp56 = true) :
    bsE1L2GT2DSubFast10 isCL (bsSlice off len sbpC2aUvs) pUEp vEp56 =
      bsE1L2GT2DSub isCL off len sbpC2aUvs sepC2aUvs := by
  have hPU' := eq_of_bBSPacked1DListEq hPU
  have hV' := eq_of_bBSTube1DListEq hV
  rw [bsBindOpt_eq] at hV'
  delta bsE1L2GT2DSubFast10 bsE1L2GT2DSub
  rw [bsBindOpt_eq]
  apply congrArg (fOptBind (bsForceTube1DOpt (bsMkLinT (if isCL then 96 else 48) 125)) ([], []))
  funext trCm
  generalize hSp : bsSplitU72VA (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) 56 (bsUvs44ToT88 sepC2aUvs) [] [] = spPair
  rw [hSp] at hV'
  rcases spPair with ⟨uDummy, vGot⟩
  dsimp only at hV'
  subst hV'
  delta bsL2D1OuterLoop5644
  apply congrArg bsWithSplit112; funext s112
  apply congrArg (fOptBind (bsForceTube1DOpt trCm) ([], [])); funext trCmF
  repeat rw [bsWithSpine_eq]
  rw [hPU', bsL2D1OuterLoop56Pre44Fast_eq]

private def bsL2D1StepPairFast (s112 : BSSplit208) (intCmNum : BSInt)
    (trCmF : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (ubpK : BSPacked1D) : (List (List BSInt) × Nat) × (List BSInt × Nat) :=
  let inner := @List.rec (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D))
    (fun _ => List ((List BSInt × Nat) × (List BSInt × Nat)) → (List BSInt × Nat) →
              List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat))
    (fun pairsAcc gIIAcc => (pairsAcc, gIIAcc))
    (fun (uepL, (vepLA, pvEpLA)) _ ihIn pairsAcc gIIAcc =>
      let prod := bsTubeMul44To88Pre s112 72 ubpK uepL
      let pr0  := bsPolyIntTube intCmNum 125 prod
      let pr1  := bsPolyIntTube intCmNum 125 (bsTubeMul88Lin2 72 trCmF prod)
      let pr0End := bsTubeEvalAtEnd pr0
      let pr1End := bsTubeEvalAtEnd pr1
      let myI  := bsTubeAdd pr1 (bsTubeMul88Lin2 56 trCmF (bsTubeSub pr0End pr0))
      match bsPushPair1D vepLA myI pairsAcc,
            bsForceTube1DOpt (bsTubeAddMul88ScalarPre 56 gIIAcc pr1End pvEpLA) with
      | [], some gII1 => ihIn [] gII1
      | pH :: pT, some gII1 => ihIn (pH :: pT) gII1
      | _, none => ([], ([], 0)))
    zEp [] ([], 0)
  ((bsNormMat (bsOuterSum2D 56 56 inner.1).1, (bsOuterSum2D 56 56 inner.1).2),
   (bsNormList inner.2.1, inner.2.2))

private theorem bsL2D1OuterLoop56Pre44Fast_cons (s112 : BSSplit208) (intCmNum : BSInt)
    (trCmF : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (ubpK : BSPacked1D) (tl : List BSPacked1D)
    (acc1 : List (List (List BSInt) × Nat)) (acc2 : List (List BSInt × Nat)) :
    bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp (ubpK :: tl) acc1 acc2 =
      bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp tl
        ((bsL2D1StepPairFast s112 intCmNum trCmF zEp ubpK).1 :: acc1)
        ((bsL2D1StepPairFast s112 intCmNum trCmF zEp ubpK).2 :: acc2) := by
  have hGen : ∀ (p : List ((List BSInt × Nat) × (List BSInt × Nat)) × (List BSInt × Nat)),
      (match p with
       | (pairsL2, gIIOut) =>
           match bsForceTube2DOpt (bsOuterSum2D 56 56 pairsL2), bsForceTube1DOpt gIIOut with
           | some gT2d, some gIIF =>
               bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp tl
                 (bsConsStrict gT2d acc1) (bsConsStrict gIIF acc2)
           | _, _ => ([], [])) =
      bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp tl
        ((bsNormMat (bsOuterSum2D 56 56 p.1).1, (bsOuterSum2D 56 56 p.1).2) :: acc1)
        ((bsNormList p.2.1, p.2.2) :: acc2) := by
    intro p; rcases p with ⟨pairsL2, gIIOut⟩
    dsimp only
    rw [bsForceTube2DOpt_eq', bsForceTube1DOpt_eq']
    dsimp only
    rw [bsConsStrict_eq', bsConsStrict_eq']
  exact hGen _

private theorem bsL2D1OuterLoop56Pre44Fast_eq_map (s112 : BSSplit208) (intCmNum : BSInt)
    (trCmF : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (pUBp : List BSPacked1D) (acc1 : List (List (List BSInt) × Nat)) (acc2 : List (List BSInt × Nat)) :
    bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp pUBp acc1 acc2 =
      (acc1.reverse ++ pUBp.map (fun u => (bsL2D1StepPairFast s112 intCmNum trCmF zEp u).1),
       acc2.reverse ++ pUBp.map (fun u => (bsL2D1StepPairFast s112 intCmNum trCmF zEp u).2)) := by
  induction pUBp generalizing acc1 acc2 with
  | nil =>
      change (bsRevPlain acc1 [], bsRevPlain acc2 []) = _
      rw [bsRevPlain_eq', bsRevPlain_eq']
      simp
  | cons ubpK tl ih =>
      rw [bsL2D1OuterLoop56Pre44Fast_cons, ih]
      simp [List.reverse_cons, List.append_assoc]

private theorem bsL2D1OuterLoop56Pre44Fast_append (s112 : BSSplit208) (intCmNum : BSInt)
    (trCmF : List BSInt × Nat)
    (zEp : List (BSPacked1D × ((List BSInt × Nat) × BSScalarVec1D)))
    (p1 p2 : List BSPacked1D) :
    bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp (p1 ++ p2) [] [] =
      ((bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp p1 [] []).1 ++
         (bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp p2 [] []).1,
       (bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp p1 [] []).2 ++
         (bsL2D1OuterLoop56Pre44Fast s112 intCmNum trCmF zEp p2 [] []).2) := by
  rw [bsL2D1OuterLoop56Pre44Fast_eq_map _ _ _ _ (p1 ++ p2) [] [],
      bsL2D1OuterLoop56Pre44Fast_eq_map _ _ _ _ p1 [] [],
      bsL2D1OuterLoop56Pre44Fast_eq_map _ _ _ _ p2 [] []]
  simp

theorem bsE1L2GT2DSubFast10_append (isCL : Bool) (s1 s2 : List (List Int × List Int))
    (pUEp : List BSPacked1D) (vEp56 : List (List BSInt × Nat)) :
    bsE1L2GT2DSubFast10 isCL (s1 ++ s2) pUEp vEp56 =
      ((bsE1L2GT2DSubFast10 isCL s1 pUEp vEp56).1 ++ (bsE1L2GT2DSubFast10 isCL s2 pUEp vEp56).1,
       (bsE1L2GT2DSubFast10 isCL s1 pUEp vEp56).2 ++ (bsE1L2GT2DSubFast10 isCL s2 pUEp vEp56).2) := by
  have hPairOpt : ∀ {α : Type} (o : Option α)
      (f12 f1 f2 : α → List (List (List BSInt) × Nat) × List (List BSInt × Nat)),
      (∀ a, f12 a = ((f1 a).1 ++ (f2 a).1, (f1 a).2 ++ (f2 a).2)) →
      fOptBind o ([], []) f12 =
        ((fOptBind o ([], []) f1).1 ++ (fOptBind o ([], []) f2).1,
         (fOptBind o ([], []) f1).2 ++ (fOptBind o ([], []) f2).2) := by
    intro α o f12 f1 f2 hf; cases o with | none => rfl | some a => exact hf a
  have hPairSp : ∀ (f12 f1 f2 : BSSplit208 → List (List (List BSInt) × Nat) × List (List BSInt × Nat)),
      (∀ s, f12 s = ((f1 s).1 ++ (f2 s).1, (f1 s).2 ++ (f2 s).2)) →
      bsWithSplit112 f12 =
        ((bsWithSplit112 f1).1 ++ (bsWithSplit112 f2).1,
         (bsWithSplit112 f1).2 ++ (bsWithSplit112 f2).2) := by
    intro f12 f1 f2 hf
    have h : ∀ (optS : Option BSSplit208),
        fOptBind optS (f12 (BSSplit208.mk 1 1 0 0)) f12 =
          ((fOptBind optS (f1 (BSSplit208.mk 1 1 0 0)) f1).1 ++ (fOptBind optS (f2 (BSSplit208.mk 1 1 0 0)) f2).1,
           (fOptBind optS (f1 (BSSplit208.mk 1 1 0 0)) f1).2 ++ (fOptBind optS (f2 (BSSplit208.mk 1 1 0 0)) f2).2) := by
      intro optS; cases optS with | none => exact hf _ | some s => exact hf s
    exact h (bsMkSplitPowCapOpt bsP2_112 256)
  delta bsE1L2GT2DSubFast10
  refine hPairOpt _ _ _ _ fun trCm => ?_
  refine hPairSp _ _ _ fun s112 => ?_
  refine hPairOpt _ _ _ _ fun trCmF => ?_
  repeat rw [bsWithSpine_eq]
  rw [bsExtractU44_72_append', bsPrepack44List_append', bsL2D1OuterLoop56Pre44Fast_append]

def bsE1L3T2DSubFast10 (isCL : Bool) (sbpSub : List (List Int × List Int))
    (pUE : List BSPacked1D) (vE56 : List (List BSInt × Nat)) :
    List (List (List BSInt) × Nat) :=
  let intCmNum : BSInt := if isCL then .pos 48 else .pos 24
  bsWithSplit112 fun s112 =>
  bsWithSpine (bsPrepack44List false (bsExtractU44_72 sbpSub)) fun pUBp =>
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

theorem bsE1L3T2DSubFast10_eq (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (pUE : List BSPacked1D) (vE56 : List (List BSInt × Nat))
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 seC2aUvs)) pUE = true)
    (hV  : bBSTube1DListEq
             (bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
              (bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] []).2) vE56 = true) :
    bsE1L3T2DSubFast10 isCL (bsSlice off len sbpC2aUvs) pUE vE56 =
      bsE1L3T2DSub isCL off len sbpC2aUvs seC2aUvs := by
  have hPU' := eq_of_bBSPacked1DListEq hPU
  have hV' := eq_of_bBSTube1DListEq hV
  rw [bsBindOpt_eq] at hV'
  delta bsE1L3T2DSubFast10 bsE1L3T2DSub
  apply congrArg bsWithSplit112; funext s112
  rw [bsBindOpt_eq]
  generalize hSp : bsSplitU72VA (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) 56 (bsUvs44ToT88 seC2aUvs) [] [] = spPair
  rw [hSp] at hV'
  rcases spPair with ⟨uDummy, vGot⟩
  dsimp only at hV' ⊢
  subst hV'
  repeat rw [bsWithSpine_eq]
  rw [hPU']

theorem bsE1L3T2DSubFast10_append (isCL : Bool) (s1 s2 : List (List Int × List Int))
    (pUE : List BSPacked1D) (vE56 : List (List BSInt × Nat)) :
    bsE1L3T2DSubFast10 isCL (s1 ++ s2) pUE vE56 =
      bsE1L3T2DSubFast10 isCL s1 pUE vE56 ++ bsE1L3T2DSubFast10 isCL s2 pUE vE56 := by
  delta bsE1L3T2DSubFast10
  rw [← bsWithSplit112_append']
  apply congrArg bsWithSplit112; funext s112
  repeat rw [bsWithSpine_eq]
  rw [bsExtractU44_72_append', bsPrepack44List_append', bsMap2D_append']

theorem cert_fStageBCxChunk_v10 (isCL : Bool) (off : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (pUBp : List BSPacked1D)
    (r0 r1 r2 r3 : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 sbpC2aUvs)) pUBp = true)
    (hne : (bsSlice off 4 seC2aUvs).isEmpty = false)
    (hp0 : bBSTube2DListEq (bsBCxT2DSubFast10 isCL (bsSlice off 1 seC2aUvs) sbpC2aUvs pUBp) (bsT2DListOfInt r0) = true)
    (hp1 : bBSTube2DListEq (bsBCxT2DSubFast10 isCL (bsSlice (off + 1) 1 seC2aUvs) sbpC2aUvs pUBp) (bsT2DListOfInt r1) = true)
    (hp2 : bBSTube2DListEq (bsBCxT2DSubFast10 isCL (bsSlice (off + 2) 1 seC2aUvs) sbpC2aUvs pUBp) (bsT2DListOfInt r2) = true)
    (hp3 : bBSTube2DListEq (bsBCxT2DSubFast10 isCL (bsSlice ((off + 2) + 1) 1 seC2aUvs) sbpC2aUvs pUBp) (bsT2DListOfInt r3) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off 4 seC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 80 8 0  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 80 8 8  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 80 8 16 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 80 8 24 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 80 8 32 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 80 8 40 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 80 8 48 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 80 8 56 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d7 = true)
    (hs8 : bsCheckSliceFast 56 80 8 64 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d8 = true)
    (hs9 : bsCheckSliceFast 56 80 8 72 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d9 = true)
    (hj  : bsCheckConv80JoinFast pms ((r0 ++ r1) ++ (r2 ++ r3)) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) = true) :
    bTube2DEq (fStageBCxChunk isCL off 4 sbpC2aUvs seC2aUvs) exp = true := by
  rw [bsBCxT2DSubFast10_eq _ _ _ _ hPU] at hp0 hp1 hp2 hp3
  exact cert_fStageBCxChunk_fast10 isCL off sbpC2aUvs seC2aUvs r0 r1 r2 r3 pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hne hp0 hp1 hp2 hp3 hpm
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hj

theorem cert_fStageC2Chunk_v10 (isCL : Bool) (off : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (pUEp : List BSPacked1D)
    (r0 r1 r2 r3 : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Nat)
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 sepC2aUvs)) pUEp = true)
    (hne : (bsSlice off 4 sbpC2aUvs).isEmpty = false)
    (hp0 : bBSTube2DListEq (bsC2T2DSubFast10 isCL (bsSlice off 1 sbpC2aUvs) sepC2aUvs pUEp) (bsT2DListOfInt r0) = true)
    (hp1 : bBSTube2DListEq (bsC2T2DSubFast10 isCL (bsSlice (off + 1) 1 sbpC2aUvs) sepC2aUvs pUEp) (bsT2DListOfInt r1) = true)
    (hp2 : bBSTube2DListEq (bsC2T2DSubFast10 isCL (bsSlice (off + 2) 1 sbpC2aUvs) sepC2aUvs pUEp) (bsT2DListOfInt r2) = true)
    (hp3 : bBSTube2DListEq (bsC2T2DSubFast10 isCL (bsSlice ((off + 2) + 1) 1 sbpC2aUvs) sepC2aUvs pUEp) (bsT2DListOfInt r3) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsNeg litMctx56 off 4 sbpC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 80 8 0  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 80 8 8  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 80 8 16 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 80 8 24 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 80 8 32 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 80 8 40 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 80 8 48 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 80 8 56 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d7 = true)
    (hs8 : bsCheckSliceFast 56 80 8 64 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d8 = true)
    (hs9 : bsCheckSliceFast 56 80 8 72 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d9 = true)
    (hj  : bsCheckConv80JoinFast pms ((r0 ++ r1) ++ (r2 ++ r3)) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) = true) :
    bTube2DEq (fStageC2Chunk isCL off 4 sbpC2aUvs sepC2aUvs) exp = true := by
  rw [bsC2T2DSubFast10_eq _ _ _ _ hPU] at hp0 hp1 hp2 hp3
  exact cert_fStageC2Chunk_fast10 isCL off sbpC2aUvs sepC2aUvs r0 r1 r2 r3 pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 hne hp0 hp1 hp2 hp3 hpm
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hs9 hj

theorem cert_fStageE1L2GChunk_v10 (isCL : Bool) (off : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (pUEp : List BSPacked1D) (vEp56 : List (List BSInt × Nat))
    (r0 r1 r2 r3 : List (List (List Int) × Nat))
    (g0 g1 g2 g3 : List (List Int × Nat)) (pms : List BSMonomPM)
    (exp : (List (List Int) × Nat) × (List Int × Nat))
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 sepC2aUvs)) pUEp = true)
    (hV  : bBSTube1DListEq
             (bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
              (bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 sepC2aUvs) [] []).2) vEp56 = true)
    (hne : (bsSlice off 4 sbpC2aUvs).isEmpty = false)
    (hp0 : bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 isCL (bsSlice off 1 sbpC2aUvs) pUEp vEp56)
             (bsT2DListOfInt r0, bsT1DListOfInt g0) = true)
    (hp1 : bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 isCL (bsSlice (off + 1) 1 sbpC2aUvs) pUEp vEp56)
             (bsT2DListOfInt r1, bsT1DListOfInt g1) = true)
    (hp2 : bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 isCL (bsSlice (off + 2) 1 sbpC2aUvs) pUEp vEp56)
             (bsT2DListOfInt r2, bsT1DListOfInt g2) = true)
    (hp3 : bBSTube2D1DListsEq (bsE1L2GT2DSubFast10 isCL (bsSlice ((off + 2) + 1) 1 sbpC2aUvs) pUEp vEp56)
             (bsT2DListOfInt r3, bsT1DListOfInt g3) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off 4 sbpC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 56 7 0  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 56 7 7  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 56 7 14 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 56 7 21 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 56 7 28 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 56 7 35 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 56 7 42 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 56 7 49 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1.1 d7 = true)
    (hj  : bsCheckE1L2GJoinFast pms ((r0 ++ r1) ++ (r2 ++ r3)) ((g0 ++ g1) ++ (g2 ++ g3)) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true) :
    bTube2D1DEq (fStageE1L2GChunk isCL off 4 sbpC2aUvs sepC2aUvs) exp = true := by
  have hpAll : bBSTube2D1DListsEq (bsE1L2GT2DSub isCL off 4 sbpC2aUvs sepC2aUvs)
      (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3)), bsT1DListOfInt ((g0 ++ g1) ++ (g2 ++ g3))) = true := by
    have hFst : ∀ {α β : Type} (x : α) (y : β), (x, y).1 = x := fun _ _ => rfl
    have hSnd : ∀ {α β : Type} (x : α) (y : β), (x, y).2 = y := fun _ _ => rfl
    rw [← bsE1L2GT2DSubFast10_eq isCL off 4 sbpC2aUvs sepC2aUvs pUEp vEp56 hPU hV,
        bsSlice_four_1',
        bsE1L2GT2DSubFast10_append, bsE1L2GT2DSubFast10_append, bsE1L2GT2DSubFast10_append,
        eq_of_bBSTube2D1DListsEq hp0, eq_of_bBSTube2D1DListsEq hp1,
        eq_of_bBSTube2D1DListsEq hp2, eq_of_bBSTube2D1DListsEq hp3]
    repeat (first | rw [hFst] | rw [hSnd])
    rw [← bsT2DListOfInt_append, ← bsT2DListOfInt_append, ← bsT2DListOfInt_append,
        ← bsT1DListOfInt_append', ← bsT1DListOfInt_append', ← bsT1DListOfInt_append']
    exact bBSTube2D1DListsEq_self' _
  exact cert_fStageE1L2GChunk_fast8 isCL off 4 sbpC2aUvs sepC2aUvs
    ((r0 ++ r1) ++ (r2 ++ r3)) ((g0 ++ g1) ++ (g2 ++ g3)) pms exp
    d0 d1 d2 d3 d4 d5 d6 d7 hne hpAll hpm hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hj

theorem cert_fStageE1L3Chunk_v10 (isCL : Bool) (off : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (pUE : List BSPacked1D) (vE56 : List (List BSInt × Nat))
    (r0 r1 r2 r3 : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (hPU : bBSPacked1DListEq (bsPrepack44List true (bsExtractU44_72 seC2aUvs)) pUE = true)
    (hV  : bBSTube1DListEq
             (bsBindOpt (bsMkAffFastCtxOpt 576 141 (.neg 1) (.pos 1) 2) fun aff2aToA =>
              (bsSplitU72VA aff2aToA 56 (bsUvs44ToT88 seC2aUvs) [] []).2) vE56 = true)
    (hne : (bsSlice off 4 sbpC2aUvs).isEmpty = false)
    (hp0 : bBSTube2DListEq (bsE1L3T2DSubFast10 isCL (bsSlice off 1 sbpC2aUvs) pUE vE56) (bsT2DListOfInt r0) = true)
    (hp1 : bBSTube2DListEq (bsE1L3T2DSubFast10 isCL (bsSlice (off + 1) 1 sbpC2aUvs) pUE vE56) (bsT2DListOfInt r1) = true)
    (hp2 : bBSTube2DListEq (bsE1L3T2DSubFast10 isCL (bsSlice (off + 2) 1 sbpC2aUvs) pUE vE56) (bsT2DListOfInt r2) = true)
    (hp3 : bBSTube2DListEq (bsE1L3T2DSubFast10 isCL (bsSlice ((off + 2) + 1) 1 sbpC2aUvs) pUE vE56) (bsT2DListOfInt r3) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off 4 sbpC2aUvs) pms = true)
    (hs0 : bsCheckSliceFast 56 56 7 0  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d0 = true)
    (hs1 : bsCheckSliceFast 56 56 7 7  pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d1 = true)
    (hs2 : bsCheckSliceFast 56 56 7 14 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d2 = true)
    (hs3 : bsCheckSliceFast 56 56 7 21 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d3 = true)
    (hs4 : bsCheckSliceFast 56 56 7 28 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d4 = true)
    (hs5 : bsCheckSliceFast 56 56 7 35 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d5 = true)
    (hs6 : bsCheckSliceFast 56 56 7 42 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d6 = true)
    (hs7 : bsCheckSliceFast 56 56 7 49 pms ((r0 ++ r1) ++ (r2 ++ r3)) exp.1 d7 = true)
    (hj  : bsCheckConv56JoinFast pms ((r0 ++ r1) ++ (r2 ++ r3)) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true) :
    bTube2DEq (fStageE1L3Chunk isCL off 4 sbpC2aUvs seC2aUvs) exp = true := by
  have hpAll : bBSTube2DListEq (bsE1L3T2DSub isCL off 4 sbpC2aUvs seC2aUvs)
      (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) = true := by
    rw [← bsE1L3T2DSubFast10_eq isCL off 4 sbpC2aUvs seC2aUvs pUE vE56 hPU hV,
        bsSlice_four_1',
        bsE1L3T2DSubFast10_append, bsE1L3T2DSubFast10_append, bsE1L3T2DSubFast10_append,
        eq_of_bBSTube2DListEq hp0, eq_of_bBSTube2DListEq hp1,
        eq_of_bBSTube2DListEq hp2, eq_of_bBSTube2DListEq hp3,
        ← bsT2DListOfInt_append, ← bsT2DListOfInt_append, ← bsT2DListOfInt_append]
    exact bBSTube2DListEq_self' _
  exact cert_fStageE1L3Chunk_fast8 isCL off 4 sbpC2aUvs seC2aUvs
    ((r0 ++ r1) ++ (r2 ++ r3)) pms exp d0 d1 d2 d3 d4 d5 d6 d7
    hne hpAll hpm hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7 hj

end

end TruthMines.UnconditionalPrimeGaps
