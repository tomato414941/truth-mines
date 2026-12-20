import TruthMines.UnconditionalPrimeGaps.BitK2Mctx56

set_option autoImplicit false
set_option maxHeartbeats 0

namespace TruthMines.UnconditionalPrimeGaps

noncomputable section

/-! ## Ultra-Low-RSS (`< 2.5 GiB`) 8-Col / 7-Col Slice & 1-Item Fast `C2`/`BCx` Certifiers

Eliminates redundant `bsMkSplitPowCapOpt bsP2_208 256` evaluations inside `bsMulMatColsByLinN`
when multiplying by `ttA` (length 2), splits `BCx`/`C2` item preparation to 1 item per theorem,
and splits `80`-col / `56`-col convolutions into `10 × 8` and `8 × 7` slices without modifying
`BitK2SurrogateFast.lean`, `BitK2LoopSplit.lean`, or `BitK2Mctx56.lean`. -/

def bsChebMulFastSmall (as bs : List BSInt) : List BSInt :=
  match as with
  | [a0, a1] => bsChebMulWithSplit (BSSplit208.mk 1 1 0 0) [a0, a1] bs
  | _ => bsChebMul as bs

theorem bsChebMulFastSmall_eq (as bs : List BSInt) :
    bsChebMulFastSmall as bs = bsChebMul as bs := by
  cases as with
  | nil => rfl
  | cons a0 tl =>
      cases tl with
      | nil => rfl
      | cons a1 tl2 =>
          cases tl2 with
          | cons _ _ => rfl
          | nil =>
              have h1 : ∀ s : BSSplit208,
                  bsChebMulWithSplit (BSSplit208.mk 1 1 0 0) [a0, a1] bs =
                    bsChebMulWithSplit s [a0, a1] bs := by
                intro s
                cases bs with
                | nil => rfl
                | cons b0 btl => cases btl <;> rfl
              have h2 : ∀ opt : Option BSSplit208,
                  bsChebMulWithSplit (BSSplit208.mk 1 1 0 0) [a0, a1] bs =
                    fOptBind opt (bsChebMulWithSplit (BSSplit208.mk 1 1 0 0) [a0, a1] bs)
                      (fun s => bsChebMulWithSplit s [a0, a1] bs) := by
                intro opt
                cases opt with
                | none => rfl
                | some s => exact h1 s
              exact h2 (bsMkSplitPowCapOpt bsP2_208 256)

def bsTubeMul88FastSmall (nKeep : Nat) (t1 t2 : List BSInt × Nat) : List BSInt × Nat :=
  match t1, t2 with
  | (c1, e1), (c2, e2) =>
      let c12 := bsChebMulFastSmall c1 c2
      let l1_1 := bsL1 c1
      let l1_2 := bsL1 c2
      let e177 := Nat.mul 2 (Nat.add (Nat.mul e1 (Nat.add l1_2 e2)) (Nat.mul l1_1 e2))
      match bsTakeDivTailL1 nKeep c12 [] 0 with
      | (cLo, remL1) =>
          fOptBind (bsForceTube1DOpt (cLo, bsCeilDiv (Nat.add e177 remL1) bsP2_89)) ([], 0) fun r => r

theorem bsTubeMul88FastSmall_eq (nKeep : Nat) (t1 t2 : List BSInt × Nat) :
    bsTubeMul88FastSmall nKeep t1 t2 = bsTubeMul88 nKeep t1 t2 := by
  rcases t1 with ⟨c1, e1⟩; rcases t2 with ⟨c2, e2⟩
  dsimp only [bsTubeMul88FastSmall, bsTubeMul88]
  rw [bsChebMulFastSmall_eq]

def bsMulMatColsByLinNFast (nKeep : Nat) (ttA : List BSInt × Nat)
    (cols0 accCols0 : List (List BSInt)) (eAcc0 : Nat) : List (List BSInt) × Nat :=
  @List.rec (List BSInt) (fun _ => List (List BSInt) → Nat → List (List BSInt) × Nat)
    (fun accCols eAcc => (bsRevPlain accCols [], eAcc))
    (fun col _ ih accCols eAcc =>
      match Nat.beq (bsL1 col) 0 with
      | true => ih (bsMkZeroRow nKeep [] :: accCols) eAcc
      | false =>
          match bsTubeMul88FastSmall nKeep ttA (col, 0) with
          | (tc, etc) =>
              let tc' := bsNormList (bsPadTake nKeep tc)
              match bsForceNatOpt (Nat.add eAcc etc) with
              | some eAcc' => ih (tc' :: accCols) eAcc'
              | none => ([], 0))
    cols0 accCols0 eAcc0

theorem bsMulMatColsByLinNFast_eq (nKeep : Nat) (ttA : List BSInt × Nat)
    (cols accCols : List (List BSInt)) (eAcc : Nat) :
    bsMulMatColsByLinNFast nKeep ttA cols accCols eAcc =
      bsMulMatColsByLinN nKeep ttA cols accCols eAcc := by
  induction cols generalizing accCols eAcc with
  | nil => rfl
  | cons col tl ih =>
      dsimp only [bsMulMatColsByLinNFast, bsMulMatColsByLinN]
      cases Nat.beq (bsL1 col) 0
      · dsimp only
        rw [bsTubeMul88FastSmall_eq]
        rcases bsTubeMul88 nKeep ttA (col, 0) with ⟨tc, etc⟩
        dsimp only
        cases bsForceNatOpt (Nat.add eAcc etc)
        · rfl
        · exact ih _ _
      · exact ih _ _

def bsC2T2DSubFast (isCL : Bool) (sbpSub sepC2aUvs : List (List Int × List Int)) :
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
        match bsMulMatColsByLinNFast 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
        | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []

theorem bsC2T2DSubFast_eq (isCL : Bool) (sbpSub sepC2aUvs : List (List Int × List Int)) :
    bsC2T2DSubFast isCL sbpSub sepC2aUvs = bsC2T2DSub isCL sbpSub sepC2aUvs := by
  have hfn : ∀ (hsCtx104 : Option BSHalfSumCtx) (ttA : List BSInt × Nat),
      (fun w2 =>
        match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
        | (mHs, eHs) =>
            let mHsT := bsMat2DTranspose 56 80 mHs
            match bsMulMatColsByLinNFast 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
            | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) =
      (fun w2 =>
        match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
        | (mHs, eHs) =>
            let mHsT := bsMat2DTranspose 56 80 mHs
            match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
            | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) := by
    intro hsCtx104 ttA; funext w2
    rcases bsApplyHalfSumFast hsCtx104 104 56 80 w2 with ⟨mHs, eHs⟩
    dsimp only
    rw [bsMulMatColsByLinNFast_eq]
  have hGen : ∀ (optH : Option BSHalfSumCtx) (optT : Option (List BSInt × Nat)),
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
       fOptBind optT [] fun ttA =>
       bsMap2D (fun w2 =>
         match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
         | (mHs, eHs) =>
             let mHsT := bsMat2DTranspose 56 80 mHs
             match bsMulMatColsByLinNFast 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
             | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []) =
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
       fOptBind optT [] fun ttA =>
       bsMap2D (fun w2 =>
         match bsApplyHalfSumFast hsCtx104 104 56 80 w2 with
         | (mHs, eHs) =>
             let mHsT := bsMat2DTranspose 56 80 mHs
             match bsMulMatColsByLinN 56 ttA mHsT [] (bsCeilDiv (Nat.mul 132 eHs) 125) with
             | (mcT, eCm) => (bsMat2DTranspose 80 56 mcT, eCm)) w2Sub []) := by
    intro optH optT
    dsimp (config := { iota := false }) only
    apply congrArg bsWithSplit112; funext s112
    apply congrArg (bsBindOpt optH); funext hsCtx104
    apply congrArg (bsWithSpine _); funext pUBp
    apply congrArg (bsWithSpine _); funext pUEp
    apply congrArg (bsWithSpine _); funext pvEp104
    apply congrArg (bsWithSpine _); funext zEp
    apply congrArg (fOptBind optT []); funext ttA
    rw [hfn hsCtx104 ttA]
  exact hGen (bsMkHalfSumCtxOpt 480 104) (bsForceTube1DOpt (bsMkLinT 132 125))

/-! ### Reflexivity, Slice-Splitting & `10 × 8` / `8 × 7` Certifiers -/

private theorem bBSIntEq_self (x : BSInt) : bBSIntEq x x = true := by
  cases x <;> simp [bBSIntEq]

private theorem bBSListEq_self (xs : List BSInt) : bBSListEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bBSIntEq x x && bBSListEq tl tl) = true
      rw [bBSIntEq_self, ih]; rfl

private theorem bBSMatEq_self (M : List (List BSInt)) : bBSMatEq M M = true := by
  induction M with
  | nil => rfl
  | cons r tl ih =>
      change (bBSListEq r r && bBSMatEq tl tl) = true
      rw [bBSListEq_self, ih]; rfl

private theorem bBSTube2DEq_self (t : List (List BSInt) × Nat) : bBSTube2DEq t t = true := by
  rcases t with ⟨M, e⟩
  simp [bBSTube2DEq, bBSMatEq_self]

private theorem bBSTube2DListEq_self (xs : List (List (List BSInt) × Nat)) :
    bBSTube2DListEq xs xs = true := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
      change (bBSTube2DEq x x && bBSTube2DListEq tl tl) = true
      rw [bBSTube2DEq_self, ih]; rfl

private theorem bsDropCols_add' (a b : Nat) (items : List (BSMonomPM × List (List BSInt))) :
    bsDropCols (a + b) items = bsDropCols a (bsDropCols b items) := by
  induction b generalizing items with
  | zero => rfl
  | succ b ih =>
      change bsDropCols (a + b) (bsPeelMonomCols items [] []).2 =
        bsDropCols a (bsDropCols b (bsPeelMonomCols items [] []).2)
      exact ih _

private theorem bsListDrop_eq_drop' {α : Type} (n : Nat) (xs : List α) :
    bsListDrop n xs = xs.drop n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons _ tl => exact ih tl

private theorem bsListTake_eq_take' {α : Type} (n : Nat) (xs : List α) :
    bsListTake n xs = xs.take n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x tl => exact congrArg (x :: ·) (ih tl)

private theorem bsSlice_two {α : Type} (off : Nat) (xs : List α) :
    bsSlice off 2 xs = bsSlice off 1 xs ++ bsSlice (off + 1) 1 xs := by
  simp only [bsSlice, bsListTake_eq_take', bsListDrop_eq_drop']
  have h2 : (2 : Nat) = 1 + 1 := rfl
  rw [h2, List.take_add, List.drop_drop]

def bsCheckConv80Slice8 (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (expDe : Nat) : Bool :=
  match prep with
  | none => false
  | some (ctx, items) =>
      let pmMts := (bsPrepMonomConvCols 56 80 items 0 []).2
      bBSTube2DEq (bsMonomConvColsLoop ctx 80 8 (bsDropCols cOff pmMts) [] 0)
                  (bsExpCols 80 80 cOff 8 expM, expDe)

theorem bsCheckConv80Slice_of_split8
    (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (deA deB : Nat)
    (hA : bsCheckConv80Slice8 prep cOff expM deA = true)
    (hB : bsCheckConv80Slice8 prep (cOff + 8) expM deB = true) :
    bsCheckConv80Slice prep cOff expM (deA + deB) = true := by
  cases prep with
  | none => simp [bsCheckConv80Slice8] at hA
  | some p =>
      rcases p with ⟨ctx, items⟩
      dsimp only [bsCheckConv80Slice8] at hA hB
      dsimp only [bsCheckConv80Slice]
      let pmMts := (bsPrepMonomConvCols 56 80 items 0 []).2
      have hEqA := eq_of_bBSTube2DEq hA
      have hEqB := eq_of_bBSTube2DEq hB
      have h16 : (16 : Nat) = 8 + 8 := rfl
      rw [h16, bsMonomConvColsLoop_add ctx 80 8 8 (bsDropCols cOff pmMts)]
      have hDrop : bsDropCols 8 (bsDropCols cOff pmMts) = bsDropCols (cOff + 8) pmMts := by
        rw [Nat.add_comm cOff 8, bsDropCols_add']
      rw [hDrop, hEqA, hEqB]
      have hExp : bsExpCols 80 80 cOff (8 + 8) expM =
          bsExpCols 80 80 cOff 8 expM ++ bsExpCols 80 80 (cOff + 8) 8 expM := by
        simp only [bsExpCols, bsSlice, bsListTake_eq_take', bsListDrop_eq_drop']
        rw [List.take_add, List.drop_drop]
      rw [hExp]
      exact bBSTube2DEq_self _

def bsCheckConv56Slice7 (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (expDe : Nat) : Bool :=
  match prep with
  | none => false
  | some (ctx, items) =>
      let pmMts := (bsPrepMonomConvCols 56 56 items 0 []).2
      bBSTube2DEq (bsMonomConvColsLoop ctx 56 7 (bsDropCols cOff pmMts) [] 0)
                  (bsExpCols 56 56 cOff 7 expM, expDe)

theorem bsCheckConv56Slice_of_split7
    (prep : Option (BSMonomFastCtx × List (BSMonomPM × (List (List BSInt) × Nat))))
    (cOff : Nat) (expM : List (List Int)) (deA deB : Nat)
    (hA : bsCheckConv56Slice7 prep cOff expM deA = true)
    (hB : bsCheckConv56Slice7 prep (cOff + 7) expM deB = true) :
    bsCheckConv56Slice prep cOff expM (deA + deB) = true := by
  cases prep with
  | none => simp [bsCheckConv56Slice7] at hA
  | some p =>
      rcases p with ⟨ctx, items⟩
      dsimp only [bsCheckConv56Slice7] at hA hB
      dsimp only [bsCheckConv56Slice]
      let pmMts := (bsPrepMonomConvCols 56 56 items 0 []).2
      have hEqA := eq_of_bBSTube2DEq hA
      have hEqB := eq_of_bBSTube2DEq hB
      have h14 : (14 : Nat) = 7 + 7 := rfl
      rw [h14, bsMonomConvColsLoop_add ctx 56 7 7 (bsDropCols cOff pmMts)]
      have hDrop : bsDropCols 7 (bsDropCols cOff pmMts) = bsDropCols (cOff + 7) pmMts := by
        rw [Nat.add_comm cOff 7, bsDropCols_add']
      rw [hDrop, hEqA, hEqB]
      have hExp : bsExpCols 56 56 cOff (7 + 7) expM =
          bsExpCols 56 56 cOff 7 expM ++ bsExpCols 56 56 (cOff + 7) 7 expM := by
        simp only [bsExpCols, bsSlice, bsListTake_eq_take', bsListDrop_eq_drop']
        rw [List.take_add, List.drop_drop]
      rw [hExp]
      exact bBSTube2DEq_self _

theorem cert_fStageBCxChunk_mctx10 (isCL : Bool) (off : Nat)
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
    (hs0 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 0  exp.1 d0 = true)
    (hs1 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 8  exp.1 d1 = true)
    (hs2 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 16 exp.1 d2 = true)
    (hs3 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 24 exp.1 d3 = true)
    (hs4 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 32 exp.1 d4 = true)
    (hs5 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 40 exp.1 d5 = true)
    (hs6 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 48 exp.1 d6 = true)
    (hs7 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 56 exp.1 d7 = true)
    (hs8 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 64 exp.1 d8 = true)
    (hs9 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 72 exp.1 d9 = true)
    (hj  : bsCheckConv80Join   (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) = true) :
    bTube2DEq (fStageBCxChunk isCL off 4 sbpC2aUvs seC2aUvs) exp = true := by
  have hpA : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice off 2 seC2aUvs) sbpC2aUvs)
      (bsT2DListOfInt (r0 ++ r1)) = true := by
    rw [bsSlice_two, bsBCxT2DSub_append, eq_of_bBSTube2DListEq hp0, eq_of_bBSTube2DListEq hp1,
        ← bsT2DListOfInt_append]
    exact bBSTube2DListEq_self _
  have hpB : bBSTube2DListEq (bsBCxT2DSub isCL (bsSlice (off + 2) 2 seC2aUvs) sbpC2aUvs)
      (bsT2DListOfInt (r2 ++ r3)) = true := by
    rw [bsSlice_two, bsBCxT2DSub_append, eq_of_bBSTube2DListEq hp2, eq_of_bBSTube2DListEq hp3,
        ← bsT2DListOfInt_append]
    exact bBSTube2DListEq_self _
  exact cert_fStageBCxChunk_mctx isCL off sbpC2aUvs seC2aUvs (r0 ++ r1) (r2 ++ r3) pms exp
    (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) hne hpA hpB hpm
    (bsCheckConv80Slice_of_split8 _ 0  exp.1 d0 d1 hs0 hs1)
    (bsCheckConv80Slice_of_split8 _ 16 exp.1 d2 d3 hs2 hs3)
    (bsCheckConv80Slice_of_split8 _ 32 exp.1 d4 d5 hs4 hs5)
    (bsCheckConv80Slice_of_split8 _ 48 exp.1 d6 d7 hs6 hs7)
    (bsCheckConv80Slice_of_split8 _ 64 exp.1 d8 d9 hs8 hs9)
    hj

theorem cert_fStageC2Chunk_mctx10 (isCL : Bool) (off : Nat)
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
    (hs0 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 0  exp.1 d0 = true)
    (hs1 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 8  exp.1 d1 = true)
    (hs2 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 16 exp.1 d2 = true)
    (hs3 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 24 exp.1 d3 = true)
    (hs4 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 32 exp.1 d4 = true)
    (hs5 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 40 exp.1 d5 = true)
    (hs6 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 48 exp.1 d6 = true)
    (hs7 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 56 exp.1 d7 = true)
    (hs8 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 64 exp.1 d8 = true)
    (hs9 : bsCheckConv80Slice8 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) 72 exp.1 d9 = true)
    (hj  : bsCheckConv80Join   (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt ((r0 ++ r1) ++ (r2 ++ r3))) [])) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) = true) :
    bTube2DEq (fStageC2Chunk isCL off 4 sbpC2aUvs sepC2aUvs) exp = true := by
  rw [bsC2T2DSubFast_eq] at hp0 hp1 hp2 hp3
  have hpA : bBSTube2DListEq (bsC2T2DSub isCL (bsSlice off 2 sbpC2aUvs) sepC2aUvs)
      (bsT2DListOfInt (r0 ++ r1)) = true := by
    rw [bsSlice_two, bsC2T2DSub_append, eq_of_bBSTube2DListEq hp0, eq_of_bBSTube2DListEq hp1,
        ← bsT2DListOfInt_append]
    exact bBSTube2DListEq_self _
  have hpB : bBSTube2DListEq (bsC2T2DSub isCL (bsSlice (off + 2) 2 sbpC2aUvs) sepC2aUvs)
      (bsT2DListOfInt (r2 ++ r3)) = true := by
    rw [bsSlice_two, bsC2T2DSub_append, eq_of_bBSTube2DListEq hp2, eq_of_bBSTube2DListEq hp3,
        ← bsT2DListOfInt_append]
    exact bBSTube2DListEq_self _
  exact cert_fStageC2Chunk_mctx isCL off sbpC2aUvs sepC2aUvs (r0 ++ r1) (r2 ++ r3) pms exp
    (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) (d8 + d9) hne hpA hpB hpm
    (bsCheckConv80Slice_of_split8 _ 0  exp.1 d0 d1 hs0 hs1)
    (bsCheckConv80Slice_of_split8 _ 16 exp.1 d2 d3 hs2 hs3)
    (bsCheckConv80Slice_of_split8 _ 32 exp.1 d4 d5 hs4 hs5)
    (bsCheckConv80Slice_of_split8 _ 48 exp.1 d6 d7 hs6 hs7)
    (bsCheckConv80Slice_of_split8 _ 64 exp.1 d8 d9 hs8 hs9)
    hj

theorem cert_fStageE1L2GChunk_mctx8 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs sepC2aUvs : List (List Int × List Int))
    (rawT2D : List (List (List Int) × Nat)) (rawGII : List (List Int × Nat)) (pms : List BSMonomPM)
    (exp : (List (List Int) × Nat) × (List Int × Nat))
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (hne : (bsSlice off len sbpC2aUvs).isEmpty = false)
    (hp  : bBSTube2D1DListsEq (bsE1L2GT2DSub isCL off len sbpC2aUvs sepC2aUvs)
             (bsT2DListOfInt rawT2D, bsT1DListOfInt rawGII) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off len sbpC2aUvs) pms = true)
    (hs0 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 0  exp.1.1 d0 = true)
    (hs1 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 7  exp.1.1 d1 = true)
    (hs2 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 14 exp.1.1 d2 = true)
    (hs3 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 21 exp.1.1 d3 = true)
    (hs4 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 28 exp.1.1 d4 = true)
    (hs5 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 35 exp.1.1 d5 = true)
    (hs6 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 42 exp.1.1 d6 = true)
    (hs7 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 49 exp.1.1 d7 = true)
    (hj  : bsCheckE1L2GJoin (some ((litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) []),
             bsTube1DToInt (bsApplyMonomSumFast litMctx56 1 56 (bsZipMonomPM1D pms (bsT1DListOfInt rawGII) []))))
             exp (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true) :
    bTube2D1DEq (fStageE1L2GChunk isCL off len sbpC2aUvs sepC2aUvs) exp = true :=
  cert_fStageE1L2GChunk_mctx isCL off len sbpC2aUvs sepC2aUvs rawT2D rawGII pms exp
    (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) hne hp hpm
    (bsCheckConv56Slice_of_split7 _ 0  exp.1.1 d0 d1 hs0 hs1)
    (bsCheckConv56Slice_of_split7 _ 14 exp.1.1 d2 d3 hs2 hs3)
    (bsCheckConv56Slice_of_split7 _ 28 exp.1.1 d4 d5 hs4 hs5)
    (bsCheckConv56Slice_of_split7 _ 42 exp.1.1 d6 d7 hs6 hs7)
    hj

theorem cert_fStageE1L3Chunk_mctx8 (isCL : Bool) (off len : Nat)
    (sbpC2aUvs seC2aUvs : List (List Int × List Int))
    (rawT2D : List (List (List Int) × Nat)) (pms : List BSMonomPM)
    (exp : List (List Int) × Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 : Nat)
    (hne : (bsSlice off len sbpC2aUvs).isEmpty = false)
    (hp  : bBSTube2DListEq (bsE1L3T2DSub isCL off len sbpC2aUvs seC2aUvs) (bsT2DListOfInt rawT2D) = true)
    (hpm : bBSMonomPMListEq (bsChunkPMsPos litMctx56 off len sbpC2aUvs) pms = true)
    (hs0 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 0  exp.1 d0 = true)
    (hs1 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 7  exp.1 d1 = true)
    (hs2 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 14 exp.1 d2 = true)
    (hs3 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 21 exp.1 d3 = true)
    (hs4 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 28 exp.1 d4 = true)
    (hs5 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 35 exp.1 d5 = true)
    (hs6 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 42 exp.1 d6 = true)
    (hs7 : bsCheckConv56Slice7 (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) 49 exp.1 d7 = true)
    (hj  : bsCheckConv56Join  (some (litMctx56, bsZipMonomPMs pms (bsT2DListOfInt rawT2D) [])) exp
             (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) = true) :
    bTube2DEq (fStageE1L3Chunk isCL off len sbpC2aUvs seC2aUvs) exp = true :=
  cert_fStageE1L3Chunk_mctx isCL off len sbpC2aUvs seC2aUvs rawT2D pms exp
    (d0 + d1) (d2 + d3) (d4 + d5) (d6 + d7) hne hp hpm
    (bsCheckConv56Slice_of_split7 _ 0  exp.1 d0 d1 hs0 hs1)
    (bsCheckConv56Slice_of_split7 _ 14 exp.1 d2 d3 hs2 hs3)
    (bsCheckConv56Slice_of_split7 _ 28 exp.1 d4 d5 hs4 hs5)
    (bsCheckConv56Slice_of_split7 _ 42 exp.1 d6 d7 hs6 hs7)
    hj

end

end TruthMines.UnconditionalPrimeGaps
