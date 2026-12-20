import Lean
import TruthMines.UnconditionalPrimeGaps.Probe12SurrogateSoundnessA4

/-!
# Soundness Part A: Top-Level 1D Monomial Convolution Sum Enclosure
-/

set_option autoImplicit false
set_option linter.auxLemma false

namespace TruthMines.UnconditionalPrimeGaps

open MeasureTheory Set

noncomputable section

private theorem match1_ctx_mk_r {R : Type}
    (f : Nat → Nat → Nat → BSSplit208 → BSSplit208 → List (Nat × Nat × Nat × Nat) → List Nat → List (Nat × Nat × Nat) → R)
    (nIn limC limM : Nat) (splitC splitM : BSSplit208)
    (t2mFactCols : List (Nat × Nat × Nat × Nat)) (dens : List Nat) (m2tRows : List (Nat × Nat × Nat)) :
    bsMkMonomPMFastOpt.match_1 (fun _ => R)
      (BSMonomFastCtx.mk nIn limC limM splitC splitM t2mFactCols dens m2tRows) f =
      f nIn limC limM splitC splitM t2mFactCols dens m2tRows := rfl

private theorem match1_apply6_r {R : Type}
    (f : Bool → Nat → Nat → Nat → Nat → Nat → R)
    (okC : Bool) (a b c d e : Nat) :
    bsApplyMonomSumFast.match_1 (fun _ => R) (okC, a, b, c, d, e) f = f okC a b c d e := rfl

private theorem match1_salt4_r {R : Type}
    (f : Nat → Nat → Nat → Nat → R) (a b c d : Nat) :
    bsSaltColsMod4.match_1 (fun _ => R) (a, b, c, d) f = f a b c d := rfl

private theorem match3_tube2_r {R : Type}
    (f : List BSInt → Nat → R) (cLo : List BSInt) (remL1 : Nat) :
    bsForceTube1DOpt.match_3 (fun _ => R) (cLo, remL1) f = f cLo remL1 := rfl

private theorem elim_apply6_r {R : Type} (P : R → Prop)
    (q : Bool × Nat × Nat × Nat × Nat × Nat)
    (f : Bool → Nat → Nat → Nat → Nat → Nat → R)
    (h : ∀ ok a b c d e, q = (ok, a, b, c, d, e) → P (f ok a b c d e)) :
    P (bsApplyMonomSumFast.match_1 (fun _ => R) q f) := by
  rcases q with ⟨ok, a, b, c, d, e⟩
  exact h ok a b c d e rfl

private theorem elim_tube2_r {R : Type} (P : R → Prop)
    (q : List BSInt × Nat) (f : List BSInt → Nat → R)
    (h : ∀ c r, q = (c, r) → P (f c r)) :
    P (bsForceTube1DOpt.match_3 (fun _ => R) q f) := by
  rcases q with ⟨c, r⟩
  exact h c r rfl

private theorem fOptBind_tube1d_one (cLo : List BSInt) (eTot : Nat) :
    fOptBind (bsForceTube1DOpt (cLo, eTot)) ([], 0)
      (fun out1 => if Nat.beq 1 2 = true then bsTubeScale (.pos 2) out1 else out1) =
    (bsNormList cLo, eTot) := by
  unfold bsForceTube1DOpt; dsimp only []; rw [bsForceNatOpt_eq]
  cases bsNormList cLo <;> rfl

private theorem elim_P_ite_true (P : List BSInt × Nat → Prop) (b : Bool) (t : List BSInt × Nat)
    (hb : b = true) (ht : P t) :
    P (if b = true then t else ([], 0)) := by
  subst hb; exact ht

private theorem elim_P_fOptBind_nat (P : List BSInt × Nat → Prop) (x : Nat)
    (f : Nat → List BSInt × Nat)
    (hf : P (f x)) :
    P (fOptBind (bsForceNatOpt x) ([], 0) f) := hf

private theorem elim_apply6_scale2
    (q1 q2 : Bool × Nat × Nat × Nat × Nat × Nat)
    (f1 f2 : Bool → Nat → Nat → Nat → Nat → Nat → List BSInt × Nat)
    (hq : q1 = q2)
    (hf : ∀ ok a b c d e, f1 ok a b c d e = bsTubeScale (.pos 2) (f2 ok a b c d e)) :
    bsApplyMonomSumFast.match_1 (fun _ => List BSInt × Nat) q1 f1 =
    bsTubeScale (.pos 2) (bsApplyMonomSumFast.match_1 (fun _ => List BSInt × Nat) q2 f2) := by
  subst hq; rcases q1 with ⟨ok, a, b, c, d, e⟩; exact hf ok a b c d e

private theorem elim_salt4_scale2
    (q1 q2 : Nat × Nat × Nat × Nat)
    (f1 f2 : Nat → Nat → Nat → Nat → List BSInt × Nat)
    (hq : q1 = q2)
    (hf : ∀ a b c d, f1 a b c d = bsTubeScale (.pos 2) (f2 a b c d)) :
    bsSaltColsMod4.match_1 (fun _ => List BSInt × Nat) q1 f1 =
    bsTubeScale (.pos 2) (bsSaltColsMod4.match_1 (fun _ => List BSInt × Nat) q2 f2) := by
  subst hq; rcases q1 with ⟨a, b, c, d⟩; exact hf a b c d

private theorem elim_tube2_scale2
    (q1 q2 : List BSInt × Nat)
    (f1 f2 : List BSInt → Nat → List BSInt × Nat)
    (hq : q1 = q2)
    (hf : ∀ c r, f1 c r = bsTubeScale (.pos 2) (f2 c r)) :
    bsForceTube1DOpt.match_3 (fun _ => List BSInt × Nat) q1 f1 =
    bsTubeScale (.pos 2) (bsForceTube1DOpt.match_3 (fun _ => List BSInt × Nat) q2 f2) := by
  subst hq; rcases q1 with ⟨c, r⟩; exact hf c r

private theorem elim_ite_bool_scale2 (b1 b2 : Bool) (t1 t2 : List BSInt × Nat)
    (hb : b1 = b2) (ht : t1 = bsTubeScale (.pos 2) t2) :
    (if b1 = true then t1 else ([], 0)) =
    bsTubeScale (.pos 2) (if b2 = true then t2 else ([], 0)) := by
  subst hb; cases b1
  · rfl
  · exact ht

private theorem fOptBind_nat_scale2 (x : Nat)
    (f1 f2 : Nat → List BSInt × Nat)
    (h : f1 x = bsTubeScale (.pos 2) (f2 x)) :
    fOptBind (bsForceNatOpt x) ([], 0) f1 =
    bsTubeScale (.pos 2) (fOptBind (bsForceNatOpt x) ([], 0) f2) := h

private theorem fOptBind_tube_scale2 (t1 t2 : List BSInt × Nat) (ht : t1 = t2) :
    fOptBind (bsForceTube1DOpt t1) ([], 0)
      (fun out1 => if Nat.beq 2 2 = true then bsTubeScale (.pos 2) out1 else out1) =
    bsTubeScale (.pos 2)
      (fOptBind (bsForceTube1DOpt t2) ([], 0)
        (fun out1 => if Nat.beq 1 2 = true then bsTubeScale (.pos 2) out1 else out1)) := by
  subst ht; rcases t1 with ⟨cs, e⟩
  unfold bsForceTube1DOpt; dsimp only []; rw [bsForceNatOpt_eq]
  cases bsNormList cs <;> rfl

local elab "step_P_ctx" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := zetaTopLets (← Lean.instantiateMVars (← g.getType))
    let .app pFn arg0 := tgt
      | Lean.Meta.throwTacticEx `step_P_ctx g m!"expected P arg"
    let matchExpr := zetaTopLets arg0
    let mArgs := matchExpr.getAppArgs
    let rTy := match mArgs[0]!.consumeMData with | .lam _ _ b _ => b | e => e
    let ctxArgs := mArgs[1]!.getAppArgs
    let fFn := mArgs[2]!
    let eqPf := Lean.mkAppN (Lean.mkConst ``match1_ctx_mk_r) (#[rTy, fFn] ++ ctxArgs)
    let rhs := fFn.beta ctxArgs
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (.app pFn rhs)
    g.assign (Lean.mkAppN (Lean.mkConst ``subst_r) #[rTy, pFn, matchExpr, rhs, eqPf, m])
    Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]

local elab "elim_P_match " lem:ident : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := zetaTopLets (← Lean.instantiateMVars (← g.getType))
    let .app pFn arg0 := tgt
      | Lean.Meta.throwTacticEx `elim_P_match g m!"expected P arg"
    let matchExpr := zetaTopLets arg0
    let mArgs := matchExpr.getAppArgs
    let rTy := match mArgs[0]!.consumeMData with | .lam _ _ b _ => b | e => e
    let qPtr := mArgs[1]!
    let fFn := mArgs[2]!
    let cName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo lem
    let app0 := Lean.mkAppN (Lean.mkConst cName) #[rTy, pFn, qPtr, fFn]
    let premTy := (← Lean.Meta.inferType app0).bindingDomain!
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar premTy
    g.assign (.app app0 m)
    Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]

local elab "step_P_ite " h:ident : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := zetaTopLets (← Lean.instantiateMVars (← g.getType))
    let .app pFn arg0 := tgt
      | Lean.Meta.throwTacticEx `step_P_ite g m!"expected P arg"
    let iteExpr := zetaTopLets arg0
    let iArgs := iteExpr.getAppArgs
    let b := iArgs[1]!.getAppArgs[1]!
    let t := iArgs[3]!
    let hExpr ← Lean.Elab.Tactic.elabTerm h none
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (.app pFn t)
    g.assign (Lean.mkApp5 (Lean.mkConst ``elim_P_ite_true) pFn b t hExpr m)
    Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]

local elab "step_P_fOptNat" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := zetaTopLets (← Lean.instantiateMVars (← g.getType))
    let .app pFn arg0 := tgt
      | Lean.Meta.throwTacticEx `step_P_fOptNat g m!"expected P arg"
    let bindExpr := zetaTopLets arg0
    let bArgs := bindExpr.getAppArgs
    let x := bArgs[2]!.appArg!
    let fFn := bArgs[4]!
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (.app pFn (fFn.beta #[x]))
    g.assign (Lean.mkApp4 (Lean.mkConst ``elim_P_fOptBind_nat) pFn x fFn m)
    Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]

local elab "finish_P_one_exact" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt := zetaTopLets (← Lean.instantiateMVars (← g.getType))
    let .app pFn arg0 := tgt
      | Lean.Meta.throwTacticEx `finish_P_one_exact g m!"expected P arg"
    let bindExpr := zetaTopLets arg0
    let tubeTy := Lean.mkApp2 (Lean.mkConst ``Prod [0, 0])
      (Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``BSInt)) (Lean.mkConst ``Nat)
    let pairExpr := ((bindExpr.getAppArgs[2]!).consumeMData).appArg!
    let pArgs := pairExpr.getAppArgs
    let cLo := pArgs[2]!
    let eTot := pArgs[3]!
    let eqPf := Lean.mkApp2 (Lean.mkConst ``fOptBind_tube1d_one) cLo eTot
    let rhs := Lean.mkApp4 (Lean.mkConst ``Prod.mk [0, 0])
      (Lean.mkApp (Lean.mkConst ``List [0]) (Lean.mkConst ``BSInt)) (Lean.mkConst ``Nat)
      (Lean.mkApp (Lean.mkConst ``bsNormList) cLo) eTot
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (.app pFn rhs)
    g.assign (Lean.mkAppN (Lean.mkConst ``subst_r) #[tubeTy, pFn, bindExpr, rhs, eqPf, m])
    Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]

local elab "step_scale2_match " lem:ident : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let .app (.app (.app _ _) lhs0) (.app _ rhs0) := tgt
      | Lean.Meta.throwTacticEx `step_scale2_match g m!"bad eq"
    let lhs := zetaTopLets lhs0
    let rhs := zetaTopLets rhs0
    let lArgs := lhs.getAppArgs
    let rArgs := rhs.getAppArgs
    let q1 := lArgs[1]!
    let f1 := lArgs[2]!
    let q2 := rArgs[1]!
    let f2 := rArgs[2]!
    let cName ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo lem
    let app0 := Lean.mkAppN (Lean.mkConst cName) #[q1, q2, f1, f2]
    let ty0 ← Lean.Meta.inferType app0
    let hqTy := ty0.bindingDomain!
    let hfTy := ty0.bindingBody!.bindingDomain!
    let mq ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar hqTy
    let mf ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar hfTy
    g.assign (Lean.mkApp2 app0 mq mf)
    Lean.Elab.Tactic.replaceMainGoal [mq.mvarId!, mf.mvarId!]

local elab "eval_two_eq_scale_exact" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let .app (.app (.app _ _) lhs) (.app scaleFn rhs) := tgt
      | Lean.Meta.throwTacticEx `eval_two_eq_scale_exact g m!"bad eq"
    let lArgs := lhs.getAppArgs
    let rArgs := rhs.getAppArgs
    let rTy := match lArgs[0]! with | .lam _ _ b _ => b | e => e
    let ctxArgs := lArgs[1]!.getAppArgs
    let fL := lArgs[2]!
    let fR := rArgs[2]!
    let eqL := Lean.mkAppN (Lean.mkConst ``match1_ctx_mk_r) (#[rTy, fL] ++ ctxArgs)
    let eqR := Lean.mkAppN (Lean.mkConst ``match1_ctx_mk_r) (#[rTy, fR] ++ ctxArgs)
    let bodyL := Lean.mkAppN fL ctxArgs
    let bodyR := Lean.mkAppN fR ctxArgs
    let m ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (← Lean.Meta.mkEq bodyL (.app scaleFn bodyR))
    let eqRSc ← Lean.Meta.mkCongrArg scaleFn (← Lean.Meta.mkEqSymm eqR)
    let pf ← Lean.Meta.mkEqTrans eqL (← Lean.Meta.mkEqTrans m eqRSc)
    g.assign pf
    Lean.Elab.Tactic.replaceMainGoal [m.mvarId!]

local elab "finish_tube_scale2_exact" : tactic => do
  Lean.Elab.Tactic.withMainContext do
    let g ← Lean.Elab.Tactic.getMainGoal
    let tgt ← Lean.instantiateMVars (← g.getType)
    let .app (.app (.app _ _) lhs0) (.app _ rhs0) := tgt
      | Lean.Meta.throwTacticEx `finish_tube_scale2_exact g m!"bad eq"
    let lhs := zetaTopLets lhs0
    let rhs := zetaTopLets rhs0
    let t1 := (lhs.getAppArgs[2]!).appArg!
    let t2 := (rhs.getAppArgs[2]!).appArg!
    let app0 := Lean.mkApp2 (Lean.mkConst ``fOptBind_tube_scale2) t1 t2
    let hTy := (← Lean.Meta.inferType app0).bindingDomain!
    let mt ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar hTy
    g.assign (.app app0 mt)
    Lean.Elab.Tactic.replaceMainGoal [mt.mvarId!]

/-- Main 1D convolution sum soundness (`mult2a = 1`, `[0, α49]`): `bsApplyMonomSumFast ctx 1 nOut pairs`
encloses `τ ↦ ∑_{k < pairs.length} conv0 (Js[k]) (Ps[k]) τ` whenever `pairs.length ≤ 40`. -/
theorem InBSTube1D.applyMonomSumFast1 {ctx : BSMonomFastCtx} (hctx : ValidMonomCtx ctx)
    (nOut : ℕ)
    (pairs : List (BSMonomPM × (List BSInt × Nat)))
    (Js Ps : List (ℝ → ℝ))
    (hK : pairs.length ≤ 40)
    (hlenJ : pairs.length = Js.length)
    (hlenP : pairs.length = Ps.length)
    (hpairs : ∀ k < pairs.length,
      ValidMonomPM ctx (pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).1
        (Js.getD k (fun _ => 0)) ∧
      InBSTube1D 88 α49 (pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2
        (Ps.getD k (fun _ => 0)) ∧
      bsL1 ((pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2.1.take ctx.nIn) ≤ 2 ^ 120) :
    InBSTube1D 88 α49 (bsApplyMonomSumFast ctx 1 nOut pairs)
      (fun τ => ∑ k ∈ Finset.range pairs.length,
        conv0 (Js.getD k (fun _ => 0)) (Ps.getD k (fun _ => 0)) τ) := by
  have hcont_out : Continuous (fun τ => ∑ k ∈ Finset.range pairs.length,
      conv0 (Js.getD k (fun _ => 0)) (Ps.getD k (fun _ => 0)) τ) := by
    refine continuous_finset_sum _ fun k hk => ?_
    have hk_lt : k < pairs.length := Finset.mem_range.mp hk
    rcases hpairs k hk_lt with ⟨⟨_, _, _, hJ, _⟩, hP, _⟩
    exact continuous_conv0 hJ.1 hP.1
  rcases hctx_copy : hctx with
    ⟨hnIn, hspC, hspM, hsJ_lt, hsCP_cap_lt, hsMP_cap_lt, ht2m_len, ht2m_cols, hdens, hm2t_len, hm2t_rows⟩
  let mMax := 2 * ctx.nIn - 1
  let saltInit := bsMixSeed pairs.length 31
  have hInner := accumMonomInnerLoop_spec hctx pairs Js Ps 0 [] (fun _ => 0) 0 0 0 0 0 saltInit
    (bsMixSeed_le pairs.length 31) hlenJ hlenP hpairs (PackedVecSum.zero ctx.limC)
    (fun idx => by
      have h0 : ([] : List ℤ).getD idx 0 = 0 := by cases idx <;> rfl
      rw [h0]; exact Nat.zero_le _)
    (fun z _ _ => by
      have hsum0 : ∑ idx ∈ Finset.range (2 * ctx.nIn - 1),
          (((132 * ([] : List ℤ).getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
            ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
            evalChebZ (m2tRowZ (2 * ctx.nIn - 1) (idx + 1)) z = 0 :=
        Finset.sum_eq_zero fun idx _ => by
          have h0 : ([] : List ℤ).getD idx 0 = 0 := by cases idx <;> rfl
          rw [h0, mul_zero, zero_mul, Int.cast_zero, zero_div, zero_mul]
      rw [hsum0, mul_zero])
  rcases ctx with ⟨nIn, limC, limM, splitC, splitM, t2mFactCols, dens, m2tRows⟩
  let mMax := 2 * nIn - 1
  dsimp only [ValidMonomCtx] at hnIn hspC hspM hsJ_lt hsCP_cap_lt hsMP_cap_lt ht2m_len ht2m_cols hdens hm2t_len hm2t_rows hInner ⊢
  let GoalP : List BSInt × Nat → Prop := fun t =>
    InBSTube1D 88 α49 t (fun τ => ∑ k ∈ Finset.range pairs.length,
      conv0 (Js.getD k (fun _ => 0)) (Ps.getD k (fun _ => 0)) τ)
  suffices hRun : ∀ (P : List BSInt × Nat → Prop),
      (∀ (t : List BSInt × Nat), GoalP t → P t) →
      P (bsApplyMonomSumFast { nIn, limC, limM, splitC, splitM, t2mFactCols, dens, m2tRows } 1 nOut pairs) from
    hRun GoalP (fun _ h => h)
  intro P hFinish
  delta bsApplyMonomSumFast
  step_P_ctx
  elim_P_match elim_apply6_r
  intro okC accCP accCN sCP sCN ePert hEqIn
  rw [bsAccumMonomPairsInner_eq_loop] at hEqIn
  change accumMonomInnerLoop nIn limC bsP2_88 t2mFactCols pairs true 0 0 0 0 0 saltInit =
    (okC, accCP, accCN, sCP, sCN, ePert) at hEqIn
  rw [hEqIn] at hInner
  rcases hInner with ⟨rfl, hsCP_le, hsCN_le, cauchyZ, hcauchyPV, hcauchyBnd, hconvErr⟩
  simp only [Nat.zero_add, Nat.sub_zero] at hsCP_le hsCN_le hcauchyBnd hconvErr
  have hsCP_lt : sCP < limC := by
    calc sCP ≤ pairs.length *
          (2 * (2 ^ 120 * (6 ^ (nIn - 1) * (nIn - 1).factorial + 3) + nIn * 1073741789 + 3) *
               (2 ^ 120 * (6 ^ (nIn - 1) * (nIn - 1).factorial + 3) + nIn * 1073741789 + 3) + 1073741789) := hsCP_le
      _ ≤ 40 * _ := Nat.mul_le_mul_right _ hK
      _ < limC := hsCP_cap_lt
  have hsCN_lt : sCN < limC := by
    calc sCN ≤ pairs.length * _ := hsCN_le
      _ ≤ 40 * _ := Nat.mul_le_mul_right _ hK
      _ < limC := hsCP_cap_lt
  have hguardC : (true && Nat.blt sCP limC && Nat.blt sCN limC) = true := by
    simp only [Bool.true_and, Bool.and_eq_true]
    exact ⟨by simp [Nat.blt, Nat.ble_eq]; exact hsCP_lt,
           by simp [Nat.blt, Nat.ble_eq]; exact hsCN_lt⟩
  step_P_ite hguardC
  step_P_fOptNat; step_P_fOptNat; step_P_fOptNat
  let canSaltC := Nat.blt (sCP + bsP2_64) limC && Nat.blt (sCN + bsP2_64) limC
  let seedC := bsMixSeed (accCP + sCP) (accCN + (sCN + 3))
  obtain ⟨cauchyCs, hcauchyCs_def⟩ :
      ∃ cs, bsUnpackPowSalted splitC canSaltC seedC (2 * nIn - 1) accCP accCN = cs := ⟨_, rfl⟩
  have hcauchy_map : cauchyCs.map toIntBS = padTakeZ (2 * nIn - 1) cauchyZ := by
    rw [← hcauchyCs_def]
    exact hcauchyPV.toPackedVec.unpackPowSalted hspC hsCP_lt hsCN_lt canSaltC seedC (2 * nIn - 1)
      (fun hc => by
        rcases Bool.and_eq_true_iff.mp hc with ⟨h1, h2⟩
        exact ⟨Nat.lt_of_succ_le (Nat.ble_eq.mp h1),
               Nat.lt_of_succ_le (Nat.ble_eq.mp h2),
               (bsMixSeed_le _ _).trans (Nat.le_succ 1073741789)⟩)
  have hcauchy_len : cauchyCs.length = 2 * nIn - 1 := by
    have : ∀ (k : ℕ) (xs : List ℤ), (padTakeZ k xs).length = k := by
      intro k; induction k with | zero => intro _; rfl | succ k' ih => intro xs; cases xs <;> simp [padTakeZ, ih]
    rw [← List.length_map toIntBS, hcauchy_map, this]
  have hcauchy_getD : ∀ j < 2 * nIn - 1, toIntBS (cauchyCs.getD j (.pos 0)) = cauchyZ.getD j 0 := by
    intro j hj
    have hlt : j < cauchyCs.length := by rw [hcauchy_len]; exact hj
    have hlt_map : j < (cauchyCs.map toIntBS).length := by rw [List.length_map]; exact hlt
    have h1 : (cauchyCs.map toIntBS).getD j 0 = toIntBS (cauchyCs.getD j (.pos 0)) := by
      rw [List.getD_eq_getElem _ _ hlt_map, List.getD_eq_getElem _ _ hlt, List.getElem_map]
    rw [← h1, hcauchy_map, ← range_map_getD_eq_padTakeZ,
        List.getD_eq_getElem _ _ (by simp [hj])]
    simp
  let qmCap := (132 * 40 * (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (2 ^ 64)) / 125 + 1
  have hp64 : bsFastPow2 64 = 2 ^ 64 := bsFastPow2_eq 64
  elim_P_match elim_salt4_r
  intro accMP accMN sMP sMN hEqM
  let saltM := bsMixSeed cauchyCs.length 19
  have hEqM_cs : bsUnpackPowSalted splitC
      (Nat.blt (Nat.add sCP bsP2_64) limC && Nat.blt (Nat.add sCN bsP2_64) limC)
      (bsMixSeed (Nat.add accCP sCP) (Nat.add accCN (Nat.add sCN 3)))
      (Nat.sub (Nat.mul 2 nIn) 1) accCP accCN = cauchyCs := hcauchyCs_def
  rw [hEqM_cs, bsSumM2TFused_eq_loop, hp64] at hEqM
  change sumM2TLoop (2 ^ 64) cauchyCs dens m2tRows 0 0 0 0 saltM = (accMP, accMN, sMP, sMN) at hEqM
  have hFused := sumM2TLoop_spec limM (2 * nIn - 1) qmCap cauchyCs dens m2tRows 0 [] 0 0 0 0 saltM
    (bsMixSeed_le _ _) (by simp [hcauchy_len])
    (by rw [hdens, hcauchy_len]; simp)
    (by rw [hm2t_len, hcauchy_len])
    (fun j hj => by rw [hcauchy_len] at hj; simpa using hm2t_rows j hj)
    (fun j hj => by
      rw [hcauchy_len] at hj
      simp only [Nat.zero_add]
      have hmag_eq : bsMag (cauchyCs.getD j (.pos 0)) = (cauchyZ.getD j 0).natAbs := by
        rw [← natAbs_toIntBS, hcauchy_getD j hj]
      rw [hmag_eq]
      have hb := hcauchyBnd j
      have hnum_le : 132 * (cauchyZ.getD j 0).natAbs * 2 ^ 64 ≤
          (132 * 40 * (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (2 ^ 64)) * (j + 1).factorial := by
        calc 132 * (cauchyZ.getD j 0).natAbs * 2 ^ 64
            ≤ 132 * (pairs.length * ((2 ^ 240) * (6 ^ (2 * nIn - 2)) * (j + 1).factorial)) * 2 ^ 64 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hb)
          _ ≤ 132 * (40 * ((2 ^ 240) * (6 ^ (2 * nIn - 2)) * (j + 1).factorial)) * 2 ^ 64 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hK))
          _ = (132 * 40 * (2 ^ 240) * (6 ^ (2 * nIn - 2)) * (2 ^ 64)) * (j + 1).factorial := by
              generalize (2 ^ 240 : ℕ) = P240; generalize (2 ^ 64 : ℕ) = P64
              generalize (6 ^ (2 * nIn - 2)) = P6; ring
      have hdiv_le := Nat.div_le_div_right hnum_le (c := 125 * (j + 1).factorial)
      rw [Nat.mul_div_mul_right _ _ (Nat.factorial_pos (j + 1))] at hdiv_le
      exact Nat.add_le_add_right hdiv_le 1)
    (PackedVecSum.zero limM)
  rw [hEqM] at hFused
  rcases hFused with ⟨hsMP_le, hsMN_le, outHiZ, houtHi_len, houtHi_pv, houtHi_err⟩
  simp only [Nat.zero_add, hcauchy_len] at hsMP_le hsMN_le houtHi_err
  have hsMP_lt : sMP < limM := lt_of_le_of_lt hsMP_le hsMP_cap_lt
  have hsMN_lt : sMN < limM := lt_of_le_of_lt hsMN_le hsMP_cap_lt
  have hguardM : (Nat.blt sMP limM && Nat.blt sMN limM) = true := by
    rw [Bool.and_eq_true]
    exact ⟨by simp [Nat.blt, Nat.ble_eq]; exact hsMP_lt,
           by simp [Nat.blt, Nat.ble_eq]; exact hsMN_lt⟩
  step_P_ite hguardM
  step_P_fOptNat; step_P_fOptNat
  let nModes := 2 * nIn
  let totSh := 152 + 2 * (2 * nIn - 1)
  let shNat := bsFastPow2 totSh
  have hshNat : shNat = 2 ^ totSh := bsFastPow2_eq totSh
  have hsh_pos : 0 < shNat := by rw [hshNat]; positivity
  let canSaltM := Nat.blt (sMP + bsP2_64) limM && Nat.blt (sMN + bsP2_64) limM
  let seedM := bsMixSeed (accMP + sMP) (accMN + (sMN + 11))
  obtain ⟨combHi, hcombHi_def⟩ :
      ∃ cs, bsUnpackPowSalted splitM canSaltM seedM nModes accMP accMN = cs := ⟨_, rfl⟩
  have hcombHi_map : combHi.map toIntBS = padTakeZ nModes outHiZ := by
    rw [← hcombHi_def]
    exact houtHi_pv.toPackedVec.unpackPowSalted hspM hsMP_lt hsMN_lt canSaltM seedM nModes
      (fun hc => by
        rcases Bool.and_eq_true_iff.mp hc with ⟨h1, h2⟩
        exact ⟨Nat.lt_of_succ_le (Nat.ble_eq.mp h1),
               Nat.lt_of_succ_le (Nat.ble_eq.mp h2),
               (bsMixSeed_le _ _).trans (Nat.le_succ 1073741789)⟩)
  elim_P_match elim_tube2_r
  intro cLo remL1 hEqTake
  have hEqTake_cs : bsUnpackPowSalted splitM
      (Nat.blt (Nat.add sMP bsP2_64) limM && Nat.blt (Nat.add sMN bsP2_64) limM)
      (bsMixSeed (Nat.add accMP sMP) (Nat.add accMN (Nat.add sMN 11)))
      (Nat.mul 2 nIn) accMP accMN = combHi := hcombHi_def
  have hEqTake_sh : bsFastPow2 (Nat.add 152 (Nat.mul 2 (Nat.sub (Nat.mul 2 nIn) 1))) = shNat := rfl
  rw [hEqTake_cs, hEqTake_sh] at hEqTake
  change bsTakeDivTailL1Gen shNat nOut combHi [] 0 = (cLo, remL1) at hEqTake
  finish_P_one_exact
  apply hFinish
  dsimp only [GoalP]
  simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_eq]
  suffices hZ : InBSTubeZ 88 (bsNormList cLo, ePert + bsCeilDiv ((2 * nIn - 1) * bsFastPow2 (2 * (2 * nIn - 1)) + remL1) shNat)
      (fun z => ∑ k ∈ Finset.range pairs.length,
        conv0 (Js.getD k (fun _ => 0)) (Ps.getD k (fun _ => 0)) (α49 * (z + 1) / 2)) by
    refine hZ.to1D α49_pos hcont_out fun x _ => ?_
    have : α49 * (2 * (x / α49) - 1 + 1) / 2 = x := by field_simp [α49_pos.ne']; ring
    rw [this]
  refine ⟨hcont_out.comp ((continuous_const.mul (continuous_id.add continuous_const)).div_const 2),
    fun z hz1 hz2 => ?_⟩
  rw [bsNormList_map_toIntBS]
  have htake_err := abs_evalChebZ_bsTakeDivTailL1Gen hsh_pos nOut combHi hz1 hz2
  rw [hEqTake] at htake_err
  have hev_combHi : evalChebZ (combHi.map toIntBS) z = evalChebZ outHiZ z := by
    rw [hcombHi_map, evalChebZ_padTakeZ,
        List.take_of_length_le (by simp only [List.length_nil] at houtHi_len; dsimp [nModes]; omega)]
  rw [hev_combHi] at htake_err
  have hshR_pos : (0 : ℝ) < (shNat : ℝ) := Nat.cast_pos.mpr hsh_pos
  have htake_div : |((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
      evalChebZ (cLo.map toIntBS) z| ≤ (remL1 : ℝ) / (shNat : ℝ) := by
    dsimp only [] at htake_err
    have hdiv := div_le_div_of_nonneg_right htake_err hshR_pos.le
    have hrew : ((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z - evalChebZ (cLo.map toIntBS) z =
        (evalChebZ outHiZ z - (shNat : ℝ) * evalChebZ (cLo.map toIntBS) z) / (shNat : ℝ) := by
      field_simp [hshR_pos.ne']
    rw [hrew, abs_div, abs_of_pos hshR_pos]
    exact hdiv
  have hsum_match : ∑ j ∈ Finset.range mMax,
      (((132 * toIntBS (cauchyCs.getD j (.pos 0)) * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
        ((125 * (j + 1).factorial : ℕ) : ℝ)) *
        evalChebZ (m2tRowZ mMax (j + 1)) z =
      ∑ idx ∈ Finset.range mMax,
        (((132 * cauchyZ.getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
          ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
          evalChebZ (m2tRowZ mMax (idx + 1)) z :=
    Finset.sum_congr rfl fun j hj => by rw [hcauchy_getD j (Finset.mem_range.mp hj)]
  have hround_err := houtHi_err z hz1 hz2
  have hacc0 : evalChebZ ([] : List ℤ) z = 0 := rfl
  rw [hacc0, zero_add, hsum_match] at hround_err
  have hpert_err := (hconvErr z hz1 hz2).1
  rw [zero_add] at hpert_err
  set convSum := ∑ k ∈ Finset.range pairs.length,
    conv0 (Js.getD k (fun _ => 0)) (Ps.getD k (fun _ => 0)) (α49 * (z + 1) / 2)
  set exactM2T := ∑ idx ∈ Finset.range mMax,
    (((132 * cauchyZ.getD idx 0 * (2 ^ 64 : ℤ) : ℤ) : ℝ) /
      ((125 * (idx + 1).factorial : ℕ) : ℝ)) *
      evalChebZ (m2tRowZ mMax (idx + 1)) z
  have hinv_sh : ((2 : ℝ)⁻¹ ^ totSh) = (1 : ℝ) / (shNat : ℝ) := by
    rw [hshNat]; push_cast; rw [inv_pow, one_div]
  have hsplit_all : convSum - ((2 : ℝ)⁻¹ ^ 88) * evalChebZ (cLo.map toIntBS) z =
      (convSum - ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ totSh) * exactM2T) +
      ((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * (exactM2T - evalChebZ outHiZ z) +
      ((2 : ℝ)⁻¹ ^ 88) * (((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
        evalChebZ (cLo.map toIntBS) z) := by
    rw [hinv_sh]; ring
  rw [hsplit_all, Nat.cast_add, add_mul, bsCeilDiv_eq, bsFastPow2_eq]
  have htri : |(convSum - ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ totSh) * exactM2T) +
      ((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * (exactM2T - evalChebZ outHiZ z) +
      ((2 : ℝ)⁻¹ ^ 88) * (((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
        evalChebZ (cLo.map toIntBS) z)| ≤
      |convSum - ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ totSh) * exactM2T| +
      (|((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * (exactM2T - evalChebZ outHiZ z)| +
       |((2 : ℝ)⁻¹ ^ 88) * (((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
          evalChebZ (cLo.map toIntBS) z)|) := by
    have : (convSum - ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ totSh) * exactM2T) +
        ((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * (exactM2T - evalChebZ outHiZ z) +
        ((2 : ℝ)⁻¹ ^ 88) * (((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
          evalChebZ (cLo.map toIntBS) z) =
      (convSum - ((2 : ℝ)⁻¹ ^ 88) * ((2 : ℝ)⁻¹ ^ totSh) * exactM2T) +
      (((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * (exactM2T - evalChebZ outHiZ z) +
       ((2 : ℝ)⁻¹ ^ 88) * (((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
          evalChebZ (cLo.map toIntBS) z)) := by ring
    conv_lhs => rw [this]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))
  refine htri.trans (add_le_add hpert_err ?_)
  rw [abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 88),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (shNat : ℝ))]
  calc ((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * |exactM2T - evalChebZ outHiZ z| +
        ((2 : ℝ)⁻¹ ^ 88) * |((1 : ℝ) / (shNat : ℝ)) * evalChebZ outHiZ z -
          evalChebZ (cLo.map toIntBS) z|
      ≤ ((2 : ℝ)⁻¹ ^ 88) * ((1 : ℝ) / (shNat : ℝ)) * ((mMax : ℝ) * (2 : ℝ) ^ (2 * mMax)) +
        ((2 : ℝ)⁻¹ ^ 88) * ((remL1 : ℝ) / (shNat : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hround_err (by positivity))
          (mul_le_mul_of_nonneg_left htake_div (by positivity))
    _ = (((mMax * 2 ^ (2 * mMax) + remL1 : ℕ) : ℝ) / (shNat : ℝ)) * ((2 : ℝ)⁻¹ ^ 88) := by
        push_cast; ring
    _ ≤ (ceilDivNat (mMax * 2 ^ (2 * mMax) + remL1) shNat : ℝ) * ((2 : ℝ)⁻¹ ^ 88) :=
        mul_le_mul_of_nonneg_right (le_ceilDivNat hsh_pos) (by positivity)

private lemma bsApplyMonomSumFast_two_eq_scale (ctx : BSMonomFastCtx) (nOut : ℕ)
    (pairs : List (BSMonomPM × (List BSInt × Nat))) :
    bsApplyMonomSumFast ctx 2 nOut pairs =
      bsTubeScale (.pos 2) (bsApplyMonomSumFast ctx 1 nOut pairs) := by
  rcases ctx with ⟨nIn, limC, limM, splitC, splitM, t2mFactCols, dens, m2tRows⟩
  delta bsApplyMonomSumFast
  eval_two_eq_scale_exact
  step_scale2_match elim_apply6_scale2
  · rfl
  · intro okC accCPRaw accCNRaw sCP sCN ePertRaw
    apply elim_ite_bool_scale2 _ _ _ _ rfl
    apply fOptBind_nat_scale2; apply fOptBind_nat_scale2; apply fOptBind_nat_scale2
    step_scale2_match elim_salt4_scale2
    · rfl
    · intro accMPRaw accMNRaw sMP sMN
      apply elim_ite_bool_scale2 _ _ _ _ rfl
      apply fOptBind_nat_scale2; apply fOptBind_nat_scale2
      step_scale2_match elim_tube2_scale2
      · rfl
      · intro cLo remL1
        finish_tube_scale2_exact
        rfl

/-- Scaling corollary (`mult2a = 2`, `[0, 2 * α49]`): `bsApplyMonomSumFast ctx 2 nOut pairs`
encloses `x ↦ ∑_{k < pairs.length} conv0 (Js[k]) (Ps[k]) x` on `[0, 2 * α49]`. -/
theorem InBSTube1D.applyMonomSumFast2 {ctx : BSMonomFastCtx} (hctx : ValidMonomCtx ctx)
    (nOut : ℕ)
    (pairs : List (BSMonomPM × (List BSInt × Nat)))
    (Js2a Ps2a : List (ℝ → ℝ))
    (hK : pairs.length ≤ 40)
    (hlenJ : pairs.length = Js2a.length)
    (hlenP : pairs.length = Ps2a.length)
    (hpairs : ∀ k < pairs.length,
      ValidMonomPM ctx (pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).1
        (fun u => (Js2a.getD k (fun _ => 0)) (2 * u)) ∧
      InBSTube1D 88 (2 * α49) (pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2
        (Ps2a.getD k (fun _ => 0)) ∧
      bsL1 ((pairs.getD k (BSMonomPM.mk 0 0 0 false 0 0 0 0, ([], 0))).2.1.take ctx.nIn) ≤ 2 ^ 120) :
    InBSTube1D 88 (2 * α49) (bsApplyMonomSumFast ctx 2 nOut pairs)
      (fun x => ∑ k ∈ Finset.range pairs.length,
        conv0 (Js2a.getD k (fun _ => 0)) (Ps2a.getD k (fun _ => 0)) x) := by
  let Js1 := Js2a.map (fun f => fun u : ℝ => f (2 * u))
  let Ps1 := Ps2a.map (fun f => fun u : ℝ => f (2 * u))
  have h1 := InBSTube1D.applyMonomSumFast1 hctx nOut pairs Js1 Ps1 hK
    (by simp [Js1, hlenJ]) (by simp [Ps1, hlenP])
    (fun k hk => by
      rcases hpairs k hk with ⟨hpm, hP2a, hl1⟩
      have hj_get : Js1.getD k (fun _ => 0) = fun u => (Js2a.getD k (fun _ => 0)) (2 * u) := by
        have hkJ : k < Js2a.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp [Js1, hkJ]), List.getD_eq_getElem _ _ hkJ,
            List.getElem_map]
      have hp_get : Ps1.getD k (fun _ => 0) = fun u => (Ps2a.getD k (fun _ => 0)) (2 * u) := by
        have hkP : k < Ps2a.length := by omega
        rw [List.getD_eq_getElem _ _ (by simp [Ps1, hkP]), List.getD_eq_getElem _ _ hkP,
            List.getElem_map]
      rw [hj_get, hp_get]
      refine ⟨hpm, ⟨hP2a.1.comp (continuous_const.mul continuous_id), fun u hu => ?_⟩, hl1⟩
      have h2u : 2 * u ∈ Icc 0 (2 * α49) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hpt := hP2a.2 (2 * u) h2u
      unfold evalChebScaled at hpt ⊢
      have : 2 * (2 * u / (2 * α49)) - 1 = 2 * (u / α49) - 1 := by
        field_simp [α49_pos.ne']
      rwa [this] at hpt)
  rw [bsApplyMonomSumFast_two_eq_scale]
  have h2z := (h1.toZ α49_pos).scale (.pos 2)
  have hcont2a : Continuous (fun x => ∑ k ∈ Finset.range pairs.length,
      conv0 (Js2a.getD k (fun _ => 0)) (Ps2a.getD k (fun _ => 0)) x) := by
    refine continuous_finset_sum _ fun k hk => ?_
    have hk_lt : k < pairs.length := Finset.mem_range.mp hk
    rcases hpairs k hk_lt with ⟨⟨_, _, _, hJ, _⟩, hP, _⟩
    have hJ2a : Continuous (Js2a.getD k (fun _ => 0)) := by
      have : Js2a.getD k (fun _ => 0) = fun x => (fun u => (Js2a.getD k (fun _ => 0)) (2 * u)) (x / 2) := by
        ext x; congr 1; ring_nf
      rw [this]; exact hJ.1.comp (continuous_id.div_const 2)
    exact continuous_conv0 hJ2a hP.1
  refine h2z.to1D (by have := α49_pos; positivity) hcont2a fun x hx => ?_
  simp only [toIntBS_pos, Nat.cast_ofNat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk_lt : k < pairs.length := Finset.mem_range.mp hk
  have hj_get : Js1.getD k (fun _ => 0) = fun u => (Js2a.getD k (fun _ => 0)) (2 * u) := by
    have hkJ : k < Js2a.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [Js1, hkJ]), List.getD_eq_getElem _ _ hkJ, List.getElem_map]
  have hp_get : Ps1.getD k (fun _ => 0) = fun u => (Ps2a.getD k (fun _ => 0)) (2 * u) := by
    have hkP : k < Ps2a.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp [Ps1, hkP]), List.getD_eq_getElem _ _ hkP, List.getElem_map]
  rw [hj_get, hp_get]
  have harg : α49 * (2 * (x / (2 * α49)) - 1 + 1) / 2 = x / 2 := by
    field_simp [α49_pos.ne']; ring
  rw [harg]
  set fJ := Js2a.getD k (fun _ => 0)
  set fP := Ps2a.getD k (fun _ => 0)
  unfold conv0
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun s : ℝ => fJ s * fP (x - s)) (by norm_num : (2 : ℝ) ≠ 0) (a := 0) (b := x / 2)
  simp only [mul_zero, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul] at hcomp
  have hinv : (2 : ℝ) * ((2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..x, fJ s * fP (x - s)) =
      ∫ s in (0 : ℝ)..x, fJ s * fP (x - s) := by
    rw [← mul_assoc]; norm_num
  rw [← hinv, ← hcomp]
  congr 1; refine intervalIntegral.integral_congr fun u _ => ?_
  have : x - 2 * u = 2 * (x / 2 - u) := by ring
  rw [this]


end

end TruthMines.UnconditionalPrimeGaps
