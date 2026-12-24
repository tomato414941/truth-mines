/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Complexity.CookLevin.Classes
public import TruthMines.Core.Complexity.CookLevin.TM2Kit
public import TruthMines.Results.PauliOneNormAmplification.Statement

/-!
# Polynomial-Time `FinTM2` Wire-Stream Engine for `PauliSym` Witness Verification

This module constructs a reusable 10-stack `Turing.FinTM2` compiler `wireVerFinTM2` executing any
finite-state record-to-record streaming verifier `WireStreamSpec` on
`(encodingProd (encodingList PauliSym) (encodingList Bool)).encode (x, w)` in quadratic time
`2 |inp|² + 20 |inp| + 40`, yielding `Turing.TM2ComputableInPolyTime`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open Computability Turing
open TruthMines.Core.Complexity.FiniteStackTM2
open TruthMines.Core.Complexity.CookLevin

/-! ## 1. 5-Bit Witness Chunk Codec and Pure `WireStreamSpec` Semantics -/

/-- Pack 5 Booleans (LSB-first) into `Fin 32`. -/
def bits5ToFin32 (b₀ b₁ b₂ b₃ b₄ : Bool) : Fin 32 :=
  ⟨(if b₀ then 1 else 0) + 2 * (if b₁ then 1 else 0) + 4 * (if b₂ then 1 else 0) +
    8 * (if b₃ then 1 else 0) + 16 * (if b₄ then 1 else 0), by
    cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> cases b₄ <;> decide⟩

/-- Unpack `Fin 32` into 5 Booleans (LSB-first). -/
def fin32ToBits5 (k : Fin 32) : List Bool :=
  [decide (k.val % 2 = 1),
   decide ((k.val / 2) % 2 = 1),
   decide ((k.val / 4) % 2 = 1),
   decide ((k.val / 8) % 2 = 1),
   decide ((k.val / 16) % 2 = 1)]

lemma fin32ToBits5_length (k : Fin 32) : (fin32ToBits5 k).length = 5 := rfl

/-- Decode a bitstring `w : List Bool` in 5-bit chunks into `List WitSym`. -/
def decode5Bits {WitSym : Type} (dec : Fin 32 → Option WitSym) :
    List Bool → Option (List WitSym)
  | [] => some []
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: rest =>
      match dec (bits5ToFin32 b₀ b₁ b₂ b₃ b₄), decode5Bits dec rest with
      | some s, some ss => some (s :: ss)
      | _, _ => none
  | _ => none

/-- Encode `List WitSym` into `List Bool` via 5-bit codes. -/
def encode5Bits {WitSym : Type} (enc : WitSym → Fin 32) (ws : List WitSym) : List Bool :=
  ws.flatMap fun s => fin32ToBits5 (enc s)

lemma encode5Bits_length {WitSym : Type} (enc : WitSym → Fin 32) (ws : List WitSym) :
    (encode5Bits enc ws).length = 5 * ws.length := by
  unfold encode5Bits
  induction ws with
  | nil => simp
  | cons s rs ih =>
      simp only [List.flatMap_cons, List.length_append, fin32ToBits5_length, List.length_cons, ih]
      omega

lemma bits5ToFin32_fin32ToBits5 (k : Fin 32) :
    bits5ToFin32
      (decide (k.val % 2 = 1))
      (decide ((k.val / 2) % 2 = 1))
      (decide ((k.val / 4) % 2 = 1))
      (decide ((k.val / 8) % 2 = 1))
      (decide ((k.val / 16) % 2 = 1)) = k := by
  fin_cases k <;> decide

lemma decode5Bits_encode5Bits {WitSym : Type}
    (enc : WitSym → Fin 32) (dec : Fin 32 → Option WitSym)
    (hinv : ∀ s : WitSym, dec (enc s) = some s) (ws : List WitSym) :
    decode5Bits dec (encode5Bits enc ws) = some ws := by
  induction ws with
  | nil => rfl
  | cons s rs ih =>
      change decode5Bits dec (fin32ToBits5 (enc s) ++ encode5Bits enc rs) = some (s :: rs)
      simp [fin32ToBits5, decode5Bits, bits5ToFin32_fin32ToBits5, hinv s, ih]

/-- Micro-operation kind executed on one witness symbol `w : WitSym`. -/
inductive WireOpKind : Type
  | reject
  | step
  | popX
  | popPrev
  | popBoth
  | flip
  deriving DecidableEq

/-- Specification of a finite-state record-to-record streaming verifier. -/
structure WireStreamSpec (Ctrl WitSym WireSym : Type) where
  initCtrl : Ctrl
  acceptEOF : Ctrl → Bool
  decWit : Fin 32 → Option WitSym
  opKind : Ctrl → WitSym → WireOpKind
  onStep : Ctrl → WitSym → Option (Ctrl × Option WireSym)
  onPopX : Ctrl → WitSym → Option PauliSym → Option (Ctrl × Option WireSym)
  onPopPrev : Ctrl → WitSym → Option WireSym → Option (Ctrl × Option WireSym)
  onPopBoth : Ctrl → WitSym → Option PauliSym → Option WireSym → Option (Ctrl × Option WireSym)
  onFlip : Ctrl → WitSym → Option Ctrl

/-- Pure recursive execution of `WireStreamSpec` on `(st, xs, ws, prev, nextRev)`. -/
def runWireEngine {Ctrl WitSym WireSym : Type}
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (st : Ctrl) (xs : List PauliSym) :
    List WitSym → List WireSym → List WireSym → Bool
  | [], [], [] => spec.acceptEOF st && xs.isEmpty
  | [], _, _ => false
  | w :: ws, prev, nextRev =>
      match spec.opKind st w with
      | .reject => false
      | .step =>
          match spec.onStep st w with
          | none => false
          | some (st', emit) =>
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              runWireEngine spec st' xs ws prev nr
      | .popX =>
          match spec.onPopX st w xs.head? with
          | none => false
          | some (st', emit) =>
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              runWireEngine spec st' xs.tail ws prev nr
      | .popPrev =>
          match spec.onPopPrev st w prev.head? with
          | none => false
          | some (st', emit) =>
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              runWireEngine spec st' xs ws prev.tail nr
      | .popBoth =>
          match spec.onPopBoth st w xs.head? prev.head? with
          | none => false
          | some (st', emit) =>
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              runWireEngine spec st' xs.tail ws prev.tail nr
      | .flip =>
          match prev, spec.onFlip st w with
          | [], some st' => runWireEngine spec st' xs ws nextRev.reverse []
          | _, _ => false

/-- Complete pure Boolean verifier function `List PauliSym × List Bool → Bool` induced by `spec`. -/
def evalWireVerifier {Ctrl WitSym WireSym : Type}
    (spec : WireStreamSpec Ctrl WitSym WireSym) (p : List PauliSym × List Bool) : Bool :=
  match decode5Bits spec.decWit p.2 with
  | none => false
  | some ws => runWireEngine spec spec.initCtrl p.1 ws [] []

/-! ## 2. Concrete 10-Stack `FinTM2` Implementation of `evalWireVerifier` -/

inductive WireVerStk : Type
  | inp | xRev | xStk | wBitsRev | wBits | wRev | wStk | prev | nextRev | out
  deriving DecidableEq

instance : Fintype WireVerStk where
  elems := {.inp, .xRev, .xStk, .wBitsRev, .wBits, .wRev, .wStk, .prev, .nextRev, .out}
  complete k := by cases k <;> simp

abbrev wireVerΓ (WitSym WireSym : Type) : WireVerStk → Type
  | .inp => PauliSym ⊕ Bool
  | .xRev | .xStk => PauliSym
  | .wBitsRev | .wBits | .out => Bool
  | .wRev | .wStk => WitSym
  | .prev | .nextRev => WireSym

inductive WireVerLbl : Type
  | split | revX | revWBits
  | dec0 | dec1 | dec2 | dec3 | dec4 | revW
  | eng | flipRev
  | clr1 | clr2 | clr3 | clr4 | clr5 | clr6 | clr7 | clr8 | emit | halt
  deriving DecidableEq

instance : Fintype WireVerLbl where
  elems := {.split, .revX, .revWBits, .dec0, .dec1, .dec2, .dec3, .dec4, .revW,
    .eng, .flipRev, .clr1, .clr2, .clr3, .clr4, .clr5, .clr6, .clr7, .clr8, .emit, .halt}
  complete l := by cases l <;> simp

structure WireVerState (Ctrl WitSym WireSym : Type) where
  st : Ctrl
  optIn : Option (PauliSym ⊕ Bool)
  optX : Option PauliSym
  optB : Option Bool
  optW : Option WitSym
  optP : Option WireSym
  optN : Option WireSym
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  res : Bool
  deriving DecidableEq

instance {Ctrl WitSym WireSym : Type} [Fintype Ctrl] [Fintype WitSym] [Fintype WireSym] :
    Fintype (WireVerState Ctrl WitSym WireSym) :=
  Fintype.ofEquiv
    (Ctrl × Option (PauliSym ⊕ Bool) × Option PauliSym × Option Bool ×
      Option WitSym × Option WireSym × Option WireSym ×
      Bool × Bool × Bool × Bool × Bool)
    { toFun := fun ⟨st, oi, ox, ob, ow, op, on_, b0, b1, b2, b3, r⟩ =>
        ⟨st, oi, ox, ob, ow, op, on_, b0, b1, b2, b3, r⟩
      invFun := fun s =>
        ⟨s.st, s.optIn, s.optX, s.optB, s.optW, s.optP, s.optN, s.b0, s.b1, s.b2, s.b3, s.res⟩
      left_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ => rfl }

def wireVerInit {Ctrl WitSym WireSym : Type} (c₀ : Ctrl) : WireVerState Ctrl WitSym WireSym :=
  ⟨c₀, none, none, none, none, none, none, false, false, false, false, false⟩

def mkCtrlState {Ctrl WitSym WireSym : Type} (c₀ st : Ctrl) : WireVerState Ctrl WitSym WireSym :=
  { (wireVerInit c₀) with st := st }

def mkResState {Ctrl WitSym WireSym : Type} (c₀ : Ctrl) (r : Bool) :
    WireVerState Ctrl WitSym WireSym :=
  { (wireVerInit c₀) with res := r }

def applyOutStmt {Ctrl WitSym WireSym : Type} [Inhabited WireSym] (c₀ : Ctrl)
    (getOut : WireVerState Ctrl WitSym WireSym → Option (Ctrl × Option WireSym)) :
    Turing.TM2.Stmt (wireVerΓ WitSym WireSym) WireVerLbl (WireVerState Ctrl WitSym WireSym) :=
  .branch (fun v => (getOut v).isSome)
    (.branch (fun v => match getOut v with | some (_, some _) => true | _ => false)
      (.push .nextRev (fun v => match getOut v with | some (_, some u) => u | _ => default)
        (.load (fun v =>
          let st' := match getOut v with | some (c, _) => c | none => c₀
          mkCtrlState c₀ st')
          (.goto fun _ => .eng)))
      (.load (fun v =>
        let st' := match getOut v with | some (c, _) => c | none => c₀
        mkCtrlState c₀ st')
        (.goto fun _ => .eng)))
    (.load (fun _ => mkResState c₀ false) (.goto fun _ => .clr1))

def wireVerProg {Ctrl WitSym WireSym : Type}
    [Inhabited WitSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym) :
    WireVerLbl →
      Turing.TM2.Stmt (wireVerΓ WitSym WireSym) WireVerLbl (WireVerState Ctrl WitSym WireSym)
  | .split =>
      .pop .inp (fun v o => { v with optIn := o })
        (.branch (fun v => v.optIn.isSome)
          (.branch (fun v => match v.optIn with | some (.inl _) => true | _ => false)
            (.push .xRev (fun v => match v.optIn with | some (.inl a) => a | _ => default)
              (.load (fun _ => wireVerInit spec.initCtrl) (.goto fun _ => .split)))
            (.push .wBitsRev (fun v => match v.optIn with | some (.inr b) => b | _ => false)
              (.load (fun _ => wireVerInit spec.initCtrl) (.goto fun _ => .split))))
          (.load (fun _ => wireVerInit spec.initCtrl) (.goto fun _ => .revX)))
  | .revX =>
      revTransferStmt .xRev .xStk id default
        (fun v => v.optX) (fun v o => { v with optX := o }) .revX .revWBits
  | .revWBits =>
      revTransferStmt .wBitsRev .wBits id false
        (fun v => v.optB) (fun v o => { v with optB := o }) .revWBits .dec0
  | .dec0 =>
      .pop .wBits (fun v o => { v with optB := o })
        (.branch (fun v => v.optB.isSome)
          (.load (fun v => { (wireVerInit spec.initCtrl) with b0 := v.optB.getD false })
            (.goto fun _ => .dec1))
          (.load (fun _ => wireVerInit spec.initCtrl) (.goto fun _ => .revW)))
  | .dec1 =>
      .pop .wBits (fun v o => { v with optB := o })
        (.branch (fun v => v.optB.isSome)
          (.load (fun v => { v with optB := none, b1 := v.optB.getD false })
            (.goto fun _ => .dec2))
          (.load (fun _ => mkResState spec.initCtrl false) (.goto fun _ => .clr1)))
  | .dec2 =>
      .pop .wBits (fun v o => { v with optB := o })
        (.branch (fun v => v.optB.isSome)
          (.load (fun v => { v with optB := none, b2 := v.optB.getD false })
            (.goto fun _ => .dec3))
          (.load (fun _ => mkResState spec.initCtrl false) (.goto fun _ => .clr1)))
  | .dec3 =>
      .pop .wBits (fun v o => { v with optB := o })
        (.branch (fun v => v.optB.isSome)
          (.load (fun v => { v with optB := none, b3 := v.optB.getD false })
            (.goto fun _ => .dec4))
          (.load (fun _ => mkResState spec.initCtrl false) (.goto fun _ => .clr1)))
  | .dec4 =>
      .pop .wBits (fun v o => { v with optB := o })
        (.branch (fun v => v.optB.isSome)
          (.load (fun v =>
            { v with optW := spec.decWit (bits5ToFin32 v.b0 v.b1 v.b2 v.b3 (v.optB.getD false)),
                     optB := none })
            (.branch (fun v => v.optW.isSome)
              (.push .wRev (fun v => v.optW.getD default)
                (.load (fun _ => wireVerInit spec.initCtrl) (.goto fun _ => .dec0)))
              (.load (fun _ => mkResState spec.initCtrl false) (.goto fun _ => .clr1))))
          (.load (fun _ => mkResState spec.initCtrl false) (.goto fun _ => .clr1)))
  | .revW =>
      revTransferStmt .wRev .wStk id default
        (fun v => v.optW) (fun v o => { v with optW := o }) .revW .eng
  | .eng =>
      .pop .wStk (fun v o => { v with optW := o })
        (.branch (fun v => v.optW.isSome)
          (.branch (fun v => spec.opKind v.st (v.optW.getD default) == .reject)
            (.load (fun _ => mkResState spec.initCtrl false) (.goto fun _ => .clr1))
            (.branch (fun v => spec.opKind v.st (v.optW.getD default) == .step)
              (applyOutStmt spec.initCtrl fun v => spec.onStep v.st (v.optW.getD default))
              (.branch (fun v => spec.opKind v.st (v.optW.getD default) == .popX)
                (.pop .xStk (fun v o => { v with optX := o })
                  (applyOutStmt spec.initCtrl fun v =>
                    spec.onPopX v.st (v.optW.getD default) v.optX))
                (.branch (fun v => spec.opKind v.st (v.optW.getD default) == .popPrev)
                  (.pop .prev (fun v o => { v with optP := o })
                    (applyOutStmt spec.initCtrl fun v =>
                      spec.onPopPrev v.st (v.optW.getD default) v.optP))
                  (.branch (fun v => spec.opKind v.st (v.optW.getD default) == .popBoth)
                    (.pop .xStk (fun v o => { v with optX := o })
                      (.pop .prev (fun v o => { v with optP := o })
                        (applyOutStmt spec.initCtrl fun v =>
                          spec.onPopBoth v.st (v.optW.getD default) v.optX v.optP)))
                    -- `.flip`
                    (.pop .prev (fun v o => { v with optP := o })
                      (.branch (fun v => v.optP.isNone &&
                          (spec.onFlip v.st (v.optW.getD default)).isSome)
                        (.load (fun v =>
                          let st' := (spec.onFlip v.st (v.optW.getD default)).getD spec.initCtrl
                          mkCtrlState spec.initCtrl st')
                          (.goto fun _ => .flipRev))
                        (.load (fun _ => mkResState spec.initCtrl false)
                          (.goto fun _ => .clr1)))))))))
          -- EOF on `wStk`: verify `prev`, `nextRev`, and `xStk` are all empty and `acceptEOF`
          (.pop .prev (fun v o => { v with optP := o })
            (.pop .nextRev (fun v o => { v with optN := o })
              (.pop .xStk (fun v o => { v with optX := o })
                (.load (fun v =>
                  mkResState spec.initCtrl
                    (spec.acceptEOF v.st && v.optX.isNone && v.optP.isNone && v.optN.isNone))
                  (.goto fun _ => .clr1))))))
  | .flipRev =>
      revTransferStmt .nextRev .prev id default
        (fun v => v.optP) (fun v o => { v with optP := o }) .flipRev .eng
  | .clr1 =>
      clearStackStmt .xRev (fun v => v.optX) (fun v o => { v with optX := o }) .clr1 .clr2
  | .clr2 =>
      clearStackStmt .xStk (fun v => v.optX) (fun v o => { v with optX := o }) .clr2 .clr3
  | .clr3 =>
      clearStackStmt .wBitsRev (fun v => v.optB) (fun v o => { v with optB := o }) .clr3 .clr4
  | .clr4 =>
      clearStackStmt .wBits (fun v => v.optB) (fun v o => { v with optB := o }) .clr4 .clr5
  | .clr5 =>
      clearStackStmt .wRev (fun v => v.optW) (fun v o => { v with optW := o }) .clr5 .clr6
  | .clr6 =>
      clearStackStmt .wStk (fun v => v.optW) (fun v o => { v with optW := o }) .clr6 .clr7
  | .clr7 =>
      clearStackStmt .prev (fun v => v.optP) (fun v o => { v with optP := o }) .clr7 .clr8
  | .clr8 =>
      clearStackStmt .nextRev (fun v => v.optP) (fun v o => { v with optP := o }) .clr8 .emit
  | .emit =>
      .push .out (fun v => v.res)
        (.load (fun _ => wireVerInit spec.initCtrl) (.goto fun _ => .halt))
  | .halt => .halt

abbrev wireVerFinTM2 {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym) : FinTM2 where
  K := WireVerStk
  k₀ := .inp
  k₁ := .out
  Γ := wireVerΓ WitSym WireSym
  Λ := WireVerLbl
  main := .split
  σ := WireVerState Ctrl WitSym WireSym
  initialState := wireVerInit spec.initCtrl
  m := wireVerProg spec

/-! ## 3. Phase Evaluation Lemmas and `TM2ComputableInPolyTime` Proof -/

lemma iter_trans {α : Type*} (f : α → Option α) {a b c : α} {m n : ℕ}
    (h1 : (flip bind f)^[m] (some a) = some b)
    (h2 : (flip bind f)^[n] (some b) = some c) :
    (flip bind f)^[n + m] (some a) = some c := by
  rw [Function.iterate_add_apply, h1, h2]

lemma step_to_iter {α : Type*} (f : α → Option α) {a b : α}
    (h : f a = some b) : (flip bind f)^[1] (some a) = some b := h

lemma wireVer_clr_evals {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (r : Bool) (S : ∀ k, List (wireVerΓ WitSym WireSym k))
    (hinp : S .inp = []) (hout : S .out = []) :
    ∃ n : ℕ,
      n ≤ (S .xRev).length + (S .xStk).length + (S .wBitsRev).length + (S .wBits).length +
          (S .wRev).length + (S .wStk).length + (S .prev).length + (S .nextRev).length + 10 ∧
      (flip bind (Turing.TM2.step (wireVerFinTM2 spec).m))^[n]
        (some ⟨some .clr1, mkResState spec.initCtrl r, S⟩) =
        some (haltList (wireVerFinTM2 spec)
          ((encodeBool r).map (Equiv.refl Bool).invFun)) := by
  let M := wireVerFinTM2 spec
  let v₀ := mkResState (WitSym := WitSym) (WireSym := WireSym) spec.initCtrl r
  have c1 := clearStack_evals M.m .xRev (fun u => u.optX) (fun u o => { u with optX := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr1 .clr2 rfl (S .xRev) v₀ S rfl rfl
  let S1 := Function.update S .xRev []
  have c2 := clearStack_evals M.m .xStk (fun u => u.optX) (fun u o => { u with optX := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr2 .clr3 rfl (S .xStk) v₀ S1 rfl (by simp [S1])
  let S2 := Function.update S1 .xStk []
  have c3 := clearStack_evals M.m .wBitsRev (fun u => u.optB) (fun u o => { u with optB := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr3 .clr4 rfl (S .wBitsRev) v₀ S2 rfl (by simp [S2, S1])
  let S3 := Function.update S2 .wBitsRev []
  have c4 := clearStack_evals M.m .wBits (fun u => u.optB) (fun u o => { u with optB := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr4 .clr5 rfl (S .wBits) v₀ S3 rfl (by simp [S3, S2, S1])
  let S4 := Function.update S3 .wBits []
  have c5 := clearStack_evals M.m .wRev (fun u => u.optW) (fun u o => { u with optW := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr5 .clr6 rfl (S .wRev) v₀ S4 rfl (by simp [S4, S3, S2, S1])
  let S5 := Function.update S4 .wRev []
  have c6 := clearStack_evals M.m .wStk (fun u => u.optW) (fun u o => { u with optW := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr6 .clr7 rfl (S .wStk) v₀ S5 rfl (by simp [S5, S4, S3, S2, S1])
  let S6 := Function.update S5 .wStk []
  have c7 := clearStack_evals M.m .prev (fun u => u.optP) (fun u o => { u with optP := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr7 .clr8 rfl (S .prev) v₀ S6 rfl (by simp [S6, S5, S4, S3, S2, S1])
  let S7 := Function.update S6 .prev []
  have c8 := clearStack_evals M.m .nextRev (fun u => u.optP) (fun u o => { u with optP := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) .clr8 .emit rfl (S .nextRev) v₀ S7 rfl (by simp [S7, S6, S5, S4, S3, S2, S1])
  let S8 := Function.update S7 .nextRev []
  let S9 := Function.update S8 .out [r]
  have hemit : Turing.TM2.step M.m ⟨some .emit, v₀, S8⟩ =
      some ⟨some .halt, wireVerInit spec.initCtrl, S9⟩ := by
    change some (Turing.TM2.stepAux (wireVerProg spec .emit) v₀ S8) = _
    have hS8_out : S8 .out = [] := by
      simp [S8, S7, S6, S5, S4, S3, S2, S1, hout]
    simp [wireVerProg, Turing.TM2.stepAux, v₀, mkResState, S9, hS8_out]
  have hhalt : Turing.TM2.step M.m ⟨some .halt, wireVerInit spec.initCtrl, S9⟩ =
      some (haltList M ((encodeBool r).map (Equiv.refl Bool).invFun)) := by
    change some (Turing.TM2.stepAux (wireVerProg spec .halt) (wireVerInit spec.initCtrl) S9) = _
    simp only [wireVerProg, Turing.TM2.stepAux, haltList]
    congr 2
    funext k
    cases k <;> simp [S9, S8, S7, S6, S5, S4, S3, S2, S1, M, wireVerFinTM2,
      Function.update, hinp, encodeBool]
  have hall := iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _
    (iter_trans _ (iter_trans _ (iter_trans _ c1 c2) c3) c4) c5) c6) c7) c8)
    (iter_trans _ (step_to_iter _ hemit) (step_to_iter _ hhalt))
  exact ⟨_, by omega, hall⟩

lemma wireVer_split_evals {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (inp : List (PauliSym ⊕ Bool)) (S : ∀ k, List (wireVerΓ WitSym WireSym k))
    (h0 : S .inp = inp) :
    (flip bind (Turing.TM2.step (wireVerFinTM2 spec).m))^[inp.length + 1]
      (some ⟨some .split, wireVerInit spec.initCtrl, S⟩) =
      some ⟨some .revX, wireVerInit spec.initCtrl,
        Function.update
          (Function.update (Function.update S .inp []) .xRev
            ((inp.filterMap Sum.getLeft?).reverse ++ S .xRev))
          .wBitsRev ((inp.filterMap Sum.getRight?).reverse ++ S .wBitsRev)⟩ := by
  induction inp generalizing S with
  | nil =>
      simp only [List.length_nil, Nat.zero_add, Function.iterate_one, flip_bind_some]
      change some (Turing.TM2.stepAux (wireVerProg spec .split) (wireVerInit spec.initCtrl) S) = _
      simp only [wireVerProg, Turing.TM2.stepAux, h0, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond]
      congr 2; funext k; cases k <;> simp [Function.update]
  | cons tok rest ih =>
      rw [List.length_cons, show rest.length + 1 + 1 = (rest.length + 1) + 1 by omega,
        Function.iterate_succ_apply, flip_bind_some]
      cases tok with
      | inl a =>
          let S' := Function.update (Function.update S .inp rest) .xRev (a :: S .xRev)
          have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
              ⟨some .split, wireVerInit spec.initCtrl, S⟩ =
              some ⟨some .split, wireVerInit spec.initCtrl, S'⟩ := by
            change some (Turing.TM2.stepAux (wireVerProg spec .split)
              (wireVerInit spec.initCtrl) S) = _
            simp [wireVerProg, Turing.TM2.stepAux, h0, S']
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k
          cases k <;> simp [S', Function.update, List.filterMap_cons, Sum.getLeft?, Sum.getRight?,
            List.reverse_cons, List.append_assoc]
      | inr b =>
          let S' := Function.update (Function.update S .inp rest) .wBitsRev (b :: S .wBitsRev)
          have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
              ⟨some .split, wireVerInit spec.initCtrl, S⟩ =
              some ⟨some .split, wireVerInit spec.initCtrl, S'⟩ := by
            change some (Turing.TM2.stepAux (wireVerProg spec .split)
              (wireVerInit spec.initCtrl) S) = _
            simp [wireVerProg, Turing.TM2.stepAux, h0, S']
          rw [hstep, ih S' (by simp [S'])]
          congr 2; funext k
          cases k <;> simp [S', Function.update, List.filterMap_cons, Sum.getLeft?, Sum.getRight?,
            List.reverse_cons, List.append_assoc]

lemma wireVer_dec_evals {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym) :
    ∀ (wb : List Bool) (S : ∀ k, List (wireVerΓ WitSym WireSym k)),
      S .wBits = wb →
      match decode5Bits spec.decWit wb with
      | some ws =>
          ∃ n : ℕ, n ≤ wb.length + 1 ∧
            (flip bind (Turing.TM2.step (wireVerFinTM2 spec).m))^[n]
              (some ⟨some .dec0, wireVerInit spec.initCtrl, S⟩) =
              some ⟨some .revW, wireVerInit spec.initCtrl,
                Function.update (Function.update S .wBits []) .wRev (ws.reverse ++ S .wRev)⟩
      | none =>
          ∃ (n : ℕ) (S' : ∀ k, List (wireVerΓ WitSym WireSym k)),
            n ≤ wb.length + 1 ∧
            (∀ k, k ≠ .wBits → k ≠ .wRev → S' k = S k) ∧
            (S' .wBits).length + (S' .wRev).length ≤ wb.length + (S .wRev).length ∧
            (flip bind (Turing.TM2.step (wireVerFinTM2 spec).m))^[n]
              (some ⟨some .dec0, wireVerInit spec.initCtrl, S⟩) =
              some ⟨some .clr1, mkResState spec.initCtrl false, S'⟩
  | [], S, hwb => by
      simp only [decode5Bits]
      refine ⟨1, by simp, ?_⟩
      change Turing.TM2.step (wireVerFinTM2 spec).m ⟨some .dec0, wireVerInit spec.initCtrl, S⟩ = _
      change some (Turing.TM2.stepAux (wireVerProg spec .dec0) (wireVerInit spec.initCtrl) S) = _
      simp only [wireVerProg, Turing.TM2.stepAux, hwb, List.head?_nil, List.tail_nil,
        Option.isSome_none, cond]
      congr 2; funext k; cases k <;> simp [Function.update]
  | [b₀], S, hwb => by
      simp only [decode5Bits]
      let S1 := Function.update S .wBits []
      have s1 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec0, wireVerInit spec.initCtrl, S⟩ =
          some ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec0) (wireVerInit spec.initCtrl) S) = _
        simp [wireVerProg, Turing.TM2.stepAux, hwb, S1]
      have s2 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ =
          some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec1) _ S1) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit, mkResState]
        simp [S1]
      refine ⟨2, S1, by simp, fun k h1 _ => by simp [S1, h1], by simp [S1], ?_⟩
      exact iter_trans _ (step_to_iter _ s1) (step_to_iter _ s2)
  | [b₀, b₁], S, hwb => by
      simp only [decode5Bits]
      let S1 := Function.update S .wBits [b₁]
      let S2 := Function.update S1 .wBits []
      have s1 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec0, wireVerInit spec.initCtrl, S⟩ =
          some ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec0) (wireVerInit spec.initCtrl) S) = _
        simp [wireVerProg, Turing.TM2.stepAux, hwb, S1]
      have s2 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ =
          some ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec1) _ S1) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S1, S2]
      have s3 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ =
          some ⟨some .clr1, mkResState spec.initCtrl false, S2⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec2) _ S2) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit, mkResState]
        simp [S2]
      refine ⟨3, S2, by simp, fun k h1 _ => by simp [S2, S1, h1], by simp [S2, S1], ?_⟩
      exact iter_trans _ (iter_trans _ (step_to_iter _ s1) (step_to_iter _ s2)) (step_to_iter _ s3)
  | [b₀, b₁, b₂], S, hwb => by
      simp only [decode5Bits]
      let S1 := Function.update S .wBits [b₁, b₂]
      let S2 := Function.update S1 .wBits [b₂]
      let S3 := Function.update S2 .wBits []
      have s1 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec0, wireVerInit spec.initCtrl, S⟩ =
          some ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec0) (wireVerInit spec.initCtrl) S) = _
        simp [wireVerProg, Turing.TM2.stepAux, hwb, S1]
      have s2 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ =
          some ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec1) _ S1) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S1, S2]
      have s3 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ =
          some ⟨some .dec3, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂ }, S3⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec2) _ S2) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S2, S3]
      have s4 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec3, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂ }, S3⟩ =
          some ⟨some .clr1, mkResState spec.initCtrl false, S3⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec3) _ S3) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit, mkResState]
        simp [S3]
      refine ⟨4, S3, by simp, fun k h1 _ => by simp [S3, S2, S1, h1], by simp [S3, S2, S1], ?_⟩
      exact iter_trans _ (iter_trans _ (iter_trans _ (step_to_iter _ s1) (step_to_iter _ s2))
        (step_to_iter _ s3)) (step_to_iter _ s4)
  | [b₀, b₁, b₂, b₃], S, hwb => by
      simp only [decode5Bits]
      let S1 := Function.update S .wBits [b₁, b₂, b₃]
      let S2 := Function.update S1 .wBits [b₂, b₃]
      let S3 := Function.update S2 .wBits [b₃]
      let S4 := Function.update S3 .wBits []
      have s1 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec0, wireVerInit spec.initCtrl, S⟩ =
          some ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec0) (wireVerInit spec.initCtrl) S) = _
        simp [wireVerProg, Turing.TM2.stepAux, hwb, S1]
      have s2 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ =
          some ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec1) _ S1) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S1, S2]
      have s3 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ =
          some ⟨some .dec3, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂ }, S3⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec2) _ S2) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S2, S3]
      have s4 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec3, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂ }, S3⟩ =
          some ⟨some .dec4,
            { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂, b3 := b₃ }, S4⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec3) _ S3) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S3, S4]
      have s5 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec4,
            { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂, b3 := b₃ }, S4⟩ =
          some ⟨some .clr1, mkResState spec.initCtrl false, S4⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec4) _ S4) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit, mkResState]
        simp [S4]
      refine ⟨5, S4, by simp, fun k h1 _ => by simp [S4, S3, S2, S1, h1],
        by simp [S4, S3, S2, S1], ?_⟩
      exact iter_trans _ (iter_trans _ (iter_trans _ (iter_trans _ (step_to_iter _ s1)
        (step_to_iter _ s2)) (step_to_iter _ s3)) (step_to_iter _ s4)) (step_to_iter _ s5)
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: rest, S, hwb => by
      let S1 := Function.update S .wBits (b₁ :: b₂ :: b₃ :: b₄ :: rest)
      let S2 := Function.update S1 .wBits (b₂ :: b₃ :: b₄ :: rest)
      let S3 := Function.update S2 .wBits (b₃ :: b₄ :: rest)
      let S4 := Function.update S3 .wBits (b₄ :: rest)
      have s1 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec0, wireVerInit spec.initCtrl, S⟩ =
          some ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec0) (wireVerInit spec.initCtrl) S) = _
        simp [wireVerProg, Turing.TM2.stepAux, hwb, S1]
      have s2 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec1, { (wireVerInit spec.initCtrl) with b0 := b₀ }, S1⟩ =
          some ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec1) _ S1) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S1, S2]
      have s3 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec2, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁ }, S2⟩ =
          some ⟨some .dec3, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂ }, S3⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec2) _ S2) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S2, S3]
      have s4 : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .dec3, { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂ }, S3⟩ =
          some ⟨some .dec4,
            { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂, b3 := b₃ }, S4⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .dec3) _ S3) = _
        dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
        simp [S3, S4]
      have hpre := iter_trans _ (iter_trans _ (iter_trans _ (step_to_iter _ s1)
        (step_to_iter _ s2)) (step_to_iter _ s3)) (step_to_iter _ s4)
      cases hsym : spec.decWit (bits5ToFin32 b₀ b₁ b₂ b₃ b₄) with
      | none =>
          simp only [decode5Bits, hsym]
          let S5 := Function.update S4 .wBits rest
          have s5 : Turing.TM2.step (wireVerFinTM2 spec).m
              ⟨some .dec4,
                { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂, b3 := b₃ }, S4⟩ =
              some ⟨some .clr1, mkResState spec.initCtrl false, S5⟩ := by
            change some (Turing.TM2.stepAux (wireVerProg spec .dec4) _ S4) = _
            dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit, mkResState]
            simp [S4, S5, hsym]
          refine ⟨5, S5, by simp, fun k h1 _ => by simp [S5, S4, S3, S2, S1, h1],
            by simp [S5, S4, S3, S2, S1]; omega, iter_trans _ hpre (step_to_iter _ s5)⟩
      | some sym =>
          let S5 := Function.update (Function.update S4 .wBits rest) .wRev (sym :: S .wRev)
          have s5 : Turing.TM2.step (wireVerFinTM2 spec).m
              ⟨some .dec4,
                { (wireVerInit spec.initCtrl) with b0 := b₀, b1 := b₁, b2 := b₂, b3 := b₃ }, S4⟩ =
              some ⟨some .dec0, wireVerInit spec.initCtrl, S5⟩ := by
            change some (Turing.TM2.stepAux (wireVerProg spec .dec4) _ S4) = _
            dsimp [wireVerProg, Turing.TM2.stepAux, wireVerInit]
            simp [S5, S4, S3, S2, S1, hsym]
          have hpre5 := iter_trans _ hpre (step_to_iter _ s5)
          have ih := wireVer_dec_evals spec rest S5 (by simp [S5])
          cases hrest : decode5Bits spec.decWit rest with
          | none =>
              rw [hrest] at ih
              simp only [decode5Bits, hsym, hrest]
              rcases ih with ⟨nr, S', hnr, hpres, hlen, hrun⟩
              refine ⟨nr + 5, S', by simp; omega, fun k h1 h2 => ?_, ?_, iter_trans _ hpre5 hrun⟩
              · rw [hpres k h1 h2]; simp [S5, S4, S3, S2, S1, h1, h2]
              · have hS5_wr : (S5 .wRev).length = (S .wRev).length + 1 := by simp [S5]
                rw [hS5_wr] at hlen
                simp only [List.length_cons]
                omega
          | some ss =>
              rw [hrest] at ih
              simp only [decode5Bits, hsym, hrest]
              rcases ih with ⟨nr, hnr, hrun⟩
              refine ⟨nr + 5, by simp; omega, ?_⟩
              have hall := iter_trans _ hpre5 hrun
              rw [hall]
              congr 2; funext k
              cases k <;> simp [S5, S4, S3, S2, S1, Function.update, List.reverse_cons,
                List.append_assoc]

lemma decode5Bits_length_le {WitSym : Type} (dec : Fin 32 → Option WitSym) :
    ∀ (wb : List Bool) (ws : List WitSym),
      decode5Bits dec wb = some ws → ws.length ≤ wb.length
  | [], ws, h => by simp [decode5Bits] at h; subst h; simp
  | [_], _, h => by simp [decode5Bits] at h
  | [_, _], _, h => by simp [decode5Bits] at h
  | [_, _, _], _, h => by simp [decode5Bits] at h
  | [_, _, _, _], _, h => by simp [decode5Bits] at h
  | b₀ :: b₁ :: b₂ :: b₃ :: b₄ :: rest, ws, h => by
      simp only [decode5Bits] at h
      cases h1 : dec (bits5ToFin32 b₀ b₁ b₂ b₃ b₄) <;>
        cases h2 : decode5Bits dec rest <;> simp [h1, h2] at h
      subst h
      have hrec := decode5Bits_length_le dec rest _ h2
      simp; omega

private lemma stepAux_applyOutStmt {Ctrl WitSym WireSym : Type} [Inhabited WireSym]
    (c₀ : Ctrl) (getOut : WireVerState Ctrl WitSym WireSym → Option (Ctrl × Option WireSym))
    (v : WireVerState Ctrl WitSym WireSym) (S : ∀ k, List (wireVerΓ WitSym WireSym k)) :
    Turing.TM2.stepAux (applyOutStmt c₀ getOut) v S =
      match getOut v with
      | none => ⟨some .clr1, mkResState c₀ false, S⟩
      | some (st', none) => ⟨some .eng, mkCtrlState c₀ st', S⟩
      | some (st', some u) =>
          ⟨some .eng, mkCtrlState c₀ st', Function.update S .nextRev (u :: S .nextRev)⟩ := by
  unfold applyOutStmt
  cases h : getOut v with
  | none => simp [Turing.TM2.stepAux, h]
  | some p =>
      rcases p with ⟨st', emit⟩
      cases emit <;> simp [Turing.TM2.stepAux, h]

lemma wireVer_eng_evals {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym) :
    ∀ (ws : List WitSym) (st : Ctrl) (xs : List PauliSym)
      (prev nextRev : List WireSym) (S : ∀ k, List (wireVerΓ WitSym WireSym k)),
      S .xStk = xs → S .wStk = ws → S .prev = prev → S .nextRev = nextRev →
      ∃ (n : ℕ) (S' : ∀ k, List (wireVerΓ WitSym WireSym k)),
        n ≤ (ws.length + 1) * (nextRev.length + ws.length + 2) ∧
        (∀ k, k ≠ .xStk → k ≠ .wStk → k ≠ .prev → k ≠ .nextRev → S' k = S k) ∧
        (S' .xStk).length ≤ xs.length ∧
        (S' .wStk).length ≤ ws.length ∧
        (S' .prev).length + (S' .nextRev).length ≤ prev.length + nextRev.length + ws.length ∧
        (flip bind (Turing.TM2.step (wireVerFinTM2 spec).m))^[n]
          (some ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩) =
          some ⟨some .clr1,
            mkResState spec.initCtrl (runWireEngine spec st xs ws prev nextRev), S'⟩
  | [], st, xs, prev, nextRev, S, hxs, hws, hpr, hnr => by
      let S' := Function.update
        (Function.update (Function.update (Function.update S .wStk []) .prev prev.tail)
          .nextRev nextRev.tail) .xStk xs.tail
      have hres_eq :
          (spec.acceptEOF st && xs.head?.isNone && prev.head?.isNone && nextRev.head?.isNone) =
            runWireEngine spec st xs [] prev nextRev := by
        cases prev <;> cases nextRev <;> cases xs <;> simp [runWireEngine]
      have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
          ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
          some ⟨some .clr1,
            mkResState spec.initCtrl (runWireEngine spec st xs [] prev nextRev), S'⟩ := by
        change some (Turing.TM2.stepAux (wireVerProg spec .eng)
          (mkCtrlState spec.initCtrl st) S) = _
        have hS1_pr : Function.update S .wStk [] .prev = prev := by simp [hpr]
        have hS2_nr : Function.update (Function.update S .wStk []) .prev prev.tail .nextRev =
            nextRev := by simp [hnr]
        have hS3_xs :
            Function.update (Function.update (Function.update S .wStk []) .prev prev.tail)
              .nextRev nextRev.tail .xStk = xs := by simp [hxs]
        simp only [wireVerProg, Turing.TM2.stepAux, hws, List.head?_nil, List.tail_nil,
          Option.isSome_none, cond, hS1_pr, hS2_nr, hS3_xs]
        have hv : (mkCtrlState (WitSym := WitSym) (WireSym := WireSym) spec.initCtrl st).st = st :=
          rfl
        rw [hv, hres_eq]
      refine ⟨1, S', by simp only [List.length_nil, Nat.zero_add]; omega,
        fun k h1 h2 h3 h4 => by simp [S', h1, h2, h3, h4],
        by simp [S'],
        by simp [S'],
        by simp [S']; omega,
        step_to_iter _ hstep⟩
  | w :: rest, st, xs, prev, nextRev, S, hxs, hws, hpr, hnr => by
      have hlen_step : ∀ (nrLen : ℕ), nrLen ≤ nextRev.length + 1 →
          (rest.length + 1) * (nrLen + rest.length + 2) + 1 ≤
            (rest.length + 1 + 1) * (nextRev.length + (rest.length + 1) + 2) := by
        intro nrLen hle
        have h1 : (rest.length + 1) * (nrLen + rest.length + 2) ≤
            (rest.length + 1) * (nextRev.length + (rest.length + 1) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        nlinarith
      have h1le : 1 ≤ ((w :: rest).length + 1) * (nextRev.length + (w :: rest).length + 2) := by
        simp only [List.length_cons]; nlinarith
      cases hkind : spec.opKind st w with
      | reject =>
          let S1 := Function.update S .wStk rest
          have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
              ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
              some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
            change some (Turing.TM2.stepAux (wireVerProg spec .eng)
              (mkCtrlState spec.initCtrl st) S) = _
            simp [wireVerProg, Turing.TM2.stepAux, hws, mkCtrlState, hkind, S1]
          refine ⟨1, S1, h1le,
            fun k _ h2 _ _ => by simp [S1, h2],
            by simp [S1, hxs], by simp [S1], by simp [S1, hpr, hnr], ?_⟩
          simpa [runWireEngine, hkind] using step_to_iter _ hstep
      | step =>
          let S1 := Function.update S .wStk rest
          cases hout : spec.onStep st w with
          | none =>
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                simp [wireVerProg, Turing.TM2.stepAux, hws, mkCtrlState, hkind,
                  stepAux_applyOutStmt, hout, S1]
              refine ⟨1, S1, h1le,
                fun k _ h2 _ _ => by simp [S1, h2],
                by simp [S1, hxs], by simp [S1], by simp [S1, hpr, hnr], ?_⟩
              simpa [runWireEngine, hkind, hout] using step_to_iter _ hstep
          | some p =>
              rcases p with ⟨st', emit⟩
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              let S2 := match emit with
                | some u => Function.update S1 .nextRev (u :: nextRev)
                | none => S1
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .eng, mkCtrlState spec.initCtrl st', S2⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                cases emit <;>
                  simp [wireVerProg, Turing.TM2.stepAux, hws, mkCtrlState, hkind,
                    stepAux_applyOutStmt, hout, S1, S2, hnr]
              have hnr_len : nr.length ≤ nextRev.length + 1 := by cases emit <;> simp [nr]
              rcases wireVer_eng_evals spec rest st' xs prev nr S2
                (by cases emit <;> simp [S2, S1, hxs])
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1, hpr])
                (by cases emit <;> simp [S2, S1, hnr, nr])
                with ⟨n2, S', hn2, hpres, hxl, hwl, hpnl, hrun⟩
              refine ⟨n2 + 1, S', ?_, fun k h1 h2 h3 h4 => ?_, hxl,
                by simp only [List.length_cons]; omega, ?_, ?_⟩
              · have hb := hlen_step nr.length hnr_len; simp only [List.length_cons]; omega
              · rw [hpres k h1 h2 h3 h4]; cases emit <;> simp [S2, S1, h2, h4]
              · simp only [List.length_cons]; omega
              · simpa [runWireEngine, hkind, hout, nr] using
                  iter_trans _ (step_to_iter _ hstep) hrun
      | popX =>
          let S1 := Function.update (Function.update S .wStk rest) .xStk xs.tail
          cases hout : spec.onPopX st w xs.head? with
          | none =>
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                simp [wireVerProg, Turing.TM2.stepAux, hws, hxs, mkCtrlState, hkind,
                  stepAux_applyOutStmt, hout, S1]
              refine ⟨1, S1, h1le,
                fun k h1 h2 _ _ => by simp [S1, h1, h2],
                by simp [S1],
                by simp [S1], by simp [S1, hpr, hnr], ?_⟩
              simpa [runWireEngine, hkind, hout] using step_to_iter _ hstep
          | some p =>
              rcases p with ⟨st', emit⟩
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              let S2 := match emit with
                | some u => Function.update S1 .nextRev (u :: nextRev)
                | none => S1
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .eng, mkCtrlState spec.initCtrl st', S2⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                cases emit <;>
                  simp [wireVerProg, Turing.TM2.stepAux, hws, hxs, mkCtrlState, hkind,
                    stepAux_applyOutStmt, hout, S1, S2, hnr]
              have hnr_len : nr.length ≤ nextRev.length + 1 := by cases emit <;> simp [nr]
              rcases wireVer_eng_evals spec rest st' xs.tail prev nr S2
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1, hpr])
                (by cases emit <;> simp [S2, S1, hnr, nr])
                with ⟨n2, S', hn2, hpres, hxl, hwl, hpnl, hrun⟩
              have hx_tail : xs.tail.length ≤ xs.length := by simp
              refine ⟨n2 + 1, S', ?_, fun k h1 h2 h3 h4 => ?_, by omega,
                by simp only [List.length_cons]; omega, ?_, ?_⟩
              · have hb := hlen_step nr.length hnr_len; simp only [List.length_cons]; omega
              · rw [hpres k h1 h2 h3 h4]; cases emit <;> simp [S2, S1, h1, h2, h4]
              · simp only [List.length_cons]; omega
              · simpa [runWireEngine, hkind, hout, nr] using
                  iter_trans _ (step_to_iter _ hstep) hrun
      | popPrev =>
          let S1 := Function.update (Function.update S .wStk rest) .prev prev.tail
          cases hout : spec.onPopPrev st w prev.head? with
          | none =>
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                simp [wireVerProg, Turing.TM2.stepAux, hws, hpr, mkCtrlState, hkind,
                  stepAux_applyOutStmt, hout, S1]
              refine ⟨1, S1, h1le,
                fun k _ h2 h3 _ => by simp [S1, h2, h3],
                by simp [S1, hxs], by simp [S1],
                by simp [S1, hnr]; omega, ?_⟩
              simpa [runWireEngine, hkind, hout] using step_to_iter _ hstep
          | some p =>
              rcases p with ⟨st', emit⟩
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              let S2 := match emit with
                | some u => Function.update S1 .nextRev (u :: nextRev)
                | none => S1
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .eng, mkCtrlState spec.initCtrl st', S2⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                cases emit <;>
                  simp [wireVerProg, Turing.TM2.stepAux, hws, hpr, mkCtrlState, hkind,
                    stepAux_applyOutStmt, hout, S1, S2, hnr]
              have hnr_len : nr.length ≤ nextRev.length + 1 := by cases emit <;> simp [nr]
              rcases wireVer_eng_evals spec rest st' xs prev.tail nr S2
                (by cases emit <;> simp [S2, S1, hxs])
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1, hnr, nr])
                with ⟨n2, S', hn2, hpres, hxl, hwl, hpnl, hrun⟩
              have hp_tail : prev.tail.length ≤ prev.length := by simp
              refine ⟨n2 + 1, S', ?_, fun k h1 h2 h3 h4 => ?_, hxl,
                by simp only [List.length_cons]; omega, ?_, ?_⟩
              · have hb := hlen_step nr.length hnr_len; simp only [List.length_cons]; omega
              · rw [hpres k h1 h2 h3 h4]; cases emit <;> simp [S2, S1, h2, h3, h4]
              · simp only [List.length_cons]; omega
              · simpa [runWireEngine, hkind, hout, nr] using
                  iter_trans _ (step_to_iter _ hstep) hrun
      | popBoth =>
          let S1 := Function.update
            (Function.update (Function.update S .wStk rest) .xStk xs.tail) .prev prev.tail
          cases hout : spec.onPopBoth st w xs.head? prev.head? with
          | none =>
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                simp [wireVerProg, Turing.TM2.stepAux, hws, hxs, hpr, mkCtrlState, hkind,
                  stepAux_applyOutStmt, hout, S1]
              refine ⟨1, S1, h1le,
                fun k h1 h2 h3 _ => by simp [S1, h1, h2, h3],
                by simp [S1],
                by simp [S1], by simp [S1, hnr]; omega, ?_⟩
              simpa [runWireEngine, hkind, hout] using step_to_iter _ hstep
          | some p =>
              rcases p with ⟨st', emit⟩
              let nr := match emit with | some u => u :: nextRev | none => nextRev
              let S2 := match emit with
                | some u => Function.update S1 .nextRev (u :: nextRev)
                | none => S1
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .eng, mkCtrlState spec.initCtrl st', S2⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                cases emit <;>
                  simp [wireVerProg, Turing.TM2.stepAux, hws, hxs, hpr, mkCtrlState, hkind,
                    stepAux_applyOutStmt, hout, S1, S2, hnr]
              have hnr_len : nr.length ≤ nextRev.length + 1 := by cases emit <;> simp [nr]
              rcases wireVer_eng_evals spec rest st' xs.tail prev.tail nr S2
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1])
                (by cases emit <;> simp [S2, S1, hnr, nr])
                with ⟨n2, S', hn2, hpres, hxl, hwl, hpnl, hrun⟩
              have hx_tail : xs.tail.length ≤ xs.length := by simp
              have hp_tail : prev.tail.length ≤ prev.length := by simp
              refine ⟨n2 + 1, S', ?_, fun k h1 h2 h3 h4 => ?_, by omega,
                by simp only [List.length_cons]; omega, ?_, ?_⟩
              · have hb := hlen_step nr.length hnr_len; simp only [List.length_cons]; omega
              · rw [hpres k h1 h2 h3 h4]; cases emit <;> simp [S2, S1, h1, h2, h3, h4]
              · simp only [List.length_cons]; omega
              · simpa [runWireEngine, hkind, hout, nr] using
                  iter_trans _ (step_to_iter _ hstep) hrun
      | flip =>
          let S1 := Function.update (Function.update S .wStk rest) .prev prev.tail
          cases prev with
          | cons p0 pt =>
              have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                  ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                  some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
                change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                  (mkCtrlState spec.initCtrl st) S) = _
                simp [wireVerProg, Turing.TM2.stepAux, hws, hpr, mkCtrlState, hkind, S1]
              refine ⟨1, S1, h1le,
                fun k _ h2 h3 _ => by simp [S1, h2, h3],
                by simp [S1, hxs], by simp [S1], by simp [S1, hnr]; omega, ?_⟩
              simpa [runWireEngine, hkind] using step_to_iter _ hstep
          | nil =>
              cases hfl : spec.onFlip st w with
              | none =>
                  have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                      ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                      some ⟨some .clr1, mkResState spec.initCtrl false, S1⟩ := by
                    change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                      (mkCtrlState spec.initCtrl st) S) = _
                    simp [wireVerProg, Turing.TM2.stepAux, hws, hpr, mkCtrlState, hkind, hfl, S1]
                  refine ⟨1, S1, h1le,
                    fun k _ h2 h3 _ => by simp [S1, h2, h3],
                    by simp [S1, hxs], by simp [S1], by simp [S1, hnr], ?_⟩
                  simpa [runWireEngine, hkind, hfl] using step_to_iter _ hstep
              | some st' =>
                  have hstep : Turing.TM2.step (wireVerFinTM2 spec).m
                      ⟨some .eng, mkCtrlState spec.initCtrl st, S⟩ =
                      some ⟨some .flipRev, mkCtrlState spec.initCtrl st', S1⟩ := by
                    change some (Turing.TM2.stepAux (wireVerProg spec .eng)
                      (mkCtrlState spec.initCtrl st) S) = _
                    simp [wireVerProg, Turing.TM2.stepAux, hws, hpr, mkCtrlState, hkind, hfl, S1]
                  have hrev := revTransfer_evals (wireVerFinTM2 spec).m .nextRev .prev
                    (by intro h; cases h) id default
                    (fun u => u.optP) (fun u o => { u with optP := o })
                    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
                    .flipRev .eng rfl nextRev (mkCtrlState spec.initCtrl st') S1 rfl
                    (by simp [S1, hnr])
                  have hS1_pr : S1 .prev = [] := by simp [S1]
                  rw [hS1_pr, List.append_nil, List.map_id] at hrev
                  let S2 := Function.update (Function.update S1 .nextRev []) .prev nextRev.reverse
                  rcases wireVer_eng_evals spec rest st' xs nextRev.reverse [] S2
                    (by simp [S2, S1, hxs])
                    (by simp [S2, S1])
                    (by simp [S2])
                    (by simp [S2])
                    with ⟨n2, S', hn2, hpres, hxl, hwl, hpnl, hrun⟩
                  have hall := iter_trans _ (iter_trans _ (step_to_iter _ hstep) hrev) hrun
                  refine ⟨n2 + ((nextRev.length + 1) + 1), S', ?_,
                    fun k h1 h2 h3 h4 => ?_, hxl,
                    by simp only [List.length_cons]; omega, ?_, ?_⟩
                  · simp only [List.length_nil, Nat.zero_add, List.length_cons] at hn2 ⊢
                    have hmul_le : (rest.length + 1) * (rest.length + 2) ≤
                        (rest.length + 1) * (nextRev.length + (rest.length + 1) + 2) :=
                      Nat.mul_le_mul_left _ (by omega)
                    nlinarith
                  · rw [hpres k h1 h2 h3 h4]; simp [S2, S1, h2, h3, h4]
                  · simp only [List.length_reverse, List.length_nil, Nat.add_zero,
                      List.length_cons] at hpnl ⊢
                    omega
                  · simpa [runWireEngine, hkind, hfl] using hall

/-- Polynomial-time step bound for `wireVerFinTM2 spec`. -/
lemma wireVer_evals_in_time {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym) (xs : List PauliSym) (wb : List Bool) :
    ∃ n : ℕ,
      n ≤ Polynomial.eval
        ((encodingProd (encodingList PauliSym) (encodingList Bool)).encode (xs, wb)).length
        (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 40) ∧
      (flip bind (Turing.TM2.step (wireVerFinTM2 spec).m))^[n]
        (some (initList (wireVerFinTM2 spec)
          (((encodingProd (encodingList PauliSym) (encodingList Bool)).encode (xs, wb)).map
            (Equiv.refl (PauliSym ⊕ Bool)).invFun))) =
        some (haltList (wireVerFinTM2 spec)
          ((encodeBool (evalWireVerifier spec (xs, wb))).map (Equiv.refl Bool).invFun)) := by
  let M := wireVerFinTM2 spec
  let inp := (encodingProd (encodingList PauliSym) (encodingList Bool)).encode (xs, wb)
  have hlen_inp : inp.length = xs.length + wb.length := by
    simp [inp, encodingProd, encodingList]
  have h0 : (initList M (inp.map (Equiv.refl (PauliSym ⊕ Bool)).invFun)).stk .inp = inp := by
    have := initList_stk_eq M (inp.map (Equiv.refl (PauliSym ⊕ Bool)).invFun)
    dsimp only [M, wireVerFinTM2] at this
    simpa [List.map_id] using this
  have hS0 : ∀ k : WireVerStk, k ≠ .inp →
      (initList M (inp.map (Equiv.refl (PauliSym ⊕ Bool)).invFun)).stk k = [] := fun k hk =>
    initList_stk_ne M _ hk
  have hp_split := wireVer_split_evals spec inp _ h0
  have hxs_fm : inp.filterMap Sum.getLeft? = xs := by
    simp [inp, encodingProd, encodingList, List.filterMap_append, List.filterMap_map,
      Function.comp_def, Sum.getLeft?]
  have hwb_fm : inp.filterMap Sum.getRight? = wb := by
    simp [inp, encodingProd, encodingList, List.filterMap_append, List.filterMap_map,
      Function.comp_def, Sum.getRight?]
  rw [hxs_fm, hwb_fm, hS0 .xRev (by intro h; cases h), hS0 .wBitsRev (by intro h; cases h),
    List.append_nil, List.append_nil] at hp_split
  let S1 := Function.update
    (Function.update
      (Function.update (initList M (inp.map (Equiv.refl (PauliSym ⊕ Bool)).invFun)).stk .inp [])
      .xRev xs.reverse)
    .wBitsRev wb.reverse
  have hp_revX := revTransfer_evals M.m .xRev .xStk (by intro h; cases h)
    id default (fun u => u.optX) (fun u o => { u with optX := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .revX .revWBits rfl xs.reverse (wireVerInit spec.initCtrl) S1 rfl (by simp [S1])
  have hS1_xs : S1 .xStk = [] := rfl
  rw [hS1_xs, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revX
  let S2 := Function.update (Function.update S1 .xRev []) .xStk xs
  have hp_revWB := revTransfer_evals M.m .wBitsRev .wBits (by intro h; cases h)
    id false (fun u => u.optB) (fun u o => { u with optB := o })
    (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
    .revWBits .dec0 rfl wb.reverse (wireVerInit spec.initCtrl) S2 rfl (by simp [S2, S1])
  have hS2_wb : S2 .wBits = [] := rfl
  rw [hS2_wb, List.append_nil, List.map_id, List.reverse_reverse, List.length_reverse] at hp_revWB
  let S3 := Function.update (Function.update S2 .wBitsRev []) .wBits wb
  have hpre := iter_trans _ (iter_trans _ hp_split hp_revX) hp_revWB
  have hdec_spec := wireVer_dec_evals spec wb S3 (by simp [S3])
  cases hdec : decode5Bits spec.decWit wb with
  | none =>
      rw [hdec] at hdec_spec
      rcases hdec_spec with ⟨nd, Sd, hnd, hpres, hlen, hrun_d⟩
      have hSd_inp : Sd .inp = [] := by
        rw [hpres .inp (by intro h; cases h) (by intro h; cases h)]; simp [S3, S2, S1]
      have hSd_out : Sd .out = [] := by
        rw [hpres .out (by intro h; cases h) (by intro h; cases h)]; rfl
      rcases wireVer_clr_evals spec false Sd hSd_inp hSd_out with ⟨nc, hnc, hrun_c⟩
      have htot := iter_trans _ (iter_trans _ hpre hrun_d) hrun_c
      have heval_eq : evalWireVerifier spec (xs, wb) = false := by
        simp [evalWireVerifier, hdec]
      rw [← heval_eq] at htot
      refine ⟨_, ?_, htot⟩
      have hSd_xr : (Sd .xRev).length = 0 := by
        rw [hpres .xRev (by intro h; cases h) (by intro h; cases h)]; simp [S3, S2]
      have hSd_xs : (Sd .xStk).length = xs.length := by
        rw [hpres .xStk (by intro h; cases h) (by intro h; cases h)]; simp [S3, S2]
      have hSd_wbr : (Sd .wBitsRev).length = 0 := by
        rw [hpres .wBitsRev (by intro h; cases h) (by intro h; cases h)]; simp [S3]
      have hSd_ws : (Sd .wStk).length = 0 := by
        rw [hpres .wStk (by intro h; cases h) (by intro h; cases h)]; rfl
      have hSd_pr : (Sd .prev).length = 0 := by
        rw [hpres .prev (by intro h; cases h) (by intro h; cases h)]; rfl
      have hSd_nr : (Sd .nextRev).length = 0 := by
        rw [hpres .nextRev (by intro h; cases h) (by intro h; cases h)]; rfl
      have hS3_wr : (S3 .wRev).length = 0 := rfl
      rw [hS3_wr, Nat.add_zero] at hlen
      clear htot hpre hp_split hp_revX hp_revWB hrun_d hrun_c
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, hlen_inp]
      nlinarith
  | some ws =>
      rw [hdec] at hdec_spec
      rcases hdec_spec with ⟨nd, hnd, hrun_d⟩
      have hS3_wr : S3 .wRev = [] := rfl
      rw [hS3_wr, List.append_nil] at hrun_d
      let S4 := Function.update (Function.update S3 .wBits []) .wRev ws.reverse
      have hp_revW := revTransfer_evals M.m .wRev .wStk (by intro h; cases h)
        id default (fun u => u.optW) (fun u o => { u with optW := o })
        (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl)
        .revW .eng rfl ws.reverse (wireVerInit spec.initCtrl) S4 rfl (by simp [S4])
      have hS4_ws : S4 .wStk = [] := rfl
      rw [hS4_ws, List.append_nil, List.map_id, List.reverse_reverse,
        List.length_reverse] at hp_revW
      let S5 := Function.update (Function.update S4 .wRev []) .wStk ws
      have hinit_eq : wireVerInit (WitSym := WitSym) (WireSym := WireSym) spec.initCtrl =
          mkCtrlState spec.initCtrl spec.initCtrl := rfl
      rw [hinit_eq] at hp_revW
      rcases wireVer_eng_evals spec ws spec.initCtrl xs [] [] S5
        (by simp [S5, S4, S3, S2]) (by simp [S5]) rfl rfl
        with ⟨ne, Se, hne, hpres, hxl, hwl, hpnl, hrun_e⟩
      have hSe_inp : Se .inp = [] := by
        rw [hpres .inp (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        simp [S5, S4, S3, S2, S1]
      have hSe_out : Se .out = [] := by
        rw [hpres .out (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        rfl
      rcases wireVer_clr_evals spec (runWireEngine spec spec.initCtrl xs ws [] [])
        Se hSe_inp hSe_out with ⟨nc, hnc, hrun_c⟩
      have htot := iter_trans _
        (iter_trans _ (iter_trans _ (iter_trans _ hpre hrun_d) hp_revW) hrun_e) hrun_c
      have heval_eq : evalWireVerifier spec (xs, wb) =
          runWireEngine spec spec.initCtrl xs ws [] [] := by
        simp [evalWireVerifier, hdec]
      rw [← heval_eq] at htot
      refine ⟨_, ?_, htot⟩
      have hSe_xr : (Se .xRev).length = 0 := by
        rw [hpres .xRev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        simp [S5, S4, S3, S2]
      have hSe_wbr : (Se .wBitsRev).length = 0 := by
        rw [hpres .wBitsRev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        simp [S5, S4, S3]
      have hSe_wb : (Se .wBits).length = 0 := by
        rw [hpres .wBits (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        simp [S5, S4]
      have hSe_wr : (Se .wRev).length = 0 := by
        rw [hpres .wRev (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)]
        simp [S5]
      have hws_le : ws.length ≤ wb.length := decode5Bits_length_le spec.decWit wb ws hdec
      simp only [List.length_nil, Nat.zero_add] at hne hpnl
      clear htot hpre hp_split hp_revX hp_revWB hrun_d hp_revW hrun_e hrun_c
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, hlen_inp]
      nlinarith

/-- Every `WireStreamSpec` over finite alphabets `[Fintype Ctrl]`, `[Fintype WitSym]`, and
`[Fintype WireSym]` compiles directly to a polynomial-time `Turing.FinTM2` computing
`evalWireVerifier spec`. -/
public noncomputable def wireStreamComputableInPolyTime {Ctrl WitSym WireSym : Type}
    [Fintype Ctrl] [Fintype WitSym] [Inhabited WitSym]
    [Fintype WireSym] [Inhabited WireSym]
    (spec : WireStreamSpec Ctrl WitSym WireSym) :
    TM2ComputableInPolyTime
      (encodingProd (encodingList PauliSym) (encodingList Bool)).encode
      encodeBool (evalWireVerifier spec) where
  tm := wireVerFinTM2 spec
  inputAlphabet := Equiv.refl (PauliSym ⊕ Bool)
  outputAlphabet := Equiv.refl Bool
  time := Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 20 * Polynomial.X + Polynomial.C 40
  outputsFun := fun ⟨xs, wb⟩ =>
    let h := wireVer_evals_in_time spec xs wb
    ⟨⟨Classical.choose h, (Classical.choose_spec h).2⟩, (Classical.choose_spec h).1⟩

end TruthMines.Results.PauliOneNormAmplification
