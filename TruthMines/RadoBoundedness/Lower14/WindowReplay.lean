import TruthMines.RadoBoundedness.Lower14.ClauseReplay
import TruthMines.RadoBoundedness.Lower14.WindowModel

/-!
# Reading the finite obstruction to a five-term covering

All variable indices refer to the initial sorted list of positive integers.
An edge record gives three indices, using zero for a missing input. A window
record gives its multiplier. The remaining records give clauses and RUP hints,
with differences between successive hint identifiers encoded as signed integers.
-/

set_option autoImplicit false

open Lean Elab Term Command
namespace TruthMines.RadoBoundedness.Lower14.Window
open ClauseReplay

private def unpack (bytes : ByteArray) : CoreM (Array Nat) := do
  let mut out := #[]
  let mut n := 0
  let mut place := 1
  for b in bytes.data do
    n := n + place * (b.toNat % 128)
    if b.toNat < 128 then
      out := out.push n
      n := 0
      place := 1
    else place := place*128
  unless place=1 do throwError "incomplete certificate integer"
  return out

private def holds (vs : Array Nat) (lit : Int) (m : Expr) : Expr :=
  let atom := mkApp2 (mkConst ``Model.red) m (mkNatLit vs[lit.natAbs]!)
  if lit>0 then atom else mkApp (mkConst ``Not) atom

private def trueRefl : Expr :=
  mkApp2 (.const ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def replay (bytes : ByteArray) : CoreM Expr := do
  let data ← unpack bytes
  let some count := data[0]? | throwError "missing vertex count"
  let vs := #[0] ++ data.extract 1 (count+1)
  let mut index : Std.HashMap Nat Nat := {}
  for i in [1:vs.size] do index := index.insert vs[i]! i
  let base := mkPrivateName (← getEnv) `Lower14.windowRup
  let mut tab : Array Clause := #[default]
  let mut k := count+1
  while k < data.size do
    let tag := data[k]!
    k := k+1
    if tag=0 then
      let a := data[k]!
      let b := data[k+1]!
      let c := data[k+2]!
      k := k+3
      let ids := ([a,b,c].filter (· != 0)).eraseDups
      let ls := ids.toArray.map fun (i : Nat) => -Int.ofNat i
      let redAt (i : Nat) := mkBVar (ids.length-1-ids.idxOf (if i=0 then c else i))
      let body := mkAppN (mkConst ``Model.edge) #[mkBVar ids.length,
        mkNatLit vs[a]!, mkNatLit vs[b]!, mkNatLit vs[c]!, trueRefl, redAt a, redAt b, redAt c]
      tab := tab.push (← store ``Model (holds vs) base ls tab.size body)
    else if tag=1 then
      let n := data[k]!
      k := k+1
      let ls ← #[16,56,196,686,2401].mapM fun w => do
        let some i := index[w*n]? | throwError "missing window vertex {w*n}"
        pure (i : Int)
      let body := mkAppN (mkConst ``Model.window)
        (#[mkBVar 5, mkNatLit n, trueRefl] ++ (Array.range 5).reverse.map mkBVar)
      tab := tab.push (← store ``Model (holds vs) base ls tab.size body)
    else
      let mut ls := #[]
      for _ in [:tag-2] do
        let code := data[k]!
        k := k+1
        let lit : Int := code/2
        ls := ls.push (if code%2=0 then lit else -lit)
      let n := data[k]!
      k := k+1
      let mut prev := tab.size
      let mut hints := #[]
      for _ in [:n] do
        let diff := data[k]!
        k := k+1
        prev := if diff % 2 = 0 then prev + diff/2 else prev - (diff+1)/2
        hints := hints.push prev
      let cl ← derive ``Model (holds vs) base tab tab.size ls hints.toList
      if ls.isEmpty then return mkConst cl.name
      tab := tab.push cl
  throwError "missing final empty clause"

elab "replay_five_window " path:str : term => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let bytes ← IO.FS.readBinFile (dir / path.getString)
  liftM (replay bytes)

private structure WindowChunkState where
  vs : Array Nat
  index : Std.HashMap Nat Nat
  base : Name
  data : Array Nat
  k : Nat
  tab : Array Clause
  emptyName : Option Name
deriving Inhabited

private initialize windowChunkExt : EnvExtension (Option WindowChunkState) ←
  registerEnvExtension (pure none)

elab "replay_five_window_init " path:str : command => liftCoreM do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let bytes ← IO.FS.readBinFile (dir / path.getString)
  let data ← unpack bytes
  let some count := data[0]? | throwError "missing vertex count"
  let vs := #[0] ++ data.extract 1 (count + 1)
  let mut index : Std.HashMap Nat Nat := {}
  for i in [1:vs.size] do index := index.insert vs[i]! i
  let base := mkPrivateName (← getEnv) `Lower14.windowRup
  let st : WindowChunkState := {
    vs, index, base, data, k := count + 1, tab := #[default], emptyName := none
  }
  modifyEnv fun env => windowChunkExt.setState env (some st)

elab "replay_five_window_step " n:num : command => liftCoreM do
  let some st := windowChunkExt.getState (← getEnv) | throwError "replay_five_window_init not called"
  if st.emptyName.isSome then return
  let mut k := st.k
  let mut tab := st.tab
  let mut emptyName := st.emptyName
  let mut done := 0
  let limit := n.getNat
  while k < st.data.size && done < limit && emptyName.isNone do
    let tag := st.data[k]!
    k := k + 1
    if tag = 0 then
      let a := st.data[k]!
      let b := st.data[k + 1]!
      let c := st.data[k + 2]!
      k := k + 3
      let ids := ([a, b, c].filter (· != 0)).eraseDups
      let ls := ids.toArray.map fun (i : Nat) => -Int.ofNat i
      let redAt (i : Nat) := mkBVar (ids.length - 1 - ids.idxOf (if i = 0 then c else i))
      let body := mkAppN (mkConst ``Model.edge) #[mkBVar ids.length,
        mkNatLit st.vs[a]!, mkNatLit st.vs[b]!, mkNatLit st.vs[c]!, trueRefl, redAt a, redAt b, redAt c]
      tab := tab.push (← store ``Model (holds st.vs) st.base ls tab.size body)
    else if tag = 1 then
      let m := st.data[k]!
      k := k + 1
      let ls ← #[16, 56, 196, 686, 2401].mapM fun w => do
        let some i := st.index[w * m]? | throwError "missing window vertex {w * m}"
        pure (i : Int)
      let body := mkAppN (mkConst ``Model.window)
        (#[mkBVar 5, mkNatLit m, trueRefl] ++ (Array.range 5).reverse.map mkBVar)
      tab := tab.push (← store ``Model (holds st.vs) st.base ls tab.size body)
    else
      let mut ls := #[]
      for _ in [:tag - 2] do
        let code := st.data[k]!
        k := k + 1
        let lit : Int := code / 2
        ls := ls.push (if code % 2 = 0 then lit else -lit)
      let nh := st.data[k]!
      k := k + 1
      let mut prev := tab.size
      let mut hints := #[]
      for _ in [:nh] do
        let diff := st.data[k]!
        k := k + 1
        prev := if diff % 2 = 0 then prev + diff / 2 else prev - (diff + 1) / 2
        hints := hints.push prev
      let cl ← derive ``Model (holds st.vs) st.base tab tab.size ls hints.toList
      if ls.isEmpty then
        emptyName := some cl.name
      else
        tab := tab.push cl
    done := done + 1
  modifyEnv fun env => windowChunkExt.setState env (some { st with k, tab, emptyName })

elab "replay_five_window_finish" : term => do
  let some st := windowChunkExt.getState (← getEnv) | throwError "replay_five_window_init not called"
  let some name := st.emptyName | throwError "missing final empty clause (k={st.k}/{st.data.size})"
  modifyEnv fun env => windowChunkExt.setState env none
  return mkConst name

end TruthMines.RadoBoundedness.Lower14.Window
