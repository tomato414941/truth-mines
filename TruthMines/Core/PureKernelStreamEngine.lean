module

/-!
# Pure-Kernel Certificate Stream, Radix-Tree, Bitmask, and Zero-Bignum Interval Engine

Zero-Mathlib Lean 4 core (`Nat` / `Int` / `Bool` / `List`, no external imports) foundation for
high-throughput `decide +kernel` and `rfl` certificate verification across combinatorics, graph
theory, number theory, and real analysis:

1. **Strict WHNF forcing combinators and structural fuels**: `forceNatK`, `withNat`, `withVal`,
   `forceInt`, `forceBool`, and preallocated `List Unit` fuels (`words15`, `fuel8` .. `fuel256`)
   eliminating lazy expression-DAG retention and `Nat.brecOn` overhead in kernel loops.
2. **Pure `Nat` order, ceiling reciprocal, and strict list helpers**: `natLt`, `maxNat`, `minNatK`,
   `ceilDiv`, `recipUpperScale`, `listLen`, `listGetOpt`, `memSorted`, and `strictListNat`.
3. **Packed binary `ChunkTree` and amortized `O(1)` `WordStream`**: balanced trees of 512-bit
   (`16 × 32`-bit word) packed `Nat` chunks supporting both `O(log n)` indexed lookup
   (`ChunkTree.ofList`, `ChunkTree.get`) and amortized `O(1)` sequential 32-bit word streaming
   (`WordStream`, `initStream`, `pop32`, `ChunkTree.toWords32`).
4. **Even-odd binary radix lookup and coverage tree (`PTree`)**: `PTree.lookup`, two-level
   unrolled strict lookup `ptreeLookupFast`, `splitEO`, `PTree.ofList`, bottom-up normalizers
   `strictPTreeList` and `strictPTreeNat`, and `O(log n)` duplicate/coverage tracking
   (`PTree.mapFalse`, `PTree.markTrue`).
5. **Pure-kernel bitmask range and difference-sieve primitives**: `bitIsSet`, `allBitsSet`,
   `skipOnes`, `addNewDiffs`, and `shiftOrList`.
6. **Zero-bignum biased-`Nat` arithmetic, block-exponentiation ratio verifiers, and contiguous
   midpoint-quadratic interval band-chain checkers**: `intToBiased`, `biasedToInt`,
   `checkBlockPowRatio` (`pow33Ratio1024`, `checkPow33_32`), and `MidpointQuadStep` /
   `checkMidpointQuadStep` / `checkContiguousQuadChain` / `checkContiguousQuadChainFast`.

Mathematical soundness proofs live in `TruthMines.Core.PureKernelStreamSoundness`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.PureKernelStream

/-! ### Strict WHNF Forcing Combinators and Structural `List Unit` Fuels -/

/-- Strict `Nat` forcing primitive: reduces `n` to a flat `nat_lit` via kernel `Nat.add` before
passing it to `f`, while remaining definitionally equal (`rfl`) to `f n`. -/
def forceNatK {α : Type} (d : α) (n : Nat) (f : Nat → α) : α :=
  Nat.casesOn (Nat.add n (nat_lit 1)) d f

theorem forceNatK_eq {α : Type} (d : α) (n : Nat) (f : Nat → α) :
    forceNatK d n f = f n := rfl

/-- Strict `Bool`-valued `Nat` normalizer forcing `x` to a `Nat` literal in kernel WHNF. -/
def withNat (x : Nat) (k : Nat → Bool) : Bool :=
  match Nat.add x 1 with
  | 0 => false
  | v + 1 => k v

theorem withNat_eq (x : Nat) (k : Nat → Bool) : withNat x k = k x := rfl

/-- Strict `Nat`-valued `Nat` normalizer forcing `x` to a `Nat` literal in kernel WHNF. -/
def withVal (x : Nat) (f : Nat → Nat) : Nat :=
  match Nat.add x 1 with
  | 0 => 0
  | v + 1 => f v

theorem withVal_eq (x : Nat) (f : Nat → Nat) : withVal x f = f x := rfl

/-- Strict `Int` forcing combinator normalizing the underlying `Nat` magnitude before continuing. -/
def forceInt {α : Type} (d : α) (x : Int) (f : Int → α) : α :=
  match x with
  | .ofNat n => forceNatK d n (fun n' => f (.ofNat n'))
  | .negSucc n => forceNatK d n (fun n' => f (.negSucc n'))

theorem forceInt_eq {α : Type} (d : α) (x : Int) (f : Int → α) :
    forceInt d x f = f x :=
  Int.casesOn x (fun _ => rfl) (fun _ => rfl)

/-- Strict `Bool` forcing combinator eliminating lazy boolean branches before continuing. -/
def forceBool {α : Type} (b : Bool) (f : Bool → α) : α :=
  Bool.casesOn b (f false) (f true)

theorem forceBool_eq {α : Type} (b : Bool) (f : Bool → α) :
    forceBool b f = f b :=
  Bool.casesOn b rfl rfl

/-- `15`-step fuel matching the remaining `15` words of a 16-word (512-bit) chunk after popping
its low 32-bit word. -/
def words15 : List Unit :=
  [(), (), (), (), (), (), (), (), (), (), (), (), (), (), ()]

/-- Preallocated `List Unit` fuels for structural `List.rec` loops without `Nat.brecOn`. -/
def fuel8 : List Unit := [(), (), (), (), (), (), (), ()]

def fuel16 : List Unit := fuel8 ++ fuel8

def fuel32 : List Unit := fuel16 ++ fuel16

def fuel64 : List Unit := fuel32 ++ fuel32

def fuel128 : List Unit := fuel64 ++ fuel64

def fuel256 : List Unit := fuel128 ++ fuel128

/-! ### Pure `Nat` Order, Ceiling Reciprocal, and Strict List Helpers -/

/-- Strict boolean `<` on `Nat` via kernel `Nat.ble` (direct `Bool.not`, zero typeclass dispatch). -/
@[inline] def natLt (a b : Nat) : Bool :=
  Bool.not (Nat.ble b a)

/-- Primitive maximum on `Nat` using `Nat.ble`. -/
def maxNat (a b : Nat) : Nat :=
  if Nat.ble a b then b else a

/-- Primitive minimum on `Nat` using `Nat.ble`. -/
def minNatK (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def ceilDiv (a b : Nat) : Nat :=
  (a + b - 1) / b

/-- Ceiling fixed-point reciprocal `⌈scale / x⌉` for `x > 0`. -/
def recipUpperScale (scale x : Nat) : Nat :=
  (scale + x - 1) / x

/-- Tail-recursive list length with strict accumulator forcing. -/
def listLen {α : Type} : List α → Nat → Nat
  | [], acc => acc
  | _ :: xs, acc =>
    forceNatK (nat_lit 0) (Nat.add acc (nat_lit 1)) fun acc1 => listLen xs acc1

/-- Structural `List` indexing without `Fin` bounds synthesis. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, i + 1 => listGetOpt xs i

/-- Membership test on a sorted `List Nat` using primitive `Bool.casesOn`. -/
def memSorted : List Nat → Nat → Bool
  | [], _ => false
  | x :: xs, y =>
    Bool.casesOn (Nat.beq x y)
      (Bool.casesOn (Nat.ble x y) false (memSorted xs y))
      true

/-- Bottom-up strict normalizer for `List Nat` (`O(n)`, zero CPS lambda chains). -/
def strictListNat : List Nat → Option (List Nat)
  | [] => some []
  | x :: xs =>
    forceNatK none x fun x1 =>
      match strictListNat xs with
      | some xs1 => some (x1 :: xs1)
      | none => none

/-! ### Packed Binary `ChunkTree` and Amortized `O(1)` 32-Bit `WordStream` -/

/-- 16-bit word mask `2^16 - 1`. -/
def mask16 : Nat := 0xFFFF

/-- 32-bit word mask `2^32 - 1`. -/
def mask32 : Nat := 0xFFFFFFFF

/-- Balanced binary tree of packed `Nat` chunks (512-bit `16 × 32`-bit leaves for `WordStream`, or
general `Nat` leaves for `O(log n)` radix indexing via `ChunkTree.get`). -/
inductive ChunkTree where
  | leaf (packed16 : Nat) : ChunkTree
  | node (l r : ChunkTree) : ChunkTree

/-- Even-odd list splitter for balanced `ChunkTree` and `PTree` construction (`List.rec` only). -/
def splitEO {α : Type} : List α → List α × List α
  | [] => ([], [])
  | a :: rest =>
    match splitEO rest with
    | (ev, od) => (a :: od, ev)

/-- Builds a balanced `ChunkTree` of depth at most `fuel` from a list of `Nat` chunks, padding
empty subtrees with `0`. -/
def ChunkTree.ofList : Nat → List Nat → ChunkTree
  | _, [] => .leaf 0
  | _, [c] => .leaf c
  | 0, c :: _ => .leaf c
  | fuel + 1, a :: b :: rest =>
    match splitEO (a :: b :: rest) with
    | (ev, od) => .node (ChunkTree.ofList fuel ev) (ChunkTree.ofList fuel od)

/-- `O(log n)` least-significant-bit radix lookup in a `ChunkTree` (returns `0` out of range). -/
def ChunkTree.get : ChunkTree → Nat → Nat
  | .leaf c, 0 => c
  | .leaf _, _ + 1 => 0
  | .node l r, idx =>
    Bool.casesOn (Nat.beq (Nat.mod idx (nat_lit 2)) (nat_lit 0))
      (r.get (Nat.div idx (nat_lit 2)))
      (l.get (Nat.div idx (nat_lit 2)))

/-- Amortized `O(1)` 32-bit word stream cursor over a `ChunkTree` of 512-bit (`16 × 32`-bit)
packed leaves. -/
structure WordStream where
  cur : Nat
  rem : List Unit
  stack : List ChunkTree

/-- Leftmost leaf extraction pushing right subtrees onto `rest`. -/
def unconsChunk : ChunkTree → List ChunkTree → Nat × List ChunkTree
  | .leaf c, rest => (c, rest)
  | .node l r, rest => unconsChunk l (r :: rest)

/-- Initializes a `WordStream` positioned at the first 32-bit word of `t`. -/
def initStream (t : ChunkTree) : WordStream :=
  ⟨0, [], [t]⟩

/-- Pops one 32-bit unsigned word in `O(1)` amortized 512-bit bit-operations. -/
def pop32 (ws : WordStream) : Nat × WordStream :=
  match ws.rem with
  | _ :: more =>
    (Nat.land ws.cur mask32, ⟨Nat.shiftRight ws.cur 32, more, ws.stack⟩)
  | [] =>
    match ws.stack with
    | [] => (0, ⟨0, [], []⟩)
    | t :: rest =>
      let (c, stack') := unconsChunk t rest
      (Nat.land c mask32, ⟨Nat.shiftRight c 32, words15, stack'⟩)

/-- Extracts `(rem.length)` additional 32-bit words from `cur` after the current low word. -/
def wordsFromCur : List Unit → Nat → List Nat
  | [], _ => []
  | _ :: more, c => Nat.land c mask32 :: wordsFromCur more (Nat.shiftRight c 32)

/-- Unpacks all `16` 32-bit words from a single 512-bit leaf `c`. -/
def unpackChunk16 (c : Nat) : List Nat :=
  Nat.land c mask32 :: wordsFromCur words15 (Nat.shiftRight c 32)

/-- Canonical specification list of all 32-bit words stored left-to-right in a `ChunkTree`. -/
def ChunkTree.toWords32 : ChunkTree → List Nat
  | .leaf c => unpackChunk16 c
  | .node l r => l.toWords32 ++ r.toWords32

/-! ### Even-Odd Binary Radix Lookup and Coverage Tree (`PTree`) -/

/-- Even-odd binary radix lookup and coverage tree for `O(log n)` pure-kernel indexing. -/
inductive PTree (α : Type) where
  | empty : PTree α
  | leaf  : α → PTree α
  | node  : PTree α → PTree α → PTree α

/-- Canonical single-bit radix lookup on `PTree`. -/
def PTree.lookup {α : Type} : PTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ + 1 => none
  | .node l r, j =>
    Bool.casesOn (Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0))
      (r.lookup (Nat.div j (nat_lit 2)))
      (l.lookup (Nat.div j (nat_lit 2)))

/-- Two-level unrolled strict radix lookup on `PTree` (halving WHNF cache depth). -/
def ptreeLookupFast {α : Type} : PTree α → Nat → Option α
  | .empty, _ => none
  | .leaf a, j => Bool.casesOn (Nat.beq j (nat_lit 0)) none (some a)
  | .node (.node c0 c2) (.node c1 c3), j =>
    forceNatK none (Nat.div j (nat_lit 4)) fun j4 =>
    forceNatK none (Nat.mod j (nat_lit 4)) fun r4 =>
      Bool.casesOn (Nat.beq r4 (nat_lit 0))
        (Bool.casesOn (Nat.beq r4 (nat_lit 1))
          (Bool.casesOn (Nat.beq r4 (nat_lit 2))
            (ptreeLookupFast c3 j4)
            (ptreeLookupFast c2 j4))
          (ptreeLookupFast c1 j4))
        (ptreeLookupFast c0 j4)
  | .node l r, j =>
    forceNatK none (Nat.div j (nat_lit 2)) fun j2 =>
      Bool.casesOn (Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0))
        (ptreeLookupFast r j2)
        (ptreeLookupFast l j2)

/-- Builds a balanced `PTree` of depth at most `fuel` from a list. -/
def PTree.ofList {α : Type} : Nat → List α → PTree α
  | _, [] => .empty
  | _, [a] => .leaf a
  | 0, a :: _ => .leaf a
  | fuel + 1, a :: b :: rest =>
    match splitEO (a :: b :: rest) with
    | (ev, od) => .node (PTree.ofList fuel ev) (PTree.ofList fuel od)

/-- Bottom-up strict normalizer for `PTree (List Nat)`. -/
def strictPTreeList : PTree (List Nat) → Option (PTree (List Nat))
  | .empty => some .empty
  | .leaf xs =>
    match strictListNat xs with
    | some xs1 => some (.leaf xs1)
    | none => none
  | .node l r =>
    match strictPTreeList l with
    | none => none
    | some l1 =>
      match strictPTreeList r with
      | none => none
      | some r1 => some (.node l1 r1)

/-- Bottom-up strict normalizer for `PTree Nat`. -/
def strictPTreeNat : PTree Nat → Option (PTree Nat)
  | .empty => some .empty
  | .leaf x => forceNatK none x fun x1 => some (.leaf x1)
  | .node l r =>
    match strictPTreeNat l with
    | none => none
    | some l1 =>
      match strictPTreeNat r with
      | none => none
      | some r1 => some (.node l1 r1)

/-- Initializes a `PTree Bool` coverage tree with identical shape to `t` and all leaves `false`. -/
def PTree.mapFalse {α : Type} : PTree α → PTree Bool
  | .empty => .empty
  | .leaf _ => .leaf false
  | .node l r => .node l.mapFalse r.mapFalse

/-- Marks index `j` as `true` in a `PTree Bool` iff `j` is currently `some false` (`O(log n)`
pure-kernel duplicate-free visit check). -/
def PTree.markTrue : PTree Bool → Nat → Option (PTree Bool)
  | .empty, _ => none
  | .leaf false, 0 => some (.leaf true)
  | .leaf _, _ => none
  | .node l r, j =>
    Bool.casesOn (Nat.beq (Nat.mod j (nat_lit 2)) (nat_lit 0))
      (match r.markTrue (Nat.div j (nat_lit 2)) with
       | some r' => some (.node l r')
       | none => none)
      (match l.markTrue (Nat.div j (nat_lit 2)) with
       | some l' => some (.node l' r)
       | none => none)

/-! ### Pure-Kernel Bitmask Range and Difference-Sieve Primitives -/

/-- Primitive single-bit test `((mask >>> z) &&& 1) == 1`. -/
def bitIsSet (mask z : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight mask z) 1) 1

/-- Certifies in `O(1)` bit-operations that every bit in `[lo, hi)` of `mask` is `1`. -/
def allBitsSet (mask lo hi : Nat) : Bool :=
  if Nat.ble hi lo then true
  else
    let ones := Nat.shiftLeft 1 (hi - lo) - 1
    Nat.beq (Nat.land (Nat.shiftRight mask lo) ones) ones

/-- Advances `cur` past consecutive set bits of `mask` up to `limit` (`≤ fuel` steps). -/
def skipOnes (mask limit : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | fuel + 1, cur =>
    if Nat.ble cur limit && bitIsSet mask cur then
      skipOnes mask limit fuel (cur + 1)
    else cur

/-- Accumulates `⋁_{s ∈ chosen} 2^{cand - s}` onto `acc`. -/
def addNewDiffs (cand : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | s :: ss, acc => addNewDiffs cand ss (Nat.lor acc (Nat.shiftLeft 1 (cand - s)))

/-- Accumulates `⋁_{s ∈ chosen} (mask <<< s)` onto `acc`. -/
def shiftOrList (mask : Nat) : List Nat → Nat → Nat
  | [], acc => acc
  | s :: ss, acc => shiftOrList mask ss (Nat.lor acc (Nat.shiftLeft mask s))

/-! ### Biased-`Nat` Arithmetic, Zero-Bignum Ratio Checkers, and Contiguous Band Chains -/

/-- Encodes a signed integer `x ≥ -bias` as an unsigned `Nat` `u = x + bias` to eliminate signed
`Int` case-splitting in hot pure-kernel loops. -/
def intToBiased (bias : Nat) : Int → Nat
  | .ofNat n => Nat.add bias n
  | .negSucc n => Nat.sub bias (Nat.add n (nat_lit 1))

/-- Decodes a biased `Nat` `u` back to `Int` (`(u : Int) - (bias : Int)`). -/
def biasedToInt (bias u : Nat) : Int :=
  if Nat.ble bias u then Int.ofNat (Nat.sub u bias)
  else Int.negOfNat (Nat.sub bias u)

/-- Generic zero-bignum exponential ratio check certifying `num * p^L ≤ den * q^L` via Euclidean
division `L = blockLen * k + r` whenever `2 * p^blockLen ≤ q^blockLen` and
`ratioTable r * p^r ≤ scale * q^r`, replacing multi-thousand-bit `Nat.pow` bignums by a single
bit-shift `den <<< k`. -/
def checkBlockPowRatio (scale blockLen : Nat) (ratioTable : Nat → Nat) (num den L : Nat) : Bool :=
  let k := L / blockLen
  let r := L % blockLen
  Nat.ble (scale * num) (ratioTable r * Nat.shiftLeft den k)

/-- Certified floor table `⌊1024 * (33 / 32)^r⌋` for `0 ≤ r ≤ 22`. -/
def pow33Ratio1024 : Nat → Nat
  | 0 => 1024 | 1 => 1056 | 2 => 1089 | 3 => 1123 | 4 => 1158 | 5 => 1194
  | 6 => 1231 | 7 => 1270 | 8 => 1309 | 9 => 1350 | 10 => 1392 | 11 => 1436
  | 12 => 1481 | 13 => 1527 | 14 => 1575 | 15 => 1624 | 16 => 1675 | 17 => 1727
  | 18 => 1781 | 19 => 1837 | 20 => 1894 | 21 => 1953 | _ => 2014

/-- Zero-bignum power check certifying `num * 32^L ≤ den * 33^L` via `L = 23 * k + r`
(`2 * 32^23 ≤ 33^23` and `pow33Ratio1024 r * 32^r ≤ 1024 * 33^r`). -/
def checkPow33_32 (num den L : Nat) : Bool :=
  checkBlockPowRatio 1024 23 pow33Ratio1024 num den L

/-- Certificate step for 1D midpoint-quadratic positivity across `[a / grid, b / grid]`, with
certified midpoint value lower bound `f((a + b) / (2 * grid)) ≥ fLo / valScale` and first-derivative
magnitude upper bound `|f'((a + b) / (2 * grid))| ≤ d1AbsHi / valScale`. -/
structure MidpointQuadStep where
  a : Nat
  b : Nat
  fLo : Nat
  d1AbsHi : Nat

/-- Exact denominator-free `Nat` positivity check
`4 * grid * (b - a) * d1AbsHi + (b - a)^2 * d2Max < 8 * grid^2 * fLo` on `[a / grid, b / grid]`. -/
def checkMidpointQuadStep (grid d2Max : Nat) (st : MidpointQuadStep) : Bool :=
  Bool.casesOn (Nat.ble st.a st.b) false
    (let w := Nat.sub st.b st.a
     let lhs := Nat.add (Nat.mul (Nat.mul (Nat.mul (nat_lit 4) grid) w) st.d1AbsHi)
                        (Nat.mul (Nat.mul w w) d2Max)
     let rhs := Nat.mul (Nat.mul (Nat.mul (nat_lit 8) grid) grid) st.fLo
     natLt lhs rhs)

/-- Verifies a contiguous chain of `MidpointQuadStep` intervals covering `[cur / grid, tEnd / grid]`. -/
def checkContiguousQuadChain (grid d2Max : Nat) : Nat → Nat → List MidpointQuadStep → Bool
  | cur, tEnd, [] => Nat.beq cur tEnd
  | cur, tEnd, st :: rest =>
    Bool.casesOn (Nat.beq st.a cur) false
      (Bool.casesOn (checkMidpointQuadStep grid d2Max st) false
        (checkContiguousQuadChain grid d2Max st.b tEnd rest))

/-- Strict-WHNF version of `checkContiguousQuadChain` forcing `st.b` at every step so multi-thousand
interval slices evaluate in `O(1)` heap space under `decide +kernel`. -/
def checkContiguousQuadChainFast (grid d2Max : Nat) : Nat → Nat → List MidpointQuadStep → Bool
  | cur, tEnd, [] => Nat.beq cur tEnd
  | cur, tEnd, st :: rest =>
    Bool.casesOn (Nat.beq st.a cur) false
      (Bool.casesOn (checkMidpointQuadStep grid d2Max st) false
        (forceNatK false st.b fun nextCur =>
          checkContiguousQuadChainFast grid d2Max nextCur tEnd rest))

end TruthMines.PureKernelStream
