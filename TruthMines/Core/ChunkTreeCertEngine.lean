module

/-!
# Pure-Kernel Chunk-Tree, Packed-Stream, Interval-Chain, and Balanced-Search Certificate Engine

Zero-Mathlib Lean 4 core (`Nat` / `Int` / `Bool` / `List` / `Option`, no external imports)
foundation for `decide +kernel` and `rfl` branch-and-bound, interval-cover, and Pareto-chain
certificate verifiers:

1. **Packed binary chunk trees and radix-slot table lookup (`ChunkTree`)**: `ChunkTree.get` for
   `O(log n)` even-odd leaf indexing and `ChunkTree.getSlot` for multi-slot fixed-radix unpacking,
   together with sequential 16-word chunk streaming (`WordStream`, `initStream`, `popWord16`).
2. **Pure-kernel `Nat` strict evaluation, arithmetic, and structural list batching**:
   `withStrictNat` (`withStrictNat_eq`), `minNat`, `natAbsDiff`, `rangeAsc`, and `checkBatch`
   (`checkBatch_eq_all`, `checkBatch_append`, `all_eq_of_checkBatch`).
3. **1D contiguous, monotone-Pareto, and full-line interval chain checkers**:
   `checkContiguousChain` (`checkContiguousChain_append`), `checkMonotoneUpperChain`, and
   `checkFullLineChain` (supporting both overlapping closed covers and exact contiguous partitions
   of `(-∞, +∞)`).
4. **Generic balanced binary search trees (`BalancedSearchTree`)**: `ofSortedList`,
   half-open interval lookup `lookupInterval`, and custom comparator lookup `lookupBy`.

Real-valued and membership soundness theorems live in `TruthMines.Core.ChunkTreeCertSoundness`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ChunkTreeCert

/-! ### Strict Call-by-Value `Nat` Evaluation for `decide +kernel` -/

/-- Strict call-by-value `Nat` binder for `decide +kernel` evaluators: forces `n` to weak-head
normal form (`0` or `Nat.succ m`) via `Nat.casesOn` before passing a canonical literal expression
to `k`, preventing symbolic thunk accumulation in the kernel WHNF cache across deep table lookups
and unrolled arithmetic chains. -/
def withStrictNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

@[simp] theorem withStrictNat_eq {α : Type} (n : Nat) (k : Nat → α) :
    withStrictNat n k = k n := by
  cases n <;> rfl

/-! ### Packed Binary Chunk Trees and Sequential 16-Word Streams -/

/-- Balanced binary tree of packed `Nat` payload leaves, supporting both `O(log n)` even-odd radix
random access (`ChunkTree.get`, `ChunkTree.getSlot`) and left-to-right sequential streaming
(`WordStream`, `initStream`, `popWord16`). -/
inductive ChunkTree where
  | leaf (packed : Nat) : ChunkTree
  | node (l r : ChunkTree) : ChunkTree

/-- `O(log n)` even-odd binary radix lookup on a `ChunkTree`, returning `0` when the remaining
index exceeds the leaf depth and forcing index arguments to canonical `Nat` literals at each
level for kernel WHNF cache sharing. -/
def ChunkTree.get : ChunkTree → Nat → Nat
  | .leaf c, 0 => c
  | .leaf _, _ + 1 => 0
  | .node l _, 0 => l.get 0
  | .node l r, m + 1 =>
    let idx := Nat.succ m
    withStrictNat (Nat.div idx 2) fun half =>
    if Nat.beq (Nat.mod idx 2) 0 then l.get half
    else r.get half

/-- Unpacks slot `idx` from a `ChunkTree` whose leaves each pack `slotsPerLeaf` base-`radix`
digits (`leaf_j = ∑_{s < slotsPerLeaf} val[j * slotsPerLeaf + s] * radix^s`). -/
def ChunkTree.getSlot (t : ChunkTree) (slotsPerLeaf radix idx : Nat) : Nat :=
  withStrictNat idx fun i =>
  withStrictNat (Nat.div i slotsPerLeaf) fun leafIdx =>
  let leaf := t.get leafIdx
  Nat.mod (Nat.div leaf (Nat.pow radix (Nat.mod i slotsPerLeaf))) radix

/-- Sequential traversal state over a `ChunkTree` whose leaves each pack `16` fixed-radix words. -/
structure WordStream where
  cur : Nat
  rem : List Unit
  stack : List ChunkTree

/-- Initializes a left-to-right `WordStream` over `t`. -/
def initStream (t : ChunkTree) : WordStream :=
  ⟨0, [], [t]⟩

/-- Pops the next base-`radix` word from a `16`-words-per-leaf `WordStream` (returning `0` on
underflow, structurally recursive with zero `WellFounded.fix`). -/
def popWord16 (radix : Nat) (ws : WordStream) : Nat × WordStream :=
  let rec uncons : ChunkTree → List ChunkTree → Nat × List ChunkTree
    | .leaf c, rest => (c, rest)
    | .node l r, rest => uncons l (r :: rest)
  match ws.rem with
  | _ :: more =>
    (ws.cur % radix, ⟨ws.cur / radix, more, ws.stack⟩)
  | [] =>
    match ws.stack with
    | [] => (0, ⟨0, [], []⟩)
    | t :: rest =>
      let (c, stack') := uncons t rest
      (c % radix,
        ⟨c / radix, [(), (), (), (), (), (), (), (), (), (), (), (), (), (), ()], stack'⟩)

/-! ### Pure `Nat` Order/Difference Helpers and Structural List Batching -/

/-- Primitive minimum on `Nat` using `Nat.ble` (`maxNat` lives in `TruthMines.PureKernelStream`). -/
def minNat (a b : Nat) : Nat :=
  if Nat.ble a b then a else b

/-- Exact unsigned distance `|a - b|` on `Nat` using `Nat.ble`. -/
def natAbsDiff (a b : Nat) : Nat :=
  if Nat.ble a b then b - a else a - b

/-- Structural ascending list `[start, start + 1, ..., start + count - 1]`. -/
def rangeAsc : Nat → Nat → List Nat
  | _, 0 => []
  | s, k + 1 => s :: rangeAsc (s + 1) k

/-- Structural boolean batch verifier equivalent to `List.all`, optimized for shard composition
via `checkBatch_append`. -/
def checkBatch {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && checkBatch p xs

theorem checkBatch_eq_all {α : Type} (p : α → Bool) (xs : List α) :
    checkBatch p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [checkBatch, List.all_cons, ih]

theorem checkBatch_append {α : Type} (p : α → Bool) (xs ys : List α)
    (hx : checkBatch p xs = true) (hy : checkBatch p ys = true) :
    checkBatch p (xs ++ ys) = true := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    simp only [List.cons_append, checkBatch, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

theorem all_eq_of_checkBatch {α : Type} (p : α → Bool) (xs : List α)
    (hx : checkBatch p xs = true) :
    xs.all p = true :=
  checkBatch_eq_all p xs ▸ hx

/-! ### Contiguous, Monotone-Pareto, and Full-Line Interval Chain Verifiers -/

/-- Certifies that `cs` forms an abutting chain of valid cells from `cur` to `target`
(`lo c = cur`, `valid c = true`, advancing `cur ← hi c`). -/
def checkContiguousChain {α : Type} (lo hi : α → Nat) (valid : α → Bool) :
    List α → Nat → Nat → Bool
  | [], cur, target => Nat.beq cur target
  | c :: cs, cur, target =>
    Nat.beq (lo c) cur && valid c && checkContiguousChain lo hi valid cs (hi c) target

theorem checkContiguousChain_append {α : Type} (lo hi : α → Nat) (valid : α → Bool) :
    ∀ (xs ys : List α) (a b c : Nat),
      checkContiguousChain lo hi valid xs a b = true →
      checkContiguousChain lo hi valid ys b c = true →
      checkContiguousChain lo hi valid (xs ++ ys) a c = true
  | [], ys, a, b, c, h1, h2 => by
    simp only [checkContiguousChain, Nat.beq_eq] at h1
    subst h1; exact h2
  | x :: xs, ys, a, b, c, h1, h2 => by
    simp only [List.cons_append, checkContiguousChain, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, checkContiguousChain_append lo hi valid xs ys (hi x) b c h1.2 h2⟩

/-- Certifies that `bs` forms a contiguous strictly-advancing chain from `curK` to `targetK`
whose upper bounds `ub b` are non-increasing (`ub b ≤ prevUb`) and end at or above `tailFloor`. -/
def checkMonotoneUpperChain {α : Type} (lo hi ub : α → Nat) (tailFloor : Nat) :
    List α → Nat → Nat → Nat → Bool
  | [], curK, targetK, prevUb =>
    Nat.beq curK targetK && Nat.ble tailFloor prevUb
  | b :: bs, curK, targetK, prevUb =>
    Nat.beq (lo b) curK && Nat.blt (lo b) (hi b) && Nat.ble (ub b) prevUb &&
      checkMonotoneUpperChain lo hi ub tailFloor bs (hi b) targetK (ub b)

/-- Certifies that `certs` covers `(-∞, +∞)` (when `state = none`) or `(reach, +∞)` (when
`state = some reach`). When `allowOverlap = true`, cells may overlap (`loN ≤ reach`, advancing
`max reach hiN`); when `allowOverlap = false`, cells must abut (`loN = reach`) and end at a single
right-unbounded tail cell `(some reach, none)`. -/
def checkFullLineChain {α : Type} (allowOverlap : Bool) (loEnd hiEnd : α → Option Int) :
    Option Int → List α → Bool
  | none, [] => false
  | none, c :: rest =>
    match loEnd c, hiEnd c with
    | none, some hi0 => checkFullLineChain allowOverlap loEnd hiEnd (some hi0) rest
    | _, _ => false
  | some _, [] => false
  | some reach, c :: rest =>
    match loEnd c, hiEnd c with
    | some loN, some hiN =>
      if allowOverlap then
        decide (loN ≤ reach) && decide (loN < hiN) &&
          checkFullLineChain allowOverlap loEnd hiEnd
            (some (if decide (reach ≤ hiN) then hiN else reach)) rest
      else
        match rest with
        | [] => false
        | _ :: _ =>
          decide (loN = reach) && decide (loN < hiN) &&
            checkFullLineChain allowOverlap loEnd hiEnd (some hiN) rest
    | some loN, none =>
      if allowOverlap then decide (loN ≤ reach)
      else
        match rest with
        | [] => decide (loN = reach)
        | _ :: _ => false
    | none, _ => false

/-! ### Generic Balanced Binary Search Trees -/

/-- Balanced binary search tree built by midpoint splitting from a pre-sorted certificate list. -/
inductive BalancedSearchTree (α : Type) where
  | nil : BalancedSearchTree α
  | node (val : α) (l r : BalancedSearchTree α) : BalancedSearchTree α

/-- Builds a `BalancedSearchTree` of height at most `fuel` from a sorted list `xs`. -/
def BalancedSearchTree.ofSortedList {α : Type} : Nat → List α → BalancedSearchTree α
  | 0, _ => .nil
  | _, [] => .nil
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .nil
    | v :: right =>
      .node v (BalancedSearchTree.ofSortedList fuel (xs.take mid))
        (BalancedSearchTree.ofSortedList fuel right)

/-- `O(log n)` half-open interval lookup `[lo b, hi b)` on a `BalancedSearchTree`. -/
def BalancedSearchTree.lookupInterval {α : Type} (lo hi : α → Nat) :
    BalancedSearchTree α → Nat → Option α
  | .nil, _ => none
  | .node b l r, k0 =>
    if Nat.blt k0 (lo b) then l.lookupInterval lo hi k0
    else if Nat.blt k0 (hi b) then some b
    else r.lookupInterval lo hi k0

/-- `O(log n)` lookup on a `BalancedSearchTree` using a key comparator `cmp : α → Ordering`
comparing the query key against a node (`lt` goes left, `gt` goes right, `eq` returns `some`). -/
def BalancedSearchTree.lookupBy {α : Type} (cmp : α → Ordering) :
    BalancedSearchTree α → Option α
  | .nil => none
  | .node a l r =>
    match cmp a with
    | .lt => l.lookupBy cmp
    | .gt => r.lookupBy cmp
    | .eq => some a

end TruthMines.ChunkTreeCert
