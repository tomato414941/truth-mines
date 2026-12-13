module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import TruthMines.Core.PureKernelStreamEngine

/-!
# Mathematical Soundness of the Pure-Kernel Stream, Radix-Tree, Bitmask, and Interval Engine

Establishes full Mathlib soundness for every primitive in
`TruthMines.Core.PureKernelStreamEngine`:

1. **Order, reciprocal, and strict list helpers**: `natLt_iff`, `natLt_eq_true`, `natLt_eq_false`,
   `maxNat_eq_max`, `minNatK_eq_min`, `one_div_le_recipUpperScale_div_scale`,
   `one_div_le_recipUpperScale_of_le`, `listLen_add`, `listLen_eq`, `listGetOpt_eq_getElem?`,
   `mem_of_memSorted`, and `strictListNat_eq`.
2. **Packed `ChunkTree` and `WordStream` decoding invariants**: `splitEO_lengths`,
   `splitEO_getElem?`, `ChunkTree.get_ofList`, `pop32_lt_two_pow_32`, `initStream_toWords32`, and
   exact stream-cursor stepping `pop32_toWords32`.
3. **Even-odd radix lookup and coverage trees (`PTree`)**: `PTree.lookup_ofList`,
   `ptreeLookupFast_eq`, `strictPTreeList_eq`, `strictPTreeNat_eq`, `PTree.lookup_mapFalse`, and
   `PTree.lookup_markTrue`.
4. **Bitmask range and difference-sieve primitives**: `bitIsSet_iff_testBit`, `allBitsSet_sound`,
   `skipOnes_ge_and_set`, `addNewDiffs_testBit`, and `shiftOrList_testBit`.
5. **Biased-`Nat` arithmetic, zero-bignum exponential ratio bounds, and contiguous
   midpoint-quadratic interval chains**: `biasedToInt_intToBiased`, `checkBlockPowRatio_sound`,
   `checkPow33_32_sound`, `checkContiguousQuadChain_append`,
   `checkContiguousQuadChainFast_eq`, and `checkContiguousQuadChain_pos_on_Icc`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.PureKernelStream

/-! ### Pure `Nat` Order, Ceiling Reciprocal, and Strict List Soundness -/

private theorem bool_casesOn_false_eq_and (b c : Bool) :
    Bool.casesOn b false c = (b && c) := by
  cases b <;> rfl

private theorem bool_rec_false_eq_and (b c : Bool) :
    @Bool.rec (fun _ => Bool) false c b = (b && c) := by
  cases b <;> rfl

private theorem nat_mod_eq (a b : ℕ) : a.mod b = a % b := rfl
private theorem nat_div_eq (a b : ℕ) : a.div b = a / b := rfl

theorem natLt_eq_true {a b : ℕ} : natLt a b = true ↔ a < b := by
  cases h : Nat.ble b a
  · have hle : ¬ b ≤ a := by rw [← Nat.ble_eq, h]; decide
    simp [natLt, h]; omega
  · have hle : b ≤ a := Nat.ble_eq.mp h
    simp [natLt, h]; omega

theorem natLt_iff {a b : ℕ} : natLt a b = true ↔ a < b :=
  natLt_eq_true

theorem natLt_eq_false {a b : ℕ} : natLt a b = false ↔ b ≤ a := by
  simp only [natLt, Bool.not_eq_false', Nat.ble_eq]

theorem maxNat_eq_max (a b : ℕ) : maxNat a b = max a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, Nat.max_eq_right h]
  · have hnb : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)
    rw [hnb]
    simp [Nat.max_eq_left (le_of_lt (Nat.lt_of_not_ge h))]

theorem minNatK_eq_min (a b : ℕ) : minNatK a b = min a b := by
  unfold minNatK
  by_cases h : a ≤ b
  · simp [Nat.ble_eq.mpr h, Nat.min_eq_left h]
  · have hnb : Nat.ble a b = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)
    rw [hnb]
    simp [Nat.min_eq_right (le_of_lt (Nat.lt_of_not_ge h))]

theorem ceilDiv_mul_ge {a b : ℕ} (hb : 1 ≤ b) : a ≤ ceilDiv a b * b := by
  have hmod := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ (by omega)
  unfold ceilDiv
  rw [Nat.mul_comm]
  omega

theorem one_div_le_recipUpperScale_div_scale {scale x : ℕ} (hs : 1 ≤ scale) (hx : 1 ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpperScale scale x : ℝ) / (scale : ℝ) := by
  have hmul_nat : scale ≤ recipUpperScale scale x * x := ceilDiv_mul_ge hx
  have hx_real : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hs_real : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [div_le_div_iff₀ hx_real hs_real, one_mul]
  exact_mod_cast hmul_nat

theorem one_div_le_recipUpperScale_of_le {scale lb x : ℕ}
    (hs : 1 ≤ scale) (hlb : 1 ≤ lb) (hle : lb ≤ x) :
    (1 : ℝ) / (x : ℝ) ≤ (recipUpperScale scale lb : ℝ) / (scale : ℝ) := by
  have hlb_real : (0 : ℝ) < (lb : ℝ) := by exact_mod_cast hlb
  have hle_real : (lb : ℝ) ≤ (x : ℝ) := by exact_mod_cast hle
  exact le_trans (one_div_le_one_div_of_le hlb_real hle_real)
    (one_div_le_recipUpperScale_div_scale hs hlb)

theorem listLen_add {α : Type} :
    ∀ (xs : List α) (acc : ℕ), listLen xs acc = acc + xs.length
  | [], acc => by simp [listLen]
  | _ :: xs, acc => by
    simp only [listLen, forceNatK_eq, Nat.add_eq, listLen_add xs (acc + 1), List.length_cons]
    omega

theorem listLen_eq {α : Type} (xs : List α) : listLen xs 0 = xs.length := by
  simpa using listLen_add xs 0

theorem listGetOpt_eq_getElem? {α : Type} :
    ∀ (xs : List α) (i : ℕ), listGetOpt xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGetOpt_eq_getElem? xs i

theorem mem_of_memSorted : ∀ {ns : List ℕ} {y : ℕ}, memSorted ns y = true → y ∈ ns
  | [], _, h => by simp [memSorted] at h
  | x :: xs, y, h => by
    simp only [memSorted] at h
    cases hxy : Nat.beq x y
    · simp only [hxy] at h
      cases hle : Nat.ble x y
      · simp only [hle] at h; cases h
      · simp only [hle] at h
        exact List.mem_cons_of_mem x (mem_of_memSorted h)
    · exact List.mem_cons.mpr (Or.inl (Nat.beq_eq.mp hxy).symm)

theorem strictListNat_eq : ∀ xs : List ℕ, strictListNat xs = some xs
  | [] => rfl
  | x :: xs => by simp [strictListNat, forceNatK_eq, strictListNat_eq xs]

/-! ### `splitEO`, `ChunkTree`, and `WordStream` Soundness -/

theorem splitEO_lengths {α : Type} :
    ∀ xs : List α,
      (splitEO xs).1.length = (xs.length + 1) / 2 ∧
      (splitEO xs).2.length = xs.length / 2
  | [] => by simp [splitEO]
  | a :: rest => by
    rcases splitEO_lengths rest with ⟨h1, h2⟩
    simp only [splitEO]
    cases hsp : splitEO rest with
    | mk ev od =>
      rw [hsp] at h1 h2
      simp only [List.length_cons] at h1 h2 ⊢
      omega

theorem splitEO_getElem? {α : Type} :
    ∀ (xs : List α) (k : ℕ),
      (splitEO xs).1[k]? = xs[2 * k]? ∧
      (splitEO xs).2[k]? = xs[2 * k + 1]?
  | [], _ => by simp [splitEO]
  | _ :: rest, k => by
    have ih := splitEO_getElem? rest
    simp only [splitEO]
    cases hsp : splitEO rest with
    | mk ev od =>
      have hev : ∀ m, ev[m]? = rest[2 * m]? := fun m => by
        have := (ih m).1; simpa [hsp] using this
      have hod : ∀ m, od[m]? = rest[2 * m + 1]? := fun m => by
        have := (ih m).2; simpa [hsp] using this
      cases k with
      | zero =>
        simp [hev 0]
      | succ m =>
        have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        have e2 : 2 * (m + 1) + 1 = (2 * (m + 1)) + 1 := by omega
        refine ⟨?_, ?_⟩
        · rw [e1, List.getElem?_cons_succ, List.getElem?_cons_succ, hod m]
        · rw [e2, List.getElem?_cons_succ, hev (m + 1)]

theorem ChunkTree.get_ofList :
    ∀ (fuel : ℕ) (xs : List ℕ) (i : ℕ),
      xs.length ≤ 2 ^ fuel →
      (ChunkTree.ofList fuel xs).get i = xs[i]?.getD 0
  | fuel, [], i, _ => by cases fuel <;> cases i <;> rfl
  | fuel, [c], i, _ => by cases fuel <;> cases i <;> rfl
  | 0, _ :: _ :: _, _, hlen => by
    simp only [List.length_cons, pow_zero] at hlen; omega
  | fuel + 1, a :: b :: rest, i, hlen => by
    have hsp_len := splitEO_lengths (a :: b :: rest)
    have hsp_get := splitEO_getElem? (a :: b :: rest) (i / 2)
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    simp only [ChunkTree.ofList]
    cases hsp : splitEO (a :: b :: rest) with
    | mk ev od =>
      rw [hsp] at hsp_len hsp_get
      dsimp only at hsp_len hsp_get
      simp only [ChunkTree.get, nat_mod_eq, nat_div_eq]
      by_cases hev : i % 2 = 0
      · have hbeq : Nat.beq (i % 2) 0 = true := Nat.beq_eq.mpr hev
        rw [hbeq]
        dsimp only
        have hlen1 : ev.length ≤ 2 ^ fuel := by omega
        rw [ChunkTree.get_ofList fuel ev (i / 2) hlen1, hsp_get.1]
        have heq : 2 * (i / 2) = i := by omega
        rw [heq]
      · have hbeq : Nat.beq (i % 2) 0 = false := by
          have : i % 2 = 1 := by omega
          rw [this]; rfl
        rw [hbeq]
        dsimp only
        have hlen2 : od.length ≤ 2 ^ fuel := by omega
        rw [ChunkTree.get_ofList fuel od (i / 2) hlen2, hsp_get.2]
        have heq : 2 * (i / 2) + 1 = i := by omega
        rw [heq]

/-- Concatenates the 32-bit word lists of a `ChunkTree` stack from top to bottom. -/
def stackToWords32 : List ChunkTree → List ℕ
  | [] => []
  | t :: ts => t.toWords32 ++ stackToWords32 ts

/-- Remaining 32-bit words represented by a `WordStream` cursor. -/
def WordStream.toWords32 (ws : WordStream) : List ℕ :=
  wordsFromCur ws.rem ws.cur ++ stackToWords32 ws.stack

theorem unconsChunk_spec :
    ∀ (t : ChunkTree) (rest : List ChunkTree),
      unpackChunk16 (unconsChunk t rest).1 ++ stackToWords32 (unconsChunk t rest).2 =
        t.toWords32 ++ stackToWords32 rest
  | .leaf _, _ => rfl
  | .node l r, rest => by
    simp only [unconsChunk, ChunkTree.toWords32, List.append_assoc]
    exact unconsChunk_spec l (r :: rest)

theorem initStream_toWords32 (t : ChunkTree) :
    (initStream t).toWords32 = t.toWords32 := by
  simp [initStream, WordStream.toWords32, wordsFromCur, stackToWords32]

theorem pop32_lt_two_pow_32 (ws : WordStream) : (pop32 ws).1 < 2 ^ 32 := by
  have hmask : ∀ x : ℕ, Nat.land x mask32 < 2 ^ 32 := by
    intro x
    have hm : mask32 = 2 ^ 32 - 1 := by decide
    change (x &&& mask32) < 2 ^ 32
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt x (by positivity)
  rcases ws with ⟨cur, rem, stack⟩
  cases rem with
  | cons _ more =>
    simpa [pop32] using hmask cur
  | nil =>
    cases stack with
    | nil => simp [pop32]
    | cons t rest =>
      simp only [pop32]
      exact hmask (unconsChunk t rest).1

theorem pop32_toWords32 (ws : WordStream) :
    (pop32 ws).1 = ws.toWords32.headD 0 ∧
      (pop32 ws).2.toWords32 = ws.toWords32.tail := by
  rcases ws with ⟨cur, rem, stack⟩
  cases rem with
  | cons _ more =>
    simp [pop32, WordStream.toWords32, wordsFromCur]
  | nil =>
    cases stack with
    | nil =>
      simp [pop32, WordStream.toWords32, wordsFromCur, stackToWords32]
    | cons t rest =>
      have hunc := unconsChunk_spec t rest
      simp only [pop32, WordStream.toWords32, wordsFromCur, List.nil_append, stackToWords32]
      rw [← hunc]
      simp [unpackChunk16]

/-! ### `PTree` Lookup, Fast Unrolled Lookup, and Coverage Soundness -/

theorem strictPTreeList_eq : ∀ t : PTree (List ℕ), strictPTreeList t = some t
  | .empty => rfl
  | .leaf xs => by simp [strictPTreeList, strictListNat_eq xs]
  | .node l r => by simp [strictPTreeList, strictPTreeList_eq l, strictPTreeList_eq r]

theorem strictPTreeNat_eq : ∀ t : PTree ℕ, strictPTreeNat t = some t
  | .empty => rfl
  | .leaf _ => by simp [strictPTreeNat, forceNatK_eq]
  | .node l r => by simp [strictPTreeNat, strictPTreeNat_eq l, strictPTreeNat_eq r]

theorem PTree.lookup_ofList {α : Type} :
    ∀ (fuel : ℕ) (xs : List α) (i : ℕ),
      xs.length ≤ 2 ^ fuel → i < xs.length →
      (PTree.ofList fuel xs).lookup i = xs[i]?
  | _, [], _, _, hi => by simp at hi
  | fuel, [_], i, _, hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; cases fuel <;> rfl
  | 0, _ :: _ :: _, _, hlen, _ => by
    simp only [List.length_cons, pow_zero] at hlen; omega
  | fuel + 1, a :: b :: rest, i, hlen, hi => by
    have hsp_len := splitEO_lengths (a :: b :: rest)
    have hsp_get := splitEO_getElem? (a :: b :: rest) (i / 2)
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ]; omega
    simp only [PTree.ofList]
    cases hsp : splitEO (a :: b :: rest) with
    | mk ev od =>
      rw [hsp] at hsp_len hsp_get
      dsimp only at hsp_len hsp_get
      simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
      by_cases hev : i % 2 = 0
      · have hbeq : Nat.beq (i % 2) 0 = true := Nat.beq_eq.mpr hev
        rw [hbeq]
        dsimp only
        have hlen1 : ev.length ≤ 2 ^ fuel := by omega
        have hi1 : i / 2 < ev.length := by omega
        rw [PTree.lookup_ofList fuel ev (i / 2) hlen1 hi1, hsp_get.1]
        have heq : 2 * (i / 2) = i := by omega
        rw [heq]
      · have hbeq : Nat.beq (i % 2) 0 = false := by
          have : i % 2 = 1 := by omega
          rw [this]; rfl
        rw [hbeq]
        dsimp only
        have hlen2 : od.length ≤ 2 ^ fuel := by omega
        have hi2 : i / 2 < od.length := by omega
        rw [PTree.lookup_ofList fuel od (i / 2) hlen2 hi2, hsp_get.2]
        have heq : 2 * (i / 2) + 1 = i := by omega
        rw [heq]

private def ptreeDepth {α : Type} : PTree α → ℕ
  | .empty => 0
  | .leaf _ => 0
  | .node l r => 1 + max (ptreeDepth l) (ptreeDepth r)

private theorem ptreeLookupFast_eq_aux {α : Type} :
    ∀ (s : ℕ) (t : PTree α), ptreeDepth t ≤ s → ∀ j : ℕ, ptreeLookupFast t j = t.lookup j
  | _, .empty, _, _ => rfl
  | _, .leaf _, _, j => by cases j <;> rfl
  | 0, .node _ _, hs, _ => by simp [ptreeDepth] at hs
  | s + 1, .node .empty r, hs, j => by
    have hr : ptreeDepth r ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s r hr (j / 2)
    · rfl
  | s + 1, .node (.leaf a) r, hs, j => by
    have hr : ptreeDepth r ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s r hr (j / 2)
    · exact ptreeLookupFast_eq_aux s (.leaf a) (by simp [ptreeDepth]) (j / 2)
  | s + 1, .node (.node c0 c2) .empty, hs, j => by
    have hl : ptreeDepth (.node c0 c2) ≤ s := by simp only [ptreeDepth] at hs ⊢; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · rfl
    · exact ptreeLookupFast_eq_aux s (.node c0 c2) hl (j / 2)
  | s + 1, .node (.node c0 c2) (.leaf b), hs, j => by
    have hl : ptreeDepth (.node c0 c2) ≤ s := by simp only [ptreeDepth] at hs ⊢; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    cases Nat.beq (j % 2) 0
    · exact ptreeLookupFast_eq_aux s (.leaf b) (by simp [ptreeDepth]) (j / 2)
    · exact ptreeLookupFast_eq_aux s (.node c0 c2) hl (j / 2)
  | s + 1, .node (.node c0 c2) (.node c1 c3), hs, j => by
    have h0 : ptreeDepth c0 ≤ s := by simp [ptreeDepth] at hs; omega
    have h1 : ptreeDepth c1 ≤ s := by simp [ptreeDepth] at hs; omega
    have h2 : ptreeDepth c2 ≤ s := by simp [ptreeDepth] at hs; omega
    have h3 : ptreeDepth c3 ≤ s := by simp [ptreeDepth] at hs; omega
    simp only [ptreeLookupFast, forceNatK_eq, PTree.lookup, nat_div_eq, nat_mod_eq]
    have hj4 : (j / 2) / 2 = j / 4 := by omega
    have hcases : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega
    rcases hcases with hc0 | hc1 | hc2 | hc3
    · have hm1 : j % 2 = 0 := by omega
      have hm2 : (j / 2) % 2 = 0 := by omega
      rw [hc0, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c0 h0 (j / 4)
    · have hm1 : j % 2 = 1 := by omega
      have hm2 : (j / 2) % 2 = 0 := by omega
      rw [hc1, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c1 h1 (j / 4)
    · have hm1 : j % 2 = 0 := by omega
      have hm2 : (j / 2) % 2 = 1 := by omega
      rw [hc2, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c2 h2 (j / 4)
    · have hm1 : j % 2 = 1 := by omega
      have hm2 : (j / 2) % 2 = 1 := by omega
      rw [hc3, hm1, hm2, hj4]; exact ptreeLookupFast_eq_aux s c3 h3 (j / 4)

theorem ptreeLookupFast_eq {α : Type} (t : PTree α) (j : ℕ) :
    ptreeLookupFast t j = t.lookup j :=
  ptreeLookupFast_eq_aux (ptreeDepth t) t (le_refl _) j

theorem lookup_mapFalse {α : Type} (t : PTree α) (j : ℕ) :
    t.mapFalse.lookup j = (t.lookup j).map (fun _ => false) := by
  induction t generalizing j with
  | empty => rfl
  | leaf _ => cases j <;> rfl
  | node l r ihl ihr =>
    simp only [PTree.mapFalse, PTree.lookup, nat_mod_eq, nat_div_eq]
    cases Nat.beq (j % 2) 0
    · exact ihr (j / 2)
    · exact ihl (j / 2)

theorem lookup_markTrue {s s' : PTree Bool} {j : ℕ} (h : s.markTrue j = some s') :
    s.lookup j = some false ∧
      ∀ k, s'.lookup k = if k = j then some true else s.lookup k := by
  induction s generalizing s' j with
  | empty => simp [PTree.markTrue] at h
  | leaf b =>
    cases b with
    | false =>
      cases j with
      | zero =>
        simp only [PTree.markTrue, Option.some.injEq] at h
        subst h
        refine ⟨rfl, fun k => ?_⟩
        cases k <;> rfl
      | succ _ => simp [PTree.markTrue] at h
    | true =>
      cases j <;> simp [PTree.markTrue] at h
  | node l r ihl ihr =>
    simp only [PTree.markTrue, nat_mod_eq, nat_div_eq] at h
    by_cases hje : Nat.beq (j % 2) 0 = true
    · rw [hje] at h
      dsimp only at h
      cases hm : l.markTrue (j / 2) with
      | none => rw [hm] at h; simp at h
      | some l' =>
        rw [hm] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases ihl hm with ⟨hlj, hlk⟩
        have hjmod : j % 2 = 0 := Nat.beq_eq.mp hje
        refine ⟨?_, fun k => ?_⟩
        · simp [PTree.lookup, nat_mod_eq, nat_div_eq, hje, hlj]
        · simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
          by_cases hke : Nat.beq (k % 2) 0 = true
          · have hkmod : k % 2 = 0 := Nat.beq_eq.mp hke
            rw [hke]; dsimp only
            rw [hlk (k / 2)]
            have hiff : k / 2 = j / 2 ↔ k = j := by omega
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : k / 2 ≠ j / 2 := fun hh => hkj (hiff.mp hh)
              simp [hkj, hne]
          · have hkne : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr hke
            have hkmod : k % 2 ≠ 0 := fun hh => hke (Nat.beq_eq.mpr hh)
            have hkj : k ≠ j := by omega
            rw [hkne]; dsimp only
            simp [hkj]
    · have hjne : Nat.beq (j % 2) 0 = false := Bool.eq_false_iff.mpr hje
      rw [hjne] at h
      dsimp only at h
      cases hm : r.markTrue (j / 2) with
      | none => rw [hm] at h; simp at h
      | some r' =>
        rw [hm] at h
        simp only [Option.some.injEq] at h
        subst h
        rcases ihr hm with ⟨hrj, hrk⟩
        have hjmod : j % 2 = 1 := by
          have : j % 2 ≠ 0 := fun hh => hje (Nat.beq_eq.mpr hh)
          omega
        refine ⟨?_, fun k => ?_⟩
        · simp [PTree.lookup, nat_mod_eq, nat_div_eq, hjne, hrj]
        · simp only [PTree.lookup, nat_mod_eq, nat_div_eq]
          by_cases hke : Nat.beq (k % 2) 0 = true
          · have hkmod : k % 2 = 0 := Nat.beq_eq.mp hke
            have hkj : k ≠ j := by omega
            rw [hke]; dsimp only
            simp [hkj]
          · have hkne : Nat.beq (k % 2) 0 = false := Bool.eq_false_iff.mpr hke
            have hkmod : k % 2 = 1 := by
              have : k % 2 ≠ 0 := fun hh => hke (Nat.beq_eq.mpr hh)
              omega
            rw [hkne]; dsimp only
            rw [hrk (k / 2)]
            have hiff : k / 2 = j / 2 ↔ k = j := by omega
            by_cases hkj : k = j
            · subst hkj; simp
            · have hne : k / 2 ≠ j / 2 := fun hh => hkj (hiff.mp hh)
              simp [hkj, hne]

/-! ### Bitmask Range and Difference-Sieve Soundness -/

theorem bitIsSet_iff_testBit (mask z : ℕ) :
    bitIsSet mask z = true ↔ mask.testBit z = true := by
  unfold bitIsSet
  have h1 : Nat.land (Nat.shiftRight mask z) 1 = (mask >>> z) % 2 :=
    Nat.and_one_is_mod (mask >>> z)
  have h2 : (1 &&& (mask >>> z)) = (mask >>> z) % 2 := by
    rw [Nat.and_comm]
    exact Nat.and_one_is_mod (mask >>> z)
  rw [Nat.beq_eq, h1, Nat.testBit, h2]
  have hlt : (mask >>> z) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [bne_iff_ne, ne_eq]
  omega

theorem allBitsSet_sound {mask lo hi : ℕ} (h : allBitsSet mask lo hi = true) :
    ∀ z : ℕ, lo ≤ z → z < hi → mask.testBit z = true := by
  intro z hlo hhi
  unfold allBitsSet at h
  have hnot : Nat.ble hi lo = false := Bool.eq_false_iff.mpr fun hle => by
    have := Nat.ble_eq.mp hle; omega
  rw [hnot] at h
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.beq_eq] at h
  have h1 : (1 : ℕ) <<< (hi - lo) - 1 = 2 ^ (hi - lo) - 1 := by
    rw [Nat.shiftLeft_eq, one_mul]
  have hbit := congrArg (fun n => n.testBit (z - lo)) h
  change (((mask >>> lo) &&& (1 <<< (hi - lo) - 1)).testBit (z - lo) =
    (1 <<< (hi - lo) - 1).testBit (z - lo)) at hbit
  rw [h1, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one] at hbit
  have hsub : lo + (z - lo) = z := by omega
  have hlt : decide (z - lo < hi - lo) = true := decide_eq_true (by omega)
  rw [hsub, hlt, Bool.and_true] at hbit
  exact hbit

theorem skipOnes_ge_and_set (mask limit : ℕ) :
    ∀ (fuel cur : ℕ), cur ≤ skipOnes mask limit fuel cur ∧
      ∀ z : ℕ, cur ≤ z → z < skipOnes mask limit fuel cur → mask.testBit z = true
  | 0, cur => ⟨le_rfl, fun _ hlo hhi => absurd hhi (not_lt_of_ge hlo)⟩
  | fuel + 1, cur => by
    unfold skipOnes
    split_ifs with h
    · simp only [Bool.and_eq_true, bitIsSet_iff_testBit] at h
      obtain ⟨hle, hset⟩ := skipOnes_ge_and_set mask limit fuel (cur + 1)
      refine ⟨by omega, fun z hlo hhi => ?_⟩
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact h.2
      · exact hset z (by omega) hhi
    · exact ⟨le_rfl, fun _ hlo hhi => absurd hhi (not_lt_of_ge hlo)⟩

theorem addNewDiffs_testBit (cand : ℕ) :
    ∀ (xs : List ℕ) (acc d : ℕ),
      (addNewDiffs cand xs acc).testBit d = true ↔
        acc.testBit d = true ∨ ∃ s ∈ xs, cand - s = d
  | [], acc, d => by simp [addNewDiffs]
  | s :: ss, acc, d => by
    simp only [addNewDiffs, addNewDiffs_testBit cand ss, List.mem_cons]
    have hor : (Nat.lor acc (Nat.shiftLeft 1 (cand - s))).testBit d =
        (acc.testBit d || ((1 : ℕ) <<< (cand - s)).testBit d) := Nat.testBit_or _ _ _
    have hsh : ((1 : ℕ) <<< (cand - s)).testBit d = decide (cand - s = d) := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    rw [hor, hsh]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | h) | ⟨u, hu, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl rfl, h⟩
      · exact Or.inr ⟨u, Or.inr hu, rfl⟩
    · rintro (h | ⟨u, rfl | hu, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨u, hu, rfl⟩

theorem shiftOrList_testBit (mask : ℕ) :
    ∀ (xs : List ℕ) (acc z : ℕ),
      (shiftOrList mask xs acc).testBit z = true ↔
        acc.testBit z = true ∨ ∃ s ∈ xs, s ≤ z ∧ mask.testBit (z - s) = true
  | [], acc, z => by simp [shiftOrList]
  | s :: ss, acc, z => by
    simp only [shiftOrList, shiftOrList_testBit mask ss, List.mem_cons]
    have hor : (Nat.lor acc (Nat.shiftLeft mask s)).testBit z =
        (acc.testBit z || (mask <<< s).testBit z) := Nat.testBit_or _ _ _
    rw [hor, Nat.testBit_shiftLeft]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    constructor
    · rintro ((h | ⟨hle, hm⟩) | ⟨u, hu, hle, hm⟩)
      · exact Or.inl h
      · exact Or.inr ⟨s, Or.inl rfl, hle, hm⟩
      · exact Or.inr ⟨u, Or.inr hu, hle, hm⟩
    · rintro (h | ⟨u, rfl | hu, hle, hm⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨hle, hm⟩)
      · exact Or.inr ⟨u, hu, hle, hm⟩

/-! ### Biased-`Nat`, Zero-Bignum Ratio, and Contiguous Midpoint-Quadratic Band Soundness -/

theorem biasedToInt_eq (bias u : ℕ) :
    biasedToInt bias u = (u : ℤ) - (bias : ℤ) := by
  unfold biasedToInt
  by_cases h : bias ≤ u
  · simp only [Nat.ble_eq.mpr h, ↓reduceIte, Nat.sub_eq, Int.ofNat_eq_natCast]
    omega
  · have hnb : Nat.ble bias u = false :=
      Bool.eq_false_iff.mpr fun hb => h (Nat.ble_eq.mp hb)
    simp only [hnb, Bool.false_eq_true, ↓reduceIte, Nat.sub_eq]
    cases hsub : bias - u <;> simp [Int.negOfNat] <;> omega

theorem biasedToInt_intToBiased {bias : ℕ} {x : ℤ} (hx : -(bias : ℤ) ≤ x) :
    biasedToInt bias (intToBiased bias x) = x := by
  rw [biasedToInt_eq]
  cases x with
  | ofNat n =>
    simp only [intToBiased, Nat.add_eq, Int.ofNat_eq_natCast, Nat.cast_add]
    ring
  | negSucc n =>
    simp only [intToBiased, Nat.add_eq, Nat.sub_eq]
    omega

theorem checkBlockPowRatio_sound {p q scale blockLen : ℕ} {ratioTable : ℕ → ℕ}
    (hscale : 0 < scale) (hblock_pos : 0 < blockLen)
    (hblock : 2 * p ^ blockLen ≤ q ^ blockLen)
    (htab : ∀ r < blockLen, ratioTable r * p ^ r ≤ scale * q ^ r)
    {num den L : ℕ}
    (h : checkBlockPowRatio scale blockLen ratioTable num den L = true) :
    num * p ^ L ≤ den * q ^ L := by
  unfold checkBlockPowRatio at h
  have hble : scale * num ≤ ratioTable (L % blockLen) * (den <<< (L / blockLen)) :=
    Nat.ble_eq.mp h
  rw [Nat.shiftLeft_eq] at hble
  set k := L / blockLen
  set r := L % blockLen
  have hr_lt : r < blockLen := Nat.mod_lt L hblock_pos
  have hL_eq : blockLen * k + r = L := Nat.div_add_mod L blockLen
  have hpow_k : 2 ^ k * p ^ (blockLen * k) ≤ q ^ (blockLen * k) := by
    calc 2 ^ k * p ^ (blockLen * k)
      _ = (2 * p ^ blockLen) ^ k := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (q ^ blockLen) ^ k := Nat.pow_le_pow_left hblock k
      _ = q ^ (blockLen * k) := by rw [← Nat.pow_mul]
  have htab_r : ratioTable r * p ^ r ≤ scale * q ^ r := htab r hr_lt
  have hscaled : scale * (num * p ^ L) ≤ scale * (den * q ^ L) := by
    rw [← hL_eq, Nat.pow_add, Nat.pow_add]
    calc scale * (num * (p ^ (blockLen * k) * p ^ r))
      _ = (scale * num) * p ^ (blockLen * k) * p ^ r := by ring
      _ ≤ (ratioTable r * (den * 2 ^ k)) * p ^ (blockLen * k) * p ^ r :=
          Nat.mul_le_mul_right (p ^ r) (Nat.mul_le_mul_right (p ^ (blockLen * k)) hble)
      _ = den * ((2 ^ k * p ^ (blockLen * k)) * (ratioTable r * p ^ r)) := by ring
      _ ≤ den * (q ^ (blockLen * k) * (scale * q ^ r)) :=
          Nat.mul_le_mul_left den (Nat.mul_le_mul hpow_k htab_r)
      _ = scale * (den * (q ^ (blockLen * k) * q ^ r)) := by ring
  exact Nat.le_of_mul_le_mul_left hscaled hscale

private theorem pow33Ratio1024_table_ok :
    ∀ r < 23, pow33Ratio1024 r * 32 ^ r ≤ 1024 * 33 ^ r := by
  have hall : (List.range 23).all (fun r => decide (pow33Ratio1024 r * 32 ^ r ≤ 1024 * 33 ^ r)) =
      true := by decide
  intro r hr
  have hmem : r ∈ List.range 23 := List.mem_range.mpr hr
  exact of_decide_eq_true (List.all_eq_true.mp hall r hmem)

theorem checkPow33_32_sound {num den L : ℕ} (h : checkPow33_32 num den L = true) :
    num * 32 ^ L ≤ den * 33 ^ L :=
  checkBlockPowRatio_sound (by decide) (by decide) (by decide) pow33Ratio1024_table_ok h

/-- Quadratic lower-envelope validity of a `MidpointQuadStep` for `f : ℝ → ℝ` at grid `grid` and
value scale `valScale`. -/
def MidpointQuadStepValid (grid valScale d2Max : ℕ) (f : ℝ → ℝ) (st : MidpointQuadStep) : Prop :=
  let t0 : ℝ := ((st.a : ℝ) + (st.b : ℝ)) / (2 * (grid : ℝ))
  ∃ d1 : ℝ,
    (st.fLo : ℝ) / (valScale : ℝ) ≤ f t0 ∧
    |d1| ≤ (st.d1AbsHi : ℝ) / (valScale : ℝ) ∧
    ∀ t ∈ Set.Icc ((st.a : ℝ) / (grid : ℝ)) ((st.b : ℝ) / (grid : ℝ)),
      f t0 + d1 * (t - t0) - ((d2Max : ℝ) / (valScale : ℝ)) * (t - t0) ^ 2 / 2 ≤ f t

theorem checkMidpointQuadStep_sound {grid valScale d2Max : ℕ} {f : ℝ → ℝ} {st : MidpointQuadStep}
    (hgrid : 0 < grid) (hscale : 0 < valScale)
    (hchk : checkMidpointQuadStep grid d2Max st = true)
    (hval : MidpointQuadStepValid grid valScale d2Max f st) :
    st.a ≤ st.b ∧
      ∀ t ∈ Set.Icc ((st.a : ℝ) / (grid : ℝ)) ((st.b : ℝ) / (grid : ℝ)), 0 < f t := by
  unfold checkMidpointQuadStep at hchk
  rw [bool_casesOn_false_eq_and, Bool.and_eq_true] at hchk
  have hab : st.a ≤ st.b := Nat.ble_eq.mp hchk.1
  have hlt_nat :
      4 * grid * (st.b - st.a) * st.d1AbsHi + (st.b - st.a) * (st.b - st.a) * d2Max <
        8 * grid * grid * st.fLo := by
    simpa only [Nat.sub_eq, Nat.add_eq, Nat.mul_eq] using natLt_iff.mp hchk.2
  refine ⟨hab, fun t ht => ?_⟩
  rcases hval with ⟨d1, hfLo, hd1, hquad⟩
  set G : ℝ := (grid : ℝ)
  set S : ℝ := (valScale : ℝ)
  have hG : 0 < G := Nat.cast_pos.mpr hgrid
  have hS : 0 < S := Nat.cast_pos.mpr hscale
  set t0 : ℝ := ((st.a : ℝ) + (st.b : ℝ)) / (2 * G)
  set W : ℝ := (st.b : ℝ) - (st.a : ℝ)
  have hW_cast : ((st.b - st.a : ℕ) : ℝ) = W := by
    dsimp [W]; exact Nat.cast_sub hab
  have hW_nonneg : 0 ≤ W := by
    rw [← hW_cast]; exact Nat.cast_nonneg _
  rcases ht with ⟨ht_lo, ht_hi⟩
  have hdiff_lo : -(W / (2 * G)) ≤ t - t0 := by
    have : (st.a : ℝ) / G - t0 = -(W / (2 * G)) := by
      dsimp [t0, W]; field_simp [ne_of_gt hG]; ring
    linarith
  have hdiff_hi : t - t0 ≤ W / (2 * G) := by
    have : (st.b : ℝ) / G - t0 = W / (2 * G) := by
      dsimp [t0, W]; field_simp [ne_of_gt hG]; ring
    linarith
  have habs_diff : |t - t0| ≤ W / (2 * G) := abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩
  have hsq_le : (t - t0) ^ 2 ≤ (W / (2 * G)) ^ 2 := by
    rw [← sq_abs (t - t0)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_diff 2
  have hlin_bound : -(((st.d1AbsHi : ℝ) / S) * (W / (2 * G))) ≤ d1 * (t - t0) := by
    have h1 : -(d1 * (t - t0)) ≤ |d1 * (t - t0)| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 : |d1| * |t - t0| ≤ ((st.d1AbsHi : ℝ) / S) * (W / (2 * G)) :=
      mul_le_mul hd1 habs_diff (abs_nonneg _) (by positivity)
    linarith
  have hquad_term :
      ((d2Max : ℝ) / S) * (t - t0) ^ 2 / 2 ≤ ((d2Max : ℝ) / S) * (W / (2 * G)) ^ 2 / 2 := by
    have hnonneg : 0 ≤ (d2Max : ℝ) / S := by positivity
    nlinarith
  have hnum_pos :
      4 * G * W * (st.d1AbsHi : ℝ) + W * W * (d2Max : ℝ) < 8 * G * G * (st.fLo : ℝ) := by
    have hcast :
        (((4 * grid * (st.b - st.a) * st.d1AbsHi +
            (st.b - st.a) * (st.b - st.a) * d2Max : ℕ) : ℝ)) <
          ((8 * grid * grid * st.fLo : ℕ) : ℝ) := by
      exact_mod_cast hlt_nat
    push_cast [hW_cast] at hcast
    linarith
  have hpos_rhs :
      0 < (st.fLo : ℝ) / S - ((st.d1AbsHi : ℝ) / S) * (W / (2 * G)) -
        ((d2Max : ℝ) / S) * (W / (2 * G)) ^ 2 / 2 := by
    have hden : 0 < 8 * G * G * S := by positivity
    have heq :
        (st.fLo : ℝ) / S - ((st.d1AbsHi : ℝ) / S) * (W / (2 * G)) -
            ((d2Max : ℝ) / S) * (W / (2 * G)) ^ 2 / 2 =
          (8 * G * G * (st.fLo : ℝ) -
            (4 * G * W * (st.d1AbsHi : ℝ) + W * W * (d2Max : ℝ))) / (8 * G * G * S) := by
      field_simp [ne_of_gt hG, ne_of_gt hS]
      ring
    rw [heq]
    exact div_pos (by linarith) hden
  have hft_ge := hquad t ⟨ht_lo, ht_hi⟩
  linarith

theorem checkContiguousQuadChainFast_eq (grid d2Max : ℕ) :
    ∀ (cur tEnd : ℕ) (steps : List MidpointQuadStep),
      checkContiguousQuadChainFast grid d2Max cur tEnd steps =
        checkContiguousQuadChain grid d2Max cur tEnd steps
  | cur, tEnd, [] => rfl
  | cur, tEnd, st :: rest => by
    simp only [checkContiguousQuadChainFast, checkContiguousQuadChain, forceNatK_eq,
      checkContiguousQuadChainFast_eq grid d2Max st.b tEnd rest]

theorem checkContiguousQuadChain_append (grid d2Max : ℕ) :
    ∀ (s1 s2 : List MidpointQuadStep) (tStart tMid tEnd : ℕ),
      checkContiguousQuadChain grid d2Max tStart tMid s1 = true →
      checkContiguousQuadChain grid d2Max tMid tEnd s2 = true →
      checkContiguousQuadChain grid d2Max tStart tEnd (s1 ++ s2) = true
  | [], s2, tStart, tMid, tEnd, h1, h2 => by
    have heq : tStart = tMid := Nat.beq_eq.mp h1
    subst heq
    simpa using h2
  | st :: rest, s2, tStart, tMid, tEnd, h1, h2 => by
    simp only [List.cons_append, checkContiguousQuadChain] at h1 ⊢
    rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true]
      at h1 ⊢
    exact ⟨h1.1, h1.2.1, checkContiguousQuadChain_append grid d2Max rest s2 st.b tMid tEnd h1.2.2 h2⟩

theorem checkContiguousQuadChain_pos_on_Icc {grid valScale d2Max : ℕ} {f : ℝ → ℝ}
    (hgrid : 0 < grid) (hscale : 0 < valScale) :
    ∀ {steps : List MidpointQuadStep} {tStart tEnd : ℕ},
      steps ≠ [] →
      checkContiguousQuadChain grid d2Max tStart tEnd steps = true →
      (∀ st ∈ steps, MidpointQuadStepValid grid valScale d2Max f st) →
      tStart ≤ tEnd ∧
        ∀ t ∈ Set.Icc ((tStart : ℝ) / (grid : ℝ)) ((tEnd : ℝ) / (grid : ℝ)), 0 < f t
  | [], _, _, hne, _, _ => absurd rfl hne
  | [st], tStart, tEnd, _, hchk, hval => by
    simp only [checkContiguousQuadChain] at hchk
    rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true]
      at hchk
    have ha : st.a = tStart := Nat.beq_eq.mp hchk.1
    have hb : st.b = tEnd := Nat.beq_eq.mp hchk.2.2
    rcases checkMidpointQuadStep_sound hgrid hscale hchk.2.1 (hval st List.mem_cons_self) with
      ⟨hab, hpos⟩
    subst ha; subst hb
    exact ⟨hab, hpos⟩
  | st :: st2 :: more, tStart, tEnd, _, hchk, hval => by
    simp only [checkContiguousQuadChain] at hchk
    rw [bool_rec_false_eq_and, bool_rec_false_eq_and, Bool.and_eq_true, Bool.and_eq_true]
      at hchk
    have ha : st.a = tStart := Nat.beq_eq.mp hchk.1
    subst ha
    rcases checkMidpointQuadStep_sound hgrid hscale hchk.2.1 (hval st List.mem_cons_self) with
      ⟨hab1, hpos1⟩
    rcases checkContiguousQuadChain_pos_on_Icc hgrid hscale (List.cons_ne_nil st2 more) hchk.2.2
      (fun s hs => hval s (List.mem_cons_of_mem st hs)) with ⟨hab2, hpos2⟩
    refine ⟨le_trans hab1 hab2, fun t ht => ?_⟩
    by_cases hmid : t ≤ (st.b : ℝ) / (grid : ℝ)
    · exact hpos1 t ⟨ht.1, hmid⟩
    · exact hpos2 t ⟨le_of_lt (lt_of_not_ge hmid), ht.2⟩

end TruthMines.PureKernelStream
