/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.TuringDegree

/-!
# Oracle Partial Recursive Codes, Step-Bounded Evaluation, and the Use Principle

This module defines an explicit Gödel numbering `OracleCode` for oracle partial recursive
functions, mirroring `Nat.Partrec.Code` with an additional `oracle` constructor, and establishes:

1. **Oracle Enumeration Theorem** (`turingReducible_iff_exists_code`):
   `f ≤ᵀ g ↔ ∃ c : OracleCode, evalOracle g c = f`, connecting `OracleCode` directly to
   Mathlib's `Nat.RecursiveIn` and `TuringReducible` (`≤ᵀ`).
2. **Step-Bounded Oracle Evaluation and Use Principle** (`evalnOracle`, `evalnOracle_use`,
   `evalnOracle_mono`, `evalnOracle_sound`, `evalnOracle_complete`):
   a step-bounded evaluator `evalnOracle k σ c n` that queries the oracle only at arguments `< k`,
   giving the classical use principle and soundness/completeness for total oracles.
3. **Primitive Recursive Bitmask Evaluator** (`evalnBitmask`, `primrec_evalnBitmask`):
   a primitive recursive specialization to finite-bitmask oracles encoded via `Nat.testBit`,
   bridged to characteristic partial functions `charPart P` of predicates `P : ℕ → Prop`.

## References

- P. Odifreddi, *Classical Recursion Theory*, Vol. I, North-Holland, 1989, Chapter II.
- R. I. Soare, *Turing Computability: Theory and Applications*, Springer, 2016, Chapter 3.
-/

@[expose] public section

set_option autoImplicit false

open Encodable Denumerable
open scoped Computability

namespace TruthMines.Core.Computability.FriedbergMuchnik

/-! ### Oracle partial recursive codes -/

/-- Codes for oracle partial recursive functions `ℕ →. ℕ`, extending `Nat.Partrec.Code` with an
explicit `oracle` query constructor. -/
inductive OracleCode : Type
  | zero : OracleCode
  | succ : OracleCode
  | left : OracleCode
  | right : OracleCode
  | oracle : OracleCode
  | pair : OracleCode → OracleCode → OracleCode
  | comp : OracleCode → OracleCode → OracleCode
  | prec : OracleCode → OracleCode → OracleCode
  | rfind' : OracleCode → OracleCode
  deriving DecidableEq

compile_inductive% OracleCode

namespace OracleCode

instance instInhabited : Inhabited OracleCode := ⟨zero⟩

/-- Code for the constant function returning `n`. -/
protected def const : ℕ → OracleCode
  | 0 => zero
  | n + 1 => comp succ (OracleCode.const n)

/-- Code for the identity function `ℕ → ℕ`. -/
protected def id : OracleCode := pair left right

/-- Currying a binary-encoded code `c` with first argument `n`. -/
def curry (c : OracleCode) (n : ℕ) : OracleCode :=
  comp c (pair (OracleCode.const n) OracleCode.id)

/-- Embed an ordinary `Nat.Partrec.Code` (making no oracle calls) into `OracleCode`. -/
def ofCode : Nat.Partrec.Code → OracleCode
  | .zero => zero
  | .succ => succ
  | .left => left
  | .right => right
  | .pair cf cg => pair (ofCode cf) (ofCode cg)
  | .comp cf cg => comp (ofCode cf) (ofCode cg)
  | .prec cf cg => prec (ofCode cf) (ofCode cg)
  | .rfind' cf => rfind' (ofCode cf)

/-- Replace every `oracle` leaf in `c` with the oracle code `d`. -/
def substOracle (c d : OracleCode) : OracleCode :=
  match c with
  | zero => zero
  | succ => succ
  | left => left
  | right => right
  | oracle => d
  | pair cf cg => pair (cf.substOracle d) (cg.substOracle d)
  | comp cf cg => comp (cf.substOracle d) (cg.substOracle d)
  | prec cf cg => prec (cf.substOracle d) (cg.substOracle d)
  | rfind' cf => rfind' (cf.substOracle d)

/-- Gödel encoding of `OracleCode` as a natural number using 5 base tags (`0..4`) and
mod-4 / div-4 compound tags (`4 * payload + 5..8`). -/
def encodeCode : OracleCode → ℕ
  | zero => 0
  | succ => 1
  | left => 2
  | right => 3
  | oracle => 4
  | pair cf cg => 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5
  | comp cf cg => 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 6
  | prec cf cg => 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 7
  | rfind' cf => 4 * encodeCode cf + 8

/-- Decoder inverse to `encodeCode`, dispatching on `n < 5` and `(n - 5) % 4`. -/
def ofNatCode (n : ℕ) : OracleCode :=
  if h : n < 5 then
    match n with
    | 0 => zero
    | 1 => succ
    | 2 => left
    | 3 => right
    | _ => oracle
  else
    let tag := (n - 5) % 4
    let payload := (n - 5) / 4
    have hpayload : payload < n := by omega
    have _h1 : payload.unpair.1 < n := lt_of_le_of_lt payload.unpair_left_le hpayload
    have _h2 : payload.unpair.2 < n := lt_of_le_of_lt payload.unpair_right_le hpayload
    if tag = 0 then
      pair (ofNatCode payload.unpair.1) (ofNatCode payload.unpair.2)
    else if tag = 1 then
      comp (ofNatCode payload.unpair.1) (ofNatCode payload.unpair.2)
    else if tag = 2 then
      prec (ofNatCode payload.unpair.1) (ofNatCode payload.unpair.2)
    else
      rfind' (ofNatCode payload)

private theorem encodeCode_ofNatCode : ∀ n, encodeCode (ofNatCode n) = n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : n < 5
    · unfold ofNatCode
      simp only [hlt, ↓reduceDIte]
      rcases n with _ | _ | _ | _ | _ | n
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · omega
    · unfold ofNatCode
      simp only [hlt, ↓reduceDIte]
      set payload := (n - 5) / 4
      have hpayload : payload < n := by omega
      have h1 : payload.unpair.1 < n := lt_of_le_of_lt payload.unpair_left_le hpayload
      have h2 : payload.unpair.2 < n := lt_of_le_of_lt payload.unpair_right_le hpayload
      have hcases : (n - 5) % 4 = 0 ∨ (n - 5) % 4 = 1 ∨ (n - 5) % 4 = 2 ∨ (n - 5) % 4 = 3 := by
        omega
      rcases hcases with htag | htag | htag | htag
      · simp only [htag, ↓reduceIte, encodeCode, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · simp only [htag, Nat.one_ne_zero, ↓reduceIte, encodeCode, ih _ h1, ih _ h2,
          Nat.pair_unpair]; omega
      · simp only [htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, encodeCode,
          ih _ h1, ih _ h2, Nat.pair_unpair]; omega
      · simp only [htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, encodeCode,
          ih _ hpayload]; omega

private theorem ofNatCode_encodeCode (c : OracleCode) : ofNatCode (encodeCode c) = c := by
  induction c with
  | zero | succ | left | right | oracle =>
    unfold encodeCode ofNatCode; rfl
  | pair cf cg ihf ihg =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5 < 5 := by omega
    have hsub : 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 5 - 5 =
        4 * Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    have hmod : (4 * Nat.pair (encodeCode cf) (encodeCode cg)) % 4 = 0 := by omega
    have hdiv : (4 * Nat.pair (encodeCode cf) (encodeCode cg)) / 4 =
        Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, ↓reduceIte, Nat.unpair_pair, ihf, ihg]
  | comp cf cg ihf ihg =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 6 < 5 := by omega
    have hsub : 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 6 - 5 =
        4 * Nat.pair (encodeCode cf) (encodeCode cg) + 1 := by omega
    have hmod : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 1) % 4 = 1 := by omega
    have hdiv : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 1) / 4 =
        Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, Nat.one_ne_zero, ↓reduceIte,
      Nat.unpair_pair, ihf, ihg]
  | prec cf cg ihf ihg =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 7 < 5 := by omega
    have hsub : 4 * Nat.pair (encodeCode cf) (encodeCode cg) + 7 - 5 =
        4 * Nat.pair (encodeCode cf) (encodeCode cg) + 2 := by omega
    have hmod : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 2) % 4 = 2 := by omega
    have hdiv : (4 * Nat.pair (encodeCode cf) (encodeCode cg) + 2) / 4 =
        Nat.pair (encodeCode cf) (encodeCode cg) := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      ↓reduceIte, Nat.unpair_pair, ihf, ihg]
  | rfind' cf ihf =>
    unfold encodeCode ofNatCode
    have hge : ¬ 4 * encodeCode cf + 8 < 5 := by omega
    have hsub : 4 * encodeCode cf + 8 - 5 = 4 * encodeCode cf + 3 := by omega
    have hmod : (4 * encodeCode cf + 3) % 4 = 3 := by omega
    have hdiv : (4 * encodeCode cf + 3) / 4 = encodeCode cf := by omega
    simp only [hge, ↓reduceDIte, hsub, hmod, hdiv, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
      ↓reduceIte, ihf]

instance instDenumerable : Denumerable OracleCode :=
  Denumerable.mk'
    { toFun := encodeCode
      invFun := ofNatCode
      left_inv := private ofNatCode_encodeCode
      right_inv := private encodeCode_ofNatCode }

theorem encodeCode_eq : encode = encodeCode := rfl
theorem ofNatCode_eq : ofNat OracleCode = ofNatCode := rfl

theorem encode_lt_pair (cf cg : OracleCode) :
    encode cf < encode (pair cf cg) ∧ encode cg < encode (pair cf cg) := by
  simp only [encodeCode_eq, encodeCode]
  have h1 := Nat.left_le_pair (encodeCode cf) (encodeCode cg)
  have h2 := Nat.right_le_pair (encodeCode cf) (encodeCode cg)
  omega

theorem encode_lt_comp (cf cg : OracleCode) :
    encode cf < encode (comp cf cg) ∧ encode cg < encode (comp cf cg) := by
  simp only [encodeCode_eq, encodeCode]
  have h1 := Nat.left_le_pair (encodeCode cf) (encodeCode cg)
  have h2 := Nat.right_le_pair (encodeCode cf) (encodeCode cg)
  omega

theorem encode_lt_prec (cf cg : OracleCode) :
    encode cf < encode (prec cf cg) ∧ encode cg < encode (prec cf cg) := by
  simp only [encodeCode_eq, encodeCode]
  have h1 := Nat.left_le_pair (encodeCode cf) (encodeCode cg)
  have h2 := Nat.right_le_pair (encodeCode cf) (encodeCode cg)
  omega

theorem encode_lt_rfind' (cf : OracleCode) : encode cf < encode (rfind' cf) := by
  simp only [encodeCode_eq, encodeCode]
  omega

section PrimrecConstructors
open Primrec

private theorem primrec_binTag (k : ℕ) :
    Primrec fun p : OracleCode × OracleCode =>
      4 * Nat.pair (encode p.1) (encode p.2) + k :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst)
        (Primrec.encode.comp Primrec.snd)))
    (Primrec.const k)

theorem primrec₂_pair : Primrec₂ pair := by
  refine Primrec₂.mk (Primrec.encode_iff.1 ?_)
  exact (primrec_binTag 5).of_eq fun _ => rfl

theorem primrec₂_comp : Primrec₂ comp := by
  refine Primrec₂.mk (Primrec.encode_iff.1 ?_)
  exact (primrec_binTag 6).of_eq fun _ => rfl

theorem primrec₂_prec : Primrec₂ prec := by
  refine Primrec₂.mk (Primrec.encode_iff.1 ?_)
  exact (primrec_binTag 7).of_eq fun _ => rfl

theorem primrec_rfind' : Primrec rfind' := by
  refine Primrec.encode_iff.1 ?_
  exact (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 4) Primrec.encode)
    (Primrec.const 8)).of_eq fun _ => rfl

/-- Structural recursion on `OracleCode` is primitive recursive, proved directly via strong
recursion on `encode c` using the mod-4 / div-4 tag decomposition. -/
theorem primrec_recOn {α σ} [Primcodable α] [Primcodable σ]
    {c : α → OracleCode} (hc : Primrec c)
    {z : α → σ} (hz : Primrec z)
    {s : α → σ} (hs : Primrec s)
    {l : α → σ} (hl : Primrec l)
    {r : α → σ} (hr : Primrec r)
    {o : α → σ} (ho : Primrec o)
    {pr : α → OracleCode → OracleCode → σ → σ → σ}
    (hpr : Primrec fun a : α × OracleCode × OracleCode × σ × σ =>
      pr a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {co : α → OracleCode → OracleCode → σ → σ → σ}
    (hco : Primrec fun a : α × OracleCode × OracleCode × σ × σ =>
      co a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {pc : α → OracleCode → OracleCode → σ → σ → σ}
    (hpc : Primrec fun a : α × OracleCode × OracleCode × σ × σ =>
      pc a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2)
    {rf : α → OracleCode → σ → σ}
    (hrf : Primrec fun a : α × OracleCode × σ => rf a.1 a.2.1 a.2.2) :
    let F (a : α) (c : OracleCode) : σ :=
      OracleCode.recOn c (z a) (s a) (l a) (r a) (o a) (pr a) (co a) (pc a) (rf a)
    Primrec fun a => F a (c a) := by
  intro F
  let step : α × List σ → Option σ := fun p =>
    let a := p.1
    let hist := p.2
    let n := hist.length
    if n = 0 then some (z a)
    else if n = 1 then some (s a)
    else if n = 2 then some (l a)
    else if n = 3 then some (r a)
    else if n = 4 then some (o a)
    else
      let tag := (n - 5) % 4
      let payload := (n - 5) / 4
      if tag = 3 then
        (hist[payload]?).map fun h0 => rf a (ofNat OracleCode payload) h0
      else
        (hist[payload.unpair.1]?).bind fun h1 =>
          (hist[payload.unpair.2]?).map fun h2 =>
            let c1 := ofNat OracleCode payload.unpair.1
            let c2 := ofNat OracleCode payload.unpair.2
            if tag = 0 then pr a c1 c2 h1 h2
            else if tag = 1 then co a c1 c2 h1 h2
            else pc a c1 c2 h1 h2
  have ha : Primrec (fun p : α × List σ => p.1) := Primrec.fst
  have hhist : Primrec (fun p : α × List σ => p.2) := Primrec.snd
  have hn : Primrec (fun p : α × List σ => p.2.length) := Primrec.list_length.comp hhist
  have hshift : Primrec (fun p : α × List σ => p.2.length - 5) :=
    Primrec.nat_sub.comp hn (Primrec.const 5)
  have htag : Primrec (fun p : α × List σ => (p.2.length - 5) % 4) :=
    Primrec.nat_mod.comp hshift (Primrec.const 4)
  have hpay : Primrec (fun p : α × List σ => (p.2.length - 5) / 4) :=
    Primrec.nat_div.comp hshift (Primrec.const 4)
  have hpay1 : Primrec (fun p : α × List σ => ((p.2.length - 5) / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hpay)
  have hpay2 : Primrec (fun p : α × List σ => ((p.2.length - 5) / 4).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hpay)
  have hrf_branch : Primrec fun p : α × List σ =>
      (p.2[(p.2.length - 5) / 4]?).map fun h0 =>
        rf p.1 (ofNat OracleCode ((p.2.length - 5) / 4)) h0 := by
    refine Primrec.option_map (Primrec.list_getElem?.comp hhist hpay) (Primrec₂.mk ?_)
    exact hrf.comp <|
      (ha.comp Primrec.fst).pair <|
        ((Primrec.ofNat OracleCode).comp (hpay.comp Primrec.fst)).pair Primrec.snd
  have hbin_branch : Primrec fun p : α × List σ =>
      (p.2[((p.2.length - 5) / 4).unpair.1]?).bind fun h1 =>
        (p.2[((p.2.length - 5) / 4).unpair.2]?).map fun h2 =>
          let c1 := ofNat OracleCode ((p.2.length - 5) / 4).unpair.1
          let c2 := ofNat OracleCode ((p.2.length - 5) / 4).unpair.2
          if (p.2.length - 5) % 4 = 0 then pr p.1 c1 c2 h1 h2
          else if (p.2.length - 5) % 4 = 1 then co p.1 c1 c2 h1 h2
          else pc p.1 c1 c2 h1 h2 := by
    refine Primrec.option_bind (Primrec.list_getElem?.comp hhist hpay1) (Primrec₂.mk ?_)
    refine Primrec.option_map
      (Primrec.list_getElem?.comp (hhist.comp Primrec.fst) (hpay2.comp Primrec.fst))
      (Primrec₂.mk ?_)
    have hp0 : Primrec (fun q : ((α × List σ) × σ) × σ => q.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hargs : Primrec fun q : ((α × List σ) × σ) × σ =>
        (q.1.1.1,
         ofNat OracleCode ((q.1.1.2.length - 5) / 4).unpair.1,
         ofNat OracleCode ((q.1.1.2.length - 5) / 4).unpair.2,
         q.1.2, q.2) :=
      (ha.comp hp0).pair <|
        ((Primrec.ofNat OracleCode).comp (hpay1.comp hp0)).pair <|
          ((Primrec.ofNat OracleCode).comp (hpay2.comp hp0)).pair <|
            (Primrec.snd.comp Primrec.fst).pair Primrec.snd
    exact Primrec.ite (Primrec.eq.comp (htag.comp hp0) (Primrec.const 0)) (hpr.comp hargs)
      (Primrec.ite (Primrec.eq.comp (htag.comp hp0) (Primrec.const 1)) (hco.comp hargs)
        (hpc.comp hargs))
  have hstep : Primrec₂ (fun a hist => step (a, hist)) := by
    refine Primrec₂.mk ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 0)) (Primrec.option_some.comp (hz.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 1)) (Primrec.option_some.comp (hs.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 2)) (Primrec.option_some.comp (hl.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 3)) (Primrec.option_some.comp (hr.comp ha)) ?_
    refine Primrec.ite (Primrec.eq.comp hn (Primrec.const 4)) (Primrec.option_some.comp (ho.comp ha)) ?_
    exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hrf_branch hbin_branch
  have hrec : Primrec fun p : α × ℕ => F p.1 (ofNat OracleCode p.2) := by
    refine Primrec.nat_strong_rec (fun a n => F a (ofNat OracleCode n)) hstep ?_
    intro a n
    dsimp only [step]
    have hlen : ((List.range n).map fun k => F a (ofNat OracleCode k)).length = n := by simp
    rw [hlen]
    by_cases hlt : n < 5
    · rcases n with _ | _ | _ | _ | _ | n
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · simp [F, ofNatCode_eq, ofNatCode]
      · omega
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n ≠ 1 := by omega
      have hne2 : n ≠ 2 := by omega
      have hne3 : n ≠ 3 := by omega
      have hne4 : n ≠ 4 := by omega
      simp only [hne0, hne1, hne2, hne3, hne4, ↓reduceIte]
      set payload := (n - 5) / 4
      have hpayload : payload < n := by omega
      have h1 : payload.unpair.1 < n := lt_of_le_of_lt payload.unpair_left_le hpayload
      have h2 : payload.unpair.2 < n := lt_of_le_of_lt payload.unpair_right_le hpayload
      have hget : ∀ k, k < n →
          ((List.range n).map fun j => F a (ofNat OracleCode j))[k]? =
            some (F a (ofNat OracleCode k)) := fun k hk => by
        rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_map, List.getElem_range]
      have hcases : (n - 5) % 4 = 0 ∨ (n - 5) % 4 = 1 ∨ (n - 5) % 4 = 2 ∨ (n - 5) % 4 = 3 := by
        omega
      rcases hcases with htag | htag | htag | htag
      · simp only [htag, Nat.reduceEqDiff, ↓reduceIte, hget _ h1, hget _ h2,
          Option.bind_some, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, ↓reduceIte, F, ofNatCode_eq]
        rfl
      · simp only [htag, Nat.reduceEqDiff, Nat.one_ne_zero, ↓reduceIte, hget _ h1, hget _ h2,
          Option.bind_some, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, Nat.one_ne_zero, ↓reduceIte, F, ofNatCode_eq]
        rfl
      · simp only [htag, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, ↓reduceIte, hget _ h1, hget _ h2,
          Option.bind_some, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          F, ofNatCode_eq]
        rfl
      · simp only [htag, ↓reduceIte, hget _ hpayload, Option.map_some, Option.some.injEq]
        conv_rhs => rw [ofNatCode_eq]; unfold ofNatCode
        simp only [hlt, ↓reduceDIte, htag, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte,
          F, ofNatCode_eq]
        rfl
  exact (hrec.comp (Primrec.id.pair (Primrec.encode.comp hc))).of_eq fun a => by
    simp [Denumerable.ofNat_encode]

theorem primrec_const : Primrec OracleCode.const :=
  (_root_.Primrec.id.nat_iterate (_root_.Primrec.const zero)
    (primrec₂_comp.comp (_root_.Primrec.const succ) Primrec.snd).to₂).of_eq
    fun n => by
      simp only [id_eq]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        rfl

theorem primrec₂_curry : Primrec₂ curry :=
  primrec₂_comp.comp Primrec.fst <|
    primrec₂_pair.comp (primrec_const.comp Primrec.snd) (_root_.Primrec.const OracleCode.id)

theorem primrec_substOracle (d : OracleCode) : Primrec (fun c : OracleCode => c.substOracle d) := by
  refine (primrec_recOn Primrec.id
    (_root_.Primrec.const zero)
    (_root_.Primrec.const succ)
    (_root_.Primrec.const left)
    (_root_.Primrec.const right)
    (_root_.Primrec.const d)
    (pr := fun _ _ _ hf hg => pair hf hg)
      (primrec₂_pair.comp (fst.comp <| snd.comp <| snd.comp snd)
        (snd.comp <| snd.comp <| snd.comp snd))
    (co := fun _ _ _ hf hg => comp hf hg)
      (primrec₂_comp.comp (fst.comp <| snd.comp <| snd.comp snd)
        (snd.comp <| snd.comp <| snd.comp snd))
    (pc := fun _ _ _ hf hg => prec hf hg)
      (primrec₂_prec.comp (fst.comp <| snd.comp <| snd.comp snd)
        (snd.comp <| snd.comp <| snd.comp snd))
    (rf := fun _ _ hf => rfind' hf)
      (primrec_rfind'.comp (snd.comp snd))).of_eq fun c => ?_
  dsimp only [id_eq]
  induction c with
  | zero | succ | left | right | oracle => rfl
  | pair cf cg ihf ihg => exact congrArg₂ pair ihf ihg
  | comp cf cg ihf ihg => exact congrArg₂ comp ihf ihg
  | prec cf cg ihf ihg => exact congrArg₂ prec ihf ihg
  | rfind' cf ihf => exact congrArg rfind' ihf

end PrimrecConstructors

end OracleCode

/-! ### Oracle evaluation and the Oracle Enumeration Theorem -/

/-- Interpretation of an `OracleCode` relative to a partial oracle `g : ℕ →. ℕ`. -/
def evalOracle (g : ℕ →. ℕ) : OracleCode → ℕ →. ℕ
  | .zero => pure 0
  | .succ => Nat.succ
  | .left => ↑fun n : ℕ => n.unpair.1
  | .right => ↑fun n : ℕ => n.unpair.2
  | .oracle => g
  | .pair cf cg => fun n => Nat.pair <$> evalOracle g cf n <*> evalOracle g cg n
  | .comp cf cg => fun n => evalOracle g cg n >>= evalOracle g cf
  | .prec cf cg =>
    Nat.unpaired fun a n =>
      n.rec (evalOracle g cf a) fun y IH => do
        let i ← IH
        evalOracle g cg (Nat.pair a (Nat.pair y i))
  | .rfind' cf =>
    Nat.unpaired fun a m =>
      (Nat.rfind fun n => (fun k => k = 0) <$> evalOracle g cf (Nat.pair a (n + m))).map (· + m)

@[simp]
theorem evalOracle_const (g : ℕ →. ℕ) : ∀ n m, evalOracle g (OracleCode.const n) m = Part.some n
  | 0, _ => rfl
  | n + 1, m => by
    simp only [OracleCode.const, evalOracle, evalOracle_const g n m]
    exact Part.bind_some_eq_map _ _ |>.trans (by rfl)

@[simp]
theorem evalOracle_id (g : ℕ →. ℕ) (n : ℕ) : evalOracle g OracleCode.id n = Part.some n := by
  simp [OracleCode.id, evalOracle, Seq.seq, Part.map_eq_map]

@[simp]
theorem evalOracle_curry (g : ℕ →. ℕ) (c : OracleCode) (n x : ℕ) :
    evalOracle g (c.curry n) x = evalOracle g c (Nat.pair n x) := by
  simp only [OracleCode.curry, evalOracle, evalOracle_const, evalOracle_id, Seq.seq,
    Part.map_eq_map, Part.bind_some, Part.map_some]
  exact Part.ext fun y => by
    change y ∈ (Part.some (Nat.pair n x)).bind (fun z => evalOracle g c z) ↔ _
    simp

theorem evalOracle_ofCode (g : ℕ →. ℕ) (c : Nat.Partrec.Code) :
    evalOracle g (OracleCode.ofCode c) = c.eval := by
  induction c with
  | zero | succ | left | right => rfl
  | pair cf cg ihf ihg =>
    ext n x; simp [OracleCode.ofCode, evalOracle, Nat.Partrec.Code.eval, ihf, ihg]
  | comp cf cg ihf ihg =>
    ext n x; simp [OracleCode.ofCode, evalOracle, Nat.Partrec.Code.eval, ihf, ihg]
  | prec cf cg ihf ihg =>
    ext p x; simp only [OracleCode.ofCode, evalOracle, Nat.Partrec.Code.eval, ihf, ihg]
  | rfind' cf ihf =>
    ext p x; simp only [OracleCode.ofCode, evalOracle, Nat.Partrec.Code.eval, ihf]

theorem evalOracle_substOracle (g : ℕ →. ℕ) (d c : OracleCode) :
    evalOracle g (c.substOracle d) = evalOracle (evalOracle g d) c := by
  induction c with
  | zero | succ | left | right | oracle => rfl
  | pair cf cg ihf ihg =>
    funext n; simp only [OracleCode.substOracle, evalOracle, ihf, ihg]
  | comp cf cg ihf ihg =>
    funext n; simp only [OracleCode.substOracle, evalOracle, ihf, ihg]
  | prec cf cg ihf ihg =>
    funext p; simp only [OracleCode.substOracle, evalOracle, ihf, ihg]
  | rfind' cf ihf =>
    funext p; simp only [OracleCode.substOracle, evalOracle, ihf]

/-- Shifted minimization preserves `Nat.RecursiveIn`. -/
theorem nat_recursiveIn_rfind' {O : Set (ℕ →. ℕ)} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
    Nat.RecursiveIn O
      (Nat.unpaired fun a m =>
        (Nat.rfind fun n => (fun k => k = 0) <$> f (Nat.pair a (n + m))).map (· + m)) := by
  have harg : Nat.Primrec fun q : ℕ =>
      Nat.pair (Nat.unpair (Nat.unpair q).1).1 ((Nat.unpair q).2 + (Nat.unpair (Nat.unpair q).1).2) := by
    rw [← Primrec.nat_iff]
    exact Primrec₂.natPair.comp
      (Primrec.fst.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.unpair)
        (Primrec.snd.comp <| Primrec.unpair.comp <| Primrec.fst.comp Primrec.unpair))
  have hinner : Nat.RecursiveIn O fun q =>
      f (Nat.pair (Nat.unpair (Nat.unpair q).1).1 ((Nat.unpair q).2 + (Nat.unpair (Nat.unpair q).1).2)) :=
    (hf.comp harg.recursiveIn).of_eq fun q => Part.ext fun y => by
      change y ∈ (Part.some _).bind (fun z => f z) ↔ _
      simp
  have hrf : Nat.RecursiveIn O fun p =>
      Nat.rfind fun n => (fun k => k = 0) <$> f (Nat.pair p.unpair.1 (n + p.unpair.2)) :=
    (Nat.RecursiveIn.rfind hinner).of_eq fun p => by simp
  have hadd : Nat.RecursiveIn O (fun q => (q.unpair.1 + q.unpair.2 : ℕ)) :=
    Nat.Primrec.add.recursiveIn
  refine (hadd.comp (hrf.pair Nat.RecursiveIn.right)).of_eq fun p => ?_
  ext x
  simp [Nat.unpaired, Seq.seq, Part.map_eq_map, Part.bind_eq_bind, Part.mem_bind_iff,
    Part.mem_map_iff, eq_comm]

/-- **Oracle Enumeration Theorem**: a partial function `f : ℕ →. ℕ` is Turing reducible to `g`
if and only if `f` is the evaluation of some `OracleCode` relative to oracle `g`. -/
theorem turingReducible_iff_exists_code {f g : ℕ →. ℕ} :
    f ≤ᵀ g ↔ ∃ c : OracleCode, evalOracle g c = f := by
  rw [TuringReducible, RecursiveIn.iff_nat]
  constructor
  · intro hf
    induction hf with
    | zero => exact ⟨.zero, rfl⟩
    | succ => exact ⟨.succ, rfl⟩
    | left => exact ⟨.left, rfl⟩
    | right => exact ⟨.right, rfl⟩
    | oracle h hh =>
      rw [Set.mem_singleton_iff] at hh
      subst hh
      exact ⟨.oracle, rfl⟩
    | pair _ _ ihf ihg =>
      rcases ihf with ⟨cf, rfl⟩; rcases ihg with ⟨cg, rfl⟩
      exact ⟨.pair cf cg, rfl⟩
    | comp _ _ ihf ihg =>
      rcases ihf with ⟨cf, rfl⟩; rcases ihg with ⟨cg, rfl⟩
      exact ⟨.comp cf cg, rfl⟩
    | prec _ _ ihf ihg =>
      rcases ihf with ⟨cf, rfl⟩; rcases ihg with ⟨cg, rfl⟩
      exact ⟨.prec cf cg, rfl⟩
    | rfind _ ihf =>
      rcases ihf with ⟨cf, rfl⟩
      refine ⟨.comp (.rfind' cf) (.pair OracleCode.id .zero), ?_⟩
      funext a
      simp [evalOracle, OracleCode.id, Seq.seq, pure, PFun.pure, Part.map_eq_map,
        Part.bind_eq_bind, Nat.unpaired, Part.map_id']
  · rintro ⟨c, rfl⟩
    induction c with
    | zero => exact .zero
    | succ => exact .succ
    | left => exact .left
    | right => exact .right
    | oracle => exact .oracle g (Set.mem_singleton g)
    | pair cf cg ihf ihg => exact ihf.pair ihg
    | comp cf cg ihf ihg => exact ihf.comp ihg
    | prec cf cg ihf ihg => exact ihf.prec ihg
    | rfind' cf ihf => exact nat_recursiveIn_rfind' ihf

/-! ### Step-bounded oracle evaluation and the Use Principle -/

/-- Step-bounded oracle evaluator returning `Option ℕ`. Queries the oracle `σ` only at inputs
strictly below the step bound `k`, and fails (returns `none`) if any subcomputation encounters an
input `≥ k` or exhausts its recursion/search budget. -/
def evalnOracle : ℕ → (ℕ → Option ℕ) → OracleCode → ℕ → Option ℕ
  | 0, _, _ => fun _ => Option.none
  | k + 1, _, .zero => fun n => do
    guard (n ≤ k)
    return 0
  | k + 1, _, .succ => fun n => do
    guard (n ≤ k)
    return Nat.succ n
  | k + 1, _, .left => fun n => do
    guard (n ≤ k)
    return n.unpair.1
  | k + 1, _, .right => fun n => do
    guard (n ≤ k)
    return n.unpair.2
  | k + 1, σ, .oracle => fun n => do
    guard (n ≤ k)
    σ n
  | k + 1, σ, .pair cf cg => fun n => do
    guard (n ≤ k)
    Nat.pair <$> evalnOracle (k + 1) σ cf n <*> evalnOracle (k + 1) σ cg n
  | k + 1, σ, .comp cf cg => fun n => do
    guard (n ≤ k)
    let x ← evalnOracle (k + 1) σ cg n
    evalnOracle (k + 1) σ cf x
  | k + 1, σ, .prec cf cg => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m =>
      m.casesOn (evalnOracle (k + 1) σ cf a) fun y => do
        let i ← evalnOracle k σ (.prec cf cg) (Nat.pair a y)
        evalnOracle (k + 1) σ cg (Nat.pair a (Nat.pair y i))
  | k + 1, σ, .rfind' cf => fun n => do
    guard (n ≤ k)
    n.unpaired fun a m => do
      let x ← evalnOracle (k + 1) σ cf (Nat.pair a m)
      if x = 0 then
        pure m
      else
        evalnOracle k σ (.rfind' cf) (Nat.pair a (m + 1))

theorem evalnOracle_bound : ∀ {k σ c n x}, x ∈ evalnOracle k σ c n → n < k
  | 0, _, _, _, _, h => by simp [evalnOracle] at h
  | k + 1, σ, c, n, x, h => by
    suffices ∀ {o : Option ℕ}, x ∈ (do guard (n ≤ k); o) → n < k + 1 by
      cases c <;> rw [evalnOracle] at h <;> exact this h
    simpa [Option.bind_eq_some_iff] using Nat.lt_succ_of_le

/-- **Use Principle**: `evalnOracle k σ c n` depends only on the values of `σ` at arguments `< k`. -/
theorem evalnOracle_use :
    ∀ {k σ₁ σ₂ c n}, (∀ q < k, σ₁ q = σ₂ q) →
      evalnOracle k σ₁ c n = evalnOracle k σ₂ c n
  | 0, _, _, _, _, _ => by simp [evalnOracle]
  | k + 1, σ₁, σ₂, c, n, hσ => by
    have hσ' : ∀ q < k, σ₁ q = σ₂ q := fun q hq => hσ q (Nat.lt_succ_of_lt hq)
    induction c generalizing n with
    | zero | succ | left | right => simp [evalnOracle]
    | oracle =>
      simp only [evalnOracle, bind]
      by_cases hnk : n ≤ k
      · simp [hnk, hσ n (Nat.lt_succ_of_le hnk)]
      · simp [hnk]
    | pair cf cg ihf ihg =>
      simp only [evalnOracle, ihf, ihg]
    | comp cf cg ihf ihg =>
      simp only [evalnOracle, ihg]
      congr 1
      funext _
      congr 1
      funext x
      exact ihf x
    | prec cf cg ihf ihg =>
      simp only [evalnOracle, Nat.unpaired]
      congr 1
      funext _
      cases n.unpair.2 with
      | zero => exact ihf n.unpair.1
      | succ y =>
        simp only [evalnOracle_use hσ']
        congr 1
        funext i
        exact ihg (Nat.pair n.unpair.1 (Nat.pair y i))
    | rfind' cf ihf =>
      simp only [evalnOracle, Nat.unpaired]
      congr 1
      funext _
      rw [ihf]
      congr 1
      funext x
      split_ifs with hx
      · rfl
      · exact evalnOracle_use hσ'

/-- Monotonicity of `evalnOracle` in both step bound `k` and oracle extension below `k₁`. -/
theorem evalnOracle_mono :
    ∀ {k₁ k₂ σ₁ σ₂ c n x}, k₁ ≤ k₂ → (∀ q < k₁, ∀ v, σ₁ q = some v → σ₂ q = some v) →
      x ∈ evalnOracle k₁ σ₁ c n → x ∈ evalnOracle k₂ σ₂ c n
  | 0, _, _, _, _, _, _, _, _, h => by simp [evalnOracle] at h
  | k + 1, 0, _, _, _, _, _, hl, _, _ => by omega
  | k + 1, k₂ + 1, σ₁, σ₂, c, n, x, hl, hσ, h => by
    have hl' := Nat.le_of_succ_le_succ hl
    have hσ' : ∀ q < k, ∀ v, σ₁ q = some v → σ₂ q = some v :=
      fun q hq => hσ q (Nat.lt_succ_of_lt hq)
    have hguard : ∀ {n x : ℕ} {o₁ o₂ : Option ℕ},
        (n ≤ k → x ∈ o₁ → x ∈ o₂) →
          x ∈ (do guard (n ≤ k); o₁) → x ∈ (do guard (n ≤ k₂); o₂) := by
      intro n x o₁ o₂ ho h'
      simp only [Option.mem_def, bind, Option.bind_eq_some_iff, Option.guard_eq_some',
        exists_and_left, exists_const] at h' ⊢
      exact ⟨le_trans h'.1 hl', ho h'.1 h'.2⟩
    induction c generalizing n x with
    | zero | succ | left | right =>
      rw [evalnOracle] at h ⊢
      exact hguard (fun _ h' => h') h
    | oracle =>
      rw [evalnOracle] at h ⊢
      exact hguard (fun hnk h' => hσ n (Nat.lt_succ_of_le hnk) x h') h
    | pair cf cg ihf ihg =>
      rw [evalnOracle] at h ⊢
      refine hguard (fun _ h' => ?_) h
      simp only [Seq.seq, Option.map_eq_map, Option.mem_def, Option.bind_eq_some_iff,
        Option.map_eq_some_iff] at h' ⊢
      obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, rfl⟩ := h'
      exact ⟨_, ⟨a, ihf _ _ ha, rfl⟩, b, ihg _ _ hb, rfl⟩
    | comp cf cg ihf ihg =>
      rw [evalnOracle] at h ⊢
      refine hguard (fun _ h' => ?_) h
      simp only [bind, Option.mem_def, Option.bind_eq_some_iff] at h' ⊢
      obtain ⟨a, ha, hx⟩ := h'
      exact ⟨a, ihg _ _ ha, ihf _ _ hx⟩
    | prec cf cg ihf ihg =>
      rw [evalnOracle] at h ⊢
      refine hguard (fun _ h' => ?_) h
      revert h'
      simp only [Nat.unpaired, bind, Option.mem_def]
      cases n.unpair.2 with
      | zero => exact fun h' => ihf _ _ h'
      | succ y =>
        simp only [Option.bind_eq_some_iff, forall_exists_index, and_imp]
        exact fun i h₁ h₂ => ⟨i, evalnOracle_mono hl' hσ' h₁, ihg _ _ h₂⟩
    | rfind' cf ihf =>
      rw [evalnOracle] at h ⊢
      refine hguard (fun _ h' => ?_) h
      simp only [Nat.unpaired, bind, Option.pure_def, Option.mem_def,
        Option.bind_eq_some_iff] at h' ⊢
      rcases h' with ⟨a, h₁, h₂⟩
      refine ⟨a, ihf _ _ h₁, ?_⟩
      by_cases a0 : a = 0
      · simpa [a0] using h₂
      · simp only [a0, ↓reduceIte] at h₂ ⊢
        exact evalnOracle_mono hl' hσ' h₂

set_option backward.isDefEq.respectTransparency false in
/-- Soundness of `evalnOracle`: any convergent bounded run under an oracle `σ` agreeing with `g`
below `k` yields a genuine value of `evalOracle g`. -/
theorem evalnOracle_sound :
    ∀ {k σ g c n x}, (∀ q < k, ∀ v, σ q = some v → v ∈ g q) →
      x ∈ evalnOracle k σ c n → x ∈ evalOracle g c n
  | 0, _, _, _, _, _, _, h => by simp [evalnOracle] at h
  | k + 1, σ, g, c, n, x, hσ, h => by
    have hσ' : ∀ q < k, ∀ v, σ q = some v → v ∈ g q :=
      fun q hq => hσ q (Nat.lt_succ_of_lt hq)
    induction c generalizing n x with
    | zero =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      simpa [pure, PFun.pure] using h.2.symm
    | succ =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      simpa using h.2.symm
    | left =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      simpa using h.2.symm
    | right =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      simpa using h.2.symm
    | oracle =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      exact hσ n (Nat.lt_succ_of_le h.1) x h.2
    | pair cf cg ihf ihg =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      simp_rw [Seq.seq, Option.bind_eq_some_iff, Option.map_eq_map, Option.map_eq_some_iff,
        exists_exists_and_eq_and] at h
      simp_rw [Seq.seq, Part.map_eq_map, Part.bind_map, Part.mem_bind_iff, Part.mem_map_iff]
      obtain ⟨_, ⟨y, ef, z, eg, rfl⟩⟩ := h
      exact ⟨_, ihf _ _ ef, _, ihg _ _ eg, rfl⟩
    | comp cf cg ihf ihg =>
      simp only [evalOracle, evalnOracle, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
      simp only [Part.bind_eq_bind, Part.mem_bind_iff]
      obtain ⟨_, ⟨y, eg, ef⟩⟩ := h
      exact ⟨_, ihg _ _ eg, ihf _ _ ef⟩
    | prec cf cg ihf ihg =>
      simp only [evalOracle, evalnOracle, Nat.unpaired, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const, Part.bind_eq_bind] at h ⊢
      obtain ⟨_, h⟩ := h
      revert h
      induction n.unpair.2 generalizing x with
      | zero =>
        simp only [Nat.rec_zero]
        exact fun h => ihf _ _ h
      | succ m IH =>
        simp only [Option.bind_eq_some_iff, Part.mem_bind_iff, forall_exists_index, and_imp]
        refine fun y h₁ h₂ => ⟨y, IH _ ?_, ihg _ _ h₂⟩
        have hmono := evalnOracle_mono k.le_succ (fun _ _ _ hv => hv) h₁
        simp only [evalnOracle, Nat.unpaired, Nat.unpair_pair, Option.bind_eq_bind, Option.mem_def,
          Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at hmono
        exact hmono.2
    | rfind' cf ihf =>
      simp only [evalOracle, evalnOracle, Nat.unpaired, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const,
        Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind] at h ⊢
      obtain ⟨_, ⟨v, hv, hrest⟩⟩ := h
      by_cases hv0 : v = 0
      · subst hv0
        simp only [↓reduceIte] at hrest
        have hxeq : n.unpair.2 = x := Option.some.inj hrest
        refine ⟨0, ⟨?_, fun {j} hj => absurd hj (Nat.not_lt_zero j)⟩, by omega⟩
        simpa using ihf _ _ hv
      · simp only [hv0, ↓reduceIte] at hrest
        have hstep := evalnOracle_sound hσ' hrest
        simp only [evalOracle, Nat.unpaired, Nat.unpair_pair, Part.map_eq_map, Part.mem_map_iff,
          Nat.mem_rfind] at hstep
        obtain ⟨y, ⟨hy_zero, hy_prev⟩, rfl⟩ := hstep
        refine ⟨y + 1, ⟨?_, fun {j} hj => ?_⟩, by omega⟩
        · have heq : y + 1 + n.unpair.2 = y + (n.unpair.2 + 1) := by omega
          rw [heq]
          exact hy_zero
        · cases j with
          | zero =>
            exact ⟨v, by simpa using ihf _ _ hv, by simp [hv0]⟩
          | succ j' =>
            obtain ⟨w, hw, hw_ne⟩ := hy_prev (by omega : j' < y)
            have heq : j' + 1 + n.unpair.2 = j' + (n.unpair.2 + 1) := by omega
            exact ⟨w, by rw [heq]; exact hw, by simp [hw_ne]⟩

set_option backward.isDefEq.respectTransparency false in
/-- Completeness of `evalnOracle` for total oracles `g : ℕ → ℕ`. -/
theorem evalnOracle_complete (g : ℕ → ℕ) {c : OracleCode} {n x : ℕ} :
    x ∈ evalOracle (fun q => Part.some (g q)) c n ↔
      ∃ k, x ∈ evalnOracle k (fun q => some (g q)) c n := by
  refine ⟨fun h => ?_, fun ⟨k, h⟩ => evalnOracle_sound (fun _ _ _ hv => by
    simp only [Option.some.injEq] at hv; simp [hv]) h⟩
  suffices ∃ k, x ∈ evalnOracle (k + 1) (fun q => some (g q)) c n by
    rcases this with ⟨k, hk⟩; exact ⟨k + 1, hk⟩
  induction c generalizing n x with
  | zero | succ | left | right | oracle =>
    simp only [evalOracle, evalnOracle, pure, PFun.pure, PFun.coe_val, Part.mem_some_iff,
      Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff, Option.guard_eq_some',
      Option.some.injEq, exists_const, exists_and_right] at h ⊢
    exact ⟨⟨n, le_rfl⟩, h.symm⟩
  | pair cf cg ihf ihg =>
    simp only [evalOracle, Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff,
      evalnOracle, Option.map_eq_map, Option.bind_eq_bind, Option.mem_def, Option.bind_eq_some_iff,
      Option.guard_eq_some', Option.map_eq_some_iff, exists_exists_and_eq_and,
      exists_const] at h ⊢
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    obtain ⟨k₁, hk₁⟩ := ihf ha
    obtain ⟨k₂, hk₂⟩ := ihg hb
    exact ⟨max k₁ k₂, ⟨le_max_of_le_left <| Nat.le_of_lt_succ <| evalnOracle_bound hk₁, _,
      evalnOracle_mono (Nat.succ_le_succ <| le_max_left _ _) (fun _ _ _ hv => hv) hk₁, _,
      evalnOracle_mono (Nat.succ_le_succ <| le_max_right _ _) (fun _ _ _ hv => hv) hk₂, rfl⟩⟩
  | comp cf cg ihf ihg =>
    simp only [evalOracle, Part.bind_eq_bind, Part.mem_bind_iff, evalnOracle, Option.bind_eq_bind,
      Option.mem_def, Option.bind_eq_some_iff, Option.guard_eq_some', exists_const] at h ⊢
    obtain ⟨y, hy, hx⟩ := h
    obtain ⟨k₁, hk₁⟩ := ihg hy
    obtain ⟨k₂, hk₂⟩ := ihf hx
    exact ⟨max k₁ k₂, ⟨le_max_of_le_left <| Nat.le_of_lt_succ <| evalnOracle_bound hk₁, _,
      evalnOracle_mono (Nat.succ_le_succ <| le_max_left _ _) (fun _ _ _ hv => hv) hk₁,
      evalnOracle_mono (Nat.succ_le_succ <| le_max_right _ _) (fun _ _ _ hv => hv) hk₂⟩⟩
  | prec cf cg ihf ihg =>
    suffices ∀ m x,
        x ∈ (Nat.rec (motive := fun _ => Part ℕ)
          (evalOracle (fun q => Part.some (g q)) cf n.unpair.1)
          (fun y IH => IH.bind fun i =>
            evalOracle (fun q => Part.some (g q)) cg (Nat.pair n.unpair.1 (Nat.pair y i))) m) →
        ∃ k, x ∈ evalnOracle (k + 1) (fun q => some (g q)) (.prec cf cg) (Nat.pair n.unpair.1 m) by
      simpa [evalOracle, Nat.unpaired, Nat.pair_unpair, Part.bind_eq_bind] using this n.unpair.2 x h
    intro m
    induction m with
    | zero =>
      intro x hx
      obtain ⟨k, hk⟩ := ihf hx
      refine ⟨max (Nat.pair n.unpair.1 0) k, ?_⟩
      rw [evalnOracle]
      simp only [Nat.unpaired, Nat.unpair_pair, bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.guard_eq_some', exists_and_left, exists_const]
      exact ⟨le_max_left _ _,
        evalnOracle_mono (Nat.succ_le_succ <| le_max_right _ _) (fun _ _ _ hv => hv) hk⟩
    | succ m IH =>
      intro x hx
      rw [Part.mem_bind_iff] at hx
      obtain ⟨y, hy, hx⟩ := hx
      obtain ⟨k₁, hk₁⟩ := IH y hy
      obtain ⟨k₂, hk₂⟩ := ihg hx
      refine ⟨(max (max k₁ k₂) (Nat.pair n.unpair.1 (m + 1))).succ, ?_⟩
      rw [evalnOracle]
      simp only [Nat.unpaired, Nat.unpair_pair, bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.guard_eq_some', exists_and_left, exists_const]
      refine ⟨Nat.le_succ_of_le (le_max_right _ _), y,
        evalnOracle_mono (Nat.succ_le_succ <| le_max_of_le_left <| le_max_left _ _)
          (fun _ _ _ hv => hv) hk₁,
        evalnOracle_mono (Nat.succ_le_succ <| Nat.le_succ_of_le <| le_max_of_le_left <|
          le_max_right _ _) (fun _ _ _ hv => hv) hk₂⟩
  | rfind' cf ihf =>
    simp only [evalOracle, Nat.unpaired, Part.map_eq_map, Part.mem_map_iff, Nat.mem_rfind,
      decide_eq_false_iff_not] at h ⊢
    rcases h with ⟨y, ⟨hy₁, hy₂⟩, rfl⟩
    suffices ∃ k, y + n.unpair.2 ∈
        evalnOracle (k + 1) (fun q => some (g q)) (.rfind' cf) (Nat.pair n.unpair.1 n.unpair.2) by
      simpa [Nat.pair_unpair] using this
    revert hy₁ hy₂
    generalize n.unpair.2 = m
    intro hy₁ hy₂
    induction y generalizing m with
    | zero =>
      simp only [zero_add, decide_eq_true_eq, exists_eq_right] at hy₁
      rcases ihf hy₁ with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      simp only [evalnOracle, Nat.unpaired, Nat.unpair_pair, Option.bind_eq_bind, Option.mem_def,
        Option.bind_eq_some_iff, Option.guard_eq_some', exists_const]
      exact ⟨Nat.le_of_lt_succ <| evalnOracle_bound hk, 0, hk, by simp⟩
    | succ y IH =>
      rcases hy₂ (Nat.succ_pos _) with ⟨a, ha, a0⟩
      rw [zero_add] at ha
      rcases ihf ha with ⟨k₁, hk₁⟩
      rcases IH m.succ (by simpa [Nat.succ_eq_add_one, add_comm, add_left_comm] using hy₁)
        (fun {i} hi => by
          simpa [Nat.succ_eq_add_one, add_comm, add_left_comm] using
            hy₂ (Nat.succ_lt_succ hi)) with ⟨k₂, hk₂⟩
      refine ⟨(max k₁ k₂).succ, ?_⟩
      rw [evalnOracle]
      simp only [Nat.unpaired, Nat.unpair_pair, bind, Option.mem_def, Option.bind_eq_some_iff,
        Option.guard_eq_some', exists_and_left, exists_const]
      refine ⟨Nat.le_succ_of_le <| le_max_of_le_left <| Nat.le_of_lt_succ <| evalnOracle_bound hk₁,
        a, evalnOracle_mono (Nat.succ_le_succ <| Nat.le_succ_of_le <| le_max_left _ _)
          (fun _ _ _ hv => hv) hk₁, ?_⟩
      rw [ite_eq_right_iff.2 (fun h => absurd h a0)]
      have hmono := evalnOracle_mono (Nat.succ_le_succ <| le_max_right k₁ k₂)
        (fun _ _ _ hv => hv) hk₂
      simpa [add_comm, add_left_comm] using hmono

/-! ### Bitmask operations and primitive recursive bitmask evaluator -/

theorem primrec₂_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem bodd_eq_mod_two_bne_zero : ∀ n : ℕ, n.bodd = (n % 2 != 0)
  | 0 => rfl
  | n + 1 => by
    rw [Nat.bodd_succ, bodd_eq_mod_two_bne_zero n]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

theorem primrec₂_testBit : Primrec₂ Nat.testBit :=
  (Primrec.nat_bodd.comp (Primrec.nat_div.comp Primrec.fst
    (primrec₂_nat_pow.comp (Primrec.const 2) Primrec.snd))).of_eq fun p => by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    exact bodd_eq_mod_two_bne_zero _

/-- Set bit `x` of natural-number bitmask `mask` to `1`. -/
def setBit (mask x : ℕ) : ℕ :=
  if mask.testBit x then mask else mask + 2 ^ x

theorem primrec₂_setBit : Primrec₂ setBit :=
  (Primrec.cond primrec₂_testBit Primrec.fst
    (Primrec.nat_add.comp Primrec.fst
      (primrec₂_nat_pow.comp (Primrec.const 2) Primrec.snd))).of_eq fun p => by
    simp [setBit, Bool.cond_eq_ite]

private theorem add_two_pow_eq_or_of_testBit_false :
    ∀ {mask x : ℕ}, mask.testBit x = false → mask + 2 ^ x = mask ||| 2 ^ x
  | mask, 0, hx => by
    have hmod : mask % 2 = 0 := by
      have h0 : mask.testBit 0 = (mask % 2 != 0) := by
        simp [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
      rw [h0] at hx
      rcases Nat.mod_two_eq_zero_or_one mask with h | h
      · exact h
      · simp [h] at hx
    have heven : mask = 2 * (mask / 2) := by omega
    rw [heven, pow_zero]
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      simp [Nat.mul_add_div (by decide : 0 < 2)]
  | mask, x + 1, hx => by
    have hx' : (mask / 2).testBit x = false := by
      simpa [Nat.testBit_succ] using hx
    have ih := add_two_pow_eq_or_of_testBit_false hx'
    apply Nat.eq_of_testBit_eq
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_or, Nat.testBit_two_pow]
      simp [Nat.testBit_zero, pow_succ, Nat.mul_comm]
    | succ i =>
      rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (mask + 2 ^ (x + 1)) / 2 = mask / 2 + 2 ^ x := by
        rw [pow_succ, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      have hdiv2 : 2 ^ (x + 1) / 2 = 2 ^ x := by
        rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      rw [hdiv, hdiv2, ih, Nat.testBit_or]

theorem testBit_setBit (mask x y : ℕ) :
    (setBit mask x).testBit y = (decide (x = y) || mask.testBit y) := by
  unfold setBit
  by_cases hx : mask.testBit x = true
  · simp only [hx, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy; simp [hx]
    · simp [hxy]
  · have hxf : mask.testBit x = false := Bool.eq_false_iff.2 hx
    simp only [hxf, Bool.false_eq_true, ↓reduceIte]
    rw [add_two_pow_eq_or_of_testBit_false hxf, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]

/-- Step-bounded evaluation relative to a finite binary oracle encoded as a natural-number bitmask
via `Nat.testBit`. -/
def evalnBitmask (k mask : ℕ) (c : OracleCode) (n : ℕ) : Option ℕ :=
  evalnOracle k (fun q => some (if Nat.testBit mask q then 1 else 0)) c n

theorem evalnBitmask_use {k mask₁ mask₂ : ℕ} {c : OracleCode} {n : ℕ}
    (h : ∀ q < k, Nat.testBit mask₁ q = Nat.testBit mask₂ q) :
    evalnBitmask k mask₁ c n = evalnBitmask k mask₂ c n :=
  evalnOracle_use fun q hq => by simp [h q hq]

theorem evalnBitmask_mono {k₁ k₂ mask₁ mask₂ : ℕ} {c : OracleCode} {n x : ℕ}
    (hk : k₁ ≤ k₂) (h : ∀ q < k₁, Nat.testBit mask₁ q = Nat.testBit mask₂ q)
    (hx : x ∈ evalnBitmask k₁ mask₁ c n) :
    x ∈ evalnBitmask k₂ mask₂ c n :=
  evalnOracle_mono hk (fun q hq v hv => by simpa [h q hq] using hv) hx

section PrimrecEvalnBitmask

private def lupBitmask (L : List (List (Option ℕ))) (p : ℕ × OracleCode) (n : ℕ) : Option ℕ := do
  let l ← L[encode p]?
  let o ← l[n]?
  o

private theorem hlupBitmask :
    Primrec fun p : List (List (Option ℕ)) × (ℕ × OracleCode) × ℕ =>
      lupBitmask p.1 p.2.1 p.2.2 :=
  Primrec.option_bind
    (Primrec.list_getElem?.comp Primrec.fst (Primrec.encode.comp <| Primrec.fst.comp Primrec.snd))
    (Primrec.option_bind
      (Primrec.list_getElem?.comp Primrec.snd <| Primrec.snd.comp <| Primrec.snd.comp Primrec.fst)
      Primrec.snd)

private abbrev BitmaskCtx := ((ℕ × List (List (Option ℕ))) × ℕ) × ℕ

private def evalnBitmaskStep (mask : ℕ) (L : List (List (Option ℕ))) : Option (List (Option ℕ)) :=
  Option.some <|
    let a := ofNat (ℕ × OracleCode) L.length
    let k := a.1
    let c := a.2
    (List.range k).map fun n =>
      k.casesOn Option.none fun k' =>
        OracleCode.recOn c
          (some 0)
          (some (Nat.succ n))
          (some n.unpair.1)
          (some n.unpair.2)
          (some (cond (Nat.testBit mask n) 1 0))
          (fun cf cg _ _ => do
            let x ← lupBitmask L (k, cf) n
            let y ← lupBitmask L (k, cg) n
            some (Nat.pair x y))
          (fun cf cg _ _ => do
            let x ← lupBitmask L (k, cg) n
            lupBitmask L (k, cf) x)
          (fun cf cg _ _ =>
            let z := n.unpair.1
            n.unpair.2.casesOn (lupBitmask L (k, cf) z) fun y => do
              let i ← lupBitmask L (k', c) (Nat.pair z y)
              lupBitmask L (k, cg) (Nat.pair z (Nat.pair y i)))
          (fun cf _ =>
            let z := n.unpair.1
            let m := n.unpair.2
            do
              let x ← lupBitmask L (k, cf) (Nat.pair z m)
              x.casesOn (some m) fun _ => lupBitmask L (k', c) (Nat.pair z (m + 1)))

private theorem hBitmaskCtx_L : Primrec (fun p : BitmaskCtx => p.1.1.2) :=
  Primrec.snd.comp <| Primrec.fst.comp Primrec.fst

private theorem hBitmaskCtx_mask : Primrec (fun p : BitmaskCtx => p.1.1.1) :=
  Primrec.fst.comp <| Primrec.fst.comp Primrec.fst

private theorem hBitmaskCtx_n : Primrec (fun p : BitmaskCtx => p.1.2) :=
  Primrec.snd.comp Primrec.fst

private theorem hBitmaskCtx_k' : Primrec (fun p : BitmaskCtx => p.2) :=
  Primrec.snd

private theorem hBitmaskCtx_a :
    Primrec (fun p : BitmaskCtx => ofNat (ℕ × OracleCode) p.1.1.2.length) :=
  (Primrec.ofNat (ℕ × OracleCode)).comp (Primrec.list_length.comp hBitmaskCtx_L)

private theorem hBitmaskCtx_k :
    Primrec (fun p : BitmaskCtx => (ofNat (ℕ × OracleCode) p.1.1.2.length).1) :=
  Primrec.fst.comp hBitmaskCtx_a

private theorem hBitmaskCtx_c :
    Primrec (fun p : BitmaskCtx => (ofNat (ℕ × OracleCode) p.1.1.2.length).2) :=
  Primrec.snd.comp hBitmaskCtx_a

private theorem hBitmask_pair :
    Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ => do
      let x ← lupBitmask p.1.1.1.2 ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.1) p.1.1.2
      let y ← lupBitmask p.1.1.1.2 ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.2.1) p.1.1.2
      some (Nat.pair x y)) := by
  have hL : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.1.1.1.2) := hBitmaskCtx_L.comp Primrec.fst
  have hk : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      (ofNat (ℕ × OracleCode) p.1.1.1.2.length).1) := hBitmaskCtx_k.comp Primrec.fst
  have hn : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.1.1.2) := hBitmaskCtx_n.comp Primrec.fst
  have hcf : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.2.1) := Primrec.fst.comp Primrec.snd
  have hcg : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.2.2.1) := Primrec.fst.comp <| Primrec.snd.comp Primrec.snd
  refine Primrec.option_bind (hlupBitmask.comp <| hL.pair <| (hk.pair hcf).pair hn) ?_
  refine Primrec₂.mk ?_
  have hstep : Primrec (fun q : (BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ) × ℕ =>
      (lupBitmask q.1.1.1.1.2 ((ofNat (ℕ × OracleCode) q.1.1.1.1.2.length).1, q.1.2.2.1)
        q.1.1.1.2).map fun y => Nat.pair q.2 y) :=
    Primrec.option_map ((hlupBitmask.comp <| hL.pair <| (hk.pair hcg).pair hn).comp Primrec.fst)
      (Primrec₂.mk <| Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact hstep.of_eq fun q => by cases lupBitmask q.1.1.1.1.2 _ _ <;> rfl

private theorem hBitmask_comp :
    Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ => do
      let x ← lupBitmask p.1.1.1.2 ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.2.1) p.1.1.2
      lupBitmask p.1.1.1.2 ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.1) x) := by
  have hL : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.1.1.1.2) := hBitmaskCtx_L.comp Primrec.fst
  have hk : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      (ofNat (ℕ × OracleCode) p.1.1.1.2.length).1) := hBitmaskCtx_k.comp Primrec.fst
  have hn : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.1.1.2) := hBitmaskCtx_n.comp Primrec.fst
  have hcf : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.2.1) := Primrec.fst.comp Primrec.snd
  have hcg : Primrec (fun p : BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ =>
      p.2.2.1) := Primrec.fst.comp <| Primrec.snd.comp Primrec.snd
  refine Primrec.option_bind (hlupBitmask.comp <| hL.pair <| (hk.pair hcg).pair hn) ?_
  exact Primrec₂.mk <| hlupBitmask.comp <|
    (hL.comp Primrec.fst).pair <| ((hk.pair hcf).comp Primrec.fst).pair Primrec.snd

private abbrev PrecCtx := BitmaskCtx × OracleCode × OracleCode × Option ℕ × Option ℕ
private abbrev PrecSmall := (List (List (Option ℕ)) × ℕ × ℕ) × (OracleCode × OracleCode × OracleCode) × ℕ

private theorem hBitmask_prec_small :
    Primrec (fun q : PrecSmall =>
      let L := q.1.1
      let k := q.1.2.1
      let k' := q.1.2.2
      let c := q.2.1.1
      let cf := q.2.1.2.1
      let cg := q.2.1.2.2
      let z := q.2.2.unpair.1
      (Nat.casesOn (motive := fun _ => Option ℕ) q.2.2.unpair.2
        (lupBitmask L (k, cf) z)
        fun y => do
          let i ← lupBitmask L (k', c) (Nat.pair z y)
          lupBitmask L (k, cg) (Nat.pair z (Nat.pair y i)))) := by
  have hL : Primrec (fun q : PrecSmall => q.1.1) := Primrec.fst.comp Primrec.fst
  have hk : Primrec (fun q : PrecSmall => q.1.2.1) := Primrec.fst.comp <| Primrec.snd.comp Primrec.fst
  have hk' : Primrec (fun q : PrecSmall => q.1.2.2) := Primrec.snd.comp <| Primrec.snd.comp Primrec.fst
  have hc : Primrec (fun q : PrecSmall => q.2.1.1) := Primrec.fst.comp <| Primrec.fst.comp Primrec.snd
  have hcf : Primrec (fun q : PrecSmall => q.2.1.2.1) :=
    Primrec.fst.comp <| Primrec.snd.comp <| Primrec.fst.comp Primrec.snd
  have hcg : Primrec (fun q : PrecSmall => q.2.1.2.2) :=
    Primrec.snd.comp <| Primrec.snd.comp <| Primrec.fst.comp Primrec.snd
  have hn : Primrec (fun q : PrecSmall => q.2.2) := Primrec.snd.comp Primrec.snd
  have hz : Primrec (fun q : PrecSmall => q.2.2.unpair.1) := Primrec.fst.comp (Primrec.unpair.comp hn)
  refine Primrec.nat_casesOn (Primrec.snd.comp (Primrec.unpair.comp hn))
    (hlupBitmask.comp <| hL.pair <| (hk.pair hcf).pair hz) ?_
  refine Primrec₂.mk ?_
  refine Primrec.option_bind
    (hlupBitmask.comp <| (hL.comp Primrec.fst).pair <|
      ((hk'.pair hc).comp Primrec.fst).pair (Primrec₂.natPair.comp (hz.comp Primrec.fst) Primrec.snd)) ?_
  refine Primrec₂.mk ?_
  exact hlupBitmask.comp <|
    ((hL.comp Primrec.fst).comp Primrec.fst).pair <|
      (((hk.pair hcg).comp Primrec.fst).comp Primrec.fst).pair <|
        Primrec₂.natPair.comp ((hz.comp Primrec.fst).comp Primrec.fst) <|
          Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd

private theorem hBitmask_prec :
    Primrec (fun p : PrecCtx =>
      let z := p.1.1.2.unpair.1
      (Nat.casesOn (motive := fun _ => Option ℕ) p.1.1.2.unpair.2
        (lupBitmask p.1.1.1.2 ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.1) z)
        fun y => do
          let i ← lupBitmask p.1.1.1.2
            (p.1.2, (ofNat (ℕ × OracleCode) p.1.1.1.2.length).2) (Nat.pair z y)
          lupBitmask p.1.1.1.2 ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.2.1)
            (Nat.pair z (Nat.pair y i)))) := by
  have hproj : Primrec (fun p : PrecCtx =>
      ((p.1.1.1.2, (ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.1.2),
       ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).2, p.2.1, p.2.2.1),
       p.1.1.2)) :=
    ((hBitmaskCtx_L.comp Primrec.fst).pair <|
      (hBitmaskCtx_k.comp Primrec.fst).pair (hBitmaskCtx_k'.comp Primrec.fst)).pair <|
      ((hBitmaskCtx_c.comp Primrec.fst).pair <|
        (Primrec.fst.comp Primrec.snd).pair
          (Primrec.fst.comp <| Primrec.snd.comp Primrec.snd)).pair
      (hBitmaskCtx_n.comp Primrec.fst)
  exact hBitmask_prec_small.comp hproj

private abbrev RfindCtx := BitmaskCtx × OracleCode × Option ℕ

private theorem hBitmask_rfind'_step :
    Primrec (fun q : RfindCtx × ℕ =>
      Nat.casesOn (motive := fun _ => Option ℕ) q.2 (some q.1.1.1.2.unpair.2) fun _ =>
        lupBitmask q.1.1.1.1.2
          (q.1.1.2, (ofNat (ℕ × OracleCode) q.1.1.1.1.2.length).2)
          (Nat.pair q.1.1.1.2.unpair.1 (q.1.1.1.2.unpair.2 + 1))) := by
  have hL : Primrec (fun q : RfindCtx × ℕ => q.1.1.1.1.2) :=
    (hBitmaskCtx_L.comp Primrec.fst).comp Primrec.fst
  have hk' : Primrec (fun q : RfindCtx × ℕ => q.1.1.2) :=
    (hBitmaskCtx_k'.comp Primrec.fst).comp Primrec.fst
  have hc : Primrec (fun q : RfindCtx × ℕ => (ofNat (ℕ × OracleCode) q.1.1.1.1.2.length).2) :=
    (hBitmaskCtx_c.comp Primrec.fst).comp Primrec.fst
  have hn : Primrec (fun q : RfindCtx × ℕ => q.1.1.1.2) :=
    (hBitmaskCtx_n.comp Primrec.fst).comp Primrec.fst
  have hz : Primrec (fun q : RfindCtx × ℕ => q.1.1.1.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hn)
  have hm : Primrec (fun q : RfindCtx × ℕ => q.1.1.1.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hn)
  have hnext : Primrec (fun q : RfindCtx × ℕ =>
      lupBitmask q.1.1.1.1.2
        (q.1.1.2, (ofNat (ℕ × OracleCode) q.1.1.1.1.2.length).2)
        (Nat.pair q.1.1.1.2.unpair.1 (q.1.1.1.2.unpair.2 + 1))) :=
    hlupBitmask.comp <| hL.pair <| (hk'.pair hc).pair <|
      Primrec₂.natPair.comp hz (Primrec.succ.comp hm)
  exact Primrec.nat_casesOn Primrec.snd (Primrec.option_some.comp hm)
    (Primrec₂.mk <| hnext.comp Primrec.fst)

private theorem hBitmask_rfind' :
    Primrec (fun p : RfindCtx =>
      let z := p.1.1.2.unpair.1
      let m := p.1.1.2.unpair.2
      do
        let x ← lupBitmask p.1.1.1.2
          ((ofNat (ℕ × OracleCode) p.1.1.1.2.length).1, p.2.1) (Nat.pair z m)
        Nat.casesOn (motive := fun _ => Option ℕ) x (some m) fun _ =>
          lupBitmask p.1.1.1.2
            (p.1.2, (ofNat (ℕ × OracleCode) p.1.1.1.2.length).2) (Nat.pair z (m + 1))) := by
  have hL : Primrec (fun p : RfindCtx => p.1.1.1.2) := hBitmaskCtx_L.comp Primrec.fst
  have hk : Primrec (fun p : RfindCtx => (ofNat (ℕ × OracleCode) p.1.1.1.2.length).1) :=
    hBitmaskCtx_k.comp Primrec.fst
  have hn : Primrec (fun p : RfindCtx => p.1.1.2) := hBitmaskCtx_n.comp Primrec.fst
  have hcf : Primrec (fun p : RfindCtx => p.2.1) := Primrec.fst.comp Primrec.snd
  have hz : Primrec (fun p : RfindCtx => p.1.1.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hn)
  have hm : Primrec (fun p : RfindCtx => p.1.1.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hn)
  exact Primrec.option_bind
    (hlupBitmask.comp <| hL.pair <| (hk.pair hcf).pair (Primrec₂.natPair.comp hz hm))
    (Primrec₂.mk hBitmask_rfind'_step)

private theorem hEvalnBitmaskStep : Primrec₂ evalnBitmaskStep := by
  unfold Primrec₂
  have hk₀ : Primrec (fun p : ℕ × List (List (Option ℕ)) =>
      (ofNat (ℕ × OracleCode) p.2.length).1) :=
    Primrec.fst.comp <| (Primrec.ofNat (ℕ × OracleCode)).comp (Primrec.list_length.comp Primrec.snd)
  refine Primrec.option_some.comp (Primrec.list_map (Primrec.list_range.comp hk₀) ?_)
  refine Primrec₂.mk ?_
  refine Primrec.nat_casesOn (hk₀.comp Primrec.fst) (Primrec.const Option.none) ?_
  refine Primrec₂.mk ?_
  exact OracleCode.primrec_recOn hBitmaskCtx_c
    (Primrec.const (some 0))
    (Primrec.option_some.comp (Primrec.succ.comp hBitmaskCtx_n))
    (Primrec.option_some.comp (Primrec.fst.comp <| Primrec.unpair.comp hBitmaskCtx_n))
    (Primrec.option_some.comp (Primrec.snd.comp <| Primrec.unpair.comp hBitmaskCtx_n))
    (Primrec.option_some.comp
      (Primrec.cond (primrec₂_testBit.comp hBitmaskCtx_mask hBitmaskCtx_n)
        (Primrec.const 1) (Primrec.const 0)))
    hBitmask_pair hBitmask_comp hBitmask_prec hBitmask_rfind'

private theorem evalnBitmask_map (k mask : ℕ) (c : OracleCode) (n : ℕ) :
    ((List.range k).map (evalnBitmask k mask c))[n]?.join = evalnBitmask k mask c n := by
  by_cases hn : n < k
  · simp [hn]
  · rw [List.getElem?_eq_none (by simp; omega)]
    symm
    cases h : evalnBitmask k mask c n with
    | none => rfl
    | some x => exact absurd (evalnOracle_bound h) hn

/-- `evalnBitmask` is primitive recursive in `(k, mask, c, n)`. -/
theorem primrec_evalnBitmask :
    Primrec fun p : ((ℕ × ℕ) × OracleCode) × ℕ =>
      evalnBitmask p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  have hrec :
      Primrec₂ fun (mask : ℕ) (p : ℕ) =>
        (List.range p.unpair.1).map (evalnBitmask p.unpair.1 mask (ofNat OracleCode p.unpair.2)) := by
    refine Primrec.nat_strong_rec _ hEvalnBitmaskStep fun mask p => ?_
    simp only [evalnBitmaskStep, List.length_map, List.length_range, Option.some.injEq]
    have hofNat : ofNat (ℕ × OracleCode) p = (p.unpair.1, ofNat OracleCode p.unpair.2) := rfl
    rw [hofNat]
    refine List.map_congr_left fun n hn => ?_
    have hpeq : p = Nat.pair p.unpair.1 (encode (ofNat OracleCode p.unpair.2)) := by simp
    conv_lhs => rw [hpeq]
    generalize p.unpair.1 = k at hn ⊢
    generalize ofNat OracleCode p.unpair.2 = c
    rcases k with - | k'
    · simp at hn
    let k := k' + 1
    simp only [List.mem_range, Nat.lt_succ_iff] at hn
    have hg : ∀ {k₁ c₁ n₁},
        Nat.pair k₁ (encode c₁) < Nat.pair k (encode c) →
          lupBitmask ((List.range (Nat.pair k (encode c))).map fun q =>
            (List.range q.unpair.1).map (evalnBitmask q.unpair.1 mask (ofNat OracleCode q.unpair.2)))
            (k₁, c₁) n₁ = evalnBitmask k₁ mask c₁ n₁ := by
      intro k₁ c₁ n₁ hl
      have henc : encode (k₁, c₁) = Nat.pair k₁ (encode c₁) := rfl
      simp only [lupBitmask, henc, bind, List.getElem?_map,
        List.getElem?_range hl, Option.map_some, Option.bind_some, Nat.unpair_pair,
        Denumerable.ofNat_encode]
      simpa [Option.join] using evalnBitmask_map k₁ mask c₁ n₁
    simp only [Nat.unpair_pair, Denumerable.ofNat_encode]
    obtain - | - | - | - | - | ⟨cf, cg⟩ | ⟨cf, cg⟩ | ⟨cf, cg⟩ | cf := c
    · simp [evalnBitmask, evalnOracle, hn]
    · simp [evalnBitmask, evalnOracle, hn]
    · simp [evalnBitmask, evalnOracle, hn]
    · simp [evalnBitmask, evalnOracle, hn]
    · simp [evalnBitmask, evalnOracle, hn, Bool.cond_eq_ite]
    · obtain ⟨lf, lg⟩ := OracleCode.encode_lt_pair cf cg
      dsimp only
      rw [hg (Nat.pair_lt_pair_right _ lf), hg (Nat.pair_lt_pair_right _ lg)]
      simp only [evalnBitmask, evalnOracle, bind, hn, guard_true, pure, Option.bind_some]
      cases evalnOracle k (fun q => some (if Nat.testBit mask q then 1 else 0)) cf n
      · rfl
      cases evalnOracle k (fun q => some (if Nat.testBit mask q then 1 else 0)) cg n <;> rfl
    · obtain ⟨lf, lg⟩ := OracleCode.encode_lt_comp cf cg
      dsimp only
      rw [hg (Nat.pair_lt_pair_right _ lg)]
      simp only [evalnBitmask, evalnOracle, bind, hn, guard_true, pure, Option.bind_some]
      cases evalnOracle k (fun q => some (if Nat.testBit mask q then 1 else 0)) cg n with
      | none => rfl
      | some x => exact hg (Nat.pair_lt_pair_right _ lf)
    · obtain ⟨lf, lg⟩ := OracleCode.encode_lt_prec cf cg
      dsimp only
      rw [hg (Nat.pair_lt_pair_right _ lf)]
      simp only [evalnBitmask, evalnOracle, Nat.unpaired, bind, hn, guard_true, pure, Option.bind_some]
      cases n.unpair.2 with
      | zero => rfl
      | succ y =>
        dsimp only
        rw [hg (Nat.pair_lt_pair_left _ k'.lt_succ_self)]
        simp only [evalnBitmask]
        cases evalnOracle k' (fun q => some (if Nat.testBit mask q then 1 else 0))
            (.prec cf cg) (Nat.pair n.unpair.1 y) with
        | none => rfl
        | some i => exact hg (Nat.pair_lt_pair_right _ lg)
    · have lf := OracleCode.encode_lt_rfind' cf
      dsimp only
      rw [hg (Nat.pair_lt_pair_right _ lf)]
      simp only [evalnBitmask, evalnOracle, Nat.unpaired, bind, hn, guard_true, pure, Option.bind_some]
      cases evalnOracle k (fun q => some (if Nat.testBit mask q then 1 else 0)) cf
          (Nat.pair n.unpair.1 n.unpair.2) with
      | none => rfl
      | some x =>
        cases x with
        | zero => rfl
        | succ _ => exact hg (Nat.pair_lt_pair_left _ k'.lt_succ_self)
  refine (Primrec.option_bind
    (Primrec.list_getElem?.comp
      (hrec.comp (Primrec.snd.comp <| Primrec.fst.comp Primrec.fst)
        (Primrec₂.natPair.comp (Primrec.fst.comp <| Primrec.fst.comp Primrec.fst)
          (Primrec.encode.comp <| Primrec.snd.comp Primrec.fst)))
      Primrec.snd)
    Primrec.snd.to₂).of_eq fun ⟨⟨⟨k, mask⟩, c⟩, n⟩ => ?_
  simpa [Option.join] using evalnBitmask_map k mask c n

end PrimrecEvalnBitmask

/-! ### Characteristic partial functions of predicates -/

/-- Characteristic partial function `ℕ →. ℕ` of a predicate `P : ℕ → Prop` (returning `1` if `P n`
and `0` otherwise). -/
noncomputable def charPart (P : ℕ → Prop) : ℕ →. ℕ :=
  open scoped Classical in fun n => Part.some (if P n then 1 else 0)

theorem charPart_eq_some (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    charPart P n = Part.some (if P n then 1 else 0) := by
  unfold charPart
  by_cases h : P n <;> simp [h]

theorem mem_charPart_iff {P : ℕ → Prop} {n v : ℕ} :
    v ∈ charPart P n ↔ (P n ∧ v = 1) ∨ (¬ P n ∧ v = 0) := by
  unfold charPart
  by_cases h : P n <;> simp [h]

theorem one_mem_charPart {P : ℕ → Prop} {n : ℕ} (h : P n) : 1 ∈ charPart P n :=
  mem_charPart_iff.2 (Or.inl ⟨h, rfl⟩)

theorem zero_mem_charPart {P : ℕ → Prop} {n : ℕ} (h : ¬ P n) : 0 ∈ charPart P n :=
  mem_charPart_iff.2 (Or.inr ⟨h, rfl⟩)

/-- Bitmask encoding the first `k` truth values of a predicate `P : ℕ → Prop`. -/
noncomputable def prefixMask (P : ℕ → Prop) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    open scoped Classical in
    if P k then setBit (prefixMask P k) k else prefixMask P k

theorem testBit_prefixMask (P : ℕ → Prop) :
    ∀ {k q : ℕ}, q < k → (Nat.testBit (prefixMask P k) q = true ↔ P q)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, q, h => by
    unfold prefixMask
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with hq | rfl
    · by_cases hk : P k
      · simp only [hk, ↓reduceIte, testBit_setBit]
        have hne : k ≠ q := ne_of_gt hq
        simp [hne, testBit_prefixMask P hq]
      · simp only [hk, ↓reduceIte]
        exact testBit_prefixMask P hq
    · by_cases hq : P q
      · simp [hq, testBit_setBit]
      · simp only [hq, ↓reduceIte]
        suffices ∀ m r, m ≤ r → Nat.testBit (prefixMask P m) r = false by
          simp [this q q le_rfl]
        intro m
        induction m with
        | zero => intro r _; simp [prefixMask]
        | succ m ih =>
          intro r hr
          unfold prefixMask
          by_cases hm : P m
          · simp only [hm, ↓reduceIte, testBit_setBit]
            have hne : m ≠ r := by omega
            simp [hne, ih r (by omega)]
          · simp only [hm, ↓reduceIte]
            exact ih r (by omega)

/-- Soundness bridge from `evalnBitmask` to `evalOracle (charPart P)` whenever `mask` agrees with
`P` on all queries `< k`. -/
theorem evalnBitmask_sound_charPart {P : ℕ → Prop} {k mask : ℕ} {c : OracleCode} {n x : ℕ}
    (h : ∀ q < k, Nat.testBit mask q = true ↔ P q)
    (hx : x ∈ evalnBitmask k mask c n) :
    x ∈ evalOracle (charPart P) c n := by
  refine evalnOracle_sound (fun q hq v hv => ?_) hx
  simp only [Option.some.injEq] at hv
  rw [← hv]
  by_cases hb : Nat.testBit mask q = true
  · simp only [hb, ↓reduceIte]
    exact one_mem_charPart ((h q hq).1 hb)
  · simp only [hb, Bool.false_eq_true, ↓reduceIte]
    exact zero_mem_charPart (fun hp => hb ((h q hq).2 hp))

/-- Completeness and soundness characterization of `evalOracle (charPart P)` via finite-bitmask
bounded evaluation. -/
theorem evalOracle_charPart_iff_exists_evalnBitmask {P : ℕ → Prop} {c : OracleCode} {n x : ℕ} :
    x ∈ evalOracle (charPart P) c n ↔
      ∃ k mask, (∀ q < k, Nat.testBit mask q = true ↔ P q) ∧ x ∈ evalnBitmask k mask c n := by
  constructor
  · intro hx
    classical
    have hx' : x ∈ evalOracle (fun q => Part.some (if P q then 1 else 0)) c n := by
      have heq : charPart P = fun q => Part.some (if P q then 1 else 0) := by
        funext q; exact charPart_eq_some P q
      rwa [← heq]
    obtain ⟨k, hk⟩ := (evalnOracle_complete (fun q => if P q then 1 else 0)).1 hx'
    refine ⟨k, prefixMask P k, fun q hq => testBit_prefixMask P hq, ?_⟩
    unfold evalnBitmask
    have heq := evalnOracle_use (k := k) (c := c) (n := n)
      (σ₁ := fun q => some (if P q then 1 else 0))
      (σ₂ := fun q => some (if Nat.testBit (prefixMask P k) q then 1 else 0))
      (fun q hq => by
        by_cases hp : P q
        · simp [hp, (testBit_prefixMask P hq).2 hp]
        · have hf : Nat.testBit (prefixMask P k) q = false := by
            cases hbit : Nat.testBit (prefixMask P k) q
            · rfl
            · exact absurd ((testBit_prefixMask P hq).1 hbit) hp
          simp [hp, hf])
    rwa [← heq]
  · rintro ⟨k, mask, hagree, hx⟩
    exact evalnBitmask_sound_charPart hagree hx

end TruthMines.Core.Computability.FriedbergMuchnik
