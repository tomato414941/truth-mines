/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.PauliOneNormAmplification.PauliAlgebra
public import TruthMines.Results.PauliOneNormAmplification.VerifierTM

/-!
# Lossless `PauliSumInstance` Codec and `PromiseNP` Stabilizer-Tableau Witness Verification

This module proves `Claim.highCompletenessPauliPromise_in_promiseNP`:
1. `decodePauliSumInstance_encodePauliSumInstance`: lossless round-trip serialization
   `decodePauliSumInstance (encodePauliSumInstance I) = some I` for every `I : PauliSumInstance`.
2. `pauliWireSpec`: explicit finite-state `WireStreamSpec` verifier checking a stabilizer-destabilizer
   tableau `(g, s, d)`, exact per-term expectations `⟨φ|P_t|φ⟩ ∈ {-1, 0, +1}`, and the cross-multiplied
   unsigned rational threshold `1 - 1 / q < ⟨φ|H|φ⟩`, yielding uniform `PromiseInNP` via
   `wireStreamComputableInPolyTime`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open Computability Turing
open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core
open TruthMines.Core.Complexity.CookLevin

/-! ## 1. Lossless Round-Trip Serialization and Parser Inversion Lemmas -/

lemma decodeNatBits_encodeNatBits : ∀ u : ℕ, decodeNatBits (encodeNatBits u) = u
  | 0 => by simp [encodeNatBits, decodeNatBits]
  | u + 1 => by
      have ih := decodeNatBits_encodeNatBits ((u + 1) / 2)
      simp only [encodeNatBits, decodeNatBits, ih]
      by_cases h : (u + 1) % 2 = 1 <;> simp [h] <;> omega

lemma decodeNatBits_append_replicate_false (bs : List Bool) :
    ∀ k : ℕ, decodeNatBits (bs ++ List.replicate k false) = decodeNatBits bs := by
  induction bs with
  | nil =>
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          simp only [List.nil_append] at ih ⊢
          simp [List.replicate_succ, decodeNatBits, ih]
  | cons b rs ih =>
      intro k
      simp [decodeNatBits, ih k]

lemma decodeNatBits_pos_iff_any_true :
    ∀ bs : List Bool, 1 ≤ decodeNatBits bs ↔ bs.any (· == true) = true
  | [] => by simp [decodeNatBits]
  | b :: rs => by
      have ih := decodeNatBits_pos_iff_any_true rs
      cases b with
      | true => simp [decodeNatBits]
      | false =>
          dsimp [decodeNatBits]
          have h2 : 1 ≤ 0 + 2 * decodeNatBits rs ↔ 1 ≤ decodeNatBits rs := by omega
          rw [h2, ih]
          simp

lemma decodeUnaryPauli_encodeUnaryPauli (u : ℕ) (tail : List PauliSym) :
    decodeUnaryPauli (encodeUnaryPauli u ++ tail) = some (u, tail) := by
  unfold encodeUnaryPauli
  rw [List.append_assoc, List.singleton_append]
  induction u with
  | zero => simp [decodeUnaryPauli]
  | succ u ih => simp [List.replicate_succ, decodeUnaryPauli, ih]

lemma decodeUnaryPauli_eq_some_iff :
    ∀ (s : List PauliSym) (u : ℕ) (tail : List PauliSym),
      decodeUnaryPauli s = some (u, tail) ↔ s = List.replicate u .tick ++ (.sep :: tail)
  | [], u, tail => by simp [decodeUnaryPauli]
  | .sep :: rest, u, tail => by
      simp only [decodeUnaryPauli, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h
        cases u with
        | zero => simp at h; exact ⟨rfl, h⟩
        | succ u => simp [List.replicate_succ] at h
  | .tick :: rest, u, tail => by
      cases h : decodeUnaryPauli rest with
      | none =>
          simp only [decodeUnaryPauli, h, reduceCtorEq, false_iff]
          intro heq
          cases u with
          | zero => simp at heq
          | succ u =>
              simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
              have hok := (decodeUnaryPauli_eq_some_iff rest u tail).mpr heq
              rw [h] at hok; cases hok
      | some p =>
          rcases p with ⟨u', tail'⟩
          have ih := (decodeUnaryPauli_eq_some_iff rest u' tail').mp h
          simp only [decodeUnaryPauli, h, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            simp [List.replicate_succ, ih]
          · intro heq
            cases u with
            | zero => simp at heq
            | succ u =>
                simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at heq
                have h2 := (decodeUnaryPauli_eq_some_iff rest u tail).mpr heq
                rw [h] at h2
                injection h2 with hp
                injection hp with hu ht
                exact ⟨by omega, ht⟩
  | .bit _ :: _, u, _ => by
      simp only [decodeUnaryPauli, reduceCtorEq, false_iff]
      intro h; cases u <;> simp [List.replicate_succ] at h
  | .pauli _ :: _, u, _ => by
      simp only [decodeUnaryPauli, reduceCtorEq, false_iff]
      intro h; cases u <;> simp [List.replicate_succ] at h
  | .neg :: _, u, _ => by
      simp only [decodeUnaryPauli, reduceCtorEq, false_iff]
      intro h; cases u <;> simp [List.replicate_succ] at h
  | .termSep :: _, u, _ => by
      simp only [decodeUnaryPauli, reduceCtorEq, false_iff]
      intro h; cases u <;> simp [List.replicate_succ] at h

lemma decodeBitsPauli_map_bit (bs : List Bool) (tail : List PauliSym) :
    decodeBitsPauli (bs.map .bit ++ (.sep :: tail)) = some (bs, tail) := by
  induction bs with
  | nil => rfl
  | cons b rs ih => simp [decodeBitsPauli, ih]

lemma decodeBitsPauli_eq_some_iff :
    ∀ (s : List PauliSym) (bs : List Bool) (tail : List PauliSym),
      decodeBitsPauli s = some (bs, tail) ↔ s = bs.map .bit ++ (.sep :: tail)
  | [], _, _ => by simp [decodeBitsPauli]
  | .sep :: rest, bs, tail => by
      simp only [decodeBitsPauli, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; rfl
      · intro h; cases bs <;> simp at h; exact ⟨rfl, h⟩
  | .bit b :: rest, bs, tail => by
      cases h : decodeBitsPauli rest with
      | none =>
          simp only [decodeBitsPauli, h, reduceCtorEq, false_iff]
          intro heq
          cases bs with
          | nil => simp at heq
          | cons b' rs =>
              simp only [List.map_cons, List.cons_append, List.cons.injEq, PauliSym.bit.injEq] at heq
              have hok := (decodeBitsPauli_eq_some_iff rest rs tail).mpr heq.2
              rw [h] at hok; cases hok
      | some p =>
          rcases p with ⟨bs', tail'⟩
          have ih := (decodeBitsPauli_eq_some_iff rest bs' tail').mp h
          simp only [decodeBitsPauli, h, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩; simp [ih]
          · intro heq
            cases bs with
            | nil => simp at heq
            | cons b' rs =>
                simp only [List.map_cons, List.cons_append, List.cons.injEq, PauliSym.bit.injEq] at heq
                rcases heq with ⟨rfl, hrest⟩
                have h2 := (decodeBitsPauli_eq_some_iff rest rs tail).mpr hrest
                rw [h] at h2
                injection h2 with hp
                injection hp with hbs ht
                exact ⟨congrArg (b :: ·) hbs, ht⟩
  | .pauli _ :: _, bs, _ => by
      simp only [decodeBitsPauli, reduceCtorEq, false_iff]
      intro h; cases bs <;> simp at h
  | .tick :: _, bs, _ => by
      simp only [decodeBitsPauli, reduceCtorEq, false_iff]
      intro h; cases bs <;> simp at h
  | .neg :: _, bs, _ => by
      simp only [decodeBitsPauli, reduceCtorEq, false_iff]
      intro h; cases bs <;> simp at h
  | .termSep :: _, bs, _ => by
      simp only [decodeBitsPauli, reduceCtorEq, false_iff]
      intro h; cases bs <;> simp at h

lemma decodeBinNatPauli_encodeBinNatPauli (u : ℕ) (tail : List PauliSym) :
    decodeBinNatPauli (encodeBinNatPauli u ++ tail) = some (u, tail) := by
  unfold encodeBinNatPauli decodeBinNatPauli
  rw [List.append_assoc, List.singleton_append, decodeBitsPauli_map_bit]
  dsimp
  rw [decodeNatBits_encodeNatBits]

lemma decodeBinNatPauli_eq_some_iff (s : List PauliSym) (u : ℕ) (tail : List PauliSym) :
    decodeBinNatPauli s = some (u, tail) ↔
      ∃ bs : List Bool, s = bs.map .bit ++ (.sep :: tail) ∧ decodeNatBits bs = u := by
  unfold decodeBinNatPauli
  cases h : decodeBitsPauli s with
  | none =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨bs, rfl, _⟩
      rw [decodeBitsPauli_map_bit] at h; cases h
  | some p =>
      rcases p with ⟨bs, tail'⟩
      have hs := (decodeBitsPauli_eq_some_iff s bs tail').mp h
      simp only [Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨bs, hs, rfl⟩
      · rintro ⟨bs₂, heq, rfl⟩
        have h2 := (decodeBitsPauli_eq_some_iff s bs₂ tail).mpr heq
        rw [h] at h2
        injection h2 with hp
        injection hp with hbs ht
        subst hbs ht; exact ⟨rfl, rfl⟩

lemma decodeIntPauli_encodeIntPauli (z : ℤ) (tail : List PauliSym) :
    decodeIntPauli (encodeIntPauli z ++ tail) = some (z, tail) := by
  unfold encodeIntPauli
  rw [List.append_assoc]
  by_cases hz : z < 0
  · simp only [hz, ↓reduceIte, List.singleton_append, decodeIntPauli,
      decodeBinNatPauli_encodeBinNatPauli]
    have habs : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_lt hz)
    rw [habs, neg_neg]
  · simp only [hz, ↓reduceIte, List.nil_append]
    have hnonneg : 0 ≤ z := le_of_not_gt hz
    have habs : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hnonneg
    by_cases hz0 : z = 0
    · subst hz0
      simp [encodeBinNatPauli, encodeNatBits, decodeIntPauli, decodeBinNatPauli,
        decodeBitsPauli, decodeNatBits]
    · cases hna : z.natAbs with
      | zero => exact (hz0 (by omega)).elim
      | succ m =>
          have hdec := decodeBinNatPauli_encodeBinNatPauli (m + 1) tail
          have hhd : ∃ b rest, encodeBinNatPauli (m + 1) ++ tail = .bit b :: rest := by
            unfold encodeBinNatPauli
            simp [encodeNatBits]
          rcases hhd with ⟨b, rest, hcons⟩
          rw [hcons] at hdec ⊢
          change (match decodeBinNatPauli (.bit b :: rest) with
            | some (u, t) => some ((u : ℤ), t) | none => none) = some (z, tail)
          rw [hdec]
          dsimp
          congr 1; congr 1
          omega

lemma decodeIntPauli_eq_some_iff (s : List PauliSym) (z : ℤ) (tail : List PauliSym) :
    decodeIntPauli s = some (z, tail) ↔
      ∃ (negSign : Bool) (bs : List Bool),
        s = (if negSign then [.neg] else []) ++ bs.map .bit ++ (.sep :: tail) ∧
        z = if negSign then -(decodeNatBits bs : ℤ) else (decodeNatBits bs : ℤ) := by
  cases s with
  | nil =>
      simp only [decodeIntPauli, decodeBinNatPauli, decodeBitsPauli, reduceCtorEq, false_iff]
      rintro ⟨negSign, bs, h, _⟩
      cases negSign <;> cases bs <;> simp at h
  | cons hd rest =>
      cases hd with
      | neg =>
          simp only [decodeIntPauli]
          cases hb : decodeBinNatPauli rest with
          | none =>
              simp only [reduceCtorEq, false_iff]
              rintro ⟨negSign, bs, h, _⟩
              cases negSign with
              | false => cases bs <;> simp at h
              | true =>
                  simp only [↓reduceIte, List.cons_append, List.cons.injEq, true_and] at h
                  have hok := (decodeBinNatPauli_eq_some_iff rest (decodeNatBits bs) tail).mpr
                    ⟨bs, h, rfl⟩
                  rw [hb] at hok; cases hok
          | some p =>
              rcases p with ⟨u, tail'⟩
              rcases (decodeBinNatPauli_eq_some_iff rest u tail').mp hb with ⟨bs, hrest, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨true, bs, by simp [hrest], by simp⟩
              · rintro ⟨negSign, bs₂, h, rfl⟩
                cases negSign with
                | false => cases bs₂ <;> simp at h
                | true =>
                    simp only [↓reduceIte, List.cons_append, List.cons.injEq, true_and] at h
                    have h2 := (decodeBinNatPauli_eq_some_iff rest (decodeNatBits bs₂) tail).mpr
                      ⟨bs₂, h, rfl⟩
                    rw [hb] at h2
                    injection h2 with hp
                    injection hp with hu ht
                    exact ⟨by simp [hu], ht⟩
      | bit b =>
          change (match decodeBinNatPauli (.bit b :: rest) with
            | some (u, tail') => some ((u : ℤ), tail') | none => none) = some (z, tail) ↔ _
          cases hb : decodeBinNatPauli (.bit b :: rest) with
          | none =>
              simp only [reduceCtorEq, false_iff]
              rintro ⟨negSign, bs, h, _⟩
              cases negSign with
              | true => simp at h
              | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
                  have hok := (decodeBinNatPauli_eq_some_iff (.bit b :: rest)
                    (decodeNatBits bs) tail).mpr ⟨bs, h, rfl⟩
                  rw [hb] at hok; cases hok
          | some p =>
              rcases p with ⟨u, tail'⟩
              rcases (decodeBinNatPauli_eq_some_iff (.bit b :: rest) u tail').mp hb with
                ⟨bs, hs, rfl⟩
              simp only [Option.some.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨false, bs, by simpa using hs, by simp⟩
              · rintro ⟨negSign, bs₂, h, rfl⟩
                cases negSign with
                | true => simp at h
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append] at h
                    have h2 := (decodeBinNatPauli_eq_some_iff (.bit b :: rest)
                      (decodeNatBits bs₂) tail).mpr ⟨bs₂, h, rfl⟩
                    rw [hb] at h2
                    injection h2 with hp
                    injection hp with hu ht
                    exact ⟨by simp [hu], ht⟩
      | sep =>
          change (match decodeBinNatPauli (.sep :: rest) with
            | some (u, tail') => some ((u : ℤ), tail') | none => none) = some (z, tail) ↔ _
          simp only [decodeBinNatPauli, decodeBitsPauli, decodeNatBits, Nat.cast_zero,
            Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨false, [], rfl, rfl⟩
          · rintro ⟨negSign, bs, h, rfl⟩
            cases negSign with
            | true => simp at h
            | false =>
                cases bs with
                | nil => simp at h; exact ⟨rfl, h⟩
                | cons _ _ => simp at h
      | pauli _ | tick | termSep =>
          simp only [decodeIntPauli, decodeBinNatPauli, decodeBitsPauli, reduceCtorEq, false_iff]
          rintro ⟨negSign, bs, h, _⟩
          cases negSign <;> cases bs <;> simp at h

lemma decodeRatPauli_encodeRatPauli (r : ℚ) (tail : List PauliSym) :
    decodeRatPauli (encodeRatPauli r ++ tail) = some (r, tail) := by
  unfold encodeRatPauli decodeRatPauli
  rw [List.append_assoc, decodeIntPauli_encodeIntPauli]
  dsimp
  rw [decodeBinNatPauli_encodeBinNatPauli]
  dsimp
  have hden : 1 ≤ r.den := Nat.succ_le_of_lt r.den_pos
  simp [hden, Rat.num_div_den]

lemma decodePauliString_encodePauliString :
    ∀ {n : ℕ} (P : PauliString n) (tail : List PauliSym),
      decodePauliString n (encodePauliString P ++ tail) = some (P, tail)
  | 0, P, tail => by
      simp only [encodePauliString, List.singleton_append, decodePauliString,
        Option.some.injEq, Prod.mk.injEq, and_true]
      funext i; exact Fin.elim0 i
  | n + 1, P, tail => by
      simp only [encodePauliString, List.cons_append, decodePauliString,
        decodePauliString_encodePauliString (Fin.tail P) tail, Fin.cons_self_tail]

lemma decodePauliString_eq_some_iff :
    ∀ (n : ℕ) (s : List PauliSym) (P : PauliString n) (tail : List PauliSym),
      decodePauliString n s = some (P, tail) ↔
        s = (List.ofFn P).map .pauli ++ (.sep :: tail)
  | 0, s, P, tail => by
      cases s with
      | nil => simp [decodePauliString]
      | cons hd rest =>
          cases hd with
          | sep =>
              simp only [decodePauliString, Option.some.injEq, Prod.mk.injEq,
                List.ofFn_zero, List.map_nil, List.nil_append, List.cons.injEq, true_and]
              constructor
              · rintro ⟨_, rfl⟩; rfl
              · intro h; subst h; exact ⟨by funext i; exact Fin.elim0 i, rfl⟩
          | bit _ | pauli _ | tick | neg | termSep =>
              simp [decodePauliString]
  | n + 1, s, P, tail => by
      cases s with
      | nil => simp [decodePauliString, List.ofFn_succ]
      | cons hd rest =>
          cases hd with
          | pauli p =>
              simp only [decodePauliString]
              cases h : decodePauliString n rest with
              | none =>
                  simp only [reduceCtorEq, false_iff]
                  intro heq
                  rw [List.ofFn_succ] at heq
                  simp only [List.map_cons, List.cons_append, List.cons.injEq,
                    PauliSym.pauli.injEq] at heq
                  have hok := (decodePauliString_eq_some_iff n rest (Fin.tail P) tail).mpr heq.2
                  rw [h] at hok; cases hok
              | some pr =>
                  rcases pr with ⟨P', tail'⟩
                  have ih := (decodePauliString_eq_some_iff n rest P' tail').mp h
                  simp only [Option.some.injEq, Prod.mk.injEq]
                  constructor
                  · rintro ⟨rfl, rfl⟩
                    rw [List.ofFn_succ]
                    simp [ih]
                  · intro heq
                    rw [List.ofFn_succ] at heq
                    simp only [List.map_cons, List.cons_append, List.cons.injEq,
                      PauliSym.pauli.injEq] at heq
                    rcases heq with ⟨hp0, hrest⟩
                    have h2 := (decodePauliString_eq_some_iff n rest (Fin.tail P) tail).mpr hrest
                    rw [h] at h2
                    injection h2 with hpr
                    injection hpr with hP ht
                    subst hP ht hp0
                    exact ⟨Fin.cons_self_tail P, rfl⟩
          | bit _ | tick | neg | sep | termSep =>
              simp [decodePauliString, List.ofFn_succ]

lemma decodePauliTerms_encode {n : ℕ} :
    ∀ (ts : List (ℤ × PauliString n)) (fuel : ℕ),
      ts.length ≤ fuel →
      decodePauliTerms n fuel
        (ts.flatMap fun t => .termSep :: (encodeIntPauli t.1 ++ encodePauliString t.2)) = some ts
  | [], _, _ => by simp [decodePauliTerms]
  | t :: rs, 0, h => by simp at h
  | t :: rs, fuel + 1, h => by
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp only [List.flatMap_cons, List.cons_append, List.append_assoc, decodePauliTerms,
        decodeIntPauli_encodeIntPauli, decodePauliString_encodePauliString,
        decodePauliTerms_encode rs fuel h]

lemma terms_flatMap_length_ge {n : ℕ} :
    ∀ ts : List (ℤ × PauliString n),
      ts.length ≤ (ts.flatMap fun t => .termSep :: (encodeIntPauli t.1 ++ encodePauliString t.2)).length
  | [] => by simp
  | t :: rs => by
      have ih := terms_flatMap_length_ge rs
      simp only [List.flatMap_cons, List.length_cons, List.length_append]
      omega

/-- **Part 1 of Claim 2:** Every `I : PauliSumInstance` round-trips losslessly through
`decodePauliSumInstance (encodePauliSumInstance I) = some I`. -/
public theorem decodePauliSumInstance_encodePauliSumInstance (I : PauliSumInstance) :
    decodePauliSumInstance (encodePauliSumInstance I) = some I := by
  have hfuel : I.terms.length ≤ (encodePauliSumInstance I).length := by
    unfold encodePauliSumInstance
    have h1 := terms_flatMap_length_ge I.terms
    simp only [List.length_append]
    omega
  unfold decodePauliSumInstance
  conv in decodeUnaryPauli (encodePauliSumInstance I) =>
    unfold encodePauliSumInstance
  simp only [List.append_assoc, decodeUnaryPauli_encodeUnaryPauli,
    decodeBinNatPauli_encodeBinNatPauli, decodeRatPauli_encodeRatPauli,
    decodePauliTerms_encode I.terms _ hfuel]

/-! ## 2. LSB Binary Arithmetic and Stabilizer Phase Step Lemmas -/

/-- Strict `<` step on LSB-first bit streams. -/
def stepLt (a b lt : Bool) : Bool :=
  if a == b then lt else (!a && b)

/-- Fold `stepLt` across two equal-length LSB-first bit lists. -/
def foldLt : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, lt => foldLt as bs (stepLt a b lt)
  | _, _, lt => lt

lemma foldLt_spec :
    ∀ (as bs : List Bool), as.length = bs.length →
      ∀ lt₀ : Bool,
        foldLt as bs lt₀ =
          if decodeNatBits as == decodeNatBits bs then lt₀
          else decide (decodeNatBits as < decodeNatBits bs)
  | [], [], _, lt₀ => by simp [foldLt, decodeNatBits]
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: as, b :: bs, h, lt₀ => by
      have hlen : as.length = bs.length := Nat.succ.inj h
      rw [foldLt, foldLt_spec as bs hlen (stepLt a b lt₀)]
      by_cases hab : decodeNatBits as = decodeNatBits bs
      · simp only [hab, beq_self_eq_true, ↓reduceIte]
        cases a <;> cases b <;> simp [decodeNatBits, hab, stepLt]
      · have hne0 : (decodeNatBits as == decodeNatBits bs) = false :=
          beq_eq_false_iff_ne.mpr hab
        have hne1 : (decodeNatBits (a :: as) == decodeNatBits (b :: bs)) = false := by
          rw [beq_eq_false_iff_ne]; cases a <;> cases b <;> simp [decodeNatBits] <;> omega
        rw [hne0, hne1]
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_decide]
        cases a <;> cases b <;> simp [decodeNatBits] <;> omega

lemma foldLt_false_iff (as bs : List Bool) (hlen : as.length = bs.length) :
    foldLt as bs false = true ↔ decodeNatBits as < decodeNatBits bs := by
  rw [foldLt_spec as bs hlen false]
  by_cases h : decodeNatBits as = decodeNatBits bs
  · simp [h]
  · have hne : (decodeNatBits as == decodeNatBits bs) = false := beq_eq_false_iff_ne.mpr h
    simp [hne]

/-- 1-bit full-adder sum and carry. -/
def fullAddSum (a b c : Bool) : Bool := xor (xor a b) c
def fullAddCarry (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)

lemma fullAdd_spec (a b c : Bool) :
    (if fullAddSum a b c then 1 else 0) + 2 * (if fullAddCarry a b c then 1 else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> decide

lemma z4ToComplex_inv_mul (ph : Fin 4) :
    z4ToComplex ⟨(4 - ph.val) % 4, Nat.mod_lt _ (by decide)⟩ * z4ToComplex ph = 1 := by
  rw [z4ToComplex_add]
  have h0 : (⟨(((4 - ph.val) % 4) + ph.val) % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = 0 := by
    fin_cases ph <;> decide
  rw [h0]
  simp [z4ToComplex]

lemma signComplex_eq_z4 (b : Bool) :
    signComplex b = z4ToComplex (if b then 2 else 0) := by
  cases b <;> norm_num [signComplex, z4ToComplex, Complex.I_sq]

/-- Eigenvalue multiplication step for `(R, θ)` under an eigen-Pauli `G` with sign `s_a`. -/
lemma pauliEigen_mul_step {n : ℕ} {φ : QubitBasis n → ℂ}
    {R G : PauliString n} {θ : Fin 4} {sa : Bool}
    (hR : pauliStringMatrix R *ᵥ φ = z4ToComplex θ • φ)
    (hG : pauliStringMatrix G *ᵥ φ = signComplex sa • φ) :
    let ph := pauliStringPhase R G
    let θ' : Fin 4 :=
      ⟨(θ.val + (4 - ph.val) + (if sa then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩
    pauliStringMatrix (pauliStringMul R G) *ᵥ φ = z4ToComplex θ' • φ := by
  intro ph θ'
  have hmul : (pauliStringMatrix R * pauliStringMatrix G) *ᵥ φ =
      (z4ToComplex θ * signComplex sa) • φ := by
    rw [← Matrix.mulVec_mulVec, hG, Matrix.mulVec_smul, hR, smul_smul, mul_comm]
  rw [pauliStringMatrix_mul, Matrix.smul_mulVec] at hmul
  let invPh : Fin 4 := ⟨(4 - ph.val) % 4, Nat.mod_lt _ (by decide)⟩
  have hcancel := congrArg (z4ToComplex invPh • ·) hmul
  rw [smul_smul, z4ToComplex_inv_mul ph, one_smul, smul_smul] at hcancel
  rw [hcancel]
  congr 1
  rw [signComplex_eq_z4, z4ToComplex_add, z4ToComplex_add]
  congr 1
  ext
  dsimp [invPh, θ']
  have hlt1 : θ.val < 4 := θ.isLt
  have hlt2 : ph.val < 4 := ph.isLt
  cases sa <;> simp <;> omega

/-- Any `Fin 4` eigenvalue `i^θ` of `pauliStringMatrix P` on a unit vector `φ` satisfies `θ = 0 ∨ θ = 2`. -/
lemma z4_eigen_zero_or_two {n : ℕ} {φ : QubitBasis n → ℂ} (hnorm : vecNormSq φ = 1)
    {P : PauliString n} {θ : Fin 4}
    (heig : pauliStringMatrix P *ᵥ φ = z4ToComplex θ • φ) :
    θ = 0 ∨ θ = 2 := by
  have hsq : φ = (z4ToComplex θ * z4ToComplex θ) • φ := by
    calc φ = (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ) *ᵥ φ := (Matrix.one_mulVec φ).symm
      _ = (pauliStringMatrix P * pauliStringMatrix P) *ᵥ φ := by rw [pauliStringMatrix_sq]
      _ = pauliStringMatrix P *ᵥ (pauliStringMatrix P *ᵥ φ) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = pauliStringMatrix P *ᵥ (z4ToComplex θ • φ) := by rw [heig]
      _ = (z4ToComplex θ * z4ToComplex θ) • φ := by
          rw [Matrix.mulVec_smul, heig, smul_smul]
  have hdot := congrArg (star φ ⬝ᵥ ·) hsq
  rw [dotProduct_smul, dotProduct_star_self, hnorm, Complex.ofReal_one, smul_eq_mul, mul_one] at hdot
  fin_cases θ
  · left; rfl
  · exfalso
    dsimp [z4ToComplex] at hdot
    norm_num [Complex.I_mul_I] at hdot
  · right; rfl
  · exfalso
    dsimp [z4ToComplex] at hdot
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]; ring
    rw [hI3] at hdot
    norm_num [Complex.I_mul_I] at hdot

/-! ## 3. Monadic Step Semantics for `WireStreamSpec` and Concrete `pauliWireSpec` -/

/-- Single witness-symbol transition of `WireStreamSpec`. -/
def stepWireEngine {Ctrl WitSym WireSym : Type}
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (cfg : Ctrl × List PauliSym × List WireSym × List WireSym)
    (w : WitSym) :
    Option (Ctrl × List PauliSym × List WireSym × List WireSym) :=
  let (st, xs, prev, nextRev) := cfg
  match spec.opKind st w with
  | .reject => none
  | .step =>
      match spec.onStep st w with
      | none => none
      | some (st', emit) =>
          let nr := match emit with | some u => u :: nextRev | none => nextRev
          some (st', xs, prev, nr)
  | .popX =>
      match spec.onPopX st w xs.head? with
      | none => none
      | some (st', emit) =>
          let nr := match emit with | some u => u :: nextRev | none => nextRev
          some (st', xs.tail, prev, nr)
  | .popPrev =>
      match spec.onPopPrev st w prev.head? with
      | none => none
      | some (st', emit) =>
          let nr := match emit with | some u => u :: nextRev | none => nextRev
          some (st', xs, prev.tail, nr)
  | .popBoth =>
      match spec.onPopBoth st w xs.head? prev.head? with
      | none => none
      | some (st', emit) =>
          let nr := match emit with | some u => u :: nextRev | none => nextRev
          some (st', xs.tail, prev.tail, nr)
  | .flip =>
      match prev, spec.onFlip st w with
      | [], some st' => some (st', xs, nextRev.reverse, [])
      | _, _ => none

/-- Multi-step execution of `stepWireEngine` over a witness list `ws : List WitSym`. -/
def runWireSteps {Ctrl WitSym WireSym : Type}
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (cfg : Ctrl × List PauliSym × List WireSym × List WireSym) :
    List WitSym → Option (Ctrl × List PauliSym × List WireSym × List WireSym)
  | [] => some cfg
  | w :: ws =>
      match stepWireEngine spec cfg w with
      | none => none
      | some cfg' => runWireSteps spec cfg' ws

lemma runWireSteps_append {Ctrl WitSym WireSym : Type}
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (ws₁ ws₂ : List WitSym) :
    ∀ cfg, runWireSteps spec cfg (ws₁ ++ ws₂) =
      match runWireSteps spec cfg ws₁ with
      | none => none
      | some cfg₁ => runWireSteps spec cfg₁ ws₂ := by
  induction ws₁ with
  | nil => intro cfg; rfl
  | cons w rs ih =>
      intro cfg
      dsimp [runWireSteps]
      cases stepWireEngine spec cfg w with
      | none => rfl
      | some cfg' => exact ih cfg'

lemma runWireEngine_iff_runWireSteps {Ctrl WitSym WireSym : Type}
    (spec : WireStreamSpec Ctrl WitSym WireSym)
    (ws : List WitSym) :
    ∀ st xs prev nextRev,
      runWireEngine spec st xs ws prev nextRev = true ↔
        ∃ stF, runWireSteps spec (st, xs, prev, nextRev) ws = some (stF, [], [], []) ∧
          spec.acceptEOF stF = true := by
  induction ws with
  | nil =>
      intro st xs prev nextRev
      cases prev <;> cases nextRev <;> simp [runWireEngine, runWireSteps]
      · cases xs <;> simp
  | cons w rs ih =>
      intro st xs prev nextRev
      dsimp [runWireEngine, runWireSteps, stepWireEngine]
      cases hkind : spec.opKind st w with
      | reject => simp
      | step =>
          cases h : spec.onStep st w with
          | none => simp
          | some p => exact ih p.1 xs prev _
      | popX =>
          cases h : spec.onPopX st w xs.head? with
          | none => simp
          | some p => exact ih p.1 xs.tail prev _
      | popPrev =>
          cases h : spec.onPopPrev st w prev.head? with
          | none => simp
          | some p => exact ih p.1 xs prev.tail _
      | popBoth =>
          cases h : spec.onPopBoth st w xs.head? prev.head? with
          | none => simp
          | some p => exact ih p.1 xs.tail prev.tail _
      | flip =>
          cases prev with
          | nil =>
              cases h : spec.onFlip st w with
              | none => simp
              | some st' => exact ih st' xs nextRev.reverse []
          | cons _ _ => simp

/-- 31-symbol witness alphabet encoded in 5-bit chunks (`Fin 32`). -/
inductive PauliWitSym : Type
  | step
  | flip
  | xSep
  | endSeg
  | negSign
  | moreTerms
  | noMoreTerms
  | anti
  | comm
  | bit (b : Bool)
  | pauli (p : Fin 4)
  | pauliPair (g d : Fin 4)
  deriving DecidableEq

instance : Inhabited PauliWitSym := ⟨.step⟩

def encPauliWit : PauliWitSym → Fin 32
  | .step => 0
  | .flip => 1
  | .xSep => 2
  | .endSeg => 3
  | .negSign => 4
  | .moreTerms => 5
  | .noMoreTerms => 6
  | .anti => 7
  | .comm => 8
  | .bit false => 9
  | .bit true => 10
  | .pauli p => ⟨11 + p.val, by omega⟩
  | .pauliPair g d => ⟨15 + 4 * g.val + d.val, by omega⟩

def decPauliWit (k : Fin 32) : Option PauliWitSym :=
  if k.val = 0 then some .step
  else if k.val = 1 then some .flip
  else if k.val = 2 then some .xSep
  else if k.val = 3 then some .endSeg
  else if k.val = 4 then some .negSign
  else if k.val = 5 then some .moreTerms
  else if k.val = 6 then some .noMoreTerms
  else if k.val = 7 then some .anti
  else if k.val = 8 then some .comm
  else if k.val = 9 then some (.bit false)
  else if k.val = 10 then some (.bit true)
  else if h1 : k.val < 15 then
    some (.pauli ⟨k.val - 11, by omega⟩)
  else if h2 : k.val < 31 then
    some (.pauliPair ⟨(k.val - 15) / 4, by omega⟩ ⟨(k.val - 15) % 4, by omega⟩)
  else none

lemma decPauliWit_encPauliWit (s : PauliWitSym) :
    decPauliWit (encPauliWit s) = some s := by
  cases s with
  | bit b => cases b <;> decide
  | pauli p => fin_cases p <;> decide
  | pauliPair g d => fin_cases g <;> fin_cases d <;> decide
  | _ => decide

instance : Fintype PauliWitSym where
  elems := (Finset.univ : Finset (Fin 32)).biUnion fun k =>
    match decPauliWit k with
    | some s => {s}
    | none => ∅
  complete s := by
    rw [Finset.mem_biUnion]
    exact ⟨encPauliWit s, Finset.mem_univ _, by rw [decPauliWit_encPauliWit s]; simp⟩

/-- Internal wire alphabet for record-to-record stabilizer tableau and binary arithmetic verification. -/
inductive PauliWireSym : Type
  | qEnd (r p : Fin 4) (gc : Bool)
  | gCell (g d : Fin 4) (s curA curB : Bool)
  | numSlice (d sp sm c : Bool)
  | sliceEnd
  | mulBit (m1 m2 m3 : Bool)
  | mulEnd
  | accSlice (qn qd accL accR : Bool)
  deriving DecidableEq

instance : Inhabited PauliWireSym := ⟨.sliceEnd⟩

instance : Fintype PauliWireSym :=
  Fintype.ofEquiv
    ((Fin 4 × Fin 4 × Bool) ⊕
     (Fin 4 × Fin 4 × Bool × Bool × Bool) ⊕
     (Bool × Bool × Bool × Bool) ⊕
     Unit ⊕
     (Bool × Bool × Bool) ⊕
     Unit ⊕
     (Bool × Bool × Bool × Bool))
    { toFun := fun
        | .inl ⟨r, p, gc⟩ => .qEnd r p gc
        | .inr (.inl ⟨g, d, s, cA, cB⟩) => .gCell g d s cA cB
        | .inr (.inr (.inl ⟨d, sp, sm, c⟩)) => .numSlice d sp sm c
        | .inr (.inr (.inr (.inl ()))) => .sliceEnd
        | .inr (.inr (.inr (.inr (.inl ⟨m1, m2, m3⟩)))) => .mulBit m1 m2 m3
        | .inr (.inr (.inr (.inr (.inr (.inl ()))))) => .mulEnd
        | .inr (.inr (.inr (.inr (.inr (.inr ⟨qn, qd, aL, aR⟩))))) => .accSlice qn qd aL aR
      invFun := fun
        | .qEnd r p gc => .inl ⟨r, p, gc⟩
        | .gCell g d s cA cB => .inr (.inl ⟨g, d, s, cA, cB⟩)
        | .numSlice d sp sm c => .inr (.inr (.inl ⟨d, sp, sm, c⟩))
        | .sliceEnd => .inr (.inr (.inr (.inl ())))
        | .mulBit m1 m2 m3 => .inr (.inr (.inr (.inr (.inl ⟨m1, m2, m3⟩))))
        | .mulEnd => .inr (.inr (.inr (.inr (.inr (.inl ())))))
        | .accSlice qn qd aL aR => .inr (.inr (.inr (.inr (.inr (.inr ⟨qn, qd, aL, aR⟩)))))
      left_inv := by
        rintro (⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ | ⟨⟩ | ⟨_, _, _⟩ | ⟨⟩ | ⟨_, _, _, _⟩) <;> rfl
      right_inv := by rintro (_ | _ | _ | _ | _ | _ | _) <;> rfl }

/-- Return target after copying the `tableauWire` suffix. -/
inductive TailDest : Type
  | afterH1
  | afterH2
  | toTermLoop
  deriving DecidableEq

instance : Fintype TailDest where
  elems := {.afterH1, .afterH2, .toTermLoop}
  complete d := by cases d <;> simp

/-- Finite control state of `pauliWireSpec`. -/
inductive PauliCtrl : Type
  | p1Unary (isFirst : Bool)
  | p1UnaryFlip
  | p1GrowStart (isFirstCol : Bool)
  | p1GrowScan (isFirstCol newSign prevGC : Bool)
  | p1GrowEmitEnd (isFirstCol newSign emitGC nextPrevGC : Bool)
  | p1ChkRowStart (antiGG antiGD sameAB exitB : Bool)
  | p1ChkCells (q : Fin 4) (prevB antiGG antiGD sameAB : Bool)
  | p1ShiftA (atRowStart prevA exitA : Bool)
  | p1CopyTail (dest : TailDest)
  | p1LoadDenom (seenOne : Bool)
  | p1H2CopySlices
  | p1SkipPSign
  | p1SkipPNum
  | p1SkipPDen (seenOne : Bool)
  | p1LoadQNum
  | p1H3CopySlices
  | p1MergeQDen (seenOne lt : Bool)
  | p1DrainQDenPrev (seenOne lt : Bool)
  | p1DrainQDenX (seenOne lt : Bool)
  | p2TermChoice
  | p2LoadCSign
  | p2MergeC (signC : Bool)
  | p2DrainCPrev (signC : Bool)
  | p2DrainCX (signC : Bool)
  | p2CopyAccToLoadP (signC : Bool)
  | p2LoadP (signC atRowStart : Bool)
  | p2LoadPFlip (signC : Bool)
  | p2ChooseMode (signC : Bool)
  | p2AntiStart (signC certified : Bool)
  | p2AntiPrefix (signC certified pick : Bool)
  | p2AntiTab (signC certified pick : Bool) (curG : Fin 4) (antiPG prevA exitA : Bool)
  | p2CommStart (signC : Bool) (theta : Fin 4)
  | p2CommPrefix (signC : Bool) (theta : Fin 4) (useGen : Bool)
  | p2CommTab (signC : Bool) (theta : Fin 4) (useGen : Bool) (curG : Fin 4) (curS prevA exitA : Bool)
  | p2FoldC (addPlus carry : Bool)
  | p2EmitSliceEndToAcc
  | p2CopyAccToCheckRP
  | p2CheckRP
  | p3StripSlices (carry : Bool)
  | p3EmitSliceEndToAcc
  | p3CopyAccDropTab
  | p3DropTab
  | p3MulStart
  | p3MulCopyM (b1 b2 b3 : Bool)
  | p3MulAcc (b1 b2 b3 prevQn prevQd : Bool) (carryL : Fin 2) (carryR : Fin 3)
  | p3MulFlush2 (hiR : Bool)
  | p3MulFlip
  | p3CmpLt (lt : Bool)
  deriving DecidableEq

abbrev PauliCtrlCode : Type :=
  Fin 48 × (Bool × Bool × Bool × Bool × Bool) × (Fin 4 × Fin 4 × TailDest × Fin 2 × Fin 3)

def defCtrlExtra : Fin 4 × Fin 4 × TailDest × Fin 2 × Fin 3 := (0, 0, .afterH1, 0, 0)
def defCtrlBools : Bool × Bool × Bool × Bool × Bool := (false, false, false, false, false)

def encPauliCtrl : PauliCtrl → PauliCtrlCode
  | .p1Unary a => (0, (a, false, false, false, false), defCtrlExtra)
  | .p1UnaryFlip => (1, defCtrlBools, defCtrlExtra)
  | .p1GrowStart a => (2, (a, false, false, false, false), defCtrlExtra)
  | .p1GrowScan a b c => (3, (a, b, c, false, false), defCtrlExtra)
  | .p1GrowEmitEnd a b c d => (4, (a, b, c, d, false), defCtrlExtra)
  | .p1ChkRowStart a b c d => (5, (a, b, c, d, false), defCtrlExtra)
  | .p1ChkCells q a b c d => (6, (a, b, c, d, false), (q, 0, .afterH1, 0, 0))
  | .p1ShiftA a b c => (7, (a, b, c, false, false), defCtrlExtra)
  | .p1CopyTail td => (8, defCtrlBools, (0, 0, td, 0, 0))
  | .p1LoadDenom a => (9, (a, false, false, false, false), defCtrlExtra)
  | .p1H2CopySlices => (10, defCtrlBools, defCtrlExtra)
  | .p1SkipPSign => (11, defCtrlBools, defCtrlExtra)
  | .p1SkipPNum => (12, defCtrlBools, defCtrlExtra)
  | .p1SkipPDen a => (13, (a, false, false, false, false), defCtrlExtra)
  | .p1LoadQNum => (14, defCtrlBools, defCtrlExtra)
  | .p1H3CopySlices => (15, defCtrlBools, defCtrlExtra)
  | .p1MergeQDen a b => (16, (a, b, false, false, false), defCtrlExtra)
  | .p1DrainQDenPrev a b => (17, (a, b, false, false, false), defCtrlExtra)
  | .p1DrainQDenX a b => (18, (a, b, false, false, false), defCtrlExtra)
  | .p2TermChoice => (19, defCtrlBools, defCtrlExtra)
  | .p2LoadCSign => (20, defCtrlBools, defCtrlExtra)
  | .p2MergeC a => (21, (a, false, false, false, false), defCtrlExtra)
  | .p2DrainCPrev a => (22, (a, false, false, false, false), defCtrlExtra)
  | .p2DrainCX a => (23, (a, false, false, false, false), defCtrlExtra)
  | .p2CopyAccToLoadP a => (24, (a, false, false, false, false), defCtrlExtra)
  | .p2LoadP a b => (25, (a, b, false, false, false), defCtrlExtra)
  | .p2LoadPFlip a => (26, (a, false, false, false, false), defCtrlExtra)
  | .p2ChooseMode a => (27, (a, false, false, false, false), defCtrlExtra)
  | .p2AntiStart a b => (28, (a, b, false, false, false), defCtrlExtra)
  | .p2AntiPrefix a b c => (29, (a, b, c, false, false), defCtrlExtra)
  | .p2AntiTab a b c g d e f => (30, (a, b, c, d, e), (g, if f then 1 else 0, .afterH1, 0, 0))
  | .p2CommStart a t => (31, (a, false, false, false, false), (t, 0, .afterH1, 0, 0))
  | .p2CommPrefix a t b => (32, (a, b, false, false, false), (t, 0, .afterH1, 0, 0))
  | .p2CommTab a t b g c d e => (33, (a, b, c, d, e), (t, g, .afterH1, 0, 0))
  | .p2FoldC a b => (34, (a, b, false, false, false), defCtrlExtra)
  | .p2EmitSliceEndToAcc => (35, defCtrlBools, defCtrlExtra)
  | .p2CopyAccToCheckRP => (36, defCtrlBools, defCtrlExtra)
  | .p2CheckRP => (37, defCtrlBools, defCtrlExtra)
  | .p3StripSlices a => (38, (a, false, false, false, false), defCtrlExtra)
  | .p3EmitSliceEndToAcc => (39, defCtrlBools, defCtrlExtra)
  | .p3CopyAccDropTab => (40, defCtrlBools, defCtrlExtra)
  | .p3DropTab => (41, defCtrlBools, defCtrlExtra)
  | .p3MulStart => (42, defCtrlBools, defCtrlExtra)
  | .p3MulCopyM a b c => (43, (a, b, c, false, false), defCtrlExtra)
  | .p3MulAcc a b c d e l r => (44, (a, b, c, d, e), (0, 0, .afterH1, l, r))
  | .p3MulFlush2 a => (45, (a, false, false, false, false), defCtrlExtra)
  | .p3MulFlip => (46, defCtrlBools, defCtrlExtra)
  | .p3CmpLt a => (47, (a, false, false, false, false), defCtrlExtra)

def decPauliCtrl (code : PauliCtrlCode) : Option PauliCtrl :=
  let (tag, (a, b, c, d, e), (q1, q2, td, l, r)) := code
  match tag.val with
  | 0 => some (.p1Unary a)
  | 1 => some .p1UnaryFlip
  | 2 => some (.p1GrowStart a)
  | 3 => some (.p1GrowScan a b c)
  | 4 => some (.p1GrowEmitEnd a b c d)
  | 5 => some (.p1ChkRowStart a b c d)
  | 6 => some (.p1ChkCells q1 a b c d)
  | 7 => some (.p1ShiftA a b c)
  | 8 => some (.p1CopyTail td)
  | 9 => some (.p1LoadDenom a)
  | 10 => some .p1H2CopySlices
  | 11 => some .p1SkipPSign
  | 12 => some .p1SkipPNum
  | 13 => some (.p1SkipPDen a)
  | 14 => some .p1LoadQNum
  | 15 => some .p1H3CopySlices
  | 16 => some (.p1MergeQDen a b)
  | 17 => some (.p1DrainQDenPrev a b)
  | 18 => some (.p1DrainQDenX a b)
  | 19 => some .p2TermChoice
  | 20 => some .p2LoadCSign
  | 21 => some (.p2MergeC a)
  | 22 => some (.p2DrainCPrev a)
  | 23 => some (.p2DrainCX a)
  | 24 => some (.p2CopyAccToLoadP a)
  | 25 => some (.p2LoadP a b)
  | 26 => some (.p2LoadPFlip a)
  | 27 => some (.p2ChooseMode a)
  | 28 => some (.p2AntiStart a b)
  | 29 => some (.p2AntiPrefix a b c)
  | 30 => some (.p2AntiTab a b c q1 d e (q2 == 1))
  | 31 => some (.p2CommStart a q1)
  | 32 => some (.p2CommPrefix a q1 b)
  | 33 => some (.p2CommTab a q1 b q2 c d e)
  | 34 => some (.p2FoldC a b)
  | 35 => some .p2EmitSliceEndToAcc
  | 36 => some .p2CopyAccToCheckRP
  | 37 => some .p2CheckRP
  | 38 => some (.p3StripSlices a)
  | 39 => some .p3EmitSliceEndToAcc
  | 40 => some .p3CopyAccDropTab
  | 41 => some .p3DropTab
  | 42 => some .p3MulStart
  | 43 => some (.p3MulCopyM a b c)
  | 44 => some (.p3MulAcc a b c d e l r)
  | 45 => some (.p3MulFlush2 a)
  | 46 => some .p3MulFlip
  | 47 => some (.p3CmpLt a)
  | _ => none

lemma decPauliCtrl_encPauliCtrl (c : PauliCtrl) :
    decPauliCtrl (encPauliCtrl c) = some c := by
  cases c with
  | p2AntiTab _ _ _ _ _ _ f => cases f <;> rfl
  | _ => rfl

instance : Fintype PauliCtrl where
  elems := (Finset.univ : Finset PauliCtrlCode).biUnion fun code =>
    match decPauliCtrl code with
    | some c => {c}
    | none => ∅
  complete c := by
    rw [Finset.mem_biUnion]
    exact ⟨encPauliCtrl c, Finset.mem_univ _, by rw [decPauliCtrl_encPauliCtrl c]; simp⟩

def pauliOpKind (st : PauliCtrl) (w : PauliWitSym) : WireOpKind :=
  match st, w with
  | .p1Unary _, .step => .popX
  | .p1Unary _, .xSep => .popX
  | .p1UnaryFlip, .flip => .flip
  | .p1GrowStart _, .bit _ => .step
  | .p1GrowScan _ _ _, .step => .popPrev
  | .p1GrowScan _ _ _, .pauliPair _ _ => .popPrev
  | .p1GrowScan _ _ _, .flip => .flip
  | .p1GrowEmitEnd _ _ _ _, .step => .step
  | .p1ChkRowStart _ _ _ _, .pauli _ => .step
  | .p1ChkRowStart _ _ _ _, .flip => .flip
  | .p1ChkCells _ _ _ _ _, .step => .popPrev
  | .p1ChkCells _ _ _ _ _, .endSeg => .popPrev
  | .p1ShiftA _ _ _, .step => .popPrev
  | .p1ShiftA _ _ _, .endSeg => .popPrev
  | .p1ShiftA _ _ _, .flip => .flip
  | .p1CopyTail _, .step => .popPrev
  | .p1CopyTail _, .flip => .flip
  | .p1LoadDenom _, .step => .popX
  | .p1LoadDenom _, .xSep => .popX
  | .p1H2CopySlices, .step => .popPrev
  | .p1H2CopySlices, .endSeg => .popPrev
  | .p1SkipPSign, .negSign => .popX
  | .p1SkipPSign, .step => .step
  | .p1SkipPNum, .step => .popX
  | .p1SkipPNum, .xSep => .popX
  | .p1SkipPDen _, .step => .popX
  | .p1SkipPDen _, .xSep => .popX
  | .p1LoadQNum, .step => .popX
  | .p1LoadQNum, .xSep => .popX
  | .p1H3CopySlices, .step => .popPrev
  | .p1H3CopySlices, .endSeg => .popPrev
  | .p1MergeQDen _ _, .step => .popBoth
  | .p1MergeQDen _ _, .xSep => .popX
  | .p1MergeQDen _ _, .endSeg => .popPrev
  | .p1DrainQDenPrev _ _, .step => .popPrev
  | .p1DrainQDenPrev _ _, .endSeg => .popPrev
  | .p1DrainQDenX _ _, .step => .popX
  | .p1DrainQDenX _ _, .xSep => .popX
  | .p2TermChoice, .noMoreTerms => .step
  | .p2TermChoice, .moreTerms => .popX
  | .p2LoadCSign, .negSign => .popX
  | .p2LoadCSign, .step => .step
  | .p2MergeC _, .step => .popBoth
  | .p2MergeC _, .xSep => .popX
  | .p2MergeC _, .endSeg => .popPrev
  | .p2DrainCPrev _, .step => .popPrev
  | .p2DrainCPrev _, .endSeg => .popPrev
  | .p2DrainCX _, .step => .popX
  | .p2DrainCX _, .xSep => .popX
  | .p2CopyAccToLoadP _, .step => .popPrev
  | .p2CopyAccToLoadP _, .endSeg => .popPrev
  | .p2LoadP _ _, .step => .popPrev
  | .p2LoadP _ _, .endSeg => .popBoth
  | .p2LoadP _ _, .xSep => .popX
  | .p2LoadPFlip _, .flip => .flip
  | .p2ChooseMode _, .anti => .step
  | .p2ChooseMode _, .comm => .step
  | .p2AntiStart _ _, .bit _ => .step
  | .p2AntiPrefix _ _ _, .step => .popPrev
  | .p2AntiPrefix _ _ _, .endSeg => .popPrev
  | .p2AntiTab _ _ _ _ _ _ _, .step => .popPrev
  | .p2AntiTab _ _ _ _ _ _ _, .endSeg => .popPrev
  | .p2AntiTab _ _ _ _ _ _ _, .flip => .flip
  | .p2CommStart _ _, .bit _ => .step
  | .p2CommPrefix _ _ _, .step => .popPrev
  | .p2CommPrefix _ _ _, .endSeg => .popPrev
  | .p2CommTab _ _ _ _ _ _ _, .step => .popPrev
  | .p2CommTab _ _ _ _ _ _ _, .endSeg => .popPrev
  | .p2CommTab _ _ _ _ _ _ _, .flip => .flip
  | .p2FoldC _ _, .step => .popPrev
  | .p2FoldC _ _, .endSeg => .popPrev
  | .p2EmitSliceEndToAcc, .step => .step
  | .p2CopyAccToCheckRP, .step => .popPrev
  | .p2CopyAccToCheckRP, .endSeg => .popPrev
  | .p2CheckRP, .step => .popPrev
  | .p2CheckRP, .endSeg => .popPrev
  | .p2CheckRP, .flip => .flip
  | .p3StripSlices _, .step => .popPrev
  | .p3StripSlices _, .endSeg => .popPrev
  | .p3EmitSliceEndToAcc, .step => .step
  | .p3CopyAccDropTab, .step => .popPrev
  | .p3CopyAccDropTab, .endSeg => .popPrev
  | .p3DropTab, .step => .popPrev
  | .p3DropTab, .flip => .flip
  | .p3MulStart, .step => .popPrev
  | .p3MulStart, .endSeg => .popPrev
  | .p3MulCopyM _ _ _, .step => .popPrev
  | .p3MulCopyM _ _ _, .endSeg => .popPrev
  | .p3MulAcc _ _ _ _ _ _ _, .step => .popPrev
  | .p3MulAcc _ _ _ _ _ _ _, .endSeg => .step
  | .p3MulFlush2 _, .step => .step
  | .p3MulFlip, .flip => .flip
  | .p3CmpLt _, .step => .popPrev
  | _, _ => .reject

def pauliOnStep (st : PauliCtrl) (w : PauliWitSym) :
    Option (PauliCtrl × Option PauliWireSym) :=
  match st, w with
  | .p1GrowStart isFirstCol, .bit newSign =>
      some (.p1GrowScan isFirstCol newSign false, none)
  | .p1GrowEmitEnd isFirstCol newSign emitGC nextPrevGC, .step =>
      some (.p1GrowScan isFirstCol newSign nextPrevGC, some (.qEnd 0 0 emitGC))
  | .p1ChkRowStart antiGG antiGD sameAB _, .pauli q =>
      some (.p1ChkCells q false antiGG antiGD sameAB, none)
  | .p1SkipPSign, .step =>
      some (.p1SkipPNum, none)
  | .p2TermChoice, .noMoreTerms =>
      some (.p3StripSlices false, none)
  | .p2LoadCSign, .step =>
      some (.p2MergeC false, none)
  | .p2ChooseMode signC, .anti =>
      some (.p2AntiStart signC false, none)
  | .p2ChooseMode signC, .comm =>
      some (.p2CommStart signC 0, none)
  | .p2AntiStart signC cert, .bit pick =>
      some (.p2AntiPrefix signC cert pick, none)
  | .p2CommStart signC theta, .bit useGen =>
      some (.p2CommPrefix signC theta useGen, none)
  | .p2EmitSliceEndToAcc, .step =>
      some (.p2CopyAccToCheckRP, some .sliceEnd)
  | .p3EmitSliceEndToAcc, .step =>
      some (.p3CopyAccDropTab, some .sliceEnd)
  | .p3MulAcc _ _ _ prevQn prevQd carryL carryR, .endSeg =>
      some (.p3MulFlush2 (decide (carryR.val / 2 = 1)),
        some (.accSlice prevQn prevQd (decide (carryL.val % 2 = 1))
          (decide (carryR.val % 2 = 1))))
  | .p3MulFlush2 hiR, .step =>
      some (.p3MulFlip, some (.accSlice false false false hiR))
  | _, _ => none

def pauliOnPopX (st : PauliCtrl) (w : PauliWitSym) (ox : Option PauliSym) :
    Option (PauliCtrl × Option PauliWireSym) :=
  match st, w, ox with
  | .p1Unary isFirst, .step, some .tick =>
      some (.p1Unary false, some (.qEnd 0 0 isFirst))
  | .p1Unary false, .xSep, some .sep =>
      some (.p1UnaryFlip, none)
  | .p1LoadDenom seenOne, .step, some (.bit b) =>
      some (.p1LoadDenom (seenOne || b), some (.numSlice b false false false))
  | .p1LoadDenom true, .xSep, some .sep =>
      some (.p1CopyTail .afterH1, some .sliceEnd)
  | .p1SkipPSign, .negSign, some .neg =>
      some (.p1SkipPNum, none)
  | .p1SkipPNum, .step, some (.bit _) =>
      some (.p1SkipPNum, none)
  | .p1SkipPNum, .xSep, some .sep =>
      some (.p1SkipPDen false, none)
  | .p1SkipPDen seenOne, .step, some (.bit b) =>
      some (.p1SkipPDen (seenOne || b), none)
  | .p1SkipPDen true, .xSep, some .sep =>
      some (.p1LoadQNum, none)
  | .p1LoadQNum, .step, some (.bit b) =>
      some (.p1LoadQNum, some (.accSlice b false false false))
  | .p1LoadQNum, .xSep, some .sep =>
      some (.p1CopyTail .afterH2, some .mulEnd)
  | .p1MergeQDen seenOne lt, .xSep, some .sep =>
      some (.p1DrainQDenPrev seenOne lt, none)
  | .p1DrainQDenX seenOne lt, .step, some (.bit qd) =>
      some (.p1DrainQDenX (seenOne || qd) (stepLt qd false lt),
        some (.accSlice false qd false false))
  | .p1DrainQDenX true true, .xSep, some .sep =>
      some (.p1CopyTail .toTermLoop, some .mulEnd)
  | .p2TermChoice, .moreTerms, some .termSep =>
      some (.p2LoadCSign, none)
  | .p2LoadCSign, .negSign, some .neg =>
      some (.p2MergeC true, none)
  | .p2MergeC signC, .xSep, some .sep =>
      some (.p2DrainCPrev signC, none)
  | .p2DrainCX signC, .step, some (.bit c) =>
      some (.p2DrainCX signC, some (.numSlice false false false c))
  | .p2DrainCX signC, .xSep, some .sep =>
      some (.p2CopyAccToLoadP signC, some .sliceEnd)
  | .p2LoadP signC true, .xSep, some .sep =>
      some (.p2LoadPFlip signC, none)
  | _, _, _ => none

def pauliOnPopPrev (st : PauliCtrl) (w : PauliWitSym) (op : Option PauliWireSym) :
    Option (PauliCtrl × Option PauliWireSym) :=
  match st, w, op with
  | .p1GrowScan isF ns pGC, .step, some (.gCell g d s cA cB) =>
      some (.p1GrowScan isF ns pGC, some (.gCell g d s cA cB))
  | .p1GrowScan isF ns pGC, .pauliPair g d, some (.qEnd 0 0 gc) =>
      some (.p1GrowEmitEnd isF ns pGC gc, some (.gCell g d ns isF isF))
  | .p1ChkCells q prevB antiGG antiGD sameAB, .step, some (.gCell g d s cA cB) =>
      if cA && (g != q) then none
      else
        let antiGG' := if cB then xor antiGG (pauliAntiComm q g) else antiGG
        let antiGD' := if cB then xor antiGD (pauliAntiComm q d) else antiGD
        let sameAB' := sameAB || (cA && cB)
        some (.p1ChkCells q cB antiGG' antiGD' sameAB', some (.gCell g d s cA prevB))
  | .p1ChkCells _ prevB antiGG antiGD sameAB, .endSeg, some (.qEnd 0 0 false) =>
      some (.p1ChkRowStart antiGG antiGD sameAB prevB, some (.qEnd 0 0 false))
  | .p1ShiftA atRS prevA exitA, .step, some (.gCell g d s cA _) =>
      some (.p1ShiftA false cA exitA, some (.gCell g d s prevA atRS))
  | .p1ShiftA _ prevA _, .endSeg, some (.qEnd 0 0 false) =>
      some (.p1ShiftA true false prevA, some (.qEnd 0 0 false))
  | .p1CopyTail dest, .step, some sym =>
      some (.p1CopyTail dest, some sym)
  | .p1H2CopySlices, .step, some (.numSlice d sp sm c) =>
      some (.p1H2CopySlices, some (.numSlice d sp sm c))
  | .p1H2CopySlices, .endSeg, some .sliceEnd =>
      some (.p1SkipPSign, some .sliceEnd)
  | .p1H3CopySlices, .step, some (.numSlice d sp sm c) =>
      some (.p1H3CopySlices, some (.numSlice d sp sm c))
  | .p1H3CopySlices, .endSeg, some .sliceEnd =>
      some (.p1MergeQDen false false, some .sliceEnd)
  | .p1MergeQDen seenOne lt, .endSeg, some .mulEnd =>
      some (.p1DrainQDenX seenOne lt, none)
  | .p1DrainQDenPrev seenOne lt, .step, some (.accSlice qn _ _ _) =>
      some (.p1DrainQDenPrev seenOne (stepLt false qn lt), some (.accSlice qn false false false))
  | .p1DrainQDenPrev true true, .endSeg, some .mulEnd =>
      some (.p1CopyTail .toTermLoop, some .mulEnd)
  | .p2MergeC signC, .endSeg, some .sliceEnd =>
      some (.p2DrainCX signC, none)
  | .p2DrainCPrev signC, .step, some (.numSlice d sp sm _) =>
      some (.p2DrainCPrev signC, some (.numSlice d sp sm false))
  | .p2DrainCPrev signC, .endSeg, some .sliceEnd =>
      some (.p2CopyAccToLoadP signC, some .sliceEnd)
  | .p2CopyAccToLoadP signC, .step, some (.accSlice qn qd aL aR) =>
      some (.p2CopyAccToLoadP signC, some (.accSlice qn qd aL aR))
  | .p2CopyAccToLoadP signC, .endSeg, some .mulEnd =>
      some (.p2LoadP signC true, some .mulEnd)
  | .p2LoadP signC atRS, .step, some (.gCell g d s _ cB) =>
      some (.p2LoadP signC false, some (.gCell g d s atRS cB))
  | .p2AntiPrefix signC cert pick, .step, some (.numSlice d sp sm c) =>
      some (.p2AntiPrefix signC cert pick, some (.numSlice d sp sm c))
  | .p2AntiPrefix signC cert pick, .step, some .sliceEnd =>
      some (.p2AntiPrefix signC cert pick, some .sliceEnd)
  | .p2AntiPrefix signC cert pick, .step, some (.accSlice qn qd aL aR) =>
      some (.p2AntiPrefix signC cert pick, some (.accSlice qn qd aL aR))
  | .p2AntiPrefix signC cert pick, .endSeg, some .mulEnd =>
      some (.p2AntiTab signC cert pick 0 false false false, some .mulEnd)
  | .p2AntiTab signC cert pick curG antiPG prevA exitA, .step, some (.gCell g d s cA cB) =>
      let curG' := if cA then g else curG
      some (.p2AntiTab signC cert pick curG' antiPG cA exitA, some (.gCell g d s prevA cB))
  | .p2AntiTab signC cert pick curG antiPG prevA _, .endSeg, some (.qEnd r p false) =>
      let antiPG' := xor antiPG (pauliAntiComm p curG)
      some (.p2AntiTab signC cert pick 0 antiPG' false prevA, some (.qEnd r p false))
  | .p2CommPrefix signC theta useGen, .step, some (.numSlice d sp sm c) =>
      some (.p2CommPrefix signC theta useGen, some (.numSlice d sp sm c))
  | .p2CommPrefix signC theta useGen, .step, some .sliceEnd =>
      some (.p2CommPrefix signC theta useGen, some .sliceEnd)
  | .p2CommPrefix signC theta useGen, .step, some (.accSlice qn qd aL aR) =>
      some (.p2CommPrefix signC theta useGen, some (.accSlice qn qd aL aR))
  | .p2CommPrefix signC theta useGen, .endSeg, some .mulEnd =>
      some (.p2CommTab signC theta useGen 0 false false false, some .mulEnd)
  | .p2CommTab signC theta useGen curG curS prevA exitA, .step, some (.gCell g d s cA cB) =>
      let curG' := if cA then g else curG
      let curS' := if cA then s else curS
      some (.p2CommTab signC theta useGen curG' curS' cA exitA, some (.gCell g d s prevA cB))
  | .p2CommTab signC theta useGen curG curS prevA _, .endSeg, some (.qEnd r p false) =>
      if useGen then
        let ph := pauliPhase r curG
        let theta' : Fin 4 := ⟨(theta.val + (4 - ph.val)) % 4, Nat.mod_lt _ (by decide)⟩
        some (.p2CommTab signC theta' true 0 curS false prevA, some (.qEnd (pauliMul r curG) p false))
      else
        some (.p2CommTab signC theta false 0 curS false prevA, some (.qEnd r p false))
  | .p2FoldC addPlus carry, .step, some (.numSlice d sp sm c) =>
      if addPlus then
        some (.p2FoldC true (fullAddCarry sp c carry),
          some (.numSlice d (fullAddSum sp c carry) sm false))
      else
        some (.p2FoldC false (fullAddCarry sm c carry),
          some (.numSlice d sp (fullAddSum sm c carry) false))
  | .p2FoldC addPlus carry, .endSeg, some .sliceEnd =>
      if carry then
        some (.p2EmitSliceEndToAcc, some (.numSlice false addPlus (!addPlus) false))
      else
        some (.p2CopyAccToCheckRP, some .sliceEnd)
  | .p2CopyAccToCheckRP, .step, some (.accSlice qn qd aL aR) =>
      some (.p2CopyAccToCheckRP, some (.accSlice qn qd aL aR))
  | .p2CopyAccToCheckRP, .endSeg, some .mulEnd =>
      some (.p2CheckRP, some .mulEnd)
  | .p2CheckRP, .step, some (.gCell g d s cA cB) =>
      some (.p2CheckRP, some (.gCell g d s cA cB))
  | .p2CheckRP, .endSeg, some (.qEnd r p false) =>
      if r == p then some (.p2CheckRP, some (.qEnd r p false)) else none
  | .p3StripSlices carry, .step, some (.numSlice d sp sm _) =>
      some (.p3StripSlices (fullAddCarry sm d carry),
        some (.mulBit (fullAddSum sm d carry) sp d))
  | .p3StripSlices carry, .endSeg, some .sliceEnd =>
      if carry then
        some (.p3EmitSliceEndToAcc, some (.mulBit true false false))
      else
        some (.p3CopyAccDropTab, some .sliceEnd)
  | .p3CopyAccDropTab, .step, some (.accSlice qn qd aL aR) =>
      some (.p3CopyAccDropTab, some (.accSlice qn qd aL aR))
  | .p3CopyAccDropTab, .endSeg, some .mulEnd =>
      some (.p3DropTab, none)
  | .p3DropTab, .step, some (.gCell _ _ _ _ _) =>
      some (.p3DropTab, none)
  | .p3DropTab, .step, some (.qEnd _ _ _) =>
      some (.p3DropTab, none)
  | .p3MulStart, .step, some (.mulBit b1 b2 b3) =>
      some (.p3MulCopyM b1 b2 b3, none)
  | .p3MulStart, .endSeg, some .sliceEnd =>
      some (.p3CmpLt false, none)
  | .p3MulCopyM b1 b2 b3, .step, some (.mulBit m1 m2 m3) =>
      some (.p3MulCopyM b1 b2 b3, some (.mulBit m1 m2 m3))
  | .p3MulCopyM b1 b2 b3, .endSeg, some .sliceEnd =>
      some (.p3MulAcc b1 b2 b3 false false 0 0, some .sliceEnd)
  | .p3MulAcc b1 b2 b3 prevQn prevQd carryL carryR, .step, some (.accSlice qn qd accL accR) =>
      let vL : ℕ := (if accL then 1 else 0) + (if b1 && qn then 1 else 0) + carryL.val
      let vR : ℕ := (if accR then 1 else 0) + (if b2 && qn then 1 else 0) +
        (if b3 && qd then 1 else 0) + carryR.val
      have hvL : vL / 2 < 2 := by
        have : carryL.val < 2 := carryL.isLt
        cases accL <;> cases h1 : (b1 && qn) <;> simp [vL, h1] <;> omega
      have hvR : vR / 2 < 3 := by
        have : carryR.val < 3 := carryR.isLt
        cases accR <;> cases h2 : (b2 && qn) <;> cases h3 : (b3 && qd) <;>
          simp [vR, h2, h3] <;> omega
      some (.p3MulAcc b1 b2 b3 qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩,
        some (.accSlice prevQn prevQd (decide (vL % 2 = 1)) (decide (vR % 2 = 1))))
  | .p3CmpLt lt, .step, some (.accSlice _ _ accL accR) =>
      some (.p3CmpLt (stepLt accL accR lt), none)
  | _, _, _ => none

def pauliOnPopBoth (st : PauliCtrl) (w : PauliWitSym)
    (ox : Option PauliSym) (op : Option PauliWireSym) :
    Option (PauliCtrl × Option PauliWireSym) :=
  match st, w, ox, op with
  | .p1MergeQDen seenOne lt, .step, some (.bit qd), some (.accSlice qn _ _ _) =>
      some (.p1MergeQDen (seenOne || qd) (stepLt qd qn lt),
        some (.accSlice qn qd false false))
  | .p2MergeC signC, .step, some (.bit c), some (.numSlice d sp sm _) =>
      some (.p2MergeC signC, some (.numSlice d sp sm c))
  | .p2LoadP signC false, .endSeg, some (.pauli p), some (.qEnd _ _ false) =>
      some (.p2LoadP signC true, some (.qEnd 0 p false))
  | _, _, _, _ => none

def pauliOnFlip (st : PauliCtrl) (w : PauliWitSym) : Option PauliCtrl :=
  match st, w with
  | .p1UnaryFlip, .flip => some (.p1GrowStart true)
  | .p1GrowScan _ _ prevGC, .flip =>
      if prevGC then some (.p1ChkRowStart false false false false)
      else some (.p1GrowStart false)
  | .p1ChkRowStart antiGG antiGD sameAB exitB, .flip =>
      if !antiGG && (antiGD == sameAB) then
        if exitB then some (.p1ShiftA true false false)
        else some (.p1ChkRowStart false false false false)
      else none
  | .p1ShiftA true _ exitA, .flip =>
      if exitA then some (.p1LoadDenom false)
      else some (.p1ChkRowStart false false false false)
  | .p1CopyTail .afterH1, .flip => some .p1H2CopySlices
  | .p1CopyTail .afterH2, .flip => some .p1H3CopySlices
  | .p1CopyTail .toTermLoop, .flip => some .p2TermChoice
  | .p2LoadPFlip signC, .flip => some (.p2ChooseMode signC)
  | .p2AntiTab signC cert pick _ antiPG _ exitA, .flip =>
      if pick && !antiPG then none
      else
        let cert' := cert || pick
        if exitA then (if cert' then some .p2TermChoice else none)
        else some (.p2AntiStart signC cert')
  | .p2CommTab signC theta useGen _ curS _ exitA, .flip =>
      let thetaF : Fin 4 :=
        if useGen && curS then ⟨(theta.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ else theta
      if exitA then
        if thetaF == 0 || thetaF == 2 then
          some (.p2FoldC (signC == (thetaF == 2)) false)
        else none
      else some (.p2CommStart signC thetaF)
  | .p2CheckRP, .flip => some .p2TermChoice
  | .p3DropTab, .flip => some .p3MulStart
  | .p3MulFlip, .flip => some .p3MulStart
  | _, _ => none

def pauliWireSpec : WireStreamSpec PauliCtrl PauliWitSym PauliWireSym where
  initCtrl := .p1Unary true
  acceptEOF := fun st => match st with | .p3CmpLt true => true | _ => false
  decWit := decPauliWit
  opKind := pauliOpKind
  onStep := pauliOnStep
  onPopX := pauliOnPopX
  onPopPrev := pauliOnPopPrev
  onPopBoth := pauliOnPopBoth
  onFlip := pauliOnFlip

/-! ## 4. Deterministic Macro-Step Framework, Wire Representations, and Phase 3 Exactness -/

abbrev PauliCfg : Type :=
  PauliCtrl × List PauliSym × List PauliWireSym × List PauliWireSym

/-- `pauliWireSpec` reaches an accepting EOF configuration from `(st, xs, prev, nextRev)` on `ws`. -/
def AcceptsFrom (cfg : PauliCfg) (ws : List PauliWitSym) : Prop :=
  ∃ stF, runWireSteps pauliWireSpec cfg ws = some (stF, [], [], []) ∧
    pauliWireSpec.acceptEOF stF = true

lemma acceptsFrom_nil_iff (cfg : PauliCfg) :
    AcceptsFrom cfg [] ↔ cfg = (.p3CmpLt true, [], [], []) := by
  rcases cfg with ⟨st, xs, prev, nextRev⟩
  unfold AcceptsFrom runWireSteps
  constructor
  · rintro ⟨stF, h1, h2⟩
    injection h1 with hEq
    rcases Prod.mk.inj hEq with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
    rcases Prod.mk.inj hrest2 with ⟨rfl, rfl⟩
    cases st with
    | p3CmpLt lt => cases lt <;> simp [pauliWireSpec] at h2; rfl
    | _ => simp [pauliWireSpec] at h2
  · intro h
    cases h
    exact ⟨.p3CmpLt true, rfl, rfl⟩

lemma acceptsFrom_cons_iff (cfg : PauliCfg) (w : PauliWitSym) (ws : List PauliWitSym) :
    AcceptsFrom cfg (w :: ws) ↔
      ∃ cfg', stepWireEngine pauliWireSpec cfg w = some cfg' ∧ AcceptsFrom cfg' ws := by
  unfold AcceptsFrom
  dsimp [runWireSteps]
  cases h : stepWireEngine pauliWireSpec cfg w with
  | none => simp
  | some cfg' => simp

lemma acceptsFrom_of_runWireSteps {cfg₁ cfg₂ : PauliCfg} {ws₁ ws₂ : List PauliWitSym}
    (h1 : runWireSteps pauliWireSpec cfg₁ ws₁ = some cfg₂)
    (h2 : AcceptsFrom cfg₂ ws₂) :
    AcceptsFrom cfg₁ (ws₁ ++ ws₂) := by
  rcases h2 with ⟨stF, hrun2, hacc⟩
  exact ⟨stF, by rw [runWireSteps_append, h1]; exact hrun2, hacc⟩

/-- Single deterministic step: `cfg` is non-accepting and `w` is the unique enabled witness symbol
leading to an accepting continuation (either the unique `isSome` step, or any alternative `w' ≠ w`
cannot reach acceptance). -/
def DetStep (cfg : PauliCfg) (w : PauliWitSym) (cfg' : PauliCfg) : Prop :=
  cfg ≠ (.p3CmpLt true, [], [], []) ∧
  stepWireEngine pauliWireSpec cfg w = some cfg' ∧
  ∀ w' cfg₂ ws', w' ≠ w →
    stepWireEngine pauliWireSpec cfg w' = some cfg₂ → ¬ AcceptsFrom cfg₂ ws'

lemma detStep_of_unique {cfg : PauliCfg} {w : PauliWitSym} {cfg' : PauliCfg}
    (hne : cfg.1 ≠ .p3CmpLt true)
    (hstep : stepWireEngine pauliWireSpec cfg w = some cfg')
    (huniq : ∀ w', w' ≠ w → stepWireEngine pauliWireSpec cfg w' = none) :
    DetStep cfg w cfg' := by
  refine ⟨fun h => hne (congrArg Prod.fst h), hstep, fun w' cfg₂ _ hw h2 => ?_⟩
  rw [huniq w' hw] at h2; cases h2

/-- Multi-step deterministic execution sequence preserving `AcceptsFrom` in both directions. -/
inductive DetRun : PauliCfg → List PauliWitSym → PauliCfg → Prop
  | nil (cfg : PauliCfg) : DetRun cfg [] cfg
  | cons {cfg₁ : PauliCfg} {w : PauliWitSym} {cfg₂ cfg₃ : PauliCfg} {ws : List PauliWitSym} :
      DetStep cfg₁ w cfg₂ → DetRun cfg₂ ws cfg₃ → DetRun cfg₁ (w :: ws) cfg₃

lemma DetRun.trans {cfg₁ cfg₂ cfg₃ : PauliCfg} {ws₁ ws₂ : List PauliWitSym}
    (h₁ : DetRun cfg₁ ws₁ cfg₂) (h₂ : DetRun cfg₂ ws₂ cfg₃) :
    DetRun cfg₁ (ws₁ ++ ws₂) cfg₃ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

lemma DetRun.runWireSteps {cfg₁ cfg₂ : PauliCfg} {ws : List PauliWitSym}
    (h : DetRun cfg₁ ws cfg₂) :
    PauliOneNormAmplification.runWireSteps pauliWireSpec cfg₁ ws = some cfg₂ := by
  induction h with
  | nil _ => rfl
  | cons hs _ ih => simp [PauliOneNormAmplification.runWireSteps, hs.2.1, ih]

lemma DetRun.accepts_iff {cfg₁ cfg₂ : PauliCfg} {ws_det : List PauliWitSym}
    (h : DetRun cfg₁ ws_det cfg₂) :
    ∀ ws, AcceptsFrom cfg₁ ws ↔ ∃ ws₂, ws = ws_det ++ ws₂ ∧ AcceptsFrom cfg₂ ws₂ := by
  induction h with
  | nil _ => intro ws; simp
  | @cons c₁ w c₂ c₃ ws_rest hs _ ih =>
      intro ws
      constructor
      · intro hacc
        cases ws with
        | nil =>
            have hEq := (acceptsFrom_nil_iff c₁).mp hacc
            exact (hs.1 hEq).elim
        | cons w' ws' =>
            rcases (acceptsFrom_cons_iff c₁ w' ws').mp hacc with ⟨nxt, hst, hacc'⟩
            by_cases hw : w' = w
            · subst hw
              rw [hs.2.1] at hst
              injection hst with hEq; subst hEq
              rcases (ih ws').mp hacc' with ⟨ws₂, rfl, hacc2⟩
              exact ⟨ws₂, rfl, hacc2⟩
            · exact (hs.2.2 w' nxt ws' hw hst hacc').elim
      · rintro ⟨ws₂, rfl, hacc2⟩
        rw [List.cons_append, acceptsFrom_cons_iff]
        exact ⟨c₂, hs.2.1, (ih (ws_rest ++ ws₂)).mpr ⟨ws₂, rfl, hacc2⟩⟩

lemma DetRun.not_accepts_of_dead {cfg₁ cfg₂ : PauliCfg} {ws_det : List PauliWitSym}
    (h : DetRun cfg₁ ws_det cfg₂)
    (hne : cfg₂ ≠ (.p3CmpLt true, [], [], []))
    (hdead : ∀ w', stepWireEngine pauliWireSpec cfg₂ w' = none) :
    ∀ ws, ¬ AcceptsFrom cfg₁ ws := by
  intro ws hacc
  rcases (h.accepts_iff ws).mp hacc with ⟨ws₂, _, hacc2⟩
  cases ws₂ with
  | nil => exact hne ((acceptsFrom_nil_iff cfg₂).mp hacc2)
  | cons w' ws' =>
      rcases (acceptsFrom_cons_iff cfg₂ w' ws').mp hacc2 with ⟨_, hst, _⟩
      rw [hdead w'] at hst; cases hst


/-! ### Canonical Wire Encodings -/

def nsWire (ns : List (Bool × Bool × Bool × Bool)) : List PauliWireSym :=
  ns.map fun ⟨d, sp, sm, c⟩ => .numSlice d sp sm c

def nsDenom (ns : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ns.map fun t => t.1)

def nsSp (ns : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ns.map fun t => t.2.1)

def nsSm (ns : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ns.map fun t => t.2.2.1)

def nsC (ns : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ns.map fun t => t.2.2.2)

def asWire (as : List (Bool × Bool × Bool × Bool)) : List PauliWireSym :=
  as.map fun ⟨qn, qd, aL, aR⟩ => .accSlice qn qd aL aR

def asQn (as : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (as.map fun t => t.1)

def asQd (as : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (as.map fun t => t.2.1)

def asAccL (as : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (as.map fun t => t.2.2.1)

def asAccR (as : List (Bool × Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (as.map fun t => t.2.2.2)

def msWire (ms : List (Bool × Bool × Bool)) : List PauliWireSym :=
  ms.map fun ⟨m1, m2, m3⟩ => .mulBit m1 m2 m3

def msM1 (ms : List (Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ms.map fun t => t.1)

def msM2 (ms : List (Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ms.map fun t => t.2.1)

def msM3 (ms : List (Bool × Bool × Bool)) : ℕ :=
  decodeNatBits (ms.map fun t => t.2.2)

def isTabSym : PauliWireSym → Bool
  | .gCell _ _ _ _ _ => true
  | .qEnd _ _ _ => true
  | _ => false

/-! ### Phase 3 Exactness (`.p3StripSlices` → `.p3MulStart` → `.p3CmpLt`) -/

def stripAdd : List (Bool × Bool × Bool × Bool) → Bool → List (Bool × Bool × Bool)
  | [], false => []
  | [], true => [(true, false, false)]
  | ⟨d, sp, sm, _⟩ :: rs, carry =>
      (fullAddSum sm d carry, sp, d) :: stripAdd rs (fullAddCarry sm d carry)

lemma stripAdd_spec :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (carry : Bool),
      msM1 (stripAdd ns carry) = nsSm ns + nsDenom ns + (if carry then 1 else 0) ∧
      msM2 (stripAdd ns carry) = nsSp ns ∧
      msM3 (stripAdd ns carry) = nsDenom ns ∧
      (stripAdd ns carry).length ≤ ns.length + 1
  | [], false => by simp [stripAdd, msM1, msM2, msM3, nsSm, nsDenom, nsSp, decodeNatBits]
  | [], true => by simp [stripAdd, msM1, msM2, msM3, nsSm, nsDenom, nsSp, decodeNatBits]
  | ⟨d, sp, sm, c⟩ :: rs, carry => by
      rcases stripAdd_spec rs (fullAddCarry sm d carry) with ⟨h1, h2, h3, hlen⟩
      have hfa := fullAdd_spec sm d carry
      simp only [stripAdd, msM1, msM2, msM3, nsSm, nsDenom, nsSp, List.map_cons,
        decodeNatBits, List.length_cons] at h1 h2 h3 ⊢
      refine ⟨by omega, by omega, by omega, by omega⟩

lemma detRun_p3DropTab (xs : List PauliSym) :
    ∀ (tab : List PauliWireSym), (∀ u ∈ tab, isTabSym u = true) →
      ∀ nextRev,
        DetRun (.p3DropTab, xs, tab, nextRev)
          (List.replicate tab.length .step ++ [.flip])
          (.p3MulStart, xs, nextRev.reverse, [])
  | [], _, nextRev =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | u :: rs, htab, nextRev => by
      have hu := htab u List.mem_cons_self
      have hrs : ∀ v ∈ rs, isTabSym v = true := fun v hv => htab v (List.mem_cons_of_mem u hv)
      rw [List.length_cons, List.replicate_succ, List.cons_append]
      refine DetRun.cons (detStep_of_unique (by intro h; cases h) ?_ ?_)
        (detRun_p3DropTab xs rs hrs nextRev)
      · cases u <;> simp [isTabSym] at hu <;> rfl
      · intro w' hw
        cases u <;> simp [isTabSym] at hu <;>
          (cases w' <;> first | exact (hw rfl).elim | rfl)

lemma detRun_p3CopyAcc (xs : List PauliSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool)) (rest nextRev : List PauliWireSym),
      DetRun (.p3CopyAccDropTab, xs, asWire as ++ (.mulEnd :: rest), nextRev)
        (List.replicate as.length .step ++ [.endSeg])
        (.p3DropTab, xs, rest, (asWire as).reverse ++ nextRev)
  | [], rest, nextRev =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨qn, qd, aL, aR⟩ :: rs, rest, nextRev => by
      simp only [asWire, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        List.reverse_cons, List.append_assoc]
      exact DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (detRun_p3CopyAcc xs rs rest (.accSlice qn qd aL aR :: nextRev))

lemma detRun_p3StripSlices (xs : List PauliSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (carry : Bool) (rest nextRev : List PauliWireSym),
      ∃ ws, ws.length ≤ ns.length + 2 ∧
        DetRun (.p3StripSlices carry, xs, nsWire ns ++ (.sliceEnd :: rest), nextRev)
          ws
          (.p3CopyAccDropTab, xs, rest,
            .sliceEnd :: ((msWire (stripAdd ns carry)).reverse ++ nextRev))
  | [], false, rest, nextRev =>
      ⟨[.endSeg], by simp,
        DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)⟩
  | [], true, rest, nextRev =>
      ⟨[.endSeg, .step], by simp,
        DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (DetRun.cons
            (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
              cases w' <;> first | exact (hw rfl).elim | rfl)
            (.nil _))⟩
  | ⟨d, sp, sm, c⟩ :: rs, carry, rest, nextRev => by
      rcases detRun_p3StripSlices xs rs (fullAddCarry sm d carry) rest
        (.mulBit (fullAddSum sm d carry) sp d :: nextRev) with ⟨ws, hlen, hrun⟩
      have s0 : DetStep
          (.p3StripSlices carry, xs, nsWire (⟨d, sp, sm, c⟩ :: rs) ++ (.sliceEnd :: rest), nextRev)
          .step
          (.p3StripSlices (fullAddCarry sm d carry), xs, nsWire rs ++ (.sliceEnd :: rest),
            .mulBit (fullAddSum sm d carry) sp d :: nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      refine ⟨.step :: ws, by simp; omega, DetRun.cons s0 ?_⟩
      simpa only [stripAdd, msWire, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append] using hrun

def mulAccPass (b1 b2 b3 : Bool) :
    List (Bool × Bool × Bool × Bool) → Bool → Bool → Fin 2 → Fin 3 →
      List (Bool × Bool × Bool × Bool)
  | [], prevQn, prevQd, carryL, carryR =>
      [(prevQn, prevQd, decide (carryL.val % 2 = 1), decide (carryR.val % 2 = 1)),
       (false, false, false, decide (carryR.val / 2 = 1))]
  | ⟨qn, qd, accL, accR⟩ :: rs, prevQn, prevQd, carryL, carryR =>
      let vL : ℕ := (if accL then 1 else 0) + (if b1 && qn then 1 else 0) + carryL.val
      let vR : ℕ := (if accR then 1 else 0) + (if b2 && qn then 1 else 0) +
        (if b3 && qd then 1 else 0) + carryR.val
      have hvL : vL / 2 < 2 := by
        have : carryL.val < 2 := carryL.isLt
        cases accL <;> cases h1 : (b1 && qn) <;> simp [vL, h1] <;> omega
      have hvR : vR / 2 < 3 := by
        have : carryR.val < 3 := carryR.isLt
        cases accR <;> cases h2 : (b2 && qn) <;> cases h3 : (b3 && qd) <;>
          simp [vR, h2, h3] <;> omega
      (prevQn, prevQd, decide (vL % 2 = 1), decide (vR % 2 = 1)) ::
        mulAccPass b1 b2 b3 rs qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩

lemma mulAccPass_spec (b1 b2 b3 : Bool) :
    ∀ (as : List (Bool × Bool × Bool × Bool))
      (prevQn prevQd : Bool) (carryL : Fin 2) (carryR : Fin 3),
      let out := mulAccPass b1 b2 b3 as prevQn prevQd carryL carryR
      asQn out = (if prevQn then 1 else 0) + 2 * asQn as ∧
      asQd out = (if prevQd then 1 else 0) + 2 * asQd as ∧
      asAccL out = asAccL as + (if b1 then asQn as else 0) + carryL.val ∧
      asAccR out = asAccR as + (if b2 then asQn as else 0) +
        (if b3 then asQd as else 0) + carryR.val ∧
      out.length = as.length + 2
  | [], prevQn, prevQd, carryL, carryR => by
      have hL : carryL.val < 2 := carryL.isLt
      have hR : carryR.val < 3 := carryR.isLt
      dsimp only
      simp only [mulAccPass, asQn, asQd, asAccL, asAccR, List.map, decodeNatBits,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      refine ⟨?_, ?_, ?_, ?_, rfl⟩
      · simp
      · simp
      · by_cases hc1 : carryL.val % 2 = 1 <;> simp [hc1] <;> omega
      · by_cases hr1 : carryR.val % 2 = 1 <;> by_cases hr2 : carryR.val / 2 = 1 <;>
          simp [hr1, hr2] <;> omega
  | ⟨qn, qd, accL, accR⟩ :: rs, prevQn, prevQd, carryL, carryR => by
      dsimp only
      let vL : ℕ := (if accL then 1 else 0) + (if b1 && qn then 1 else 0) + carryL.val
      let vR : ℕ := (if accR then 1 else 0) + (if b2 && qn then 1 else 0) +
        (if b3 && qd then 1 else 0) + carryR.val
      have hvL : vL / 2 < 2 := by
        have : carryL.val < 2 := carryL.isLt
        cases accL <;> cases h1 : (b1 && qn) <;> simp [vL, h1] <;> omega
      have hvR : vR / 2 < 3 := by
        have : carryR.val < 3 := carryR.isLt
        cases accR <;> cases h2 : (b2 && qn) <;> cases h3 : (b3 && qd) <;>
          simp [vR, h2, h3] <;> omega
      rcases mulAccPass_spec b1 b2 b3 rs qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩ with
        ⟨hqn, hqd, haL, haR, hlen⟩
      have hb1 : (if b1 && qn then 1 else 0) + 2 * (if b1 then asQn rs else 0) =
          if b1 then (if qn then 1 else 0) + 2 * asQn rs else 0 := by
        cases b1 <;> cases qn <;> simp
      have hb2 : (if b2 && qn then 1 else 0) + 2 * (if b2 then asQn rs else 0) =
          if b2 then (if qn then 1 else 0) + 2 * asQn rs else 0 := by
        cases b2 <;> cases qn <;> simp
      have hb3 : (if b3 && qd then 1 else 0) + 2 * (if b3 then asQd rs else 0) =
          if b3 then (if qd then 1 else 0) + 2 * asQd rs else 0 := by
        cases b3 <;> cases qd <;> simp
      have hmL : (if decide (vL % 2 = 1) then 1 else 0) + 2 * (vL / 2) = vL := by
        by_cases h : vL % 2 = 1 <;> simp [h] <;> omega
      have hmR : (if decide (vR % 2 = 1) then 1 else 0) + 2 * (vR / 2) = vR := by
        by_cases h : vR % 2 = 1 <;> simp [h] <;> omega
      have hqn_cons : asQn (⟨qn, qd, accL, accR⟩ :: rs) = (if qn then 1 else 0) + 2 * asQn rs := rfl
      have hqd_cons : asQd (⟨qn, qd, accL, accR⟩ :: rs) = (if qd then 1 else 0) + 2 * asQd rs := rfl
      have haL_cons : asAccL (⟨qn, qd, accL, accR⟩ :: rs) = (if accL then 1 else 0) + 2 * asAccL rs := rfl
      have haR_cons : asAccR (⟨qn, qd, accL, accR⟩ :: rs) = (if accR then 1 else 0) + 2 * asAccR rs := rfl
      let tailOut := mulAccPass b1 b2 b3 rs qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩
      change asQn tailOut = _ at hqn
      change asQd tailOut = _ at hqd
      change asAccL tailOut = _ + vL / 2 at haL
      change asAccR tailOut = _ + vR / 2 at haR
      change tailOut.length = rs.length + 2 at hlen
      have hout_qn : asQn (mulAccPass b1 b2 b3 (⟨qn, qd, accL, accR⟩ :: rs) prevQn prevQd carryL carryR) =
          (if prevQn then 1 else 0) + 2 * asQn tailOut := rfl
      have hout_qd : asQd (mulAccPass b1 b2 b3 (⟨qn, qd, accL, accR⟩ :: rs) prevQn prevQd carryL carryR) =
          (if prevQd then 1 else 0) + 2 * asQd tailOut := rfl
      have hout_aL : asAccL (mulAccPass b1 b2 b3 (⟨qn, qd, accL, accR⟩ :: rs) prevQn prevQd carryL carryR) =
          (if decide (vL % 2 = 1) then 1 else 0) + 2 * asAccL tailOut := rfl
      have hout_aR : asAccR (mulAccPass b1 b2 b3 (⟨qn, qd, accL, accR⟩ :: rs) prevQn prevQd carryL carryR) =
          (if decide (vR % 2 = 1) then 1 else 0) + 2 * asAccR tailOut := rfl
      have hout_len : (mulAccPass b1 b2 b3 (⟨qn, qd, accL, accR⟩ :: rs) prevQn prevQd carryL carryR).length =
          tailOut.length + 1 := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hout_qn, hqn, hqn_cons]
      · rw [hout_qd, hqd, hqd_cons]
      · rw [hout_aL, haL, haL_cons, hqn_cons]; dsimp only [vL] at hmL ⊢; omega
      · rw [hout_aR, haR, haR_cons, hqn_cons, hqd_cons]; dsimp only [vR] at hmR ⊢; omega
      · rw [hout_len, hlen]; simp only [List.length_cons]

lemma not_accepts_p3MulFlush2_nonempty (hiR : Bool) (xs : List PauliSym)
    (u : PauliWireSym) (prev nextRev : List PauliWireSym) (ws : List PauliWitSym) :
    ¬ AcceptsFrom (.p3MulFlush2 hiR, xs, u :: prev, nextRev) ws := by
  cases ws with
  | nil => simp [acceptsFrom_nil_iff]
  | cons w1 ws1 =>
      rw [acceptsFrom_cons_iff]
      rintro ⟨cfg1, h1, hacc1⟩
      cases w1 <;> simp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnStep] at h1
      subst h1
      cases ws1 with
      | nil => simp [acceptsFrom_nil_iff] at hacc1
      | cons w2 ws2 =>
          rw [acceptsFrom_cons_iff] at hacc1
          rcases hacc1 with ⟨_, h2, _⟩
          cases w2 <;> simp [stepWireEngine, pauliWireSpec, pauliOpKind] at h2

lemma detRun_p3MulAcc (b1 b2 b3 : Bool) (xs : List PauliSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool))
      (prevQn prevQd : Bool) (carryL : Fin 2) (carryR : Fin 3) (nextRev : List PauliWireSym),
      DetRun (.p3MulAcc b1 b2 b3 prevQn prevQd carryL carryR, xs, asWire as, nextRev)
        (List.replicate as.length .step ++ [.endSeg, .step, .flip])
        (.p3MulStart, xs,
          nextRev.reverse ++ asWire (mulAccPass b1 b2 b3 as prevQn prevQd carryL carryR), [])
  | [], prevQn, prevQd, carryL, carryR, nextRev => by
      have s1 : DetStep (.p3MulAcc b1 b2 b3 prevQn prevQd carryL carryR, xs, [], nextRev) .endSeg
          (.p3MulFlush2 (decide (carryR.val / 2 = 1)), xs, [],
            .accSlice prevQn prevQd (decide (carryL.val % 2 = 1)) (decide (carryR.val % 2 = 1)) :: nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have s2 : DetStep
          (.p3MulFlush2 (decide (carryR.val / 2 = 1)), xs, [],
            .accSlice prevQn prevQd (decide (carryL.val % 2 = 1)) (decide (carryR.val % 2 = 1)) :: nextRev)
          .step
          (.p3MulFlip, xs, [],
            .accSlice false false false (decide (carryR.val / 2 = 1)) ::
              .accSlice prevQn prevQd (decide (carryL.val % 2 = 1)) (decide (carryR.val % 2 = 1)) :: nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have s3 : DetStep
          (.p3MulFlip, xs, [],
            .accSlice false false false (decide (carryR.val / 2 = 1)) ::
              .accSlice prevQn prevQd (decide (carryL.val % 2 = 1)) (decide (carryR.val % 2 = 1)) :: nextRev)
          .flip
          (.p3MulStart, xs,
            nextRev.reverse ++ asWire (mulAccPass b1 b2 b3 [] prevQn prevQd carryL carryR), []) := by
        refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
        simp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip, asWire, mulAccPass,
          List.reverse_cons, List.append_assoc]
      exact DetRun.cons s1 (DetRun.cons s2 (DetRun.cons s3 (.nil _)))
  | ⟨qn, qd, accL, accR⟩ :: rs, prevQn, prevQd, carryL, carryR, nextRev => by
      let vL : ℕ := (if accL then 1 else 0) + (if b1 && qn then 1 else 0) + carryL.val
      let vR : ℕ := (if accR then 1 else 0) + (if b2 && qn then 1 else 0) +
        (if b3 && qd then 1 else 0) + carryR.val
      have hvL : vL / 2 < 2 := by
        have : carryL.val < 2 := carryL.isLt
        cases accL <;> cases h1 : (b1 && qn) <;> simp [vL, h1] <;> omega
      have hvR : vR / 2 < 3 := by
        have : carryR.val < 3 := carryR.isLt
        cases accR <;> cases h2 : (b2 && qn) <;> cases h3 : (b3 && qd) <;>
          simp [vR, h2, h3] <;> omega
      have ih := detRun_p3MulAcc b1 b2 b3 xs rs qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩
        (.accSlice prevQn prevQd (decide (vL % 2 = 1)) (decide (vR % 2 = 1)) :: nextRev)
      have s0 : DetStep
          (.p3MulAcc b1 b2 b3 prevQn prevQd carryL carryR, xs,
            asWire (⟨qn, qd, accL, accR⟩ :: rs), nextRev)
          .step
          (.p3MulAcc b1 b2 b3 qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩, xs,
            asWire rs,
            .accSlice prevQn prevQd (decide (vL % 2 = 1)) (decide (vR % 2 = 1)) :: nextRev) := by
        refine ⟨(by intro h; cases h), rfl, fun w' cfg₂ ws' hw h2 => ?_⟩
        cases w' with
        | step => exact (hw rfl).elim
        | endSeg =>
            have hEq : (.p3MulFlush2 (decide (carryR.val / 2 = 1)), xs,
                asWire (⟨qn, qd, accL, accR⟩ :: rs),
                PauliWireSym.accSlice prevQn prevQd (decide (carryL.val % 2 = 1))
                  (decide (carryR.val % 2 = 1)) :: nextRev) = cfg₂ := Option.some.inj h2
            rw [← hEq]
            exact not_accepts_p3MulFlush2_nonempty _ _ _ _ _ _
        | _ => cases h2
      have hgoal := DetRun.cons s0 ih
      have hws_eq :
          PauliWitSym.step :: (List.replicate rs.length .step ++ [.endSeg, .step, .flip]) =
            List.replicate (⟨qn, qd, accL, accR⟩ :: rs).length .step ++ [.endSeg, .step, .flip] := by
        simp [List.replicate_succ]
      have hwire_eq :
          (PauliWireSym.accSlice prevQn prevQd (decide (vL % 2 = 1)) (decide (vR % 2 = 1)) :: nextRev).reverse ++
              asWire (mulAccPass b1 b2 b3 rs qn qd ⟨vL / 2, hvL⟩ ⟨vR / 2, hvR⟩) =
            nextRev.reverse ++
              asWire (mulAccPass b1 b2 b3 (⟨qn, qd, accL, accR⟩ :: rs) prevQn prevQd carryL carryR) := by
        simp [mulAccPass, asWire, vL, vR, List.reverse_cons, List.append_assoc]
      rw [hws_eq, hwire_eq] at hgoal
      exact hgoal

lemma detRun_p3MulCopyM (b1 b2 b3 : Bool) (xs : List PauliSym) :
    ∀ (ms : List (Bool × Bool × Bool)) (rest nextRev : List PauliWireSym),
      DetRun (.p3MulCopyM b1 b2 b3, xs, msWire ms ++ (.sliceEnd :: rest), nextRev)
        (List.replicate ms.length .step ++ [.endSeg])
        (.p3MulAcc b1 b2 b3 false false 0 0, xs, rest,
          .sliceEnd :: ((msWire ms).reverse ++ nextRev))
  | [], rest, nextRev =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨m1, m2, m3⟩ :: rs, rest, nextRev => by
      simp only [msWire, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        List.reverse_cons, List.append_assoc]
      exact DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (detRun_p3MulCopyM b1 b2 b3 xs rs rest (.mulBit m1 m2 m3 :: nextRev))

lemma detRun_p3MulLoop (xs : List PauliSym) :
    ∀ (ms : List (Bool × Bool × Bool)) (as : List (Bool × Bool × Bool × Bool)),
      ∃ (ws : List PauliWitSym) (asF : List (Bool × Bool × Bool × Bool)),
        ws.length ≤ ms.length * (ms.length + as.length + 2 * ms.length + 6) + 1 ∧
        asAccL asF = asAccL as + msM1 ms * asQn as ∧
        asAccR asF = asAccR as + msM2 ms * asQn as + msM3 ms * asQd as ∧
        asF.length = as.length + 2 * ms.length ∧
        DetRun (.p3MulStart, xs, msWire ms ++ (.sliceEnd :: asWire as), [])
          ws
          (.p3CmpLt false, xs, asWire asF, [])
  | [], as =>
      ⟨[.endSeg], as, by simp, by simp [msM1, decodeNatBits],
        by simp [msM2, msM3, decodeNatBits], by simp,
        DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)⟩
  | ⟨b1, b2, b3⟩ :: rs, as => by
      let as₁ := mulAccPass b1 b2 b3 as false false 0 0
      rcases mulAccPass_spec b1 b2 b3 as false false 0 0 with ⟨hqn, hqd, haL, haR, hlen1⟩
      change asQn as₁ = _ at hqn; change asQd as₁ = _ at hqd
      change asAccL as₁ = _ at haL; change asAccR as₁ = _ at haR
      change as₁.length = as.length + 2 at hlen1
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Fin.val_zero, Nat.add_zero] at hqn hqd haL haR
      have hstep0 : DetStep (.p3MulStart, xs, msWire (⟨b1, b2, b3⟩ :: rs) ++ (.sliceEnd :: asWire as), [])
          .step (.p3MulCopyM b1 b2 b3, xs, msWire rs ++ (.sliceEnd :: asWire as), []) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have hcopy := detRun_p3MulCopyM b1 b2 b3 xs rs (asWire as) []
      simp only [List.append_nil] at hcopy
      have hacc := detRun_p3MulAcc b1 b2 b3 xs as false false 0 0 (.sliceEnd :: (msWire rs).reverse)
      have hrev : ((.sliceEnd :: (msWire rs).reverse).reverse ++ asWire as₁) =
          msWire rs ++ (.sliceEnd :: asWire as₁) := by
        simp [List.reverse_cons, List.append_assoc]
      rw [hrev] at hacc
      rcases detRun_p3MulLoop xs rs as₁ with ⟨wsR, asF, hlenR, hfL, hfR, hlenF, hrunR⟩
      let wsPass : List PauliWitSym := (.step :: (List.replicate rs.length .step ++ [.endSeg])) ++
        (List.replicate as.length .step ++ [.endSeg, .step, .flip])
      refine ⟨wsPass ++ wsR, asF, ?_, ?_, ?_, ?_,
        ((DetRun.cons hstep0 hcopy).trans hacc).trans hrunR⟩
      · simp only [wsPass, List.length_append, List.length_cons, List.length_replicate,
          List.length_nil] at hlenR ⊢
        rw [hlen1] at hlenR
        nlinarith
      · rw [hfL, haL, hqn]
        cases b1 <;> simp [msM1, decodeNatBits] <;> ring
      · rw [hfR, haR, hqn, hqd]
        cases b2 <;> cases b3 <;> simp [msM2, msM3, decodeNatBits] <;> ring
      · simp only [List.length_cons]
        omega

lemma detRun_p3CmpLt (xs : List PauliSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool)) (lt : Bool),
      DetRun (.p3CmpLt lt, xs, asWire as, [])
        (List.replicate as.length .step)
        (.p3CmpLt (foldLt (as.map fun t => t.2.2.1) (as.map fun t => t.2.2.2) lt), xs, [], [])
  | [], lt => .nil _
  | ⟨qn, qd, accL, accR⟩ :: rs, lt => by
      simp only [asWire, List.map_cons, List.length_cons, List.replicate_succ, foldLt]
      refine DetRun.cons ?_ (detRun_p3CmpLt xs rs (stepLt accL accR lt))
      refine ⟨?_, rfl, fun w' _ _ hw h2 => ?_⟩
      · intro h
        have hp : PauliWireSym.accSlice qn qd accL accR :: asWire rs = [] :=
          congrArg (fun c : PauliCfg => c.2.2.1) h
        cases hp
      · cases w' <;> first | exact (hw rfl).elim | cases h2

/-- Complete Phase 3 Equivalence (Soundness, Completeness, and Step Bound in one theorem). -/
theorem phase3_exact (xs : List PauliSym)
    (ns : List (Bool × Bool × Bool × Bool))
    (as : List (Bool × Bool × Bool × Bool))
    (tab : List PauliWireSym)
    (htab : ∀ u ∈ tab, isTabSym u = true)
    (haL0 : asAccL as = 0) (haR0 : asAccR as = 0) :
    (∀ ws, AcceptsFrom (.p3StripSlices false, xs,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab))), []) ws →
      xs = [] ∧
      (nsSm ns + nsDenom ns) * asQn as < nsSp ns * asQn as + nsDenom ns * asQd as) ∧
    ((xs = [] ∧
      (nsSm ns + nsDenom ns) * asQn as < nsSp ns * asQn as + nsDenom ns * asQd as) →
      ∃ ws,
        ws.length ≤ (ns.length + as.length + tab.length + 10) *
          (3 * ns.length + as.length + 10) ∧
        AcceptsFrom (.p3StripSlices false, xs,
          nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab))), []) ws) := by
  rcases detRun_p3StripSlices xs ns false (asWire as ++ (.mulEnd :: tab)) [] with
    ⟨ws1, hlen1, hrun1⟩
  simp only [List.append_nil] at hrun1
  have hrun2 := detRun_p3CopyAcc xs as tab (.sliceEnd :: (msWire (stripAdd ns false)).reverse)
  have hrun3 := detRun_p3DropTab xs tab htab
    ((asWire as).reverse ++ (.sliceEnd :: (msWire (stripAdd ns false)).reverse))
  have hrev3 :
      ((asWire as).reverse ++ (.sliceEnd :: (msWire (stripAdd ns false)).reverse)).reverse =
        msWire (stripAdd ns false) ++ (.sliceEnd :: asWire as) := by
    simp [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [hrev3] at hrun3
  let ms := stripAdd ns false
  rcases stripAdd_spec ns false with ⟨hm1, hm2, hm3, hms_len⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hm1
  rcases detRun_p3MulLoop xs ms as with ⟨ws4, asF, hlen4, hfL, hfR, hlenF, hrun4⟩
  have hrun5 := detRun_p3CmpLt xs asF false
  let ltF := foldLt (asF.map fun t => t.2.2.1) (asF.map fun t => t.2.2.2) false
  have htot := (((hrun1.trans hrun2).trans hrun3).trans hrun4).trans hrun5
  have hlt_iff : ltF = true ↔
      (nsSm ns + nsDenom ns) * asQn as < nsSp ns * asQn as + nsDenom ns * asQd as := by
    dsimp [ltF]
    rw [foldLt_false_iff _ _ (by simp)]
    change asAccL asF < asAccR asF ↔ _
    rw [hfL, hfR, haL0, haR0, Nat.zero_add, Nat.zero_add, hm1, hm2, hm3]
  constructor
  · intro ws hacc
    rcases (htot.accepts_iff ws).mp hacc with ⟨wsEnd, _, haccEnd⟩
    cases wsEnd with
    | nil =>
        have hEq := (acceptsFrom_nil_iff _).mp haccEnd
        injection hEq with h1 h2
        injection h2 with hxs _
        have hlt : ltF = true := by injection h1
        exact ⟨hxs, hlt_iff.mp hlt⟩
    | cons w' ws' =>
        rcases (acceptsFrom_cons_iff _ w' ws').mp haccEnd with ⟨_, hst, _⟩
        cases w' <;> cases hst
  · rintro ⟨rfl, hineq⟩
    have hlt : ltF = true := hlt_iff.mpr hineq
    let wsTot : List PauliWitSym :=
      ws1 ++ (List.replicate as.length .step ++ [.endSeg]) ++
        (List.replicate tab.length .step ++ [.flip]) ++ ws4 ++
        List.replicate asF.length .step
    refine ⟨wsTot, ?_, ?_⟩
    · simp only [wsTot, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, hlenF]
      nlinarith
    · rw [htot.accepts_iff]
      refine ⟨[], by simp [wsTot], ?_⟩
      dsimp only [ltF] at hlt
      rw [acceptsFrom_nil_iff, hlt]

end TruthMines.Results.PauliOneNormAmplification
