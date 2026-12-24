/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.PauliOneNormAmplification.CodecAndCert

/-!
# Phase 1 Soundness and Completeness: Stabilizer-Destabilizer Tableau and Header Parsing

Proves soundness, completeness, and polynomial step bounds for Phase 1A (`1^n .sep`), Phase 1B
(`n × n` column-by-column tableau construction), Phase 1C (`n²`-pair symplectic commutation and
destabilizer orthogonality check), and Phase 1D (`denom`, `p`, `q_num`, `q_den` parsing and
`1 ≤ denom`, `1 ≤ q_den < q_num` verification) of `pauliWireSpec`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open scoped BigOperators Matrix ComplexOrder

/-! ## 1. Structured Input Decomposition and Parity/Phase Fold Lemmas -/

lemma decodeRatPauli_eq_some_iff (s : List PauliSym) (r : ℚ) (tail : List PauliSym) :
    decodeRatPauli s = some (r, tail) ↔
      ∃ (negSign : Bool) (bsNum bsDen : List Bool),
        1 ≤ decodeNatBits bsDen ∧
        s = (if negSign then [.neg] else []) ++ bsNum.map .bit ++
          (.sep :: (bsDen.map .bit ++ (.sep :: tail))) ∧
        r = ((if negSign then -(decodeNatBits bsNum : ℤ) else (decodeNatBits bsNum : ℤ)) : ℚ) /
          (decodeNatBits bsDen : ℚ) := by
  unfold decodeRatPauli
  cases h1 : decodeIntPauli s with
  | none =>
      dsimp only
      constructor
      · intro h; cases h
      · rintro ⟨negSign, bsNum, bsDen, _, hs, _⟩
        have hok := (decodeIntPauli_eq_some_iff s
          (if negSign then -(decodeNatBits bsNum : ℤ) else (decodeNatBits bsNum : ℤ))
          (bsDen.map .bit ++ (.sep :: tail))).mpr
          ⟨negSign, bsNum, by simpa [List.append_assoc] using hs, rfl⟩
        rw [h1] at hok; cases hok
  | some p1 =>
      rcases p1 with ⟨num, r1⟩
      dsimp only
      rcases (decodeIntPauli_eq_some_iff s num r1).mp h1 with ⟨negSign, bsNum, hs1, hnum⟩
      cases h2 : decodeBinNatPauli r1 with
      | none =>
          dsimp only
          constructor
          · intro h; cases h
          · rintro ⟨negSign', bsNum', bsDen, _, hs, _⟩
            have h1' := (decodeIntPauli_eq_some_iff s
              (if negSign' then -(decodeNatBits bsNum' : ℤ) else (decodeNatBits bsNum' : ℤ))
              (bsDen.map .bit ++ (.sep :: tail))).mpr
              ⟨negSign', bsNum', by simpa [List.append_assoc] using hs, rfl⟩
            rw [h1] at h1'
            injection h1' with hp
            injection hp with _ hr1
            subst hr1
            have hok := (decodeBinNatPauli_eq_some_iff _ (decodeNatBits bsDen) tail).mpr
              ⟨bsDen, rfl, rfl⟩
            rw [h2] at hok; cases hok
      | some p2 =>
          rcases p2 with ⟨den, r2⟩
          dsimp only
          rcases (decodeBinNatPauli_eq_some_iff r1 den r2).mp h2 with ⟨bsDen, hr1, hden⟩
          by_cases hge : 1 ≤ den
          · simp only [hge, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
            constructor
            · rintro ⟨rfl, rfl⟩
              refine ⟨negSign, bsNum, bsDen, hden ▸ hge, ?_, ?_⟩
              · rw [hs1, hr1]
              · cases negSign <;> simp [hnum, hden]
            · rintro ⟨negSign', bsNum', bsDen', _, hs, hr⟩
              have h1' := (decodeIntPauli_eq_some_iff s
                (if negSign' then -(decodeNatBits bsNum' : ℤ) else (decodeNatBits bsNum' : ℤ))
                (bsDen'.map .bit ++ (.sep :: tail))).mpr
                ⟨negSign', bsNum', by simpa [List.append_assoc] using hs, rfl⟩
              rw [h1] at h1'
              injection h1' with hp1
              injection hp1 with hnum' hr1'
              have h2' := (decodeBinNatPauli_eq_some_iff r1 (decodeNatBits bsDen') tail).mpr
                ⟨bsDen', hr1', rfl⟩
              rw [h2] at h2'
              injection h2' with hp2
              injection hp2 with hden' htail'
              refine ⟨?_, htail'⟩
              cases negSign' <;> simp [hr, hnum', hden']
          · simp only [hge, ↓reduceIte]
            constructor
            · intro h; cases h
            · rintro ⟨negSign', bsNum', bsDen', hge', hs, _⟩
              have h1' := (decodeIntPauli_eq_some_iff s
                (if negSign' then -(decodeNatBits bsNum' : ℤ) else (decodeNatBits bsNum' : ℤ))
                (bsDen'.map .bit ++ (.sep :: tail))).mpr
                ⟨negSign', bsNum', by simpa [List.append_assoc] using hs, rfl⟩
              rw [h1] at h1'
              injection h1' with hp1
              injection hp1 with _ hr1'
              have h2' := (decodeBinNatPauli_eq_some_iff r1 (decodeNatBits bsDen') tail).mpr
                ⟨bsDen', hr1', rfl⟩
              rw [h2] at h2'
              injection h2' with hp2
              injection hp2 with hden' _
              exact (hge (hden'.symm ▸ hge')).elim

structure ParsedHeader (s : List PauliSym) (I : PauliSumInstance) where
  bsD : List Bool
  negP : Bool
  bsPN : List Bool
  bsPD : List Bool
  bsQN : List Bool
  bsQD : List Bool
  r4 : List PauliSym
  hs_eq : s = List.replicate I.n .tick ++
    (.sep :: (bsD.map .bit ++ (.sep :: ((if negP then [.neg] else []) ++ bsPN.map .bit ++
      (.sep :: (bsPD.map .bit ++ (.sep :: (bsQN.map .bit ++
        (.sep :: (bsQD.map .bit ++ (.sep :: r4)))))))))))
  hn_ge : 1 ≤ I.n
  hdenom_eq : decodeNatBits bsD = I.denom
  hdenom_ge : 1 ≤ decodeNatBits bsD
  hpd_ge : 1 ≤ decodeNatBits bsPD
  hqd_ge : 1 ≤ decodeNatBits bsQD
  hqd_lt_qn : decodeNatBits bsQD < decodeNatBits bsQN
  hq_eq : I.q = (decodeNatBits bsQN : ℚ) / (decodeNatBits bsQD : ℚ)
  hterms : decodePauliTerms I.n s.length r4 = some I.terms

lemma parse_valid_instance {s : List PauliSym} {I : PauliSumInstance}
    (hdec : decodePauliSumInstance s = some I)
    (hval : IsHighCompletenessInstance I) :
    Nonempty (ParsedHeader s I) := by
  rcases hval with ⟨hn1, hden1, hq1, _, _, _⟩
  unfold decodePauliSumInstance at hdec
  cases hu : decodeUnaryPauli s with
  | none => rw [hu] at hdec; simp at hdec
  | some pu =>
      rcases pu with ⟨n, r1⟩
      rw [hu] at hdec; dsimp only at hdec
      cases hd : decodeBinNatPauli r1 with
      | none => rw [hd] at hdec; simp at hdec
      | some pd =>
          rcases pd with ⟨denom, r2⟩
          rw [hd] at hdec; dsimp only at hdec
          cases hp : decodeRatPauli r2 with
          | none => rw [hp] at hdec; simp at hdec
          | some pp =>
              rcases pp with ⟨p, r3⟩
              rw [hp] at hdec; dsimp only at hdec
              cases hq : decodeRatPauli r3 with
              | none => rw [hq] at hdec; simp at hdec
              | some pq =>
                  rcases pq with ⟨q, r4⟩
                  rw [hq] at hdec; dsimp only at hdec
                  cases ht : decodePauliTerms n s.length r4 with
                  | none => rw [ht] at hdec; simp at hdec
                  | some terms =>
                      rw [ht] at hdec; dsimp only at hdec
                      injection hdec with hI
                      subst hI
                      have hs_u := (decodeUnaryPauli_eq_some_iff s n r1).mp hu
                      rcases (decodeBinNatPauli_eq_some_iff r1 denom r2).mp hd with ⟨bsD, hr1, hbsd⟩
                      rcases (decodeRatPauli_eq_some_iff r2 p r3).mp hp with
                        ⟨negP, bsPN, bsPD, hpd1, hr2, _⟩
                      rcases (decodeRatPauli_eq_some_iff r3 q r4).mp hq with
                        ⟨negQ, bsQN, bsQD, hqd1, hr3, hq_rat⟩
                      have hnegQ : negQ = false := by
                        cases negQ with
                        | false => rfl
                        | true =>
                            exfalso
                            simp only [↓reduceIte, Int.cast_natCast] at hq_rat
                            have hqd_pos : (0 : ℚ) < (decodeNatBits bsQD : ℚ) := by
                              exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hqd1)
                            have hqn_nonneg : (0 : ℚ) ≤ (decodeNatBits bsQN : ℚ) :=
                              Nat.cast_nonneg _
                            have hnum_nonpos : ((-(decodeNatBits bsQN : ℤ) : ℤ) : ℚ) ≤ 0 := by
                              push_cast; linarith
                            have hle0 : q ≤ 0 := by
                              rw [hq_rat]
                              exact div_nonpos_of_nonpos_of_nonneg hnum_nonpos (le_of_lt hqd_pos)
                            linarith
                      subst hnegQ
                      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append,
                        Int.cast_natCast] at hr3 hq_rat
                      have hqd_lt : decodeNatBits bsQD < decodeNatBits bsQN := by
                        have hqd_pos : (0 : ℚ) < (decodeNatBits bsQD : ℚ) := by
                          exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hqd1)
                        rw [hq_rat, one_lt_div hqd_pos] at hq1
                        exact Nat.cast_lt.mp hq1
                      exact ⟨⟨bsD, negP, bsPN, bsPD, bsQN, bsQD, r4,
                        by rw [hs_u, hr1, hr2, hr3],
                        hn1, hbsd, hbsd.symm ▸ hden1, hpd1, hqd1, hqd_lt, hq_rat, ht⟩⟩

lemma foldl_xor_countP {α : Type*} (f : α → Bool) :
    ∀ (l : List α) (b₀ : Bool),
      l.foldl (fun b x => xor b (f x)) b₀ = xor b₀ (decide (l.countP f % 2 = 1))
  | [], b₀ => by cases b₀ <;> simp
  | x :: rs, b₀ => by
      simp only [List.foldl_cons, foldl_xor_countP f rs, List.countP_cons]
      cases hfx : f x <;> cases b₀ <;>
        (by_cases hm : rs.countP f % 2 = 1 <;> simp [hm] <;> omega)

lemma countP_finRange_eq_card_filter {n : ℕ} (f : Fin n → Bool) :
    (List.finRange n).countP f = (Finset.univ.filter fun j : Fin n => f j).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange n).filter f).Nodup := (List.nodup_finRange n).filter f
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1; ext j; simp

lemma foldl_antiComm_finRange {n : ℕ} (P Q : PauliString n) :
    (List.finRange n).foldl (fun b j => xor b (pauliAntiComm (P j) (Q j))) false =
      !pauliCommutes P Q := by
  rw [foldl_xor_countP, Bool.false_xor, countP_finRange_eq_card_filter]
  unfold pauliCommutes symplecticWeight
  by_cases h : (Finset.univ.filter fun j : Fin n => pauliAntiComm (P j) (Q j)).card % 2 = 0
  · simp [h]
  · have h1 : (Finset.univ.filter fun j : Fin n => pauliAntiComm (P j) (Q j)).card % 2 = 1 := by
      omega
    simp [h1]

def stepPhaseSub (t p : Fin 4) : Fin 4 :=
  ⟨(t.val + (4 - p.val)) % 4, Nat.mod_lt _ (by decide)⟩

lemma list_sum_fin4_le_four_mul {α : Type*} (p : α → Fin 4) :
    ∀ l : List α, (l.map fun x => (p x).val).sum ≤ 4 * l.length
  | [] => by simp
  | x :: rs => by
      have hx : (p x).val < 4 := (p x).isLt
      have ih := list_sum_fin4_le_four_mul p rs
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega

lemma foldl_stepPhaseSub {α : Type*} (p : α → Fin 4) :
    ∀ (l : List α) (t₀ : Fin 4),
      l.foldl (fun t x => stepPhaseSub t (p x)) t₀ =
        ⟨(t₀.val + (4 * l.length - (l.map fun x => (p x).val).sum)) % 4,
          Nat.mod_lt _ (by decide)⟩
  | [], t₀ => by
      ext; dsimp
      have ht : t₀.val < 4 := t₀.isLt
      omega
  | x :: rs, t₀ => by
      simp only [List.foldl_cons, foldl_stepPhaseSub p rs]
      ext
      dsimp [stepPhaseSub]
      have hx : (p x).val < 4 := (p x).isLt
      have hsum := list_sum_fin4_le_four_mul p rs
      simp only [List.map_cons, List.sum_cons]
      omega

lemma foldl_stepPhaseSub_finRange {n : ℕ} (R G : PauliString n) (t₀ : Fin 4) :
    (List.finRange n).foldl (fun t j => stepPhaseSub t (pauliPhase (R j) (G j))) t₀ =
      ⟨(t₀.val + (4 - (pauliStringPhase R G).val)) % 4, Nat.mod_lt _ (by decide)⟩ := by
  rw [foldl_stepPhaseSub]
  ext
  dsimp [pauliStringPhase]
  have hsum_eq :
      ((List.finRange n).map fun j : Fin n => (pauliPhase (R j) (G j)).val).sum =
        ∑ j : Fin n, (pauliPhase (R j) (G j)).val := by
    rw [Fin.sum_univ_def]
  have hle := list_sum_fin4_le_four_mul (fun j : Fin n => pauliPhase (R j) (G j)) (List.finRange n)
  rw [List.length_finRange, hsum_eq] at hle ⊢
  omega

/-! ## 2. Canonical Partial and Full Tableau Wire Encodings -/

def qubitPartialRow {n m : ℕ} (g d : Fin m → PauliString n) (s : Fin m → Bool)
    (gcIdx : ℕ) (j : Fin n) : List PauliWireSym :=
  (List.ofFn fun k : Fin m =>
    .gCell (g k j) (d k j) (s k) (k.val == 0) (k.val == 0)) ++
  [.qEnd 0 0 (j.val == gcIdx)]

def tableauPartialWire {n m : ℕ} (g d : Fin m → PauliString n) (s : Fin m → Bool)
    (gcIdx : ℕ) : List PauliWireSym :=
  (List.finRange n).flatMap (qubitPartialRow g d s gcIdx)

def qubitRow {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : ℕ) (R P : PauliString n) (j : Fin n) : List PauliWireSym :=
  (List.ofFn fun k : Fin n =>
    .gCell (g k j) (d k j) (s k) (k.val == a) (k.val == b)) ++
  [.qEnd (R j) (P j) false]

def tableauWire {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : ℕ) (R P : PauliString n) : List PauliWireSym :=
  (List.finRange n).flatMap (qubitRow g d s a b R P)

lemma tableauPartialWire_eq_tableauWire {n : ℕ}
    (g d : Fin n → PauliString n) (s : Fin n → Bool) :
    tableauPartialWire g d s n =
      tableauWire g d s 0 0 (pauliStringZero n) (pauliStringZero n) := by
  unfold tableauPartialWire tableauWire
  congr 1; funext j
  unfold qubitPartialRow qubitRow pauliStringZero
  have hj : (j.val == n) = false := beq_eq_false_iff_ne.mpr (ne_of_lt j.isLt)
  rw [hj]

lemma qubitRow_length {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : ℕ) (R P : PauliString n) (j : Fin n) :
    (qubitRow g d s a b R P j).length = n + 1 := by
  simp [qubitRow]

lemma tableauWire_length {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : ℕ) (R P : PauliString n) :
    (tableauWire g d s a b R P).length = n * (n + 1) := by
  unfold tableauWire
  have haux : ∀ l : List (Fin n),
      (l.flatMap (qubitRow g d s a b R P)).length = l.length * (n + 1) := by
    intro l; induction l with
    | nil => simp
    | cons j rs ih =>
        simp only [List.flatMap_cons, List.length_append, qubitRow_length, ih, List.length_cons]
        ring
  rw [haux, List.length_finRange]

lemma isTabSym_tableauWire {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : ℕ) (R P : PauliString n) :
    ∀ u ∈ tableauWire g d s a b R P, isTabSym u = true := by
  intro u hu
  unfold tableauWire at hu
  rw [List.mem_flatMap] at hu
  rcases hu with ⟨j, _, hj⟩
  unfold qubitRow at hj
  rw [List.mem_append] at hj
  rcases hj with h1 | h2
  · rw [List.mem_ofFn] at h1
    rcases h1 with ⟨k, rfl⟩; rfl
  · simp at h2; subst h2; rfl

/-! ## 3. Phase 1A (`1^n .sep`) and Generic Tail Copier `.p1CopyTail` -/

lemma detRun_p1CopyTail (dest : TailDest) (xs : List PauliSym) :
    ∀ (rem nextRev : List PauliWireSym),
      DetRun (.p1CopyTail dest, xs, rem, nextRev)
        (List.replicate rem.length .step ++ [.flip])
        ((match dest with
          | .afterH1 => .p1H2CopySlices
          | .afterH2 => .p1H3CopySlices
          | .toTermLoop => .p2TermChoice),
          xs, nextRev.reverse ++ rem, [])
  | [], nextRev => by
      cases dest <;>
        exact DetRun.cons
          (detStep_of_unique (by intro h; cases h)
            (by simp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip])
            fun w' hw => by cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)
  | u :: rs, nextRev => by
      have ih := detRun_p1CopyTail dest xs rs (u :: nextRev)
      have s0 : DetStep (.p1CopyTail dest, xs, u :: rs, nextRev) .step
          (.p1CopyTail dest, xs, rs, u :: nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [List.length_cons, List.replicate_succ, List.cons_append, List.reverse_cons,
        List.append_assoc, List.singleton_append, List.nil_append] using DetRun.cons s0 ih

lemma detRun_p1UnaryAux (r1 : List PauliSym) :
    ∀ (k : ℕ) (isFirst : Bool) (nextRev : List PauliWireSym),
      (isFirst = false ∨ 1 ≤ k) →
      DetRun (.p1Unary isFirst, List.replicate k .tick ++ (.sep :: r1), [], nextRev)
        (List.replicate k .step ++ [.xSep, .flip])
        (.p1GrowStart true, r1,
          nextRev.reverse ++
            (if isFirst then
              match k with
              | 0 => []
              | m + 1 => .qEnd 0 0 true :: List.replicate m (.qEnd 0 0 false)
             else List.replicate k (.qEnd 0 0 false)), [])
  | 0, false, nextRev, _ => by
      have s1 : DetStep (.p1Unary false, .sep :: r1, [], nextRev) .xSep
          (.p1UnaryFlip, r1, [], nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have s2 : DetStep (.p1UnaryFlip, r1, [], nextRev) .flip
          (.p1GrowStart true, r1, nextRev.reverse, []) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa using DetRun.cons s1 (DetRun.cons s2 (.nil _))
  | 0, true, _, h => by simp at h
  | m + 1, isFirst, nextRev, _ => by
      have ih := detRun_p1UnaryAux r1 m false (.qEnd 0 0 isFirst :: nextRev) (Or.inl rfl)
      have s0 : DetStep
          (.p1Unary isFirst, .tick :: (List.replicate m .tick ++ (.sep :: r1)), [], nextRev)
          .step
          (.p1Unary false, List.replicate m .tick ++ (.sep :: r1), [],
            .qEnd 0 0 isFirst :: nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | (cases isFirst <;> rfl)
      have hgoal := DetRun.cons s0 ih
      cases isFirst <;>
        simpa [List.replicate_succ, List.reverse_cons, List.append_assoc] using hgoal

lemma initQEnd_eq_partialWire {n : ℕ} (hn : 1 ≤ n) :
    (match n with
      | 0 => []
      | m + 1 => PauliWireSym.qEnd 0 0 true :: List.replicate m (.qEnd 0 0 false)) =
    tableauPartialWire (n := n) (m := 0) Fin.elim0 Fin.elim0 Fin.elim0 0 := by
  cases n with
  | zero => omega
  | succ m =>
      unfold tableauPartialWire
      rw [List.finRange_succ]
      simp only [List.flatMap_cons, qubitPartialRow, List.ofFn_zero, List.nil_append,
        Fin.val_zero, beq_self_eq_true, List.singleton_append]
      have htail : ∀ l : List (Fin m),
          (l.map Fin.succ).flatMap (qubitPartialRow (n := m + 1) (m := 0)
            Fin.elim0 Fin.elim0 Fin.elim0 0) =
            List.replicate l.length (.qEnd 0 0 false) := by
        intro l; induction l with
        | nil => rfl
        | cons j rs ih =>
            simp [qubitPartialRow, ih, List.replicate_succ]
      rw [htail (List.finRange m), List.length_finRange]

lemma detRun_p1Unary {n : ℕ} (hn : 1 ≤ n) (r1 : List PauliSym) :
    DetRun (.p1Unary true, List.replicate n .tick ++ (.sep :: r1), [], [])
      (List.replicate n .step ++ [.xSep, .flip])
      (.p1GrowStart true, r1,
        tableauPartialWire (n := n) (m := 0) Fin.elim0 Fin.elim0 Fin.elim0 0, []) := by
  have h := detRun_p1UnaryAux r1 n true [] (Or.inr hn)
  have heq := initQEnd_eq_partialWire hn
  cases n with
  | zero => omega
  | succ m =>
      simp only [List.reverse_nil, List.nil_append, ↓reduceIte] at h heq
      rw [heq] at h
      exact h

/-! ## 4. Phase 1B (`n × n` Column-by-Column Tableau Construction) -/

def snocCol {n m : ℕ} (f : Fin m → PauliString n) (col : PauliString n) :
    Fin (m + 1) → PauliString n :=
  Fin.snoc f col

def snocBool {m : ℕ} (s : Fin m → Bool) (b : Bool) : Fin (m + 1) → Bool :=
  Fin.snoc s b

lemma detRun_copyGCells (isF ns pGC : Bool) (xs : List PauliSym) :
    ∀ (cells rest nextRev : List PauliWireSym),
      (∀ u ∈ cells, ∃ g d s cA cB, u = .gCell g d s cA cB) →
      DetRun (.p1GrowScan isF ns pGC, xs, cells ++ rest, nextRev)
        (List.replicate cells.length .step)
        (.p1GrowScan isF ns pGC, xs, rest, cells.reverse ++ nextRev)
  | [], rest, nextRev, _ => .nil _
  | u :: rs, rest, nextRev, hcells => by
      rcases hcells u List.mem_cons_self with ⟨g, d, s, cA, cB, rfl⟩
      have ih := detRun_copyGCells isF ns pGC xs rs rest (.gCell g d s cA cB :: nextRev)
        fun v hv => hcells v (List.mem_cons_of_mem _ hv)
      have s0 : DetStep (.p1GrowScan isF ns pGC, xs, (.gCell g d s cA cB :: rs) ++ rest, nextRev)
          .step (.p1GrowScan isF ns pGC, xs, rs ++ rest, .gCell g d s cA cB :: nextRev) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [List.length_cons, List.replicate_succ, List.reverse_cons,
        List.append_assoc, List.singleton_append] using DetRun.cons s0 ih

lemma qubitPartialRow_snoc {n m : ℕ} (g d : Fin m → PauliString n) (s : Fin m → Bool)
    (gNew dNew : PauliString n) (sNew : Bool) (emitGC : Bool) (j : Fin n) :
    (List.ofFn fun k : Fin m =>
        PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == 0) (k.val == 0)) ++
      [.gCell (gNew j) (dNew j) sNew (m == 0) (m == 0), .qEnd 0 0 emitGC] =
    (List.ofFn fun k : Fin (m + 1) =>
        PauliWireSym.gCell (snocCol g gNew k j) (snocCol d dNew k j) (snocBool s sNew k)
          (k.val == 0) (k.val == 0)) ++
      [.qEnd 0 0 emitGC] := by
  rw [List.ofFn_succ']
  simp only [snocCol, snocBool, Fin.snoc_castSucc, Fin.val_castSucc, Fin.snoc_last,
    Fin.val_last, List.concat_eq_append, List.append_assoc, List.singleton_append]

lemma p1Grow_pass_complete {n m : ℕ} (hm : m < n) (xs : List PauliSym)
    (g d : Fin m → PauliString n) (s : Fin m → Bool)
    (gNew dNew : PauliString n) (sNew : Bool) :
    ∃ ws, ws.length ≤ n * (m + 3) + 2 ∧
      runWireSteps pauliWireSpec
        (.p1GrowStart (m == 0), xs, tableauPartialWire g d s m, []) ws =
      some ((if m + 1 == n then .p1ChkRowStart false false false false else .p1GrowStart false),
        xs, tableauPartialWire (snocCol g gNew) (snocCol d dNew) (snocBool s sNew) (m + 1), []) := by
  have _ := hm
  have hscan :
      ∀ (rows : List (Fin n)) (idx : ℕ)
        (hidx : ∀ (t : ℕ) (ht : t < rows.length), (rows[t]'ht).val = idx + t)
        (nextRev : List PauliWireSym),
        idx + rows.length = n →
        ∃ wsR, wsR.length ≤ rows.length * (m + 2) ∧
          runWireSteps pauliWireSpec
            (.p1GrowScan (m == 0) sNew (idx == m + 1), xs,
              rows.flatMap (qubitPartialRow g d s m), nextRev) wsR =
          some (.p1GrowScan (m == 0) sNew (n == m + 1), xs, [],
            (rows.flatMap (qubitPartialRow (snocCol g gNew) (snocCol d dNew)
              (snocBool s sNew) (m + 1))).reverse ++ nextRev) := by
    intro rows
    induction rows with
    | nil =>
        intro idx _ nextRev hsum
        rw [List.length_nil, Nat.add_zero] at hsum
        subst idx
        exact ⟨[], by simp, rfl⟩
    | cons j rs ih =>
        intro idx hidx nextRev hsum
        have hj0 : j.val = idx := by
          have h0 := hidx 0 (by simp)
          simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
        have hrs_idx : ∀ (t : ℕ) (ht : t < rs.length), (rs[t]'ht).val = (idx + 1) + t := by
          intro t ht
          have := hidx (t + 1) (by simp [ht])
          simp only [List.getElem_cons_succ] at this
          omega
        have hrs_sum : (idx + 1) + rs.length = n := by
          simp only [List.length_cons] at hsum; omega
        let cells := List.ofFn fun k : Fin m =>
          PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == 0) (k.val == 0)
        have hcopy := (detRun_copyGCells (m == 0) sNew (idx == m + 1) xs cells
          (.qEnd 0 0 (j.val == m) :: rs.flatMap (qubitPartialRow g d s m)) nextRev
          (fun u hu => by
            rw [List.mem_ofFn] at hu; rcases hu with ⟨k, rfl⟩; exact ⟨_, _, _, _, _, rfl⟩)).runWireSteps
        let nr1 := .qEnd 0 0 (idx == m + 1) ::
          .gCell (gNew j) (dNew j) sNew (m == 0) (m == 0) :: (cells.reverse ++ nextRev)
        have hpair : runWireSteps pauliWireSpec
            (.p1GrowScan (m == 0) sNew (idx == m + 1), xs,
              .qEnd 0 0 (j.val == m) :: rs.flatMap (qubitPartialRow g d s m),
              cells.reverse ++ nextRev)
            [.pauliPair (gNew j) (dNew j), .step] =
            some (.p1GrowScan (m == 0) sNew ((idx + 1) == m + 1), xs,
              rs.flatMap (qubitPartialRow g d s m), nr1) := by
          have hbeq : (j.val == m) = ((idx + 1) == m + 1) := by
            rw [hj0]; by_cases h : idx = m <;> simp [h]
          rw [hbeq]; rfl
        rcases ih (idx + 1) hrs_idx nr1 hrs_sum with ⟨wsR, hlenR, hrunR⟩
        let wsRow : List PauliWitSym :=
          List.replicate cells.length .step ++ [.pauliPair (gNew j) (dNew j), .step]
        refine ⟨wsRow ++ wsR, ?_, ?_⟩
        · have hc : cells.length = m := by simp [cells]
          simp only [wsRow, List.length_append, List.length_replicate, hc, List.length_cons,
            List.length_nil]
          nlinarith
        · rw [runWireSteps_append, show (j :: rs).flatMap (qubitPartialRow g d s m) =
              cells ++ (.qEnd 0 0 (j.val == m) :: rs.flatMap (qubitPartialRow g d s m)) by
              simp [qubitPartialRow, cells, List.append_assoc]]
          rw [runWireSteps_append, hcopy]; dsimp only; rw [hpair]; dsimp only; rw [hrunR]
          congr 1; congr 1; congr 1; congr 1
          simp only [List.flatMap_cons, qubitPartialRow, ← qubitPartialRow_snoc, hj0, nr1, cells,
            List.reverse_append, List.reverse_cons, List.nil_append,
            List.append_assoc, List.cons_append]
  rcases hscan (List.finRange n) 0 (fun t ht => by simp) [] (by simp) with ⟨wsR, hlenR, hrunR⟩
  refine ⟨[.bit sNew] ++ wsR ++ [.flip], ?_, ?_⟩
  · simp only [List.length_finRange] at hlenR
    simp only [List.length_append, List.length_cons, List.length_nil]
    nlinarith
  · rw [runWireSteps_append, runWireSteps_append]
    have h0 : runWireSteps pauliWireSpec
        (.p1GrowStart (m == 0), xs, tableauPartialWire g d s m, []) [.bit sNew] =
        some (.p1GrowScan (m == 0) sNew (0 == m + 1), xs,
          (List.finRange n).flatMap (qubitPartialRow g d s m), []) := rfl
    rw [h0]; dsimp only; rw [hrunR]
    dsimp [runWireSteps, stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
    have hbeq : (n == m + 1) = (m + 1 == n) := by
      by_cases h : n = m + 1 <;> simp [h, eq_comm]
    rw [hbeq]
    cases (m + 1 == n) <;> simp [tableauPartialWire]

lemma p1Grow_pass_sound {n m : ℕ} (hm : m < n) (xs : List PauliSym)
    (g d : Fin m → PauliString n) (s : Fin m → Bool)
    (ws : List PauliWitSym)
    (hacc : AcceptsFrom (.p1GrowStart (m == 0), xs, tableauPartialWire g d s m, []) ws) :
    ∃ (gNew dNew : PauliString n) (sNew : Bool) (ws' : List PauliWitSym),
      AcceptsFrom
        ((if m + 1 == n then .p1ChkRowStart false false false false else .p1GrowStart false),
          xs, tableauPartialWire (snocCol g gNew) (snocCol d dNew) (snocBool s sNew) (m + 1), [])
        ws' := by
  have _ := hm
  cases ws with
  | nil => simp [acceptsFrom_nil_iff] at hacc
  | cons w0 ws0 =>
      rcases (acceptsFrom_cons_iff _ w0 ws0).mp hacc with ⟨cfg0, h0, hacc0⟩
      cases w0 with
      | bit sNew =>
          injection h0 with hEq; subst hEq
          have hscan :
              ∀ (rows : List (Fin n)) (idx : ℕ)
                (hidx : ∀ (t : ℕ) (ht : t < rows.length), (rows[t]'ht).val = idx + t)
                (hsum : idx + rows.length = n)
                (gPre dPre : Fin idx → Fin 4)
                (nextRev : List PauliWireSym) (wsCur : List PauliWitSym),
                AcceptsFrom (.p1GrowScan (m == 0) sNew (idx == m + 1), xs,
                  rows.flatMap (qubitPartialRow g d s m), nextRev) wsCur →
                ∃ (gSuf dSuf : Fin rows.length → Fin 4) (wsRem : List PauliWitSym),
                  let gFull : PauliString n := fun q =>
                    if hq : q.val < idx then gPre ⟨q.val, hq⟩
                    else gSuf ⟨q.val - idx, by have := q.isLt; omega⟩
                  let dFull : PauliString n := fun q =>
                    if hq : q.val < idx then dPre ⟨q.val, hq⟩
                    else dSuf ⟨q.val - idx, by have := q.isLt; omega⟩
                  AcceptsFrom (.p1GrowScan (m == 0) sNew (n == m + 1), xs, [],
                    (rows.flatMap (qubitPartialRow (snocCol g gFull) (snocCol d dFull)
                      (snocBool s sNew) (m + 1))).reverse ++ nextRev) wsRem := by
            intro rows
            induction rows with
            | nil =>
                intro idx _ hsum gPre dPre nextRev wsCur hcur
                rw [List.length_nil, Nat.add_zero] at hsum
                subst idx
                exact ⟨Fin.elim0, Fin.elim0, wsCur, by simpa using hcur⟩
            | cons j rs ih =>
                intro idx hidx hsum gPre dPre nextRev wsCur hcur
                have hj0 : j.val = idx := by
                  have h0 := hidx 0 (by simp)
                  simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
                have hrs_idx : ∀ (t : ℕ) (ht : t < rs.length), (rs[t]'ht).val = (idx + 1) + t := by
                  intro t ht
                  have := hidx (t + 1) (by simp [ht])
                  simp only [List.getElem_cons_succ] at this; omega
                have hrs_sum : (idx + 1) + rs.length = n := by
                  simp only [List.length_cons] at hsum; omega
                let cells := List.ofFn fun k : Fin m =>
                  PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == 0) (k.val == 0)
                have hdet := detRun_copyGCells (m == 0) sNew (idx == m + 1) xs cells
                  (.qEnd 0 0 (j.val == m) :: rs.flatMap (qubitPartialRow g d s m)) nextRev
                  (fun u hu => by
                    rw [List.mem_ofFn] at hu; rcases hu with ⟨k, rfl⟩; exact ⟨_, _, _, _, _, rfl⟩)
                have hcur' : AcceptsFrom (.p1GrowScan (m == 0) sNew (idx == m + 1), xs,
                    cells ++ (.qEnd 0 0 (j.val == m) :: rs.flatMap (qubitPartialRow g d s m)),
                    nextRev) wsCur := by
                  simpa [qubitPartialRow, cells, List.append_assoc] using hcur
                rcases (hdet.accepts_iff wsCur).mp hcur' with ⟨ws1, _, hacc1⟩
                cases ws1 with
                | nil => simp [acceptsFrom_nil_iff] at hacc1
                | cons wp ws2 =>
                    rcases (acceptsFrom_cons_iff _ wp ws2).mp hacc1 with ⟨cfgP, hp, hacc2⟩
                    cases wp with
                    | pauliPair gv dv =>
                        injection hp with hEqP; subst hEqP
                        cases ws2 with
                        | nil => simp [acceptsFrom_nil_iff] at hacc2
                        | cons ws_step ws3 =>
                            rcases (acceptsFrom_cons_iff _ ws_step ws3).mp hacc2 with
                              ⟨cfgS, hs, hacc3⟩
                            cases ws_step with
                            | step =>
                                injection hs with hEqS; subst hEqS
                                have hbeq : (j.val == m) = ((idx + 1) == m + 1) := by
                                  rw [hj0]; by_cases h : idx = m <;> simp [h]
                                rw [hbeq] at hacc3
                                let gPre' : Fin (idx + 1) → Fin 4 := Fin.snoc gPre gv
                                let dPre' : Fin (idx + 1) → Fin 4 := Fin.snoc dPre dv
                                rcases ih (idx + 1) hrs_idx hrs_sum gPre' dPre' _ ws3 hacc3 with
                                  ⟨gSuf, dSuf, wsRem, hrem⟩
                                refine ⟨Fin.cons gv gSuf, Fin.cons dv dSuf, wsRem, ?_⟩
                                dsimp only at hrem ⊢
                                let gF1 : PauliString n := fun q =>
                                  if hq : q.val < idx + 1 then gPre' ⟨q.val, hq⟩
                                  else gSuf ⟨q.val - (idx + 1), by have := q.isLt; omega⟩
                                let gF2 : PauliString n := fun q =>
                                  if hq : q.val < idx then gPre ⟨q.val, hq⟩
                                  else (Fin.cons gv gSuf : Fin (rs.length + 1) → Fin 4)
                                    ⟨q.val - idx, by have hq_lt := q.isLt; omega⟩
                                have hgEq : gF1 = gF2 := by
                                  funext q; dsimp [gF1, gF2, gPre']
                                  have hq_lt : q.val < n := q.isLt
                                  by_cases h1 : q.val < idx
                                  · have h2 : q.val < idx + 1 := by omega
                                    rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1)]
                                    simp [Fin.snoc, h1]
                                  · by_cases h2 : q.val = idx
                                    · have h3 : q.val < idx + 1 := by omega
                                      have hsub : (⟨q.val - idx, by omega⟩ :
                                          Fin (rs.length + 1)) = 0 := by
                                        ext; simp [h2]
                                      have hlast : (⟨q.val, h3⟩ : Fin (idx + 1)) = Fin.last idx := by
                                        ext; simp [h2]
                                      rw [dite_eq_left_of_eq_true (eq_true h3),
                                        dite_eq_right_of_eq_false (eq_false h1), hlast, hsub,
                                        Fin.snoc_last, Fin.cons_zero]
                                    · have h3 : ¬ (q.val < idx + 1) := by omega
                                      have hsub : (⟨q.val - idx, by omega⟩ :
                                          Fin (rs.length + 1)) =
                                          (⟨q.val - (idx + 1), by omega⟩ : Fin rs.length).succ := by
                                        ext; simp; omega
                                      rw [dite_eq_right_of_eq_false (eq_false h3),
                                        dite_eq_right_of_eq_false (eq_false h1), hsub, Fin.cons_succ]
                                let dF1 : PauliString n := fun q =>
                                  if hq : q.val < idx + 1 then dPre' ⟨q.val, hq⟩
                                  else dSuf ⟨q.val - (idx + 1), by have := q.isLt; omega⟩
                                let dF2 : PauliString n := fun q =>
                                  if hq : q.val < idx then dPre ⟨q.val, hq⟩
                                  else (Fin.cons dv dSuf : Fin (rs.length + 1) → Fin 4)
                                    ⟨q.val - idx, by have hq_lt := q.isLt; omega⟩
                                have hdEq : dF1 = dF2 := by
                                  funext q; dsimp [dF1, dF2, dPre']
                                  have hq_lt : q.val < n := q.isLt
                                  by_cases h1 : q.val < idx
                                  · have h2 : q.val < idx + 1 := by omega
                                    rw [dite_eq_left_of_eq_true (eq_true h2), dite_eq_left_of_eq_true (eq_true h1)]
                                    simp [Fin.snoc, h1]
                                  · by_cases h2 : q.val = idx
                                    · have h3 : q.val < idx + 1 := by omega
                                      have hsub : (⟨q.val - idx, by omega⟩ :
                                          Fin (rs.length + 1)) = 0 := by
                                        ext; simp [h2]
                                      have hlast : (⟨q.val, h3⟩ : Fin (idx + 1)) = Fin.last idx := by
                                        ext; simp [h2]
                                      rw [dite_eq_left_of_eq_true (eq_true h3),
                                        dite_eq_right_of_eq_false (eq_false h1), hlast, hsub,
                                        Fin.snoc_last, Fin.cons_zero]
                                    · have h3 : ¬ (q.val < idx + 1) := by omega
                                      have hsub : (⟨q.val - idx, by omega⟩ :
                                          Fin (rs.length + 1)) =
                                          (⟨q.val - (idx + 1), by omega⟩ : Fin rs.length).succ := by
                                        ext; simp; omega
                                      rw [dite_eq_right_of_eq_false (eq_false h3),
                                        dite_eq_right_of_eq_false (eq_false h1), hsub, Fin.cons_succ]
                                change AcceptsFrom (_, xs, [],
                                  (rs.flatMap (qubitPartialRow (snocCol g gF1) (snocCol d dF1)
                                    (snocBool s sNew) (m + 1))).reverse ++ _) wsRem at hrem
                                change AcceptsFrom (.p1GrowScan (m == 0) sNew (n == m + 1), xs, [],
                                  ((j :: rs).flatMap (qubitPartialRow (snocCol g gF2) (snocCol d dF2)
                                    (snocBool s sNew) (m + 1))).reverse ++ nextRev) wsRem
                                rw [hgEq, hdEq] at hrem
                                have hj_g : gF2 j = gv := by
                                  dsimp [gF2]
                                  have h1 : ¬ (j.val < idx) := by omega
                                  have hsub : (⟨j.val - idx, by have hq_lt := j.isLt; omega⟩ :
                                      Fin (rs.length + 1)) = 0 := by
                                    ext; simp [hj0]
                                  rw [dite_eq_right_of_eq_false (eq_false h1), hsub, Fin.cons_zero]
                                have hj_d : dF2 j = dv := by
                                  dsimp [dF2]
                                  have h1 : ¬ (j.val < idx) := by omega
                                  have hsub : (⟨j.val - idx, by have hq_lt := j.isLt; omega⟩ :
                                      Fin (rs.length + 1)) = 0 := by
                                    ext; simp [hj0]
                                  rw [dite_eq_right_of_eq_false (eq_false h1), hsub, Fin.cons_zero]
                                rw [← hj_g, ← hj_d] at hrem
                                simpa only [List.flatMap_cons, qubitPartialRow,
                                  ← qubitPartialRow_snoc, hj0, cells,
                                  List.reverse_append, List.reverse_cons, List.reverse_nil,
                                  List.nil_append, List.append_assoc, List.singleton_append,
                                  List.cons_append] using hrem
                            | _ => cases hs
                    | _ => cases hp
          rcases hscan (List.finRange n) 0 (fun t ht => by simp) (by simp)
            Fin.elim0 Fin.elim0 [] ws0 hacc0 with ⟨gSuf, dSuf, wsRem, hrem⟩
          dsimp only at hrem
          cases wsRem with
          | nil => simp [acceptsFrom_nil_iff] at hrem
          | cons wf wsF =>
              rcases (acceptsFrom_cons_iff _ wf wsF).mp hrem with ⟨cfgF, hf, haccF⟩
              cases wf with
              | flip =>
                  dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip] at hf
                  have hbeq : (n == m + 1) = (m + 1 == n) := by
                    by_cases h : n = m + 1 <;> simp [h, eq_comm]
                  rw [hbeq] at hf
                  refine ⟨(fun q => gSuf ⟨q.val, by simp⟩),
                    (fun q => dSuf ⟨q.val, by simp⟩), sNew, wsF, ?_⟩
                  cases hmn : (m + 1 == n) <;> rw [hmn] at hf <;>
                    (injection hf with hEqF; subst hEqF;
                     simpa [tableauPartialWire] using haccF)
              | _ => cases hf
      | _ => cases h0

lemma p1Grow_loop_complete {n : ℕ} (xs : List PauliSym)
    (gF dF : Fin n → PauliString n) (sF : Fin n → Bool) :
    ∀ (m : ℕ) (hm : m ≤ n) (g : Fin m → PauliString n) (d : Fin m → PauliString n)
      (s : Fin m → Bool),
      (∀ i : Fin m, g i = gF ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) →
      (∀ i : Fin m, d i = dF ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) →
      (∀ i : Fin m, s i = sF ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) →
      1 ≤ n →
      (m < n →
        ∃ ws, ws.length ≤ (n - m) * (n * (n + 3) + 2) ∧
          runWireSteps pauliWireSpec
            (.p1GrowStart (m == 0), xs, tableauPartialWire g d s m, []) ws =
          some (.p1ChkRowStart false false false false, xs,
            tableauWire gF dF sF 0 0 (pauliStringZero n) (pauliStringZero n), [])) := by
  intro m
  induction hrem : n - m generalizing m with
  | zero =>
      intro _ _ _ _ _ _ _ _ hlt
      omega
  | succ k ih =>
      intro hm g d s hg hd hs hn1 hlt
      let mIdx : Fin n := ⟨m, hlt⟩
      rcases p1Grow_pass_complete hlt xs g d s (gF mIdx) (dF mIdx) (sF mIdx) with
        ⟨ws1, hlen1, hrun1⟩
      have hm1 : m + 1 ≤ n := hlt
      have hg' : ∀ i : Fin (m + 1),
          snocCol g (gF mIdx) i = gF ⟨i.val, lt_of_lt_of_le i.isLt hm1⟩ := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocCol, mIdx]
        · intro j; simp [snocCol, hg j]
      have hd' : ∀ i : Fin (m + 1),
          snocCol d (dF mIdx) i = dF ⟨i.val, lt_of_lt_of_le i.isLt hm1⟩ := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocCol, mIdx]
        · intro j; simp [snocCol, hd j]
      have hs' : ∀ i : Fin (m + 1),
          snocBool s (sF mIdx) i = sF ⟨i.val, lt_of_lt_of_le i.isLt hm1⟩ := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [snocBool, mIdx]
        · intro j; simp [snocBool, hs j]
      by_cases hdone : m + 1 = n
      · subst hdone
        simp only [beq_self_eq_true, ↓reduceIte] at hrun1
        have hgEq : snocCol g (gF mIdx) = gF := by funext i; exact hg' i
        have hdEq : snocCol d (dF mIdx) = dF := by funext i; exact hd' i
        have hsEq : snocBool s (sF mIdx) = sF := by funext i; exact hs' i
        rw [hgEq, hdEq, hsEq, tableauPartialWire_eq_tableauWire] at hrun1
        refine ⟨ws1, ?_, hrun1⟩
        have hk : k = 0 := by omega
        subst hk; simp only [Nat.zero_add, Nat.one_mul]
        nlinarith
      · have hlt' : m + 1 < n := by omega
        have hbeqF : ((m + 1) == n) = false := beq_eq_false_iff_ne.mpr hdone
        have hbeq0 : ((m + 1) == 0) = false := by simp
        rw [hbeqF] at hrun1
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
        rcases ih (m + 1) (by omega) hm1 _ _ _ hg' hd' hs' hn1 hlt' with ⟨ws2, hlen2, hrun2⟩
        rw [hbeq0] at hrun2
        refine ⟨ws1 ++ ws2, ?_, ?_⟩
        · simp only [List.length_append]
          nlinarith
        · rw [runWireSteps_append, hrun1]; dsimp only; rw [hrun2]

lemma p1Grow_loop_sound {n : ℕ} (hn1 : 1 ≤ n) (xs : List PauliSym) :
    ∀ (m : ℕ), m < n → ∀ (g : Fin m → PauliString n) (d : Fin m → PauliString n)
      (s : Fin m → Bool) (ws : List PauliWitSym),
      AcceptsFrom (.p1GrowStart (m == 0), xs, tableauPartialWire g d s m, []) ws →
      ∃ (gF dF : Fin n → PauliString n) (sF : Fin n → Bool) (ws' : List PauliWitSym),
        AcceptsFrom (.p1ChkRowStart false false false false, xs,
          tableauWire gF dF sF 0 0 (pauliStringZero n) (pauliStringZero n), []) ws' := by
  have _ := hn1
  intro m
  induction hrem : n - m generalizing m with
  | zero => intro hm; omega
  | succ k ih =>
      intro hm g d s ws hacc
      rcases p1Grow_pass_sound hm xs g d s ws hacc with ⟨gNew, dNew, sNew, ws1, hacc1⟩
      by_cases hdone : m + 1 = n
      · subst hdone
        simp only [beq_self_eq_true, ↓reduceIte, tableauPartialWire_eq_tableauWire] at hacc1
        exact ⟨_, _, _, ws1, hacc1⟩
      · have hlt' : m + 1 < n := by omega
        have hbeqF : ((m + 1) == n) = false := beq_eq_false_iff_ne.mpr hdone
        have hbeq0 : ((m + 1) == 0) = false := by simp
        rw [hbeqF] at hacc1
        simp only [Bool.false_eq_true, ↓reduceIte] at hacc1
        rw [← hbeq0] at hacc1
        exact ih (m + 1) (by omega) hlt' _ _ _ ws1 hacc1

/-! ## 5. Phase 1C (`n²`-Pair Symplectic Commutation & Destabilizer Check) -/

lemma detRun_p1ChkCellsRow {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : Fin n) (j : Fin n) (xs : List PauliSym)
    (antiGG antiGD sameAB : Bool) (rest nextRev : List PauliWireSym) :
    DetRun
      (.p1ChkCells (g a j) false antiGG antiGD sameAB, xs,
        qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n) j ++ rest, nextRev)
      (List.replicate n .step ++ [.endSeg])
      (.p1ChkRowStart
        (xor antiGG (pauliAntiComm (g a j) (g b j)))
        (xor antiGD (pauliAntiComm (g a j) (d b j)))
        (sameAB || (a.val == b.val))
        (b.val + 1 == n),
        xs, rest,
        (qubitRow g d s a.val (b.val + 1) (pauliStringZero n) (pauliStringZero n) j).reverse ++
          nextRev) := by
  have hcells :
      ∀ (cols : List (Fin n)) (idx : ℕ)
        (hidx : ∀ (t : ℕ) (ht : t < cols.length), (cols[t]'ht).val = idx + t)
        (hsum : idx + cols.length = n)
        (ggCur gdCur sabCur : Bool) (nr : List PauliWireSym),
        DetRun
          (.p1ChkCells (g a j) (if idx = 0 then false else (idx - 1 == b.val))
            ggCur gdCur sabCur,
            xs,
            (cols.map fun k =>
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val)) ++
              (.qEnd 0 0 false :: rest), nr)
          (List.replicate cols.length .step ++ [.endSeg])
          (.p1ChkRowStart
            (if b.val < idx then ggCur else xor ggCur (pauliAntiComm (g a j) (g b j)))
            (if b.val < idx then gdCur else xor gdCur (pauliAntiComm (g a j) (d b j)))
            (if b.val < idx then sabCur else (sabCur || (a.val == b.val)))
            (b.val + 1 == n),
            xs, rest,
            PauliWireSym.qEnd 0 0 false ::
              ((cols.map fun k =>
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val)
                  (k.val == b.val + 1)).reverse ++ nr)) := by
    intro cols
    induction cols with
    | nil =>
        intro idx _ hsum ggCur gdCur sabCur nr
        rw [List.length_nil, Nat.add_zero] at hsum
        subst idx
        have hbn : b.val < n := b.isLt
        have hn0 : ¬ (n = 0) := by omega
        have hprev : (if n = 0 then false else (n - 1 == b.val)) = (b.val + 1 == n) := by
          simp only [hn0, ↓reduceIte]
          by_cases h : n - 1 = b.val <;> simp [h] <;> omega
        simp only [hbn, ↓reduceIte, List.map_nil, List.nil_append, List.reverse_nil,
          List.length_nil, List.replicate_zero]
        rw [hprev]
        exact DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)
    | cons k rs ih =>
        intro idx hidx hsum ggCur gdCur sabCur nr
        have hk0 : k.val = idx := by
          have h0 := hidx 0 (by simp)
          simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
        have hrs_idx : ∀ (t : ℕ) (ht : t < rs.length), (rs[t]'ht).val = (idx + 1) + t := by
          intro t ht
          have := hidx (t + 1) (by simp [ht])
          simp only [List.getElem_cons_succ] at this; omega
        have hrs_sum : (idx + 1) + rs.length = n := by
          simp only [List.length_cons] at hsum; omega
        let prevB := if idx = 0 then false else (idx - 1 == b.val)
        have hprev_eq : prevB = (k.val == b.val + 1) := by
          dsimp [prevB]; rw [hk0]
          by_cases h0 : idx = 0
          · subst h0; simp
          · simp only [h0, ↓reduceIte]
            by_cases hb : idx - 1 = b.val <;> simp [hb] <;> omega
        have hcA_ok : ((k.val == a.val) && (g k j != g a j)) = false := by
          by_cases hka : k = a
          · subst hka; simp
          · have hval : (k.val == a.val) = false :=
              beq_eq_false_iff_ne.mpr (fun h => hka (Fin.ext h))
            simp [hval]
        let ggNext := if k.val == b.val then xor ggCur (pauliAntiComm (g a j) (g k j)) else ggCur
        let gdNext := if k.val == b.val then xor gdCur (pauliAntiComm (g a j) (d k j)) else gdCur
        let sabNext := sabCur || ((k.val == a.val) && (k.val == b.val))
        have s0 : DetStep
            (.p1ChkCells (g a j) prevB ggCur gdCur sabCur, xs,
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val) ::
                ((rs.map fun k' =>
                  PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == b.val)) ++
                  (.qEnd 0 0 false :: rest)), nr)
            .step
            (.p1ChkCells (g a j) (k.val == b.val) ggNext gdNext sabNext, xs,
              (rs.map fun k' =>
                PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == b.val)) ++
                (.qEnd 0 0 false :: rest),
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val + 1) :: nr) := by
          refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl
          dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
          rw [hcA_ok, hprev_eq]; rfl
        have hnextB : (if idx + 1 = 0 then false else ((idx + 1) - 1 == b.val)) = (k.val == b.val) := by
          simp [hk0]
        have ih_step := ih (idx + 1) hrs_idx hrs_sum ggNext gdNext sabNext
          (PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val + 1) :: nr)
        rw [hnextB] at ih_step
        have hgg_eq :
            (if b.val < idx + 1 then ggNext else xor ggNext (pauliAntiComm (g a j) (g b j))) =
              (if b.val < idx then ggCur else xor ggCur (pauliAntiComm (g a j) (g b j))) := by
          dsimp [ggNext]
          by_cases h1 : b.val < idx
          · have h2 : b.val < idx + 1 := by omega
            have h3 : (k.val == b.val) = false := by rw [hk0]; simp; omega
            simp [h1, h2, h3]
          · by_cases h2 : b.val = idx
            · have h3 : b.val < idx + 1 := by omega
              have hkb : k = b := Fin.ext (by omega)
              subst hkb; simp [h1, h3]
            · have h3 : ¬ (b.val < idx + 1) := by omega
              have h4 : (k.val == b.val) = false := by rw [hk0]; simp; omega
              simp [h1, h3, h4]
        have hgd_eq :
            (if b.val < idx + 1 then gdNext else xor gdNext (pauliAntiComm (g a j) (d b j))) =
              (if b.val < idx then gdCur else xor gdCur (pauliAntiComm (g a j) (d b j))) := by
          dsimp [gdNext]
          by_cases h1 : b.val < idx
          · have h2 : b.val < idx + 1 := by omega
            have h3 : (k.val == b.val) = false := by rw [hk0]; simp; omega
            simp [h1, h2, h3]
          · by_cases h2 : b.val = idx
            · have h3 : b.val < idx + 1 := by omega
              have hkb : k = b := Fin.ext (by omega)
              subst hkb; simp [h1, h3]
            · have h3 : ¬ (b.val < idx + 1) := by omega
              have h4 : (k.val == b.val) = false := by rw [hk0]; simp; omega
              simp [h1, h3, h4]
        have hsab_eq :
            (if b.val < idx + 1 then sabNext else (sabNext || (a.val == b.val))) =
              (if b.val < idx then sabCur else (sabCur || (a.val == b.val))) := by
          dsimp [sabNext]
          by_cases h1 : b.val < idx
          · have h2 : b.val < idx + 1 := by omega
            have h3 : (k.val == b.val) = false := by rw [hk0]; simp; omega
            simp [h1, h2, h3]
          · by_cases h2 : b.val = idx
            · have h3 : b.val < idx + 1 := by omega
              have h4 : (k.val == b.val) = true := by rw [hk0, h2]; simp
              have h5 : (k.val == a.val) = (a.val == b.val) := by
                rw [hk0, h2]
                by_cases hab : idx = a.val <;> simp [hab, eq_comm]
              simp [h1, h3, h4, h5]
            · have h3 : ¬ (b.val < idx + 1) := by omega
              have h4 : (k.val == b.val) = false := by rw [hk0]; simp; omega
              simp [h1, h3, h4]
        rw [hgg_eq, hgd_eq, hsab_eq] at ih_step
        simpa only [prevB, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
          List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using
          DetRun.cons s0 ih_step
  have hmain := hcells (List.finRange n) 0 (fun t ht => by simp) (by simp) antiGG antiGD sameAB nextRev
  simp only [↓reduceIte, Nat.not_lt_zero, List.length_finRange] at hmain ⊢
  simpa only [qubitRow, pauliStringZero, List.ofFn_eq_map, List.append_assoc,
    List.singleton_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] using hmain

lemma not_accepts_p1ChkCells_wrong_q {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : Fin n) (j : Fin n) (q : Fin 4) (hq : q ≠ g a j) (xs : List PauliSym)
    (antiGG antiGD sameAB : Bool) (rest nextRev : List PauliWireSym) (ws : List PauliWitSym) :
    ¬ AcceptsFrom
      (.p1ChkCells q false antiGG antiGD sameAB, xs,
        qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n) j ++ rest, nextRev) ws := by
  have hkill :
      ∀ (cols : List (Fin n)) (prevB ggCur gdCur sabCur : Bool)
        (nr : List PauliWireSym) (wsCur : List PauliWitSym),
        a ∈ cols →
        ¬ AcceptsFrom
          (.p1ChkCells q prevB ggCur gdCur sabCur, xs,
            (cols.map fun k =>
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val)) ++
              (.qEnd 0 0 false :: rest), nr) wsCur := by
    intro cols
    induction cols with
    | nil => intro _ _ _ _ _ _ hmem; cases hmem
    | cons k rs ih =>
        intro prevB ggCur gdCur sabCur nr wsCur hmem
        by_cases hka : k = a
        · subst hka
          intro hacc
          cases wsCur with
          | nil => simp [acceptsFrom_nil_iff] at hacc
          | cons w1 ws1 =>
              rcases (acceptsFrom_cons_iff _ w1 ws1).mp hacc with ⟨_, hst, _⟩
              have hne : (g k j != q) = true := bne_iff_ne.mpr hq.symm
              cases w1 with
              | step =>
                  simp only [List.map_cons, List.cons_append] at hst
                  dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev] at hst
                  rw [beq_self_eq_true, Bool.true_and, hne] at hst
                  cases hst
              | _ => cases hst
        · have hmem' : a ∈ rs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hka)
          have hval : (k.val == a.val) = false :=
            beq_eq_false_iff_ne.mpr (fun h => hka (Fin.ext h))
          have s0 : DetStep
              (.p1ChkCells q prevB ggCur gdCur sabCur, xs,
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val) ::
                  ((rs.map fun k' =>
                    PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == b.val)) ++
                    (.qEnd 0 0 false :: rest)), nr)
              .step
              (.p1ChkCells q (k.val == b.val)
                (if k.val == b.val then xor ggCur (pauliAntiComm q (g k j)) else ggCur)
                (if k.val == b.val then xor gdCur (pauliAntiComm q (d k j)) else gdCur)
                (sabCur || ((k.val == a.val) && (k.val == b.val))),
                xs,
                (rs.map fun k' =>
                  PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == b.val)) ++
                  (.qEnd 0 0 false :: rest),
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) prevB :: nr) := by
            refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
              cases w' <;> first | exact (hw rfl).elim | rfl
            dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
            rw [hval]; rfl
          intro hacc
          rcases ((DetRun.cons s0 (.nil _)).accepts_iff wsCur).mp
            (by simpa using hacc) with ⟨wsRem, _, haccRem⟩
          exact ih _ _ _ _ _ wsRem hmem' haccRem
  have hmem : a ∈ List.finRange n := List.mem_finRange a
  have h := hkill (List.finRange n) false antiGG antiGD sameAB nextRev ws hmem
  simpa only [qubitRow, pauliStringZero, List.ofFn_eq_map, List.append_assoc,
    List.singleton_append] using h

lemma detRun_p1ChkPair {n : ℕ} (hn1 : 1 ≤ n) (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a b : Fin n) (xs : List PauliSym) :
    ∃ ws, ws.length = n * (n + 2) ∧
      DetRun
        (.p1ChkRowStart false false false false, xs,
          tableauWire g d s a.val b.val (pauliStringZero n) (pauliStringZero n), [])
        ws
        (.p1ChkRowStart (!pauliCommutes (g a) (g b)) (!pauliCommutes (g a) (d b))
          (a.val == b.val) (b.val + 1 == n),
          xs, [],
          (tableauWire g d s a.val (b.val + 1) (pauliStringZero n) (pauliStringZero n)).reverse) := by
  have hrows :
      ∀ (rows : List (Fin n)) (gg gd sab exB : Bool) (nr : List PauliWireSym),
        (rows = [] → exB = (b.val + 1 == n)) →
        ∃ wsR, wsR.length = rows.length * (n + 2) ∧
          DetRun
            (.p1ChkRowStart gg gd sab exB, xs,
              rows.flatMap (qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n)),
              nr)
            wsR
            (.p1ChkRowStart
              (rows.foldl (fun acc j => xor acc (pauliAntiComm (g a j) (g b j))) gg)
              (rows.foldl (fun acc j => xor acc (pauliAntiComm (g a j) (d b j))) gd)
              (if rows.isEmpty then sab else (sab || (a.val == b.val)))
              (b.val + 1 == n),
              xs, [],
              (rows.flatMap (qubitRow g d s a.val (b.val + 1)
                (pauliStringZero n) (pauliStringZero n))).reverse ++ nr) := by
    intro rows
    induction rows with
    | nil =>
        intro gg gd sab exB nr hex
        rw [hex rfl]
        exact ⟨[], by simp, .nil _⟩
    | cons j rs ih =>
        intro gg gd sab exB nr _
        have s_q : DetStep
            (.p1ChkRowStart gg gd sab exB, xs,
              qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n) j ++
                rs.flatMap (qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n)),
              nr)
            (.pauli (g a j))
            (.p1ChkCells (g a j) false gg gd sab, xs,
              qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n) j ++
                rs.flatMap (qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n)),
              nr) := by
          refine ⟨(by intro h; cases h), rfl, fun w' cfg₂ ws' hw h2 => ?_⟩
          cases w' with
          | pauli q =>
              have hq : q ≠ g a j := fun h => hw (congrArg PauliWitSym.pauli h)
              injection h2 with hEq; subst hEq
              exact not_accepts_p1ChkCells_wrong_q g d s a b j q hq xs gg gd sab _ nr ws'
          | flip =>
              unfold qubitRow at h2
              cases h0 : (List.ofFn fun k : Fin n =>
                  PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == b.val)) <;>
                simp [stepWireEngine, pauliWireSpec, pauliOpKind, h0] at h2
          | _ => cases h2
        have hrow := detRun_p1ChkCellsRow g d s a b j xs gg gd sab
          (rs.flatMap (qubitRow g d s a.val b.val (pauliStringZero n) (pauliStringZero n))) nr
        rcases ih (xor gg (pauliAntiComm (g a j) (g b j)))
          (xor gd (pauliAntiComm (g a j) (d b j)))
          (sab || (a.val == b.val)) (b.val + 1 == n)
          ((qubitRow g d s a.val (b.val + 1) (pauliStringZero n) (pauliStringZero n) j).reverse ++ nr)
          (fun _ => rfl) with ⟨wsR, hlenR, hrunR⟩
        have hsab_rs :
            (if rs.isEmpty then (sab || (a.val == b.val))
             else ((sab || (a.val == b.val)) || (a.val == b.val))) =
            (sab || (a.val == b.val)) := by
          cases rs <;> simp
        rw [hsab_rs] at hrunR
        refine ⟨(.pauli (g a j) :: (List.replicate n .step ++ [.endSeg])) ++ wsR, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_replicate,
            List.length_nil, hlenR]
          ring
        · simpa only [List.flatMap_cons, List.foldl_cons, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.reverse_append, List.append_assoc, List.cons_append] using
            (DetRun.cons s_q hrow).trans hrunR
  have hne : ¬ (List.finRange n).isEmpty := by
    cases n with
    | zero => omega
    | succ _ => simp [List.finRange_succ]
  rcases hrows (List.finRange n) false false false false []
    (fun h => by simp [h] at hne) with ⟨wsR, hlenR, hrunR⟩
  have hemptyF : (List.finRange n).isEmpty = false := Bool.eq_false_iff.mpr hne
  rw [List.length_finRange] at hlenR
  rw [hemptyF, foldl_antiComm_finRange, foldl_antiComm_finRange] at hrunR
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or, List.append_nil] at hrunR
  exact ⟨wsR, hlenR, hrunR⟩

lemma not_accepts_p1ChkCells_empty (q : Fin 4) (prevB gg gd sab : Bool)
    (xs : List PauliSym) (nr : List PauliWireSym) (ws : List PauliWitSym) :
    ¬ AcceptsFrom (.p1ChkCells q prevB gg gd sab, xs, [], nr) ws := by
  cases ws with
  | nil => simp [acceptsFrom_nil_iff]
  | cons w1 ws1 =>
      rw [acceptsFrom_cons_iff]
      rintro ⟨_, hst, _⟩
      cases w1 <;> cases hst

lemma detRun_p1ShiftARow {n : ℕ} (hn1 : 1 ≤ n) (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a : Fin n) (j : Fin n) (xs : List PauliSym) (exitA : Bool)
    (rest nextRev : List PauliWireSym) :
    DetRun
      (.p1ShiftA true false exitA, xs,
        qubitRow g d s a.val n (pauliStringZero n) (pauliStringZero n) j ++ rest, nextRev)
      (List.replicate n .step ++ [.endSeg])
      (.p1ShiftA true false (a.val + 1 == n), xs, rest,
        (qubitRow g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n) j).reverse ++
          nextRev) := by
  have _ := hn1
  have hcells :
      ∀ (cols : List (Fin n)) (idx : ℕ)
        (hidx : ∀ (t : ℕ) (ht : t < cols.length), (cols[t]'ht).val = idx + t)
        (hsum : idx + cols.length = n) (nr : List PauliWireSym),
        DetRun
          (.p1ShiftA (idx == 0) (if idx = 0 then false else (idx - 1 == a.val)) exitA,
            xs,
            (cols.map fun k =>
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == n)) ++
              (.qEnd 0 0 false :: rest), nr)
          (List.replicate cols.length .step ++ [.endSeg])
          (.p1ShiftA true false (a.val + 1 == n), xs, rest,
            PauliWireSym.qEnd 0 0 false ::
              ((cols.map fun k =>
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1)
                  (k.val == 0)).reverse ++ nr)) := by
    intro cols
    induction cols with
    | nil =>
        intro idx _ hsum nr
        rw [List.length_nil, Nat.add_zero] at hsum
        subst idx
        have han : a.val < n := a.isLt
        have hn0 : ¬ (n = 0) := by omega
        have hprev : (if n = 0 then false else (n - 1 == a.val)) = (a.val + 1 == n) := by
          simp only [hn0, ↓reduceIte]
          by_cases h : n - 1 = a.val <;> simp [h] <;> omega
        simp only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil,
          List.replicate_zero]
        rw [hprev]
        exact DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)
    | cons k rs ih =>
        intro idx hidx hsum nr
        have hk0 : k.val = idx := by
          have h0 := hidx 0 (by simp)
          simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
        have hrs_idx : ∀ (t : ℕ) (ht : t < rs.length), (rs[t]'ht).val = (idx + 1) + t := by
          intro t ht
          have := hidx (t + 1) (by simp [ht])
          simp only [List.getElem_cons_succ] at this; omega
        have hrs_sum : (idx + 1) + rs.length = n := by
          simp only [List.length_cons] at hsum; omega
        let prevA := if idx = 0 then false else (idx - 1 == a.val)
        have hprev_eq : prevA = (k.val == a.val + 1) := by
          dsimp [prevA]; rw [hk0]
          by_cases h0 : idx = 0
          · subst h0; simp
          · simp only [h0, ↓reduceIte]
            by_cases ha : idx - 1 = a.val
            · simp [ha]; omega
            · simp [ha]; omega
        have hat0 : (idx == 0) = (k.val == 0) := by rw [hk0]
        have s0 : DetStep
            (.p1ShiftA (idx == 0) prevA exitA, xs,
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == n) ::
                ((rs.map fun k' =>
                  PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == n)) ++
                  (.qEnd 0 0 false :: rest)), nr)
            .step
            (.p1ShiftA false (k.val == a.val) exitA, xs,
              (rs.map fun k' =>
                PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == n)) ++
                (.qEnd 0 0 false :: rest),
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1) (k.val == 0) :: nr) := by
          refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl
          dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
          rw [hprev_eq, hat0]
        have ih_step := ih (idx + 1) hrs_idx hrs_sum
          (PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1) (k.val == 0) :: nr)
        have hnextA : (if idx + 1 = 0 then false else ((idx + 1) - 1 == a.val)) = (k.val == a.val) := by
          simp [hk0]
        have hatS : ((idx + 1) == 0) = false := by simp
        rw [hnextA, hatS] at ih_step
        simpa only [prevA, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
          List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using
          DetRun.cons s0 ih_step
  have hmain := hcells (List.finRange n) 0 (fun t ht => by simp) (by simp) nextRev
  simp only [beq_self_eq_true, ↓reduceIte, List.length_finRange] at hmain ⊢
  simpa only [qubitRow, pauliStringZero, List.ofFn_eq_map, List.append_assoc,
    List.singleton_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] using hmain

lemma detRun_p1ShiftA {n : ℕ} (hn1 : 1 ≤ n) (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a : Fin n) (xs : List PauliSym) :
    DetRun
      (.p1ShiftA true false false, xs,
        tableauWire g d s a.val n (pauliStringZero n) (pauliStringZero n), [])
      (List.replicate n (List.replicate n .step ++ [.endSeg])).flatten
      (.p1ShiftA true false (a.val + 1 == n), xs, [],
        (tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n)).reverse) := by
  have hrows :
      ∀ (rows : List (Fin n)) (exA : Bool) (nr : List PauliWireSym),
        (rows = [] → exA = (a.val + 1 == n)) →
        DetRun
          (.p1ShiftA true false exA, xs,
            rows.flatMap (qubitRow g d s a.val n (pauliStringZero n) (pauliStringZero n)), nr)
          (List.replicate rows.length (List.replicate n .step ++ [.endSeg])).flatten
          (.p1ShiftA true false (a.val + 1 == n), xs, [],
            (rows.flatMap (qubitRow g d s (a.val + 1) 0
              (pauliStringZero n) (pauliStringZero n))).reverse ++ nr) := by
    intro rows
    induction rows with
    | nil =>
        intro exA nr hex; rw [hex rfl]; exact .nil _
    | cons j rs ih =>
        intro exA nr _
        have h1 := detRun_p1ShiftARow hn1 g d s a j xs exA
          (rs.flatMap (qubitRow g d s a.val n (pauliStringZero n) (pauliStringZero n))) nr
        have h2 := ih (a.val + 1 == n)
          ((qubitRow g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n) j).reverse ++ nr)
          (fun _ => rfl)
        simpa only [List.flatMap_cons, List.length_cons, List.replicate_succ, List.flatten_cons,
          List.reverse_append, List.append_assoc] using h1.trans h2
  have hne : (List.finRange n) ≠ [] := by
    cases n with
    | zero => omega
    | succ _ => simp [List.finRange_succ]
  have h := hrows (List.finRange n) false [] (fun he => (hne he).elim)
  simpa only [tableauWire, List.length_finRange, List.append_nil] using h

lemma p1ChkRow_exact {n : ℕ} (hn1 : 1 ≤ n) (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a : Fin n) (xs : List PauliSym) :
    ∀ (b : ℕ), b < n →
      (∀ ws, AcceptsFrom
          (.p1ChkRowStart false false false false, xs,
            tableauWire g d s a.val b (pauliStringZero n) (pauliStringZero n), []) ws →
        (∀ b' : Fin n, b ≤ b'.val →
          pauliCommutes (g a) (g b') = true ∧ pauliCommutes (g a) (d b') = (a != b')) ∧
        ∃ ws', AcceptsFrom
          ((if a.val + 1 == n then .p1LoadDenom false else .p1ChkRowStart false false false false),
            xs, tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n), []) ws') ∧
      ((∀ b' : Fin n, b ≤ b'.val →
          pauliCommutes (g a) (g b') = true ∧ pauliCommutes (g a) (d b') = (a != b')) →
        ∃ ws, ws.length ≤ (n - b) * (n * (n + 2) + 1) + n * (n + 1) + 1 ∧
          DetRun
            (.p1ChkRowStart false false false false, xs,
              tableauWire g d s a.val b (pauliStringZero n) (pauliStringZero n), [])
            ws
            ((if a.val + 1 == n then .p1LoadDenom false else .p1ChkRowStart false false false false),
              xs, tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n), [])) := by
  intro b
  induction hrem : n - b generalizing b with
  | zero => intro hb; omega
  | succ k ih =>
      intro hb
      let bFin : Fin n := ⟨b, hb⟩
      have hb_val : bFin.val = b := rfl
      rcases detRun_p1ChkPair hn1 g d s a bFin xs with ⟨wsP, hlenP, hrunP⟩
      rw [hb_val] at hrunP
      have hcond_iff :
          ((!(!pauliCommutes (g a) (g bFin))) &&
            ((!pauliCommutes (g a) (d bFin)) == (a.val == b))) = true ↔
          (pauliCommutes (g a) (g bFin) = true ∧
            pauliCommutes (g a) (d bFin) = (a != bFin)) := by
        have hab_eq : (a.val == b) = !(a != bFin) := by
          by_cases h : a = bFin
          · simp [h]; exact hb_val
          · have hv : (a.val == b) = false :=
              beq_eq_false_iff_ne.mpr (fun hv => h (Fin.ext (by rw [hb_val]; exact hv)))
            have hne : (a != bFin) = true := bne_iff_ne.mpr h
            rw [hv, hne]; rfl
        rw [hab_eq]
        cases pauliCommutes (g a) (g bFin) <;> cases pauliCommutes (g a) (d bFin) <;>
          cases (a != bFin) <;> decide
      constructor
      · intro ws hacc
        rcases (hrunP.accepts_iff ws).mp hacc with ⟨ws1, _, hacc1⟩
        cases ws1 with
        | nil => simp [acceptsFrom_nil_iff] at hacc1
        | cons wf ws2 =>
            rcases (acceptsFrom_cons_iff _ wf ws2).mp hacc1 with ⟨cfgF, hf, hacc2⟩
            cases wf with
            | pauli q =>
                injection hf with hEq; subst hEq
                exact (not_accepts_p1ChkCells_empty q _ _ _ _ _ _ ws2 hacc2).elim
            | flip =>
                dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip] at hf
                by_cases hok :
                    ((!(!pauliCommutes (g a) (g bFin))) &&
                      ((!pauliCommutes (g a) (d bFin)) == (a.val == b))) = true
                · rw [hok] at hf
                  simp only [↓reduceIte, List.reverse_reverse] at hf
                  rcases hcond_iff.mp hok with ⟨hgg, hgd⟩
                  by_cases hlast : b + 1 = n
                  · have hexB : (b + 1 == n) = true := by simp [hlast]
                    rw [hexB] at hf
                    injection hf with hEq; subst hEq
                    rw [hlast] at hacc2
                    have hshift := detRun_p1ShiftA hn1 g d s a xs
                    have hflipA : DetStep
                        (.p1ShiftA true false (a.val + 1 == n), xs, [],
                          (tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n)).reverse)
                        .flip
                        ((if a.val + 1 == n then .p1LoadDenom false else .p1ChkRowStart false false false false),
                          xs, tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n), []) := by
                      refine detStep_of_unique (by cases (a.val + 1 == n) <;> intro h <;> cases h) ?_
                        fun w' hw => by cases w' <;> first | exact (hw rfl).elim | rfl
                      cases (a.val + 1 == n) <;>
                        simp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
                    rcases ((hshift.trans (DetRun.cons hflipA (.nil _))).accepts_iff ws2).mp hacc2 with
                      ⟨ws3, _, hacc3⟩
                    refine ⟨fun b' hb' => ?_, ws3, hacc3⟩
                    have hbb : b' = bFin := Fin.ext (by rw [hb_val]; omega)
                    subst hbb; exact ⟨hgg, hgd⟩
                  · have hexB : (b + 1 == n) = false := beq_eq_false_iff_ne.mpr hlast
                    rw [hexB] at hf
                    injection hf with hEq; subst hEq
                    have hlt' : b + 1 < n := by omega
                    rcases (ih (b + 1) (by omega) hlt').1 ws2 hacc2 with ⟨hrest, ws3, hacc3⟩
                    refine ⟨fun b' hb' => ?_, ws3, hacc3⟩
                    by_cases hbb : b'.val = b
                    · have hEqB : b' = bFin := Fin.ext hbb
                      subst hEqB; exact ⟨hgg, hgd⟩
                    · exact hrest b' (by omega)
                · have hokF : ((!(!pauliCommutes (g a) (g bFin))) &&
                    ((!pauliCommutes (g a) (d bFin)) == (a.val == b))) = false :=
                    Bool.eq_false_iff.mpr hok
                  rw [hokF] at hf; cases hf
            | _ => cases hf
      · intro hall
        have hok : ((!(!pauliCommutes (g a) (g bFin))) &&
            ((!pauliCommutes (g a) (d bFin)) == (a.val == b))) = true :=
          hcond_iff.mpr (hall bFin le_rfl)
        by_cases hlast : b + 1 = n
        · have hexB : (b + 1 == n) = true := by simp [hlast]
          have s_flipB : DetStep
              (.p1ChkRowStart (!pauliCommutes (g a) (g bFin)) (!pauliCommutes (g a) (d bFin))
                (a.val == b) (b + 1 == n),
                xs, [],
                (tableauWire g d s a.val (b + 1) (pauliStringZero n) (pauliStringZero n)).reverse)
              .flip
              (.p1ShiftA true false false, xs,
                tableauWire g d s a.val n (pauliStringZero n) (pauliStringZero n), []) := by
            refine ⟨(by intro h; cases h), ?_, fun w' cfg₂ ws' hw h2 => ?_⟩
            · dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
              rw [hok, hexB, hlast]; simp
            · cases w' with
              | flip => exact (hw rfl).elim
              | pauli q =>
                  injection h2 with hEq; subst hEq
                  exact not_accepts_p1ChkCells_empty q _ _ _ _ _ _ ws'
              | _ => cases h2
          have hshift := detRun_p1ShiftA hn1 g d s a xs
          have s_flipA : DetStep
              (.p1ShiftA true false (a.val + 1 == n), xs, [],
                (tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n)).reverse)
              .flip
              ((if a.val + 1 == n then .p1LoadDenom false else .p1ChkRowStart false false false false),
                xs, tableauWire g d s (a.val + 1) 0 (pauliStringZero n) (pauliStringZero n), []) := by
            refine detStep_of_unique (by cases (a.val + 1 == n) <;> intro h <;> cases h) ?_
              fun w' hw => by cases w' <;> first | exact (hw rfl).elim | rfl
            cases (a.val + 1 == n) <;>
              simp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
          have htot := ((hrunP.trans (DetRun.cons s_flipB (.nil _))).trans hshift).trans
            (DetRun.cons s_flipA (.nil _))
          refine ⟨_, ?_, htot⟩
          have hflen : (List.replicate n (List.replicate n PauliWitSym.step ++ [.endSeg])).flatten.length =
              n * (n + 1) := by
            simp [List.length_flatten, List.map_replicate, List.sum_replicate]
          simp only [List.length_append, List.length_cons, List.length_nil, hlenP, hflen]
          have hk0 : k = 0 := by omega
          subst hk0; nlinarith
        · have hexB : (b + 1 == n) = false := beq_eq_false_iff_ne.mpr hlast
          have s_flipB : DetStep
              (.p1ChkRowStart (!pauliCommutes (g a) (g bFin)) (!pauliCommutes (g a) (d bFin))
                (a.val == b) (b + 1 == n),
                xs, [],
                (tableauWire g d s a.val (b + 1) (pauliStringZero n) (pauliStringZero n)).reverse)
              .flip
              (.p1ChkRowStart false false false false, xs,
                tableauWire g d s a.val (b + 1) (pauliStringZero n) (pauliStringZero n), []) := by
            refine ⟨(by intro h; cases h), ?_, fun w' cfg₂ ws' hw h2 => ?_⟩
            · dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
              rw [hok, hexB]; simp
            · cases w' with
              | flip => exact (hw rfl).elim
              | pauli q =>
                  injection h2 with hEq; subst hEq
                  exact not_accepts_p1ChkCells_empty q _ _ _ _ _ _ ws'
              | _ => cases h2
          have hlt' : b + 1 < n := by omega
          rcases (ih (b + 1) (by omega) hlt').2 (fun b' hb' => hall b' (by omega)) with
            ⟨wsR, hlenR, hrunR⟩
          refine ⟨_, ?_, (hrunP.trans (DetRun.cons s_flipB (.nil _))).trans hrunR⟩
          simp only [List.length_append, List.length_cons, List.length_nil, hlenP]
          nlinarith

lemma p1ChkAll_exact {n : ℕ} (hn1 : 1 ≤ n) (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (xs : List PauliSym) :
    ∀ (a : ℕ), a < n →
      (∀ ws, AcceptsFrom
          (.p1ChkRowStart false false false false, xs,
            tableauWire g d s a 0 (pauliStringZero n) (pauliStringZero n), []) ws →
        (∀ a' b' : Fin n, a ≤ a'.val →
          pauliCommutes (g a') (g b') = true ∧ pauliCommutes (g a') (d b') = (a' != b')) ∧
        ∃ ws', AcceptsFrom
          (.p1LoadDenom false, xs,
            tableauWire g d s n 0 (pauliStringZero n) (pauliStringZero n), []) ws') ∧
      ((∀ a' b' : Fin n, a ≤ a'.val →
          pauliCommutes (g a') (g b') = true ∧ pauliCommutes (g a') (d b') = (a' != b')) →
        ∃ ws, ws.length ≤ (n - a) * (n * (n * (n + 2) + 1) + n * (n + 1) + 1) ∧
          DetRun
            (.p1ChkRowStart false false false false, xs,
              tableauWire g d s a 0 (pauliStringZero n) (pauliStringZero n), [])
            ws
            (.p1LoadDenom false, xs,
              tableauWire g d s n 0 (pauliStringZero n) (pauliStringZero n), [])) := by
  intro a
  induction hrem : n - a generalizing a with
  | zero => intro ha; omega
  | succ k ih =>
      intro ha
      let aFin : Fin n := ⟨a, ha⟩
      have ha_val : aFin.val = a := rfl
      have hrow := p1ChkRow_exact hn1 g d s aFin xs 0 hn1
      rw [ha_val] at hrow
      constructor
      · intro ws hacc
        rcases hrow.1 ws hacc with ⟨ha_ok, ws1, hacc1⟩
        by_cases hlast : a + 1 = n
        · have hexA : (a + 1 == n) = true := by simp [hlast]
          rw [hexA] at hacc1; simp only [↓reduceIte, hlast] at hacc1
          refine ⟨fun a' b' ha' => ?_, ws1, hacc1⟩
          have haEq : a' = aFin := Fin.ext (by rw [ha_val]; omega)
          subst haEq; exact ha_ok b' (Nat.zero_le _)
        · have hexA : (a + 1 == n) = false := beq_eq_false_iff_ne.mpr hlast
          rw [hexA] at hacc1; simp only [Bool.false_eq_true, ↓reduceIte] at hacc1
          have hlt' : a + 1 < n := by omega
          rcases (ih (a + 1) (by omega) hlt').1 ws1 hacc1 with ⟨hrest, ws2, hacc2⟩
          refine ⟨fun a' b' ha' => ?_, ws2, hacc2⟩
          by_cases haEq : a'.val = a
          · have hEqA : a' = aFin := Fin.ext haEq
            subst hEqA; exact ha_ok b' (Nat.zero_le _)
          · exact hrest a' b' (by omega)
      · intro hall
        rcases hrow.2 (fun b' _ => hall aFin b' le_rfl) with ⟨ws1, hlen1, hrun1⟩
        simp only [Nat.sub_zero] at hlen1
        by_cases hlast : a + 1 = n
        · have hexA : (a + 1 == n) = true := by simp [hlast]
          rw [hexA] at hrun1; simp only [↓reduceIte, hlast] at hrun1
          refine ⟨ws1, ?_, hrun1⟩
          have hk0 : k = 0 := by omega
          subst hk0; simp only [Nat.zero_add, Nat.one_mul]; exact hlen1
        · have hexA : (a + 1 == n) = false := beq_eq_false_iff_ne.mpr hlast
          rw [hexA] at hrun1; simp only [Bool.false_eq_true, ↓reduceIte] at hrun1
          have hlt' : a + 1 < n := by omega
          rcases (ih (a + 1) (by omega) hlt').2 (fun a' b' ha' => hall a' b' (by omega)) with
            ⟨ws2, hlen2, hrun2⟩
          refine ⟨ws1 ++ ws2, ?_, hrun1.trans hrun2⟩
          simp only [List.length_append]
          nlinarith

/-! ## 6. Phase 1D (Header Numbers `denom`, `p`, `q_num`, `q_den`) and Complete Phase 1 Theorems -/

def initNs (bsD : List Bool) : List (Bool × Bool × Bool × Bool) :=
  bsD.map fun b => (b, false, false, false)

lemma initNs_spec (bsD : List Bool) :
    nsDenom (initNs bsD) = decodeNatBits bsD ∧
    nsSp (initNs bsD) = 0 ∧
    nsSm (initNs bsD) = 0 ∧
    (initNs bsD).length = bsD.length := by
  have hzero : ∀ k : ℕ, decodeNatBits (List.replicate k false) = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, decodeNatBits, ih]
  refine ⟨?_, ?_, ?_, by simp [initNs]⟩
  · simp [initNs, nsDenom, List.map_map, Function.comp_def]
  · simp [initNs, nsSp, List.map_map, Function.comp_def, hzero]
  · simp [initNs, nsSm, List.map_map, Function.comp_def, hzero]

def mergeQd : List Bool → List Bool → List (Bool × Bool × Bool × Bool)
  | [], qns => qns.map fun qn => (qn, false, false, false)
  | qd :: qds, [] => (false, qd, false, false) :: mergeQd qds []
  | qd :: qds, qn :: qns => (qn, qd, false, false) :: mergeQd qds qns

lemma mergeQd_spec :
    ∀ (bsQD bsQN : List Bool),
      asQn (mergeQd bsQD bsQN) = decodeNatBits bsQN ∧
      asQd (mergeQd bsQD bsQN) = decodeNatBits bsQD ∧
      asAccL (mergeQd bsQD bsQN) = 0 ∧
      asAccR (mergeQd bsQD bsQN) = 0 ∧
      (mergeQd bsQD bsQN).length ≤ bsQD.length + bsQN.length
  | [], [] => by simp [mergeQd, asQn, asQd, asAccL, asAccR, decodeNatBits]
  | [], qn :: qns => by
      rcases mergeQd_spec [] qns with ⟨h1, h2, h3, h4, h5⟩
      simp only [mergeQd, asQn, asQd, asAccL, asAccR, List.map_cons, decodeNatBits,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h1 h2 h3 h4 h5 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  | qd :: qds, [] => by
      rcases mergeQd_spec qds [] with ⟨h1, h2, h3, h4, h5⟩
      simp only [mergeQd, asQn, asQd, asAccL, asAccR, List.map_cons, decodeNatBits,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at h1 h2 h3 h4 h5 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  | qd :: qds, qn :: qns => by
      rcases mergeQd_spec qds qns with ⟨h1, h2, h3, h4, h5⟩
      simp only [mergeQd, asQn, asQd, asAccL, asAccR, List.map_cons, decodeNatBits,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] at h1 h2 h3 h4 h5 ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma detRun_p1LoadDenom (rest : List PauliSym) (tab : List PauliWireSym) :
    ∀ (bsD : List Bool) (seenOne : Bool) (nr : List PauliWireSym),
      (seenOne || bsD.any (· == true)) = true →
      DetRun (.p1LoadDenom seenOne, bsD.map .bit ++ (.sep :: rest), tab, nr)
        (List.replicate bsD.length .step ++ [.xSep])
        (.p1CopyTail .afterH1, rest, tab, .sliceEnd :: ((nsWire (initNs bsD)).reverse ++ nr))
  | [], true, nr, _ =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | [], false, _, h => by simp at h
  | b :: rs, seenOne, nr, h => by
      have ih := detRun_p1LoadDenom rest tab rs (seenOne || b) (.numSlice b false false false :: nr)
        (by simpa [Bool.or_assoc] using h)
      have s0 : DetStep
          (.p1LoadDenom seenOne, PauliSym.bit b :: (rs.map .bit ++ (.sep :: rest)), tab, nr)
          .step
          (.p1LoadDenom (seenOne || b), rs.map .bit ++ (.sep :: rest), tab,
            .numSlice b false false false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | (cases seenOne <;> rfl)
      simpa only [initNs, nsWire, List.map_cons, List.length_cons, List.replicate_succ,
        List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.nil_append] using DetRun.cons s0 ih

lemma detRun_p1H2CopySlices (xs : List PauliSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (rest nr : List PauliWireSym),
      DetRun (.p1H2CopySlices, xs, nsWire ns ++ (.sliceEnd :: rest), nr)
        (List.replicate ns.length .step ++ [.endSeg])
        (.p1SkipPSign, xs, rest, .sliceEnd :: ((nsWire ns).reverse ++ nr))
  | [], rest, nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨d, sp, sm, c⟩ :: rs, rest, nr => by
      have ih := detRun_p1H2CopySlices xs rs rest (.numSlice d sp sm c :: nr)
      have s0 : DetStep
          (.p1H2CopySlices, xs, PauliWireSym.numSlice d sp sm c :: (nsWire rs ++ (.sliceEnd :: rest)), nr)
          .step
          (.p1H2CopySlices, xs, nsWire rs ++ (.sliceEnd :: rest), .numSlice d sp sm c :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [nsWire, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p1H3CopySlices (xs : List PauliSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (rest nr : List PauliWireSym),
      DetRun (.p1H3CopySlices, xs, nsWire ns ++ (.sliceEnd :: rest), nr)
        (List.replicate ns.length .step ++ [.endSeg])
        (.p1MergeQDen false false, xs, rest, .sliceEnd :: ((nsWire ns).reverse ++ nr))
  | [], rest, nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨d, sp, sm, c⟩ :: rs, rest, nr => by
      have ih := detRun_p1H3CopySlices xs rs rest (.numSlice d sp sm c :: nr)
      have s0 : DetStep
          (.p1H3CopySlices, xs, PauliWireSym.numSlice d sp sm c :: (nsWire rs ++ (.sliceEnd :: rest)), nr)
          .step
          (.p1H3CopySlices, xs, nsWire rs ++ (.sliceEnd :: rest), .numSlice d sp sm c :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [nsWire, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p1SkipPNum (rest : List PauliSym) (prev nr : List PauliWireSym) :
    ∀ bsPN : List Bool,
      DetRun (.p1SkipPNum, bsPN.map .bit ++ (.sep :: rest), prev, nr)
        (List.replicate bsPN.length .step ++ [.xSep])
        (.p1SkipPDen false, rest, prev, nr)
  | [] =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | b :: rs => by
      have ih := detRun_p1SkipPNum rest prev nr rs
      have s0 : DetStep (.p1SkipPNum, PauliSym.bit b :: (rs.map .bit ++ (.sep :: rest)), prev, nr)
          .step (.p1SkipPNum, rs.map .bit ++ (.sep :: rest), prev, nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [List.map_cons, List.length_cons, List.replicate_succ, List.cons_append] using
        DetRun.cons s0 ih

lemma detRun_p1SkipPDen (rest : List PauliSym) (prev nr : List PauliWireSym) :
    ∀ (bsPD : List Bool) (seenOne : Bool),
      (seenOne || bsPD.any (· == true)) = true →
      DetRun (.p1SkipPDen seenOne, bsPD.map .bit ++ (.sep :: rest), prev, nr)
        (List.replicate bsPD.length .step ++ [.xSep])
        (.p1LoadQNum, rest, prev, nr)
  | [], true, _ =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | [], false, h => by simp at h
  | b :: rs, seenOne, h => by
      have ih := detRun_p1SkipPDen rest prev nr rs (seenOne || b)
        (by simpa [Bool.or_assoc] using h)
      have s0 : DetStep
          (.p1SkipPDen seenOne, PauliSym.bit b :: (rs.map .bit ++ (.sep :: rest)), prev, nr)
          .step (.p1SkipPDen (seenOne || b), rs.map .bit ++ (.sep :: rest), prev, nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | (cases seenOne <;> rfl)
      simpa only [List.map_cons, List.length_cons, List.replicate_succ, List.cons_append] using
        DetRun.cons s0 ih

lemma detRun_p1SkipPSign (negP : Bool) (bsPN : List Bool) (rest : List PauliSym)
    (prev nr : List PauliWireSym) :
    DetRun (.p1SkipPSign, (if negP then [.neg] else []) ++ bsPN.map .bit ++ (.sep :: rest), prev, nr)
      [if negP then .negSign else .step]
      (.p1SkipPNum, bsPN.map .bit ++ (.sep :: rest), prev, nr) := by
  cases negP with
  | false =>
      refine DetRun.cons (detStep_of_unique (by intro h; cases h) rfl fun w' hw => ?_) (.nil _)
      cases bsPN <;> (cases w' <;> first | exact (hw rfl).elim | rfl)
  | true =>
      refine DetRun.cons ⟨(by intro h; cases h), rfl, fun w' cfg₂ ws' hw h2 => ?_⟩ (.nil _)
      cases w' with
      | negSign => exact (hw rfl).elim
      | step =>
          injection h2 with hEq; subst hEq
          intro hacc
          cases ws' with
          | nil => simp [acceptsFrom_nil_iff] at hacc
          | cons w2 ws2 =>
              rcases (acceptsFrom_cons_iff _ w2 ws2).mp hacc with ⟨_, hst, _⟩
              cases w2 <;> cases hst
      | _ => cases h2

lemma detRun_p1LoadQNum (rest : List PauliSym) (prev : List PauliWireSym) :
    ∀ (bsQN : List Bool) (nr : List PauliWireSym),
      DetRun (.p1LoadQNum, bsQN.map .bit ++ (.sep :: rest), prev, nr)
        (List.replicate bsQN.length .step ++ [.xSep])
        (.p1CopyTail .afterH2, rest, prev,
          .mulEnd :: ((asWire (bsQN.map fun b => (b, false, false, false))).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | b :: rs, nr => by
      have ih := detRun_p1LoadQNum rest prev rs (.accSlice b false false false :: nr)
      have s0 : DetStep
          (.p1LoadQNum, PauliSym.bit b :: (rs.map .bit ++ (.sep :: rest)), prev, nr)
          .step
          (.p1LoadQNum, rs.map .bit ++ (.sep :: rest), prev, .accSlice b false false false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [asWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p1DrainQDenPrev (rest : List PauliSym) (tab : List PauliWireSym) :
    ∀ (qns : List Bool) (seenOne lt : Bool) (nr : List PauliWireSym),
      seenOne = true →
      foldLt ((mergeQd [] qns).map fun t => t.2.1) ((mergeQd [] qns).map fun t => t.1) lt = true →
      DetRun
        (.p1DrainQDenPrev seenOne lt, rest,
          asWire (qns.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab), nr)
        (List.replicate qns.length .step ++ [.endSeg])
        (.p1CopyTail .toTermLoop, rest, tab,
          .mulEnd :: ((asWire (mergeQd [] qns)).reverse ++ nr))
  | [], true, lt, nr, _, hlt => by
      simp only [mergeQd, List.map_nil, foldLt] at hlt
      subst hlt
      refine DetRun.cons
        (detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
      rfl
  | [], false, _, _, hs, _ => by cases hs
  | qn :: rs, seenOne, lt, nr, hs, hlt => by
      simp only [mergeQd, List.map_cons, foldLt] at hlt
      have ih := detRun_p1DrainQDenPrev rest tab rs seenOne (stepLt false qn lt)
        (.accSlice qn false false false :: nr) hs hlt
      have s0 : DetStep
          (.p1DrainQDenPrev seenOne lt, rest,
            PauliWireSym.accSlice qn false false false ::
              (asWire (rs.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab)), nr)
          .step
          (.p1DrainQDenPrev seenOne (stepLt false qn lt), rest,
            asWire (rs.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab),
            .accSlice qn false false false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | (cases seenOne <;> cases lt <;> rfl)
      simpa only [mergeQd, asWire, List.map_cons, List.cons_append, List.length_cons,
        List.replicate_succ, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.nil_append] using DetRun.cons s0 ih

lemma detRun_p1DrainQDenX (rest : List PauliSym) (tab : List PauliWireSym) :
    ∀ (qds : List Bool) (seenOne lt : Bool) (nr : List PauliWireSym),
      (seenOne || qds.any (· == true)) = true →
      foldLt ((mergeQd qds []).map fun t => t.2.1) ((mergeQd qds []).map fun t => t.1) lt = true →
      DetRun
        (.p1DrainQDenX seenOne lt, qds.map .bit ++ (.sep :: rest), tab, nr)
        (List.replicate qds.length .step ++ [.xSep])
        (.p1CopyTail .toTermLoop, rest, tab,
          .mulEnd :: ((asWire (mergeQd qds [])).reverse ++ nr))
  | [], true, lt, nr, _, hlt => by
      simp only [mergeQd, List.map_nil, foldLt] at hlt
      subst hlt
      refine DetRun.cons
        (detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
      rfl
  | [], false, _, _, hs, _ => by simp at hs
  | qd :: rs, seenOne, lt, nr, hs, hlt => by
      simp only [mergeQd, List.map_cons, foldLt] at hlt
      have ih := detRun_p1DrainQDenX rest tab rs (seenOne || qd) (stepLt qd false lt)
        (.accSlice false qd false false :: nr) (by simpa [Bool.or_assoc] using hs) hlt
      have s0 : DetStep
          (.p1DrainQDenX seenOne lt, PauliSym.bit qd :: (rs.map .bit ++ (.sep :: rest)), tab, nr)
          .step
          (.p1DrainQDenX (seenOne || qd) (stepLt qd false lt), rs.map .bit ++ (.sep :: rest),
            tab, .accSlice false qd false false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | (cases seenOne <;> cases lt <;> rfl)
      simpa only [mergeQd, asWire, List.map_cons, List.length_cons, List.replicate_succ,
        List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.nil_append] using DetRun.cons s0 ih

lemma p1MergeQDen_exact (rest : List PauliSym) (tab : List PauliWireSym) :
    ∀ (qds qns : List Bool) (seenOne lt : Bool) (nr : List PauliWireSym),
      (seenOne || qds.any (· == true)) = true →
      foldLt ((mergeQd qds qns).map fun t => t.2.1) ((mergeQd qds qns).map fun t => t.1) lt = true →
      (∃ ws, ws.length ≤ qds.length + qns.length + 2 ∧
        runWireSteps pauliWireSpec
          (.p1MergeQDen seenOne lt, qds.map .bit ++ (.sep :: rest),
            asWire (qns.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab), nr) ws =
        some (.p1CopyTail .toTermLoop, rest, tab,
          .mulEnd :: ((asWire (mergeQd qds qns)).reverse ++ nr))) ∧
      (∀ ws, AcceptsFrom
          (.p1MergeQDen seenOne lt, qds.map .bit ++ (.sep :: rest),
            asWire (qns.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab), nr) ws →
        ∃ ws', AcceptsFrom
          (.p1CopyTail .toTermLoop, rest, tab,
            .mulEnd :: ((asWire (mergeQd qds qns)).reverse ++ nr)) ws')
  | [], [], true, true, nr, _, _ => by
      constructor
      · exact ⟨[.xSep, .endSeg], by simp, rfl⟩
      · intro ws hacc
        cases ws with
        | nil => simp [acceptsFrom_nil_iff] at hacc
        | cons w1 ws1 =>
            rcases (acceptsFrom_cons_iff _ w1 ws1).mp hacc with ⟨cfg1, h1, hacc1⟩
            cases w1 with
            | xSep =>
                injection h1 with hEq; subst hEq
                have hd := detRun_p1DrainQDenPrev rest tab [] true true nr rfl
                  (by simp [mergeQd, foldLt])
                rcases (hd.accepts_iff ws1).mp hacc1 with ⟨ws2, _, hacc2⟩
                exact ⟨ws2, hacc2⟩
            | endSeg =>
                injection h1 with hEq; subst hEq
                have hd := detRun_p1DrainQDenX rest tab [] true true nr rfl
                  (by simp [mergeQd, foldLt])
                rcases (hd.accepts_iff ws1).mp hacc1 with ⟨ws2, _, hacc2⟩
                exact ⟨ws2, hacc2⟩
            | _ => cases h1
  | [], [], false, _, _, hs, _ => by simp at hs
  | [], [], true, false, _, _, hlt => by simp [mergeQd, foldLt] at hlt
  | [], qn :: qns, seenOne, lt, nr, hs, hlt => by
      simp only [List.any_nil, Bool.or_false] at hs
      have s0 : DetStep
          (.p1MergeQDen seenOne lt, .sep :: rest,
            asWire ((qn :: qns).map fun b => (b, false, false, false)) ++ (.mulEnd :: tab), nr)
          .xSep
          (.p1DrainQDenPrev seenOne lt, rest,
            asWire ((qn :: qns).map fun b => (b, false, false, false)) ++ (.mulEnd :: tab), nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have hd := DetRun.cons s0 (detRun_p1DrainQDenPrev rest tab (qn :: qns) seenOne lt nr hs hlt)
      refine ⟨⟨_, ?_, hd.runWireSteps⟩, fun ws hacc => ?_⟩
      · simp
      · rcases (hd.accepts_iff ws).mp hacc with ⟨ws2, _, hacc2⟩
        exact ⟨ws2, hacc2⟩
  | qd :: qds, [], seenOne, lt, nr, hs, hlt => by
      have s0 : DetStep
          (.p1MergeQDen seenOne lt, (qd :: qds).map .bit ++ (.sep :: rest),
            .mulEnd :: tab, nr)
          .endSeg
          (.p1DrainQDenX seenOne lt, (qd :: qds).map .bit ++ (.sep :: rest), tab, nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have hd := DetRun.cons s0 (detRun_p1DrainQDenX rest tab (qd :: qds) seenOne lt nr hs hlt)
      refine ⟨⟨_, ?_, hd.runWireSteps⟩, fun ws hacc => ?_⟩
      · simp
      · rcases (hd.accepts_iff ws).mp hacc with ⟨ws2, _, hacc2⟩
        exact ⟨ws2, hacc2⟩
  | qd :: qds, qn :: qns, seenOne, lt, nr, hs, hlt => by
      simp only [mergeQd, List.map_cons, foldLt] at hlt
      have hs' : ((seenOne || qd) || qds.any (· == true)) = true := by
        simpa [Bool.or_assoc] using hs
      rcases p1MergeQDen_exact rest tab qds qns (seenOne || qd) (stepLt qd qn lt)
        (.accSlice qn qd false false :: nr) hs' hlt with ⟨⟨wsR, hlenR, hrunR⟩, hsoundR⟩
      have s0 : DetStep
          (.p1MergeQDen seenOne lt, PauliSym.bit qd :: (qds.map .bit ++ (.sep :: rest)),
            PauliWireSym.accSlice qn false false false ::
              (asWire (qns.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab)), nr)
          .step
          (.p1MergeQDen (seenOne || qd) (stepLt qd qn lt), qds.map .bit ++ (.sep :: rest),
            asWire (qns.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab),
            .accSlice qn qd false false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      constructor
      · refine ⟨.step :: wsR, by simp; omega, ?_⟩
        have hhead : ((qd :: qds).map PauliSym.bit ++ (.sep :: rest)) =
            PauliSym.bit qd :: (qds.map .bit ++ (.sep :: rest)) := rfl
        have hprev :
            asWire ((qn :: qns).map fun b => (b, false, false, false)) ++ (.mulEnd :: tab) =
              PauliWireSym.accSlice qn false false false ::
                (asWire (qns.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab)) := rfl
        rw [hhead, hprev]
        dsimp only [runWireSteps]
        rw [s0.2.1]
        simpa only [mergeQd, asWire, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append] using hrunR
      · intro ws hacc
        rcases ((DetRun.cons s0 (.nil _)).accepts_iff ws).mp
          (by simpa [asWire] using hacc) with ⟨ws1, _, hacc1⟩
        rcases hsoundR ws1 hacc1 with ⟨ws2, hacc2⟩
        refine ⟨ws2, ?_⟩
        simpa only [mergeQd, asWire, List.map_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append] using hacc2

/-- Complete Phase 1 Soundness: any accepting run on a valid `PauliSumInstance` header constructs
a verified stabilizer-destabilizer tableau `(g, sSign, d)` and enters `.p2TermChoice` on `P.r4`. -/
theorem phase1_sound {s : List PauliSym} {I : PauliSumInstance}
    (P : ParsedHeader s I) (ws : List PauliWitSym)
    (hacc : AcceptsFrom (.p1Unary true, s, [], []) ws) :
    ∃ (g d : Fin I.n → PauliString I.n) (sSign : Fin I.n → Bool) (ws2 : List PauliWitSym),
      PairwiseComm g ∧
      (∀ a b : Fin I.n, pauliCommutes (g a) (d b) = (a != b)) ∧
      AcceptsFrom
        (.p2TermChoice, P.r4,
          nsWire (initNs P.bsD) ++
            (.sliceEnd :: (asWire (mergeQd P.bsQD P.bsQN) ++
              (.mulEnd :: tableauWire g d sSign I.n 0
                (pauliStringZero I.n) (pauliStringZero I.n)))),
          []) ws2 := by
  rw [P.hs_eq] at hacc
  rcases ((detRun_p1Unary P.hn_ge _).accepts_iff ws).mp hacc with ⟨wsA, _, haccA⟩
  rcases p1Grow_loop_sound P.hn_ge _ 0 P.hn_ge Fin.elim0 Fin.elim0 Fin.elim0 wsA haccA with
    ⟨g, d, sSign, wsB, haccB⟩
  rcases (p1ChkAll_exact P.hn_ge g d sSign _ 0 P.hn_ge).1 wsB haccB with
    ⟨hall, wsC, haccC⟩
  let tab := tableauWire g d sSign I.n 0 (pauliStringZero I.n) (pauliStringZero I.n)
  have hd_any : (false || P.bsD.any (· == true)) = true := by
    rw [Bool.false_or]; exact (decodeNatBits_pos_iff_any_true P.bsD).mp P.hdenom_ge
  have hpd_any : (false || P.bsPD.any (· == true)) = true := by
    rw [Bool.false_or]; exact (decodeNatBits_pos_iff_any_true P.bsPD).mp P.hpd_ge
  have hqd_any : (false || P.bsQD.any (· == true)) = true := by
    rw [Bool.false_or]; exact (decodeNatBits_pos_iff_any_true P.bsQD).mp P.hqd_ge

  let r3b := P.bsQD.map .bit ++ (.sep :: P.r4)
  let r3 := P.bsQN.map .bit ++ (.sep :: r3b)
  let r2b := P.bsPD.map .bit ++ (.sep :: r3)
  let r2 := (if P.negP then [.neg] else []) ++ P.bsPN.map .bit ++ (.sep :: r2b)
  have hH1 := (detRun_p1LoadDenom r2 tab P.bsD false [] hd_any).trans
    (detRun_p1CopyTail .afterH1 r2 tab (.sliceEnd :: ((nsWire (initNs P.bsD)).reverse ++ [])))
  simp only [List.append_nil, List.reverse_cons, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at hH1
  rcases (hH1.accepts_iff wsC).mp haccC with ⟨wsD, _, haccD⟩
  have hcpH2 := detRun_p1H2CopySlices r2 (initNs P.bsD) tab []
  simp only [List.append_nil] at hcpH2
  have hH2 := (((hcpH2.trans (detRun_p1SkipPSign P.negP P.bsPN r2b tab _)).trans
    (detRun_p1SkipPNum r2b tab _ P.bsPN)).trans
    (detRun_p1SkipPDen r3 tab _ P.bsPD false hpd_any)).trans
    ((detRun_p1LoadQNum r3b tab P.bsQN _).trans (detRun_p1CopyTail .afterH2 r3b tab _))
  simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at hH2
  rcases (hH2.accepts_iff wsD).mp (by simpa [List.append_assoc] using haccD) with ⟨wsE, _, haccE⟩
  have hcpH3 := detRun_p1H3CopySlices r3b (initNs P.bsD)
    (asWire (P.bsQN.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab)) []
  simp only [List.append_nil] at hcpH3
  rcases (hcpH3.accepts_iff wsE).mp haccE with ⟨wsF, _, haccF⟩
  have hlt_qd :
      foldLt ((mergeQd P.bsQD P.bsQN).map fun t => t.2.1)
        ((mergeQd P.bsQD P.bsQN).map fun t => t.1) false = true := by
    rw [foldLt_false_iff _ _ (by simp)]
    rcases mergeQd_spec P.bsQD P.bsQN with ⟨hqn_m, hqd_m, _, _, _⟩
    change asQd (mergeQd P.bsQD P.bsQN) < asQn (mergeQd P.bsQD P.bsQN)
    rw [hqd_m, hqn_m]; exact P.hqd_lt_qn
  rcases (p1MergeQDen_exact P.r4 tab P.bsQD P.bsQN false false
    (.sliceEnd :: (nsWire (initNs P.bsD)).reverse) hqd_any hlt_qd).2 wsF haccF with ⟨wsG, haccG⟩
  have htail3 := detRun_p1CopyTail .toTermLoop P.r4 tab
    (.mulEnd :: ((asWire (mergeQd P.bsQD P.bsQN)).reverse ++
      (.sliceEnd :: (nsWire (initNs P.bsD)).reverse)))
  simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at htail3
  rcases (htail3.accepts_iff wsG).mp haccG with ⟨wsH, _, haccH⟩
  exact ⟨g, d, sSign, wsH, fun a b => (hall a b (Nat.zero_le _)).1,
    fun a b => (hall a b (Nat.zero_le _)).2, haccH⟩

/-- Complete Phase 1 Completeness and Witness Length Bound (`≤ 10 |s|⁴ + 30 |s|³ + 30 |s|² + 30 |s| + 30`). -/
theorem phase1_complete {s : List PauliSym} {I : PauliSumInstance}
    (P : ParsedHeader s I)
    (g d : Fin I.n → PauliString I.n) (sSign : Fin I.n → Bool)
    (hg : PairwiseComm g)
    (hgd : ∀ a b : Fin I.n, pauliCommutes (g a) (d b) = (a != b)) :
    ∃ ws1,
      ws1.length ≤ 10 * s.length ^ 4 + 30 * s.length ^ 3 + 30 * s.length ^ 2 + 30 * s.length + 30 ∧
      runWireSteps pauliWireSpec (.p1Unary true, s, [], []) ws1 =
      some (.p2TermChoice, P.r4,
        nsWire (initNs P.bsD) ++
          (.sliceEnd :: (asWire (mergeQd P.bsQD P.bsQN) ++
            (.mulEnd :: tableauWire g d sSign I.n 0
              (pauliStringZero I.n) (pauliStringZero I.n)))),
        []) := by
  have hlen_parts :
      I.n + P.bsD.length + P.bsPN.length + P.bsPD.length + P.bsQN.length + P.bsQD.length ≤
        s.length := by
    have := congrArg List.length P.hs_eq
    simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map] at this
    omega
  let r1 := P.bsD.map .bit ++ (.sep :: ((if P.negP then [.neg] else []) ++ P.bsPN.map .bit ++
    (.sep :: (P.bsPD.map .bit ++ (.sep :: (P.bsQN.map .bit ++
      (.sep :: (P.bsQD.map .bit ++ (.sep :: P.r4)))))))))
  have h1A := (detRun_p1Unary P.hn_ge r1).runWireSteps
  rcases p1Grow_loop_complete r1 g d sSign 0 (Nat.zero_le _) Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) P.hn_ge P.hn_ge with
    ⟨wsB, hlenB, hrunB⟩
  rcases (p1ChkAll_exact P.hn_ge g d sSign r1 0 P.hn_ge).2
    (fun a b _ => ⟨hg a b, hgd a b⟩) with ⟨wsC, hlenC, hrunC⟩
  let tab := tableauWire g d sSign I.n 0 (pauliStringZero I.n) (pauliStringZero I.n)
  have htab_len : tab.length = I.n * (I.n + 1) := tableauWire_length g d sSign _ _ _ _
  have hd_any : (false || P.bsD.any (· == true)) = true := by
    rw [Bool.false_or]; exact (decodeNatBits_pos_iff_any_true P.bsD).mp P.hdenom_ge
  have hpd_any : (false || P.bsPD.any (· == true)) = true := by
    rw [Bool.false_or]; exact (decodeNatBits_pos_iff_any_true P.bsPD).mp P.hpd_ge
  have hqd_any : (false || P.bsQD.any (· == true)) = true := by
    rw [Bool.false_or]; exact (decodeNatBits_pos_iff_any_true P.bsQD).mp P.hqd_ge
  let r3b := P.bsQD.map .bit ++ (.sep :: P.r4)
  let r3 := P.bsQN.map .bit ++ (.sep :: r3b)
  let r2b := P.bsPD.map .bit ++ (.sep :: r3)
  let r2 := (if P.negP then [.neg] else []) ++ P.bsPN.map .bit ++ (.sep :: r2b)
  have hH1 := (detRun_p1LoadDenom r2 tab P.bsD false [] hd_any).trans
    (detRun_p1CopyTail .afterH1 r2 tab (.sliceEnd :: ((nsWire (initNs P.bsD)).reverse ++ [])))
  simp only [List.append_nil, List.reverse_cons, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at hH1
  have hcpH2 := detRun_p1H2CopySlices r2 (initNs P.bsD) tab []
  simp only [List.append_nil] at hcpH2
  have hH2 := (((hcpH2.trans (detRun_p1SkipPSign P.negP P.bsPN r2b tab _)).trans
    (detRun_p1SkipPNum r2b tab _ P.bsPN)).trans
    (detRun_p1SkipPDen r3 tab _ P.bsPD false hpd_any)).trans
    ((detRun_p1LoadQNum r3b tab P.bsQN _).trans (detRun_p1CopyTail .afterH2 r3b tab _))
  simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at hH2
  have hcpH3 := detRun_p1H3CopySlices r3b (initNs P.bsD)
    (asWire (P.bsQN.map fun b => (b, false, false, false)) ++ (.mulEnd :: tab)) []
  simp only [List.append_nil] at hcpH3
  have hlt_qd :
      foldLt ((mergeQd P.bsQD P.bsQN).map fun t => t.2.1)
        ((mergeQd P.bsQD P.bsQN).map fun t => t.1) false = true := by
    rw [foldLt_false_iff _ _ (by simp)]
    rcases mergeQd_spec P.bsQD P.bsQN with ⟨hqn_m, hqd_m, _, _, _⟩
    change asQd (mergeQd P.bsQD P.bsQN) < asQn (mergeQd P.bsQD P.bsQN)
    rw [hqd_m, hqn_m]; exact P.hqd_lt_qn
  rcases (p1MergeQDen_exact P.r4 tab P.bsQD P.bsQN false false
    (.sliceEnd :: (nsWire (initNs P.bsD)).reverse) hqd_any hlt_qd).1 with ⟨wsM, hlenM, hrunM⟩
  have htail3 := detRun_p1CopyTail .toTermLoop P.r4 tab
    (.mulEnd :: ((asWire (mergeQd P.bsQD P.bsQN)).reverse ++
      (.sliceEnd :: (nsWire (initNs P.bsD)).reverse)))
  simp only [List.reverse_cons, List.reverse_append, List.reverse_reverse, List.append_assoc,
    List.singleton_append] at htail3
  have exRun : ∀ {c1 c2 : PauliCfg} {w : List PauliWitSym},
      DetRun c1 w c2 → ∃ w', w'.length = w.length ∧ runWireSteps pauliWireSpec c1 w' = some c2 :=
    fun h => ⟨_, rfl, h.runWireSteps⟩
  rcases exRun hrunC with ⟨wC, hwC_len, hC_run⟩
  rcases exRun hH1 with ⟨wH1, hwH1_len, hH1_run⟩
  rcases exRun hH2 with ⟨wH2, hwH2_len, hH2_run⟩
  rcases exRun hcpH3 with ⟨wcp3, hwcp3_len, hcp3_run⟩
  rcases exRun htail3 with ⟨wtail3, hwtail3_len, htail3_run⟩
  let w1A : List PauliWitSym := List.replicate I.n .step ++ [.xSep, .flip]
  refine ⟨w1A ++ (wsB ++ (wC ++ (wH1 ++ (wH2 ++ (wcp3 ++ (wsM ++ wtail3)))))), ?_, ?_⟩
  · simp only [Nat.sub_zero] at hlenB hlenC
    rw [← hwC_len] at hlenC
    have hns_len : (initNs P.bsD).length = P.bsD.length := (initNs_spec P.bsD).2.2.2
    simp only [w1A, List.length_append, hwH1_len, hwH2_len, hwcp3_len, hwtail3_len,
      List.length_replicate, List.length_cons, List.length_nil, htab_len, hns_len]
    have hn_le : I.n ≤ s.length := by omega
    have hn2 : I.n ^ 2 ≤ s.length ^ 2 := Nat.pow_le_pow_left hn_le 2
    have hn3 : I.n ^ 3 ≤ s.length ^ 3 := Nat.pow_le_pow_left hn_le 3
    have hn4 : I.n ^ 4 ≤ s.length ^ 4 := Nat.pow_le_pow_left hn_le 4
    nlinarith
  · have hs_init :
        (PauliCtrl.p1Unary true, s, ([] : List PauliWireSym), ([] : List PauliWireSym)) =
          (.p1Unary true, List.replicate I.n .tick ++ (.sep :: r1), [], []) := by
      rw [P.hs_eq]
    rw [hs_init]
    have h1A' : runWireSteps pauliWireSpec
        (.p1Unary true, List.replicate I.n .tick ++ (.sep :: r1), [], []) w1A =
        some (.p1GrowStart true, r1,
          tableauPartialWire (n := I.n) (m := 0) Fin.elim0 Fin.elim0 Fin.elim0 0, []) := h1A
    have h00 : (0 == 0) = true := rfl
    rw [h00] at hrunB
    rw [runWireSteps_append, h1A']; dsimp only
    rw [runWireSteps_append, hrunB]; dsimp only
    rw [runWireSteps_append, hC_run]
    dsimp only [r1, r2, r2b, r3, r3b, tab] at hH1_run hH2_run hcp3_run hrunM htail3_run ⊢
    simp only [List.append_assoc, List.cons_append] at hH1_run hH2_run hcp3_run hrunM htail3_run ⊢
    rw [runWireSteps_append, hH1_run]; dsimp only
    rw [runWireSteps_append, hH2_run]; dsimp only
    rw [runWireSteps_append, hcp3_run]; dsimp only
    rw [runWireSteps_append, hrunM]; dsimp only
    exact htail3_run

end TruthMines.Results.PauliOneNormAmplification
