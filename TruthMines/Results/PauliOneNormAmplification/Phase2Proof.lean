module

public import TruthMines.Results.PauliOneNormAmplification.Phase1Proof

/-!
# Phase 2 Term-by-Term Stabilizer Expectation Evaluation and `PromiseInNP` Assembly

Proves soundness, completeness, and polynomial witness-length bounds for Phase 2 of
`pauliWireSpec` (`.p2TermChoice` loop across all parsed `(c_t, P_t)` Hamiltonian terms, including
both the anticommuting zero-expectation certificate `.anti` and the commuting generator-product
phase accumulator `.comm` + LSB ripple-carry accumulator `.p2FoldC` + `.p2CheckRP`), chains Phase 1,
Phase 2, Phase 3, `exists_stabilizer_tableau_rounding`, and `wireStreamComputableInPolyTime` into
`highCompletenessPauliPromise_in_promiseNP_proof`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PauliOneNormAmplification

open Turing
open scoped BigOperators Matrix ComplexOrder
open TruthMines.Core.Complexity.CookLevin

/-! ## 1. Structured Term-List Decomposition of `decodePauliTerms` -/

/-- Exact parsed wire record of a single `(c, P)` term inside `r4`. -/
structure ParsedTerm (n : ℕ) where
  negC : Bool
  bsC : List Bool
  P : PauliString n

/-- Signed integer weight `c` represented by `pt : ParsedTerm n`. -/
def ParsedTerm.coeff {n : ℕ} (pt : ParsedTerm n) : ℤ :=
  if pt.negC then -(decodeNatBits pt.bsC : ℤ) else (decodeNatBits pt.bsC : ℤ)

/-- Semantic `(c, P)` pair of `pt : ParsedTerm n`. -/
def ParsedTerm.toTerm {n : ℕ} (pt : ParsedTerm n) : ℤ × PauliString n :=
  (pt.coeff, pt.P)

/-- Exact flat `PauliSym` token slice parsed into `pt : ParsedTerm n`. -/
def ParsedTerm.tokens {n : ℕ} (pt : ParsedTerm n) : List PauliSym :=
  .termSep :: ((if pt.negC then [.neg] else []) ++ pt.bsC.map .bit ++
    (.sep :: ((List.ofFn pt.P).map .pauli ++ [.sep])))

lemma parsedTerm_tokens_length_ge {n : ℕ} (pt : ParsedTerm n) :
    1 ≤ (pt.tokens).length ∧ pt.bsC.length ≤ (pt.tokens).length := by
  unfold ParsedTerm.tokens
  cases pt.negC <;> simp only [↓reduceIte, Bool.false_eq_true, List.nil_append, List.cons_append,
    List.length_cons, List.length_append, List.length_map] <;> omega

lemma decodePauliTerms_parsed {n : ℕ} :
    ∀ (fuel : ℕ) (r4 : List PauliSym) (ts : List (ℤ × PauliString n)),
      decodePauliTerms n fuel r4 = some ts →
      ∃ pts : List (ParsedTerm n),
        r4 = pts.flatMap ParsedTerm.tokens ∧
        pts.map ParsedTerm.toTerm = ts
  | _, [], ts, h => by
      simp only [decodePauliTerms, Option.some.injEq] at h
      subst h
      exact ⟨[], rfl, rfl⟩
  | 0, _ :: _, _, h => by
      simp [decodePauliTerms] at h
  | fuel + 1, hd :: rest, ts, h => by
      cases hd with
      | termSep =>
          simp only [decodePauliTerms] at h
          cases hc : decodeIntPauli rest with
          | none => rw [hc] at h; simp at h
          | some pc =>
              rcases pc with ⟨c, r1⟩
              rw [hc] at h; dsimp only at h
              rcases (decodeIntPauli_eq_some_iff rest c r1).mp hc with ⟨negC, bsC, hrest, hc_eq⟩
              cases hP : decodePauliString n r1 with
              | none => rw [hP] at h; simp at h
              | some pP =>
                  rcases pP with ⟨P, r2⟩
                  rw [hP] at h; dsimp only at h
                  have hr1 := (decodePauliString_eq_some_iff n r1 P r2).mp hP
                  cases hrec : decodePauliTerms n fuel r2 with
                  | none => rw [hrec] at h; simp at h
                  | some ts' =>
                      rw [hrec] at h; simp only [Option.some.injEq] at h
                      rcases decodePauliTerms_parsed fuel r2 ts' hrec with ⟨pts', hr2, hmap⟩
                      let pt : ParsedTerm n := ⟨negC, bsC, P⟩
                      refine ⟨pt :: pts', ?_, ?_⟩
                      · simp only [List.flatMap_cons, ParsedTerm.tokens, pt]
                        rw [hrest, hr1, hr2]
                        simp [List.append_assoc]
                      · simp only [List.map_cons, ParsedTerm.toTerm, ParsedTerm.coeff, pt]
                        rw [← hc_eq, hmap, h]
      | bit _ | pauli _ | tick | neg | sep =>
          simp [decodePauliTerms] at h

lemma parsedTerms_length_bounds {n : ℕ} :
    ∀ pts : List (ParsedTerm n),
      pts.length ≤ (pts.flatMap ParsedTerm.tokens).length ∧
      (∀ pt ∈ pts, pt.bsC.length ≤ (pts.flatMap ParsedTerm.tokens).length)
  | [] => ⟨by simp, fun _ h => by simp at h⟩
  | pt :: rs => by
      rcases parsedTerms_length_bounds rs with ⟨hlen_rs, hall_rs⟩
      rcases parsedTerm_tokens_length_ge pt with ⟨h1, hbs⟩
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      refine ⟨by omega, fun pt' hmem => ?_⟩
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · omega
      · have := hall_rs pt' hmem'; omega

/-! ## 2. Coefficient Loading (`p2LoadCSign`, `mergeC`) and Pauli String Loading (`p2LoadP`) -/

lemma detRun_p2LoadCSign (negC : Bool) (bsC : List Bool) (rest : List PauliSym)
    (prev nr : List PauliWireSym) :
    DetRun (.p2LoadCSign, (if negC then [.neg] else []) ++ bsC.map .bit ++ (.sep :: rest), prev, nr)
      [if negC then .negSign else .step]
      (.p2MergeC negC, bsC.map .bit ++ (.sep :: rest), prev, nr) := by
  cases negC with
  | false =>
      refine DetRun.cons (detStep_of_unique (by intro h; cases h) rfl fun w' hw => ?_) (.nil _)
      cases bsC <;> (cases w' <;> first | exact (hw rfl).elim | rfl)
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
              rcases (acceptsFrom_cons_iff _ w2 ws2).mp hacc with ⟨cfg₃, hst2, hacc2⟩
              cases w2 with
              | endSeg =>
                  cases prev with
                  | nil => cases hst2
                  | cons u prev' =>
                      cases u
                      all_goals
                        dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev] at hst2
                        try cases hst2
                      cases ws2 with
                      | nil => simp [acceptsFrom_nil_iff] at hacc2
                      | cons w3 ws3 =>
                          rcases (acceptsFrom_cons_iff _ w3 ws3).mp hacc2 with ⟨_, hst3, _⟩
                          cases w3 <;> cases hst3
              | _ => cases hst2
      | _ => cases h2

/-- Structural merge of LSB coefficient bits `cs` into the 4th channel of `ns` slices. -/
def mergeC : List (Bool × Bool × Bool × Bool) → List Bool → List (Bool × Bool × Bool × Bool)
  | [], cs => cs.map fun c => (false, false, false, c)
  | ⟨d, sp, sm, _⟩ :: ns, [] => (d, sp, sm, false) :: mergeC ns []
  | ⟨d, sp, sm, _⟩ :: ns, c :: cs => (d, sp, sm, c) :: mergeC ns cs

lemma mergeC_nil_c :
    ∀ cs : List Bool,
      nsDenom (mergeC [] cs) = 0 ∧
      nsSp (mergeC [] cs) = 0 ∧
      nsSm (mergeC [] cs) = 0 ∧
      nsC (mergeC [] cs) = decodeNatBits cs ∧
      (mergeC [] cs).length = cs.length
  | [] => by simp [mergeC, nsDenom, nsSp, nsSm, nsC, decodeNatBits]
  | c :: cs => by
      rcases mergeC_nil_c cs with ⟨hd, hsp, hsm, hc, hlen⟩
      simp only [mergeC, nsDenom, nsSp, nsSm, nsC, List.map_cons, decodeNatBits,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] at hd hsp hsm hc hlen ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma mergeC_spec :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (cs : List Bool),
      nsDenom (mergeC ns cs) = nsDenom ns ∧
      nsSp (mergeC ns cs) = nsSp ns ∧
      nsSm (mergeC ns cs) = nsSm ns ∧
      nsC (mergeC ns cs) = decodeNatBits cs ∧
      (mergeC ns cs).length = max ns.length cs.length
  | [], cs => by
      rcases mergeC_nil_c cs with ⟨hd, hsp, hsm, hc, hlen⟩
      exact ⟨by simpa [nsDenom, decodeNatBits] using hd,
        by simpa [nsSp, decodeNatBits] using hsp,
        by simpa [nsSm, decodeNatBits] using hsm,
        hc, by simpa using hlen⟩
  | ⟨d, sp, sm, _⟩ :: ns, [] => by
      rcases mergeC_spec ns [] with ⟨hd, hsp, hsm, hc, hlen⟩
      simp only [mergeC, nsDenom, nsSp, nsSm, nsC, List.map_cons, decodeNatBits,
        Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] at hd hsp hsm hc hlen ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  | ⟨d, sp, sm, _⟩ :: ns, c :: cs => by
      rcases mergeC_spec ns cs with ⟨hd, hsp, hsm, hc, hlen⟩
      simp only [mergeC, nsDenom, nsSp, nsSm, nsC, List.map_cons, decodeNatBits,
        List.length_cons] at hd hsp hsm hc hlen ⊢
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩

lemma detRun_p2DrainCPrev (signC : Bool) (rest : List PauliSym) (afterSlice : List PauliWireSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2DrainCPrev signC, rest, nsWire ns ++ (.sliceEnd :: afterSlice), nr)
        (List.replicate ns.length .step ++ [.endSeg])
        (.p2CopyAccToLoadP signC, rest, afterSlice,
          .sliceEnd :: ((nsWire (mergeC ns [])).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨d, sp, sm, oldC⟩ :: rs, nr => by
      have ih := detRun_p2DrainCPrev signC rest afterSlice rs (.numSlice d sp sm false :: nr)
      have s0 : DetStep
          (.p2DrainCPrev signC, rest,
            PauliWireSym.numSlice d sp sm oldC :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
          .step
          (.p2DrainCPrev signC, rest,
            nsWire rs ++ (.sliceEnd :: afterSlice), .numSlice d sp sm false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [mergeC, nsWire, List.map_cons, List.length_cons, List.replicate_succ,
        List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.nil_append] using DetRun.cons s0 ih

lemma detRun_p2DrainCX (signC : Bool) (rest : List PauliSym) (afterSlice : List PauliWireSym) :
    ∀ (cs : List Bool) (nr : List PauliWireSym),
      DetRun
        (.p2DrainCX signC, cs.map .bit ++ (.sep :: rest), afterSlice, nr)
        (List.replicate cs.length .step ++ [.xSep])
        (.p2CopyAccToLoadP signC, rest, afterSlice,
          .sliceEnd :: ((nsWire (mergeC [] cs)).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | c :: cs, nr => by
      have ih := detRun_p2DrainCX signC rest afterSlice cs (.numSlice false false false c :: nr)
      have s0 : DetStep
          (.p2DrainCX signC, PauliSym.bit c :: (cs.map .bit ++ (.sep :: rest)), afterSlice, nr)
          .step
          (.p2DrainCX signC, cs.map .bit ++ (.sep :: rest), afterSlice,
            .numSlice false false false c :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [mergeC, nsWire, List.map_cons, List.length_cons, List.replicate_succ,
        List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
        List.nil_append] using DetRun.cons s0 ih

lemma p2MergeC_exact (signC : Bool) (rest : List PauliSym) (afterSlice : List PauliWireSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (cs : List Bool) (nr : List PauliWireSym),
      (∃ ws, ws.length ≤ ns.length + cs.length + 2 ∧
        runWireSteps pauliWireSpec
          (.p2MergeC signC, cs.map .bit ++ (.sep :: rest),
            nsWire ns ++ (.sliceEnd :: afterSlice), nr) ws =
        some (.p2CopyAccToLoadP signC, rest, afterSlice,
          .sliceEnd :: ((nsWire (mergeC ns cs)).reverse ++ nr))) ∧
      (∀ ws, AcceptsFrom
          (.p2MergeC signC, cs.map .bit ++ (.sep :: rest),
            nsWire ns ++ (.sliceEnd :: afterSlice), nr) ws →
        ∃ ws', AcceptsFrom
          (.p2CopyAccToLoadP signC, rest, afterSlice,
            .sliceEnd :: ((nsWire (mergeC ns cs)).reverse ++ nr)) ws')
  | [], [], nr => by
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
                have hd := detRun_p2DrainCPrev signC rest afterSlice [] nr
                rcases (hd.accepts_iff ws1).mp hacc1 with ⟨ws2, _, hacc2⟩
                exact ⟨ws2, hacc2⟩
            | endSeg =>
                injection h1 with hEq; subst hEq
                have hd := detRun_p2DrainCX signC rest afterSlice [] nr
                rcases (hd.accepts_iff ws1).mp hacc1 with ⟨ws2, _, hacc2⟩
                exact ⟨ws2, hacc2⟩
            | _ => cases h1
  | [], c :: cs, nr => by
      have s0 : DetStep
          (.p2MergeC signC, (c :: cs).map .bit ++ (.sep :: rest), .sliceEnd :: afterSlice, nr)
          .endSeg
          (.p2DrainCX signC, (c :: cs).map .bit ++ (.sep :: rest), afterSlice, nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have hd := DetRun.cons s0 (detRun_p2DrainCX signC rest afterSlice (c :: cs) nr)
      refine ⟨⟨_, by simp, hd.runWireSteps⟩, fun ws hacc => ?_⟩
      rcases (hd.accepts_iff ws).mp hacc with ⟨ws2, _, hacc2⟩
      exact ⟨ws2, hacc2⟩
  | ⟨d, sp, sm, oldC⟩ :: rs, [], nr => by
      have s0 : DetStep
          (.p2MergeC signC, .sep :: rest,
            nsWire ((d, sp, sm, oldC) :: rs) ++ (.sliceEnd :: afterSlice), nr)
          .xSep
          (.p2DrainCPrev signC, rest,
            nsWire ((d, sp, sm, oldC) :: rs) ++ (.sliceEnd :: afterSlice), nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have hd := DetRun.cons s0
        (detRun_p2DrainCPrev signC rest afterSlice ((d, sp, sm, oldC) :: rs) nr)
      refine ⟨⟨_, by simp, hd.runWireSteps⟩, fun ws hacc => ?_⟩
      rcases (hd.accepts_iff ws).mp hacc with ⟨ws2, _, hacc2⟩
      exact ⟨ws2, hacc2⟩
  | ⟨d, sp, sm, oldC⟩ :: rs, c :: cs, nr => by
      have s0 : DetStep
          (.p2MergeC signC, PauliSym.bit c :: (cs.map .bit ++ (.sep :: rest)),
            PauliWireSym.numSlice d sp sm oldC :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
          .step
          (.p2MergeC signC, cs.map .bit ++ (.sep :: rest),
            nsWire rs ++ (.sliceEnd :: afterSlice), .numSlice d sp sm c :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      rcases p2MergeC_exact signC rest afterSlice rs cs (.numSlice d sp sm c :: nr) with
        ⟨⟨wsR, hlenR, hrunR⟩, hsoundR⟩
      constructor
      · refine ⟨.step :: wsR, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · have h1 : runWireSteps pauliWireSpec
              (.p2MergeC signC, PauliSym.bit c :: (cs.map .bit ++ (.sep :: rest)),
                PauliWireSym.numSlice d sp sm oldC :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
              (.step :: wsR) =
              some (.p2CopyAccToLoadP signC, rest, afterSlice,
                .sliceEnd :: ((nsWire (mergeC rs cs)).reverse ++ (.numSlice d sp sm c :: nr))) := by
            rw [show (.step :: wsR) = [.step] ++ wsR from rfl, runWireSteps_append]
            exact hrunR
          simpa only [mergeC, nsWire, List.map_cons, List.cons_append, List.reverse_cons,
            List.append_assoc, List.singleton_append, List.nil_append] using h1
      · intro ws hacc
        rcases ((DetRun.cons s0 (.nil _)).accepts_iff ws).mp
          (by simpa [nsWire, List.map_cons, List.cons_append] using hacc) with ⟨ws1, _, hacc1⟩
        rcases hsoundR ws1 hacc1 with ⟨ws2, hacc2⟩
        refine ⟨ws2, ?_⟩
        simpa [mergeC, nsWire, List.reverse_cons, List.append_assoc] using hacc2

lemma detRun_p2CopyAccToLoadP (signC : Bool) (xs : List PauliSym) (tab : List PauliWireSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2CopyAccToLoadP signC, xs, asWire as ++ (.mulEnd :: tab), nr)
        (List.replicate as.length .step ++ [.endSeg])
        (.p2LoadP signC true, xs, tab, .mulEnd :: ((asWire as).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨qn, qd, aL, aR⟩ :: rs, nr => by
      have ih := detRun_p2CopyAccToLoadP signC xs tab rs (.accSlice qn qd aL aR :: nr)
      have s0 : DetStep
          (.p2CopyAccToLoadP signC, xs,
            PauliWireSym.accSlice qn qd aL aR :: (asWire rs ++ (.mulEnd :: tab)), nr)
          .step
          (.p2CopyAccToLoadP signC, xs, asWire rs ++ (.mulEnd :: tab),
            .accSlice qn qd aL aR :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [asWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p2LoadPRow {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (cA : ℕ) (R_old P_old P_t : PauliString n) (j : Fin n)
    (restX : List PauliSym) (restPrev nr : List PauliWireSym) :
    DetRun
      (.p2LoadP signC true, .pauli (P_t j) :: restX,
        qubitRow g d s cA 0 R_old P_old j ++ restPrev, nr)
      (List.replicate n .step ++ [.endSeg])
      (.p2LoadP signC true, restX, restPrev,
        (qubitRow g d s 0 0 (pauliStringZero n) P_t j).reverse ++ nr) := by
  have hcells :
      ∀ (cols : List (Fin n)) (idx : ℕ)
        (hidx : ∀ (t : ℕ) (ht : t < cols.length), (cols[t]'ht).val = idx + t)
        (hsum : idx + cols.length = n) (nrC : List PauliWireSym),
        DetRun
          (.p2LoadP signC (idx == 0), .pauli (P_t j) :: restX,
            (cols.map fun k =>
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0)) ++
              (.qEnd (R_old j) (P_old j) false :: restPrev), nrC)
          (List.replicate cols.length .step ++ [.endSeg])
          (.p2LoadP signC true, restX, restPrev,
            PauliWireSym.qEnd 0 (P_t j) false ::
              ((cols.map fun k =>
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == 0)
                  (k.val == 0)).reverse ++ nrC)) := by
    intro cols
    induction cols with
    | nil =>
        intro idx _ hsum nrC
        rw [List.length_nil, Nat.add_zero] at hsum
        subst idx
        have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil,
          List.replicate_zero, hn0]
        exact DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)
    | cons k rs ih =>
        intro idx hidx hsum nrC
        have hk0 : k.val = idx := by
          have h0 := hidx 0 (by simp)
          simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
        have hrs_idx : ∀ (t : ℕ) (ht : t < rs.length), (rs[t]'ht).val = (idx + 1) + t := by
          intro t ht
          have := hidx (t + 1) (by simp [ht])
          simp only [List.getElem_cons_succ] at this; omega
        have hrs_sum : (idx + 1) + rs.length = n := by
          simp only [List.length_cons] at hsum; omega
        have hat0 : (idx == 0) = (k.val == 0) := by rw [hk0]
        have s0 : DetStep
            (.p2LoadP signC (idx == 0), .pauli (P_t j) :: restX,
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0) ::
                ((rs.map fun k' =>
                  PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == cA) (k'.val == 0)) ++
                  (.qEnd (R_old j) (P_old j) false :: restPrev)), nrC)
            .step
            (.p2LoadP signC false, .pauli (P_t j) :: restX,
              (rs.map fun k' =>
                PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == cA) (k'.val == 0)) ++
                (.qEnd (R_old j) (P_old j) false :: restPrev),
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == 0) (k.val == 0) :: nrC) := by
          refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
            cases (idx == 0) <;> cases w' <;> first | exact (hw rfl).elim | rfl
          dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
          rw [hat0]
        have ih_step := ih (idx + 1) hrs_idx hrs_sum
          (PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == 0) (k.val == 0) :: nrC)
        have hatS : ((idx + 1) == 0) = false := by simp
        rw [hatS] at ih_step
        simpa only [List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
          List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using
          DetRun.cons s0 ih_step
  have hmain := hcells (List.finRange n) 0 (fun t ht => by simp) (by simp) nr
  simp only [beq_self_eq_true, List.length_finRange] at hmain
  simpa only [qubitRow, pauliStringZero, List.ofFn_eq_map, List.append_assoc,
    List.singleton_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] using hmain

lemma detRun_p2LoadP {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (cA : ℕ) (R_old P_old P_t : PauliString n)
    (restX : List PauliSym) (prefixRev : List PauliWireSym) :
    DetRun
      (.p2LoadP signC true, (List.ofFn P_t).map .pauli ++ (.sep :: restX),
        tableauWire g d s cA 0 R_old P_old, prefixRev)
      ((List.replicate n (List.replicate n .step ++ [.endSeg])).flatten ++ [.xSep, .flip])
      (.p2ChooseMode signC, restX,
        prefixRev.reverse ++ tableauWire g d s 0 0 (pauliStringZero n) P_t, []) := by
  have hrows :
      ∀ (rows : List (Fin n)) (nr : List PauliWireSym),
        DetRun
          (.p2LoadP signC true, (rows.map fun j => PauliSym.pauli (P_t j)) ++ (.sep :: restX),
            rows.flatMap (qubitRow g d s cA 0 R_old P_old), nr)
          (List.replicate rows.length (List.replicate n .step ++ [.endSeg])).flatten
          (.p2LoadP signC true, .sep :: restX, [],
            (rows.flatMap (qubitRow g d s 0 0 (pauliStringZero n) P_t)).reverse ++ nr) := by
    intro rows
    induction rows with
    | nil => intro nr; exact .nil _
    | cons j rs ih =>
        intro nr
        have h1 := detRun_p2LoadPRow hn1 signC g d s cA R_old P_old P_t j
          ((rs.map fun j' => PauliSym.pauli (P_t j')) ++ (.sep :: restX))
          (rs.flatMap (qubitRow g d s cA 0 R_old P_old)) nr
        have h2 := ih ((qubitRow g d s 0 0 (pauliStringZero n) P_t j).reverse ++ nr)
        simpa only [List.map_cons, List.cons_append, List.flatMap_cons, List.length_cons,
          List.replicate_succ, List.flatten_cons, List.reverse_append, List.append_assoc]
          using h1.trans h2
  have hr := hrows (List.finRange n) prefixRev
  have hofFn : (List.ofFn P_t).map PauliSym.pauli =
      (List.finRange n).map fun j => PauliSym.pauli (P_t j) := by
    rw [List.ofFn_eq_map, List.map_map]; rfl
  rw [← hofFn, List.length_finRange] at hr
  change DetRun _ _
    (.p2LoadP signC true, .sep :: restX, [],
      (tableauWire g d s 0 0 (pauliStringZero n) P_t).reverse ++ prefixRev) at hr
  have sx : DetStep
      (.p2LoadP signC true, .sep :: restX, [],
        (tableauWire g d s 0 0 (pauliStringZero n) P_t).reverse ++ prefixRev)
      .xSep
      (.p2LoadPFlip signC, restX, [],
        (tableauWire g d s 0 0 (pauliStringZero n) P_t).reverse ++ prefixRev) :=
    detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
      cases w' <;> first | exact (hw rfl).elim | rfl
  have sf : DetStep
      (.p2LoadPFlip signC, restX, [],
        (tableauWire g d s 0 0 (pauliStringZero n) P_t).reverse ++ prefixRev)
      .flip
      (.p2ChooseMode signC, restX,
        prefixRev.reverse ++ tableauWire g d s 0 0 (pauliStringZero n) P_t, []) := by
    refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
      cases w' <;> first | exact (hw rfl).elim | rfl
    simp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip, List.reverse_append]
  exact hr.trans (DetRun.cons sx (DetRun.cons sf (.nil _)))

/-! ## 3. Anticommuting Zero-Expectation Branch (`.p2AntiStart` .. `.p2AntiTab`) -/

lemma detRun_p2AntiPrefixNs (signC cert pick : Bool) (xs : List PauliSym)
    (afterSlice : List PauliWireSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2AntiPrefix signC cert pick, xs, nsWire ns ++ (.sliceEnd :: afterSlice), nr)
        (List.replicate ns.length .step ++ [.step])
        (.p2AntiPrefix signC cert pick, xs, afterSlice,
          .sliceEnd :: ((nsWire ns).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨d, sp, sm, c⟩ :: rs, nr => by
      have ih := detRun_p2AntiPrefixNs signC cert pick xs afterSlice rs
        (.numSlice d sp sm c :: nr)
      have s0 : DetStep
          (.p2AntiPrefix signC cert pick, xs,
            PauliWireSym.numSlice d sp sm c :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
          .step
          (.p2AntiPrefix signC cert pick, xs, nsWire rs ++ (.sliceEnd :: afterSlice),
            .numSlice d sp sm c :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [nsWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p2AntiPrefixAs (signC cert pick : Bool) (xs : List PauliSym)
    (tab : List PauliWireSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2AntiPrefix signC cert pick, xs, asWire as ++ (.mulEnd :: tab), nr)
        (List.replicate as.length .step ++ [.endSeg])
        (.p2AntiTab signC cert pick 0 false false false, xs, tab,
          .mulEnd :: ((asWire as).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨qn, qd, aL, aR⟩ :: rs, nr => by
      have ih := detRun_p2AntiPrefixAs signC cert pick xs tab rs (.accSlice qn qd aL aR :: nr)
      have s0 : DetStep
          (.p2AntiPrefix signC cert pick, xs,
            PauliWireSym.accSlice qn qd aL aR :: (asWire rs ++ (.mulEnd :: tab)), nr)
          .step
          (.p2AntiPrefix signC cert pick, xs, asWire rs ++ (.mulEnd :: tab),
            .accSlice qn qd aL aR :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [asWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p2AntiPrefix (signC cert pick : Bool) (xs : List PauliSym)
    (ns : List (Bool × Bool × Bool × Bool))
    (as : List (Bool × Bool × Bool × Bool))
    (tab : List PauliWireSym) :
    DetRun
      (.p2AntiPrefix signC cert pick, xs,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab))), [])
      ((List.replicate ns.length .step ++ [.step]) ++
        (List.replicate as.length .step ++ [.endSeg]))
      (.p2AntiTab signC cert pick 0 false false false, xs, tab,
        .mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns).reverse))) := by
  have h1 := detRun_p2AntiPrefixNs signC cert pick xs (asWire as ++ (.mulEnd :: tab)) ns []
  simp only [List.append_nil] at h1
  exact h1.trans (detRun_p2AntiPrefixAs signC cert pick xs tab as
    (.sliceEnd :: (nsWire ns).reverse))

lemma detRun_p2AntiTabRow {n : ℕ} (_hn1 : 1 ≤ n) (signC cert pick : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a j : Fin n) (P_t : PauliString n)
    (xs : List PauliSym) (antiPG exitA : Bool)
    (rest nr : List PauliWireSym) :
    DetRun
      (.p2AntiTab signC cert pick 0 antiPG false exitA, xs,
        qubitRow g d s a.val 0 (pauliStringZero n) P_t j ++ rest, nr)
      (List.replicate n .step ++ [.endSeg])
      (.p2AntiTab signC cert pick 0 (xor antiPG (pauliAntiComm (P_t j) (g a j)))
        false (a.val + 1 == n), xs, rest,
        (qubitRow g d s (a.val + 1) 0 (pauliStringZero n) P_t j).reverse ++ nr) := by
  have hcells :
      ∀ (cols : List (Fin n)) (idx : ℕ)
        (hidx : ∀ (t : ℕ) (ht : t < cols.length), (cols[t]'ht).val = idx + t)
        (hsum : idx + cols.length = n) (nrC : List PauliWireSym),
        DetRun
          (.p2AntiTab signC cert pick (if a.val < idx then g a j else 0) antiPG
            (if idx = 0 then false else (idx - 1 == a.val)) exitA, xs,
            (cols.map fun k =>
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == 0)) ++
              (.qEnd 0 (P_t j) false :: rest), nrC)
          (List.replicate cols.length .step ++ [.endSeg])
          (.p2AntiTab signC cert pick 0 (xor antiPG (pauliAntiComm (P_t j) (g a j)))
            false (a.val + 1 == n), xs, rest,
            PauliWireSym.qEnd 0 (P_t j) false ::
              ((cols.map fun k =>
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1)
                  (k.val == 0)).reverse ++ nrC)) := by
    intro cols
    induction cols with
    | nil =>
        intro idx _ hsum nrC
        rw [List.length_nil, Nat.add_zero] at hsum
        subst idx
        have han : a.val < n := a.isLt
        have hn0 : ¬ (n = 0) := by omega
        have hprev : (if n = 0 then false else (n - 1 == a.val)) = (a.val + 1 == n) := by
          simp only [hn0, ↓reduceIte]
          by_cases h : n - 1 = a.val <;> simp [h] <;> omega
        simp only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil,
          List.replicate_zero, han, ↓reduceIte, hprev]
        exact DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)
    | cons k rs ih =>
        intro idx hidx hsum nrC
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
            by_cases ha : idx - 1 = a.val <;> simp [ha] <;> omega
        have hcurG :
            (if (k.val == a.val) then g k j else (if a.val < idx then g a j else 0)) =
              (if a.val < idx + 1 then g a j else 0) := by
          by_cases hka : k.val = a.val
          · have hkeq : k = a := Fin.ext hka
            subst hkeq
            have hlt : k.val < idx + 1 := by omega
            simp [hlt]
          · have hne : (k.val == a.val) = false := beq_eq_false_iff_ne.mpr hka
            have hiff : (a.val < idx + 1) ↔ (a.val < idx) := by omega
            simp [hne, hiff]
        have s0 : DetStep
            (.p2AntiTab signC cert pick (if a.val < idx then g a j else 0) antiPG prevA exitA, xs,
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == 0) ::
                ((rs.map fun k' =>
                  PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == 0)) ++
                  (.qEnd 0 (P_t j) false :: rest)), nrC)
            .step
            (.p2AntiTab signC cert pick (if a.val < idx + 1 then g a j else 0) antiPG
              (k.val == a.val) exitA, xs,
              (rs.map fun k' =>
                PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == 0)) ++
                (.qEnd 0 (P_t j) false :: rest),
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1) (k.val == 0) :: nrC) := by
          refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl
          dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
          rw [hcurG, hprev_eq]
        have ih_step := ih (idx + 1) hrs_idx hrs_sum
          (PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1) (k.val == 0) :: nrC)
        have hnextA : (if idx + 1 = 0 then false else ((idx + 1) - 1 == a.val)) = (k.val == a.val) := by
          simp [hk0]
        rw [hnextA] at ih_step
        simpa only [prevA, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
          List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using
          DetRun.cons s0 ih_step
  have hmain := hcells (List.finRange n) 0 (fun t ht => by simp) (by simp) nr
  have hnotlt : ¬ (a.val < 0) := by omega
  simp only [hnotlt, ↓reduceIte, List.length_finRange] at hmain
  simpa only [qubitRow, pauliStringZero, List.ofFn_eq_map, List.append_assoc,
    List.singleton_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] using hmain

lemma detRun_p2AntiTab {n : ℕ} (hn1 : 1 ≤ n) (signC cert pick : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a : Fin n) (P_t : PauliString n) (xs : List PauliSym) (prefixRev : List PauliWireSym) :
    DetRun
      (.p2AntiTab signC cert pick 0 false false false, xs,
        tableauWire g d s a.val 0 (pauliStringZero n) P_t, prefixRev)
      (List.replicate n (List.replicate n .step ++ [.endSeg])).flatten
      (.p2AntiTab signC cert pick 0 (!pauliCommutes P_t (g a)) false (a.val + 1 == n), xs, [],
        (tableauWire g d s (a.val + 1) 0 (pauliStringZero n) P_t).reverse ++ prefixRev) := by
  have hrows :
      ∀ (rows : List (Fin n)) (antiPG exA : Bool) (nr : List PauliWireSym),
        (rows = [] → exA = (a.val + 1 == n)) →
        DetRun
          (.p2AntiTab signC cert pick 0 antiPG false exA, xs,
            rows.flatMap (qubitRow g d s a.val 0 (pauliStringZero n) P_t), nr)
          (List.replicate rows.length (List.replicate n .step ++ [.endSeg])).flatten
          (.p2AntiTab signC cert pick 0
            (rows.foldl (fun b j => xor b (pauliAntiComm (P_t j) (g a j))) antiPG)
            false (a.val + 1 == n), xs, [],
            (rows.flatMap (qubitRow g d s (a.val + 1) 0 (pauliStringZero n) P_t)).reverse ++ nr) := by
    intro rows
    induction rows with
    | nil =>
        intro antiPG exA nr hex; rw [hex rfl]; exact .nil _
    | cons j rs ih =>
        intro antiPG exA nr _
        have h1 := detRun_p2AntiTabRow hn1 signC cert pick g d s a j P_t xs antiPG exA
          (rs.flatMap (qubitRow g d s a.val 0 (pauliStringZero n) P_t)) nr
        have h2 := ih (xor antiPG (pauliAntiComm (P_t j) (g a j))) (a.val + 1 == n)
          ((qubitRow g d s (a.val + 1) 0 (pauliStringZero n) P_t j).reverse ++ nr) (fun _ => rfl)
        simpa only [List.flatMap_cons, List.foldl_cons, List.length_cons, List.replicate_succ,
          List.flatten_cons, List.reverse_append, List.append_assoc] using h1.trans h2
  have hne : (List.finRange n) ≠ [] := by
    cases n with
    | zero => omega
    | succ _ => simp [List.finRange_succ]
  have h := hrows (List.finRange n) false false prefixRev (fun he => (hne he).elim)
  rw [foldl_antiComm_finRange P_t (g a)] at h
  simpa only [tableauWire, List.length_finRange] using h

lemma flatten_replicate_row_length_aux (c : ℕ) :
    ∀ m : ℕ,
      ((List.replicate m (List.replicate c PauliWitSym.step ++ [.endSeg])).flatten).length =
        m * (c + 1)
  | 0 => by simp
  | m + 1 => by
      rw [List.replicate_succ, List.flatten_cons, List.length_append,
        flatten_replicate_row_length_aux c m, List.length_append, List.length_replicate,
        List.length_singleton]
      ring

lemma flatten_replicate_row_length (n : ℕ) :
    ((List.replicate n (List.replicate n PauliWitSym.step ++ [.endSeg])).flatten).length =
      n * (n + 1) :=
  flatten_replicate_row_length_aux n n

lemma p2AntiLoop_sound {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool) (P_t : PauliString n)
    (xs : List PauliSym)
    (ns1 as : List (Bool × Bool × Bool × Bool)) :
    ∀ (rem a : ℕ), 1 ≤ rem → rem + a = n →
      ∀ (cert : Bool) (ws : List PauliWitSym),
        AcceptsFrom
          (.p2AntiStart signC cert, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s a 0 (pauliStringZero n) P_t))), []) ws →
        (cert = true ∨ ∃ b : Fin n, a ≤ b.val ∧ pauliCommutes P_t (g b) = false) ∧
        ∃ ws', AcceptsFrom
          (.p2TermChoice, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s n 0 (pauliStringZero n) P_t))), []) ws'
  | 0, _, hrem, _, _, _, _ => by omega
  | rem + 1, a, _, hsum, cert, ws, hacc => by
      have ha : a < n := by omega
      let aFin : Fin n := ⟨a, ha⟩
      have ha_val : aFin.val = a := rfl
      cases ws with
      | nil => simp [acceptsFrom_nil_iff] at hacc
      | cons w0 ws0 =>
          rcases (acceptsFrom_cons_iff _ w0 ws0).mp hacc with ⟨cfg0, hst0, hacc0⟩
          cases w0 with
          | bit pick =>
              injection hst0 with hEq; subst hEq
              have hrun := (detRun_p2AntiPrefix signC cert pick xs ns1 as
                (tableauWire g d s aFin.val 0 (pauliStringZero n) P_t)).trans
                (detRun_p2AntiTab hn1 signC cert pick g d s aFin P_t xs _)
              rw [ha_val] at hrun
              rcases (hrun.accepts_iff ws0).mp hacc0 with ⟨ws1, _, hacc1⟩
              cases ws1 with
              | nil => simp [acceptsFrom_nil_iff] at hacc1
              | cons wf wsf =>
                  rcases (acceptsFrom_cons_iff _ wf wsf).mp hacc1 with ⟨cfgF, hstF, haccF⟩
                  cases wf with
                  | flip =>
                      dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip] at hstF
                      rw [Bool.not_not] at hstF
                      by_cases hbad : (pick && pauliCommutes P_t (g aFin)) = true
                      · rw [hbad] at hstF; simp at hstF
                      · have hbadF : (pick && pauliCommutes P_t (g aFin)) = false :=
                          Bool.eq_false_iff.mpr hbad
                        rw [hbadF] at hstF; simp only [Bool.false_eq_true, ↓reduceIte] at hstF
                        have hpick_anti : pick = true → pauliCommutes P_t (g aFin) = false := by
                          intro hp; subst hp; simpa using hbadF
                        have hrev_wire :
                            ((tableauWire g d s (a + 1) 0 (pauliStringZero n) P_t).reverse ++
                              (.mulEnd :: ((asWire as).reverse ++
                                (.sliceEnd :: (nsWire ns1).reverse)))).reverse =
                            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                              (.mulEnd :: tableauWire g d s (a + 1) 0 (pauliStringZero n) P_t))) := by
                          simp [List.reverse_append, List.reverse_cons, List.append_assoc]
                        by_cases hex : a + 1 = n
                        · have hexB : (a + 1 == n) = true := beq_iff_eq.mpr hex
                          rw [hexB] at hstF; simp only [↓reduceIte] at hstF
                          cases hcert' : (cert || pick) with
                          | false => rw [hcert'] at hstF; simp at hstF
                          | true =>
                              rw [hcert'] at hstF
                              injection hstF with hcfg
                              rw [← hcfg, hrev_wire, hex] at haccF
                              refine ⟨?_, wsf, haccF⟩
                              rcases Bool.or_eq_true_iff.mp hcert' with hc | hp
                              · exact Or.inl hc
                              · exact Or.inr ⟨aFin, le_rfl, hpick_anti hp⟩
                        · have hexB : (a + 1 == n) = false := beq_eq_false_iff_ne.mpr hex
                          rw [hexB] at hstF; simp only [Bool.false_eq_true, ↓reduceIte] at hstF
                          injection hstF with hcfg
                          rw [← hcfg, hrev_wire] at haccF
                          have hrem' : rem + (a + 1) = n := by omega
                          cases rem with
                          | zero => omega
                          | succ rem' =>
                              rcases p2AntiLoop_sound hn1 signC g d s P_t xs ns1 as
                                (rem' + 1) (a + 1) (by omega) hrem' (cert || pick) wsf haccF with
                                ⟨hcert_rec, wsEnd, haccEnd⟩
                              refine ⟨?_, wsEnd, haccEnd⟩
                              rcases hcert_rec with hcp | ⟨b, hb_ge, hb_anti⟩
                              · rcases Bool.or_eq_true_iff.mp hcp with hc | hp
                                · exact Or.inl hc
                                · exact Or.inr ⟨aFin, le_rfl, hpick_anti hp⟩
                              · exact Or.inr ⟨b, by omega, hb_anti⟩
                  | _ => cases hstF
          | _ => cases hst0

lemma p2AntiLoop_complete {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool) (P_t : PauliString n)
    (xs : List PauliSym)
    (ns1 as : List (Bool × Bool × Bool × Bool))
    (a₀ : Fin n) (hanti₀ : pauliCommutes P_t (g a₀) = false) :
    ∀ (rem a : ℕ), 1 ≤ rem → rem + a = n →
      ∀ (cert : Bool),
        (a₀.val < a → cert = true) →
        ∃ ws,
          ws.length ≤ rem * (ns1.length + as.length + n * (n + 1) + 4) ∧
          runWireSteps pauliWireSpec
            (.p2AntiStart signC cert, xs,
              nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                (.mulEnd :: tableauWire g d s a 0 (pauliStringZero n) P_t))), []) ws =
          some (.p2TermChoice, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s n 0 (pauliStringZero n) P_t))), [])
  | 0, _, hrem, _, _, _ => by omega
  | rem + 1, a, _, hsum, cert, hinv => by
      have ha : a < n := by omega
      let aFin : Fin n := ⟨a, ha⟩
      have ha_val : aFin.val = a := rfl
      let pick : Bool := (a == a₀.val)
      have hbadF : (pick && pauliCommutes P_t (g aFin)) = false := by
        by_cases h : a = a₀.val
        · have heq : aFin = a₀ := Fin.ext h
          rw [heq, hanti₀, Bool.and_false]
        · have hpF : pick = false := beq_eq_false_iff_ne.mpr h
          rw [hpF, Bool.false_and]
      have hstep0 : runWireSteps pauliWireSpec
          (.p2AntiStart signC cert, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s a 0 (pauliStringZero n) P_t))), [])
          [.bit pick] =
          some (.p2AntiPrefix signC cert pick, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s a 0 (pauliStringZero n) P_t))), []) := rfl
      have hdet := (detRun_p2AntiPrefix signC cert pick xs ns1 as
        (tableauWire g d s aFin.val 0 (pauliStringZero n) P_t)).trans
        (detRun_p2AntiTab hn1 signC cert pick g d s aFin P_t xs _)
      rw [ha_val] at hdet
      let wsMid := ((List.replicate ns1.length PauliWitSym.step ++ [.step]) ++
        (List.replicate as.length .step ++ [.endSeg])) ++
        (List.replicate n (List.replicate n .step ++ [.endSeg])).flatten
      have hmid_len : wsMid.length = ns1.length + as.length + n * (n + 1) + 2 := by
        simp only [wsMid, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, flatten_replicate_row_length]
        omega
      have hrev_wire :
          ((tableauWire g d s (a + 1) 0 (pauliStringZero n) P_t).reverse ++
            (.mulEnd :: ((asWire as).reverse ++
              (.sliceEnd :: (nsWire ns1).reverse)))).reverse =
          nsWire ns1 ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s (a + 1) 0 (pauliStringZero n) P_t))) := by
        simp [List.reverse_append, List.reverse_cons, List.append_assoc]
      have hinv' : a₀.val < a + 1 → (cert || pick) = true := by
        intro hlt
        by_cases h : a = a₀.val
        · have hpT : pick = true := beq_iff_eq.mpr h
          simp [hpT]
        · have hlt0 : a₀.val < a := by omega
          simp [hinv hlt0]
      by_cases hex : a + 1 = n
      · have hexB : (a + 1 == n) = true := beq_iff_eq.mpr hex
        have hcertT : (cert || pick) = true := hinv' (by omega)
        let wsPass := [.bit pick] ++ wsMid ++ [.flip]
        refine ⟨wsPass, ?_, ?_⟩
        · simp only [wsPass, List.length_append, List.length_cons, List.length_nil, hmid_len]
          nlinarith
        · rw [runWireSteps_append, runWireSteps_append, hstep0]; dsimp only
          rw [hdet.runWireSteps]; dsimp only
          dsimp [runWireSteps, stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
          rw [Bool.not_not, hbadF, hexB, hcertT, hrev_wire, hex]
          rfl
      · have hexB : (a + 1 == n) = false := beq_eq_false_iff_ne.mpr hex
        cases rem with
        | zero => omega
        | succ rem' =>
            rcases p2AntiLoop_complete hn1 signC g d s P_t xs ns1 as a₀ hanti₀
              (rem' + 1) (a + 1) (by omega) (by omega) (cert || pick) hinv' with ⟨wsR, hlenR, hrunR⟩
            let wsPass := ([.bit pick] ++ wsMid ++ [.flip])
            refine ⟨wsPass ++ wsR, ?_, ?_⟩
            · simp only [wsPass, List.length_append, List.length_cons, List.length_nil,
                hmid_len] at hlenR ⊢
              nlinarith
            · rw [runWireSteps_append, runWireSteps_append, runWireSteps_append, hstep0]; dsimp only
              rw [hdet.runWireSteps]; dsimp only
              have hflip : runWireSteps pauliWireSpec
                  (.p2AntiTab signC cert pick 0 (!pauliCommutes P_t (g aFin)) false (a + 1 == n),
                    xs, [],
                    (tableauWire g d s (a + 1) 0 (pauliStringZero n) P_t).reverse ++
                      (.mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns1).reverse))))
                  [.flip] =
                  some (.p2AntiStart signC (cert || pick), xs,
                    nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                      (.mulEnd :: tableauWire g d s (a + 1) 0 (pauliStringZero n) P_t))), []) := by
                dsimp [runWireSteps, stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnFlip]
                rw [Bool.not_not, hbadF, hexB, hrev_wire]
                rfl
              rw [hflip]; exact hrunR

/-! ## 4. Commuting Branch (`.p2CommStart` .. `.p2CommTab`, `.p2FoldC`, `.p2CheckRP`) -/

lemma detRun_p2CommPrefixNs (signC : Bool) (theta : Fin 4) (useGen : Bool) (xs : List PauliSym)
    (afterSlice : List PauliWireSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2CommPrefix signC theta useGen, xs, nsWire ns ++ (.sliceEnd :: afterSlice), nr)
        (List.replicate ns.length .step ++ [.step])
        (.p2CommPrefix signC theta useGen, xs, afterSlice,
          .sliceEnd :: ((nsWire ns).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨d, sp, sm, c⟩ :: rs, nr => by
      have ih := detRun_p2CommPrefixNs signC theta useGen xs afterSlice rs
        (.numSlice d sp sm c :: nr)
      have s0 : DetStep
          (.p2CommPrefix signC theta useGen, xs,
            PauliWireSym.numSlice d sp sm c :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
          .step
          (.p2CommPrefix signC theta useGen, xs, nsWire rs ++ (.sliceEnd :: afterSlice),
            .numSlice d sp sm c :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [nsWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p2CommPrefixAs (signC : Bool) (theta : Fin 4) (useGen : Bool) (xs : List PauliSym)
    (tab : List PauliWireSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2CommPrefix signC theta useGen, xs, asWire as ++ (.mulEnd :: tab), nr)
        (List.replicate as.length .step ++ [.endSeg])
        (.p2CommTab signC theta useGen 0 false false false, xs, tab,
          .mulEnd :: ((asWire as).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨qn, qd, aL, aR⟩ :: rs, nr => by
      have ih := detRun_p2CommPrefixAs signC theta useGen xs tab rs (.accSlice qn qd aL aR :: nr)
      have s0 : DetStep
          (.p2CommPrefix signC theta useGen, xs,
            PauliWireSym.accSlice qn qd aL aR :: (asWire rs ++ (.mulEnd :: tab)), nr)
          .step
          (.p2CommPrefix signC theta useGen, xs, asWire rs ++ (.mulEnd :: tab),
            .accSlice qn qd aL aR :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [asWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p2CommPrefix (signC : Bool) (theta : Fin 4) (useGen : Bool) (xs : List PauliSym)
    (ns as : List (Bool × Bool × Bool × Bool)) (tab : List PauliWireSym) :
    DetRun
      (.p2CommPrefix signC theta useGen, xs,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab))), [])
      ((List.replicate ns.length .step ++ [.step]) ++
        (List.replicate as.length .step ++ [.endSeg]))
      (.p2CommTab signC theta useGen 0 false false false, xs, tab,
        .mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns).reverse))) := by
  have h1 := detRun_p2CommPrefixNs signC theta useGen xs (asWire as ++ (.mulEnd :: tab)) ns []
  simp only [List.append_nil] at h1
  exact h1.trans (detRun_p2CommPrefixAs signC theta useGen xs tab as
    (.sliceEnd :: (nsWire ns).reverse))

lemma detRun_p2CommTabRow {n : ℕ} (_hn1 : 1 ≤ n) (signC : Bool) (theta : Fin 4) (useGen : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a j : Fin n) (R P_t : PauliString n)
    (xs : List PauliSym) (curS₀ exitA : Bool)
    (rest nr : List PauliWireSym) :
    DetRun
      (.p2CommTab signC theta useGen 0 curS₀ false exitA, xs,
        qubitRow g d s a.val 0 R P_t j ++ rest, nr)
      (List.replicate n .step ++ [.endSeg])
      (.p2CommTab signC (if useGen then stepPhaseSub theta (pauliPhase (R j) (g a j)) else theta)
        useGen 0 (s a) false (a.val + 1 == n), xs, rest,
        (qubitRow g d s (a.val + 1) 0 (if useGen then pauliStringMul R (g a) else R) P_t j).reverse ++
          nr) := by
  have hcells :
      ∀ (cols : List (Fin n)) (idx : ℕ)
        (hidx : ∀ (t : ℕ) (ht : t < cols.length), (cols[t]'ht).val = idx + t)
        (hsum : idx + cols.length = n) (nrC : List PauliWireSym),
        DetRun
          (.p2CommTab signC theta useGen (if a.val < idx then g a j else 0)
            (if a.val < idx then s a else curS₀)
            (if idx = 0 then false else (idx - 1 == a.val)) exitA, xs,
            (cols.map fun k =>
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == 0)) ++
              (.qEnd (R j) (P_t j) false :: rest), nrC)
          (List.replicate cols.length .step ++ [.endSeg])
          (.p2CommTab signC (if useGen then stepPhaseSub theta (pauliPhase (R j) (g a j)) else theta)
            useGen 0 (s a) false (a.val + 1 == n), xs, rest,
            PauliWireSym.qEnd ((if useGen then pauliStringMul R (g a) else R) j) (P_t j) false ::
              ((cols.map fun k =>
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1)
                  (k.val == 0)).reverse ++ nrC)) := by
    intro cols
    induction cols with
    | nil =>
        intro idx _ hsum nrC
        rw [List.length_nil, Nat.add_zero] at hsum
        subst idx
        have han : a.val < n := a.isLt
        have hn0 : ¬ (n = 0) := by omega
        have hprev : (if n = 0 then false else (n - 1 == a.val)) = (a.val + 1 == n) := by
          simp only [hn0, ↓reduceIte]
          by_cases h : n - 1 = a.val <;> simp [h] <;> omega
        simp only [List.map_nil, List.nil_append, List.reverse_nil, List.length_nil,
          List.replicate_zero, han, ↓reduceIte, hprev]
        refine DetRun.cons (detStep_of_unique (by intro h; cases h) ?_ fun w' hw => ?_) (.nil _)
        · cases useGen <;> rfl
        · cases w' <;> first | exact (hw rfl).elim | rfl
    | cons k rs ih =>
        intro idx hidx hsum nrC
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
            by_cases ha : idx - 1 = a.val <;> simp [ha] <;> omega
        have hcurG :
            (if (k.val == a.val) then g k j else (if a.val < idx then g a j else 0)) =
              (if a.val < idx + 1 then g a j else 0) := by
          by_cases hka : k.val = a.val
          · have hkeq : k = a := Fin.ext hka
            subst hkeq
            have hlt : k.val < idx + 1 := by omega
            simp [hlt]
          · have hne : (k.val == a.val) = false := beq_eq_false_iff_ne.mpr hka
            have hiff : (a.val < idx + 1) ↔ (a.val < idx) := by omega
            simp [hne, hiff]
        have hcurS :
            (if (k.val == a.val) then s k else (if a.val < idx then s a else curS₀)) =
              (if a.val < idx + 1 then s a else curS₀) := by
          by_cases hka : k.val = a.val
          · have hkeq : k = a := Fin.ext hka
            subst hkeq
            have hlt : k.val < idx + 1 := by omega
            simp [hlt]
          · have hne : (k.val == a.val) = false := beq_eq_false_iff_ne.mpr hka
            have hiff : (a.val < idx + 1) ↔ (a.val < idx) := by omega
            simp [hne, hiff]
        have s0 : DetStep
            (.p2CommTab signC theta useGen (if a.val < idx then g a j else 0)
              (if a.val < idx then s a else curS₀) prevA exitA, xs,
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val) (k.val == 0) ::
                ((rs.map fun k' =>
                  PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == 0)) ++
                  (.qEnd (R j) (P_t j) false :: rest)), nrC)
            .step
            (.p2CommTab signC theta useGen (if a.val < idx + 1 then g a j else 0)
              (if a.val < idx + 1 then s a else curS₀) (k.val == a.val) exitA, xs,
              (rs.map fun k' =>
                PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == a.val) (k'.val == 0)) ++
                (.qEnd (R j) (P_t j) false :: rest),
              PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1) (k.val == 0) :: nrC) := by
          refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl
          dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
          rw [hcurG, hcurS, hprev_eq]
        have ih_step := ih (idx + 1) hrs_idx hrs_sum
          (PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == a.val + 1) (k.val == 0) :: nrC)
        have hnextA : (if idx + 1 = 0 then false else ((idx + 1) - 1 == a.val)) = (k.val == a.val) := by
          simp [hk0]
        rw [hnextA] at ih_step
        simpa only [prevA, List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
          List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using
          DetRun.cons s0 ih_step
  have hmain := hcells (List.finRange n) 0 (fun t ht => by simp) (by simp) nr
  have hnotlt : ¬ (a.val < 0) := by omega
  simp only [hnotlt, ↓reduceIte, List.length_finRange] at hmain
  simpa only [qubitRow, List.ofFn_eq_map, List.append_assoc, List.singleton_append,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append] using hmain

lemma foldl_const_fin4 {α : Type*} :
    ∀ (l : List α) (t : Fin 4), l.foldl (fun acc _ => acc) t = t
  | [], _ => rfl
  | _ :: rs, t => foldl_const_fin4 rs t

lemma detRun_p2CommTab {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool) (theta : Fin 4) (useGen : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (a : Fin n) (R P_t : PauliString n) (xs : List PauliSym) (prefixRev : List PauliWireSym) :
    DetRun
      (.p2CommTab signC theta useGen 0 false false false, xs,
        tableauWire g d s a.val 0 R P_t, prefixRev)
      (List.replicate n (List.replicate n .step ++ [.endSeg])).flatten
      (.p2CommTab signC
        (if useGen then ⟨(theta.val + (4 - (pauliStringPhase R (g a)).val)) % 4,
          Nat.mod_lt _ (by decide)⟩ else theta)
        useGen 0 (s a) false (a.val + 1 == n), xs, [],
        (tableauWire g d s (a.val + 1) 0 (if useGen then pauliStringMul R (g a) else R) P_t).reverse ++
          prefixRev) := by
  have hrows :
      ∀ (rows : List (Fin n)) (th : Fin 4) (curS exA : Bool) (nr : List PauliWireSym),
        (rows = [] → curS = s a ∧ exA = (a.val + 1 == n)) →
        DetRun
          (.p2CommTab signC th useGen 0 curS false exA, xs,
            rows.flatMap (qubitRow g d s a.val 0 R P_t), nr)
          (List.replicate rows.length (List.replicate n .step ++ [.endSeg])).flatten
          (.p2CommTab signC
            (rows.foldl (fun t j =>
              if useGen then stepPhaseSub t (pauliPhase (R j) (g a j)) else t) th)
            useGen 0 (s a) false (a.val + 1 == n), xs, [],
            (rows.flatMap (qubitRow g d s (a.val + 1) 0
              (if useGen then pauliStringMul R (g a) else R) P_t)).reverse ++ nr) := by
    intro rows
    induction rows with
    | nil =>
        intro th curS exA nr hnil
        rcases hnil rfl with ⟨rfl, rfl⟩
        exact .nil _
    | cons j rs ih =>
        intro th curS exA nr _
        have h1 := detRun_p2CommTabRow hn1 signC th useGen g d s a j R P_t xs curS exA
          (rs.flatMap (qubitRow g d s a.val 0 R P_t)) nr
        have h2 := ih (if useGen then stepPhaseSub th (pauliPhase (R j) (g a j)) else th)
          (s a) (a.val + 1 == n)
          ((qubitRow g d s (a.val + 1) 0 (if useGen then pauliStringMul R (g a) else R) P_t j).reverse ++
            nr)
          (fun _ => ⟨rfl, rfl⟩)
        simpa only [List.flatMap_cons, List.foldl_cons, List.length_cons, List.replicate_succ,
          List.flatten_cons, List.reverse_append, List.append_assoc] using h1.trans h2
  have hne : (List.finRange n) ≠ [] := by
    cases n with
    | zero => omega
    | succ _ => simp [List.finRange_succ]
  have h := hrows (List.finRange n) theta false false prefixRev (fun he => (hne he).elim)
  have hfold :
      (List.finRange n).foldl (fun t j =>
        if useGen then stepPhaseSub t (pauliPhase (R j) (g a j)) else t) theta =
        if useGen then ⟨(theta.val + (4 - (pauliStringPhase R (g a)).val)) % 4,
          Nat.mod_lt _ (by decide)⟩ else theta := by
    cases useGen with
    | false => exact foldl_const_fin4 (List.finRange n) theta
    | true => exact foldl_stepPhaseSub_finRange R (g a) theta
  rw [hfold] at h
  simpa only [tableauWire, List.length_finRange] using h

lemma genProd_single {r n : ℕ} :
    ∀ (g : Fin r → PauliString n) (a : Fin r),
      genProd g (fun i => decide (i = a)) = g a
  | g, a => by
      cases r with
      | zero => exact Fin.elim0 a
      | succ r' =>
          refine Fin.cases ?_ ?_ a
          · dsimp [genProd]
            have htail : (Fin.tail fun i : Fin (r' + 1) => decide (i = 0)) = fun _ => false := by
              funext i; simp [Fin.tail, Fin.succ_ne_zero]
            rw [htail, genProd_false, pauliStringMul_zero_right]
          · intro a'
            dsimp [genProd]
            have h0 : decide ((0 : Fin (r' + 1)) = a'.succ) = false :=
              decide_eq_false (Fin.succ_ne_zero a').symm
            have htail : (Fin.tail fun i : Fin (r' + 1) => decide (i = a'.succ)) =
                fun i : Fin r' => decide (i = a') := by
              funext i; simp [Fin.tail]
            simp only [h0, Bool.false_eq_true, ↓reduceIte, htail]
            exact genProd_single (Fin.tail g) a'

lemma genProd_prefix_step {n : ℕ} (g : Fin n → PauliString n) (mask : Fin n → Bool)
    (a : Fin n) :
    genProd g (fun i => mask i && decide (i.val < a.val + 1)) =
      if mask a then
        pauliStringMul (genProd g (fun i => mask i && decide (i.val < a.val))) (g a)
      else
        genProd g (fun i => mask i && decide (i.val < a.val)) := by
  by_cases hm : mask a = true
  · simp only [hm, ↓reduceIte]
    rw [← genProd_single g a, ← genProd_xor]
    congr 1; funext i
    by_cases hia : i = a
    · subst hia; simp [hm]
    · have hne : i.val ≠ a.val := fun h => hia (Fin.ext h)
      have hiff : (i.val < a.val + 1) ↔ (i.val < a.val) := by omega
      simp [hia, hiff]
  · have hmf : mask a = false := Bool.eq_false_iff.mpr hm
    simp only [hmf, Bool.false_eq_true, ↓reduceIte]
    congr 1; funext i
    by_cases hia : i = a
    · subst hia; simp [hmf]
    · have hne : i.val ≠ a.val := fun h => hia (Fin.ext h)
      have hiff : (i.val < a.val + 1) ↔ (i.val < a.val) := by omega
      simp [hiff]

/-- Structural LSB ripple-carry addition of `nsC` into `nsSp` (`addPlus = true`) or `nsSm`
(`addPlus = false`), matching `.p2FoldC`. -/
def foldCAdd (addPlus : Bool) :
    List (Bool × Bool × Bool × Bool) → Bool → List (Bool × Bool × Bool × Bool)
  | [], false => []
  | [], true => [(false, addPlus, !addPlus, false)]
  | ⟨d, sp, sm, c⟩ :: rs, carry =>
      if addPlus then
        (d, fullAddSum sp c carry, sm, false) :: foldCAdd true rs (fullAddCarry sp c carry)
      else
        (d, sp, fullAddSum sm c carry, false) :: foldCAdd false rs (fullAddCarry sm c carry)

lemma foldCAdd_spec (addPlus : Bool) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (carry : Bool),
      nsDenom (foldCAdd addPlus ns carry) = nsDenom ns ∧
      nsSp (foldCAdd addPlus ns carry) =
        nsSp ns + (if addPlus then nsC ns + (if carry then 1 else 0) else 0) ∧
      nsSm (foldCAdd addPlus ns carry) =
        nsSm ns + (if addPlus then 0 else nsC ns + (if carry then 1 else 0)) ∧
      (foldCAdd addPlus ns carry).length ≤ ns.length + 1
  | [], false => by
      cases addPlus <;> simp [foldCAdd, nsDenom, nsSp, nsSm, nsC, decodeNatBits]
  | [], true => by
      cases addPlus <;> simp [foldCAdd, nsDenom, nsSp, nsSm, nsC, decodeNatBits]
  | ⟨d, sp, sm, c⟩ :: rs, carry => by
      cases addPlus with
      | true =>
          rcases foldCAdd_spec true rs (fullAddCarry sp c carry) with ⟨hd, hsp, hsm, hlen⟩
          have hfa := fullAdd_spec sp c carry
          simp only [foldCAdd, ↓reduceIte, nsDenom, nsSp, nsSm, nsC, List.map_cons,
            decodeNatBits, List.length_cons] at hd hsp hsm hlen ⊢
          refine ⟨by omega, by omega, by omega, by omega⟩
      | false =>
          rcases foldCAdd_spec false rs (fullAddCarry sm c carry) with ⟨hd, hsp, hsm, hlen⟩
          have hfa := fullAdd_spec sm c carry
          simp only [foldCAdd, Bool.false_eq_true, ↓reduceIte, nsDenom, nsSp, nsSm, nsC,
            List.map_cons, decodeNatBits, List.length_cons] at hd hsp hsm hlen ⊢
          refine ⟨by omega, by omega, by omega, by omega⟩

lemma detRun_p2FoldC (addPlus : Bool) (xs : List PauliSym) (afterSlice : List PauliWireSym) :
    ∀ (ns : List (Bool × Bool × Bool × Bool)) (carry : Bool) (nr : List PauliWireSym),
      ∃ ws, ws.length ≤ ns.length + 2 ∧
        DetRun
          (.p2FoldC addPlus carry, xs, nsWire ns ++ (.sliceEnd :: afterSlice), nr)
          ws
          (.p2CopyAccToCheckRP, xs, afterSlice,
            .sliceEnd :: ((nsWire (foldCAdd addPlus ns carry)).reverse ++ nr))
  | [], false, nr =>
      ⟨[.endSeg], by simp,
        DetRun.cons
          (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl)
          (.nil _)⟩
  | [], true, nr => by
      have s1 : DetStep
          (.p2FoldC addPlus true, xs, .sliceEnd :: afterSlice, nr)
          .endSeg
          (.p2EmitSliceEndToAcc, xs, afterSlice,
            .numSlice false addPlus (!addPlus) false :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      have s2 : DetStep
          (.p2EmitSliceEndToAcc, xs, afterSlice,
            .numSlice false addPlus (!addPlus) false :: nr)
          .step
          (.p2CopyAccToCheckRP, xs, afterSlice,
            .sliceEnd :: (.numSlice false addPlus (!addPlus) false :: nr)) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      exact ⟨[.endSeg, .step], by simp, DetRun.cons s1 (DetRun.cons s2 (.nil _))⟩
  | ⟨d, sp, sm, c⟩ :: rs, carry, nr => by
      cases addPlus with
      | true =>
          rcases detRun_p2FoldC true xs afterSlice rs (fullAddCarry sp c carry)
            (.numSlice d (fullAddSum sp c carry) sm false :: nr) with ⟨wsR, hlenR, hrunR⟩
          have s0 : DetStep
              (.p2FoldC true carry, xs,
                PauliWireSym.numSlice d sp sm c :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
              .step
              (.p2FoldC true (fullAddCarry sp c carry), xs,
                nsWire rs ++ (.sliceEnd :: afterSlice),
                .numSlice d (fullAddSum sp c carry) sm false :: nr) :=
            detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
              cases w' <;> first | exact (hw rfl).elim | rfl
          refine ⟨.step :: wsR, by simp only [List.length_cons]; omega, ?_⟩
          simpa only [foldCAdd, ↓reduceIte, nsWire, List.map_cons, List.cons_append,
            List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append] using
            DetRun.cons s0 hrunR
      | false =>
          rcases detRun_p2FoldC false xs afterSlice rs (fullAddCarry sm c carry)
            (.numSlice d sp (fullAddSum sm c carry) false :: nr) with ⟨wsR, hlenR, hrunR⟩
          have s0 : DetStep
              (.p2FoldC false carry, xs,
                PauliWireSym.numSlice d sp sm c :: (nsWire rs ++ (.sliceEnd :: afterSlice)), nr)
              .step
              (.p2FoldC false (fullAddCarry sm c carry), xs,
                nsWire rs ++ (.sliceEnd :: afterSlice),
                .numSlice d sp (fullAddSum sm c carry) false :: nr) :=
            detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
              cases w' <;> first | exact (hw rfl).elim | rfl
          refine ⟨.step :: wsR, by simp only [List.length_cons]; omega, ?_⟩
          simpa only [foldCAdd, Bool.false_eq_true, ↓reduceIte, nsWire, List.map_cons,
            List.cons_append, List.reverse_cons, List.append_assoc, List.singleton_append,
            List.nil_append] using
            DetRun.cons s0 hrunR

lemma detRun_p2CopyAccToCheckRP (xs : List PauliSym) (tab : List PauliWireSym) :
    ∀ (as : List (Bool × Bool × Bool × Bool)) (nr : List PauliWireSym),
      DetRun
        (.p2CopyAccToCheckRP, xs, asWire as ++ (.mulEnd :: tab), nr)
        (List.replicate as.length .step ++ [.endSeg])
        (.p2CheckRP, xs, tab, .mulEnd :: ((asWire as).reverse ++ nr))
  | [], nr =>
      DetRun.cons
        (detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl)
        (.nil _)
  | ⟨qn, qd, aL, aR⟩ :: rs, nr => by
      have ih := detRun_p2CopyAccToCheckRP xs tab rs (.accSlice qn qd aL aR :: nr)
      have s0 : DetStep
          (.p2CopyAccToCheckRP, xs,
            PauliWireSym.accSlice qn qd aL aR :: (asWire rs ++ (.mulEnd :: tab)), nr)
          .step
          (.p2CopyAccToCheckRP, xs, asWire rs ++ (.mulEnd :: tab),
            .accSlice qn qd aL aR :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [asWire, List.map_cons, List.length_cons, List.replicate_succ, List.cons_append,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma detRun_p2CheckRPCells {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (cA : ℕ) (j : Fin n) (xs : List PauliSym) (rest : List PauliWireSym) :
    ∀ (cols : List (Fin n)) (nr : List PauliWireSym),
      DetRun
        (.p2CheckRP, xs,
          (cols.map fun k =>
            PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0)) ++ rest, nr)
        (List.replicate cols.length .step)
        (.p2CheckRP, xs, rest,
          (cols.map fun k =>
            PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0)).reverse ++ nr)
  | [], nr => by simp; exact .nil _
  | k :: rs, nr => by
      have ih := detRun_p2CheckRPCells g d s cA j xs rest rs
        (.gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0) :: nr)
      have s0 : DetStep
          (.p2CheckRP, xs,
            PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0) ::
              ((rs.map fun k' =>
                PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == cA) (k'.val == 0)) ++
                rest), nr)
          .step
          (.p2CheckRP, xs,
            (rs.map fun k' =>
              PauliWireSym.gCell (g k' j) (d k' j) (s k') (k'.val == cA) (k'.val == 0)) ++ rest,
            .gCell (g k j) (d k j) (s k) (k.val == cA) (k.val == 0) :: nr) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      simpa only [List.map_cons, List.cons_append, List.length_cons, List.replicate_succ,
        List.reverse_cons, List.append_assoc, List.singleton_append, List.nil_append]
        using DetRun.cons s0 ih

lemma p2CheckRP_exact {n : ℕ} (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (R_n P_t : PauliString n) (xs : List PauliSym) (prefixRev : List PauliWireSym) :
    (R_n = P_t →
      DetRun
        (.p2CheckRP, xs, tableauWire g d s n 0 R_n P_t, prefixRev)
        ((List.replicate n (List.replicate n .step ++ [.endSeg])).flatten ++ [.flip])
        (.p2TermChoice, xs, prefixRev.reverse ++ tableauWire g d s n 0 R_n P_t, [])) ∧
    (∀ ws, AcceptsFrom (.p2CheckRP, xs, tableauWire g d s n 0 R_n P_t, prefixRev) ws →
      R_n = P_t ∧
      ∃ ws', AcceptsFrom
        (.p2TermChoice, xs, prefixRev.reverse ++ tableauWire g d s n 0 R_n P_t, []) ws') := by
  have hrows :
      ∀ (rows : List (Fin n)) (nr : List PauliWireSym),
        ((∀ j ∈ rows, R_n j = P_t j) →
          DetRun
            (.p2CheckRP, xs, rows.flatMap (qubitRow g d s n 0 R_n P_t), nr)
            ((List.replicate rows.length (List.replicate n .step ++ [.endSeg])).flatten ++ [.flip])
            (.p2TermChoice, xs,
              nr.reverse ++ rows.flatMap (qubitRow g d s n 0 R_n P_t), [])) ∧
        (∀ ws, AcceptsFrom (.p2CheckRP, xs, rows.flatMap (qubitRow g d s n 0 R_n P_t), nr) ws →
          (∀ j ∈ rows, R_n j = P_t j) ∧
          ∃ ws', AcceptsFrom
            (.p2TermChoice, xs,
              nr.reverse ++ rows.flatMap (qubitRow g d s n 0 R_n P_t), []) ws') := by
    intro rows
    induction rows with
    | nil =>
        intro nr
        have sf : DetStep
            (.p2CheckRP, xs, [], nr) .flip (.p2TermChoice, xs, nr.reverse, []) :=
          detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
            cases w' <;> first | exact (hw rfl).elim | rfl
        have hd := DetRun.cons sf (.nil _)
        refine ⟨fun _ => by simpa using hd, fun ws hacc => ⟨fun _ h => by simp at h, ?_⟩⟩
        rcases (hd.accepts_iff ws).mp (by simpa using hacc) with ⟨ws', _, hacc'⟩
        exact ⟨ws', by simpa using hacc'⟩
    | cons j rs ih =>
        intro nr
        have hcells := detRun_p2CheckRPCells g d s n j xs
          (.qEnd (R_n j) (P_t j) false :: rs.flatMap (qubitRow g d s n 0 R_n P_t))
          (List.finRange n) nr
        simp only [List.length_finRange] at hcells
        have hrow_eq :
            qubitRow g d s n 0 R_n P_t j ++ rs.flatMap (qubitRow g d s n 0 R_n P_t) =
              ((List.finRange n).map fun k =>
                PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == n) (k.val == 0)) ++
                (.qEnd (R_n j) (P_t j) false :: rs.flatMap (qubitRow g d s n 0 R_n P_t)) := by
          simp [qubitRow, List.ofFn_eq_map, List.append_assoc]
        constructor
        · intro hall
          have hj : R_n j = P_t j := hall j (List.mem_cons_self ..)
          have hbeq : (R_n j == P_t j) = true := beq_iff_eq.mpr hj
          have send : DetStep
              (.p2CheckRP, xs,
                .qEnd (R_n j) (P_t j) false :: rs.flatMap (qubitRow g d s n 0 R_n P_t),
                ((List.finRange n).map fun k =>
                  PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == n) (k.val == 0)).reverse ++ nr)
              .endSeg
              (.p2CheckRP, xs, rs.flatMap (qubitRow g d s n 0 R_n P_t),
                (qubitRow g d s n 0 R_n P_t j).reverse ++ nr) := by
            refine detStep_of_unique (by intro h; cases h) ?_ fun w' hw => by
              cases w' <;> first | exact (hw rfl).elim | rfl
            dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev]
            rw [hbeq]
            simp only [↓reduceIte, Option.some.injEq]
            congr 2
            simp [qubitRow, List.ofFn_eq_map, List.reverse_append]
          have hrec := (ih ((qubitRow g d s n 0 R_n P_t j).reverse ++ nr)).1
            (fun j' hj' => hall j' (List.mem_cons_of_mem j hj'))
          have htot := (hcells.trans (DetRun.cons send (.nil _))).trans hrec
          simp only [List.flatMap_cons, hrow_eq, List.length_cons, List.replicate_succ,
            List.flatten_cons, List.append_assoc, List.reverse_append, List.reverse_reverse] at htot ⊢
          exact htot
        · intro ws hacc
          simp only [List.flatMap_cons, hrow_eq] at hacc
          rcases (hcells.accepts_iff ws).mp hacc with ⟨ws1, _, hacc1⟩
          cases ws1 with
          | nil => simp [acceptsFrom_nil_iff] at hacc1
          | cons w1 ws2 =>
              rcases (acceptsFrom_cons_iff _ w1 ws2).mp hacc1 with ⟨cfg2, hst2, hacc2⟩
              cases w1 with
              | endSeg =>
                  dsimp [stepWireEngine, pauliWireSpec, pauliOpKind, pauliOnPopPrev] at hst2
                  by_cases hbeq : (R_n j == P_t j) = true
                  · rw [hbeq] at hst2; simp only [↓reduceIte] at hst2
                    injection hst2 with hcfg2
                    rw [← hcfg2] at hacc2
                    have hnr_eq :
                        PauliWireSym.qEnd (R_n j) (P_t j) false ::
                          (((List.finRange n).map fun k =>
                            PauliWireSym.gCell (g k j) (d k j) (s k) (k.val == n)
                              (k.val == 0)).reverse ++ nr) =
                        (qubitRow g d s n 0 R_n P_t j).reverse ++ nr := by
                      simp [qubitRow, List.ofFn_eq_map, List.reverse_append]
                    rw [hnr_eq] at hacc2
                    rcases (ih ((qubitRow g d s n 0 R_n P_t j).reverse ++ nr)).2 ws2 hacc2 with
                      ⟨hrs_all, ws', hacc'⟩
                    refine ⟨fun j' hj' => ?_, ws', ?_⟩
                    · rcases List.mem_cons.mp hj' with rfl | hm
                      · exact beq_iff_eq.mp hbeq
                      · exact hrs_all j' hm
                    · simpa [List.flatMap_cons, List.reverse_append, List.append_assoc] using hacc'
                  · have hbeqF : (R_n j == P_t j) = false := Bool.eq_false_iff.mpr hbeq
                    rw [hbeqF] at hst2; simp at hst2
              | _ => cases hst2
  rcases hrows (List.finRange n) prefixRev with ⟨hc, hs⟩
  constructor
  · intro hEq
    simpa only [tableauWire, List.length_finRange] using hc (fun j _ => congrFun hEq j)
  · intro ws hacc
    rcases hs ws (by simpa only [tableauWire] using hacc) with ⟨hall, ws', hacc'⟩
    exact ⟨funext (fun j => hall j (List.mem_finRange j)), ws',
      by simpa only [tableauWire] using hacc'⟩

lemma commThetaNext_true (theta ph : Fin 4) (curS : Bool) :
    (let thetaAfter : Fin 4 := ⟨(theta.val + (4 - ph.val)) % 4, Nat.mod_lt _ (by decide)⟩
     if true && curS then ⟨(thetaAfter.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ else thetaAfter) =
      ⟨(theta.val + (4 - ph.val) + (if curS then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ := by
  cases curS <;> (ext; simp)

lemma commThetaNext_of_eq_true (theta ph : Fin 4) (useGen curS : Bool) (huse : useGen = true) :
    (let thetaAfter : Fin 4 :=
       if useGen then ⟨(theta.val + (4 - ph.val)) % 4, Nat.mod_lt _ (by decide)⟩ else theta
     if useGen && curS then ⟨(thetaAfter.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ else thetaAfter) =
      ⟨(theta.val + (4 - ph.val) + (if curS then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ := by
  subst huse
  exact commThetaNext_true theta ph curS

lemma runWireSteps_singleton (cfg : PauliCfg) (w : PauliWitSym) :
    runWireSteps pauliWireSpec cfg [w] = stepWireEngine pauliWireSpec cfg w := by
  dsimp [runWireSteps]
  cases stepWireEngine pauliWireSpec cfg w <;> rfl

lemma stepWireEngine_p2CommFlip (signC : Bool) (thetaAfter : Fin 4)
    (useGen curS exitA : Bool) (xs : List PauliSym) (nr : List PauliWireSym) :
    let thetaF : Fin 4 :=
      if useGen && curS then ⟨(thetaAfter.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ else thetaAfter
    stepWireEngine pauliWireSpec
      (.p2CommTab signC thetaAfter useGen 0 curS false exitA, xs, [], nr) .flip =
    if exitA then
      if thetaF == 0 || thetaF == 2 then
        some (.p2FoldC (signC == (thetaF == 2)) false, xs, nr.reverse, [])
      else none
    else some (.p2CommStart signC thetaF, xs, nr.reverse, []) := by
  cases exitA <;> cases useGen <;> cases curS <;> cases signC <;> fin_cases thetaAfter <;> rfl

lemma p2CommLoop_sound {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool) (P_t : PauliString n)
    (xs : List PauliSym) (ns1 as : List (Bool × Bool × Bool × Bool))
    (hgen : ∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
      signComplex (s a) • stabState g s) :
    ∀ (rem a : ℕ), 1 ≤ rem → rem + a = n →
      ∀ (theta : Fin 4) (R : PauliString n) (ws : List PauliWitSym),
        pauliStringMatrix R *ᵥ stabState g s = z4ToComplex theta • stabState g s →
        AcceptsFrom
          (.p2CommStart signC theta, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s a 0 R P_t))), []) ws →
        ∃ (R_n : PauliString n) (thetaF : Fin 4) (ws' : List PauliWitSym),
          pauliStringMatrix R_n *ᵥ stabState g s = z4ToComplex thetaF • stabState g s ∧
          (thetaF = 0 ∨ thetaF = 2) ∧
          AcceptsFrom
            (.p2FoldC (signC == (thetaF == 2)) false, xs,
              nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                (.mulEnd :: tableauWire g d s n 0 R_n P_t))), []) ws'
  | 0, _, hrem, _, _, _, _, _, _ => by omega
  | rem + 1, a, _, hsum, theta, R, ws, heigR, hacc => by
      have ha : a < n := by omega
      let aFin : Fin n := ⟨a, ha⟩
      have ha_val : aFin.val = a := rfl
      cases ws with
      | nil => simp [acceptsFrom_nil_iff] at hacc
      | cons w0 ws0 =>
          rcases (acceptsFrom_cons_iff _ w0 ws0).mp hacc with ⟨cfg0, hst0, hacc0⟩
          cases w0 with
          | bit useGen =>
              injection hst0 with hEq; subst hEq
              have hrun := (detRun_p2CommPrefix signC theta useGen xs ns1 as
                (tableauWire g d s aFin.val 0 R P_t)).trans
                (detRun_p2CommTab hn1 signC theta useGen g d s aFin R P_t xs _)
              rw [ha_val] at hrun
              rcases (hrun.accepts_iff ws0).mp hacc0 with ⟨ws1, _, hacc1⟩
              cases ws1 with
              | nil => simp [acceptsFrom_nil_iff] at hacc1
              | cons wf wsf =>
                  rcases (acceptsFrom_cons_iff _ wf wsf).mp hacc1 with ⟨cfgF, hstF, haccF⟩
                  cases wf with
                  | flip =>
                      let thetaAfter : Fin 4 :=
                        if useGen then ⟨(theta.val + (4 - (pauliStringPhase R (g aFin)).val)) % 4,
                          Nat.mod_lt _ (by decide)⟩ else theta
                      let thetaF : Fin 4 :=
                        if useGen && s aFin then
                          ⟨(thetaAfter.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
                        else thetaAfter
                      let R' : PauliString n := if useGen then pauliStringMul R (g aFin) else R
                      have heig' :
                          pauliStringMatrix R' *ᵥ stabState g s =
                            z4ToComplex thetaF • stabState g s := by
                        by_cases huse : useGen = true
                        · have hstep := pauliEigen_mul_step heigR (hgen aFin)
                          dsimp only at hstep
                          have hth_eq :
                              thetaF =
                                ⟨(theta.val + (4 - (pauliStringPhase R (g aFin)).val) +
                                  (if s aFin then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ :=
                            commThetaNext_of_eq_true theta (pauliStringPhase R (g aFin))
                              useGen (s aFin) huse
                          simpa only [R', huse, ↓reduceIte, hth_eq] using hstep
                        · have huseF : useGen = false := Bool.eq_false_iff.mpr huse
                          simpa [R', thetaF, thetaAfter, huseF] using heigR
                      have hrev_wire :
                          ((tableauWire g d s (a + 1) 0 R' P_t).reverse ++
                            (.mulEnd :: ((asWire as).reverse ++
                              (.sliceEnd :: (nsWire ns1).reverse)))).reverse =
                          nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                            (.mulEnd :: tableauWire g d s (a + 1) 0 R' P_t))) := by
                        simp [List.reverse_append, List.reverse_cons, List.append_assoc]
                      rw [stepWireEngine_p2CommFlip] at hstF
                      by_cases hex : a + 1 = n
                      · have hexB : (a + 1 == n) = true := beq_iff_eq.mpr hex
                        rw [hexB] at hstF; simp only [↓reduceIte] at hstF
                        by_cases hth : (thetaF == 0 || thetaF == 2) = true
                        · rw [hth] at hstF; simp only [↓reduceIte, Option.some.injEq] at hstF
                          rw [← hstF, hrev_wire, hex] at haccF
                          have h02 : thetaF = 0 ∨ thetaF = 2 := by
                            rcases Bool.or_eq_true_iff.mp hth with h0 | h2
                            · exact Or.inl (beq_iff_eq.mp h0)
                            · exact Or.inr (beq_iff_eq.mp h2)
                          exact ⟨R', thetaF, wsf, heig', h02, haccF⟩
                        · have hthF : (thetaF == 0 || thetaF == 2) = false :=
                            Bool.eq_false_iff.mpr hth
                          rw [hthF] at hstF; simp at hstF
                      · have hexB : (a + 1 == n) = false := beq_eq_false_iff_ne.mpr hex
                        rw [hexB] at hstF; simp only [Bool.false_eq_true, ↓reduceIte,
                          Option.some.injEq] at hstF
                        rw [← hstF, hrev_wire] at haccF
                        cases rem with
                        | zero => omega
                        | succ rem' =>
                            exact p2CommLoop_sound hn1 signC g d s P_t xs ns1 as hgen
                              (rem' + 1) (a + 1) (by omega) (by omega) thetaF R' wsf heig' haccF
                  | _ => cases hstF
          | _ => cases hst0

lemma p2CommLoop_complete {n : ℕ} (hn1 : 1 ≤ n) (signC : Bool)
    (g d : Fin n → PauliString n) (s : Fin n → Bool) (P_t : PauliString n)
    (xs : List PauliSym) (ns1 as : List (Bool × Bool × Bool × Bool))
    (hnorm : vecNormSq (stabState g s) = 1)
    (hgen : ∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
      signComplex (s a) • stabState g s)
    (mask : Fin n → Bool) (hmask : genProd g mask = P_t) :
    ∀ (rem a : ℕ), 1 ≤ rem → rem + a = n →
      ∀ (theta : Fin 4),
        pauliStringMatrix (genProd g (fun i => mask i && decide (i.val < a))) *ᵥ stabState g s =
          z4ToComplex theta • stabState g s →
        ∃ (thetaF : Fin 4) (ws : List PauliWitSym),
          ws.length ≤ rem * (ns1.length + as.length + n * (n + 1) + 4) ∧
          pauliStringMatrix P_t *ᵥ stabState g s = z4ToComplex thetaF • stabState g s ∧
          (thetaF = 0 ∨ thetaF = 2) ∧
          runWireSteps pauliWireSpec
            (.p2CommStart signC theta, xs,
              nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                (.mulEnd :: tableauWire g d s a 0
                  (genProd g (fun i => mask i && decide (i.val < a))) P_t))), []) ws =
          some (.p2FoldC (signC == (thetaF == 2)) false, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s n 0 P_t P_t))), [])
  | 0, _, hrem, _, _, _ => by omega
  | rem + 1, a, _, hsum, theta, heigR => by
      have ha : a < n := by omega
      let aFin : Fin n := ⟨a, ha⟩
      have ha_val : aFin.val = a := rfl
      let R := genProd g (fun i => mask i && decide (i.val < a))
      let useGen := mask aFin
      let R' := if useGen then pauliStringMul R (g aFin) else R
      have hR'_eq : R' = genProd g (fun i => mask i && decide (i.val < a + 1)) := by
        simpa [R', R, useGen, ha_val] using (genProd_prefix_step g mask aFin).symm
      let thetaAfter : Fin 4 :=
        if useGen then ⟨(theta.val + (4 - (pauliStringPhase R (g aFin)).val)) % 4,
          Nat.mod_lt _ (by decide)⟩ else theta
      let thetaNext : Fin 4 :=
        if useGen && s aFin then
          ⟨(thetaAfter.val + 2) % 4, Nat.mod_lt _ (by decide)⟩
        else thetaAfter
      have heigNext :
          pauliStringMatrix (genProd g (fun i => mask i && decide (i.val < a + 1))) *ᵥ
            stabState g s = z4ToComplex thetaNext • stabState g s := by
        rw [← hR'_eq]
        by_cases huse : useGen = true
        · have hstep := pauliEigen_mul_step heigR (hgen aFin)
          dsimp only at hstep
          have hth_eq :
              thetaNext =
                ⟨(theta.val + (4 - (pauliStringPhase R (g aFin)).val) +
                  (if s aFin then 2 else 0)) % 4, Nat.mod_lt _ (by decide)⟩ :=
            commThetaNext_of_eq_true theta (pauliStringPhase R (g aFin))
              useGen (s aFin) huse
          simpa only [R', huse, ↓reduceIte, hth_eq] using hstep
        · have huseF : useGen = false := Bool.eq_false_iff.mpr huse
          simpa [R', thetaNext, thetaAfter, huseF] using heigR
      have hstep0 : runWireSteps pauliWireSpec
          (.p2CommStart signC theta, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s a 0 R P_t))), [])
          [.bit useGen] =
          some (.p2CommPrefix signC theta useGen, xs,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s a 0 R P_t))), []) := rfl
      have hdet := (detRun_p2CommPrefix signC theta useGen xs ns1 as
        (tableauWire g d s aFin.val 0 R P_t)).trans
        (detRun_p2CommTab hn1 signC theta useGen g d s aFin R P_t xs _)
      rw [ha_val] at hdet
      let wsMid := ((List.replicate ns1.length PauliWitSym.step ++ [.step]) ++
        (List.replicate as.length .step ++ [.endSeg])) ++
        (List.replicate n (List.replicate n .step ++ [.endSeg])).flatten
      have hmid_len : wsMid.length = ns1.length + as.length + n * (n + 1) + 2 := by
        simp only [wsMid, List.length_append, List.length_replicate, List.length_cons,
          List.length_nil, flatten_replicate_row_length]
        omega
      have hrev_wire :
          ((tableauWire g d s (a + 1) 0 R' P_t).reverse ++
            (.mulEnd :: ((asWire as).reverse ++
              (.sliceEnd :: (nsWire ns1).reverse)))).reverse =
          nsWire ns1 ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s (a + 1) 0 R' P_t))) := by
        simp [List.reverse_append, List.reverse_cons, List.append_assoc]
      by_cases hex : a + 1 = n
      · have hexB : (a + 1 == n) = true := beq_iff_eq.mpr hex
        have hR'_Pt : R' = P_t := by
          rw [hR'_eq, hex, ← hmask]
          congr 1; funext i
          have hi : decide (i.val < n) = true := decide_eq_true i.isLt
          rw [hi, Bool.and_true]
        have heigPt : pauliStringMatrix P_t *ᵥ stabState g s =
            z4ToComplex thetaNext • stabState g s := by
          rw [← hR'_Pt, hR'_eq]; exact heigNext
        have h02 : thetaNext = 0 ∨ thetaNext = 2 := z4_eigen_zero_or_two hnorm heigPt
        have hthB : (thetaNext == 0 || thetaNext == 2) = true := by
          rcases h02 with h0 | h2
          · rw [h0]; decide
          · rw [h2]; decide
        let wsPass := [.bit useGen] ++ wsMid ++ [.flip]
        refine ⟨thetaNext, wsPass, ?_, heigPt, h02, ?_⟩
        · simp only [wsPass, List.length_append, List.length_cons, List.length_nil, hmid_len]
          nlinarith
        · change runWireSteps pauliWireSpec
            (.p2CommStart signC theta, xs,
              nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                (.mulEnd :: tableauWire g d s a 0 R P_t))), []) wsPass = _
          rw [runWireSteps_append, runWireSteps_append, hstep0]; dsimp only
          rw [hdet.runWireSteps]; dsimp only
          have hflip : runWireSteps pauliWireSpec
              (.p2CommTab signC thetaAfter useGen 0 (s aFin) false (a + 1 == n), xs, [],
                (tableauWire g d s (a + 1) 0 R' P_t).reverse ++
                  (.mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns1).reverse))))
              [.flip] =
              some (.p2FoldC (signC == (thetaNext == 2)) false, xs,
                nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                  (.mulEnd :: tableauWire g d s n 0 P_t P_t))), []) := by
            rw [runWireSteps_singleton, stepWireEngine_p2CommFlip]
            change (if (a + 1 == n) then
                if thetaNext == 0 || thetaNext == 2 then
                  some (PauliCtrl.p2FoldC (signC == (thetaNext == 2)) false, xs,
                    ((tableauWire g d s (a + 1) 0 R' P_t).reverse ++
                      (PauliWireSym.mulEnd :: ((asWire as).reverse ++
                        (PauliWireSym.sliceEnd :: (nsWire ns1).reverse)))).reverse, [])
                else none
              else _) = _
            rw [hexB, hthB, hrev_wire, hex, hR'_Pt]
            simp
          exact hflip
      · have hexB : (a + 1 == n) = false := beq_eq_false_iff_ne.mpr hex
        cases rem with
        | zero => omega
        | succ rem' =>
            rcases p2CommLoop_complete hn1 signC g d s P_t xs ns1 as hnorm hgen mask hmask
              (rem' + 1) (a + 1) (by omega) (by omega) thetaNext heigNext with
              ⟨thetaF, wsR, hlenR, heigF, h02F, hrunR⟩
            let wsPass := [.bit useGen] ++ wsMid ++ [.flip]
            refine ⟨thetaF, wsPass ++ wsR, ?_, heigF, h02F, ?_⟩
            · simp only [wsPass, List.length_append, List.length_cons, List.length_nil,
                hmid_len] at hlenR ⊢
              nlinarith
            · change runWireSteps pauliWireSpec
                (.p2CommStart signC theta, xs,
                  nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                    (.mulEnd :: tableauWire g d s a 0 R P_t))), []) (wsPass ++ wsR) = _
              rw [runWireSteps_append, runWireSteps_append, runWireSteps_append, hstep0]; dsimp only
              rw [hdet.runWireSteps]; dsimp only
              have hflip : runWireSteps pauliWireSpec
                  (.p2CommTab signC thetaAfter useGen 0 (s aFin) false (a + 1 == n), xs, [],
                    (tableauWire g d s (a + 1) 0 R' P_t).reverse ++
                      (.mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns1).reverse))))
                  [.flip] =
                  some (.p2CommStart signC thetaNext, xs,
                    nsWire ns1 ++ (.sliceEnd :: (asWire as ++
                      (.mulEnd :: tableauWire g d s (a + 1) 0
                        (genProd g (fun i => mask i && decide (i.val < a + 1))) P_t))), []) := by
                rw [runWireSteps_singleton, stepWireEngine_p2CommFlip]
                change (if (a + 1 == n) then _
                  else some (PauliCtrl.p2CommStart signC thetaNext, xs,
                    ((tableauWire g d s (a + 1) 0 R' P_t).reverse ++
                      (PauliWireSym.mulEnd :: ((asWire as).reverse ++
                        (PauliWireSym.sliceEnd :: (nsWire ns1).reverse)))).reverse, [])) = _
                rw [hexB, hrev_wire, hR'_eq]
                simp
              rw [hflip]; exact hrunR

/-! ## 5. Full Phase 2 Term-List Induction and Final `PromiseInNP` Proof -/

lemma eigenvec_pm_of_signComplex {n : ℕ} {G : PauliString n} {φ : QubitBasis n → ℂ} {b : Bool}
    (h : pauliStringMatrix G *ᵥ φ = signComplex b • φ) :
    pauliStringMatrix G *ᵥ φ = φ ∨ pauliStringMatrix G *ᵥ φ = -φ := by
  cases b with
  | false => exact Or.inl (by simpa [signComplex] using h)
  | true => exact Or.inr (by simpa [signComplex] using h)

lemma pauliStringZero_eigen {n : ℕ} (φ : QubitBasis n → ℂ) :
    pauliStringMatrix (pauliStringZero n) *ᵥ φ = z4ToComplex 0 • φ := by
  rw [pauliStringMatrix_zero, Matrix.one_mulVec]
  simp [z4ToComplex]

lemma z4_zero_or_two_expectation {n : ℕ} {P_t : PauliString n} {φ : QubitBasis n → ℂ}
    (hnorm : vecNormSq φ = 1) {thetaF : Fin 4}
    (heig : pauliStringMatrix P_t *ᵥ φ = z4ToComplex thetaF • φ)
    (h02 : thetaF = 0 ∨ thetaF = 2) :
    expectation (pauliStringMatrix P_t) φ = if thetaF == 2 then -1 else 1 := by
  rcases h02 with rfl | rfl
  · have h1 : pauliStringMatrix P_t *ᵥ φ = ((1 : ℝ) : ℂ) • φ := by
      simpa [z4ToComplex] using heig
    rw [expectation_of_mulVec_real_smul hnorm h1]; rfl
  · have hm1 : pauliStringMatrix P_t *ᵥ φ = ((-1 : ℝ) : ℂ) • φ := by
      have hz2 : z4ToComplex 2 = (-1 : ℂ) := by
        norm_num [z4ToComplex, Complex.I_sq]
      rw [hz2] at heig
      simpa using heig
    rw [expectation_of_mulVec_real_smul hnorm hm1]; rfl

lemma foldCAdd_diff_eq {n : ℕ} (pt : ParsedTerm n)
    (ns : List (Bool × Bool × Bool × Bool))
    {φ : QubitBasis n → ℂ} (hnorm : vecNormSq φ = 1)
    {thetaF : Fin 4}
    (heig : pauliStringMatrix pt.P *ᵥ φ = z4ToComplex thetaF • φ)
    (h02 : thetaF = 0 ∨ thetaF = 2) :
    let ns1 := mergeC ns pt.bsC
    let ns2 := foldCAdd (pt.negC == (thetaF == 2)) ns1 false
    nsDenom ns2 = nsDenom ns ∧
    ns2.length ≤ max ns.length pt.bsC.length + 1 ∧
    ((nsSp ns2 : ℝ) - (nsSm ns2 : ℝ)) =
      ((nsSp ns : ℝ) - (nsSm ns : ℝ)) +
        (pt.coeff : ℝ) * expectation (pauliStringMatrix pt.P) φ := by
  intro ns1 ns2
  rcases mergeC_spec ns pt.bsC with ⟨hd1, hsp1, hsm1, hc1, hlen1⟩
  change nsDenom ns1 = _ at hd1; change nsSp ns1 = _ at hsp1
  change nsSm ns1 = _ at hsm1; change nsC ns1 = _ at hc1; change ns1.length = _ at hlen1
  rcases foldCAdd_spec (pt.negC == (thetaF == 2)) ns1 false with ⟨hd2, hsp2, hsm2, hlen2⟩
  change nsDenom ns2 = _ at hd2; change nsSp ns2 = _ at hsp2
  change nsSm ns2 = _ at hsm2; change ns2.length ≤ _ at hlen2
  rw [hd1] at hd2; rw [hlen1] at hlen2
  rw [hsp1, hc1] at hsp2; rw [hsm1, hc1] at hsm2
  refine ⟨hd2, hlen2, ?_⟩
  rw [z4_zero_or_two_expectation hnorm heig h02]
  unfold ParsedTerm.coeff
  rcases h02 with rfl | rfl <;> cases hneg : pt.negC
  · have hb : ((false == ((0 : Fin 4) == 2))) = true := rfl
    have ht : ((0 : Fin 4) == 2) = false := rfl
    rw [hneg, hb] at hsp2 hsm2
    simp only [ht, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hsp2 hsm2 ⊢
    rw [hsp2, hsm2]; push_cast; ring
  · have hb : ((true == ((0 : Fin 4) == 2))) = false := rfl
    have ht : ((0 : Fin 4) == 2) = false := rfl
    rw [hneg, hb] at hsp2 hsm2
    simp only [ht, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hsp2 hsm2 ⊢
    rw [hsp2, hsm2]; push_cast; ring
  · have hb : ((false == ((2 : Fin 4) == 2))) = false := rfl
    have ht : ((2 : Fin 4) == 2) = true := rfl
    rw [hneg, hb] at hsp2 hsm2
    simp only [ht, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hsp2 hsm2 ⊢
    rw [hsp2, hsm2]; push_cast; ring
  · have hb : ((true == ((2 : Fin 4) == 2))) = true := rfl
    have ht : ((2 : Fin 4) == 2) = true := rfl
    rw [hneg, hb] at hsp2 hsm2
    simp only [ht, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at hsp2 hsm2 ⊢
    rw [hsp2, hsm2]; push_cast; ring

lemma p2OneTerm_sound {n : ℕ} (hn1 : 1 ≤ n)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (hnorm : vecNormSq (stabState g s) = 1)
    (hgen : ∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
      signComplex (s a) • stabState g s)
    (pt : ParsedTerm n) (restX : List PauliSym)
    (ns as : List (Bool × Bool × Bool × Bool))
    (haL0 : asAccL as = 0) (haR0 : asAccR as = 0)
    (cA : ℕ) (R_old P_old : PauliString n)
    (ws : List PauliWitSym)
    (hacc : AcceptsFrom
      (.p2TermChoice, pt.tokens ++ restX,
        nsWire ns ++ (.sliceEnd :: (asWire as ++
          (.mulEnd :: tableauWire g d s cA 0 R_old P_old))), []) ws) :
    ∃ (ns' : List (Bool × Bool × Bool × Bool)) (R_new : PauliString n) (ws' : List PauliWitSym),
      nsDenom ns' = nsDenom ns ∧
      ((nsSp ns' : ℝ) - (nsSm ns' : ℝ)) =
        ((nsSp ns : ℝ) - (nsSm ns : ℝ)) +
          (pt.coeff : ℝ) * expectation (pauliStringMatrix pt.P) (stabState g s) ∧
      AcceptsFrom
        (.p2TermChoice, restX,
          nsWire ns' ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s n 0 R_new pt.P))), []) ws' := by
  let tailAfterSep :=
    (if pt.negC then [.neg] else []) ++ pt.bsC.map .bit ++
      (.sep :: ((List.ofFn pt.P).map .pauli ++ (.sep :: restX)))
  have htok : pt.tokens ++ restX = .termSep :: tailAfterSep := by
    simp [ParsedTerm.tokens, tailAfterSep, List.append_assoc]
  rw [htok] at hacc
  let tab0 := tableauWire g d s cA 0 R_old P_old
  have htab0 : ∀ u ∈ tab0, isTabSym u = true := isTabSym_tableauWire g d s cA 0 R_old P_old
  have sChoice : DetStep
      (.p2TermChoice, .termSep :: tailAfterSep,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), [])
      .moreTerms
      (.p2LoadCSign, tailAfterSep,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), []) := by
    refine ⟨(by intro h; cases h), rfl, fun w' cfg2 ws2 hw h2 => ?_⟩
    cases w' with
    | moreTerms => exact (hw rfl).elim
    | noMoreTerms =>
        injection h2 with hcfg2
        rw [← hcfg2]
        intro hacc3
        have hbad := (phase3_exact (.termSep :: tailAfterSep) ns as tab0 htab0 haL0 haR0).1
          ws2 hacc3
        cases hbad.1
    | _ => cases h2
  rcases ((DetRun.cons sChoice (.nil _)).accepts_iff ws).mp hacc with ⟨ws1, _, hacc1⟩
  have hsign := detRun_p2LoadCSign pt.negC pt.bsC
    ((List.ofFn pt.P).map .pauli ++ (.sep :: restX))
    (nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0)))) []
  rcases (hsign.accepts_iff ws1).mp
    (by simpa [tailAfterSep, List.append_assoc] using hacc1) with ⟨ws2, _, hacc2⟩
  rcases (p2MergeC_exact pt.negC ((List.ofFn pt.P).map .pauli ++ (.sep :: restX))
    (asWire as ++ (.mulEnd :: tab0)) ns pt.bsC []).2 ws2 hacc2 with ⟨ws3, hacc3⟩
  simp only [List.append_nil] at hacc3
  let ns1 := mergeC ns pt.bsC
  have hload := (detRun_p2CopyAccToLoadP pt.negC
    ((List.ofFn pt.P).map .pauli ++ (.sep :: restX)) tab0 as
    (.sliceEnd :: (nsWire ns1).reverse)).trans
    (detRun_p2LoadP hn1 pt.negC g d s cA R_old P_old pt.P restX
      (.mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns1).reverse))))
  have hrev1 :
      ((PauliWireSym.mulEnd :: ((asWire as).reverse ++
        (.sliceEnd :: (nsWire ns1).reverse))).reverse ++
        tableauWire g d s 0 0 (pauliStringZero n) pt.P) =
      nsWire ns1 ++ (.sliceEnd :: (asWire as ++
        (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))) := by
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [hrev1] at hload
  rcases (hload.accepts_iff ws3).mp hacc3 with ⟨ws4, _, hacc4⟩
  cases ws4 with
  | nil => simp [acceptsFrom_nil_iff] at hacc4
  | cons wMode ws5 =>
      rcases (acceptsFrom_cons_iff _ wMode ws5).mp hacc4 with ⟨cfgM, hstM, haccM⟩
      cases wMode with
      | anti =>
          injection hstM with hcfgM
          rw [← hcfgM] at haccM
          rcases p2AntiLoop_sound hn1 pt.negC g d s pt.P restX ns1 as n 0 hn1 (Nat.add_zero n)
            false ws5 haccM with ⟨hcert, wsEnd, haccEnd⟩
          rcases hcert with hfalse | ⟨b, _, hb_anti⟩
          · cases hfalse
          · have hexp0 : expectation (pauliStringMatrix pt.P) (stabState g s) = 0 :=
              expectation_eq_zero_of_anticomm_eigenvec hb_anti
                (eigenvec_pm_of_signComplex (hgen b))
            rcases mergeC_spec ns pt.bsC with ⟨hd1, hsp1, hsm1, _, _⟩
            refine ⟨ns1, pauliStringZero n, wsEnd, hd1, ?_, haccEnd⟩
            rw [hsp1, hsm1, hexp0, mul_zero, add_zero]
      | comm =>
          injection hstM with hcfgM
          rw [← hcfgM] at haccM
          rcases p2CommLoop_sound hn1 pt.negC g d s pt.P restX ns1 as hgen n 0 hn1
            (Nat.add_zero n) 0 (pauliStringZero n) ws5 (pauliStringZero_eigen (stabState g s))
            haccM with ⟨R_n, thetaF, ws6, heigRn, h02, hacc6⟩
          let addPlus := (pt.negC == (thetaF == 2))
          rcases detRun_p2FoldC addPlus restX
            (asWire as ++ (.mulEnd :: tableauWire g d s n 0 R_n pt.P)) ns1 false [] with
            ⟨_, _, hrunFold⟩
          simp only [List.append_nil] at hrunFold
          have hpostFold := hrunFold.trans (detRun_p2CopyAccToCheckRP restX
            (tableauWire g d s n 0 R_n pt.P) as
            (.sliceEnd :: (nsWire (foldCAdd addPlus ns1 false)).reverse))
          rcases (hpostFold.accepts_iff ws6).mp hacc6 with ⟨ws7, _, hacc7⟩
          rcases (p2CheckRP_exact g d s R_n pt.P restX
            (.mulEnd :: ((asWire as).reverse ++
              (.sliceEnd :: (nsWire (foldCAdd addPlus ns1 false)).reverse)))).2 ws7 hacc7 with
            ⟨hRP, wsEnd, haccEnd⟩
          rw [hRP] at heigRn haccEnd
          let ns2 := foldCAdd addPlus ns1 false
          have hrev2 :
              ((PauliWireSym.mulEnd :: ((asWire as).reverse ++
                (.sliceEnd :: (nsWire ns2).reverse))).reverse ++
                tableauWire g d s n 0 pt.P pt.P) =
              nsWire ns2 ++ (.sliceEnd :: (asWire as ++
                (.mulEnd :: tableauWire g d s n 0 pt.P pt.P))) := by
            simp [List.reverse_cons, List.reverse_append, List.append_assoc]
          rw [hrev2] at haccEnd
          rcases foldCAdd_diff_eq pt ns hnorm heigRn h02 with ⟨hd2, _, hdiff⟩
          exact ⟨ns2, pt.P, wsEnd, hd2, hdiff, haccEnd⟩
      | _ => cases hstM

lemma p2OneTerm_complete {n : ℕ} (hn1 : 1 ≤ n)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (hg : PairwiseComm g)
    (hinj : Function.Injective (genProd g))
    (hnorm : vecNormSq (stabState g s) = 1)
    (hgen : ∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
      signComplex (s a) • stabState g s)
    (pt : ParsedTerm n) (restX : List PauliSym)
    (ns as : List (Bool × Bool × Bool × Bool))
    (cA : ℕ) (R_old P_old : PauliString n)
    (B : ℕ) (hB_n : n ≤ B) (hB_ns : ns.length ≤ B)
    (hB_as : as.length ≤ B) (hB_c : pt.bsC.length ≤ B) :
    ∃ (ns' : List (Bool × Bool × Bool × Bool)) (R_new : PauliString n) (ws : List PauliWitSym),
      ws.length ≤ 20 * (B + 1) ^ 3 ∧
      ns'.length ≤ B + 1 ∧
      nsDenom ns' = nsDenom ns ∧
      ((nsSp ns' : ℝ) - (nsSm ns' : ℝ)) =
        ((nsSp ns : ℝ) - (nsSm ns : ℝ)) +
          (pt.coeff : ℝ) * expectation (pauliStringMatrix pt.P) (stabState g s) ∧
      runWireSteps pauliWireSpec
        (.p2TermChoice, pt.tokens ++ restX,
          nsWire ns ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s cA 0 R_old P_old))), []) ws =
      some (.p2TermChoice, restX,
        nsWire ns' ++ (.sliceEnd :: (asWire as ++
          (.mulEnd :: tableauWire g d s n 0 R_new pt.P))), []) := by
  let tailAfterSep :=
    (if pt.negC then [.neg] else []) ++ pt.bsC.map .bit ++
      (.sep :: ((List.ofFn pt.P).map .pauli ++ (.sep :: restX)))
  have htok : pt.tokens ++ restX = .termSep :: tailAfterSep := by
    simp [ParsedTerm.tokens, tailAfterSep, List.append_assoc]
  let tab0 := tableauWire g d s cA 0 R_old P_old
  have hmore : runWireSteps pauliWireSpec
      (.p2TermChoice, .termSep :: tailAfterSep,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), [])
      [.moreTerms] =
      some (.p2LoadCSign, tailAfterSep,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), []) := rfl
  have hsign := (detRun_p2LoadCSign pt.negC pt.bsC
    ((List.ofFn pt.P).map .pauli ++ (.sep :: restX))
    (nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0)))) []).runWireSteps
  rcases (p2MergeC_exact pt.negC ((List.ofFn pt.P).map .pauli ++ (.sep :: restX))
    (asWire as ++ (.mulEnd :: tab0)) ns pt.bsC []).1 with ⟨wsMerge, hlenMerge, hrunMerge⟩
  simp only [List.append_nil] at hrunMerge
  let ns1 := mergeC ns pt.bsC
  rcases mergeC_spec ns pt.bsC with ⟨hd1, hsp1, hsm1, _, hlen1⟩
  change nsDenom ns1 = _ at hd1; change nsSp ns1 = _ at hsp1
  change nsSm ns1 = _ at hsm1; change ns1.length = _ at hlen1
  have hns1_le : ns1.length ≤ B := by rw [hlen1]; omega
  have hload := (detRun_p2CopyAccToLoadP pt.negC
    ((List.ofFn pt.P).map .pauli ++ (.sep :: restX)) tab0 as
    (.sliceEnd :: (nsWire ns1).reverse)).trans
    (detRun_p2LoadP hn1 pt.negC g d s cA R_old P_old pt.P restX
      (.mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns1).reverse))))
  have hrev1 :
      ((PauliWireSym.mulEnd :: ((asWire as).reverse ++
        (.sliceEnd :: (nsWire ns1).reverse))).reverse ++
        tableauWire g d s 0 0 (pauliStringZero n) pt.P) =
      nsWire ns1 ++ (.sliceEnd :: (asWire as ++
        (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))) := by
    simp [List.reverse_cons, List.reverse_append, List.append_assoc]
  rw [hrev1] at hload
  let wsLoad := (List.replicate as.length PauliWitSym.step ++ [.endSeg]) ++
    ((List.replicate n (List.replicate n .step ++ [.endSeg])).flatten ++ [.xSep, .flip])
  have hlenLoad : wsLoad.length = as.length + n * (n + 1) + 3 := by
    simp only [wsLoad, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, flatten_replicate_row_length]
    omega
  let wsPre := [.moreTerms] ++ [if pt.negC then .negSign else .step] ++ wsMerge ++ wsLoad
  have hrunPre : runWireSteps pauliWireSpec
      (.p2TermChoice, pt.tokens ++ restX,
        nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), []) wsPre =
      some (.p2ChooseMode pt.negC, restX,
        nsWire ns1 ++ (.sliceEnd :: (asWire as ++
          (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))), []) := by
    rw [htok]
    dsimp only [wsPre]
    rw [runWireSteps_append, runWireSteps_append, runWireSteps_append, hmore]; dsimp only
    have hsign' : runWireSteps pauliWireSpec
        (.p2LoadCSign, tailAfterSep,
          nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), [])
        [if pt.negC then .negSign else .step] =
        some (.p2MergeC pt.negC,
          pt.bsC.map .bit ++ (.sep :: ((List.ofFn pt.P).map .pauli ++ (.sep :: restX))),
          nsWire ns ++ (.sliceEnd :: (asWire as ++ (.mulEnd :: tab0))), []) := by
      simpa [tailAfterSep, List.append_assoc] using hsign
    rw [hsign']; dsimp only
    rw [hrunMerge]; dsimp only
    exact hload.runWireSteps
  have hlenPre : wsPre.length ≤ 3 * B + n * (n + 1) + 7 := by
    simp only [wsPre, List.length_append, List.length_cons, List.length_nil, hlenLoad]
    omega
  have hn2 : n ^ 2 ≤ B ^ 2 := Nat.pow_le_pow_left hB_n 2
  have hn3 : n ^ 3 ≤ B ^ 3 := Nat.pow_le_pow_left hB_n 3
  by_cases hall : ∀ a : Fin n, pauliCommutes pt.P (g a) = true
  · rcases Finset.mem_image.mp ((mem_image_genProd_iff_comm_all hg hinj pt.P).mpr hall) with
      ⟨mask, _, hmask⟩
    have h0_mask : (fun i : Fin n => mask i && decide (i.val < 0)) = fun _ => false := by
      funext i; simp
    have heig0 : pauliStringMatrix (genProd g (fun i => mask i && decide (i.val < 0))) *ᵥ
        stabState g s = z4ToComplex 0 • stabState g s := by
      rw [h0_mask, genProd_false]
      exact pauliStringZero_eigen (stabState g s)
    rcases p2CommLoop_complete hn1 pt.negC g d s pt.P restX ns1 as hnorm hgen mask hmask
      n 0 hn1 (Nat.add_zero n) 0 heig0 with ⟨thetaF, wsComm, hlenComm, heigPt, h02, hrunComm⟩
    rw [h0_mask, genProd_false] at hrunComm
    let addPlus := (pt.negC == (thetaF == 2))
    let ns2 := foldCAdd addPlus ns1 false
    rcases detRun_p2FoldC addPlus restX
      (asWire as ++ (.mulEnd :: tableauWire g d s n 0 pt.P pt.P)) ns1 false [] with
      ⟨wsFold, hlenFold, hrunFold⟩
    simp only [List.append_nil] at hrunFold
    have hcopyCheck := detRun_p2CopyAccToCheckRP restX
      (tableauWire g d s n 0 pt.P pt.P) as (.sliceEnd :: (nsWire ns2).reverse)
    have hcheck := (p2CheckRP_exact g d s pt.P pt.P restX
      (.mulEnd :: ((asWire as).reverse ++ (.sliceEnd :: (nsWire ns2).reverse)))).1 rfl
    have hrev2 :
        ((PauliWireSym.mulEnd :: ((asWire as).reverse ++
          (.sliceEnd :: (nsWire ns2).reverse))).reverse ++
          tableauWire g d s n 0 pt.P pt.P) =
        nsWire ns2 ++ (.sliceEnd :: (asWire as ++
          (.mulEnd :: tableauWire g d s n 0 pt.P pt.P))) := by
      simp [List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [hrev2] at hcheck
    let wsPost := wsFold ++ (List.replicate as.length PauliWitSym.step ++ [.endSeg]) ++
      ((List.replicate n (List.replicate n .step ++ [.endSeg])).flatten ++ [.flip])
    have hrunPost : runWireSteps pauliWireSpec
        (.p2FoldC addPlus false, restX,
          nsWire ns1 ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s n 0 pt.P pt.P))), []) wsPost =
        some (.p2TermChoice, restX,
          nsWire ns2 ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s n 0 pt.P pt.P))), []) :=
      ((hrunFold.trans hcopyCheck).trans hcheck).runWireSteps
    have hlenPost : wsPost.length ≤ 2 * B + n * (n + 1) + 4 := by
      simp only [wsPost, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil, flatten_replicate_row_length]
      omega
    have hlenCommB : wsComm.length ≤ n * (2 * B + n * (n + 1) + 4) := by
      calc wsComm.length ≤ n * (ns1.length + as.length + n * (n + 1) + 4) := hlenComm
        _ ≤ n * (2 * B + n * (n + 1) + 4) :=
            Nat.mul_le_mul_left n (by omega)
    rcases foldCAdd_diff_eq pt ns hnorm heigPt h02 with ⟨hd2, hlen2, hdiff⟩
    change ns2.length ≤ max ns.length pt.bsC.length + 1 at hlen2
    have hmax_le : max ns.length pt.bsC.length ≤ B := Nat.max_le.mpr ⟨hB_ns, hB_c⟩
    let wsTot := wsPre ++ [.comm] ++ wsComm ++ wsPost
    refine ⟨ns2, pt.P, wsTot, ?_, by omega, hd2, hdiff, ?_⟩
    · simp only [wsTot, List.length_append, List.length_cons, List.length_nil]
      nlinarith
    · dsimp only [wsTot]
      rw [runWireSteps_append, runWireSteps_append, runWireSteps_append, hrunPre]; dsimp only
      have hm : runWireSteps pauliWireSpec
          (.p2ChooseMode pt.negC, restX,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))), [])
          [.comm] =
          some (.p2CommStart pt.negC 0, restX,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))), []) := rfl
      rw [hm]; dsimp only
      rw [hrunComm]; dsimp only
      exact hrunPost
  · push Not at hall
    rcases hall with ⟨a₀, hne_true⟩
    have hanti₀ : pauliCommutes pt.P (g a₀) = false := Bool.eq_false_iff.mpr hne_true
    rcases p2AntiLoop_complete hn1 pt.negC g d s pt.P restX ns1 as a₀ hanti₀
      n 0 hn1 (Nat.add_zero n) false (fun h => by omega) with ⟨wsAnti, hlenAnti, hrunAnti⟩
    have hlenAntiB : wsAnti.length ≤ n * (2 * B + n * (n + 1) + 4) := by
      calc wsAnti.length ≤ n * (ns1.length + as.length + n * (n + 1) + 4) := hlenAnti
        _ ≤ n * (2 * B + n * (n + 1) + 4) :=
            Nat.mul_le_mul_left n (by omega)
    have hexp0 : expectation (pauliStringMatrix pt.P) (stabState g s) = 0 :=
      expectation_eq_zero_of_anticomm_eigenvec hanti₀
        (eigenvec_pm_of_signComplex (hgen a₀))
    let wsTot := wsPre ++ [.anti] ++ wsAnti
    refine ⟨ns1, pauliStringZero n, wsTot, ?_, by omega, hd1, ?_, ?_⟩
    · simp only [wsTot, List.length_append, List.length_cons, List.length_nil]
      nlinarith
    · rw [hsp1, hsm1, hexp0, mul_zero, add_zero]
    · dsimp only [wsTot]
      rw [runWireSteps_append, runWireSteps_append, hrunPre]; dsimp only
      have hm : runWireSteps pauliWireSpec
          (.p2ChooseMode pt.negC, restX,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))), [])
          [.anti] =
          some (.p2AntiStart pt.negC false, restX,
            nsWire ns1 ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s 0 0 (pauliStringZero n) pt.P))), []) := rfl
      rw [hm]; exact hrunAnti

theorem phase2_sound {n : ℕ} (hn1 : 1 ≤ n)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (hnorm : vecNormSq (stabState g s) = 1)
    (hgen : ∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
      signComplex (s a) • stabState g s)
    (as : List (Bool × Bool × Bool × Bool))
    (haL0 : asAccL as = 0) (haR0 : asAccR as = 0) :
    ∀ (pts : List (ParsedTerm n))
      (ns : List (Bool × Bool × Bool × Bool))
      (cA : ℕ) (R_old P_old : PauliString n)
      (ws : List PauliWitSym),
      AcceptsFrom
        (.p2TermChoice, pts.flatMap ParsedTerm.tokens,
          nsWire ns ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s cA 0 R_old P_old))), []) ws →
      ∃ (nsF : List (Bool × Bool × Bool × Bool))
        (cAF : ℕ) (RF PF : PauliString n) (ws3 : List PauliWitSym),
        nsDenom nsF = nsDenom ns ∧
        ((nsSp nsF : ℝ) - (nsSm nsF : ℝ)) =
          ((nsSp ns : ℝ) - (nsSm ns : ℝ)) +
            ((pts.map ParsedTerm.toTerm).map fun t =>
              (t.1 : ℝ) * expectation (pauliStringMatrix t.2) (stabState g s)).sum ∧
        AcceptsFrom
          (.p3StripSlices false, [],
            nsWire nsF ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s cAF 0 RF PF))), []) ws3
  | [], ns, cA, R_old, P_old, ws, hacc => by
      have sNo : DetStep
          (.p2TermChoice, [],
            nsWire ns ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s cA 0 R_old P_old))), [])
          .noMoreTerms
          (.p3StripSlices false, [],
            nsWire ns ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s cA 0 R_old P_old))), []) :=
        detStep_of_unique (by intro h; cases h) rfl fun w' hw => by
          cases w' <;> first | exact (hw rfl).elim | rfl
      rcases ((DetRun.cons sNo (.nil _)).accepts_iff ws).mp
        (by simpa using hacc) with ⟨ws3, _, hacc3⟩
      exact ⟨ns, cA, R_old, P_old, ws3, rfl, by simp, hacc3⟩
  | pt :: rs, ns, cA, R_old, P_old, ws, hacc => by
      simp only [List.flatMap_cons] at hacc
      rcases p2OneTerm_sound hn1 g d s hnorm hgen pt (rs.flatMap ParsedTerm.tokens)
        ns as haL0 haR0 cA R_old P_old ws hacc with ⟨ns1, R1, ws1, hd1, hdiff1, hacc1⟩
      rcases phase2_sound hn1 g d s hnorm hgen as haL0 haR0 rs ns1 n R1 pt.P ws1 hacc1 with
        ⟨nsF, cAF, RF, PF, ws3, hdF, hdiffF, hacc3⟩
      refine ⟨nsF, cAF, RF, PF, ws3, hdF.trans hd1, ?_, hacc3⟩
      simp only [List.map_cons, List.sum_cons, ParsedTerm.toTerm]
      linarith

theorem phase2_complete {n : ℕ} (hn1 : 1 ≤ n)
    (g d : Fin n → PauliString n) (s : Fin n → Bool)
    (hg : PairwiseComm g)
    (hinj : Function.Injective (genProd g))
    (hnorm : vecNormSq (stabState g s) = 1)
    (hgen : ∀ a : Fin n, pauliStringMatrix (g a) *ᵥ stabState g s =
      signComplex (s a) • stabState g s)
    (as : List (Bool × Bool × Bool × Bool)) :
    ∀ (pts : List (ParsedTerm n))
      (ns : List (Bool × Bool × Bool × Bool))
      (cA : ℕ) (R_old P_old : PauliString n)
      (B : ℕ),
      n ≤ B → ns.length ≤ B → as.length ≤ B →
      (∀ pt ∈ pts, pt.bsC.length ≤ B) →
      ∃ (nsF : List (Bool × Bool × Bool × Bool))
        (cAF : ℕ) (RF PF : PauliString n) (ws2 : List PauliWitSym),
        ws2.length ≤ pts.length * (20 * (B + pts.length + 1) ^ 3) + 1 ∧
        nsF.length ≤ B + pts.length ∧
        nsDenom nsF = nsDenom ns ∧
        ((nsSp nsF : ℝ) - (nsSm nsF : ℝ)) =
          ((nsSp ns : ℝ) - (nsSm ns : ℝ)) +
            ((pts.map ParsedTerm.toTerm).map fun t =>
              (t.1 : ℝ) * expectation (pauliStringMatrix t.2) (stabState g s)).sum ∧
        runWireSteps pauliWireSpec
          (.p2TermChoice, pts.flatMap ParsedTerm.tokens,
            nsWire ns ++ (.sliceEnd :: (asWire as ++
              (.mulEnd :: tableauWire g d s cA 0 R_old P_old))), []) ws2 =
        some (.p3StripSlices false, [],
          nsWire nsF ++ (.sliceEnd :: (asWire as ++
            (.mulEnd :: tableauWire g d s cAF 0 RF PF))), [])
  | [], ns, cA, R_old, P_old, B, _, hB_ns, _, _ =>
      ⟨ns, cA, R_old, P_old, [.noMoreTerms], by simp, by simpa using hB_ns, rfl,
        by simp, rfl⟩
  | pt :: rs, ns, cA, R_old, P_old, B, hB_n, hB_ns, hB_as, hall_c => by
      have hc0 : pt.bsC.length ≤ B := hall_c pt (List.mem_cons_self ..)
      rcases p2OneTerm_complete hn1 g d s hg hinj hnorm hgen pt (rs.flatMap ParsedTerm.tokens)
        ns as cA R_old P_old B hB_n hB_ns hB_as hc0 with
        ⟨ns1, R1, ws1, hlen1, hns1, hd1, hdiff1, hrun1⟩
      rcases phase2_complete hn1 g d s hg hinj hnorm hgen as rs ns1 n R1 pt.P (B + 1)
        (by omega) hns1 (by omega)
        (fun pt' hm => Nat.le_succ_of_le (hall_c pt' (List.mem_cons_of_mem pt hm))) with
        ⟨nsF, cAF, RF, PF, wsR, hlenR, hnsF, hdF, hdiffF, hrunR⟩
      have hM_eq : B + 1 + rs.length = B + (pt :: rs).length := by
        simp only [List.length_cons]; omega
      rw [hM_eq] at hlenR hnsF
      have hcube_mono : (B + 1) ^ 3 ≤ (B + (pt :: rs).length + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      refine ⟨nsF, cAF, RF, PF, ws1 ++ wsR, ?_, hnsF, hdF.trans hd1, ?_, ?_⟩
      · calc (ws1 ++ wsR).length
            = ws1.length + wsR.length := List.length_append ..
          _ ≤ 20 * (B + (pt :: rs).length + 1) ^ 3 +
                (rs.length * (20 * (B + (pt :: rs).length + 1) ^ 3) + 1) :=
              Nat.add_le_add (le_trans hlen1 (Nat.mul_le_mul_left 20 hcube_mono)) hlenR
          _ = (pt :: rs).length * (20 * (B + (pt :: rs).length + 1) ^ 3) + 1 := by
              simp only [List.length_cons]; ring
      · simp only [List.map_cons, List.sum_cons, ParsedTerm.toTerm]
        linarith
      · simp only [List.flatMap_cons]
        rw [runWireSteps_append, hrun1]; exact hrunR

lemma nat_ineq_iff_expectation_gt {D Sp Sm Qn Qd : ℕ} {q : ℚ} {expH : ℝ}
    (hD : 1 ≤ D) (hQd : 1 ≤ Qd) (hQn : Qd < Qn)
    (hq : q = (Qn : ℚ) / (Qd : ℚ))
    (hexp : expH = ((Sp : ℝ) - (Sm : ℝ)) / (D : ℝ)) :
    (Sm + D) * Qn < Sp * Qn + D * Qd ↔ 1 - 1 / (q : ℝ) < expH := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hD)
  have hQdR : (0 : ℝ) < (Qd : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hQd)
  have hQnR : (0 : ℝ) < (Qn : ℝ) := by
    exact_mod_cast (lt_trans (lt_of_lt_of_le zero_lt_one hQd) hQn)
  have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hDR
  have hQn_ne : (Qn : ℝ) ≠ 0 := ne_of_gt hQnR
  have hqR : (q : ℝ) = (Qn : ℝ) / (Qd : ℝ) := by
    rw [hq]; push_cast; rfl
  have h1q : 1 / (q : ℝ) = (Qd : ℝ) / (Qn : ℝ) := by
    rw [hqR, one_div_div]
  have hnat_iff :
      (Sm + D) * Qn < Sp * Qn + D * Qd ↔
        ((Sm : ℝ) + (D : ℝ)) * (Qn : ℝ) < (Sp : ℝ) * (Qn : ℝ) + (D : ℝ) * (Qd : ℝ) := by
    rw [← @Nat.cast_lt ℝ]
    push_cast
    rfl
  rw [hnat_iff, h1q, hexp]
  have hDQn_pos : (0 : ℝ) < (D : ℝ) * (Qn : ℝ) := mul_pos hDR hQnR
  have hL_id : (1 - (Qd : ℝ) / (Qn : ℝ)) * ((D : ℝ) * (Qn : ℝ)) =
      (D : ℝ) * (Qn : ℝ) - (D : ℝ) * (Qd : ℝ) := by
    have hc : ((Qd : ℝ) / (Qn : ℝ)) * (Qn : ℝ) = (Qd : ℝ) := div_mul_cancel₀ _ hQn_ne
    calc (1 - (Qd : ℝ) / (Qn : ℝ)) * ((D : ℝ) * (Qn : ℝ))
        = (D : ℝ) * (Qn : ℝ) - (D : ℝ) * (((Qd : ℝ) / (Qn : ℝ)) * (Qn : ℝ)) := by ring
      _ = (D : ℝ) * (Qn : ℝ) - (D : ℝ) * (Qd : ℝ) := by rw [hc]
  have hR_id : (((Sp : ℝ) - (Sm : ℝ)) / (D : ℝ)) * ((D : ℝ) * (Qn : ℝ)) =
      ((Sp : ℝ) - (Sm : ℝ)) * (Qn : ℝ) := by
    have hc : (((Sp : ℝ) - (Sm : ℝ)) / (D : ℝ)) * (D : ℝ) = (Sp : ℝ) - (Sm : ℝ) :=
      div_mul_cancel₀ _ hD_ne
    calc (((Sp : ℝ) - (Sm : ℝ)) / (D : ℝ)) * ((D : ℝ) * (Qn : ℝ))
        = ((((Sp : ℝ) - (Sm : ℝ)) / (D : ℝ)) * (D : ℝ)) * (Qn : ℝ) := by ring
      _ = ((Sp : ℝ) - (Sm : ℝ)) * (Qn : ℝ) := by rw [hc]
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hmul := mul_le_mul_of_nonneg_right hnot (le_of_lt hDQn_pos)
    rw [hL_id, hR_id] at hmul
    linarith
  · intro hlt
    have hmul := mul_lt_mul_of_pos_right hlt hDQn_pos
    rw [hL_id, hR_id] at hmul
    linarith

/-- Polynomial witness-length bound `1000 X⁴ + 1500 X³ + 1000 X² + 1000 X + 1000` for the
uniform `FinTM2` verifier deciding `HighCompletenessPauliPromise`. -/
noncomputable def pauliWitPoly : Polynomial ℕ :=
  Polynomial.C 1000 * Polynomial.X ^ 4 +
    Polynomial.C 1500 * Polynomial.X ^ 3 +
    Polynomial.C 1000 * Polynomial.X ^ 2 +
    Polynomial.C 1000 * Polynomial.X +
    Polynomial.C 1000

lemma pauliWitPoly_bound {N l1 l2 l3 : ℕ}
    (h1 : l1 ≤ 10 * N ^ 4 + 30 * N ^ 3 + 30 * N ^ 2 + 30 * N + 30)
    (h2 : l2 ≤ N * (20 * (2 * N + 1) ^ 3) + 1)
    (h3 : l3 ≤ (N * (N + 1) + 3 * N + 10) * (7 * N + 10)) :
    5 * (l1 + l2 + l3) ≤ pauliWitPoly.eval N := by
  simp only [pauliWitPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  have h2' : N * (20 * (2 * N + 1) ^ 3) + 1 =
      160 * N ^ 4 + 240 * N ^ 3 + 120 * N ^ 2 + 20 * N + 1 := by ring
  have h3' : (N * (N + 1) + 3 * N + 10) * (7 * N + 10) =
      7 * N ^ 3 + 38 * N ^ 2 + 110 * N + 100 := by ring
  rw [h2'] at h2
  rw [h3'] at h3
  omega

/-- **Proof of Claim 2 (`Claim.highCompletenessPauliPromise_in_promiseNP`):**
Every `I : PauliSumInstance` round-trips losslessly through `decodePauliSumInstance`, and
`HighCompletenessPauliPromise` belongs to uniform `PromiseNP` (`PromiseInNP`). -/
public theorem highCompletenessPauliPromise_in_promiseNP_proof :
    Claim.highCompletenessPauliPromise_in_promiseNP := by
  refine ⟨decodePauliSumInstance_encodePauliSumInstance, ?_⟩
  let V : List PauliSym × List Bool → Bool := evalWireVerifier pauliWireSpec
  let L : Language PauliSym :=
    { s | ∃ wb : List Bool, wb.length ≤ pauliWitPoly.eval s.length ∧ V (s, wb) = true }
  have hL_NP : InNP L :=
    ⟨pauliWitPoly, V, fun _ => Iff.rfl, ⟨wireStreamComputableInPolyTime pauliWireSpec⟩⟩
  refine ⟨L, hL_NP, ?_, ?_⟩
  · -- YES completeness: every `s ∈ HighCompletenessPauliPromise.yes` is accepted by `L`.
    rintro s ⟨I, hdec, hval, hyes⟩
    rcases parse_valid_instance hdec hval with ⟨P⟩
    rcases hval with ⟨hn1, hden1, hq1, hqp, hspec, hgap⟩
    have hH : I.toMatrix.IsHermitian := hspec.1
    have hq_pos : (0 : ℝ) < (I.q : ℝ) := by exact_mod_cast (lt_trans zero_lt_one hq1)
    have hp_pos : (0 : ℝ) < (I.p : ℝ) := lt_trans hq_pos (by exact_mod_cast hqp)
    let ε : ℝ := 1 / (I.p : ℝ)
    let δ₁ : ℝ := max 0 (pauliOneNorm I.toMatrix - 1)
    have hε : 0 ≤ ε := le_of_lt (one_div_pos.mpr hp_pos)
    have hδ : 0 ≤ δ₁ := le_max_left 0 _
    have hnorm1 : pauliOneNorm I.toMatrix ≤ 1 + δ₁ := by
      have hle : pauliOneNorm I.toMatrix - 1 ≤ δ₁ := le_max_right 0 _
      linarith
    rcases exists_stabilizer_tableau_rounding hH hε hδ hnorm1 hyes with
      ⟨g, sSign, d, hg, hgd, _, hround⟩
    have hexp_gt : 1 - 1 / (I.q : ℝ) < expectation I.toMatrix (stabState g sSign) := by
      have hgap' : (2 + Real.sqrt 2) * ε + (1 + Real.sqrt 2) * δ₁ < 1 / (I.q : ℝ) := by
        simpa [ε, δ₁, div_eq_mul_inv] using hgap
      linarith
    have hinj : Function.Injective (genProd g) := injective_genProd_of_destabilizers g d hgd
    rcases stabState_spec hg hinj sSign with ⟨hnorm, _, hgen, _⟩
    rcases phase1_complete P g d sSign hg hgd with ⟨ws1, hlen1, hrun1⟩
    rcases decodePauliTerms_parsed s.length P.r4 I.terms P.hterms with ⟨pts, hr4, hpts_map⟩
    rcases parsedTerms_length_bounds pts with ⟨hpts_len0, hpts_c0⟩
    have hr4_le : P.r4.length ≤ s.length := by
      have := congrArg List.length P.hs_eq
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map]
        at this
      omega
    have hparts_le :
        I.n + P.bsD.length + P.bsQN.length + P.bsQD.length ≤ s.length := by
      have := congrArg List.length P.hs_eq
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_map]
        at this
      omega
    rw [← hr4] at hpts_len0 hpts_c0
    have hpts_len : pts.length ≤ s.length := le_trans hpts_len0 hr4_le
    let ns0 := initNs P.bsD
    let as0 := mergeQd P.bsQD P.bsQN
    rcases initNs_spec P.bsD with ⟨hd0, hsp0, hsm0, hns0_len⟩
    change nsDenom ns0 = _ at hd0; change nsSp ns0 = _ at hsp0
    change nsSm ns0 = _ at hsm0; change ns0.length = _ at hns0_len
    rcases mergeQd_spec P.bsQD P.bsQN with ⟨hqn0, hqd0, haL0, haR0, has0_len⟩
    change asQn as0 = _ at hqn0; change asQd as0 = _ at hqd0
    change asAccL as0 = _ at haL0; change asAccR as0 = _ at haR0
    change as0.length ≤ P.bsQD.length + P.bsQN.length at has0_len
    rcases phase2_complete hn1 g d sSign hg hinj hnorm hgen as0 pts ns0
      I.n (pauliStringZero I.n) (pauliStringZero I.n) s.length
      (by omega) (by omega) (by omega)
      (fun pt hm => le_trans (hpts_c0 pt hm) hr4_le) with
      ⟨nsF, cAF, RF, PF, ws2, hlen2, hnsF_len, hdF, hdiffF, hrun2⟩
    rw [← hr4] at hrun2
    have hdF_eq : nsDenom nsF = I.denom := by
      rw [hdF, hd0, P.hdenom_eq]
    have hexp_eq :
        expectation I.toMatrix (stabState g sSign) =
          ((nsSp nsF : ℝ) - (nsSm nsF : ℝ)) / (nsDenom nsF : ℝ) := by
      rw [expectation_toMatrix, hdF_eq, hdiffF, hpts_map, hsp0, hsm0]
      simp [div_eq_inv_mul]
    have hnat_lt :
        (nsSm nsF + nsDenom nsF) * asQn as0 < nsSp nsF * asQn as0 + nsDenom nsF * asQd as0 := by
      refine (nat_ineq_iff_expectation_gt (hdF_eq ▸ hden1) (hqd0 ▸ P.hqd_ge)
        (by rw [hqd0, hqn0]; exact P.hqd_lt_qn)
        (by rw [hqn0, hqd0]; exact P.hq_eq) hexp_eq).mpr hexp_gt
    let tabF := tableauWire g d sSign cAF 0 RF PF
    have htabF : ∀ u ∈ tabF, isTabSym u = true := isTabSym_tableauWire g d sSign cAF 0 RF PF
    have htabF_len : tabF.length = I.n * (I.n + 1) := tableauWire_length g d sSign cAF 0 RF PF
    rcases (phase3_exact [] nsF as0 tabF htabF haL0 haR0).2 ⟨rfl, hnat_lt⟩ with
      ⟨ws3, hlen3, hacc3⟩
    let wsTot := ws1 ++ ws2 ++ ws3
    have haccTot : AcceptsFrom (.p1Unary true, s, [], []) wsTot := by
      have h12 : runWireSteps pauliWireSpec (.p1Unary true, s, [], []) (ws1 ++ ws2) =
          some (.p3StripSlices false, [],
            nsWire nsF ++ (.sliceEnd :: (asWire as0 ++ (.mulEnd :: tabF))), []) := by
        rw [runWireSteps_append, hrun1]; exact hrun2
      exact acceptsFrom_of_runWireSteps h12 hacc3
    let wb := encode5Bits encPauliWit wsTot
    refine ⟨wb, ?_, ?_⟩
    · have hwb_len : wb.length = 5 * (ws1.length + ws2.length + ws3.length) := by
        simp only [wb, wsTot, encode5Bits_length, List.length_append]
      let N := s.length
      have hN_n : I.n ≤ N := by omega
      have hN_as : as0.length ≤ N := by omega
      have hN_nsF : nsF.length ≤ 2 * N := by omega
      have hN_tab : tabF.length ≤ N * (N + 1) := by
        rw [htabF_len]
        exact Nat.mul_le_mul hN_n (Nat.add_le_add_right hN_n 1)
      have hcube_le : (N + pts.length + 1) ^ 3 ≤ (2 * N + 1) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      have hlen2_N : ws2.length ≤ N * (20 * (2 * N + 1) ^ 3) + 1 := by
        calc ws2.length ≤ pts.length * (20 * (N + pts.length + 1) ^ 3) + 1 := hlen2
          _ ≤ N * (20 * (2 * N + 1) ^ 3) + 1 := by
              have hm : pts.length * (20 * (N + pts.length + 1) ^ 3) ≤
                  N * (20 * (2 * N + 1) ^ 3) :=
                Nat.mul_le_mul hpts_len (Nat.mul_le_mul_left 20 hcube_le)
              omega
      have hlen3_N : ws3.length ≤ (N * (N + 1) + 3 * N + 10) * (7 * N + 10) := by
        calc ws3.length ≤ (nsF.length + as0.length + tabF.length + 10) *
              (3 * nsF.length + as0.length + 10) := hlen3
          _ ≤ (N * (N + 1) + 3 * N + 10) * (7 * N + 10) :=
              Nat.mul_le_mul (by omega) (by omega)
      rw [hwb_len]
      exact pauliWitPoly_bound hlen1 hlen2_N hlen3_N
    · change evalWireVerifier pauliWireSpec (s, wb) = true
      have hdec5 : decode5Bits pauliWireSpec.decWit wb = some wsTot :=
        decode5Bits_encode5Bits encPauliWit decPauliWit decPauliWit_encPauliWit wsTot
      simp only [evalWireVerifier, hdec5]
      exact (runWireEngine_iff_runWireSteps pauliWireSpec wsTot (.p1Unary true) s [] []).mpr haccTot
  · -- NO soundness: `Disjoint HighCompletenessPauliPromise.no L`.
    refine Set.disjoint_left.mpr ?_
    rintro s ⟨I, hdec, hval, hno⟩ ⟨wb, _, heval⟩
    change evalWireVerifier pauliWireSpec (s, wb) = true at heval
    unfold evalWireVerifier at heval
    cases hdec5 : decode5Bits pauliWireSpec.decWit wb with
    | none => rw [hdec5] at heval; cases heval
    | some ws =>
        rw [hdec5] at heval
        dsimp only at heval
        have hacc : AcceptsFrom (.p1Unary true, s, [], []) ws :=
          (runWireEngine_iff_runWireSteps pauliWireSpec ws (.p1Unary true) s [] []).mp heval
        rcases parse_valid_instance hdec hval with ⟨P⟩
        rcases hval with ⟨hn1, hden1, _, _, _, _⟩
        rcases phase1_sound P ws hacc with ⟨g, d, sSign, wsH, hg, hgd, haccH⟩
        have hinj : Function.Injective (genProd g) := injective_genProd_of_destabilizers g d hgd
        rcases stabState_spec hg hinj sSign with ⟨hnorm, _, hgen, _⟩
        rcases decodePauliTerms_parsed s.length P.r4 I.terms P.hterms with ⟨pts, hr4, hpts_map⟩
        rw [hr4] at haccH
        let ns0 := initNs P.bsD
        let as0 := mergeQd P.bsQD P.bsQN
        rcases initNs_spec P.bsD with ⟨hd0, hsp0, hsm0, _⟩
        change nsDenom ns0 = _ at hd0; change nsSp ns0 = _ at hsp0; change nsSm ns0 = _ at hsm0
        rcases mergeQd_spec P.bsQD P.bsQN with ⟨hqn0, hqd0, haL0, haR0, _⟩
        change asQn as0 = _ at hqn0; change asQd as0 = _ at hqd0
        change asAccL as0 = _ at haL0; change asAccR as0 = _ at haR0
        rcases phase2_sound hn1 g d sSign hnorm hgen as0 haL0 haR0 pts ns0
          I.n (pauliStringZero I.n) (pauliStringZero I.n) wsH haccH with
          ⟨nsF, cAF, RF, PF, ws3, hdF, hdiffF, hacc3⟩
        let tabF := tableauWire g d sSign cAF 0 RF PF
        have htabF : ∀ u ∈ tabF, isTabSym u = true := isTabSym_tableauWire g d sSign cAF 0 RF PF
        have hnat_lt := ((phase3_exact [] nsF as0 tabF htabF haL0 haR0).1 ws3 hacc3).2
        have hdF_eq : nsDenom nsF = I.denom := by
          rw [hdF, hd0, P.hdenom_eq]
        have hexp_eq :
            expectation I.toMatrix (stabState g sSign) =
              ((nsSp nsF : ℝ) - (nsSm nsF : ℝ)) / (nsDenom nsF : ℝ) := by
          rw [expectation_toMatrix, hdF_eq, hdiffF, hpts_map, hsp0, hsm0]
          simp [div_eq_inv_mul]
        have hexp_gt : 1 - 1 / (I.q : ℝ) < expectation I.toMatrix (stabState g sSign) :=
          (nat_ineq_iff_expectation_gt (hdF_eq ▸ hden1) (hqd0 ▸ P.hqd_ge)
            (by rw [hqd0, hqn0]; exact P.hqd_lt_qn)
            (by rw [hqn0, hqd0]; exact P.hq_eq) hexp_eq).mp hnat_lt
        have hexp_le := hno (stabState g sSign) hnorm
        linarith

end TruthMines.Results.PauliOneNormAmplification
