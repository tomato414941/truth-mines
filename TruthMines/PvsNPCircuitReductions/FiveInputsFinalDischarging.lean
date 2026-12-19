import TruthMines.PvsNPCircuitReductions.FiveInputsDischarging

/-!
# Impulse-Canonical Live-Wire Deduplication, Degree Bounds, and Final Discharging Foundation

Develops the empty-bank (`R = ∅`) impulse-canonical normal form and local degree/polarity
eliminations on top of `FiveInputsDischarging`:

1. **Base-Wire Impulse Rerouting (`rerouteBasePin`, `rerouteZeroImpulseLive_emptyBank_psi_le`,
   `rerouteDupImpulseLive_emptyBank_psi_le`)**:
   reroutes any live auxiliary wire `src ∈ S.liveVars ∩ S.auxVars` whose homogeneous parameter
   impulse `S.wireImpulse src` vanishes or coincides with another live base wire `dst ∈ S.liveVars`,
   preserving `ComputesOnPairs f`, `eqRowSpace`, and `fullMeasure`, strictly decreasing
   `auxLiveMeasure(S) = (S.liveVars ∩ S.auxVars).card`, and satisfying
   `S'.psiPotential ∅ ≤ S.psiPotential ∅`.
2. **Unit-Support Live Auxiliary Exchange (`swapUnitSupportLiveAux_emptyBank_psi_eq`) &
   Impulse-Canonical Saturation (`IsImpulseCanonicalReduced`,
   `exists_impulseCanonicalReduced_descendant`)**:
   combines `IsPsiCleanReduced ∅ f`, zero/duplicate impulse rerouting, and `swapParamAux` on
   unit-support live auxiliary wires under the well-founded lexicographic measure
   `(S.fullMeasure, S.auxLiveMeasure)` so that `S.wireImpulse` is non-zero and injective on
   `S.liveVars` and every `a ∈ S.liveVars ∩ S.auxVars` has `2 ≤ (S.wireImpulse a).support.card`.
3. **Both-Active Degree/Polarity & Unpaired Minimal-Degree Discharging Steps
   (`bothActive_deg_ge_three_emptyBank_psi_step`,
   `bothActive_zeroAnnihilates_minimal_emptyBank_psi_step`,
   `unpairedLive_deg_ge_five_emptyBank_psi_step`,
   `unpairedLive_three_minimal_emptyBank_psi_step`)**:
   eliminates every both-active paired wire of gate out-degree `≥ 3`, every both-active paired wire
   of gate out-degree `2` with a `0`-annihilated minimal gate, every unpaired-dependent live wire of
   gate out-degree `≥ 5`, and (by pigeonhole over `c ∈ {0, 1}`) every unpaired-dependent live wire
   incident to `≥ 3` minimal gates.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

local instance instFactPrimeTwoFinal : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace FairSemiCircuit

/-! ## Section A: Base-Wire Pin Rerouting (`rerouteBasePin`) -/

/-- Number of live auxiliary wires `|S.liveVars ∩ S.auxVars|`, used as the secondary lexicographic
measure alongside `S.fullMeasure` for impulse-canonical deduplication. -/
noncomputable def auxLiveMeasure {n : ℕ} (S : FairSemiCircuit n) : ℕ :=
  (S.liveVars ∩ S.auxVars).card

/-- Reroutes all gate-input and output occurrences of a base wire `src` to `(target, offset)` where
`target` is either `none` (constant `0`) or `some dst` with `dst ∈ S.params ∪ S.auxVars`, leaving
all parameters, pairs, auxiliary equations, and gate IDs unchanged. -/
def rerouteBasePin {n : ℕ} (S : FairSemiCircuit n)
    (src : ℕ) (target : Option ℕ) (offset : ZMod 2)
    (htarget : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars) : FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := fun g => rerouteSemiGate src target offset (S.gates g)
  topo := S.topo
  output := rerouteSemiOutput src target offset S.output
  phiConst := S.phiConst
  phiCoeff := S.phiCoeff
  disj_params_aux := S.disj_params_aux
  disj_params_gates := S.disj_params_gates
  disj_aux_gates := S.disj_aux_gates
  paired_sub := S.paired_sub
  partner_mem := S.partner_mem
  partner_invol := S.partner_invol
  partner_ne := S.partner_ne
  eq_card := S.eq_card
  eqTerms_sub := S.eqTerms_sub
  eqTerms_card := S.eqTerms_card
  homog_uniq := S.homog_uniq
  gate_left_valid := by
    intro g hg v hv
    dsimp only [rerouteSemiGate] at hv
    by_cases hEq : (S.gates g).left = some src
    · simp only [hEq, ↓reduceIte] at hv
      have hvb : v ∈ S.params ∪ S.auxVars := htarget v hv
      refine ⟨Finset.mem_union_left _ hvb, fun hvg => ?_⟩
      rcases Finset.mem_union.mp hvb with hvp | hva
      · exact (Finset.disjoint_left.mp S.disj_params_gates hvp hvg).elim
      · exact (Finset.disjoint_left.mp S.disj_aux_gates hva hvg).elim
    · simp only [hEq, ↓reduceIte] at hv
      exact S.gate_left_valid g hg v hv
  gate_right_valid := by
    intro g hg v hv
    dsimp only [rerouteSemiGate] at hv
    by_cases hEq : (S.gates g).right = some src
    · simp only [hEq, ↓reduceIte] at hv
      have hvb : v ∈ S.params ∪ S.auxVars := htarget v hv
      refine ⟨Finset.mem_union_left _ hvb, fun hvg => ?_⟩
      rcases Finset.mem_union.mp hvb with hvp | hva
      · exact (Finset.disjoint_left.mp S.disj_params_gates hvp hvg).elim
      · exact (Finset.disjoint_left.mp S.disj_aux_gates hva hvg).elim
    · simp only [hEq, ↓reduceIte] at hv
      exact S.gate_right_valid g hg v hv
  output_valid := by
    intro v hv
    dsimp only [rerouteSemiOutput] at hv
    by_cases hEq : S.output.wire = some src
    · simp only [hEq, ↓reduceIte] at hv
      exact Finset.mem_union_left _ (htarget v hv)
    · simp only [hEq, ↓reduceIte] at hv
      exact S.output_valid v hv
  phi_inj := S.phi_inj

lemma evalVar_rerouteBasePin_base {n : ℕ} (S : FairSemiCircuit n)
    (src : ℕ) (target : Option ℕ) (offset : ZMod 2)
    (htarget : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars)
    (u : ℕ → ZMod 2) {z : ℕ} (hz : z ∈ S.params ∪ S.auxVars) :
    (S.rerouteBasePin src target offset htarget).evalVar u z = S.evalVar u z := by
  let S' := S.rerouteBasePin src target offset htarget
  have hsolve : S'.solveAux u = S.solveAux u := rfl
  rcases Finset.mem_union.mp hz with hzp | hza
  · rw [S'.evalVar_param u hzp, S.evalVar_param u hzp]
  · rw [S'.evalVar_aux u hza, S.evalVar_aux u hza, hsolve]

lemma evalOpt_rerouteBasePin_target {n : ℕ} (S : FairSemiCircuit n)
    (src : ℕ) (target : Option ℕ) (offset : ZMod 2)
    (htarget : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars) (u : ℕ → ZMod 2) :
    (S.rerouteBasePin src target offset htarget).evalOpt u target = S.evalOpt u target := by
  cases target with
  | none => rfl
  | some w =>
      dsimp [evalOpt]
      exact S.evalVar_rerouteBasePin_base src (some w) offset htarget u (htarget w rfl)

/-- Semantic soundness of `rerouteBasePin`: whenever `evalVar u src = evalOpt u target + offset`
holds on `Z(P)`, `S.rerouteBasePin src target offset htarget` computes the exact same function on
`Z(P)`. -/
theorem rerouteBasePin_computes {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (src : ℕ) (target : Option ℕ) (offset : ZMod 2)
    (htarget : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars)
    (heq_val : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u src = S.evalOpt u target + offset) :
    (S.rerouteBasePin src target offset htarget).ComputesOnPairs f := by
  let S' := S.rerouteBasePin src target offset htarget
  intro u hu
  have huS : S.inPairZeroSet u := hu
  have hgate_eq :
      ∀ (h g : ℕ), g ∈ S.gateVars → S.topo g = h → S'.evalVar u g = S.evalVar u g := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      have hg' : g ∈ S'.gateVars := hg
      rw [S'.evalVar_gate u hg', S.evalVar_gate u hg]
      change (rerouteSemiGate src target offset (S.gates g)).op
        (S'.evalOpt u (rerouteSemiGate src target offset (S.gates g)).left)
        (S'.evalOpt u (rerouteSemiGate src target offset (S.gates g)).right) =
        (S.gates g).op (S.evalOpt u (S.gates g).left) (S.evalOpt u (S.gates g).right)
      dsimp only [rerouteSemiGate]
      congr 1
      · by_cases hl_src : (S.gates g).left = some src
        · simp only [hl_src, ↓reduceIte]
          rw [S.evalOpt_rerouteBasePin_target src target offset htarget u, ← heq_val u huS]
          rfl
        · simp only [hl_src, ↓reduceIte]
          cases hl : (S.gates g).left with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
              · exact S.evalVar_rerouteBasePin_base src target offset htarget u hwb
              · exact ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl
      · by_cases hr_src : (S.gates g).right = some src
        · simp only [hr_src, ↓reduceIte]
          rw [S.evalOpt_rerouteBasePin_target src target offset htarget u, ← heq_val u huS]
          rfl
        · simp only [hr_src, ↓reduceIte]
          cases hr : (S.gates g).right with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr).1 with hwb | hwg
              · exact S.evalVar_rerouteBasePin_base src target offset htarget u hwb
              · exact ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl
  change S'.eval u = f (S.phi u)
  rw [← hcomp u huS]
  unfold eval
  have hout_def : S'.output = rerouteSemiOutput src target offset S.output := rfl
  rw [hout_def]
  unfold rerouteSemiOutput
  by_cases hout_src : S.output.wire = some src
  · simp only [hout_src, ↓reduceIte]
    rw [S.evalOpt_rerouteBasePin_target src target offset htarget u]
    change S.evalOpt u target + (S.output.neg + offset) = S.evalVar u src + S.output.neg
    rw [heq_val u huS]
    ring
  · simp only [hout_src, ↓reduceIte]
    congr 1
    cases hout : S.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        rcases Finset.mem_union.mp (S.output_valid w hout) with hwb | hwg
        · exact S.evalVar_rerouteBasePin_base src target offset htarget u hwb
        · exact hgate_eq (S.topo w) w hwg rfl

lemma gateOutDeg_rerouteBasePin_src {n : ℕ} (S : FairSemiCircuit n)
    (src : ℕ) (target : Option ℕ) (offset : ZMod 2)
    (htarget : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars)
    (hne_src : ∀ w ∈ target, w ≠ src) :
    (S.rerouteBasePin src target offset htarget).gateOutDeg src = 0 := by
  let S' := S.rerouteBasePin src target offset htarget
  have htar_ne : target ≠ some src := by
    intro hEq
    exact hne_src src (hEq ▸ rfl) rfl
  rw [S'.gateOutDeg_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · ext g
    simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro _ hlr
    dsimp only [S', rerouteBasePin, rerouteSemiGate] at hlr
    rcases hlr with hl | hr
    · by_cases h1 : (S.gates g).left = some src
      · simp [h1, htar_ne] at hl
      · simp [h1] at hl
    · by_cases h1 : (S.gates g).right = some src
      · simp [h1, htar_ne] at hr
      · simp [h1] at hr
  · dsimp only [S', rerouteBasePin, rerouteSemiOutput]
    by_cases h1 : S.output.wire = some src
    · simp [h1, htar_ne]
    · simp [h1]

lemma gateOutDeg_rerouteBasePin_eq_zero_of_ne_target {n : ℕ} (S : FairSemiCircuit n)
    (src : ℕ) (target : Option ℕ) (offset : ZMod 2)
    (htarget : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars)
    {z : ℕ} (hz_deg0 : S.gateOutDeg z = 0) (hne_tar : ∀ w ∈ target, w ≠ z) :
    (S.rerouteBasePin src target offset htarget).gateOutDeg z = 0 := by
  let S' := S.rerouteBasePin src target offset htarget
  rcases (S.gateOutDeg_eq_zero_iff z).mp hz_deg0 with ⟨hch0, hout_ne⟩
  have htar_ne : target ≠ some z := by
    intro hEq
    exact hne_tar z (hEq ▸ rfl) rfl
  rw [S'.gateOutDeg_eq_zero_iff]
  refine ⟨?_, ?_⟩
  · ext g
    simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hg' hlr
    have hg : g ∈ S.gateVars := hg'
    have hnot_ch : g ∉ S.gateChildren z := by rw [hch0]; exact Finset.notMem_empty g
    dsimp only [S', rerouteBasePin, rerouteSemiGate] at hlr
    rcases hlr with hl | hr
    · by_cases h1 : (S.gates g).left = some src
      · simp [h1, htar_ne] at hl
      · simp only [h1, ↓reduceIte] at hl
        exact hnot_ch (Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩)
    · by_cases h1 : (S.gates g).right = some src
      · simp [h1, htar_ne] at hr
      · simp only [h1, ↓reduceIte] at hr
        exact hnot_ch (Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩)
  · dsimp only [S', rerouteBasePin, rerouteSemiOutput]
    by_cases h1 : S.output.wire = some src
    · simp [h1, htar_ne]
    · simp [h1, hout_ne]

/-! ## Section B: Empty-Bank Impulse Rerouting & Unit-Support Auxiliary Exchange -/

/-- General `Ψ(·, ∅)` monotonicity and strict `auxLiveMeasure` reduction for `rerouteBasePin` on a
live auxiliary wire `src ∈ S.liveVars ∩ S.auxVars` rerouted to `(target, offset)` where every
`w ∈ target` belongs to `S.liveVars`, `w ≠ src`, and neither `p` nor `S.partner p` is in `target`
for any `p ∈ S.homFreeHalfPairs`. -/
theorem rerouteBasePin_liveAux_emptyBank_psi_le {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (src : ℕ) (hsrc_live : src ∈ S.liveVars) (hsrc_aux : src ∈ S.auxVars)
    (target : Option ℕ) (offset : ZMod 2)
    (htarget_live : ∀ w ∈ target, w ∈ S.liveVars)
    (hne_src : ∀ w ∈ target, w ≠ src)
    (hnhf_tar : ∀ p ∈ S.homFreeHalfPairs,
      (∀ w ∈ target, w ≠ p) ∧ (∀ w ∈ target, w ≠ S.partner p))
    (heq_val : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u src = S.evalOpt u target + offset) :
    have htarget_base : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars :=
      fun w hw => (Finset.mem_sdiff.mp (htarget_live w hw)).1
    let S' := S.rerouteBasePin src target offset htarget_base
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep ∅ ∧
    S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
    S'.fullMeasure = S.fullMeasure ∧
    S'.auxLiveMeasure < S.auxLiveMeasure := by
  intro htarget_base S'
  have hcomp' : S'.ComputesOnPairs f :=
    S.rerouteBasePin_computes hcomp src target offset htarget_base heq_val
  have hu0_sub : S.u0Vars ⊆ S'.u0Vars := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_bp, hz_deg0⟩
    refine Finset.mem_filter.mpr ⟨hz_bp, ?_⟩
    exact S.gateOutDeg_rerouteBasePin_eq_zero_of_ne_target src target offset htarget_base hz_deg0
      (fun w hw hwz => (Finset.mem_sdiff.mp (htarget_live w hw)).2 (hwz ▸ hz))
  have hsrc_not_pv : src ∉ S.pairedVars := fun hpv =>
    Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) hsrc_aux
  have hsrc_u0' : src ∈ S'.u0Vars := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hsrc_aux, hsrc_not_pv⟩, ?_⟩
    exact S.gateOutDeg_rerouteBasePin_src src target offset htarget_base hne_src
  have hlive_sub : S'.liveVars ⊆ S.liveVars := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzb, hz_nu0'⟩
    exact Finset.mem_sdiff.mpr ⟨hzb, fun hz_u0 => hz_nu0' (hu0_sub hz_u0)⟩
  have helive_le : S'.eLive ∅ ≤ S.eLive ∅ := by
    unfold eLive
    have hmap : S'.quotLiveSpace ∅ = (S.quotLiveSpace ∅).map (projOn S'.liveVars) := by
      ext y
      simp only [quotLiveSpace, Submodule.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨projOn S.liveVars v, ⟨v, hv, rfl⟩, ?_⟩
        have hcomp_p : (projOn S'.liveVars).comp (projOn S.liveVars) = projOn S'.liveVars := by
          rw [projOn_comp, Finset.inter_eq_left.mpr hlive_sub]
        exact LinearMap.congr_fun hcomp_p v
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        have hcomp_p : (projOn S'.liveVars).comp (projOn S.liveVars) = projOn S'.liveVars := by
          rw [projOn_comp, Finset.inter_eq_left.mpr hlive_sub]
        exact (LinearMap.congr_fun hcomp_p v).symm
    have hfd : Module.Finite (ZMod 2) (S.quotLiveSpace ∅) :=
      finiteDimensional_of_le_range_projOn S.liveVars _
        (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    rw [hmap]
    exact Submodule.finrank_map_le (projOn S'.liveVars) (S.quotLiveSpace ∅)
  have hkfree_le : S.kFree ≤ S'.kFree := by
    have hunion : S.u0Vars ∪ S'.u0Vars = S'.u0Vars := Finset.union_eq_right.mpr hu0_sub
    have hrk_le : S'.rk0 ≤ (S'.u0Vars \ S.u0Vars).card + S.rk0 := by
      unfold rk0
      have h1 : S'.rkOn S'.u0Vars = S.rkOn (S.u0Vars ∪ S'.u0Vars) := by
        rw [hunion]; rfl
      rw [h1]
      have h2 := S.rkOn_union_le S.u0Vars S'.u0Vars
      omega
    have hcard_sd : (S'.u0Vars \ S.u0Vars).card + S.u0Vars.card = S'.u0Vars.card :=
      Finset.card_sdiff_add_card_eq_card hu0_sub
    unfold kFree
    omega
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro p hp
    unfold homFreeHalfPairs at hp ⊢
    classical
    rcases Finset.mem_filter.mp hp with ⟨hp_half, hd1, hd2, hquot0⟩
    rcases hnhf_tar p hp with ⟨hne_p, hne_rp⟩
    refine Finset.mem_filter.mpr ⟨hp_half,
      S.gateOutDeg_rerouteBasePin_eq_zero_of_ne_target src target offset htarget_base hd1 hne_p,
      S.gateOutDeg_rerouteBasePin_eq_zero_of_ne_target src target offset htarget_base hd2 hne_rp,
      ?_⟩
    rintro _ ⟨v, ⟨hv_eq, hv_ker'⟩, rfl⟩
    have hv_ker : v ∈ LinearMap.ker (projOn S.u0Vars) :=
      ker_projOn_antitone hu0_sub hv_ker'
    have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_half).1
    have hrp_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp_pv
    have hp_live' : p ∈ S'.liveVars := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hp_pv), ?_⟩
      intro hu0'
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2 hp_pv
    have hrp_live' : S.partner p ∈ S'.liveVars := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hrp_pv), ?_⟩
      intro hu0'
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2 hrp_pv
    have hp_live : p ∈ S.liveVars := hlive_sub hp_live'
    have hrp_live : S.partner p ∈ S.liveVars := hlive_sub hrp_live'
    have h0 := hquot0 _ ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
    have hpart_eq : S'.partner p = S.partner p := rfl
    rw [hpart_eq]
    rw [projOn_apply, projOn_apply] at h0
    rw [projOn_apply, projOn_apply]
    simpa [hp_live', hrp_live', hp_live, hrp_live] using h0
  have haux_lt : S'.auxLiveMeasure < S.auxLiveMeasure := by
    unfold auxLiveMeasure
    have hsub_er : S'.liveVars ∩ S'.auxVars ⊆ (S.liveVars ∩ S.auxVars).erase src := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hz_l', hz_a'⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr ⟨hlive_sub hz_l', hz_a'⟩⟩
      intro hzs
      exact (Finset.mem_sdiff.mp (hzs ▸ hz_l')).2 hsrc_u0'
    exact lt_of_le_of_lt (Finset.card_le_card hsub_er)
      (Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨hsrc_live, hsrc_aux⟩))
  have hpsi_le : S'.psiPotential ∅ ≤ S.psiPotential ∅ := by
    have hgv : S'.gateVars.card = S.gateVars.card := rfl
    have hunp : S'.unpairedParams.card = S.unpairedParams.card := rfl
    have hnp : S'.numPairs = S.numPairs := rfl
    have hpart1 := S.kFree_add_rAct
    have hpart2 := S'.kFree_add_rAct
    have hqb1 := S.qHomFree_le_numPairs
    have hqb2 := S'.qHomFree_le_numPairs
    unfold psiPotential
    omega
  exact ⟨hcomp', S'.cheapSpanIndep_empty, hpsi_le, rfl, haux_lt⟩

/-- **Zero-Impulse Live Wire Elimination (`rerouteZeroImpulseLive_emptyBank_psi_le`)**:
any live wire `v ∈ S.liveVars` with `S.wireImpulse v = 0` must lie in `S.auxVars` and can be
rerouted to constant `(none, S.evalVar 0 v)`, preserving `ComputesOnPairs f`, `fullMeasure`, and
non-increasing `Ψ(·, ∅)` while strictly decreasing `auxLiveMeasure`. -/
theorem rerouteZeroImpulseLive_emptyBank_psi_le {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {v : ℕ} (hv_live : v ∈ S.liveVars) (himp0 : S.wireImpulse v = 0) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep ∅ ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  have hv_base : v ∈ S.baseVars := (Finset.mem_sdiff.mp hv_live).1
  have hv_aux : v ∈ S.auxVars := by
    rcases Finset.mem_union.mp hv_base with hvp | hva
    · exfalso
      have h1 : S.wireImpulse v v = 0 := by rw [himp0]; rfl
      rw [S.wireImpulse_apply] at h1
      simp [hvp] at h1
    · exact hva
  have hres := S.rerouteBasePin_liveAux_emptyBank_psi_le hcomp v hv_live hv_aux
    none (S.evalVar 0 v)
    (by intro _ h; simp at h)
    (by intro _ h; simp at h)
    (by intro _ _; exact ⟨by intro _ h; simp at h, by intro _ h; simp at h⟩)
    (fun u _ => by
      dsimp [evalOpt]
      rw [zero_add]
      exact S.evalVar_eq_const_of_wireImpulse_eq_zero hv_base himp0 u)
  exact ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

/-- **Duplicate-Impulse Live Wire Elimination (`rerouteDupImpulseLive_emptyBank_psi_le`)**:
whenever two distinct live wires `v₁ ≠ v₂ ∈ S.liveVars` satisfy
`S.wireImpulse v₁ = S.wireImpulse v₂`, at least one lies in `S.auxVars` and rerouting it to the
other preserves `ComputesOnPairs f`, `fullMeasure`, and non-increasing `Ψ(·, ∅)` while strictly
decreasing `auxLiveMeasure`. -/
theorem rerouteDupImpulseLive_emptyBank_psi_le {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {v₁ v₂ : ℕ} (hv₁ : v₁ ∈ S.liveVars) (hv₂ : v₂ ∈ S.liveVars)
    (hne : v₁ ≠ v₂) (himp : S.wireImpulse v₁ = S.wireImpulse v₂) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep ∅ ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  have hb₁ : v₁ ∈ S.baseVars := (Finset.mem_sdiff.mp hv₁).1
  have hb₂ : v₂ ∈ S.baseVars := (Finset.mem_sdiff.mp hv₂).1
  have haux_or : (v₁ ∈ S.auxVars ∧ v₂ ∈ S.liveVars ∧ v₂ ≠ v₁ ∧ S.wireImpulse v₂ = S.wireImpulse v₁) ∨
      (v₂ ∈ S.auxVars ∧ v₁ ∈ S.liveVars ∧ v₁ ≠ v₂ ∧ S.wireImpulse v₁ = S.wireImpulse v₂) := by
    rcases Finset.mem_union.mp hb₁ with hp₁ | ha₁
    · rcases Finset.mem_union.mp hb₂ with hp₂ | ha₂
      · exfalso
        have hval := congrArg (fun w : ℕ →₀ ZMod 2 => w v₁) himp
        rw [S.wireImpulse_apply, S.wireImpulse_apply] at hval
        simp [hp₁, hp₂] at hval
        exact hne hval
      · exact Or.inr ⟨ha₂, hv₁, hne, himp⟩
    · exact Or.inl ⟨ha₁, hv₂, hne.symm, himp.symm⟩
  have hdo : ∀ (src dst : ℕ),
      src ∈ S.liveVars → src ∈ S.auxVars → dst ∈ S.liveVars → dst ≠ src →
      S.wireImpulse dst = S.wireImpulse src →
      ∃ S' : FairSemiCircuit n,
        S'.ComputesOnPairs f ∧
        S'.CheapSpanIndep ∅ ∧
        S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
        S'.fullMeasure = S.fullMeasure ∧
        S'.effDim = S.effDim ∧
        S'.auxLiveMeasure < S.auxLiveMeasure := by
    intro src dst hsrc_l hsrc_a hdst_l hne_ds himp_ds
    have hsrc_b : src ∈ S.baseVars := (Finset.mem_sdiff.mp hsrc_l).1
    have hdst_b : dst ∈ S.baseVars := (Finset.mem_sdiff.mp hdst_l).1
    have hnhf : ∀ p ∈ S.homFreeHalfPairs,
        (∀ w ∈ (some dst : Option ℕ), w ≠ p) ∧
        (∀ w ∈ (some dst : Option ℕ), w ≠ S.partner p) := by
      intro p hp
      have hp_pv : p ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hp).1
      have hrp_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp_pv
      unfold homFreeHalfPairs at hp
      classical
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hquot0⟩
      have hrow_eq : S.auxImpulseRow src ∈ S.eqRowSpace := S.auxImpulseRow_mem_eqRowSpace hsrc_a
      -- Clean instantiation on `q = p` and `q = S.partner p`:
      refine ⟨?_, ?_⟩ <;>
      · intro w hw hEq
        simp only [Option.mem_def, Option.some.injEq] at hw
        subst hw
        have hq_pv : dst ∈ S.pairedVars := hEq ▸ (by first | exact hp_pv | exact hrp_pv)
        have hq_par : dst ∈ S.params := S.paired_sub hq_pv
        have hker : S.auxImpulseRow src ∈ LinearMap.ker (projOn S.u0Vars) := by
          rw [mem_ker_projOn_iff]
          intro z hz_u0
          have hz_ne_src : z ≠ src := fun h => (Finset.mem_sdiff.mp hsrc_l).2 (h ▸ hz_u0)
          have hz_ne_dst : z ≠ dst := fun h => (Finset.mem_sdiff.mp hdst_l).2 (h ▸ hz_u0)
          rw [S.auxImpulseRow_apply hsrc_a z]
          simp only [hz_ne_src, ↓reduceIte]
          by_cases hzp : z ∈ S.params
          · simp only [hzp, ↓reduceIte]
            have hw_eq : S.wireImpulse src z = S.wireImpulse dst z := by rw [himp_ds]
            rw [S.wireImpulse_apply, S.wireImpulse_apply] at hw_eq
            have hsrc_np : src ∉ S.params := fun hp' =>
              Finset.disjoint_left.mp S.disj_params_aux hp' hsrc_a
            simpa [hzp, hsrc_np, hsrc_a, hq_par, hz_ne_dst] using hw_eq
          · simp [hzp]
        let y : ℕ →₀ ZMod 2 := projOn S.liveVars (S.auxImpulseRow src)
        have hy_mem : y ∈ S.quotLiveSpace S.u0Vars := ⟨S.auxImpulseRow src, ⟨hrow_eq, hker⟩, rfl⟩
        have hy_dst : y dst = 1 := by
          dsimp [y]
          rw [projOn_apply]
          simp only [hdst_l, ↓reduceIte, S.auxImpulseRow_apply hsrc_a dst, hne_ds, hq_par]
          have hw_eq : S.wireImpulse src dst = S.wireImpulse dst dst := by rw [himp_ds]
          rw [S.wireImpulse_apply, S.wireImpulse_apply] at hw_eq
          have hsrc_np : src ∉ S.params := fun hp' =>
            Finset.disjoint_left.mp S.disj_params_aux hp' hsrc_a
          simpa [hq_par, hsrc_np, hsrc_a] using hw_eq
        have hy0 : y dst = 0 := by
          rw [hEq]
          first | exact (hquot0 y hy_mem).1 | exact (hquot0 y hy_mem).2
        exact zero_ne_one (hy0.symm.trans hy_dst)
    have hres := S.rerouteBasePin_liveAux_emptyBank_psi_le hcomp src hsrc_l hsrc_a
      (some dst) (S.evalVar 0 dst + S.evalVar 0 src)
      (fun w hw => by
        simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hdst_l)
      (fun w hw => by
        simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hne_ds)
      hnhf
      (fun u _ => S.evalVar_eq_add_const_of_wireImpulse_eq hdst_b hsrc_b himp_ds u)
    exact ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, rfl, hres.2.2.2.2⟩
  rcases haux_or with ⟨ha₁, hv₂', hne₂₁, himp₂₁⟩ | ⟨ha₂, hv₁', hne₁₂, himp₁₂⟩
  · exact hdo v₁ v₂ hv₁ ha₁ hv₂' hne₂₁ himp₂₁
  · exact hdo v₂ v₁ hv₂ ha₂ hv₁' hne₁₂ himp₁₂

/-- **Unit-Support Live Auxiliary Exchange (`swapUnitSupportLiveAux_emptyBank_psi_eq`)**:
if `S.wireImpulse` is injective on `S.liveVars` and `a ∈ S.liveVars ∩ S.auxVars` has
`(S.wireImpulse a).support.card = 1`, then `(S.wireImpulse a).support = {x}` for a unique parameter
`x ∈ S.unpairedParams ∩ S.u0Vars` with `S.homImpulse x a = 1`, and `S.swapParamAux x a` preserves
`ComputesOnPairs f`, `Ψ(·, ∅)`, `fullMeasure`, and `effDim` while strictly decreasing
`auxLiveMeasure`. -/
theorem swapUnitSupportLiveAux_emptyBank_psi_eq {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hinj : ∀ v₁ ∈ S.liveVars, ∀ v₂ ∈ S.liveVars,
      S.wireImpulse v₁ = S.wireImpulse v₂ → v₁ = v₂)
    {a : ℕ} (ha_live : a ∈ S.liveVars) (ha_aux : a ∈ S.auxVars)
    (hcard1 : (S.wireImpulse a).support.card = 1) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep ∅ ∧
      S'.psiPotential ∅ = S.psiPotential ∅ ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  rcases Finset.card_eq_one.mp hcard1 with ⟨x, hsupp_eq⟩
  have hx_mem_supp : x ∈ (S.wireImpulse a).support := by
    rw [hsupp_eq]; exact Finset.mem_singleton_self x
  have hxa_ne0 : S.wireImpulse a x ≠ 0 := Finsupp.mem_support_iff.mp hx_mem_supp
  have ha_np : a ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
  have hx_par : x ∈ S.params := by
    by_contra hx_np
    rw [S.wireImpulse_apply] at hxa_ne0
    simp [hx_np] at hxa_ne0
  have hxa1 : S.wireImpulse a x = 1 := by
    rcases zmod_two_eq_zero_or_one (S.wireImpulse a x) with h0 | h1
    · exact (hxa_ne0 h0).elim
    · exact h1
  have hhom1 : S.homImpulse x a = 1 := by
    have h := hxa1
    rw [S.wireImpulse_apply] at h
    simpa [hx_par, ha_np, ha_aux] using h
  have himp_eq_x : S.wireImpulse a = S.wireImpulse x := by
    ext z
    by_cases hzx : z = x
    · subst hzx
      rw [hxa1, S.wireImpulse_apply]
      simp [hx_par]
    · have hz_not_supp : z ∉ (S.wireImpulse a).support := by
        rw [hsupp_eq]; simp [hzx]
      have hza0 : S.wireImpulse a z = 0 := Finsupp.notMem_support_iff.mp hz_not_supp
      rw [hza0, S.wireImpulse_apply]
      by_cases hzp : z ∈ S.params
      · simp [hzp, hx_par, hzx]
      · simp [hzp]
  have hx_not_live : x ∉ S.liveVars := by
    intro hx_live
    have hax : a = x := hinj a ha_live x hx_live himp_eq_x
    exact ha_np (hax ▸ hx_par)
  have hx_u0 : x ∈ S.u0Vars := by
    by_contra hx_nu0
    exact hx_not_live (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx_par, hx_nu0⟩)
  have hx_npv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx_u0).1).2
  have hx_unp : x ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hx_par, hx_npv⟩
  rcases S.swapParamAux_psi_eq ∅ hcomp x a hx_unp ha_aux hhom1 with
    ⟨hc₁, hs₁, hpsi₁, hmeas₁⟩
  let S₁ := S.swapParamAux x a hx_unp ha_aux hhom1
  have ha_not_er : a ∉ S.params.erase x := fun h => ha_np (Finset.erase_subset x S.params h)
  have hpar_card₁ : S₁.params.card = S.params.card := by
    dsimp [S₁, swapParamAux]
    rw [Finset.card_insert_of_notMem ha_not_er]
    have h1 := Finset.card_erase_add_one hx_par
    omega
  have heff₁ : S₁.effDim = S.effDim := by
    unfold effDim
    have hnp₁ : S₁.numPairs = S.numPairs := rfl
    rw [hpar_card₁, hnp₁]
  have hu0₁ : S₁.u0Vars = S.u0Vars := (S.u0Vars_swapParamAux x a hx_unp ha_aux hhom1).1
  have hbase₁ : S₁.baseVars = S.baseVars := by
    ext z
    simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hzx : z = x
    · subst hzx; simp [hx_par]
    · by_cases hza : z = a
      · subst hza; simp [ha_aux]
      · simp [hzx, hza]
  have hlive₁ : S₁.liveVars = S.liveVars := by
    unfold liveVars; rw [hbase₁, hu0₁]
  have haux_lt : S₁.auxLiveMeasure < S.auxLiveMeasure := by
    unfold auxLiveMeasure
    rw [hlive₁]
    have hsub_er : S.liveVars ∩ S₁.auxVars ⊆ (S.liveVars ∩ S.auxVars).erase a := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzl, hza₁⟩
      dsimp [S₁, swapParamAux] at hza₁
      rcases Finset.mem_insert.mp hza₁ with rfl | hza_er
      · exact (hx_not_live hzl).elim
      · rcases Finset.mem_erase.mp hza_er with ⟨hza_ne, hza⟩
        exact Finset.mem_erase.mpr ⟨hza_ne, Finset.mem_inter.mpr ⟨hzl, hza⟩⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub_er)
      (Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨ha_live, ha_aux⟩))
  exact ⟨S₁, hc₁, hs₁ S.cheapSpanIndep_empty, hpsi₁, hmeas₁, heff₁, haux_lt⟩

/-- **Empty-Bank Irreducibility (`IsEmptyBankReduced`)**:
no strictly smaller-`fullMeasure` state `S'` computing `f` on `Z(P')` satisfies
`S'.psiPotential ∅ ≤ S.psiPotential ∅`. -/
def IsEmptyBankReduced {n : ℕ} (S : FairSemiCircuit n)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ¬ ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure < S.fullMeasure

lemma IsEmptyBankReduced.of_le {n : ℕ} {S S₁ : FairSemiCircuit n}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hred : S.IsEmptyBankReduced f)
    (hpsi : S₁.psiPotential ∅ ≤ S.psiPotential ∅)
    (hmeas : S₁.fullMeasure ≤ S.fullMeasure) :
    S₁.IsEmptyBankReduced f := by
  rintro ⟨S', hc', hp', hm'⟩
  exact hred ⟨S', hc', le_trans hp' hpsi, lt_of_lt_of_le hm' hmeas⟩

/-- **Impulse-Canonical Empty-Bank Normal Form (`IsImpulseCanonicalEmptyBank`)**:
an empty-bank irreducible state `S` (`S.IsEmptyBankReduced f`) in which `S.wireImpulse` is non-zero
and injective on `S.liveVars` and every `a ∈ S.liveVars ∩ S.auxVars` has
`2 ≤ (S.wireImpulse a).support.card`. -/
def IsImpulseCanonicalEmptyBank {n : ℕ} (S : FairSemiCircuit n)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  S.IsEmptyBankReduced f ∧
  (∀ v ∈ S.liveVars, S.wireImpulse v ≠ 0) ∧
  (∀ v₁ ∈ S.liveVars, ∀ v₂ ∈ S.liveVars,
    S.wireImpulse v₁ = S.wireImpulse v₂ → v₁ = v₂) ∧
  (∀ a ∈ S.liveVars ∩ S.auxVars, 2 ≤ (S.wireImpulse a).support.card)

/-- **Well-Founded Deduplication to an Impulse-Canonical Empty-Bank State
(`exists_impulseCanonical_of_emptyBankReduced`)**:
every empty-bank irreducible state `S` computing `f` on `Z(P)` admits an
`IsImpulseCanonicalEmptyBank` descendant `S'` with `S'.ComputesOnPairs f`,
`S'.psiPotential ∅ ≤ S.psiPotential ∅`, `S'.fullMeasure = S.fullMeasure`, and
`S'.effDim = S.effDim`. -/
theorem exists_impulseCanonical_of_emptyBankReduced {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.IsImpulseCanonicalEmptyBank f ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim := by
  classical
  have hgo :
      ∀ (α : ℕ) (S₁ : FairSemiCircuit n),
        S₁.auxLiveMeasure = α →
        S₁.ComputesOnPairs f →
        S₁.IsEmptyBankReduced f →
        ∃ S' : FairSemiCircuit n,
          S'.ComputesOnPairs f ∧
          S'.IsImpulseCanonicalEmptyBank f ∧
          S'.psiPotential ∅ ≤ S₁.psiPotential ∅ ∧
          S'.fullMeasure = S₁.fullMeasure ∧
          S'.effDim = S₁.effDim := by
    intro α
    induction α using Nat.strong_induction_on with
    | h α ih =>
      intro S₁ hα₁ hcomp₁ hred₁
      by_cases hzero : ∃ v ∈ S₁.liveVars, S₁.wireImpulse v = 0
      · rcases hzero with ⟨v, hvl, himp0⟩
        have hv_base : v ∈ S₁.baseVars := (Finset.mem_sdiff.mp hvl).1
        have hv_aux : v ∈ S₁.auxVars := by
          rcases Finset.mem_union.mp hv_base with hvp | hva
          · exfalso
            have h1 : S₁.wireImpulse v v = 0 := by rw [himp0]; rfl
            rw [S₁.wireImpulse_apply] at h1; simp [hvp] at h1
          · exact hva
        have hres := S₁.rerouteBasePin_liveAux_emptyBank_psi_le hcomp₁ v hvl hv_aux
          none (S₁.evalVar 0 v)
          (by intro _ h; simp at h)
          (by intro _ h; simp at h)
          (by intro _ _; exact ⟨by intro _ h; simp at h, by intro _ h; simp at h⟩)
          (fun u _ => by
            dsimp [evalOpt]; rw [zero_add]
            exact S₁.evalVar_eq_const_of_wireImpulse_eq_zero hv_base himp0 u)
        let S₂ := S₁.rerouteBasePin v none (S₁.evalVar 0 v) (by intro _ h; simp at h)
        have heff₂ : S₂.effDim = S₁.effDim := rfl
        rcases ih S₂.auxLiveMeasure (hα₁ ▸ hres.2.2.2.2) S₂ rfl hres.1
            (hred₁.of_le hres.2.2.1 (le_of_eq hres.2.2.2.1)) with
          ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
        exact ⟨S', hc', hcan', le_trans hpsi' hres.2.2.1,
          hmeas'.trans hres.2.2.2.1, heff'.trans heff₂⟩
      · push Not at hzero
        by_cases hdup : ∃ v₁ ∈ S₁.liveVars, ∃ v₂ ∈ S₁.liveVars,
            v₁ ≠ v₂ ∧ S₁.wireImpulse v₁ = S₁.wireImpulse v₂
        · rcases hdup with ⟨v₁, hv₁, v₂, hv₂, hne, himpEq⟩
          rcases S₁.rerouteDupImpulseLive_emptyBank_psi_le hcomp₁ hv₁ hv₂ hne himpEq with
            ⟨S₂, hc₂, _, hpsi₂, hmeas₂, heff₂, haux₂⟩
          rcases ih S₂.auxLiveMeasure (hα₁ ▸ haux₂) S₂ rfl hc₂
              (hred₁.of_le hpsi₂ (le_of_eq hmeas₂)) with
            ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
          exact ⟨S', hc', hcan', le_trans hpsi' hpsi₂,
            hmeas'.trans hmeas₂, heff'.trans heff₂⟩
        · have hinj : ∀ v₁ ∈ S₁.liveVars, ∀ v₂ ∈ S₁.liveVars,
              S₁.wireImpulse v₁ = S₁.wireImpulse v₂ → v₁ = v₂ := by
            intro v₁ hv₁ v₂ hv₂ hEq
            by_contra hne
            exact hdup ⟨v₁, hv₁, v₂, hv₂, hne, hEq⟩
          by_cases hunit : ∃ a ∈ S₁.liveVars ∩ S₁.auxVars,
              (S₁.wireImpulse a).support.card = 1
          · rcases hunit with ⟨a, ha_la, hcard1⟩
            rcases Finset.mem_inter.mp ha_la with ⟨ha_l, ha_a⟩
            rcases S₁.swapUnitSupportLiveAux_emptyBank_psi_eq hcomp₁ hinj ha_l ha_a hcard1 with
              ⟨S₂, hc₂, _, hpsi₂, hmeas₂, heff₂, haux₂⟩
            rcases ih S₂.auxLiveMeasure (hα₁ ▸ haux₂) S₂ rfl hc₂
                (hred₁.of_le (le_of_eq hpsi₂) (le_of_eq hmeas₂)) with
              ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
            exact ⟨S', hc', hcan', le_trans hpsi' (le_of_eq hpsi₂),
              hmeas'.trans hmeas₂, heff'.trans heff₂⟩
          · push Not at hunit
            have hge2 : ∀ a ∈ S₁.liveVars ∩ S₁.auxVars,
                2 ≤ (S₁.wireImpulse a).support.card := by
              intro a ha_la
              have hne0 : S₁.wireImpulse a ≠ 0 := hzero a (Finset.mem_inter.mp ha_la).1
              have hpos : 0 < (S₁.wireImpulse a).support.card :=
                Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne0)
              have hne1 : (S₁.wireImpulse a).support.card ≠ 1 := hunit a ha_la
              omega
            exact ⟨S₁, hcomp₁, ⟨hred₁, hzero, hinj, hge2⟩, le_refl _, rfl, rfl⟩
  exact hgo S.auxLiveMeasure S rfl hcomp hred

/-! ## Section C: Upgraded `{none} ∪ K_*` Constant-Closure Handshaking & Degree/Polarity Bounds -/

/-- **Transitive `{none} ∪ some '' K_*` Constant Closure (`transitiveNoneOrConstClosure_exists`)**:
for any initial subset `M₀ ⊆ S.gateVars` of gates constant on `Z(P)`, produces a superset
`K_* ⊆ S.gateVars` (`M₀ ⊆ K_*`) of gates constant on `Z(P)` such that no gate
`g ∈ S.gateVars \ K_*` has each of its two input pins either `none` or in `some '' K_*`. -/
theorem transitiveNoneOrConstClosure_exists {n : ℕ}
    (S : FairSemiCircuit n) (M₀ : Finset ℕ)
    (hM₀_sub : M₀ ⊆ S.gateVars)
    (hM₀_val : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) :
    ∃ K : Finset ℕ,
      M₀ ⊆ K ∧
      K ⊆ S.gateVars ∧
      (∀ g ∈ K, ∃ γ : ZMod 2,
        ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) ∧
      (∀ g ∈ S.gateVars \ K,
        ¬ (((S.gates g).left = none ∨ ∃ u ∈ K, (S.gates g).left = some u) ∧
           ((S.gates g).right = none ∨ ∃ u ∈ K, (S.gates g).right = some u))) := by
  classical
  have hrec :
      ∀ (rem : ℕ) (K₀ : Finset ℕ),
        K₀ ⊆ S.gateVars →
        (S.gateVars \ K₀).card = rem →
        (∀ g ∈ K₀, ∃ γ : ZMod 2,
          ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) →
        ∃ K : Finset ℕ,
          K₀ ⊆ K ∧
          K ⊆ S.gateVars ∧
          (∀ g ∈ K, ∃ γ : ZMod 2,
            ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) ∧
          (∀ g ∈ S.gateVars \ K,
            ¬ (((S.gates g).left = none ∨ ∃ u ∈ K, (S.gates g).left = some u) ∧
               ((S.gates g).right = none ∨ ∃ u ∈ K, (S.gates g).right = some u))) := by
    intro rem
    induction rem using Nat.strong_induction_on with
    | h rem ih =>
      intro K₀ hK₀_sub hrem hK₀_val
      by_cases hex :
          ∃ g ∈ S.gateVars \ K₀,
            ((S.gates g).left = none ∨ ∃ u ∈ K₀, (S.gates g).left = some u) ∧
            ((S.gates g).right = none ∨ ∃ u ∈ K₀, (S.gates g).right = some u)
      · rcases hex with ⟨g, hg_sdiff, hL_cond, hR_cond⟩
        rcases Finset.mem_sdiff.mp hg_sdiff with ⟨hg_gv, _⟩
        have hL_const : ∃ γL : ZMod 2,
            ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalOpt u (S.gates g).left = γL := by
          rcases hL_cond with hl0 | ⟨uL, huL_K, hl_u⟩
          · exact ⟨0, fun u _ => by simp [hl0, evalOpt]⟩
          · rcases hK₀_val uL huL_K with ⟨γL, hγL⟩
            exact ⟨γL, fun u hu => by rw [hl_u]; exact hγL u hu⟩
        have hR_const : ∃ γR : ZMod 2,
            ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalOpt u (S.gates g).right = γR := by
          rcases hR_cond with hr0 | ⟨uR, huR_K, hr_u⟩
          · exact ⟨0, fun u _ => by simp [hr0, evalOpt]⟩
          · rcases hK₀_val uR huR_K with ⟨γR, hγR⟩
            exact ⟨γR, fun u hu => by rw [hr_u]; exact hγR u hu⟩
        rcases hL_const with ⟨γL, hγL⟩
        rcases hR_const with ⟨γR, hγR⟩
        let K₁ : Finset ℕ := insert g K₀
        have hK₁_sub : K₁ ⊆ S.gateVars := Finset.insert_subset hg_gv hK₀_sub
        have hK₁_val : ∀ z ∈ K₁, ∃ γ : ZMod 2,
            ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u z = γ := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz₀
          · refine ⟨(S.gates z).op γL γR, fun u hu => ?_⟩
            rw [S.evalVar_gate u hg_gv, hγL u hu, hγR u hu]
          · exact hK₀_val z hz₀
        have hsdiff_eq : S.gateVars \ K₁ = (S.gateVars \ K₀).erase g := by
          ext z
          simp only [K₁, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        have hcard_lt : (S.gateVars \ K₁).card < rem := by
          rw [hsdiff_eq, ← hrem]
          exact Finset.card_erase_lt_of_mem hg_sdiff
        rcases ih (S.gateVars \ K₁).card hcard_lt K₁ hK₁_sub rfl hK₁_val with
          ⟨K, hK₁_K, hK_sub, hK_val, hK_closed⟩
        exact ⟨K, Finset.Subset.trans (Finset.subset_insert g K₀) hK₁_K,
          hK_sub, hK_val, hK_closed⟩
      · refine ⟨K₀, Finset.Subset.refl K₀, hK₀_sub, hK₀_val, ?_⟩
        intro g hg hboth
        exact hex ⟨g, hg, hboth⟩
  exact hrec (S.gateVars \ M₀).card M₀ hM₀_sub rfl hM₀_val

/-- **General Constant-Closure + Unrestricted `none`-Pin Cascade Lower Bound
(`exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin`)**:
for any set `M₀ ⊆ S.gateVars` of constant minimal gates (no input in `some '' S.gateVars`) and
**any** set `K_pin ⊆ S.gateVars` of `none`-pin gates (whether minimal or mixed `G₁`!), closing `M₀`
under `{none} ∪ some '' K_*` yields `K_* ⊆ S.gateVars` constant on `Z(P)` satisfying
`2 * M₀.card + (K_pin \ M₀).card ≤ (K_* ∪ K_pin ∪ K_*.biUnion S.gateChildren).card`. -/
theorem exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    (M₀ K_pin : Finset ℕ)
    (hM₀_sub : M₀ ⊆ S.gateVars)
    (hM₀_val : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hKpin_sub : K_pin ⊆ S.gateVars)
    (hKpin_none : ∀ g ∈ K_pin, (S.gates g).left = none ∨ (S.gates g).right = none) :
    ∃ K : Finset ℕ,
      M₀ ⊆ K ∧
      K ⊆ S.gateVars ∧
      (∀ g ∈ K, ∃ γ : ZMod 2,
        ∀ u : ℕ → ZMod 2, S.inPairZeroSet u → S.evalVar u g = γ) ∧
      2 * M₀.card + (K_pin \ M₀).card ≤
        (K ∪ K_pin ∪ K.biUnion S.gateChildren).card := by
  classical
  rcases S.transitiveNoneOrConstClosure_exists M₀ hM₀_sub hM₀_val with
    ⟨K, hM₀_K, hK_sub, hK_val, hK_closed⟩
  have hK_nondead : ∀ u ∈ K, (S.gateChildren u).Nonempty := by
    intro u huK
    refine hno_dead u (hK_sub huK) fun hout_u => ?_
    rcases hK_val u huK with ⟨γ, hγ⟩
    exact S.output_not_constant_on_inPairZeroSet hdisp hcomp heff hout_u γ hγ
  let K_ext : Finset ℕ := K ∪ K.biUnion S.gateChildren
  have hK_ext_sub_gv : K_ext ⊆ S.gateVars := by
    refine Finset.union_subset hK_sub ?_
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨u, _, hgu⟩
    exact (Finset.mem_filter.mp hgu).1
  let leftFromK : ℕ → ℕ := fun g => (K.filter fun u => (S.gates g).left = some u).card
  let rightFromK : ℕ → ℕ := fun g => (K.filter fun u => (S.gates g).right = some u).card
  let pinCount : ℕ → ℕ := fun g => leftFromK g + rightFromK g
  have hleft_le1 : ∀ g : ℕ, leftFromK g ≤ 1 := by
    intro g
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ =>
      Option.some.inj ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hright_le1 : ∀ g : ℕ, rightFromK g ≤ 1 := by
    intro g
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ =>
      Option.some.inj ((Finset.mem_filter.mp hu₁).2.symm.trans (Finset.mem_filter.mp hu₂).2)
  have hsum_ge_K : K.card ≤ ∑ g ∈ K_ext, pinCount g := by
    dsimp [pinCount]
    rw [Finset.sum_add_distrib]
    have hswL : (∑ g ∈ K_ext, leftFromK g) =
        ∑ u ∈ K, (K_ext.filter fun g => (S.gates g).left = some u).card := by
      simp only [leftFromK, Finset.card_filter]; exact Finset.sum_comm
    have hswR : (∑ g ∈ K_ext, rightFromK g) =
        ∑ u ∈ K, (K_ext.filter fun g => (S.gates g).right = some u).card := by
      simp only [rightFromK, Finset.card_filter]; exact Finset.sum_comm
    rw [hswL, hswR, ← Finset.sum_add_distrib]
    have hone : K.card = ∑ _u ∈ K, (1 : ℕ) := by simp
    rw [hone]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases hK_nondead u hu with ⟨g, hgu⟩
    have hg_ext : g ∈ K_ext := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hgu⟩)
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · have hpos : 0 < (K_ext.filter fun g => (S.gates g).left = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hl⟩⟩
      omega
    · have hpos : 0 < (K_ext.filter fun g => (S.gates g).right = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hr⟩⟩
      omega
  have hpin_M₀ : ∀ g ∈ M₀, pinCount g = 0 := by
    intro g hg
    have hL0 : leftFromK g = 0 := Finset.card_eq_zero.mpr (by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huK hl; exact (hM₀_min g hg).1 u (hK_sub huK) hl)
    have hR0 : rightFromK g = 0 := Finset.card_eq_zero.mpr (by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huK hr; exact (hM₀_min g hg).2 u (hK_sub huK) hr)
    dsimp [pinCount]; omega
  have hpin_none : ∀ g ∈ K_pin, pinCount g ≤ 1 := by
    intro g hg
    rcases hKpin_none g hg with hl0 | hr0
    · have hL0 : leftFromK g = 0 := Finset.card_eq_zero.mpr (by
        ext u; simp [hl0])
      have := hright_le1 g; dsimp [pinCount]; omega
    · have hR0 : rightFromK g = 0 := Finset.card_eq_zero.mpr (by
        ext u; simp [hr0])
      have := hleft_le1 g; dsimp [pinCount]; omega
  have hpin_ext_sdiff : ∀ g ∈ K_ext \ K, pinCount g ≤ 1 := by
    intro g hg
    rcases Finset.mem_sdiff.mp hg with ⟨hg_ext, hg_not_K⟩
    have hg_gv : g ∈ S.gateVars := hK_ext_sub_gv hg_ext
    by_cases hL_pos : 0 < leftFromK g
    · rcases Finset.card_pos.mp hL_pos with ⟨uL, huL_f⟩
      rcases Finset.mem_filter.mp huL_f with ⟨huL_K, hl_uL⟩
      have hR0 : rightFromK g = 0 := by
        by_contra hR_ne0
        rcases Finset.card_pos.mp (Nat.pos_of_ne_zero hR_ne0) with ⟨uR, huR_f⟩
        rcases Finset.mem_filter.mp huR_f with ⟨huR_K, hr_uR⟩
        exact hK_closed g (Finset.mem_sdiff.mpr ⟨hg_gv, hg_not_K⟩)
          ⟨Or.inr ⟨uL, huL_K, hl_uL⟩, Or.inr ⟨uR, huR_K, hr_uR⟩⟩
      have := hleft_le1 g; dsimp [pinCount]; omega
    · have hL0 : leftFromK g = 0 := by omega
      have := hright_le1 g; dsimp [pinCount]; omega
  let A : Finset ℕ := (K \ M₀) ∩ K_pin
  let B : Finset ℕ := (K \ M₀) \ K_pin
  have hAB_union : A ∪ B = K \ M₀ := by
    ext z; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hAB_disj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hK_part : M₀ ∪ (K \ M₀) = K := Finset.union_sdiff_of_subset hM₀_K
  have hK_disj : Disjoint M₀ (K \ M₀) := Finset.disjoint_sdiff
  have hKext_part : K ∪ (K_ext \ K) = K_ext := Finset.union_sdiff_of_subset Finset.subset_union_left
  have hKext_disj : Disjoint K (K_ext \ K) := Finset.disjoint_sdiff
  have hsum_K : (∑ g ∈ K, pinCount g) ≤ A.card + 2 * B.card := by
    have hsplitK : (∑ g ∈ K, pinCount g) =
        (∑ g ∈ M₀, pinCount g) + ∑ g ∈ K \ M₀, pinCount g := by
      conv_lhs => rw [← hK_part]
      exact Finset.sum_union hK_disj
    rw [hsplitK, Finset.sum_eq_zero hpin_M₀, zero_add, ← hAB_union, Finset.sum_union hAB_disj]
    have hA_le : (∑ g ∈ A, pinCount g) ≤ A.card := by
      calc
        (∑ g ∈ A, pinCount g) ≤ ∑ _g ∈ A, 1 :=
          Finset.sum_le_sum fun g hg => hpin_none g (Finset.mem_inter.mp hg).2
        _ = A.card := by simp
    have hB_le : (∑ g ∈ B, pinCount g) ≤ 2 * B.card := by
      calc
        (∑ g ∈ B, pinCount g) ≤ ∑ _g ∈ B, 2 :=
          Finset.sum_le_sum fun g _ => by
            have := hleft_le1 g; have := hright_le1 g; dsimp [pinCount]; omega
        _ = 2 * B.card := by simp [Nat.mul_comm]
    omega
  have hsum_ext : (∑ g ∈ K_ext, pinCount g) ≤ A.card + 2 * B.card + (K_ext \ K).card := by
    have hsplitE : (∑ g ∈ K_ext, pinCount g) =
        (∑ g ∈ K, pinCount g) + ∑ g ∈ K_ext \ K, pinCount g := by
      conv_lhs => rw [← hKext_part]
      exact Finset.sum_union hKext_disj
    rw [hsplitE]
    have hsd_le : (∑ g ∈ K_ext \ K, pinCount g) ≤ (K_ext \ K).card := by
      calc
        (∑ g ∈ K_ext \ K, pinCount g) ≤ ∑ _g ∈ K_ext \ K, 1 :=
          Finset.sum_le_sum hpin_ext_sdiff
        _ = (K_ext \ K).card := by simp
    omega
  have hcard_K : K.card = M₀.card + A.card + B.card := by
    have h1 : (K \ M₀).card + M₀.card = K.card := Finset.card_sdiff_add_card_eq_card hM₀_K
    have h2 : (K \ M₀).card = A.card + B.card := by
      rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]
    omega
  have hcard_Kext : K_ext.card = K.card + (K_ext \ K).card := by
    have h1 : (K_ext \ K).card + K.card = K_ext.card :=
      Finset.card_sdiff_add_card_eq_card Finset.subset_union_left
    omega
  -- `K_pin \ K` is disjoint from `K_ext` by `{none} ∪ some '' K` closure!
  have hdisj_pin_ext : Disjoint (K_pin \ K) K_ext := by
    rw [Finset.disjoint_left]
    intro g hg_pk hg_ext
    rcases Finset.mem_sdiff.mp hg_pk with ⟨hg_pin, hg_not_K⟩
    rcases Finset.mem_union.mp hg_ext with hg_K | hg_ch
    · exact hg_not_K hg_K
    · rcases Finset.mem_biUnion.mp hg_ch with ⟨u, huK, hgu⟩
      have hg_gv : g ∈ S.gateVars := hKpin_sub hg_pin
      rcases (Finset.mem_filter.mp hgu).2 with hl_u | hr_u
      · rcases hKpin_none g hg_pin with hl0 | hr0
        · rw [hl_u] at hl0; simp at hl0
        · exact hK_closed g (Finset.mem_sdiff.mpr ⟨hg_gv, hg_not_K⟩)
            ⟨Or.inr ⟨u, huK, hl_u⟩, Or.inl hr0⟩
      · rcases hKpin_none g hg_pin with hl0 | hr0
        · exact hK_closed g (Finset.mem_sdiff.mpr ⟨hg_gv, hg_not_K⟩)
            ⟨Or.inl hl0, Or.inr ⟨u, huK, hr_u⟩⟩
        · rw [hr_u] at hr0; simp at hr0
  have hpin_split : (K_pin \ M₀).card = A.card + (K_pin \ K).card := by
    have hun : A ∪ (K_pin \ K) = K_pin \ M₀ := by
      ext g
      simp only [A, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      constructor
      · rintro (⟨⟨hgK, hgM⟩, hgP⟩ | ⟨hgP, hgNK⟩)
        · exact ⟨hgP, hgM⟩
        · exact ⟨hgP, fun hgM => hgNK (hM₀_K hgM)⟩
      · rintro ⟨hgP, hgM⟩
        by_cases hgK : g ∈ K
        · exact Or.inl ⟨⟨hgK, hgM⟩, hgP⟩
        · exact Or.inr ⟨hgP, hgK⟩
    have hdj : Disjoint A (K_pin \ K) := by
      rw [Finset.disjoint_left]
      intro g hgA hgPK
      exact (Finset.mem_sdiff.mp hgPK).2 (Finset.mem_sdiff.mp (Finset.mem_inter.mp hgA).1).1
    rw [← hun, Finset.card_union_of_disjoint hdj]
  have hsub_final : (K_pin \ K) ∪ K_ext ⊆ K ∪ K_pin ∪ K.biUnion S.gateChildren := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg1 | hg2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hg1).1)
    · rcases Finset.mem_union.mp hg2 with hgK | hgB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hgK)
      · exact Finset.mem_union_right _ hgB
  have hcard_union : ((K_pin \ K) ∪ K_ext).card = (K_pin \ K).card + K_ext.card :=
    Finset.card_union_of_disjoint hdisj_pin_ext
  have hle_final : ((K_pin \ K) ∪ K_ext).card ≤
      (K ∪ K_pin ∪ K.biUnion S.gateChildren).card :=
    Finset.card_le_card hsub_final
  refine ⟨K, hM₀_K, hK_sub, hK_val, ?_⟩
  omega

/-! ## Section D: Empty-Bank Local Degree & Polarity Discharging Steps -/

/-- **Both-Active Degree `≥ 3` Empty-Bank Step (`bothActive_deg_ge_three_emptyBank_psi_step`)**:
whenever a both-active paired parameter `p ∈ S.bothActivePairedVars` satisfies
`3 ≤ (S.gateChildren p).card`, setting `p ← 0` (`fixPairedZero p`) and cascading all `none`-pin
gates in `S.gateChildren p` yields `(S₂, ∅)` with `S₂.ComputesOnPairs f`,
`S₂.psiPotential ∅ ≤ S.psiPotential ∅`, and `S₂.fullMeasure < S.fullMeasure`. -/
theorem bothActive_deg_ge_three_emptyBank_psi_step {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    {p : ℕ} (hp_ba : p ∈ S.bothActivePairedVars)
    (hdeg3 : 3 ≤ (S.gateChildren p).card) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.CheapSpanIndep ∅ ∧
      S₂.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₂.fullMeasure < S.fullMeasure := by
  have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_ba).1
  rcases S.fixPairedZero_bothActive_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp_ba with
    ⟨hc₁, _, _, hpsi₁, hmeas₁⟩
  let S₁ := S.fixPairedZero p hp_pv
  let K_pin : Finset ℕ := S.gateChildren p
  have hKpin_sub : K_pin ⊆ S₁.gateVars := fun g hg => (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    dsimp [S₁, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  rcases S₁.deletePureAndConstGates_exists hc₁ ∅ K_pin
      (Finset.empty_subset _) (by intro _ h; simp at h) hKpin_sub hKpin_none with
    ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, _, hcard₂, hdeg0₂, _, hmeas_le₂, _⟩
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S₁ S₂ ∅
    hpar₂ hpv₂ (fun z _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂
  have hpsi_sub := hm.2.2.2.2.2.2
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  have hK_eq : (∅ ∪ K_pin ∪ (∅ : Finset ℕ).biUnion S₁.gateChildren) = K_pin := by simp
  rw [hK_eq, hgv₁] at hcard₂
  rw [hgv₁] at hpsi_sub
  change S₁.psiPotential ∅ ≤ S.psiPotential ∅ + 3 at hpsi₁
  change 3 ≤ K_pin.card at hdeg3
  refine ⟨S₂, hc₂, S₂.cheapSpanIndep_empty, ?_, lt_of_le_of_lt hmeas_le₂ hmeas₁⟩
  omega

/-- **Both-Active Degree `≥ 2` `0`-Annihilated Minimal Gate Step
(`bothActive_zeroAnnihilates_minimal_emptyBank_psi_step`)**:
if `S` computes a dimension-`d` affine disperser `f` at `d ≤ S.effDim` with no dead non-output
gates, `p ∈ S.bothActivePairedVars` satisfies `2 ≤ (S.gateChildren p).card`, and at least one
minimal gate `g₀ ∈ S.gateChildren p` becomes constant on `Z(P₁)` after `p ← 0` (`fixPairedZero p`),
then cascading `{none} ∪ K_*` constant closure plus `S.gateChildren p` yields `(S₂, ∅)` with
`S₂.ComputesOnPairs f`, `S₂.psiPotential ∅ ≤ S.psiPotential ∅`, and
`S₂.fullMeasure < S.fullMeasure`. -/
theorem bothActive_zeroAnnihilates_minimal_emptyBank_psi_step {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    {p g₀ : ℕ} (hp_ba : p ∈ S.bothActivePairedVars)
    (hdeg2 : 2 ≤ (S.gateChildren p).card)
    (hg₀_ch : g₀ ∈ S.gateChildren p)
    (hg₀_min :
      (∀ u ∈ S.gateVars, (S.gates g₀).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g₀).right ≠ some u))
    (hg₀_const : ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2,
        (S.fixPairedZero p (Finset.mem_filter.mp hp_ba).1).inPairZeroSet u →
        (S.fixPairedZero p (Finset.mem_filter.mp hp_ba).1).evalVar u g₀ = γ) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.CheapSpanIndep ∅ ∧
      S₂.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₂.fullMeasure < S.fullMeasure := by
  have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_ba).1
  have hp_par : p ∈ S.params := S.paired_sub hp_pv
  rcases S.fixPairedZero_bothActive_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp_ba with
    ⟨hc₁, _, _, hpsi₁, hmeas₁⟩
  let S₁ := S.fixPairedZero p hp_pv
  have heff₁ : S₁.effDim = S.effDim := (S.fixPairedZero_spec hcomp p hp_pv).2.2.2.1
  have hno_dead₁ : ∀ u ∈ S₁.gateVars, S₁.output.wire ≠ some u → (S₁.gateChildren u).Nonempty := by
    intro u hu hout₁
    have hu_S : u ∈ S.gateVars := hu
    have hu_ne_p : u ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hp_par (h ▸ hu_S)
    have hout_S : S.output.wire ≠ some u := by
      intro hout_eq
      apply hout₁
      dsimp [S₁, fixPairedZero, rerouteSemiOutput]
      simp [hout_eq, hu_ne_p]
    rcases hno_dead u hu_S hout_S with ⟨g, hgu⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgu).1, ?_⟩⟩
    dsimp [S₁, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · left; rw [hl]; simp [hu_ne_p]
    · right; rw [hr]; simp [hu_ne_p]
  let M₀ : Finset ℕ := {g₀}
  let K_pin : Finset ℕ := S.gateChildren p
  have hg₀_gv : g₀ ∈ S₁.gateVars := (Finset.mem_filter.mp hg₀_ch).1
  have hM₀_sub : M₀ ⊆ S₁.gateVars := Finset.singleton_subset_iff.mpr hg₀_gv
  have hKpin_sub : K_pin ⊆ S₁.gateVars := fun g hg => (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    dsimp [S₁, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  have hM₀_min₁ : ∀ g ∈ M₀,
      (∀ u ∈ S₁.gateVars, (S₁.gates g).left ≠ some u) ∧
      (∀ u ∈ S₁.gateVars, (S₁.gates g).right ≠ some u) := by
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · dsimp [S₁, fixPairedZero, rerouteSemiGate]
      by_cases h1 : (S.gates g₀).left = some p
      · simp [h1]
      · simp [h1, hg₀_min.1 u hu]
    · dsimp [S₁, fixPairedZero, rerouteSemiGate]
      by_cases h1 : (S.gates g₀).right = some p
      · simp [h1]
      · simp [h1, hg₀_min.2 u hu]
  rcases S₁.exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin
      hdisp hc₁ (heff₁ ▸ heff) hno_dead₁ M₀ K_pin hM₀_sub
      (fun g hg => Finset.mem_singleton.mp hg ▸ hg₀_const)
      hM₀_min₁ hKpin_sub hKpin_none with
    ⟨K, _, hK_sub, hK_val, hcount⟩
  rcases S₁.deletePureAndConstGates_exists hc₁ K K_pin hK_sub hK_val hKpin_sub hKpin_none with
    ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, _, hcard₂, hdeg0₂, _, hmeas_le₂, _⟩
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S₁ S₂ ∅
    hpar₂ hpv₂ (fun z _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂
  have hpsi_sub := hm.2.2.2.2.2.2
  have hM₀_in_pin : M₀ ⊆ K_pin := Finset.singleton_subset_iff.mpr hg₀_ch
  have hsd_card : (K_pin \ M₀).card + M₀.card = K_pin.card :=
    Finset.card_sdiff_add_card_eq_card hM₀_in_pin
  have hM₀_card : M₀.card = 1 := Finset.card_singleton g₀
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  rw [hgv₁] at hcard₂ hpsi_sub
  change S₁.psiPotential ∅ ≤ S.psiPotential ∅ + 3 at hpsi₁
  change 2 ≤ K_pin.card at hdeg2
  refine ⟨S₂, hc₂, S₂.cheapSpanIndep_empty, ?_, lt_of_le_of_lt hmeas_le₂ hmeas₁⟩
  omega

/-- **Unpaired-Dependent Live Wire Degree `≥ 5` Empty-Bank Step
(`unpairedLive_deg_ge_five_emptyBank_psi_step`)**:
whenever a live base wire `v ∈ S.baseVars` with `projOn S.unpairedParams (S.wireImpulse v) ≠ 0`
satisfies `5 ≤ (S.gateChildren v).card`, fixing `v ← 0` via `fixUnpairedConst_cascade_psi_step`
yields `(S₃, ∅)` with `S₃.ComputesOnPairs f`, `S₃.psiPotential ∅ ≤ S.psiPotential ∅`, and
`S₃.fullMeasure < S.fullMeasure`. -/
theorem unpairedLive_deg_ge_five_emptyBank_psi_step {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    {v : ℕ} (hv : v ∈ S.baseVars)
    (hv_unp : projOn S.unpairedParams (S.wireImpulse v) ≠ 0)
    (hdeg5 : 5 ≤ (S.gateChildren v).card) :
    ∃ S₃ : FairSemiCircuit n,
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep ∅ ∧
      S₃.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₃.fullMeasure < S.fullMeasure := by
  have hdeg_v : 1 ≤ S.gateOutDeg v := by
    by_contra hlt
    have hd0 : S.gateOutDeg v = 0 := by omega
    have hch0 : S.gateChildren v = ∅ := ((S.gateOutDeg_eq_zero_iff v).mp hd0).1
    rw [hch0, Finset.card_empty] at hdeg5
    omega
  rcases S.fixUnpairedConst_cascade_psi_step ∅ hcomp S.cheapSpanIndep_empty hv hdeg_v hv_unp 0 with
    ⟨S₁, _, _, _, _, hgv₁, hgates₁, _, hv₁, hstep_fix⟩
  let S_fix := S₁.fixUnpairedConst v hv₁ 0
  let K_pin : Finset ℕ := S.gateChildren v
  have hKpin_sub : K_pin ⊆ S_fix.gateVars := by
    intro g hg
    change g ∈ S₁.gateVars
    rw [hgv₁]
    exact (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S_fix.gates g).left = none ∨ (S_fix.gates g).right = none := by
    intro g hg
    dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
    rw [hgates₁]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  rcases hstep_fix ∅ K_pin (Finset.empty_subset _) (by intro _ h; simp at h)
      hKpin_sub hKpin_none with
    ⟨S₃, R₀, hR₀_sub, _, _, hc₃, _, hpsi₃, hmeas₃⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  have hK_eq : (∅ ∪ K_pin ∪ (∅ : Finset ℕ).biUnion S_fix.gateChildren) = K_pin := by simp
  have hsd_emp : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
  rw [hK_eq, hsd_emp] at hpsi₃
  change 5 ≤ K_pin.card at hdeg5
  exact ⟨S₃, hc₃, S₃.cheapSpanIndep_empty, by omega, hmeas₃⟩


/-! ## Section E: Empty-Bank Live-Auxiliary Rank, Affine-DAG Rejection & Unconditional Bounds -/

/-- **Live-Auxiliary Rank Lower Bound (`card_liveAux_le_eLive_empty`)**:
at `R = ∅`, the projected auxiliary impulse rows `{projOn S.liveVars (S.auxImpulseRow a)}` indexed
by `a ∈ S.liveVars ∩ S.auxVars` form an `𝔽₂`-linearly independent family inside
`S.quotLiveSpace ∅`, so `(S.liveVars ∩ S.auxVars).card ≤ S.eLive ∅`. -/
theorem card_liveAux_le_eLive_empty {n : ℕ} (S : FairSemiCircuit n) :
    (S.liveVars ∩ S.auxVars).card ≤ S.eLive ∅ := by
  let A : Finset ℕ := S.liveVars ∩ S.auxVars
  let φ : A → (ℕ →₀ ZMod 2) := fun a => projOn S.liveVars (S.auxImpulseRow a.1)
  have hli : LinearIndependent (ZMod 2) φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a₀
    have hval := congrArg (fun v : ℕ →₀ ZMod 2 => v a₀.1) hc
    simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at hval
    have ha₀_live : a₀.1 ∈ S.liveVars := (Finset.mem_inter.mp a₀.2).1
    have ha₀_aux : a₀.1 ∈ S.auxVars := (Finset.mem_inter.mp a₀.2).2
    have ha₀_not_par : a₀.1 ∉ S.params := fun hp =>
      Finset.disjoint_left.mp S.disj_params_aux hp ha₀_aux
    rw [Finset.sum_eq_single a₀] at hval
    · dsimp only [φ] at hval
      rw [projOn_apply] at hval
      simp only [ha₀_live, ↓reduceIte, S.auxImpulseRow_apply ha₀_aux a₀.1, mul_one] at hval
      exact hval
    · intro b _ hne
      have hb_aux : b.1 ∈ S.auxVars := (Finset.mem_inter.mp b.2).2
      have hne_val : a₀.1 ≠ b.1 := fun h => hne (Subtype.ext h.symm)
      dsimp only [φ]
      rw [projOn_apply]
      simp [ha₀_live, S.auxImpulseRow_apply hb_aux a₀.1, hne_val, ha₀_not_par]
    · intro hnot
      exact (hnot (Finset.mem_univ a₀)).elim
  have hle : Submodule.span (ZMod 2) (Set.range φ) ≤ S.quotLiveSpace ∅ := by
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have ha_aux : a.1 ∈ S.auxVars := (Finset.mem_inter.mp a.2).2
    refine ⟨S.auxImpulseRow a.1, ⟨S.auxImpulseRow_mem_eqRowSpace ha_aux, ?_⟩, rfl⟩
    change S.auxImpulseRow a.1 ∈ LinearMap.ker (projOn (∅ : Finset ℕ))
    rw [mem_ker_projOn_iff]
    intro x hx
    exact (Finset.notMem_empty x hx).elim
  have : Module.Finite (ZMod 2) (S.quotLiveSpace ∅) :=
    finiteDimensional_of_le_range_projOn S.liveVars (S.quotLiveSpace ∅)
      (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  calc
    A.card = Fintype.card A := (Fintype.card_coe A).symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range φ)) :=
          (finrank_span_eq_card hli).symm
    _ ≤ Module.finrank (ZMod 2) (S.quotLiveSpace ∅) := Submodule.finrank_mono hle
    _ = S.eLive ∅ := rfl

/-- When every gate in `S.gateVars` has `anfQuad = 0`, every gate wire `g ∈ S.gateVars` evaluates
to an `𝔽₂`-affine functional `κ + ∑ p ∈ S.params, coeff p * u p` across all `u : ℕ → ZMod 2`. -/
lemma evalVar_affine_of_all_gates_affine {n : ℕ} (S : FairSemiCircuit n)
    (hall : ∀ g ∈ S.gateVars, anfQuad (S.gates g).op = 0) :
    ∀ g ∈ S.gateVars,
      ∃ (κ : ZMod 2) (coeff : ℕ → ZMod 2),
        ∀ u : ℕ → ZMod 2,
          S.evalVar u g = κ + ∑ p ∈ S.params, coeff p * u p := by
  have hbase : ∀ v ∈ S.baseVars,
      ∃ (κ : ZMod 2) (coeff : ℕ → ZMod 2),
        ∀ u : ℕ → ZMod 2,
          S.evalVar u v = κ + ∑ p ∈ S.params, coeff p * u p := by
    intro v hv
    refine ⟨S.evalVar 0 v, fun p => S.wireImpulse v p, fun u => ?_⟩
    rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hv u]
    congr 1
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _
  have hrec :
      ∀ (h g : ℕ), g ∈ S.gateVars → S.topo g = h →
        ∃ (κ : ZMod 2) (coeff : ℕ → ZMod 2),
          ∀ u : ℕ → ZMod 2,
            S.evalVar u g = κ + ∑ p ∈ S.params, coeff p * u p := by
    intro h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro g hg htopo
      have hoptL :
          ∃ (κL : ZMod 2) (cL : ℕ → ZMod 2),
            ∀ u : ℕ → ZMod 2,
              S.evalOpt u (S.gates g).left = κL + ∑ p ∈ S.params, cL p * u p := by
        cases hl : (S.gates g).left with
        | none => exact ⟨0, fun _ => 0, fun u => by simp [evalOpt]⟩
        | some w =>
            rcases Finset.mem_union.mp (S.gate_left_valid g hg w hl).1 with hwb | hwg
            · rcases hbase w hwb with ⟨κ, c, hc⟩
              exact ⟨κ, c, fun u => hc u⟩
            · rcases ih (S.topo w) (htopo ▸ (S.gate_left_valid g hg w hl).2 hwg) w hwg rfl with
                ⟨κ, c, hc⟩
              exact ⟨κ, c, fun u => hc u⟩
      have hoptR :
          ∃ (κR : ZMod 2) (cR : ℕ → ZMod 2),
            ∀ u : ℕ → ZMod 2,
              S.evalOpt u (S.gates g).right = κR + ∑ p ∈ S.params, cR p * u p := by
        cases hr : (S.gates g).right with
        | none => exact ⟨0, fun _ => 0, fun u => by simp [evalOpt]⟩
        | some w =>
            rcases Finset.mem_union.mp (S.gate_right_valid g hg w hr).1 with hwb | hwg
            · rcases hbase w hwb with ⟨κ, c, hc⟩
              exact ⟨κ, c, fun u => hc u⟩
            · rcases ih (S.topo w) (htopo ▸ (S.gate_right_valid g hg w hr).2 hwg) w hwg rfl with
                ⟨κ, c, hc⟩
              exact ⟨κ, c, fun u => hc u⟩
      rcases hoptL with ⟨κL, cL, hL⟩
      rcases hoptR with ⟨κR, cR, hR⟩
      let op := (S.gates g).op
      refine ⟨anfConst op + anfLeft op * κL + anfRight op * κR,
        fun p => anfLeft op * cL p + anfRight op * cR p, fun u => ?_⟩
      rw [S.evalVar_gate u hg, binaryOp_anf_eq (S.gates g).op, hall g hg]
      dsimp only [op]
      rw [zero_mul, zero_mul, add_zero]
      rw [hL u, hR u]
      have hsum :
          (∑ p ∈ S.params, (anfLeft op * cL p + anfRight op * cR p) * u p) =
            anfLeft op * (∑ p ∈ S.params, cL p * u p) +
              anfRight op * (∑ p ∈ S.params, cR p * u p) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [hsum]
      ring
  exact fun g hg => hrec (S.topo g) g hg rfl

/-- **All-Affine Gate Rejection at `d + 1 ≤ S.effDim`
(`false_of_all_gates_affine_of_effDim_gt`)**:
if `S` computes a dimension-`d` affine disperser `f` on `Z(P)` with `d + 1 ≤ S.effDim`, it is
impossible for every gate in `S.gateVars` to be affine (`anfQuad = 0`). -/
theorem false_of_all_gates_affine_of_effDim_gt {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hall : ∀ g ∈ S.gateVars, anfQuad (S.gates g).op = 0) :
    False := by
  have hfree_card : d + 1 ≤ S.freeCoords.card := by
    rw [S.card_freeCoords]; exact heff
  have hout_aff :
      ∃ (κ : ZMod 2) (coeff : ℕ → ZMod 2),
        ∀ u : ℕ → ZMod 2,
          S.eval u = κ + ∑ p ∈ S.params, coeff p * u p := by
    cases hout : S.output.wire with
    | none =>
        refine ⟨S.output.neg, fun _ => 0, fun u => ?_⟩
        simp [eval, hout, evalOpt]
    | some wOut =>
        rcases Finset.mem_union.mp (S.output_valid wOut hout) with hwb | hwg
        · refine ⟨S.evalVar 0 wOut + S.output.neg, fun p => S.wireImpulse wOut p, fun u => ?_⟩
          unfold eval
          rw [hout]
          dsimp [evalOpt]
          rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hwb u]
          have hcomm : (∑ p ∈ S.params, u p * S.wireImpulse wOut p) =
              ∑ p ∈ S.params, S.wireImpulse wOut p * u p :=
            Finset.sum_congr rfl fun p _ => mul_comm _ _
          rw [hcomm]
          ring
        · rcases S.evalVar_affine_of_all_gates_affine hall wOut hwg with ⟨κ, c, hc⟩
          refine ⟨κ + S.output.neg, c, fun u => ?_⟩
          unfold eval
          rw [hout]
          dsimp [evalOpt]
          rw [hc u]
          ring
  rcases hout_aff with ⟨κ, coeff, heval_all⟩
  have heval_free :
      ∀ u : ℕ → ZMod 2, (∀ p, p ∉ S.freeCoords → u p = 0) →
        S.eval u = κ + ∑ p ∈ S.freeCoords, coeff p * u p := by
    intro u hu
    rw [heval_all u]
    congr 1
    symm
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro p _ hp_nf
    rw [hu p hp_nf, mul_zero]
  rcases S.exists_subspace_fixing_affine_on_coords S.freeCoords
      (Finset.Subset.refl _) hfree_card κ coeff with
    hall0 | ⟨uBase, M, hu_supp, hM_supp, hMinj, hzero⟩
  · apply S.false_of_constant_on_freeCoords hdisp hcomp (by omega) κ
    intro u hu
    rw [heval_free u hu]
    have hsum : (∑ p ∈ S.freeCoords, coeff p * u p) = 0 :=
      Finset.sum_eq_zero fun p hp => by rw [hall0 p hp, zero_mul]
    rw [hsum, add_zero]
  · apply S.false_of_constant_on_param_subspace hdisp hcomp uBase M
      (fun p hp => hu_supp p (fun hF => hp (Finset.sdiff_subset hF)))
      (fun w p hp => hM_supp w p (fun hF => hp (Finset.sdiff_subset hF)))
      hMinj
      (by
        intro w
        apply S.inPairZeroSet_of_zero_on_halfPairs
        intro p hp_half
        have hnotF : p ∉ S.freeCoords := by simp [freeCoords, hp_half]
        simp [hu_supp p hnotF, hM_supp w p hnotF])
      0
    intro w
    rw [heval_free (uBase + M w)]
    · exact hzero w
    · intro p hpF
      simp [hu_supp p hpF, hM_supp w p hpF]

/-- Every state `S` computing a dimension-`d` affine disperser `f` on `Z(P)` at `d + 1 ≤ S.effDim`
contains at least one quadratic gate (`anfQuad = 1`). -/
theorem exists_quadratic_gate_of_effDim_gt {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) :
    ∃ g ∈ S.gateVars, anfQuad (S.gates g).op = 1 := by
  by_contra hno
  push Not at hno
  refine S.false_of_all_gates_affine_of_effDim_gt hdisp hcomp heff fun g hg => ?_
  rcases zmod_two_eq_zero_or_one (anfQuad (S.gates g).op) with h0 | h1
  · exact h0
  · exact (hno g hg h1).elim

/-- Basis-coordinate expansion in `S.eqRowSpace`: every `v ∈ S.eqRowSpace` expands uniquely as
`v = ∑ w ∈ S.auxVars, (v w) • S.auxImpulseRow w`. -/
lemma eqRowSpace_eq_sum_auxImpulseRow {n : ℕ} (S : FairSemiCircuit n)
    {v : ℕ →₀ ZMod 2} (hv : v ∈ S.eqRowSpace) :
    v = ∑ w ∈ S.auxVars, (v w) • S.auxImpulseRow w := by
  rw [S.eqRowSpace_eq_span_auxImpulseRow.1] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨w₀, hw₀, rfl⟩
    symm
    rw [Finset.sum_eq_single w₀]
    · rw [S.auxImpulseRow_apply hw₀ w₀]
      simp
    · intro w hw hne
      have hw₀_not_par : w₀ ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hw₀
      rw [S.auxImpulseRow_apply hw₀ w]
      have hw_not_par : w ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hw
      simp [hne, hw_not_par]
    · intro hnot
      exact (hnot hw₀).elim
  · symm
    refine Finset.sum_eq_zero fun w _ => ?_
    simp
  · intro x y _ _ hx hy
    have hsum :
        (∑ w ∈ S.auxVars, ((x + y) w) • S.auxImpulseRow w) =
          (∑ w ∈ S.auxVars, (x w) • S.auxImpulseRow w) +
            (∑ w ∈ S.auxVars, (y w) • S.auxImpulseRow w) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finsupp.coe_add, Pi.add_apply, add_smul]
    rw [hsum, ← hx, ← hy]
  · intro c x _ hx
    have hsum :
        (∑ w ∈ S.auxVars, ((c • x) w) • S.auxImpulseRow w) =
          c • (∑ w ∈ S.auxVars, (x w) • S.auxImpulseRow w) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul]
    rw [hsum, ← hx]

lemma substLin_none_apply_of_ne (src z : ℕ) (v : ℕ →₀ ZMod 2) (hne : z ≠ src) :
    substLin src none v z = v z := by
  change v z + (v src) * substTargetVec src none z = v z
  simp [substTargetVec, hne]

/-- **Unrolling a `homFree` Half-Pair at `R = ∅` (`homFreeHalfPair_fixPairedZero_emptyBank_psi_step`)**:
for any `p ∈ S.homFreeHalfPairs`, setting `p ← 0` (`fixPairedZero p`) converts `S.partner p` into a
`kFree` variable in `S'.u0Vars`, preserving `ComputesOnPairs f`, satisfying
`S'.psiPotential ∅ ≤ S.psiPotential ∅`, and strictly decreasing `fullMeasure`. -/
theorem homFreeHalfPair_fixPairedZero_emptyBank_psi_step {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    {p : ℕ} (hp : p ∈ S.homFreeHalfPairs) :
    let hp_pv : p ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hp).1
    let S' := S.fixPairedZero p hp_pv
    S'.ComputesOnPairs f ∧
    S'.CheapSpanIndep ∅ ∧
    S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
    S'.fullMeasure < S.fullMeasure := by
  intro hp_pv S'
  let r := S.partner p
  have hspec := S.fixPairedZero_spec hcomp p hp_pv
  have hp_param : p ∈ S.params := S.paired_sub hp_pv
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp_pv
  have hr_param : r ∈ S.params := S.paired_sub hr_pv
  have hr_ne_p : r ≠ p := S.partner_ne p hp_pv
  have hr_deg0 : S.gateOutDeg r = 0 := (S.mem_homFreeHalfPairs_sub hp).2.2
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp_pv
  have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
  have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase p :=
    Finset.erase_subset r (S.pairedVars.erase p)
  rcases substSpecialization_core S S' p none 0 hp_param (by simp) rfl rfl rfl
      (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hp_not_u0 (by simp) with
    ⟨hbase', hdeg_other, hu0_sub, _, heq_map, _, hrkOn_old, _, helive_mono, hhf_pres⟩
  have hu0' : S'.u0Vars = insert r S.u0Vars := by
    ext z
    simp only [Finset.mem_insert]
    constructor
    · intro hz'
      rcases Finset.mem_filter.mp hz' with ⟨hz_sd', hz_deg'⟩
      rcases Finset.mem_sdiff.mp hz_sd' with ⟨hz_base', hz_not_pv'⟩
      rw [hbase'] at hz_base'
      rcases Finset.mem_erase.mp hz_base' with ⟨hzp, hz_base⟩
      by_cases hzr : z = r
      · exact Or.inl hzr
      · right
        have hz_not_pv : z ∉ S.pairedVars := fun hpv =>
          hz_not_pv' (Finset.mem_erase.mpr ⟨hzr, Finset.mem_erase.mpr ⟨hzp, hpv⟩⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_base, hz_not_pv⟩,
          (hdeg_other z hzp (by simp)).symm.trans hz_deg'⟩
    · rintro (rfl | hz)
      · have hr_base' : r ∈ S'.baseVars := by
          rw [hbase']; exact Finset.mem_erase.mpr ⟨hr_ne_p, Finset.mem_union_left _ hr_param⟩
        have hr_not_pv' : r ∉ S'.pairedVars := Finset.notMem_erase r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr_base', hr_not_pv'⟩,
          (hdeg_other r hr_ne_p (by simp)).trans hr_deg0⟩
      · exact hu0_sub hz
  -- `projOn S.u0Vars` restricted to `S'.eqRowSpace.map (projOn S'.u0Vars)` has trivial kernel:
  have hrk0_le : S'.rk0 ≤ S.rk0 := by
    let W' := S'.eqRowSpace.map (projOn S'.u0Vars)
    let W := S'.eqRowSpace.map (projOn S.u0Vars)
    let π : W' →ₗ[ZMod 2] W :=
      { toFun := fun w => ⟨projOn S.u0Vars w.1, by
          rcases w.2 with ⟨y, hy, hy_eq⟩
          refine ⟨y, hy, ?_⟩
          rw [← hy_eq]
          ext z
          simp only [projOn_apply, hu0', Finset.mem_insert]
          by_cases hzu : z ∈ S.u0Vars <;> simp [hzu]⟩
        map_add' := fun a b => Subtype.ext (map_add (projOn S.u0Vars) a.1 b.1)
        map_smul' := fun c a => Subtype.ext (map_smul (projOn S.u0Vars) c a.1) }
    have hπ_inj : Function.Injective π := by
      intro w₁ w₂ hEq
      suffices hdiff : w₁ - w₂ = 0 by exact sub_eq_zero.mp hdiff
      have hw_u0 : projOn S.u0Vars (w₁ - w₂).1 = 0 := by
        have hEq_val : projOn S.u0Vars w₁.1 = projOn S.u0Vars w₂.1 := congrArg Subtype.val hEq
        change projOn S.u0Vars (w₁.1 - w₂.1) = 0
        rw [LinearMap.map_sub, hEq_val, sub_self]
      rcases (w₁ - w₂).2 with ⟨y, hy, hy_eq⟩
      rw [heq_map] at hy
      rcases hy with ⟨v, hv_eq, rfl⟩
      have hv_ker : v ∈ LinearMap.ker (projOn S.u0Vars) := by
        rw [mem_ker_projOn_iff]
        intro z hz
        have hzp : z ≠ p := fun h => hp_not_u0 (h ▸ hz)
        have h0 := congrArg (fun f : ℕ →₀ ZMod 2 => f z) hw_u0
        rw [← hy_eq] at h0
        simp only [projOn_apply, hu0', Finset.mem_insert, hz, or_true, ↓reduceIte,
          Finsupp.coe_zero, Pi.zero_apply, substLin_none_apply_of_ne p z v hzp] at h0
        simpa using h0
      unfold homFreeHalfPairs at hp
      classical
      rcases (Finset.mem_filter.mp hp).2 with ⟨_, _, hquot0⟩
      have hlive_mem : projOn S.liveVars v ∈ S.quotLiveSpace S.u0Vars :=
        ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
      have hr_live : r ∈ S.liveVars :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hr_param, hr_not_u0⟩
      have hvr0 : v r = 0 := by
        have h2 := (hquot0 _ hlive_mem).2
        change (projOn S.liveVars v) r = 0 at h2
        rw [projOn_apply] at h2
        simpa [hr_live] using h2
      apply Subtype.ext
      rw [Submodule.coe_zero, ← hy_eq]
      ext z
      rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hz' : z ∈ S'.u0Vars
      · simp only [hz', ↓reduceIte]
        rw [hu0'] at hz'
        rcases Finset.mem_insert.mp hz' with rfl | hzu
        · rw [substLin_none_apply_of_ne p r v hr_ne_p, hvr0]
        · have hzp : z ≠ p := fun h => hp_not_u0 (h ▸ hzu)
          have hvz0 := (mem_ker_projOn_iff S.u0Vars v).mp hv_ker z hzu
          rw [substLin_none_apply_of_ne p z v hzp, hvz0]
      · simp [hz']
    have : Module.Finite (ZMod 2) W' :=
      finiteDimensional_of_le_range_projOn S'.u0Vars W'
        (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
    have : Module.Finite (ZMod 2) W :=
      finiteDimensional_of_le_range_projOn S.u0Vars W
        (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
    have hle_W : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W :=
      LinearMap.finrank_le_finrank_of_injective hπ_inj
    have hW_eq : Module.finrank (ZMod 2) W = S.rk0 := hrkOn_old
    change Module.finrank (ZMod 2) W' ≤ S.rk0
    exact hW_eq ▸ hle_W
  have hkfree_inc : S.kFree + 1 ≤ S'.kFree := by
    have hcard_u0 : S'.u0Vars.card = S.u0Vars.card + 1 := by
      rw [hu0', Finset.card_insert_of_notMem hr_not_u0]
    have hb := S.rk0_le_card_u0Vars
    unfold kFree
    omega
  have hqhf_er : S.qHomFree ≤ S'.qHomFree + 1 := by
    have hsub : S.homFreeHalfPairs.erase p ⊆ S'.homFreeHalfPairs := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqp, hq_hf⟩
      have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq_hf).1
      have hqr : q ≠ r := by
        intro hEq
        unfold homFreeHalfPairs at hp hq_hf
        classical
        have hlt_p : p < r := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hlt_q : q < S.partner q := (Finset.mem_filter.mp (Finset.mem_filter.mp hq_hf).1).2
        rw [hEq, S.partner_invol p hp_pv] at hlt_q
        omega
      exact hhf_pres q hq_hf (Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq_pv⟩⟩)
        (by simp)
    have h1 : (S.homFreeHalfPairs.erase p).card + 1 = S.qHomFree :=
      Finset.card_erase_add_one hp
    have h2 : (S.homFreeHalfPairs.erase p).card ≤ S'.qHomFree :=
      Finset.card_le_card hsub
    omega
  have helive_le : S'.eLive ∅ ≤ S.eLive ∅ := helive_mono ∅ (Finset.empty_subset _)
  have hnp : S'.numPairs + 1 = S.numPairs := hspec.2.2.1
  have heff : S'.effDim = S.effDim := hspec.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hqb1 := S.qHomFree_le_numPairs
  have hqb2 := S'.qHomFree_le_numPairs
  have hgv : S'.gateVars.card = S.gateVars.card := rfl
  refine ⟨hspec.1, S'.cheapSpanIndep_empty, ?_, ?_⟩
  · have hd1 := S.psiPotential_add_twelve_mul_effDim ∅
    have hd2 := S'.psiPotential_add_twelve_mul_effDim ∅
    omega
  · unfold fullMeasure
    have hmeas : S'.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2.2
    omega

/-- In any `IsEmptyBankReduced` state `S`, no dead non-output gates exist. -/
lemma emptyBankReduced_no_dead_gate {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f) :
    ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty := by
  intro u hu hout
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hstep := S.deleteUnusedGate_psi_step ∅ hcomp S.cheapSpanIndep_empty u hu hemp hout
  exact hred ⟨_, hstep.1, by omega, hstep.2.2.2⟩

/-- In any `IsEmptyBankReduced` state `S`, `S.homFreeHalfPairs = ∅` and `S.qHomFree = 0`. -/
lemma emptyBankReduced_homFreeHalfPairs_eq_empty {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f) :
    S.homFreeHalfPairs = ∅ ∧ S.qHomFree = 0 := by
  have hemp : S.homFreeHalfPairs = ∅ := by
    ext p
    simp only [Finset.notMem_empty, iff_false]
    intro hp
    have hstep := S.homFreeHalfPair_fixPairedZero_emptyBank_psi_step hcomp hp
    exact hred ⟨_, hstep.1, hstep.2.2.1, hstep.2.2.2⟩
  exact ⟨hemp, by unfold qHomFree; rw [hemp, Finset.card_empty]⟩

/-- **Unconditional Paired-Variable Degree `≥ 3` Empty-Bank Step
(`pairedVar_deg_ge_three_emptyBank_psi_step`)**:
for **any** `p ∈ S.pairedVars` (without requiring `bothActive p`!), if `3 ≤ (S.gateChildren p).card`,
setting `p ← 0` (`fixPairedZero p`) and cascading `S.gateChildren p` yields `S₂` with
`S₂.ComputesOnPairs f`, `S₂.psiPotential ∅ ≤ S.psiPotential ∅`, and
`S₂.fullMeasure < S.fullMeasure`. -/
theorem pairedVar_deg_ge_three_emptyBank_psi_step {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    {p : ℕ} (hp : p ∈ S.pairedVars)
    (hdeg3 : 3 ≤ (S.gateChildren p).card) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.CheapSpanIndep ∅ ∧
      S₂.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₂.fullMeasure < S.fullMeasure := by
  have hp_deg_pos : 1 ≤ S.gateOutDeg p := by
    by_contra hlt
    have hd0 : S.gateOutDeg p = 0 := by omega
    have hch0 : S.gateChildren p = ∅ := ((S.gateOutDeg_eq_zero_iff p).mp hd0).1
    rw [hch0, Finset.card_empty] at hdeg3; omega
  have hp_nhf : p ∉ S.homFreeHalfPairs := fun hhf => by
    have hd0 := (S.mem_homFreeHalfPairs_sub hhf).2.1; omega
  have hr_nhf : S.partner p ∉ S.homFreeHalfPairs := fun hhf => by
    have hd0 := (S.mem_homFreeHalfPairs_sub hhf).2.2
    rw [S.partner_invol p hp] at hd0; omega
  rcases S.fixPairedZero_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp hp_nhf hr_nhf with
    ⟨R₀, hR₀_sub, _, hc₁, _, hkfree_le, _, _, hpsi_raw, hmeas₁⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  let S₁ := S.fixPairedZero p hp
  let K_pin : Finset ℕ := S.gateChildren p
  have hKpin_sub : K_pin ⊆ S₁.gateVars := fun g hg => (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    dsimp [S₁, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  rcases S₁.deletePureAndConstGates_exists hc₁ ∅ K_pin
      (Finset.empty_subset _) (by intro _ h; simp at h) hKpin_sub hKpin_none with
    ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, _, hcard₂, hdeg0₂, _, hmeas_le₂, _⟩
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S₁ S₂ ∅
    hpar₂ hpv₂ (fun z _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂
  have hpsi_sub := hm.2.2.2.2.2.2
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  have hK_eq : (∅ ∪ K_pin ∪ (∅ : Finset ℕ).biUnion S₁.gateChildren) = K_pin := by simp
  have hsd0 : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
  rw [hK_eq, hgv₁] at hcard₂
  rw [hgv₁] at hpsi_sub
  have hk1 : S.kFree ≤ S₁.kFree := hkfree_le
  change S₁.psiPotential ∅ + 7 * ((S₁.kFree : ℤ) - (S.kFree : ℤ)) ≤
    S.psiPotential ∅ + 3 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi_raw
  rw [hsd0] at hpsi_raw
  change 3 ≤ K_pin.card at hdeg3
  refine ⟨S₂, hc₂, S₂.cheapSpanIndep_empty, ?_, lt_of_le_of_lt hmeas_le₂ hmeas₁⟩
  omega

/-- **Unconditional Paired-Variable Degree `≥ 2` `0`-Annihilated Minimal-Gate Step
(`pairedVar_zeroAnnihilates_minimal_emptyBank_psi_step`)**:
for **any** `p ∈ S.pairedVars` (without requiring `bothActive p`!), if `2 ≤ (S.gateChildren p).card`
and `p ← 0` constantizes a minimal gate `g₀ ∈ S.gateChildren p`, cascading `{none} ∪ K_*` closure
plus `S.gateChildren p` yields `S₂` with `S₂.psiPotential ∅ ≤ S.psiPotential ∅` and
`S₂.fullMeasure < S.fullMeasure`. -/
theorem pairedVar_zeroAnnihilates_minimal_emptyBank_psi_step {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    {p g₀ : ℕ} (hp : p ∈ S.pairedVars)
    (hdeg2 : 2 ≤ (S.gateChildren p).card)
    (hg₀_ch : g₀ ∈ S.gateChildren p)
    (hg₀_min :
      (∀ u ∈ S.gateVars, (S.gates g₀).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g₀).right ≠ some u))
    (hg₀_const : ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2,
        (S.fixPairedZero p hp).inPairZeroSet u →
        (S.fixPairedZero p hp).evalVar u g₀ = γ) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.CheapSpanIndep ∅ ∧
      S₂.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₂.fullMeasure < S.fullMeasure := by
  have hp_par : p ∈ S.params := S.paired_sub hp
  have hp_deg_pos : 1 ≤ S.gateOutDeg p := by
    by_contra hlt
    have hd0 : S.gateOutDeg p = 0 := by omega
    have hch0 : S.gateChildren p = ∅ := ((S.gateOutDeg_eq_zero_iff p).mp hd0).1
    rw [hch0, Finset.card_empty] at hdeg2; omega
  have hp_nhf : p ∉ S.homFreeHalfPairs := fun hhf => by
    have hd0 := (S.mem_homFreeHalfPairs_sub hhf).2.1; omega
  have hr_nhf : S.partner p ∉ S.homFreeHalfPairs := fun hhf => by
    have hd0 := (S.mem_homFreeHalfPairs_sub hhf).2.2
    rw [S.partner_invol p hp] at hd0; omega
  rcases S.fixPairedZero_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp hp_nhf hr_nhf with
    ⟨R₀, hR₀_sub, _, hc₁, _, hkfree_le, _, _, hpsi_raw, hmeas₁⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  let S₁ := S.fixPairedZero p hp
  have heff₁ : S₁.effDim = S.effDim := (S.fixPairedZero_spec hcomp p hp).2.2.2.1
  have hno_dead₁ : ∀ u ∈ S₁.gateVars, S₁.output.wire ≠ some u → (S₁.gateChildren u).Nonempty := by
    intro u hu hout₁
    have hu_S : u ∈ S.gateVars := hu
    have hu_ne_p : u ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hp_par (h ▸ hu_S)
    have hout_S : S.output.wire ≠ some u := by
      intro hout_eq
      apply hout₁
      dsimp [S₁, fixPairedZero, rerouteSemiOutput]
      simp [hout_eq, hu_ne_p]
    rcases hno_dead u hu_S hout_S with ⟨g, hgu⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgu).1, ?_⟩⟩
    dsimp [S₁, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · left; rw [hl]; simp [hu_ne_p]
    · right; rw [hr]; simp [hu_ne_p]
  let M₀ : Finset ℕ := {g₀}
  let K_pin : Finset ℕ := S.gateChildren p
  have hg₀_gv : g₀ ∈ S₁.gateVars := (Finset.mem_filter.mp hg₀_ch).1
  have hM₀_sub : M₀ ⊆ S₁.gateVars := Finset.singleton_subset_iff.mpr hg₀_gv
  have hKpin_sub : K_pin ⊆ S₁.gateVars := fun g hg => (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    dsimp [S₁, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  have hM₀_min₁ : ∀ g ∈ M₀,
      (∀ u ∈ S₁.gateVars, (S₁.gates g).left ≠ some u) ∧
      (∀ u ∈ S₁.gateVars, (S₁.gates g).right ≠ some u) := by
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · dsimp [S₁, fixPairedZero, rerouteSemiGate]
      by_cases h1 : (S.gates g₀).left = some p
      · simp [h1]
      · simp [h1, hg₀_min.1 u hu]
    · dsimp [S₁, fixPairedZero, rerouteSemiGate]
      by_cases h1 : (S.gates g₀).right = some p
      · simp [h1]
      · simp [h1, hg₀_min.2 u hu]
  rcases S₁.exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin
      hdisp hc₁ (heff₁ ▸ heff) hno_dead₁ M₀ K_pin hM₀_sub
      (fun g hg => Finset.mem_singleton.mp hg ▸ hg₀_const)
      hM₀_min₁ hKpin_sub hKpin_none with
    ⟨K, _, hK_sub, hK_val, hcount⟩
  rcases S₁.deletePureAndConstGates_exists hc₁ K K_pin hK_sub hK_val hKpin_sub hKpin_none with
    ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, _, hcard₂, hdeg0₂, _, hmeas_le₂, _⟩
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S₁ S₂ ∅
    hpar₂ hpv₂ (fun z _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂
  have hpsi_sub := hm.2.2.2.2.2.2
  have hM₀_in_pin : M₀ ⊆ K_pin := Finset.singleton_subset_iff.mpr hg₀_ch
  have hsd_card : (K_pin \ M₀).card + M₀.card = K_pin.card :=
    Finset.card_sdiff_add_card_eq_card hM₀_in_pin
  have hM₀_card : M₀.card = 1 := Finset.card_singleton g₀
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  have hsd0 : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
  rw [hgv₁] at hcard₂ hpsi_sub
  have hk1 : S.kFree ≤ S₁.kFree := hkfree_le
  change S₁.psiPotential ∅ + 7 * ((S₁.kFree : ℤ) - (S.kFree : ℤ)) ≤
    S.psiPotential ∅ + 3 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi_raw
  rw [hsd0] at hpsi_raw
  change 2 ≤ K_pin.card at hdeg2
  refine ⟨S₂, hc₂, S₂.cheapSpanIndep_empty, ?_, lt_of_le_of_lt hmeas_le₂ hmeas₁⟩
  omega

/-- **Live-Impulse Activity of Every Paired Parameter (`emptyBankReduced_pairedVar_active_in_gate_or_liveAux`)**:
in any `IsEmptyBankReduced` state `S`, every `p ∈ S.pairedVars` either directly feeds at least one
gate/output (`1 ≤ S.gateOutDeg p`) or appears with coefficient `1` in `S.wireImpulse a` for some
live auxiliary wire `a ∈ S.liveVars ∩ S.auxVars`. (Otherwise fixing `S.partner p ← 0` births a new
`kFree` variable and achieves `ΔΨ ≤ +3 - 7 = -4 < 0`.) -/
theorem emptyBankReduced_pairedVar_active_in_gate_or_liveAux {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    1 ≤ S.gateOutDeg p ∨ ∃ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 1 := by
  by_cases hdeg : 1 ≤ S.gateOutDeg p
  · exact Or.inl hdeg
  · right
    have hd_p0 : S.gateOutDeg p = 0 := by omega
    by_contra hno
    push Not at hno
    have hno_zero : ∀ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 0 := by
      intro a ha
      rcases zmod_two_eq_zero_or_one (S.wireImpulse a p) with h0 | h1
      · exact h0
      · exact (hno a ha h1).elim
    have hhf_emp := (S.emptyBankReduced_homFreeHalfPairs_eq_empty hcomp hred).1
    let r := S.partner p
    have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
    have hr_nhf : r ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty r
    have hp_nhf : S.partner r ∉ S.homFreeHalfPairs := by
      rw [hhf_emp]; exact Finset.notMem_empty _
    rcases S.fixPairedZero_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty r hr_pv hr_nhf hp_nhf
      with ⟨R₀, hR₀_sub, _, hc', _, _, hu0_fn, _, hpsi_raw, hmeas'⟩
    have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
    subst hR₀_emp
    let S' := S.fixPairedZero r hr_pv
    have hspec := S.fixPairedZero_spec hcomp r hr_pv
    have hr_par : r ∈ S.params := S.paired_sub hr_pv
    have hp_par : p ∈ S.params := S.paired_sub hp
    have hp_ne_r : p ≠ r := Ne.symm (S.partner_ne p hp)
    have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
    have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
    have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase r :=
      Finset.erase_subset (S.partner r) (S.pairedVars.erase r)
    rcases substSpecialization_core S S' r none 0 hr_par (by simp) rfl rfl rfl
        (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hr_not_u0 (by simp) with
      ⟨_, _, _, _, heq_map, _, hrkOn_old, _, _, _⟩
    have hu0' : S'.u0Vars = insert p S.u0Vars := by
      have hpr : S.partner r = p := S.partner_invol p hp
      have h1 := hu0_fn (hpr ▸ hd_p0)
      rwa [hpr] at h1
    have hrk0_le : S'.rk0 ≤ S.rk0 := by
      let W' := S'.eqRowSpace.map (projOn S'.u0Vars)
      let W := S'.eqRowSpace.map (projOn S.u0Vars)
      let π : W' →ₗ[ZMod 2] W :=
        { toFun := fun w => ⟨projOn S.u0Vars w.1, by
            rcases w.2 with ⟨y, hy, hy_eq⟩
            refine ⟨y, hy, ?_⟩
            rw [← hy_eq]
            ext z
            simp only [projOn_apply, hu0', Finset.mem_insert]
            by_cases hzu : z ∈ S.u0Vars <;> simp [hzu]⟩
          map_add' := fun a b => Subtype.ext (map_add (projOn S.u0Vars) a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul (projOn S.u0Vars) c a.1) }
      have hπ_inj : Function.Injective π := by
        intro w₁ w₂ hEq
        suffices hdiff : w₁ - w₂ = 0 by exact sub_eq_zero.mp hdiff
        have hw_u0 : projOn S.u0Vars (w₁ - w₂).1 = 0 := by
          have hEq_val : projOn S.u0Vars w₁.1 = projOn S.u0Vars w₂.1 := congrArg Subtype.val hEq
          change projOn S.u0Vars (w₁.1 - w₂.1) = 0
          rw [LinearMap.map_sub, hEq_val, sub_self]
        rcases (w₁ - w₂).2 with ⟨y, hy, hy_eq⟩
        rw [heq_map] at hy
        rcases hy with ⟨v, hv_eq, rfl⟩
        have hv_ker : ∀ z ∈ S.u0Vars, v z = 0 := by
          intro z hz
          have hzr : z ≠ r := fun h => hr_not_u0 (h ▸ hz)
          have h0 := congrArg (fun f : ℕ →₀ ZMod 2 => f z) hw_u0
          rw [← hy_eq] at h0
          simp only [projOn_apply, hu0', Finset.mem_insert, hz, or_true, ↓reduceIte,
            Finsupp.coe_zero, Pi.zero_apply, substLin_none_apply_of_ne r z v hzr] at h0
          simpa using h0
        have hvp0 : v p = 0 := by
          rw [S.eqRowSpace_eq_sum_auxImpulseRow hv_eq, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          by_cases ha_u0 : a ∈ S.u0Vars
          · rw [hv_ker a ha_u0, zero_mul]
          · have ha_live : a ∈ S.liveVars :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha, ha_u0⟩
            have ha_ne_p : p ≠ a := fun h =>
              Finset.disjoint_left.mp S.disj_params_aux hp_par (h ▸ ha)
            have ha_np : a ∉ S.params := fun h =>
              Finset.disjoint_left.mp S.disj_params_aux h ha
            have himp_ap : S.homImpulse p a = 0 := by
              have h0 := hno_zero a (Finset.mem_inter.mpr ⟨ha_live, ha⟩)
              rw [S.wireImpulse_apply] at h0
              simpa [hp_par, ha_np, ha] using h0
            rw [S.auxImpulseRow_apply ha p]
            simp [ha_ne_p, hp_par, himp_ap]
        apply Subtype.ext
        rw [Submodule.coe_zero, ← hy_eq]
        ext z
        rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hz' : z ∈ S'.u0Vars
        · simp only [hz', ↓reduceIte]
          rw [hu0'] at hz'
          rcases Finset.mem_insert.mp hz' with hzp | hzu
          · subst z
            rw [substLin_none_apply_of_ne r p v hp_ne_r, hvp0]
          · have hzr : z ≠ r := fun h => hr_not_u0 (h ▸ hzu)
            rw [substLin_none_apply_of_ne r z v hzr, hv_ker z hzu]
        · simp [hz']
      have : Module.Finite (ZMod 2) W' :=
        finiteDimensional_of_le_range_projOn S'.u0Vars W'
          (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      have : Module.Finite (ZMod 2) W :=
        finiteDimensional_of_le_range_projOn S.u0Vars W
          (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      have hle_W : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W :=
        LinearMap.finrank_le_finrank_of_injective hπ_inj
      have hW_eq : Module.finrank (ZMod 2) W = S.rk0 := hrkOn_old
      change Module.finrank (ZMod 2) W' ≤ S.rk0
      exact hW_eq ▸ hle_W
    have hkfree_inc : S.kFree + 1 ≤ S'.kFree := by
      have hcard_u0 : S'.u0Vars.card = S.u0Vars.card + 1 := by
        rw [hu0', Finset.card_insert_of_notMem hp_not_u0]
      have hb := S.rk0_le_card_u0Vars
      unfold kFree
      omega
    have hsd0 : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
    change S'.psiPotential ∅ + 7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤
      S.psiPotential ∅ + 3 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi_raw
    rw [hsd0] at hpsi_raw
    exact hred ⟨S', hc', by omega, hmeas'⟩

/-! ## Section F: Upgraded Unpaired Minimal-Gate Annihilation & Multi-Pair Half-Zeroing (`MatchCover_0`) -/

/-- **Unpaired-Dependent Minimal-Gate Annihilation + `{none} ∪ K_*` Closure Master Step**:
if `S` computes a dimension-`d` affine disperser `f` on `Z(P)` at `d + 1 ≤ S.effDim` with no dead
non-output gates, `v ∈ S.baseVars` (`projOn S.unpairedParams (S.wireImpulse v) ≠ 0`) feeds a set
`M₀ ⊆ S.gateChildren v` of minimal quadratic gates (`anfQuad = 1`) all annihilated by the same
constant `c ∈ ZMod 2` on `v`, and `4 ≤ M₀.card + (S.gateChildren v).card` (e.g. `M₀.card = 1` with
`4 ≤ (S.gateChildren v).card`, or `2 ≤ M₀.card` with `3 ≤ (S.gateChildren v).card`), then fixing
`v ← c` and cascading `{none} ∪ K_*` closure plus `S.gateChildren v` yields `S₃` with
`S₃.ComputesOnPairs f`, `S₃.psiPotential ∅ ≤ S.psiPotential ∅`, and
`S₃.fullMeasure < S.fullMeasure`. -/
theorem unpairedLive_annihilates_minimalSet_emptyBank_psi_step {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    {v : ℕ} (hv : v ∈ S.baseVars)
    (hv_unp : projOn S.unpairedParams (S.wireImpulse v) ≠ 0)
    (c : ZMod 2) (M₀ : Finset ℕ)
    (hM₀_sub_pin : M₀ ⊆ S.gateChildren v)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hM₀_ann : ∀ g ∈ M₀, ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g).left = some v → (S.gates g).op c b = γ) ∧
      ((S.gates g).right = some v → (S.gates g).op a c = γ))
    (hbudget : 5 ≤ M₀.card + (S.gateChildren v).card) :
    ∃ S₃ : FairSemiCircuit n,
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep ∅ ∧
      S₃.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₃.fullMeasure < S.fullMeasure := by
  classical
  have hdeg_v : 1 ≤ S.gateOutDeg v := by
    by_contra hlt
    have hd0 : S.gateOutDeg v = 0 := by omega
    have hch0 : S.gateChildren v = ∅ := ((S.gateOutDeg_eq_zero_iff v).mp hd0).1
    have hM₀_emp : M₀ = ∅ := Finset.subset_empty.mp (hch0 ▸ hM₀_sub_pin)
    rw [hch0, hM₀_emp, Finset.card_empty] at hbudget
    omega
  have hex_x : ∃ x ∈ S.unpairedParams, S.wireImpulse v x = 1 := by
    by_contra hno
    push Not at hno
    apply hv_unp
    ext z
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · simp only [hzu, ↓reduceIte]
      rcases zmod_two_eq_zero_or_one (S.wireImpulse v z) with h0 | h1
      · exact h0
      · exact (hno z hzu h1).elim
    · simp [hzu]
  rcases hex_x with ⟨x, hx_unp, hxv1⟩
  have hswap :
      ∃ S₁ : FairSemiCircuit n,
        S₁.ComputesOnPairs f ∧
        S₁.psiPotential ∅ = S.psiPotential ∅ ∧
        S₁.fullMeasure = S.fullMeasure ∧
        S₁.effDim = S.effDim ∧
        S₁.gateVars = S.gateVars ∧
        S₁.gates = S.gates ∧
        S₁.output = S.output ∧
        v ∈ S₁.unpairedParams := by
    rcases Finset.mem_union.mp hv with hv_par | hv_aux
    · have hv_eq_x : v = x := by
        have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
        rw [S.wireImpulse_apply] at hxv1
        simp only [hx_par, hv_par, ↓reduceIte] at hxv1
        by_contra hne
        simp [Ne.symm hne] at hxv1
      exact ⟨S, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, hv_eq_x ▸ hx_unp⟩
    · have hv_np : v ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hv_aux
      have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
      have hhom : S.homImpulse x v = 1 := by
        rw [S.wireImpulse_apply] at hxv1
        simpa [hx_par, hv_np, hv_aux] using hxv1
      rcases S.swapParamAux_psi_eq ∅ hcomp x v hx_unp hv_aux hhom with
        ⟨hc₁, _, hpsi₁, hmeas₁⟩
      have hspec₁ := S.swapParamAux_spec hcomp x v hx_unp hv_aux hhom
      let S₁ := S.swapParamAux x v hx_unp hv_aux hhom
      have hv_unp₁ : v ∈ S₁.unpairedParams := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v _, ?_⟩
        intro hv_pv
        exact hv_np (S.paired_sub hv_pv)
      exact ⟨S₁, hc₁, hpsi₁, hmeas₁, hspec₁.2.2.2.1, rfl, rfl, rfl, hv_unp₁⟩
  rcases hswap with ⟨S₁, hc₁, hpsi₁, hmeas₁, heff₁, hgv₁, hgates₁, hout₁, hv_unp₁⟩
  have hdeg_v₁ : 1 ≤ S₁.gateOutDeg v := by
    unfold gateOutDeg at hdeg_v ⊢
    rwa [hgv₁, hgates₁, hout₁]
  rcases S₁.fixUnpairedConst_psi_raw ∅ hc₁ S₁.cheapSpanIndep_empty v hv_unp₁ hdeg_v₁ c with
    ⟨R₀, hR₀_sub, _, hc_fix, _, _, _, _, hpsi_fix, hmeas_fix⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  let S_fix := S₁.fixUnpairedConst v hv_unp₁ c
  have heff_fix : d ≤ S_fix.effDim := by
    have hf_eff : S_fix.effDim + 1 = S₁.effDim :=
      (S₁.fixUnpairedConst_spec hc₁ v hv_unp₁ c).2.2.2.1
    omega
  have hv_par₁ : v ∈ S₁.params := (Finset.mem_sdiff.mp hv_unp₁).1
  have hno_dead_fix :
      ∀ u ∈ S_fix.gateVars, S_fix.output.wire ≠ some u → (S_fix.gateChildren u).Nonempty := by
    intro u hu hout_f
    have hu_S : u ∈ S.gateVars := hgv₁ ▸ hu
    have hu_ne_v : u ≠ v := fun h =>
      Finset.disjoint_left.mp S₁.disj_params_gates hv_par₁ (h ▸ hu)
    have hout_S : S.output.wire ≠ some u := by
      intro hout_eq
      apply hout_f
      dsimp [S_fix, fixUnpairedConst, rerouteSemiOutput]
      rw [hout₁]
      simp [hout_eq, hu_ne_v]
    rcases hno_dead u hu_S hout_S with ⟨g, hgu⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨hgv₁.symm ▸ (Finset.mem_filter.mp hgu).1, ?_⟩⟩
    dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
    rw [hgates₁]
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · left; rw [hl]; simp [hu_ne_v]
    · right; rw [hr]; simp [hu_ne_v]
  let K_pin : Finset ℕ := S.gateChildren v
  have hKpin_sub : K_pin ⊆ S_fix.gateVars := fun g hg =>
    hgv₁.symm ▸ (Finset.mem_filter.mp hg).1
  have hM₀_sub : M₀ ⊆ S_fix.gateVars := Finset.Subset.trans hM₀_sub_pin hKpin_sub
  have hKpin_none : ∀ g ∈ K_pin, (S_fix.gates g).left = none ∨ (S_fix.gates g).right = none := by
    intro g hg
    dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
    rw [hgates₁]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  have hM₀_min_fix : ∀ g ∈ M₀,
      (∀ u ∈ S_fix.gateVars, (S_fix.gates g).left ≠ some u) ∧
      (∀ u ∈ S_fix.gateVars, (S_fix.gates g).right ≠ some u) := by
    intro g hg
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
      rw [hgates₁]
      by_cases h1 : (S.gates g).left = some v
      · simp [h1]
      · simp [h1, (hM₀_min g hg).1 u (hgv₁ ▸ hu)]
    · dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
      rw [hgates₁]
      by_cases h1 : (S.gates g).right = some v
      · simp [h1]
      · simp [h1, (hM₀_min g hg).2 u (hgv₁ ▸ hu)]
  have hM₀_val : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S_fix.inPairZeroSet u → S_fix.evalVar u g = γ := by
    intro g hg
    rcases hM₀_ann g hg with ⟨γ, hγ⟩
    refine ⟨γ, fun u _ => ?_⟩
    have hg_gv : g ∈ S_fix.gateVars := hM₀_sub hg
    have hg_hdr : S_fix.gates g = rerouteSemiGate v none c (S.gates g) := by
      change rerouteSemiGate v none c (S₁.gates g) = _
      rw [hgates₁]
    rw [S_fix.evalVar_gate u hg_gv, hg_hdr]
    dsimp only [rerouteSemiGate]
    rcases (Finset.mem_filter.mp (hM₀_sub_pin hg)).2 with hl | hr
    · by_cases hr_v : (S.gates g).right = some v
      · simp only [hl, hr_v, ↓reduceIte, evalOpt, zero_add]
        exact (hγ c c).1 hl
      · simp only [hl, hr_v, ↓reduceIte, evalOpt, zero_add]
        exact (hγ c (S_fix.evalOpt u (S.gates g).right)).1 hl
    · by_cases hl_v : (S.gates g).left = some v
      · simp only [hl_v, hr, ↓reduceIte, evalOpt, zero_add]
        exact (hγ c c).2 hr
      · simp only [hl_v, hr, ↓reduceIte, evalOpt, zero_add]
        exact (hγ (S_fix.evalOpt u (S.gates g).left) c).2 hr
  rcases S_fix.exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin
      hdisp hc_fix heff_fix hno_dead_fix M₀ K_pin hM₀_sub hM₀_val hM₀_min_fix
      hKpin_sub hKpin_none with
    ⟨K, _, hK_sub, hK_val, hcount⟩
  rcases S_fix.deletePureAndConstGates_exists hc_fix K K_pin hK_sub hK_val
      hKpin_sub hKpin_none with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, _, _, hcard₃, hdeg0₃, _, hmeas_le₃, _⟩
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S_fix S₃ ∅
    hpar₃ hpv₃ (fun z _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃
  have hpsi_sub := hm.2.2.2.2.2.2
  have hsd_card : (K_pin \ M₀).card + M₀.card = K_pin.card :=
    Finset.card_sdiff_add_card_eq_card hM₀_sub_pin
  have hsd0 : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
  change S_fix.psiPotential ∅ ≤ S₁.psiPotential ∅ + 5 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi_fix
  rw [hsd0, hpsi₁] at hpsi_fix
  change 5 ≤ M₀.card + K_pin.card at hbudget
  have hmeas_f : S_fix.fullMeasure < S.fullMeasure := hmeas₁ ▸ hmeas_fix
  refine ⟨S₃, hc₃, S₃.cheapSpanIndep_empty, ?_,
    lt_of_le_of_lt hmeas_le₃ hmeas_f⟩
  omega

/-- Every quadratic binary operation (`anfQuad op = 1`) admits an annihilating constant on its
left input (`c = anfRight op`) and on its right input (`c = anfLeft op`). -/
lemma exists_annihilating_const_of_anfQuad_eq_one
    (op : ZMod 2 → ZMod 2 → ZMod 2) (hq : anfQuad op = 1) (onLeft : Bool) :
    ∃ c γ : ZMod 2, ∀ a b : ZMod 2,
      if onLeft then op c b = γ else op a c = γ := by
  rcases binaryOp_affine_or_andForm op with ⟨h0, _⟩ | ⟨_, hand⟩
  · rw [hq] at h0; exact absurd h0 one_ne_zero
  · cases onLeft
    · refine ⟨anfLeft op, anfConst op + anfLeft op * anfRight op, fun a _ => ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hand a (anfLeft op),
        zmod_two_add_self, mul_zero, zero_add]
    · refine ⟨anfRight op, anfConst op + anfLeft op * anfRight op, fun _ b => ?_⟩
      simp only [↓reduceIte, hand (anfRight op) b,
        zmod_two_add_self, zero_mul, zero_add]

/-- **Unpaired-Dependent Minimal-Gate Degree `≥ 4` Empty-Bank Step
(`unpairedLive_minimal_deg_ge_four_emptyBank_psi_step`)**:
whenever an unpaired-dependent base wire `v ∈ S.baseVars`
(`projOn S.unpairedParams (S.wireImpulse v) ≠ 0`) feeds at least one minimal quadratic gate
`g₀ ∈ S.gateChildren v` (`anfQuad (S.gates g₀).op = 1`, distinct left/right pins) and satisfies
`4 ≤ (S.gateChildren v).card`, fixing `v` to `g₀`'s annihilating constant yields `S₃` with
`S₃.psiPotential ∅ ≤ S.psiPotential ∅` and `S₃.fullMeasure < S.fullMeasure`. -/
theorem unpairedLive_minimal_deg_ge_four_emptyBank_psi_step {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    {v g₀ : ℕ} (hv : v ∈ S.baseVars)
    (hv_unp : projOn S.unpairedParams (S.wireImpulse v) ≠ 0)
    (hg₀_ch : g₀ ∈ S.gateChildren v)
    (hg₀_quad : anfQuad (S.gates g₀).op = 1)
    (hg₀_neq_pins : (S.gates g₀).left ≠ (S.gates g₀).right)
    (hg₀_min :
      (∀ u ∈ S.gateVars, (S.gates g₀).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g₀).right ≠ some u))
    (hdeg4 : 4 ≤ (S.gateChildren v).card) :
    ∃ S₃ : FairSemiCircuit n,
      S₃.ComputesOnPairs f ∧
      S₃.CheapSpanIndep ∅ ∧
      S₃.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S₃.fullMeasure < S.fullMeasure := by
  rcases (Finset.mem_filter.mp hg₀_ch).2 with hl | hr
  · rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hg₀_quad true with
      ⟨c₀, γ₀, hγ₀⟩
    refine S.unpairedLive_annihilates_minimalSet_emptyBank_psi_step hdisp hcomp heff hno_dead
      hv hv_unp c₀ {g₀} (Finset.singleton_subset_iff.mpr hg₀_ch)
      (fun g hg => Finset.mem_singleton.mp hg ▸ hg₀_min)
      (fun g hg => ?_) (by rw [Finset.card_singleton]; omega)
    rw [Finset.mem_singleton.mp hg]
    refine ⟨γ₀, fun a b => ⟨fun _ => by simpa using hγ₀ a b, fun hr_v => ?_⟩⟩
    exact (hg₀_neq_pins (hl.trans hr_v.symm)).elim
  · rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hg₀_quad false with
      ⟨c₀, γ₀, hγ₀⟩
    refine S.unpairedLive_annihilates_minimalSet_emptyBank_psi_step hdisp hcomp heff hno_dead
      hv hv_unp c₀ {g₀} (Finset.singleton_subset_iff.mpr hg₀_ch)
      (fun g hg => Finset.mem_singleton.mp hg ▸ hg₀_min)
      (fun g hg => ?_) (by rw [Finset.card_singleton]; omega)
    rw [Finset.mem_singleton.mp hg]
    refine ⟨γ₀, fun a b => ⟨fun hl_v => ?_, fun _ => by simpa using hγ₀ a b⟩⟩
    exact (hg₀_neq_pins (hl_v.trans hr.symm)).elim

/-- **Conflict-Free Multi-Pair Half-Zeroing Macro (`fixPairedZeroFinset_emptyBank_exists`)**:
for any pair-conflict-free subset `U ⊆ S.pairedVars` (`∀ z ∈ U, S.partner z ∉ U` — in particular
any half-selector produced by `exists_half_selector_covering_second_matching` or any non-clashing
wire/edge support!), sequentially applying `fixPairedZero` across `U` yields `S'` satisfying:
* `S'.ComputesOnPairs f`, `S'.effDim = S.effDim`,
* `S'.params = S.params \ U`, `S'.auxVars = S.auxVars`, `S'.gateVars = S.gateVars`,
* `S'.pairedVars = S.pairedVars \ (U ∪ U.image S.partner)` (so if `U` is a full half-selector of
  `S.pairedVars`, `S'.pairedVars = ∅` and `S'.numPairs = 0`!),
* every gate input pin in `some '' U` becomes `none` in `S'` (with `evalOpt u' _ = 0`), while pins
  outside `some '' U` are preserved,
* for every `w ∈ S'.baseVars`, `S'.wireImpulse w = projOn (S.params \ U) (S.wireImpulse w)` (zeros
  out all `U`-coordinates of every homogeneous impulse), and
* `S'.fullMeasure ≤ S.fullMeasure` (strictly `<` whenever `U.Nonempty`). -/
theorem fixPairedZeroFinset_emptyBank_exists {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    (U : Finset ℕ)
    (hU_sub : U ⊆ S.pairedVars)
    (hU_indep : ∀ z ∈ U, S.partner z ∉ U) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.effDim = S.effDim ∧
      S'.params = S.params \ U ∧
      S'.auxVars = S.auxVars ∧
      S'.gateVars = S.gateVars ∧
      S'.pairedVars = S.pairedVars \ (U ∪ U.image S.partner) ∧
      (∀ z ∈ S'.pairedVars, S'.partner z = S.partner z) ∧
      (∀ g ∈ S.gateVars,
        ((∃ z ∈ U, (S.gates g).left = some z) → (S'.gates g).left = none) ∧
        ((∀ z ∈ U, (S.gates g).left ≠ some z) → (S'.gates g).left = (S.gates g).left) ∧
        ((∃ z ∈ U, (S.gates g).right = some z) → (S'.gates g).right = none) ∧
        ((∀ z ∈ U, (S.gates g).right ≠ some z) → (S'.gates g).right = (S.gates g).right)) ∧
      (∀ w ∈ S'.baseVars, S'.wireImpulse w = projOn (S.params \ U) (S.wireImpulse w)) ∧
      S'.fullMeasure ≤ S.fullMeasure ∧
      (U.Nonempty → S'.fullMeasure < S.fullMeasure) := by
  classical
  revert S hcomp hU_sub hU_indep
  refine Finset.induction_on U ?_ ?_
  · intro S hcomp _ _
    refine ⟨S, hcomp, rfl, by simp, rfl, rfl, by simp, fun _ _ => rfl, ?_, ?_, le_refl _, ?_⟩
    · intro g _; simp
    · intro w hw
      ext x
      rw [projOn_apply]
      simp only [Finset.sdiff_empty]
      by_cases hxp : x ∈ S.params
      · simp [hxp]
      · simp only [hxp, ↓reduceIte]
        rcases Finset.mem_union.mp hw with hwp | hwa
        · rw [S.wireImpulse_apply]; simp [hxp]
        · have hw_np : w ∉ S.params := fun h =>
            Finset.disjoint_left.mp S.disj_params_aux h hwa
          rw [S.wireImpulse_apply]; simp [hxp]
    · intro hne; exact (Finset.not_nonempty_empty hne).elim
  · intro z₀ U₀ hz₀_not ih S hcomp hU_sub hU_indep
    have hz₀_in : z₀ ∈ insert z₀ U₀ := Finset.mem_insert_self z₀ U₀
    have hz₀_pv : z₀ ∈ S.pairedVars := hU_sub hz₀_in
    have hz₀_par : z₀ ∈ S.params := S.paired_sub hz₀_pv
    let r₀ := S.partner z₀
    have hr₀_pv : r₀ ∈ S.pairedVars := S.partner_mem z₀ hz₀_pv
    have hr₀_not_U₀ : r₀ ∉ U₀ := fun hr =>
      hU_indep z₀ hz₀_in (Finset.mem_insert_of_mem hr)
    let S₁ := S.fixPairedZero z₀ hz₀_pv
    have hspec₁ := S.fixPairedZero_spec hcomp z₀ hz₀_pv
    have hpv₁ : S₁.pairedVars = (S.pairedVars.erase z₀).erase r₀ := rfl
    have hpart₁ : ∀ q ∈ S₁.pairedVars, S₁.partner q = S.partner q := fun _ _ => rfl
    have hU₀_sub₁ : U₀ ⊆ S₁.pairedVars := by
      intro q hq
      rw [hpv₁]
      refine Finset.mem_erase.mpr ⟨fun hqr => hr₀_not_U₀ (hqr ▸ hq),
        Finset.mem_erase.mpr ⟨fun hqz => hz₀_not (hqz ▸ hq),
          hU_sub (Finset.mem_insert_of_mem hq)⟩⟩
    have hU₀_indep₁ : ∀ q ∈ U₀, S₁.partner q ∉ U₀ := by
      intro q hq hmem
      rw [hpart₁ q (hU₀_sub₁ hq)] at hmem
      exact hU_indep q (Finset.mem_insert_of_mem hq) (Finset.mem_insert_of_mem hmem)
    have hz₀_not_u0 : z₀ ∉ S.u0Vars := fun hu =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hz₀_pv
    have hpv_sub_er : S₁.pairedVars ⊆ S.pairedVars.erase z₀ :=
      Finset.erase_subset r₀ (S.pairedVars.erase z₀)
    rcases substSpecialization_core S S₁ z₀ none 0 hz₀_par (by simp) rfl rfl rfl
        (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub_er (fun _ _ => rfl) hz₀_not_u0 (by simp) with
      ⟨_, _, _, _, _, himp₁, _, _, _, _⟩
    have hmeas₁ : S₁.fullMeasure < S.fullMeasure := by
      unfold fullMeasure
      have heff₁ : S₁.effDim = S.effDim := hspec₁.2.2.2.1
      have hsm₁ : S₁.stepMeasure < S.stepMeasure := hspec₁.2.2.2.2.2.2.2.2
      omega
    rcases ih S₁ hspec₁.1 hU₀_sub₁ hU₀_indep₁ with
      ⟨S', hc', heff', hpar', haux', hgv', hpv', hpart', hpins', himp', hmeas_le', _⟩
    refine ⟨S', hc', heff'.trans hspec₁.2.2.2.1, ?_, haux', hgv', ?_, ?_, ?_, ?_,
      le_of_lt (lt_of_le_of_lt hmeas_le' hmeas₁),
      fun _ => lt_of_le_of_lt hmeas_le' hmeas₁⟩
    · rw [hpar']
      change (S.params.erase z₀) \ U₀ = S.params \ insert z₀ U₀
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
      tauto
    · rw [hpv', hpv₁]
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_union,
        Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hxr₀, hxz₀, hxpv⟩, hnot⟩
        refine ⟨hxpv, fun h => ?_⟩
        rcases h with (rfl | hxU₀) | ⟨y, rfl | hyU₀, rfl⟩
        · exact hxz₀ rfl
        · exact hnot (Or.inl hxU₀)
        · exact hxr₀ rfl
        · exact hnot (Or.inr ⟨y, hyU₀, hpart₁ y (hU₀_sub₁ hyU₀)⟩)
      · rintro ⟨hxpv, hnot⟩
        refine ⟨⟨fun hxr₀ => hnot (Or.inr ⟨z₀, Or.inl rfl, hxr₀.symm⟩),
          fun hxz₀ => hnot (Or.inl (Or.inl hxz₀)), hxpv⟩, fun h => ?_⟩
        rcases h with hxU₀ | ⟨y, hyU₀, hy_eq⟩
        · exact hnot (Or.inl (Or.inr hxU₀))
        · rw [hpart₁ y (hU₀_sub₁ hyU₀)] at hy_eq
          exact hnot (Or.inr ⟨y, Or.inr hyU₀, hy_eq⟩)
    · intro q hq
      exact (hpart' q hq).trans rfl
    · intro g hg
      have hg₁ : g ∈ S₁.gateVars := hg
      rcases hpins' g hg₁ with ⟨hl_ex', hl_all', hr_ex', hr_all'⟩
      have hl₁_z₀ : (S.gates g).left = some z₀ → (S₁.gates g).left = none := by
        intro hl; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hl]
      have hl₁_ne : (S.gates g).left ≠ some z₀ → (S₁.gates g).left = (S.gates g).left := by
        intro hl; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hl]
      have hr₁_z₀ : (S.gates g).right = some z₀ → (S₁.gates g).right = none := by
        intro hr; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hr]
      have hr₁_ne : (S.gates g).right ≠ some z₀ → (S₁.gates g).right = (S.gates g).right := by
        intro hr; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hr]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨z, hz_ins, hl_z⟩
        rcases Finset.mem_insert.mp hz_ins with rfl | hz_U₀
        · have hnone := hl₁_z₀ hl_z
          rw [hl_all' (fun q _ => by rw [hnone]; simp), hnone]
        · have hne₀ : (S.gates g).left ≠ some z₀ := by
            rw [hl_z]; intro h; exact hz₀_not ((Option.some.inj h) ▸ hz_U₀)
          exact hl_ex' ⟨z, hz_U₀, (hl₁_ne hne₀).trans hl_z⟩
      · intro hall
        have hne₀ : (S.gates g).left ≠ some z₀ := hall z₀ hz₀_in
        rw [hl_all' (fun q hq => by rw [hl₁_ne hne₀]; exact hall q (Finset.mem_insert_of_mem hq)),
          hl₁_ne hne₀]
      · rintro ⟨z, hz_ins, hr_z⟩
        rcases Finset.mem_insert.mp hz_ins with rfl | hz_U₀
        · have hnone := hr₁_z₀ hr_z
          rw [hr_all' (fun q _ => by rw [hnone]; simp), hnone]
        · have hne₀ : (S.gates g).right ≠ some z₀ := by
            rw [hr_z]; intro h; exact hz₀_not ((Option.some.inj h) ▸ hz_U₀)
          exact hr_ex' ⟨z, hz_U₀, (hr₁_ne hne₀).trans hr_z⟩
      · intro hall
        have hne₀ : (S.gates g).right ≠ some z₀ := hall z₀ hz₀_in
        rw [hr_all' (fun q hq => by rw [hr₁_ne hne₀]; exact hall q (Finset.mem_insert_of_mem hq)),
          hr₁_ne hne₀]
    · intro w hw'
      have hw₁ : w ∈ S₁.baseVars := by
        rcases Finset.mem_union.mp hw' with hwp' | hwa'
        · rw [hpar'] at hwp'
          exact Finset.mem_union_left _ (Finset.sdiff_subset hwp')
        · rw [haux'] at hwa'
          exact Finset.mem_union_right _ hwa'
      rw [himp' w hw', himp₁ w hw₁]
      have hpar₁ : S₁.params = S.params.erase z₀ := rfl
      have hset : S₁.params \ U₀ = S.params \ insert z₀ U₀ := by
        rw [hpar₁]
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        tauto
      ext x
      rw [projOn_apply, projOn_apply, hset]
      by_cases hx_in : x ∈ S.params \ insert z₀ U₀
      · have hxz₀ : x ≠ z₀ := fun h =>
          (Finset.mem_sdiff.mp hx_in).2 (h ▸ Finset.mem_insert_self z₀ U₀)
        simp only [hx_in, ↓reduceIte]
        exact substLin_none_apply_of_ne z₀ x (S.wireImpulse w) hxz₀
      · simp [hx_in]

/-! ## Section G: Empty-Bank Clean-Reduced Normal Form, Exact `Ψ` Credits & Zero-Pair Discharging -/

/-- **Exact Quantitative Empty-Bank Gate-Deletion Credit Identity
(`psiPotential_sub_gates_exact_credit_emptyBank`)**:
whenever `S'` has the same base variables, pairing, and `S'.eqRowSpace ≤ S.eqRowSpace` while
preserving zero gate-out-degrees (`S.gateOutDeg v = 0 → S'.gateOutDeg v = 0`), we have
`S.kFree ≤ S'.kFree`, `S.qHomFree ≤ S'.qHomFree`, `S'.eLive ∅ ≤ S.eLive ∅`, and the exact identity
`(S'.psiPotential ∅ - |S'.gateVars|) + 7 * (S'.kFree - S.kFree) + 4 * (S'.qHomFree - S.qHomFree) +
 (S.eLive ∅ - S'.eLive ∅) = S.psiPotential ∅ - |S.gateVars|`. -/
theorem psiPotential_sub_gates_exact_credit_emptyBank {n : ℕ} (S S' : FairSemiCircuit n)
    (hparams : S'.params = S.params)
    (hpaired : S'.pairedVars = S.pairedVars)
    (hpartner : ∀ p ∈ S.pairedVars, S'.partner p = S.partner p)
    (haux : S'.auxVars = S.auxVars)
    (heq_le : S'.eqRowSpace ≤ S.eqRowSpace)
    (hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0) :
    S.kFree ≤ S'.kFree ∧
    S.qHomFree ≤ S'.qHomFree ∧
    S'.eLive ∅ ≤ S.eLive ∅ ∧
    S'.psiPotential ∅ - (S'.gateVars.card : ℤ) +
      7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) +
      4 * ((S'.qHomFree : ℤ) - (S.qHomFree : ℤ)) +
      ((S.eLive ∅ : ℤ) - (S'.eLive ∅ : ℤ)) =
      S.psiPotential ∅ - (S.gateVars.card : ℤ) := by
  have hm := psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' ∅
    hparams hpaired hpartner haux heq_le hdeg0
  have hhalf_eq : S'.halfPairs = S.halfPairs := by
    ext p
    simp only [halfPairs, Finset.mem_filter, hpaired]
    constructor
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp] at hlt; exact ⟨hp, hlt⟩
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp]; exact ⟨hp, hlt⟩
  have hnumPairs_eq : S'.numPairs = S.numPairs := by
    unfold numPairs; rw [hhalf_eq]
  have heff_eq : S'.effDim = S.effDim := by
    unfold effDim; rw [hparams, hnumPairs_eq]
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := by
    unfold unpairedParams; rw [hparams, hpaired]
  have hd1 := S.psiPotential_add_twelve_mul_effDim ∅
  have hd2 := S'.psiPotential_add_twelve_mul_effDim ∅
  have hk1 := S.kFree_add_rAct
  have hk2 := S'.kFree_add_rAct
  refine ⟨hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, ?_⟩
  omega

lemma emptyBankReduced_no_const_pin {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars) :
    (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none := by
  constructor <;> intro hnone
  · rcases S.deleteConstInputGate_raw hcomp hg (Or.inl hnone) with
      ⟨S', hc', _, _, _, _, _, _, _, _, hm', hstep⟩
    rcases hstep ∅ S.cheapSpanIndep_empty with ⟨_, hp'⟩
    exact hred ⟨S', hc', by omega, hm'⟩
  · rcases S.deleteConstInputGate_raw hcomp hg (Or.inr hnone) with
      ⟨S', hc', _, _, _, _, _, _, _, _, hm', hstep⟩
    rcases hstep ∅ S.cheapSpanIndep_empty with ⟨_, hp'⟩
    exact hred ⟨S', hc', by omega, hm'⟩

lemma emptyBankReduced_no_const_base_input {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {g w : ℕ} (hg : g ∈ S.gateVars) (hw : w ∈ S.baseVars)
    (hpin : (S.gates g).left = some w ∨ (S.gates g).right = some w) :
    S.wireImpulse w ≠ 0 := by
  have hleft_case :
      ∀ (T : FairSemiCircuit n),
        T.ComputesOnPairs f → T.IsEmptyBankReduced f →
        g ∈ T.gateVars → w ∈ T.baseVars → (T.gates g).left = some w →
        T.wireImpulse w ≠ 0 := by
    intro T hcT hrT hgT hwT hlT himp0
    let op := (T.gates g).op
    let c₀ := T.evalVar 0 w
    let cSlope := anfRight op + anfQuad op * c₀
    let cOff := anfConst op + anfLeft op * c₀
    have heval_g : ∀ u : ℕ → ZMod 2,
        T.evalVar u g = cSlope * T.evalOpt u (T.gates g).right + cOff := by
      intro u
      rw [T.evalVar_gate u hgT, hlT]
      dsimp only [evalOpt]
      rw [T.evalVar_eq_const_of_wireImpulse_eq_zero hwT himp0 u, binaryOp_anf_eq (T.gates g).op]
      dsimp only [op, c₀, cSlope, cOff]
      ring
    rcases zmod_two_eq_zero_or_one cSlope with hs0 | hs1
    · rcases T.deleteSingleInputGate_psi_step ∅ hcT T.cheapSpanIndep_empty g hgT none
          (Or.inl rfl) cOff
          (fun u _ => by rw [heval_g u, hs0]; dsimp [evalOpt]; ring) with
        ⟨hc', _, hp', hm'⟩
      exact hrT ⟨_, hc', by omega, hm'⟩
    · rcases T.deleteSingleInputGate_psi_step ∅ hcT T.cheapSpanIndep_empty g hgT
          (T.gates g).right (Or.inr (Or.inr rfl)) cOff
          (fun u _ => by rw [heval_g u, hs1]; ring) with
        ⟨hc', _, hp', hm'⟩
      exact hrT ⟨_, hc', by omega, hm'⟩
  rcases hpin with hl | hr
  · exact hleft_case S hcomp hred hg hw hl
  · let S₁ := S.commuteSemiGate g
    have hc₁ : S₁.ComputesOnPairs f := (S.commuteSemiGate_spec hcomp g).1
    rcases S.commuteSemiGate_psi_eq ∅ g with ⟨_, hpsi₁, hmeas₁⟩
    have hr₁ : S₁.IsEmptyBankReduced f := hred.of_le (le_of_eq hpsi₁) (le_of_eq hmeas₁)
    have hl₁ : (S₁.gates g).left = some w := by
      dsimp [S₁, commuteSemiGate]; simp [hr]
    have himp_eq : S₁.wireImpulse w = S.wireImpulse w :=
      wireImpulse_eq_of_eqRowSpace_mono S S₁ rfl (Finset.Subset.refl _)
        (fun _ h1 h2 => (h2 h1).elim) le_rfl w hw
    rw [← himp_eq]
    exact hleft_case S₁ hc₁ hr₁ hg hw hl₁

lemma emptyBankReduced_base_inputs_wireImpulse_ne {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) :
    S.wireImpulse vL ≠ S.wireImpulse vR := by
  intro himp_eq
  let op := (S.gates g).op
  let δ : ZMod 2 := S.evalVar 0 vL + S.evalVar 0 vR
  let cSlope : ZMod 2 := anfLeft op + anfRight op + anfQuad op * (1 + δ)
  let cOff : ZMod 2 := anfConst op + anfRight op * δ
  have hsq : ∀ a : ZMod 2, a * a = a := by
    intro a; rcases zmod_two_eq_zero_or_one a with rfl | rfl <;> rfl
  have heval_g : ∀ u : ℕ → ZMod 2,
      S.evalVar u g = cSlope * S.evalOpt u (S.gates g).left + cOff := by
    intro u
    rw [S.evalVar_gate u hg, hl, hr]
    dsimp only [evalOpt]
    rw [S.evalVar_eq_add_const_of_wireImpulse_eq hvL hvR himp_eq u,
      binaryOp_anf_eq (S.gates g).op]
    dsimp only [op, δ, cSlope, cOff]
    have ha2 : S.evalVar u vL * S.evalVar u vL = S.evalVar u vL := hsq _
    calc
      anfConst (S.gates g).op + anfLeft (S.gates g).op * S.evalVar u vL +
          anfRight (S.gates g).op * (S.evalVar u vL + (S.evalVar 0 vL + S.evalVar 0 vR)) +
          anfQuad (S.gates g).op * S.evalVar u vL *
            (S.evalVar u vL + (S.evalVar 0 vL + S.evalVar 0 vR))
          = anfConst (S.gates g).op + anfLeft (S.gates g).op * S.evalVar u vL +
              anfRight (S.gates g).op * (S.evalVar u vL + (S.evalVar 0 vL + S.evalVar 0 vR)) +
              anfQuad (S.gates g).op *
                (S.evalVar u vL * S.evalVar u vL +
                  S.evalVar u vL * (S.evalVar 0 vL + S.evalVar 0 vR)) := by ring
      _ = (anfLeft (S.gates g).op + anfRight (S.gates g).op +
            anfQuad (S.gates g).op * (1 + (S.evalVar 0 vL + S.evalVar 0 vR))) *
            S.evalVar u vL +
          (anfConst (S.gates g).op +
            anfRight (S.gates g).op * (S.evalVar 0 vL + S.evalVar 0 vR)) := by
            rw [ha2]; ring
  rcases zmod_two_eq_zero_or_one cSlope with hs0 | hs1
  · rcases S.deleteSingleInputGate_psi_step ∅ hcomp S.cheapSpanIndep_empty g hg none
        (Or.inl rfl) cOff
        (fun u _ => by rw [heval_g u, hs0]; dsimp [evalOpt]; ring) with
      ⟨hc', _, hp', hm'⟩
    exact hred ⟨_, hc', by omega, hm'⟩
  · rcases S.deleteSingleInputGate_psi_step ∅ hcomp S.cheapSpanIndep_empty g hg
        (S.gates g).left (Or.inr (Or.inl rfl)) cOff
        (fun u _ => by rw [heval_g u, hs1]; ring) with
      ⟨hc', _, hp', hm'⟩
    exact hred ⟨_, hc', by omega, hm'⟩

lemma emptyBankReduced_no_minimal_affine {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars)
    (hl_base : ∀ v ∈ (S.gates g).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates g).right, v ∈ S.params ∪ S.auxVars) :
    anfQuad (S.gates g).op = 1 := by
  rcases zmod_two_eq_zero_or_one (anfQuad (S.gates g).op) with h0 | h1
  · exfalso
    rcases S.moveAffineGate_psi_step ∅ hcomp S.cheapSpanIndep_empty g hg h0 hl_base hr_base with
      ⟨hc', _, hp', hm'⟩
    exact hred ⟨_, hc', hp', hm'⟩
  · exact h1

lemma emptyBankReduced_no_samePair_gate {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {g p : ℕ} (hg : g ∈ S.gateVars) (hp : p ∈ S.pairedVars) :
    ¬ ((S.gates g).left = some p ∧ (S.gates g).right = some (S.partner p)) := by
  rintro ⟨hl, hr⟩
  rcases S.moveSamePairGate_psi_step ∅ hcomp S.cheapSpanIndep_empty g p hg hp hl hr with
    ⟨hc', _, hp', hm'⟩
  exact hred ⟨_, hc', hp', hm'⟩

lemma emptyBankReduced_two_le_eqChildren_u0Aux {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {v : ℕ} (hv_aux : v ∈ S.auxVars) (hv_u0 : v ∈ S.u0Vars) :
    2 ≤ (S.eqChildren v).card := by
  have hge1 : 1 ≤ (S.eqChildren v).card := by
    by_contra hlt1
    have hcard0 : (S.eqChildren v).card = 0 := by omega
    have hemp : S.eqChildren v = ∅ := Finset.card_eq_zero.mp hcard0
    have hle_ker : S.eqRowSpace ≤ LinearMap.ker (projOn {v}) := by
      rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
      change S.eqRow e ∈ LinearMap.ker (projOn {v})
      rw [mem_ker_projOn_iff]
      intro q hq
      rw [Finset.mem_singleton.mp hq]
      unfold eqRow
      rw [finsetVec_apply]
      have hnot : v ∉ S.eqTerms e := fun hve => by
        have hm : e ∈ S.eqChildren v := Finset.mem_filter.mpr ⟨he, hve⟩
        rw [hemp] at hm; exact Finset.notMem_empty _ hm
      simp [hnot]
    have h0 := (mem_ker_projOn_iff {v} (S.auxImpulseRow v)).mp
      (hle_ker (S.auxImpulseRow_mem_eqRowSpace hv_aux)) v (Finset.mem_singleton_self _)
    rw [S.auxImpulseRow_apply hv_aux v] at h0
    simp at h0
  by_contra hlt2
  have hcard1 : (S.eqChildren v).card = 1 := by omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨eElim, heq_only⟩
  have he : eElim ∈ S.eqIds := by
    have hm : eElim ∈ S.eqChildren v := by rw [heq_only]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp hm).1
  rcases (S.gateOutDeg_eq_zero_iff v).mp (Finset.mem_filter.mp hv_u0).2 with ⟨hg_emp, hout_ne⟩
  rcases S.deleteIsolatedAuxEquation_psi_step ∅ hcomp S.cheapSpanIndep_empty eElim v he hv_aux
      heq_only hg_emp hout_ne with
    ⟨hc', _, hp', hm'⟩
  have her : (∅ : Finset ℕ).erase v = ∅ := rfl
  rw [her] at hp'
  exact hred ⟨_, hc', hp', hm'⟩

/-- **Minimal Gate Characterization in Empty-Bank Reduced States (`d + 1 ≤ S.effDim`)**:
every empty-bank reduced state computing a dimension-`d` affine disperser at `d + 1 ≤ S.effDim` has
at least `2` gates, a nonminimal output gate `wOut`, and at least one `topo`-minimal quadratic gate
`gMin ≠ wOut` with nonempty `gateChildren gMin` reading two distinct non-partner base wires
`vL, vR ∈ S.baseVars` with nonzero, distinct `wireImpulse`s. -/
theorem emptyBankReduced_minimal_gate_exists {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f) :
    2 ≤ S.gateVars.card ∧
    ∃ (wOut gMin vL vR : ℕ),
      wOut ∈ S.gateVars ∧
      S.output.wire = some wOut ∧
      gMin ∈ S.gateVars ∧
      (∀ g ∈ S.gateVars, S.topo gMin ≤ S.topo g) ∧
      gMin ≠ wOut ∧
      (S.gateChildren gMin).Nonempty ∧
      anfQuad (S.gates gMin).op = 1 ∧
      (S.gates gMin).left = some vL ∧
      (S.gates gMin).right = some vR ∧
      vL ∈ S.baseVars ∧
      vR ∈ S.baseVars ∧
      vL ≠ vR ∧
      S.wireImpulse vL ≠ 0 ∧
      S.wireImpulse vR ≠ 0 ∧
      S.wireImpulse vL ≠ S.wireImpulse vR ∧
      (∀ p ∈ S.pairedVars, ¬ (vL = p ∧ vR = S.partner p)) := by
  have htwo := S.two_le_card_gateVars_of_computes_disperser hdisp hcomp heff
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gate, hwOut_wire, hnot_min_out⟩
  have hnon : S.gateVars.Nonempty := Finset.card_pos.mp (by omega)
  rcases exists_min_topo_mem S.gateVars S.topo hnon with ⟨gMin, hgMin, hmin_topo⟩
  have hl_base : ∀ v ∈ (S.gates gMin).left, v ∈ S.params ∪ S.auxVars := by
    intro v hv
    rcases S.gate_left_valid gMin hgMin v hv with ⟨hun, hlt⟩
    rcases Finset.mem_union.mp hun with hvb | hvg
    · exact hvb
    · exact (Nat.not_lt_of_ge (hmin_topo v hvg) (hlt hvg)).elim
  have hr_base : ∀ v ∈ (S.gates gMin).right, v ∈ S.params ∪ S.auxVars := by
    intro v hv
    rcases S.gate_right_valid gMin hgMin v hv with ⟨hun, hlt⟩
    rcases Finset.mem_union.mp hun with hvb | hvg
    · exact hvb
    · exact (Nat.not_lt_of_ge (hmin_topo v hvg) (hlt hvg)).elim
  have hgMin_ne_out : gMin ≠ wOut := fun h => hnot_min_out (h ▸ ⟨hl_base, hr_base⟩)
  have hout_ne_gMin : S.output.wire ≠ some gMin := by
    rw [hwOut_wire]; exact fun h => hgMin_ne_out (Option.some.inj h).symm
  have hch_non : (S.gateChildren gMin).Nonempty :=
    S.emptyBankReduced_no_dead_gate hcomp hred gMin hgMin hout_ne_gMin
  have hno_none := S.emptyBankReduced_no_const_pin hcomp hred hgMin
  have hl_some : ∃ vL, (S.gates gMin).left = some vL := by
    cases hl : (S.gates gMin).left with
    | none => exact (hno_none.1 hl).elim
    | some vL => exact ⟨vL, rfl⟩
  have hr_some : ∃ vR, (S.gates gMin).right = some vR := by
    cases hr : (S.gates gMin).right with
    | none => exact (hno_none.2 hr).elim
    | some vR => exact ⟨vR, rfl⟩
  rcases hl_some with ⟨vL, hl⟩
  rcases hr_some with ⟨vR, hr⟩
  have hvL_b : vL ∈ S.baseVars := hl_base vL hl
  have hvR_b : vR ∈ S.baseVars := hr_base vR hr
  have hquad : anfQuad (S.gates gMin).op = 1 :=
    S.emptyBankReduced_no_minimal_affine hcomp hred hgMin hl_base hr_base
  have himpL_ne0 : S.wireImpulse vL ≠ 0 :=
    S.emptyBankReduced_no_const_base_input hcomp hred hgMin hvL_b (Or.inl hl)
  have himpR_ne0 : S.wireImpulse vR ≠ 0 :=
    S.emptyBankReduced_no_const_base_input hcomp hred hgMin hvR_b (Or.inr hr)
  have himp_ne : S.wireImpulse vL ≠ S.wireImpulse vR :=
    S.emptyBankReduced_base_inputs_wireImpulse_ne hcomp hred hgMin hl hr hvL_b hvR_b
  have hvL_ne_vR : vL ≠ vR := fun h => himp_ne (h ▸ rfl)
  have hno_sp : ∀ p ∈ S.pairedVars, ¬ (vL = p ∧ vR = S.partner p) := by
    intro p hp ⟨h1, h2⟩
    exact S.emptyBankReduced_no_samePair_gate hcomp hred hgMin hp
      ⟨hl.trans (congrArg Option.some h1), hr.trans (congrArg Option.some h2)⟩
  exact ⟨htwo, wOut, gMin, vL, vR, hwOut_gate, hwOut_wire, hgMin, hmin_topo, hgMin_ne_out,
    hch_non, hquad, hl, hr, hvL_b, hvR_b, hvL_ne_vR, himpL_ne0, himpR_ne0, himp_ne, hno_sp⟩

/-- **Empty-Bank Two-Unpaired Minimal-Gate Saturation
(`emptyBankReduced_no_two_unpaired_minimal_gate`)**:
in any empty-bank reduced state `S` (`d + 1 ≤ S.effDim`), no minimal gate `g ∈ S.gateVars`
(`vL, vR ∈ S.baseVars`) has `𝔽₂`-linearly independent `unpairedParams`-impulses. -/
theorem emptyBankReduced_no_two_unpaired_minimal_gate {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) :
    projOn S.unpairedParams (S.wireImpulse vL) = 0 ∨
    projOn S.unpairedParams (S.wireImpulse vR) = 0 ∨
    projOn S.unpairedParams (S.wireImpulse vL) = projOn S.unpairedParams (S.wireImpulse vR) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hL_ne0, hR_ne0, hLR_ne⟩
  have hquad : anfQuad (S.gates g).op = 1 :=
    S.emptyBankReduced_no_minimal_affine hcomp hred hg
      (fun v hv => by rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL)
      (fun v hv => by rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR)
  have hg_ne_out : S.output.wire ≠ some g := by
    intro hout_g
    rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
      ⟨wOut', _, hout', hnonmin⟩
    have hgw : wOut' = g := Option.some.inj (hout'.symm.trans hout_g)
    subst hgw
    apply hnonmin
    refine ⟨fun v hv => ?_, fun v hv => ?_⟩
    · rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL
    · rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR
  have hch_g : (S.gateChildren g).Nonempty :=
    S.emptyBankReduced_no_dead_gate hcomp hred g hg hg_ne_out
  have hL_cheap_ne0 : projOn S.cheapCoords (S.wireImpulse vL) ≠ 0 := by
    intro h0; apply hL_ne0
    ext z; rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzc : z ∈ S.cheapCoords :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzu).1,
          fun hba => (Finset.mem_sdiff.mp hzu).2 (Finset.mem_filter.mp hba).1⟩
      have hz0 : (projOn S.cheapCoords (S.wireImpulse vL)) z = 0 := by rw [h0]; rfl
      rw [projOn_apply] at hz0; simpa [hzu, hzc] using hz0
    · simp [hzu]
  have hR_cheap_ne0 : projOn S.cheapCoords (S.wireImpulse vR) ≠ 0 := by
    intro h0; apply hR_ne0
    ext z; rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzc : z ∈ S.cheapCoords :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzu).1,
          fun hba => (Finset.mem_sdiff.mp hzu).2 (Finset.mem_filter.mp hba).1⟩
      have hz0 : (projOn S.cheapCoords (S.wireImpulse vR)) z = 0 := by rw [h0]; rfl
      rw [projOn_apply] at hz0; simpa [hzu, hzc] using hz0
    · simp [hzu]
  have hLR_cheap_ne :
      projOn S.cheapCoords (S.wireImpulse vL) ≠ projOn S.cheapCoords (S.wireImpulse vR) := by
    intro hEq; apply hLR_ne
    ext z; rw [projOn_apply, projOn_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzc : z ∈ S.cheapCoords :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hzu).1,
          fun hba => (Finset.mem_sdiff.mp hzu).2 (Finset.mem_filter.mp hba).1⟩
      have hzEq : (projOn S.cheapCoords (S.wireImpulse vL)) z =
          (projOn S.cheapCoords (S.wireImpulse vR)) z := by rw [hEq]
      rw [projOn_apply, projOn_apply] at hzEq; simpa [hzu, hzc] using hzEq
    · simp [hzu]
  have hdisj0 :
      ∀ α β : ZMod 2,
        α • projOn S.cheapCoords (S.wireImpulse vL) +
          β • projOn S.cheapCoords (S.wireImpulse vR) ∈ S.cheapSpanSpace ∅ →
        α = 0 ∧ β = 0 := by
    intro α β hmem
    rw [S.cheapSpanSpace_empty, Submodule.mem_bot] at hmem
    rcases zmod_two_eq_zero_or_one α with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one β with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · simp only [zero_smul, one_smul, zero_add] at hmem
      exact (hR_cheap_ne0 hmem).elim
    · simp only [one_smul, zero_smul, add_zero] at hmem
      exact (hL_cheap_ne0 hmem).elim
    · simp only [one_smul] at hmem
      have hEq : projOn S.cheapCoords (S.wireImpulse vL) =
          projOn S.cheapCoords (S.wireImpulse vR) := by
        ext z
        have hz := congrArg (fun v : ℕ →₀ ZMod 2 => v z) hmem
        simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hz
        have hadd := congrArg (fun t : ZMod 2 => t + projOn S.cheapCoords (S.wireImpulse vR) z) hz
        rw [add_assoc, zmod_two_add_self, add_zero, zero_add] at hadd
        exact hadd
      exact (hLR_cheap_ne hEq).elim
  rcases S.disjointSpanCreatePair_psi_step ∅ hcomp S.cheapSpanIndep_empty hg hch_g hquad hl hr
      hvL hvR hL_ne0 hR_ne0 hLR_ne hdisj0 with
    ⟨S₃, hc₃, _, hpsi₃, hmeas₃⟩
  exact hred ⟨S₃, hc₃, hpsi₃, hmeas₃⟩

lemma projOn_params_wireImpulse {n : ℕ} (S : FairSemiCircuit n) (w : ℕ) :
    projOn S.params (S.wireImpulse w) = S.wireImpulse w := by
  ext z
  rw [projOn_apply]
  by_cases hz : z ∈ S.params
  · simp [hz]
  · rw [S.wireImpulse_apply]
    simp [hz]

/-- **Complete Zero-Pair Empty-Bank Discharging Theorem
(`emptyBank_not_reduced_of_numPairs_eq_zero`)**:
no circuit `S` with `S.numPairs = 0` computing a dimension-`d` affine disperser at
`d + 1 ≤ S.effDim` can be empty-bank reduced (`S.IsEmptyBankReduced f → False`). -/
theorem emptyBank_not_reduced_of_numPairs_eq_zero {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hred : S.IsEmptyBankReduced f)
    (hq0 : S.numPairs = 0) :
    False := by
  have hpv_card0 : S.pairedVars.card = 0 := by
    have h2 := S.two_mul_numPairs_eq_card_pairedVars
    omega
  have hpv_emp : S.pairedVars = ∅ := Finset.card_eq_zero.mp hpv_card0
  have hunp_eq : S.unpairedParams = S.params := by
    unfold unpairedParams; rw [hpv_emp, Finset.sdiff_empty]
  rcases S.emptyBankReduced_minimal_gate_exists hdisp hcomp heff hred with
    ⟨_, _, gMin, vL, vR, _, _, hgMin, _, _, _, _, hl, hr, hvL, hvR, _,
      himpL_ne0, himpR_ne0, himp_ne, _⟩
  have hsat := S.emptyBankReduced_no_two_unpaired_minimal_gate hdisp hcomp heff hred
    hgMin hl hr hvL hvR
  rw [hunp_eq, S.projOn_params_wireImpulse vL, S.projOn_params_wireImpulse vR] at hsat
  rcases hsat with h0 | h0 | hEq
  · exact himpL_ne0 h0
  · exact himpR_ne0 h0
  · exact himp_ne hEq

/-- Every empty-bank reduced state computing a dimension-`d` affine disperser at `d + 1 ≤ S.effDim`
has at least one active parameter pair (`1 ≤ S.numPairs`). -/
theorem emptyBankReduced_numPairs_pos_of_effDim_gt {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hred : S.IsEmptyBankReduced f) :
    1 ≤ S.numPairs := by
  by_contra hlt
  exact S.emptyBank_not_reduced_of_numPairs_eq_zero hdisp hcomp heff hred (by omega)

/-- **Live-Aux-Free Gate-Isolated Paired Variable Credit (`ΔΨ ≤ -4` when non-`homFree`)**:
in any circuit `S` computing `f` on `Z(P)`, if `p ∈ S.pairedVars` satisfies `S.gateOutDeg p = 0` and
`∀ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 0`, then either `{p, S.partner p}` is already a
`homFree` pair (`p ∈ S.homFreeHalfPairs ∨ S.partner p ∈ S.homFreeHalfPairs`), or setting
`S.partner p ← 0` (`fixPairedZero (S.partner p)`) produces `S'` with `S'.ComputesOnPairs f`,
`S'.psiPotential ∅ + 4 ≤ S.psiPotential ∅`, and `S'.fullMeasure < S.fullMeasure`. -/
theorem liveAuxFree_unused_pairedVar_psi_drop_four_emptyBank {n : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    {p : ℕ} (hp : p ∈ S.pairedVars)
    (hd_p0 : S.gateOutDeg p = 0)
    (hno_zero : ∀ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 0) :
    (p ∈ S.homFreeHalfPairs ∨ S.partner p ∈ S.homFreeHalfPairs) ∨
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.CheapSpanIndep ∅ ∧
      S'.psiPotential ∅ + 4 ≤ S.psiPotential ∅ ∧
      S'.fullMeasure < S.fullMeasure := by
  by_cases hhf : p ∈ S.homFreeHalfPairs ∨ S.partner p ∈ S.homFreeHalfPairs
  · exact Or.inl hhf
  · right
    push Not at hhf
    rcases hhf with ⟨hp_nhf, hr_nhf⟩
    let r := S.partner p
    have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
    have hpr : S.partner r = p := S.partner_invol p hp
    rcases S.fixPairedZero_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty r hr_pv hr_nhf
        (hpr.symm ▸ hp_nhf) with
      ⟨R₀, hR₀_sub, _, hc', _, _, hu0_fn, _, hpsi_raw, hmeas'⟩
    have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
    subst hR₀_emp
    let S' := S.fixPairedZero r hr_pv
    have hr_par : r ∈ S.params := S.paired_sub hr_pv
    have hp_par : p ∈ S.params := S.paired_sub hp
    have hp_ne_r : p ≠ r := Ne.symm (S.partner_ne p hp)
    have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
    have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
    have hpv_sub : S'.pairedVars ⊆ S.pairedVars.erase r :=
      Finset.erase_subset (S.partner r) (S.pairedVars.erase r)
    rcases substSpecialization_core S S' r none 0 hr_par (by simp) rfl rfl rfl
        (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub (fun _ _ => rfl) hr_not_u0 (by simp) with
      ⟨_, _, _, _, heq_map, _, hrkOn_old, _, _, _⟩
    have hu0' : S'.u0Vars = insert p S.u0Vars := by
      have h1 := hu0_fn (hpr ▸ hd_p0)
      rwa [hpr] at h1
    have hrk0_le : S'.rk0 ≤ S.rk0 := by
      let W' := S'.eqRowSpace.map (projOn S'.u0Vars)
      let W := S'.eqRowSpace.map (projOn S.u0Vars)
      let π : W' →ₗ[ZMod 2] W :=
        { toFun := fun w => ⟨projOn S.u0Vars w.1, by
            rcases w.2 with ⟨y, hy, hy_eq⟩
            refine ⟨y, hy, ?_⟩
            rw [← hy_eq]
            ext z
            simp only [projOn_apply, hu0', Finset.mem_insert]
            by_cases hzu : z ∈ S.u0Vars <;> simp [hzu]⟩
          map_add' := fun a b => Subtype.ext (map_add (projOn S.u0Vars) a.1 b.1)
          map_smul' := fun c a => Subtype.ext (map_smul (projOn S.u0Vars) c a.1) }
      have hπ_inj : Function.Injective π := by
        intro w₁ w₂ hEq
        suffices hdiff : w₁ - w₂ = 0 by exact sub_eq_zero.mp hdiff
        have hw_u0 : projOn S.u0Vars (w₁ - w₂).1 = 0 := by
          have hEq_val : projOn S.u0Vars w₁.1 = projOn S.u0Vars w₂.1 := congrArg Subtype.val hEq
          change projOn S.u0Vars (w₁.1 - w₂.1) = 0
          rw [LinearMap.map_sub, hEq_val, sub_self]
        rcases (w₁ - w₂).2 with ⟨y, hy, hy_eq⟩
        rw [heq_map] at hy
        rcases hy with ⟨v, hv_eq, rfl⟩
        have hv_ker : ∀ z ∈ S.u0Vars, v z = 0 := by
          intro z hz
          have hzr : z ≠ r := fun h => hr_not_u0 (h ▸ hz)
          have h0 := congrArg (fun f : ℕ →₀ ZMod 2 => f z) hw_u0
          rw [← hy_eq] at h0
          simp only [projOn_apply, hu0', Finset.mem_insert, hz, or_true, ↓reduceIte,
            Finsupp.coe_zero, Pi.zero_apply, substLin_none_apply_of_ne r z v hzr] at h0
          simpa using h0
        have hvp0 : v p = 0 := by
          rw [S.eqRowSpace_eq_sum_auxImpulseRow hv_eq, Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun a ha => ?_
          rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
          by_cases ha_u0 : a ∈ S.u0Vars
          · rw [hv_ker a ha_u0, zero_mul]
          · have ha_live : a ∈ S.liveVars :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha, ha_u0⟩
            have ha_ne_p : p ≠ a := fun h =>
              Finset.disjoint_left.mp S.disj_params_aux hp_par (h ▸ ha)
            have ha_np : a ∉ S.params := fun h =>
              Finset.disjoint_left.mp S.disj_params_aux h ha
            have himp_ap : S.homImpulse p a = 0 := by
              have h0 := hno_zero a (Finset.mem_inter.mpr ⟨ha_live, ha⟩)
              rw [S.wireImpulse_apply] at h0
              simpa [hp_par, ha_np, ha] using h0
            rw [S.auxImpulseRow_apply ha p]
            simp [ha_ne_p, hp_par, himp_ap]
        apply Subtype.ext
        rw [Submodule.coe_zero, ← hy_eq]
        ext z
        rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hz' : z ∈ S'.u0Vars
        · simp only [hz', ↓reduceIte]
          rw [hu0'] at hz'
          rcases Finset.mem_insert.mp hz' with hzp | hzu
          · subst z
            rw [substLin_none_apply_of_ne r p v hp_ne_r, hvp0]
          · have hzr : z ≠ r := fun h => hr_not_u0 (h ▸ hzu)
            rw [substLin_none_apply_of_ne r z v hzr, hv_ker z hzu]
        · simp [hz']
      have : Module.Finite (ZMod 2) W' :=
        finiteDimensional_of_le_range_projOn S'.u0Vars W'
          (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      have : Module.Finite (ZMod 2) W :=
        finiteDimensional_of_le_range_projOn S.u0Vars W
          (by rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩)
      have hle_W : Module.finrank (ZMod 2) W' ≤ Module.finrank (ZMod 2) W :=
        LinearMap.finrank_le_finrank_of_injective hπ_inj
      have hW_eq : Module.finrank (ZMod 2) W = S.rk0 := hrkOn_old
      change Module.finrank (ZMod 2) W' ≤ S.rk0
      exact hW_eq ▸ hle_W
    have hkfree_inc : S.kFree + 1 ≤ S'.kFree := by
      have hcard_u0 : S'.u0Vars.card = S.u0Vars.card + 1 := by
        rw [hu0', Finset.card_insert_of_notMem hp_not_u0]
      have hb := S.rk0_le_card_u0Vars
      unfold kFree
      omega
    have hsd0 : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
    change S'.psiPotential ∅ + 7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤
      S.psiPotential ∅ + 3 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi_raw
    rw [hsd0] at hpsi_raw
    exact ⟨S', hc', S'.cheapSpanIndep_empty, by omega, hmeas'⟩

/-- **Mixed Degree-`1` Paired Minimal-Gate Elimination (`ΔΨ ≤ -1 < 0`)**:
in any empty-bank reduced state `S` (`d + 1 ≤ S.effDim`), no minimal gate `g₀ ∈ S.gateVars` can
connect an unpaired-bearing live wire `v ∈ S.baseVars`
(`projOn S.unpairedParams (S.wireImpulse v) ≠ 0`) to a degree-`1` live-aux-free paired parameter
`p ∈ S.pairedVars` (`S.gateChildren p = {g₀}`,
`∀ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 0`), regardless of `(S.gateChildren v).card`
and regardless of `(S.gates g₀).op`'s polarity. -/
theorem mixed_deg_one_paired_minimal_emptyBank_psi_step {n d : ℕ}
    (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hred : S.IsEmptyBankReduced f)
    {g₀ v p : ℕ}
    (hg₀ : g₀ ∈ S.gateVars)
    (hv : v ∈ S.baseVars)
    (hv_unp : projOn S.unpairedParams (S.wireImpulse v) ≠ 0)
    (hp : p ∈ S.pairedVars)
    (hpins :
      ((S.gates g₀).left = some v ∧ (S.gates g₀).right = some p) ∨
      ((S.gates g₀).left = some p ∧ (S.gates g₀).right = some v))
    (hp_only : S.gateChildren p = {g₀})
    (hp_no_aux : ∀ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 0) :
    False := by
  have hno_dead := S.emptyBankReduced_no_dead_gate hcomp hred
  have hqhf0 := (S.emptyBankReduced_homFreeHalfPairs_eq_empty hcomp hred).2
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gv, hwOut_wire, _⟩
  have hout_ne_p : S.output.wire ≠ some p := by
    rw [hwOut_wire]
    intro h
    exact Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hp)
      ((Option.some.inj h) ▸ hwOut_gv)
  have hquad : anfQuad (S.gates g₀).op = 1 := by
    apply S.emptyBankReduced_no_minimal_affine hcomp hred hg₀
    · intro z hz
      rw [Option.mem_def] at hz
      rcases hpins with ⟨hl, _⟩ | ⟨hl, _⟩ <;> rw [hl, Option.some.injEq] at hz <;> subst hz
      · exact hv
      · exact Finset.mem_union_left _ (S.paired_sub hp)
    · intro z hz
      rw [Option.mem_def] at hz
      rcases hpins with ⟨_, hr⟩ | ⟨_, hr⟩ <;> rw [hr, Option.some.injEq] at hz <;> subst hz
      · exact Finset.mem_union_left _ (S.paired_sub hp)
      · exact hv
  have hv_ne_p : v ≠ p := by
    intro hEq
    subst hEq
    apply hv_unp
    ext z
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzu : z ∈ S.unpairedParams
    · have hzp : z ≠ v := fun h => (Finset.mem_sdiff.mp hzu).2 (h ▸ hp)
      rw [S.wireImpulse_apply]
      simp [hzu, (Finset.mem_sdiff.mp hzu).1, S.paired_sub hp, hzp]
    · simp [hzu]
  -- Prepare `S₁` (via `swapParamAux` if `v ∈ S.auxVars`) with `v ∈ S₁.unpairedParams` and all
  -- `p`-invariants preserved:
  have hprep :
      ∃ S₁ : FairSemiCircuit n,
        S₁.ComputesOnPairs f ∧
        S₁.psiPotential ∅ = S.psiPotential ∅ ∧
        S₁.fullMeasure = S.fullMeasure ∧
        S₁.effDim = S.effDim ∧
        S₁.qHomFree = 0 ∧
        S₁.pairedVars = S.pairedVars ∧
        S₁.partner = S.partner ∧
        S₁.gateVars = S.gateVars ∧
        S₁.gates = S.gates ∧
        S₁.output = S.output ∧
        v ∈ S₁.unpairedParams ∧
        (∀ a ∈ S₁.liveVars ∩ S₁.auxVars, S₁.wireImpulse a p = 0) := by
    by_cases hvp : v ∈ S.params
    · have hv_npv : v ∉ S.pairedVars := by
        intro hpv
        apply hv_unp
        ext z; rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hzu : z ∈ S.unpairedParams
        · have hzv : z ≠ v := fun h => (Finset.mem_sdiff.mp hzu).2 (h ▸ hpv)
          rw [S.wireImpulse_apply]
          simp [hzu, (Finset.mem_sdiff.mp hzu).1, hvp, hzv]
        · simp [hzu]
      exact ⟨S, hcomp, rfl, rfl, rfl, hqhf0, rfl, rfl, rfl, rfl, rfl,
        Finset.mem_sdiff.mpr ⟨hvp, hv_npv⟩, hp_no_aux⟩
    · have hv_aux : v ∈ S.auxVars := by
        rcases Finset.mem_union.mp hv with h1 | h2
        · exact (hvp h1).elim
        · exact h2
      have hex_x : ∃ x ∈ S.unpairedParams, S.wireImpulse v x = 1 := by
        by_contra hno; push Not at hno; apply hv_unp
        ext z; rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hzu : z ∈ S.unpairedParams
        · simp only [hzu, ↓reduceIte]
          rcases zmod_two_eq_zero_or_one (S.wireImpulse v z) with h0 | h1
          · exact h0
          · exact (hno z hzu h1).elim
        · simp [hzu]
      rcases hex_x with ⟨x, hx_unp, hxv1⟩
      have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
      have hx_npv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx_unp).2
      have hhom : S.homImpulse x v = 1 := by
        rw [S.wireImpulse_apply] at hxv1
        simpa [hx_par, hvp, hv_aux] using hxv1
      let S₁ := S.swapParamAux x v hx_unp hv_aux hhom
      have hspec₁ := S.swapParamAux_spec hcomp x v hx_unp hv_aux hhom
      rcases S.swapParamAux_psi_eq ∅ hcomp x v hx_unp hv_aux hhom with
        ⟨_, _, hpsi₁, hmeas₁⟩
      have hbase₁ : S₁.baseVars = S.baseVars := by
        ext z
        simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ((rfl | ⟨_, hzp⟩) | (rfl | ⟨_, hza⟩))
          · exact Or.inr hv_aux
          · exact Or.inl hzp
          · exact Or.inl hx_par
          · exact Or.inr hza
        · rintro (hzp | hza)
          · by_cases hzx : z = x
            · subst hzx; exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr ⟨hzx, hzp⟩)
          · by_cases hzv : z = v
            · subst hzv; exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hzv, hza⟩)
      have hu0₁ : S₁.u0Vars = S.u0Vars := by
        ext z; simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, hbase₁]; rfl
      have hlive₁ : S₁.liveVars = S.liveVars := by
        unfold liveVars; rw [hbase₁, hu0₁]
      have heq₁ : S₁.eqRowSpace = S.eqRowSpace := rfl
      have hqhf₁ : S₁.qHomFree = S.qHomFree := by
        unfold qHomFree homFreeHalfPairs
        classical
        have hhalf₁ : S₁.halfPairs = S.halfPairs := rfl
        have hpart_s : S₁.partner = S.partner := rfl
        have hdeg₁ : ∀ z, S₁.gateOutDeg z = S.gateOutDeg z := fun _ => rfl
        have hquot₁ : S₁.quotLiveSpace S₁.u0Vars = S.quotLiveSpace S.u0Vars := by
          unfold quotLiveSpace; rw [heq₁, hu0₁, hlive₁]
        simp [hhalf₁, hpart_s, hdeg₁, hquot₁]
      have hv_unp₁ : v ∈ S₁.unpairedParams := by
        have hv_npv : v ∉ S.pairedVars := fun hpv => hvp (S.paired_sub hpv)
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v _, hv_npv⟩
      have hp_no_aux₁ : ∀ a ∈ S₁.liveVars ∩ S₁.auxVars, S₁.wireImpulse a p = 0 := by
        intro a ha
        rcases Finset.mem_inter.mp ha with ⟨ha_l₁, ha_a₁⟩
        have ha_l : a ∈ S.liveVars := hlive₁ ▸ ha_l₁
        have hp_par₁ : p ∈ S₁.params := S₁.paired_sub hp
        have ha_np₁ : a ∉ S₁.params := fun h =>
          Finset.disjoint_left.mp S₁.disj_params_aux h ha_a₁
        have hpa : p ≠ a := fun h => ha_np₁ (h ▸ hp_par₁)
        have hmem_row : S₁.auxImpulseRow a ∈ S.eqRowSpace := by
          rw [← heq₁]; exact S₁.auxImpulseRow_mem_eqRowSpace ha_a₁
        have hval := congrArg (fun f : ℕ →₀ ZMod 2 => f p)
          (S.eqRowSpace_eq_sum_auxImpulseRow hmem_row)
        rw [S₁.auxImpulseRow_apply ha_a₁ p] at hval
        simp only [hpa, ↓reduceIte, hp_par₁, Finsupp.finsetSum_apply, Finsupp.coe_smul,
          Pi.smul_apply, smul_eq_mul] at hval
        have hsum0 : (∑ b ∈ S.auxVars, S₁.auxImpulseRow a b * S.auxImpulseRow b p) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          by_cases hb_u0 : b ∈ S.u0Vars
          · have hba : b ≠ a := fun h => (Finset.mem_sdiff.mp ha_l).2 (h ▸ hb_u0)
            have hb_np₁ : b ∉ S₁.params := by
              intro hb_p₁
              rcases Finset.mem_insert.mp hb_p₁ with hbv | hb_er
              · subst hbv
                have hv_deg0 : S.gateOutDeg b = 0 := (Finset.mem_filter.mp hb_u0).2
                rcases (S.gateOutDeg_eq_zero_iff b).mp hv_deg0 with ⟨hemp_b, _⟩
                have hg₀_in_b : g₀ ∈ S.gateChildren b := by
                  refine Finset.mem_filter.mpr ⟨hg₀, ?_⟩
                  rcases hpins with ⟨hl, _⟩ | ⟨_, hr⟩
                  · exact Or.inl hl
                  · exact Or.inr hr
                rw [hemp_b] at hg₀_in_b
                exact Finset.notMem_empty _ hg₀_in_b
              · exact Finset.disjoint_left.mp S.disj_params_aux (Finset.mem_erase.mp hb_er).2 hb
            rw [S₁.auxImpulseRow_apply ha_a₁ b]
            simp [hba, hb_np₁]
          · have hb_live : b ∈ S.liveVars :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hb, hb_u0⟩
            have hp_par : p ∈ S.params := S.paired_sub hp
            have hb_np : b ∉ S.params := fun h =>
              Finset.disjoint_left.mp S.disj_params_aux h hb
            have hpb : p ≠ b := fun h => hb_np (h ▸ hp_par)
            have h0 := hp_no_aux b (Finset.mem_inter.mpr ⟨hb_live, hb⟩)
            rw [S.wireImpulse_apply] at h0
            have hhom0 : S.homImpulse p b = 0 := by simpa [hp_par, hb_np, hb] using h0
            rw [S.auxImpulseRow_apply hb p]
            simp [hpb, hp_par, hhom0]
        rw [hsum0] at hval
        rw [S₁.wireImpulse_apply]
        simp [hp_par₁, ha_np₁, ha_a₁, hval]
      exact ⟨S₁, hspec₁.1, hpsi₁, hmeas₁, hspec₁.2.2.2.1, hqhf₁.trans hqhf0,
        rfl, rfl, rfl, rfl, rfl, hv_unp₁, hp_no_aux₁⟩
  rcases hprep with ⟨S₁, hc₁, hpsi₁, hmeas₁, heff₁, hqhf₁, hpv₁, hpart₁, hgv₁, hgates₁,
    hout₁, hv₁, hp_no_aux₁⟩
  -- Pick `c : ZMod 2` annihilating `g₀` on `v`:
  have hex_ann : ∃ c γ : ZMod 2,
      (∀ b : ZMod 2, (S.gates g₀).left = some v → (S.gates g₀).op c b = γ) ∧
      (∀ a : ZMod 2, (S.gates g₀).right = some v → (S.gates g₀).op a c = γ) := by
    rcases hpins with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad true with
        ⟨c, γ, hann⟩
      refine ⟨c, γ, fun b _ => ?_, fun _ hr_v => ?_⟩
      · simpa using hann c b
      · exact (hv_ne_p (Option.some.inj (hr_v.symm.trans hr))).elim
    · rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad false with
        ⟨c, γ, hann⟩
      refine ⟨c, γ, fun _ hl_v => ?_, fun a _ => ?_⟩
      · exact (hv_ne_p (Option.some.inj (hl_v.symm.trans hl))).elim
      · simpa using hann a c
  rcases hex_ann with ⟨c, γ, hannL, hannR⟩
  have hdeg_v₁ : 1 ≤ S₁.gateOutDeg v := by
    by_contra hlt
    have hd0 : S₁.gateOutDeg v = 0 := by omega
    have hch_emp : S₁.gateChildren v = ∅ := ((S₁.gateOutDeg_eq_zero_iff v).mp hd0).1
    have hg₀_ch₁ : g₀ ∈ S₁.gateChildren v := by
      refine Finset.mem_filter.mpr ⟨hgv₁.symm ▸ hg₀, ?_⟩
      rw [hgates₁]
      rcases hpins with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr hr
    rw [hch_emp] at hg₀_ch₁
    exact Finset.notMem_empty _ hg₀_ch₁
  let S_fix := S₁.fixUnpairedConst v hv₁ c
  have heff_fix_add : S_fix.effDim + 1 = S₁.effDim :=
    (S₁.fixUnpairedConst_spec hc₁ v hv₁ c).2.2.2.1
  rcases S₁.fixUnpairedConst_psi_raw ∅ hc₁ S₁.cheapSpanIndep_empty v hv₁ hdeg_v₁ c with
    ⟨R₀, hR₀_sub, _, hc_fix, _, _, _, _, hpsi_fix_raw, hmeas_fix⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  have heff_fix : d ≤ S_fix.effDim := by omega
  have hno_dead_fix :
      ∀ u ∈ S_fix.gateVars, S_fix.output.wire ≠ some u → (S_fix.gateChildren u).Nonempty := by
    intro u hu hout_u
    have hu_S : u ∈ S.gateVars := hgv₁ ▸ hu
    have hout_S : S.output.wire ≠ some u := by
      intro h
      apply hout_u
      dsimp [S_fix, fixUnpairedConst, rerouteSemiOutput]
      have huv : u ≠ v := fun hEq =>
        Finset.disjoint_left.mp S₁.disj_params_gates (hEq ▸ (Finset.mem_sdiff.mp hv₁).1) hu
      simp [hout₁, h, huv]
    rcases hno_dead u hu_S hout_S with ⟨w, hw⟩
    rcases Finset.mem_filter.mp hw with ⟨hw_gv, hwl | hwr⟩
    · refine ⟨w, Finset.mem_filter.mpr ⟨hgv₁.symm ▸ hw_gv, Or.inl ?_⟩⟩
      dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
      rw [hgates₁, hwl]
      have huv : u ≠ v := fun hEq =>
        Finset.disjoint_left.mp S₁.disj_params_gates (hEq ▸ (Finset.mem_sdiff.mp hv₁).1) hu
      simp [huv]
    · refine ⟨w, Finset.mem_filter.mpr ⟨hgv₁.symm ▸ hw_gv, Or.inr ?_⟩⟩
      dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
      rw [hgates₁, hwr]
      have huv : u ≠ v := fun hEq =>
        Finset.disjoint_left.mp S₁.disj_params_gates (hEq ▸ (Finset.mem_sdiff.mp hv₁).1) hu
      simp [huv]
  let M₀ : Finset ℕ := {g₀}
  let K_pin : Finset ℕ := S.gateChildren v
  have hM₀_sub : M₀ ⊆ S_fix.gateVars :=
    Finset.singleton_subset_iff.mpr (hgv₁.symm ▸ hg₀)
  have hKpin_sub : K_pin ⊆ S_fix.gateVars := fun g hg =>
    hgv₁.symm ▸ (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S_fix.gates g).left = none ∨ (S_fix.gates g).right = none := by
    intro g hg
    dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
    rw [hgates₁]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  have hg₀_in_pin : g₀ ∈ K_pin := by
    refine Finset.mem_filter.mpr ⟨hg₀, ?_⟩
    rcases hpins with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact Or.inl hl
    · exact Or.inr hr
  have hM₀_min_fix : ∀ g ∈ M₀,
      (∀ u ∈ S_fix.gateVars, (S_fix.gates g).left ≠ some u) ∧
      (∀ u ∈ S_fix.gateVars, (S_fix.gates g).right ≠ some u) := by
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    constructor <;> intro u hu <;> dsimp [S_fix, fixUnpairedConst, rerouteSemiGate] <;>
      rw [hgates₁]
    · by_cases h1 : (S.gates g₀).left = some v
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rcases hpins with ⟨hl, _⟩ | ⟨hl, _⟩
        · exact (h1 hl).elim
        · rw [hl]; intro h
          exact Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hp)
            ((Option.some.inj h).symm ▸ (hgv₁ ▸ hu))
    · by_cases h1 : (S.gates g₀).right = some v
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rcases hpins with ⟨_, hr⟩ | ⟨_, hr⟩
        · rw [hr]; intro h
          exact Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hp)
            ((Option.some.inj h).symm ▸ (hgv₁ ▸ hu))
        · exact (h1 hr).elim
  have hM₀_val : ∀ g ∈ M₀, ∃ γ' : ZMod 2,
      ∀ u : ℕ → ZMod 2, S_fix.inPairZeroSet u → S_fix.evalVar u g = γ' := by
    intro g hg
    rw [Finset.mem_singleton.mp hg]
    refine ⟨γ, fun u _ => ?_⟩
    have hg_gv : g₀ ∈ S_fix.gateVars := hgv₁.symm ▸ hg₀
    have hg_hdr : S_fix.gates g₀ = rerouteSemiGate v none c (S.gates g₀) := by
      change rerouteSemiGate v none c (S₁.gates g₀) = _
      rw [hgates₁]
    rw [S_fix.evalVar_gate u hg_gv, hg_hdr]
    dsimp only [rerouteSemiGate]
    rcases hpins with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · have hr_nv : (S.gates g₀).right ≠ some v := by
        rw [hr]; exact fun h => hv_ne_p (Option.some.inj h).symm
      simp only [hl, hr_nv, ↓reduceIte, evalOpt, zero_add]
      exact hannL _ hl
    · have hl_nv : (S.gates g₀).left ≠ some v := by
        rw [hl]; exact fun h => hv_ne_p (Option.some.inj h).symm
      simp only [hl_nv, hr, ↓reduceIte, evalOpt, zero_add]
      exact hannR _ hr
  rcases S_fix.exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin
      hdisp hc_fix heff_fix hno_dead_fix M₀ K_pin hM₀_sub hM₀_val hM₀_min_fix
      hKpin_sub hKpin_none with
    ⟨K, hM₀_sub_K, hK_sub, hK_val, hcount⟩
  rcases S_fix.deletePureAndConstGates_exists hc_fix K K_pin hK_sub hK_val
      hKpin_sub hKpin_none with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, himp₃, _, hcard₃, hdeg0₃, hiso₃, hmeas_le₃, _⟩
  rcases psiPotential_sub_gates_exact_credit_emptyBank S_fix S₃ hpar₃ hpv₃
      (fun z _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃ with
    ⟨hkf_le₃, hqhf_le₃, helive_le₃, hexact₃⟩
  -- Verify `S_fix.qHomFree = 0`, `S₃.gateOutDeg p = 0`, and `∀ a ∈ S₃.liveVars ∩ S₃.auxVars, S₃.wireImpulse a p = 0`:
  have hv_par₁ : v ∈ S₁.params := (Finset.mem_sdiff.mp hv₁).1
  have hv_not_u0₁ : v ∉ S₁.u0Vars := by
    intro hu0
    have hd0 : S₁.gateOutDeg v = 0 := (Finset.mem_filter.mp hu0).2
    have h1 : S₁.gateChildren v = ∅ := ((S₁.gateOutDeg_eq_zero_iff v).mp hd0).1
    have hg₀_ch₁ : g₀ ∈ S₁.gateChildren v := by
      refine Finset.mem_filter.mpr ⟨hgv₁.symm ▸ hg₀, ?_⟩
      rw [hgates₁]
      exact (Finset.mem_filter.mp hg₀_in_pin).2
    rw [h1] at hg₀_ch₁
    exact Finset.notMem_empty _ hg₀_ch₁
  have hpv_sub_fix : S_fix.pairedVars ⊆ S₁.pairedVars.erase v := fun q hq =>
    Finset.mem_erase.mpr ⟨fun hqv => (Finset.mem_sdiff.mp hv₁).2 (hqv ▸ hq), hq⟩
  rcases substSpecialization_core S₁ S_fix v none c hv_par₁ (by simp) rfl rfl rfl
      (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub_fix (fun _ _ => rfl)
      hv_not_u0₁ (by simp) with
    ⟨hbase_fix, _, _, hlive_sub_fix, _, himp_fix, _, _, _, _⟩
  -- Note `S_fix` preserves `qHomFree = 0`? Even simpler: we don't even need `S_fix.qHomFree = 0`!
  -- Look: either `p ∈ S₃.homFreeHalfPairs ∨ S₃.partner p ∈ S₃.homFreeHalfPairs`
  -- (in which case `p`'s half-pair rep `q₀` is in `S₃.homFreeHalfPairs \ S_fix.homFreeHalfPairs`?
  -- Wait: if `q₀` WAS ALREADY in `S_fix.homFreeHalfPairs`, then `S_fix.qHomFree ≥ 1`!),
  -- OR `liveAuxFree_unused_pairedVar_psi_drop_four_emptyBank` on `S₃` drops `Ψ` by `-4`!
  -- Wait: why wasn't `q₀` in `S_fix.homFreeHalfPairs`?! Because in `S_fix`, `g₀` STILL reads `some p` (`p ≠ v`!), so `S_fix.gateOutDeg p ≥ 1`!!
  have hg₀_reads_p_fix : g₀ ∈ S_fix.gateChildren p := by
    refine Finset.mem_filter.mpr ⟨hgv₁.symm ▸ hg₀, ?_⟩
    dsimp [S_fix, fixUnpairedConst, rerouteSemiGate]
    rw [hgates₁]
    rcases hpins with ⟨_, hr⟩ | ⟨hl, _⟩
    · right; simp [hr, hv_ne_p.symm]
    · left; simp [hl, hv_ne_p.symm]
  have hdeg_p_pos_fix : 1 ≤ S_fix.gateOutDeg p := by
    by_contra hlt
    have hd0 : S_fix.gateOutDeg p = 0 := by omega
    have hemp := ((S_fix.gateOutDeg_eq_zero_iff p).mp hd0).1
    rw [hemp] at hg₀_reads_p_fix
    exact Finset.notMem_empty _ hg₀_reads_p_fix
  have hp_not_hf_fix : p ∉ S_fix.homFreeHalfPairs ∧ S_fix.partner p ∉ S_fix.homFreeHalfPairs := by
    constructor
    · intro hmem
      have hd0 : S_fix.gateOutDeg p = 0 := (S_fix.mem_homFreeHalfPairs_sub hmem).2.1
      omega
    · intro hmem
      have hd0 : S_fix.gateOutDeg (S_fix.partner (S_fix.partner p)) = 0 :=
        (S_fix.mem_homFreeHalfPairs_sub hmem).2.2
      have hpr_fix : S_fix.partner (S_fix.partner p) = p :=
        S_fix.partner_invol p (hpv₁.symm ▸ hp)
      rw [hpr_fix] at hd0
      omega
  -- Prove `S₃.gateOutDeg p = 0`:
  have hp_base_fix : p ∈ S_fix.baseVars :=
    Finset.mem_union_left _ (S_fix.paired_sub (hpv₁.symm ▸ hp))
  have hout_fix_ne_p : S_fix.output.wire ≠ some p := by
    dsimp [S_fix, fixUnpairedConst, rerouteSemiOutput]
    rw [hout₁]
    by_cases h1 : S.output.wire = some v
    · simp [h1]
    · simp [h1, hout_ne_p]
  have hch_p_sub_K : S_fix.gateChildren p ⊆ K := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_gv, hgl | hgr⟩
    · dsimp [S_fix, fixUnpairedConst, rerouteSemiGate] at hgl
      rw [hgates₁] at hgl
      by_cases h1 : (S.gates g).left = some v
      · simp [h1] at hgl
      · simp only [h1, ↓reduceIte] at hgl
        have hg_S : g ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hgv₁ ▸ hg_gv, Or.inl hgl⟩
        rw [hp_only, Finset.mem_singleton] at hg_S
        subst hg_S
        exact hM₀_sub_K (Finset.mem_singleton_self g)
    · dsimp [S_fix, fixUnpairedConst, rerouteSemiGate] at hgr
      rw [hgates₁] at hgr
      by_cases h1 : (S.gates g).right = some v
      · simp [h1] at hgr
      · simp only [h1, ↓reduceIte] at hgr
        have hg_S : g ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hgv₁ ▸ hg_gv, Or.inr hgr⟩
        rw [hp_only, Finset.mem_singleton] at hg_S
        subst hg_S
        exact hM₀_sub_K (Finset.mem_singleton_self g)
  have hdeg_p0₃ : S₃.gateOutDeg p = 0 :=
    hiso₃ p hp_base_fix hout_fix_ne_p hch_p_sub_K
  have hp_no_aux₃ : ∀ a ∈ S₃.liveVars ∩ S₃.auxVars, S₃.wireImpulse a p = 0 := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨ha_l₃, ha_a₃⟩
    have ha_a_fix : a ∈ S_fix.auxVars := haux₃ ▸ ha_a₃
    have ha_base_fix : a ∈ S_fix.baseVars := Finset.mem_union_right _ ha_a_fix
    have hbase₃ : S₃.baseVars = S_fix.baseVars := by unfold baseVars; rw [hpar₃, haux₃]
    have hu0_sub₃ := (psiPotential_sub_gates_le_of_same_base_sub_eqRow S_fix S₃ ∅
      hpar₃ hpv₃ (fun z _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃).1
    have ha_l_fix : a ∈ S_fix.liveVars := by
      rcases Finset.mem_sdiff.mp ha_l₃ with ⟨ha_b₃, ha_nu0₃⟩
      exact Finset.mem_sdiff.mpr ⟨hbase₃ ▸ ha_b₃, fun hu0 => ha_nu0₃ (hu0_sub₃ hu0)⟩
    have ha_l₁ : a ∈ S₁.liveVars := (Finset.mem_erase.mp (hlive_sub_fix ha_l_fix)).2
    have ha_a₁ : a ∈ S₁.auxVars := ha_a_fix
    rw [himp₃ a ha_base_fix, himp_fix a ha_base_fix,
      substLin_none_apply_of_ne v p (S₁.wireImpulse a) hv_ne_p.symm]
    exact hp_no_aux₁ a (Finset.mem_inter.mpr ⟨ha_l₁, ha_a₁⟩)
  have hM₀_card : M₀.card = 1 := Finset.card_singleton g₀
  have hsd0 : (∅ \ ∅ : Finset ℕ).card = 0 := by simp
  change S_fix.psiPotential ∅ ≤ S₁.psiPotential ∅ + 5 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi_fix_raw
  rw [hsd0, hpsi₁] at hpsi_fix_raw
  have hmeas_fix_lt : S_fix.fullMeasure < S.fullMeasure := hmeas₁ ▸ hmeas_fix
  have hmeas₃_lt : S₃.fullMeasure < S.fullMeasure := lt_of_le_of_lt hmeas_le₃ hmeas_fix_lt
  have hp_pv₃ : p ∈ S₃.pairedVars := by rw [hpv₃]; exact hpv₁.symm ▸ hp
  rcases S₃.liveAuxFree_unused_pairedVar_psi_drop_four_emptyBank hc₃ hp_pv₃ hdeg_p0₃ hp_no_aux₃ with
    hhf₃ | ⟨S₄, hc₄, _, hpsi₄, hmeas₄⟩
  · -- `{p, partner p}` newly entered `S₃.homFreeHalfPairs`, so `S₃.qHomFree ≥ S_fix.qHomFree + 1`!
    have hqhf_inc : S_fix.qHomFree + 1 ≤ S₃.qHomFree := by
      have hsub_hf : S_fix.homFreeHalfPairs ⊆ S₃.homFreeHalfPairs := by
        intro q hq
        unfold homFreeHalfPairs at hq ⊢
        classical
        rcases Finset.mem_filter.mp hq with ⟨hq_hp, hd1, hd2, hquot0⟩
        have hq_pv : q ∈ S_fix.pairedVars := (Finset.mem_filter.mp hq_hp).1
        have hrq_pv : S_fix.partner q ∈ S_fix.pairedVars := S_fix.partner_mem q hq_pv
        have hhalf_eq : S₃.halfPairs = S_fix.halfPairs := by
          unfold halfPairs; rw [hpv₃, hpart₃]
        have hu0_sub₃ := (psiPotential_sub_gates_le_of_same_base_sub_eqRow S_fix S₃ ∅
          hpar₃ hpv₃ (fun z _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃).1
        have hbase₃ : S₃.baseVars = S_fix.baseVars := by unfold baseVars; rw [hpar₃, haux₃]
        refine Finset.mem_filter.mpr ⟨hhalf_eq ▸ hq_hp,
          hdeg0₃ q (Finset.mem_union_left _ (S_fix.paired_sub hq_pv)) hd1, ?_, ?_⟩
        · rw [hpart₃]; exact hdeg0₃ _ (Finset.mem_union_left _ (S_fix.paired_sub hrq_pv)) hd2
        · rintro _ ⟨y, ⟨hy_eq, hy_ker⟩, rfl⟩
          rw [heq₃] at hy_eq
          have hy_old : projOn S_fix.liveVars y ∈ S_fix.quotLiveSpace S_fix.u0Vars :=
            ⟨y, ⟨hy_eq, ker_projOn_antitone hu0_sub₃ hy_ker⟩, rfl⟩
          rcases hquot0 _ hy_old with ⟨hyq, hyrq⟩
          have hq_l₃ : q ∈ S₃.liveVars := Finset.mem_sdiff.mpr
            ⟨hbase₃.symm ▸ Finset.mem_union_left _ (S_fix.paired_sub hq_pv),
              fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (hpv₃ ▸ hq_pv)⟩
          have hrq_l₃ : S_fix.partner q ∈ S₃.liveVars := Finset.mem_sdiff.mpr
            ⟨hbase₃.symm ▸ Finset.mem_union_left _ (S_fix.paired_sub hrq_pv),
              fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 (hpv₃ ▸ hrq_pv)⟩
          have hq_l_f : q ∈ S_fix.liveVars := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (S_fix.paired_sub hq_pv),
              fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hq_pv⟩
          have hrq_l_f : S_fix.partner q ∈ S_fix.liveVars := Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (S_fix.paired_sub hrq_pv),
              fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hrq_pv⟩
          rw [hpart₃, projOn_apply, projOn_apply]
          rw [projOn_apply] at hyq hyrq
          simp only [hq_l_f, hrq_l_f, ↓reduceIte] at hyq hyrq
          simp [hq_l₃, hrq_l₃, hyq, hyrq]
      rcases hhf₃ with hp_hf | hr_hf
      · have hnot : p ∉ S_fix.homFreeHalfPairs := hp_not_hf_fix.1
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_hf, fun hEq => hnot (hEq ▸ hp_hf)⟩)
        unfold qHomFree; omega
      · have hnot : S₃.partner p ∉ S_fix.homFreeHalfPairs := by
          rw [hpart₃]; exact hp_not_hf_fix.2
        have hlt := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_hf, fun hEq => hnot (hEq ▸ hr_hf)⟩)
        unfold qHomFree; omega
    exact hred ⟨S₃, hc₃, by omega, hmeas₃_lt⟩
  · exact hred ⟨S₄, hc₄, by omega, lt_trans hmeas₄ hmeas₃_lt⟩

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
