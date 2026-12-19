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

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
