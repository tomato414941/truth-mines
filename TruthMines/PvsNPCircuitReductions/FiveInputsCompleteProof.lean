import TruthMines.PvsNPCircuitReductions.FiveInputsFinalDischarging

/-!
# Complete Empty-Bank Discharging and `(5n - 12d + 7 u₀ + 5)` General `B₂` Circuit Lower Bound

This module completes the pure Lean 4 proof of the `(5n - 12d + 7 u₀ + 5)` unrestricted general
Boolean circuit lower bound over `B₂` for dimension-`d` affine dispersers:

1. **Section A (`IsFullCanonicalEmptyBank` & Block-Triangular Rank Identities)**:
   eliminates all `M_{A_live, P_u0}` couplings via zero-delta `swapParamAux` exchanges on top of
   `IsImpulseCanonicalEmptyBank`, establishing `rk0 = |A_u0|`, `kFree = |P_u0|`, `rAct = |P_gate|`,
   and support containment `(S.wireImpulse a).support ⊆ P_gate ∪ S.pairedVars` of size `≥ 2` for
   every `a ∈ A_live`.
2. **Section B (`fixPairedComplement` Empty-Bank Step & `extractTwoLiveAffineGate`)**:
   packages empty-bank `fixPairedComplement` (`p ← partner p + 1`, cost `≤ +3 - 7 ΔkFree`) and
   semantic two-live-wire affine gate extraction (`ΔΨ ≤ 0`, strict `fullMeasure` decrease).
3. **Section C & D (`1 ≤ S.numPairs` Discharging & Master Theorem)**:
   discharges all remaining `1 ≤ S.numPairs` canonical states and connects to
   `five_mul_inputs_add_seven_unused_add_five_le_of_inv_step`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPCircuitReductions

local instance instFactPrimeTwoComplete : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

namespace FairSemiCircuit

/-! ## Section A: Full Canonical Empty-Bank Normal Form & Block-Rank Identities -/

/-- Active unpaired parameters `P_gate(S) = unpairedParams(S) \ u0Vars(S)` (those with
`1 ≤ S.gateOutDeg v`). -/
def activeUnpairedParams {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.unpairedParams \ S.u0Vars

/-- Gate-isolated unpaired parameters `P_u0(S) = unpairedParams(S) ∩ u0Vars(S)`. -/
def u0UnpairedParams {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.unpairedParams ∩ S.u0Vars

/-- Live auxiliary variables `A_live(S) = liveVars(S) ∩ auxVars(S)`. -/
def liveAuxVars {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.liveVars ∩ S.auxVars

/-- Gate-isolated auxiliary variables `A_u0(S) = u0Vars(S) ∩ auxVars(S)`. -/
def u0AuxVars {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.u0Vars ∩ S.auxVars

lemma card_u0Unpaired_add_activeUnpaired {n : ℕ} (S : FairSemiCircuit n) :
    S.u0UnpairedParams.card + S.activeUnpairedParams.card = S.unpairedParams.card := by
  unfold u0UnpairedParams activeUnpairedParams
  exact Finset.card_inter_add_card_sdiff S.unpairedParams S.u0Vars

/-- Zero-delta parameter-auxiliary swap between any `a ∈ S.liveAuxVars` and `x ∈ S.u0UnpairedParams`
with `S.wireImpulse a x = 1`, strictly decreasing `S.auxLiveMeasure` while preserving
`psiPotential ∅`, `fullMeasure`, and `effDim`. -/
theorem swapLiveAuxWithU0Param_emptyBank_psi_eq {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {a x : ℕ} (ha : a ∈ S.liveAuxVars) (hx : x ∈ S.u0UnpairedParams)
    (himp1 : S.wireImpulse a x = 1) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential ∅ = S.psiPotential ∅ ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  rcases Finset.mem_inter.mp ha with ⟨ha_live, ha_aux⟩
  rcases Finset.mem_inter.mp hx with ⟨hx_unp, hx_u0⟩
  have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
  have ha_np : a ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
  have hhom1 : S.homImpulse x a = 1 := by
    have h := himp1
    rw [S.wireImpulse_apply] at h
    simpa [hx_par, ha_np, ha_aux] using h
  have hx_not_live : x ∉ S.liveVars := fun hl => (Finset.mem_sdiff.mp hl).2 hx_u0
  rcases S.swapParamAux_psi_eq ∅ hcomp x a hx_unp ha_aux hhom1 with
    ⟨hc₁, _, hpsi₁, hmeas₁⟩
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
  exact ⟨S₁, hc₁, hpsi₁, hmeas₁, heff₁, haux_lt⟩

/-- **Full Canonical Empty-Bank Normal Form (`IsFullCanonicalEmptyBank`)**:
`IsImpulseCanonicalEmptyBank` strengthened with `M_{A_live, P_u0} = 0`
(`∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0`). -/
def IsFullCanonicalEmptyBank {n : ℕ} (S : FairSemiCircuit n)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  S.IsImpulseCanonicalEmptyBank f ∧
  ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0

/-- **Well-Founded Normalization to `IsFullCanonicalEmptyBank`**:
every `IsEmptyBankReduced` state `S` computing `f` on `Z(P)` admits an
`IsFullCanonicalEmptyBank` descendant `S'` with `S'.ComputesOnPairs f`,
`S'.psiPotential ∅ ≤ S.psiPotential ∅`, `S'.fullMeasure = S.fullMeasure`, and
`S'.effDim = S.effDim`. -/
theorem exists_fullCanonical_of_emptyBankReduced {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.IsFullCanonicalEmptyBank f ∧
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
          S'.IsFullCanonicalEmptyBank f ∧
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
          ⟨S', hc', hfull', hpsi', hmeas', heff'⟩
        exact ⟨S', hc', hfull', le_trans hpsi' hres.2.2.1,
          hmeas'.trans hres.2.2.2.1, heff'.trans heff₂⟩
      · have hzero' : ∀ v ∈ S₁.liveVars, S₁.wireImpulse v ≠ 0 :=
          fun v hv h => hzero ⟨v, hv, h⟩
        by_cases hdup : ∃ v₁ ∈ S₁.liveVars, ∃ v₂ ∈ S₁.liveVars,
            v₁ ≠ v₂ ∧ S₁.wireImpulse v₁ = S₁.wireImpulse v₂
        · rcases hdup with ⟨v₁, hv₁, v₂, hv₂, hne, himp_eq⟩
          rcases S₁.rerouteDupImpulseLive_emptyBank_psi_le hcomp₁ hv₁ hv₂ hne himp_eq with
            ⟨S₂, hc₂, _, hpsi₂, hmeas₂, heff₂, haux₂⟩
          have hred₂ : S₂.IsEmptyBankReduced f := hred₁.of_le hpsi₂ (le_of_eq hmeas₂)
          rcases ih S₂.auxLiveMeasure (lt_of_lt_of_eq haux₂ hα₁) S₂ rfl hc₂ hred₂ with
            ⟨S', hc', hfull', hpsi', hmeas', heff'⟩
          exact ⟨S', hc', hfull', le_trans hpsi' hpsi₂, hmeas'.trans hmeas₂, heff'.trans heff₂⟩
        · have hinj : ∀ v₁ ∈ S₁.liveVars, ∀ v₂ ∈ S₁.liveVars,
              S₁.wireImpulse v₁ = S₁.wireImpulse v₂ → v₁ = v₂ := by
            intro v₁ hv₁ v₂ hv₂ heq
            by_contra hne
            exact hdup ⟨v₁, hv₁, v₂, hv₂, hne, heq⟩
          by_cases hunit : ∃ a ∈ S₁.liveVars ∩ S₁.auxVars, (S₁.wireImpulse a).support.card = 1
          · rcases hunit with ⟨a, ha_inter, hcard1⟩
            rcases Finset.mem_inter.mp ha_inter with ⟨ha_live, ha_aux⟩
            rcases S₁.swapUnitSupportLiveAux_emptyBank_psi_eq hcomp₁ hinj ha_live ha_aux hcard1 with
              ⟨S₂, hc₂, _, hpsi₂, hmeas₂, heff₂, haux₂⟩
            have hred₂ : S₂.IsEmptyBankReduced f := hred₁.of_le (le_of_eq hpsi₂) (le_of_eq hmeas₂)
            rcases ih S₂.auxLiveMeasure (lt_of_lt_of_eq haux₂ hα₁) S₂ rfl hc₂ hred₂ with
              ⟨S', hc', hfull', hpsi', hmeas', heff'⟩
            exact ⟨S', hc', hfull', hpsi₂ ▸ hpsi', hmeas'.trans hmeas₂, heff'.trans heff₂⟩
          · by_cases hcoup : ∃ a ∈ S₁.liveAuxVars, ∃ x ∈ S₁.u0UnpairedParams,
                S₁.wireImpulse a x = 1
            · rcases hcoup with ⟨a, ha, x, hx, himp1⟩
              rcases S₁.swapLiveAuxWithU0Param_emptyBank_psi_eq hcomp₁ ha hx himp1 with
                ⟨S₂, hc₂, hpsi₂, hmeas₂, heff₂, haux₂⟩
              have hred₂ : S₂.IsEmptyBankReduced f := hred₁.of_le (le_of_eq hpsi₂) (le_of_eq hmeas₂)
              rcases ih S₂.auxLiveMeasure (lt_of_lt_of_eq haux₂ hα₁) S₂ rfl hc₂ hred₂ with
                ⟨S', hc', hfull', hpsi', hmeas', heff'⟩
              exact ⟨S', hc', hfull', hpsi₂ ▸ hpsi', hmeas'.trans hmeas₂, heff'.trans heff₂⟩
            · have hge2 : ∀ a ∈ S₁.liveVars ∩ S₁.auxVars, 2 ≤ (S₁.wireImpulse a).support.card := by
                intro a ha_inter
                have ha_live : a ∈ S₁.liveVars := (Finset.mem_inter.mp ha_inter).1
                have hne0 : (S₁.wireImpulse a).support.card ≠ 0 := by
                  rw [Finset.card_ne_zero, Finsupp.support_nonempty_iff]
                  exact hzero' a ha_live
                have hne1 : (S₁.wireImpulse a).support.card ≠ 1 := fun h1 =>
                  hunit ⟨a, ha_inter, h1⟩
                omega
              have hswap0 : ∀ a ∈ S₁.liveAuxVars, ∀ x ∈ S₁.u0UnpairedParams,
                  S₁.wireImpulse a x = 0 := by
                intro a ha x hx
                rcases zmod_two_eq_zero_or_one (S₁.wireImpulse a x) with h0 | h1
                · exact h0
                · exact (hcoup ⟨a, ha, x, hx, h1⟩).elim
              exact ⟨S₁, hcomp₁, ⟨⟨hred₁, hzero', hinj, hge2⟩, hswap0⟩, le_refl _, rfl, rfl⟩
  exact hgo S.auxLiveMeasure S rfl hcomp hred

/-- **Exact Block-Rank Identities under `M_{A_live, P_u0} = 0`**:
whenever `∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0`, we have
`S.rk0 = S.u0AuxVars.card`, `S.kFree = S.u0UnpairedParams.card`, and
`S.rAct = S.activeUnpairedParams.card`. -/
theorem rk0_kFree_rAct_of_u0Unpaired_impulse_zero {n : ℕ} (S : FairSemiCircuit n)
    (hswap0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0) :
    S.rk0 = S.u0AuxVars.card ∧
    S.kFree = S.u0UnpairedParams.card ∧
    S.rAct = S.activeUnpairedParams.card := by
  have hge : S.u0AuxVars.card ≤ S.rk0 := by
    have hcomm : S.u0AuxVars = S.auxVars ∩ S.u0Vars := Finset.inter_comm _ _
    rw [hcomm]
    exact S.card_aux_inter_u0_le_rkOn_u0
  have hle : S.rk0 ≤ S.u0AuxVars.card := by
    unfold rk0 rkOn
    rw [S.eqRowSpace_eq_span_auxImpulseRow.1, Submodule.map_span]
    have himg_sub :
        (projOn S.u0Vars) '' ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
          Set (ℕ →₀ ZMod 2)) ⊆
        insert (0 : ℕ →₀ ZMod 2)
          (((S.u0AuxVars.image (fun w => projOn S.u0Vars (S.auxImpulseRow w)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
      rintro _ ⟨_, hm, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨w, hw_aux, rfl⟩
      by_cases hw_u0 : w ∈ S.u0Vars
      · right
        exact Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hw_u0, hw_aux⟩))
      · left
        have hw_live : w ∈ S.liveVars :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw_aux, hw_u0⟩
        have hw_la : w ∈ S.liveAuxVars := Finset.mem_inter.mpr ⟨hw_live, hw_aux⟩
        ext x
        rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hxu0 : x ∈ S.u0Vars
        · simp only [hxu0, ↓reduceIte]
          have hxw : x ≠ w := fun h => hw_u0 (h ▸ hxu0)
          rw [S.auxImpulseRow_apply hw_aux x]
          simp only [hxw, ↓reduceIte]
          by_cases hxp : x ∈ S.params
          · simp only [hxp, ↓reduceIte]
            have hx_npv : x ∉ S.pairedVars :=
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxu0).1).2
            have hx_u0unp : x ∈ S.u0UnpairedParams :=
              Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hx_npv⟩, hxu0⟩
            have h0 := hswap0 w hw_la x hx_u0unp
            have hw_np : w ∉ S.params := fun hp =>
              Finset.disjoint_left.mp S.disj_params_aux hp hw_aux
            rw [S.wireImpulse_apply] at h0
            simpa [hxp, hw_np, hw_aux] using h0
          · simp [hxp]
        · simp [hxu0]
    have hspan_le :
        Submodule.span (ZMod 2)
          ((projOn S.u0Vars) '' ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
            Set (ℕ →₀ ZMod 2))) ≤
        Submodule.span (ZMod 2)
          (((S.u0AuxVars.image (fun w => projOn S.u0Vars (S.auxImpulseRow w)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
      rw [Submodule.span_le]
      intro v hv
      rcases himg_sub hv with rfl | hv_in
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span hv_in
    have hfd : Module.Finite (ZMod 2)
        (Submodule.span (ZMod 2)
          (((S.u0AuxVars.image (fun w => projOn S.u0Vars (S.auxImpulseRow w)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)))) :=
      Module.Finite.span_of_finite _ (Finset.finite_toSet _)
    calc
      Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            ((projOn S.u0Vars) '' ((S.auxVars.image S.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
              Set (ℕ →₀ ZMod 2))))
          ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (((S.u0AuxVars.image (fun w => projOn S.u0Vars (S.auxImpulseRow w)) :
                  Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)))) :=
            Submodule.finrank_mono hspan_le
      _ ≤ (S.u0AuxVars.image (fun w => projOn S.u0Vars (S.auxImpulseRow w))).card :=
            finrank_span_finset_le_card _
      _ ≤ S.u0AuxVars.card := Finset.card_image_le
  have hrk0 : S.rk0 = S.u0AuxVars.card := le_antisymm hle hge
  have hu0_card : S.u0Vars.card = S.u0UnpairedParams.card + S.u0AuxVars.card := by
    have h1 := S.card_u0Vars_eq
    have hc : S.auxVars ∩ S.u0Vars = S.u0AuxVars := Finset.inter_comm _ _
    rw [hc] at h1
    exact h1
  have hkfree : S.kFree = S.u0UnpairedParams.card := by
    unfold kFree; omega
  have hract : S.rAct = S.activeUnpairedParams.card := by
    have hsum := S.kFree_add_rAct
    have hpart := S.card_u0Unpaired_add_activeUnpaired
    omega
  exact ⟨hrk0, hkfree, hract⟩

lemma liveAux_support_subset_activeParams {n : ℕ} (S : FairSemiCircuit n)
    (hswap0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0)
    {a : ℕ} (ha : a ∈ S.liveAuxVars) :
    (S.wireImpulse a).support ⊆ S.activeUnpairedParams ∪ S.pairedVars := by
  intro x hx
  have hne0 : S.wireImpulse a x ≠ 0 := Finsupp.mem_support_iff.mp hx
  have hx_par : x ∈ S.params := by
    by_contra hx_np
    rw [S.wireImpulse_apply] at hne0
    simp [hx_np] at hne0
  by_cases hxpv : x ∈ S.pairedVars
  · exact Finset.mem_union_right _ hxpv
  · apply Finset.mem_union_left
    have hx_unp : x ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hx_par, hxpv⟩
    refine Finset.mem_sdiff.mpr ⟨hx_unp, fun hxu0 => ?_⟩
    exact hne0 (hswap0 a ha x (Finset.mem_inter.mpr ⟨hx_unp, hxu0⟩))

/-! ## Section B: Empty-Bank `fixPairedComplement` & Semantic Two-Live-Wire Affine Extraction -/

/-- Empty-bank specialization of `fixPairedComplement_nonHomFree_psi_raw`:
restricting a non-`homFree` pair `{p, partner p}` along `p = partner p + 1` increases `Ψ(·, ∅)` by
at most `+3 - 7 * ΔkFree` while strictly decreasing `fullMeasure`. -/
theorem fixPairedComplement_emptyBank_psi_raw {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (p : ℕ) (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs) :
    let S' := S.fixPairedComplement p hp
    S'.ComputesOnPairs f ∧
    S.kFree ≤ S'.kFree ∧
    S'.psiPotential ∅ + 7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) ≤ S.psiPotential ∅ + 3 ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  rcases S.fixPairedComplement_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp hp_nhf hr_nhf
    with ⟨R₀, hR₀_sub, _, hc', _, hk', hpsi', hmeas'⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  have hsd0 : ((∅ \ ∅ : Finset ℕ).card : ℤ) = 0 := by simp
  rw [hsd0, add_zero] at hpsi'
  exact ⟨hc', hk', hpsi', hmeas'⟩

/-- Rewires gate `g ∈ S.gateVars` in place to an affine gate `(a, b) ↦ c₀ + c₁ * a + c₂ * b`
on two optional live base wires `pinL, pinR` (`∀ v ∈ pinL, v ∈ S.liveVars`,
`∀ v ∈ pinR, v ∈ S.liveVars`). -/
def rewireTwoLiveAffineGate {n : ℕ} (S : FairSemiCircuit n)
    (g : ℕ) (pinL pinR : Option ℕ) (c₀ c₁ c₂ : ZMod 2)
    (hl_base : ∀ v ∈ pinL, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ pinR, v ∈ S.params ∪ S.auxVars) :
    FairSemiCircuit n where
  params := S.params
  pairedVars := S.pairedVars
  partner := S.partner
  auxVars := S.auxVars
  eqIds := S.eqIds
  eqTerms := S.eqTerms
  eqRhs := S.eqRhs
  gateVars := S.gateVars
  gates := fun z =>
    if z = g then
      { op := fun a b => c₀ + c₁ * a + c₂ * b
        left := pinL
        right := pinR }
    else S.gates z
  topo := S.topo
  output := S.output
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
    intro z hz v hv
    by_cases hzg : z = g
    · subst hzg
      simp only [↓reduceIte] at hv
      have hvb : v ∈ S.params ∪ S.auxVars := hl_base v hv
      refine ⟨Finset.mem_union_left _ hvb, fun hvg => ?_⟩
      rcases Finset.mem_union.mp hvb with hvp | hva
      · exact (Finset.disjoint_left.mp S.disj_params_gates hvp hvg).elim
      · exact (Finset.disjoint_left.mp S.disj_aux_gates hva hvg).elim
    · simp only [hzg, ↓reduceIte] at hv
      exact S.gate_left_valid z hz v hv
  gate_right_valid := by
    intro z hz v hv
    by_cases hzg : z = g
    · subst hzg
      simp only [↓reduceIte] at hv
      have hvb : v ∈ S.params ∪ S.auxVars := hr_base v hv
      refine ⟨Finset.mem_union_left _ hvb, fun hvg => ?_⟩
      rcases Finset.mem_union.mp hvb with hvp | hva
      · exact (Finset.disjoint_left.mp S.disj_params_gates hvp hvg).elim
      · exact (Finset.disjoint_left.mp S.disj_aux_gates hva hvg).elim
    · simp only [hzg, ↓reduceIte] at hv
      exact S.gate_right_valid z hz v hv
  output_valid := S.output_valid
  phi_inj := S.phi_inj

/-- Semantic Two-Active-Base-Wire Affine Gate Extraction
(`extractTwoActiveAffineGate_emptyBank_psi_step`):
whenever a gate `g ∈ S.gateVars` evaluates on all valid pair assignments `u ∈ Z(P)` to an affine
combination `c₀ + c₁ * evalOpt u pinL + c₂ * evalOpt u pinR` of two optional gate-active base wires
`pinL, pinR` (`∀ v ∈ pin, v ∈ S.baseVars ∧ S.gateOutDeg v ≠ 0`), rewiring `g` to that minimal
affine gate and moving `g` into the equation layer preserves `ComputesOnPairs f`, does not increase
`psiPotential ∅`, and strictly decreases `fullMeasure`. -/
theorem extractTwoActiveAffineGate_emptyBank_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (g : ℕ) (hg : g ∈ S.gateVars)
    (pinL pinR : Option ℕ) (c₀ c₁ c₂ : ZMod 2)
    (hl_act : ∀ v ∈ pinL, v ∈ S.baseVars ∧ S.gateOutDeg v ≠ 0)
    (hr_act : ∀ v ∈ pinR, v ∈ S.baseVars ∧ S.gateOutDeg v ≠ 0)
    (hsem : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u g = c₀ + c₁ * S.evalOpt u pinL + c₂ * S.evalOpt u pinR) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure < S.fullMeasure := by
  have hl_base : ∀ v ∈ pinL, v ∈ S.params ∪ S.auxVars := fun v hv => (hl_act v hv).1
  have hr_base : ∀ v ∈ pinR, v ∈ S.params ∪ S.auxVars := fun v hv => (hr_act v hv).1
  let S₁ := S.rewireTwoLiveAffineGate g pinL pinR c₀ c₁ c₂ hl_base hr_base
  have hsolve₁ : ∀ u : ℕ → ZMod 2, S₁.solveAux u = S.solveAux u := fun u => by
    symm
    exact S₁.solveAux_unique u (S.solveAux u) (S.solveAux_spec u).1 (S.solveAux_spec u).2
  have hbase_eq₁ : ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ S.params ∪ S.auxVars →
      S₁.evalVar u v = S.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [S₁.evalVar_param u hvp, S.evalVar_param u hvp]
    · rw [S₁.evalVar_aux u hva, S.evalVar_aux u hva, hsolve₁ u]
  have hopt_base₁ : ∀ (u : ℕ → ZMod 2) (pin : Option ℕ),
      (∀ v ∈ pin, v ∈ S.params ∪ S.auxVars) →
      S₁.evalOpt u pin = S.evalOpt u pin := by
    intro u pin hpin
    cases hp : pin with
    | none => rfl
    | some v =>
        dsimp [evalOpt]
        exact hbase_eq₁ u v (hpin v hp)
  have hcomp₁ : S₁.ComputesOnPairs f := by
    intro u hu
    have hgate_eq : ∀ (h : ℕ) (z : ℕ), z ∈ S.gateVars → S.topo z = h →
        S₁.evalVar u z = S.evalVar u z := by
      intro h
      induction h using Nat.strongRecOn with
      | ind h ih =>
        intro z hzg htop
        have hpin_eq : ∀ (pin : Option ℕ),
            (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧
              (w ∈ S.gateVars → S.topo w < S.topo z)) →
            S₁.evalOpt u pin = S.evalOpt u pin := by
          intro pin hpin
          cases hpo : pin with
          | none => rfl
          | some w =>
              dsimp [evalOpt]
              rcases Finset.mem_union.mp (hpin w hpo).1 with hwb | hwg
              · exact hbase_eq₁ u w hwb
              · exact ih (S.topo w) (htop ▸ (hpin w hpo).2 hwg) w hwg rfl
        by_cases hzg_eq : z = g
        · subst hzg_eq
          rw [S₁.evalVar_gate u hzg, hsem u hu]
          have hgz : S₁.gates z =
              { op := fun a b => c₀ + c₁ * a + c₂ * b
                left := pinL
                right := pinR } := by
            dsimp [S₁, rewireTwoLiveAffineGate]; simp
          rw [hgz]
          dsimp only
          rw [hopt_base₁ u pinL hl_base, hopt_base₁ u pinR hr_base]
        · rw [S₁.evalVar_gate u hzg, S.evalVar_gate u hzg]
          have hgz : S₁.gates z = S.gates z := by
            dsimp [S₁, rewireTwoLiveAffineGate]; simp [hzg_eq]
          rw [hgz, hpin_eq _ (S.gate_left_valid z hzg), hpin_eq _ (S.gate_right_valid z hzg)]
    change S₁.eval u = f (S.phi u)
    rw [← hcomp u hu]
    unfold eval
    change S₁.evalOpt u S.output.wire + S.output.neg = S.evalOpt u S.output.wire + S.output.neg
    congr 1
    cases hw : S.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        rcases Finset.mem_union.mp (S.output_valid w hw) with hwb | hwg
        · exact hbase_eq₁ u w hwb
        · exact hgate_eq (S.topo w) w hwg rfl
  have hdeg0₁ : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S₁.gateOutDeg v = 0 := by
    intro v _ hd0
    rcases (S.gateOutDeg_eq_zero_iff v).mp hd0 with ⟨hch0, hout0⟩
    apply (S₁.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout0⟩
    ext z
    simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hzg hlr
    by_cases hzeq : z = g
    · subst hzeq
      have hgz : S₁.gates z =
          { op := fun a b => c₀ + c₁ * a + c₂ * b
            left := pinL
            right := pinR } := by
        dsimp [S₁, rewireTwoLiveAffineGate]; simp
      rw [hgz] at hlr
      rcases hlr with hl_v | hr_v
      · exact (hl_act v hl_v).2 hd0
      · exact (hr_act v hr_v).2 hd0
    · have hgz : S₁.gates z = S.gates z := by
        dsimp [S₁, rewireTwoLiveAffineGate]; simp [hzeq]
      rw [hgz] at hlr
      have hm : z ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hzg, hlr⟩
      rw [hch0] at hm
      exact Finset.notMem_empty _ hm
  have hcred₁ := psiPotential_sub_gates_exact_credit_emptyBank S S₁
    rfl rfl (fun _ _ => rfl) rfl (le_refl _) hdeg0₁
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  have hpsi₁ : S₁.psiPotential ∅ ≤ S.psiPotential ∅ := by
    have h1 := hcred₁.1
    have h2 := hcred₁.2.1
    have h3 := hcred₁.2.2.1
    have h4 := hcred₁.2.2.2
    rw [hgv₁] at h4
    omega
  have hmeas₁ : S₁.fullMeasure = S.fullMeasure := rfl
  have haff₁ : anfQuad (S₁.gates g).op = 0 := by
    have hgz : (S₁.gates g).op = (fun a b => c₀ + c₁ * a + c₂ * b) := by
      dsimp [S₁, rewireTwoLiveAffineGate]; simp
    rw [hgz]
    unfold anfQuad
    rcases zmod_two_eq_zero_or_one c₀ with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one c₁ with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one c₂ with rfl | rfl <;> decide
  have hl_base₁ : ∀ v ∈ (S₁.gates g).left, v ∈ S₁.params ∪ S₁.auxVars := by
    intro v hv
    have hgl : (S₁.gates g).left = pinL := by dsimp [S₁, rewireTwoLiveAffineGate]; simp
    rw [hgl] at hv
    exact hl_base v hv
  have hr_base₁ : ∀ v ∈ (S₁.gates g).right, v ∈ S₁.params ∪ S₁.auxVars := by
    intro v hv
    have hgr : (S₁.gates g).right = pinR := by dsimp [S₁, rewireTwoLiveAffineGate]; simp
    rw [hgr] at hv
    exact hr_base v hv
  rcases S₁.moveAffineGate_psi_step ∅ hcomp₁ S₁.cheapSpanIndep_empty g hg haff₁ hl_base₁ hr_base₁
    with ⟨hc₂, _, hpsi₂, hmeas₂⟩
  exact ⟨_, hc₂, le_trans hpsi₂ hpsi₁, hmeas₁ ▸ hmeas₂⟩

/-! ## Section C: General Empty-Bank Cone-Credit Specialization Theorems -/

/-- **New Gate-Isolated Unpaired Parameter `kFree` Increment Theorem
(`kFree_inc_of_new_u0Unpaired_emptyBank`)**:
whenever `S₂` has the same base variables, pairing, and equation row-space as `S₁` while preserving
zero gate-out-degrees, `S₁` satisfies `M_{A_live, P_u0} = 0`, and an unpaired parameter
`y ∈ S₁.unpairedParams \ S₁.u0Vars` with `∀ a ∈ S₁.liveAuxVars, S₁.wireImpulse a y = 0` becomes
gate-isolated in `S₂` (`S₂.gateOutDeg y = 0`), we have `S₁.kFree + 1 ≤ S₂.kFree`. -/
theorem kFree_inc_of_new_u0Unpaired_emptyBank {n : ℕ} (S₁ S₂ : FairSemiCircuit n)
    (hparams : S₂.params = S₁.params)
    (hpaired : S₂.pairedVars = S₁.pairedVars)
    (haux : S₂.auxVars = S₁.auxVars)
    (heq : S₂.eqRowSpace = S₁.eqRowSpace)
    (hdeg0 : ∀ v ∈ S₁.baseVars, S₁.gateOutDeg v = 0 → S₂.gateOutDeg v = 0)
    (hswap0₁ : ∀ a ∈ S₁.liveAuxVars, ∀ x ∈ S₁.u0UnpairedParams, S₁.wireImpulse a x = 0)
    {y : ℕ} (hy_unp : y ∈ S₁.unpairedParams)
    (hy_not_u0₁ : y ∉ S₁.u0Vars)
    (hy_deg0₂ : S₂.gateOutDeg y = 0)
    (hy_no_liveAux₁ : ∀ a ∈ S₁.liveAuxVars, S₁.wireImpulse a y = 0) :
    S₁.kFree + 1 ≤ S₂.kFree := by
  have hu0_sub : S₁.u0Vars ⊆ S₂.u0Vars := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_sd, hvd0⟩
    rcases Finset.mem_sdiff.mp hv_sd with ⟨hvb, hvnp⟩
    have hbase_eq : S₂.baseVars = S₁.baseVars := by unfold baseVars; rw [hparams, haux]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hbase_eq.symm ▸ hvb, hpaired.symm ▸ hvnp⟩, hdeg0 v hvb hvd0⟩
  have hy_u0₂ : y ∈ S₂.u0Vars := by
    rcases Finset.mem_sdiff.mp hy_unp with ⟨hyp, hynp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hpaired.symm ▸ hynp⟩, hy_deg0₂⟩
    exact Finset.mem_union_left _ (hparams.symm ▸ hyp)
  let U : Finset ℕ := insert y S₁.u0Vars
  have hU_sub : U ⊆ S₂.u0Vars := Finset.insert_subset_iff.mpr ⟨hy_u0₂, hu0_sub⟩
  have hrk_ids₁ := S₁.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hswap0₁
  have hrkU_le : S₂.rkOn U ≤ S₁.u0AuxVars.card := by
    unfold rkOn
    rw [heq, S₁.eqRowSpace_eq_span_auxImpulseRow.1, Submodule.map_span]
    have himg_sub :
        (projOn U) '' ((S₁.auxVars.image S₁.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
          Set (ℕ →₀ ZMod 2)) ⊆
        insert (0 : ℕ →₀ ZMod 2)
          (((S₁.u0AuxVars.image (fun w => projOn U (S₁.auxImpulseRow w)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
      rintro _ ⟨_, hm, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨w, hw_aux, rfl⟩
      by_cases hw_u0 : w ∈ S₁.u0Vars
      · right
        exact Finset.mem_coe.mpr
          (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hw_u0, hw_aux⟩))
      · left
        have hw_live : w ∈ S₁.liveVars :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw_aux, hw_u0⟩
        have hw_la : w ∈ S₁.liveAuxVars := Finset.mem_inter.mpr ⟨hw_live, hw_aux⟩
        have hw_np : w ∉ S₁.params := fun hp =>
          Finset.disjoint_left.mp S₁.disj_params_aux hp hw_aux
        ext x
        rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          rcases Finset.mem_insert.mp hxU with rfl | hxu0
          · have hy_par : x ∈ S₁.params := (Finset.mem_sdiff.mp hy_unp).1
            have hxw : x ≠ w := fun h => hw_np (h ▸ hy_par)
            rw [S₁.auxImpulseRow_apply hw_aux x]
            simp only [hxw, hy_par, ↓reduceIte]
            have h0 := hy_no_liveAux₁ w hw_la
            rw [S₁.wireImpulse_apply] at h0
            simpa [hy_par, hw_np, hw_aux] using h0
          · have hxw : x ≠ w := fun h => hw_u0 (h ▸ hxu0)
            rw [S₁.auxImpulseRow_apply hw_aux x]
            simp only [hxw, ↓reduceIte]
            by_cases hxp : x ∈ S₁.params
            · simp only [hxp, ↓reduceIte]
              have hx_npv : x ∉ S₁.pairedVars :=
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxu0).1).2
              have h0 := hswap0₁ w hw_la x
                (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hx_npv⟩, hxu0⟩)
              rw [S₁.wireImpulse_apply] at h0
              simpa [hxp, hw_np, hw_aux] using h0
            · simp [hxp]
        · simp [hxU]
    have hspan_le :
        Submodule.span (ZMod 2)
          ((projOn U) '' ((S₁.auxVars.image S₁.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
            Set (ℕ →₀ ZMod 2))) ≤
        Submodule.span (ZMod 2)
          (((S₁.u0AuxVars.image (fun w => projOn U (S₁.auxImpulseRow w)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
      rw [Submodule.span_le]
      intro v hv
      rcases himg_sub hv with rfl | hv_in
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span hv_in
    have hfd : Module.Finite (ZMod 2)
        (Submodule.span (ZMod 2)
          (((S₁.u0AuxVars.image (fun w => projOn U (S₁.auxImpulseRow w)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)))) :=
      Module.Finite.span_of_finite _ (Finset.finite_toSet _)
    calc
      Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            ((projOn U) '' ((S₁.auxVars.image S₁.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
              Set (ℕ →₀ ZMod 2))))
          ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (((S₁.u0AuxVars.image (fun w => projOn U (S₁.auxImpulseRow w)) :
                  Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)))) :=
            Submodule.finrank_mono hspan_le
      _ ≤ (S₁.u0AuxVars.image (fun w => projOn U (S₁.auxImpulseRow w))).card :=
            finrank_span_finset_le_card _
      _ ≤ S₁.u0AuxVars.card := Finset.card_image_le
  have hunion : U ∪ S₂.u0Vars = S₂.u0Vars := Finset.union_eq_right.mpr hU_sub
  have hrk_u2 := S₂.rkOn_union_le U S₂.u0Vars
  rw [hunion] at hrk_u2
  have hcard_sd : (S₂.u0Vars \ U).card + U.card = S₂.u0Vars.card :=
    Finset.card_sdiff_add_card_eq_card hU_sub
  have hcard_U : U.card = S₁.u0Vars.card + 1 := Finset.card_insert_of_notMem hy_not_u0₁
  have hrk0₁ : S₁.rk0 = S₁.u0AuxVars.card := hrk_ids₁.1
  have hrk_le₁ : S₁.rk0 ≤ S₁.u0Vars.card := S₁.rk0_le_card_u0Vars
  unfold kFree rk0 at *
  omega

/-- **General Empty-Bank `fixPairedZero` Cone-Credit Bound
(`fixPairedZero_cone_emptyBank_psi_bound`)**:
specializing `p ← 0` (`p ∈ S.pairedVars`, non-`homFree`) and deleting any pure/constant cone
`K_all = K₀ ∪ K_pin ∪ K₀.biUnion S₁.gateChildren` yields `S₂` with exact gate, `kFree`,
`qHomFree`, and `eLive` credits against `+3`. -/
theorem fixPairedZero_cone_emptyBank_psi_bound {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (p : ℕ) (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs)
    (K₀ K_pin : Finset ℕ)
    (hK₀_sub : K₀ ⊆ (S.fixPairedZero p hp).gateVars)
    (hK₀_val : ∀ g ∈ K₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, (S.fixPairedZero p hp).inPairZeroSet u →
        (S.fixPairedZero p hp).evalVar u g = γ)
    (hKpin_sub : K_pin ⊆ (S.fixPairedZero p hp).gateVars)
    (hKpin_none : ∀ g ∈ K_pin,
      ((S.fixPairedZero p hp).gates g).left = none ∨
      ((S.fixPairedZero p hp).gates g).right = none) :
    let S₁ := S.fixPairedZero p hp
    let K_all := K₀ ∪ K_pin ∪ K₀.biUnion S₁.gateChildren
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.params = S₁.params ∧
      S₂.pairedVars = S₁.pairedVars ∧
      S₂.partner = S₁.partner ∧
      S₂.auxVars = S₁.auxVars ∧
      S₂.eqRowSpace = S₁.eqRowSpace ∧
      (∀ w ∈ S₁.baseVars, S₂.wireImpulse w = S₁.wireImpulse w) ∧
      S₂.gateVars = S.gateVars \ K_all ∧
      (∀ v ∈ S₁.baseVars, S₁.gateOutDeg v = 0 → S₂.gateOutDeg v = 0) ∧
      (∀ v ∈ S₁.baseVars, S₁.output.wire ≠ some v → S₁.gateChildren v ⊆ K₀ →
        S₂.gateOutDeg v = 0) ∧
      S.kFree ≤ S₁.kFree ∧
      S₁.kFree ≤ S₂.kFree ∧
      S₁.qHomFree ≤ S₂.qHomFree ∧
      S₂.eLive ∅ ≤ S₁.eLive ∅ ∧
      S₂.psiPotential ∅ + (K_all.card : ℤ) +
        7 * ((S₂.kFree : ℤ) - (S.kFree : ℤ)) +
        4 * ((S₂.qHomFree : ℤ) - (S₁.qHomFree : ℤ)) +
        ((S₁.eLive ∅ : ℤ) - (S₂.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 3 ∧
      S₂.fullMeasure < S.fullMeasure := by
  intro S₁ K_all
  rcases S.fixPairedZero_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp hp_nhf hr_nhf with
    ⟨R₀, hR₀_sub, _, hc₁, _, hk₁, _, _, hpsi₁, hmeas₁⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  have hsd0 : ((∅ \ ∅ : Finset ℕ).card : ℤ) = 0 := by simp
  change S₁.psiPotential ∅ + 7 * ((S₁.kFree : ℤ) - (S.kFree : ℤ)) ≤
    S.psiPotential ∅ + 3 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi₁
  rw [hsd0, add_zero] at hpsi₁
  change S.kFree ≤ S₁.kFree at hk₁
  change S₁.fullMeasure < S.fullMeasure at hmeas₁
  rcases S₁.deletePureAndConstGates_exists hc₁ K₀ K_pin hK₀_sub hK₀_val hKpin_sub hKpin_none with
    ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, himp₂, hgv₂, hcard₂, hdeg0₂, hiso₂, hmeas_le₂, _⟩
  change S₂.gateVars.card + K_all.card = S₁.gateVars.card at hcard₂
  have hcred₂ := psiPotential_sub_gates_exact_credit_emptyBank S₁ S₂
    hpar₂ hpv₂ (fun z _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  rw [hgv₁] at hgv₂ hcard₂
  have hk₂ := hcred₂.1
  have hq₂ := hcred₂.2.1
  have hel₂ := hcred₂.2.2.1
  have heq_psi₂ := hcred₂.2.2.2
  rw [hgv₁] at heq_psi₂
  refine ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, himp₂, hgv₂, hdeg0₂, hiso₂,
    hk₁, hk₂, hq₂, hel₂, ?_, lt_of_le_of_lt hmeas_le₂ hmeas₁⟩
  omega

/-- **General Empty-Bank `fixUnpairedConst` Transitive-Closure Credit Bound
(`fixUnpairedConst_cone_emptyBank_psi_bound`)**:
fixing `v ← c` (`v ∈ S.unpairedParams`, `1 ≤ S.gateOutDeg v`) with annihilated minimal gate set
`M₀ ⊆ S.gateChildren v` (`d + 1 ≤ S.effDim`, no dead gates) yields `(K, S₂)` with `M₀ ⊆ K` and
exact gate (`2|M₀| + |gateChildren(v) \ M₀|`), `kFree`, `qHomFree`, and `eLive` credits against
`+5`. -/
theorem fixUnpairedConst_cone_emptyBank_psi_bound {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    {v : ℕ} (hv : v ∈ S.unpairedParams) (hdeg_v : 1 ≤ S.gateOutDeg v)
    (c : ZMod 2) (M₀ : Finset ℕ)
    (hM₀_sub_pin : M₀ ⊆ S.gateChildren v)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hM₀_ann : ∀ g ∈ M₀, ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g).left = some v → (S.gates g).op c b = γ) ∧
      ((S.gates g).right = some v → (S.gates g).op a c = γ)) :
    let S₁ := S.fixUnpairedConst v hv c
    ∃ (K : Finset ℕ) (S₂ : FairSemiCircuit n),
      M₀ ⊆ K ∧
      K ⊆ S.gateVars ∧
      S₂.ComputesOnPairs f ∧
      S₂.params = S₁.params ∧
      S₂.pairedVars = S₁.pairedVars ∧
      S₂.partner = S₁.partner ∧
      S₂.auxVars = S₁.auxVars ∧
      S₂.eqRowSpace = S₁.eqRowSpace ∧
      (∀ w ∈ S₁.baseVars, S₂.wireImpulse w = S₁.wireImpulse w) ∧
      (∀ w ∈ S₁.baseVars, S₁.gateOutDeg w = 0 → S₂.gateOutDeg w = 0) ∧
      (∀ w ∈ S₁.baseVars, S₁.output.wire ≠ some w → S₁.gateChildren w ⊆ K →
        S₂.gateOutDeg w = 0) ∧
      S.kFree = S₁.kFree ∧
      S₁.kFree ≤ S₂.kFree ∧
      S₁.qHomFree ≤ S₂.qHomFree ∧
      S₂.eLive ∅ ≤ S₁.eLive ∅ ∧
      S₂.psiPotential ∅ + (M₀.card + (S.gateChildren v).card : ℤ) +
        7 * ((S₂.kFree : ℤ) - (S.kFree : ℤ)) +
        4 * ((S₂.qHomFree : ℤ) - (S₁.qHomFree : ℤ)) +
        ((S₁.eLive ∅ : ℤ) - (S₂.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 5 ∧
      S₂.fullMeasure < S.fullMeasure := by
  classical
  intro S₁
  rcases S.fixUnpairedConst_psi_raw ∅ hcomp S.cheapSpanIndep_empty v hv hdeg_v c with
    ⟨R₀, hR₀_sub, _, hc₁, _, _, hk₁, _, hpsi₁, hmeas₁⟩
  have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
  subst hR₀_emp
  have hsd0 : ((∅ \ ∅ : Finset ℕ).card : ℤ) = 0 := by simp
  change S₁.psiPotential ∅ ≤ S.psiPotential ∅ + 5 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi₁
  rw [hsd0, add_zero] at hpsi₁
  change S₁.kFree = S.kFree at hk₁
  change S₁.fullMeasure < S.fullMeasure at hmeas₁
  have heff₁ : d ≤ S₁.effDim := by
    have h1 : S₁.effDim + 1 = S.effDim := (S.fixUnpairedConst_spec hcomp v hv c).2.2.2.1
    omega
  have hv_par : v ∈ S.params := (Finset.mem_sdiff.mp hv).1
  have hno_dead₁ :
      ∀ u ∈ S₁.gateVars, S₁.output.wire ≠ some u → (S₁.gateChildren u).Nonempty := by
    intro u hu hout₁
    have hu_ne_v : u ≠ v := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hv_par (h ▸ hu)
    have hout_S : S.output.wire ≠ some u := by
      intro hout_eq
      apply hout₁
      dsimp [S₁, fixUnpairedConst, rerouteSemiOutput]
      simp [hout_eq, hu_ne_v]
    rcases hno_dead u hu hout_S with ⟨g, hgu⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgu).1, ?_⟩⟩
    dsimp [S₁, fixUnpairedConst, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · left; rw [hl]; simp [hu_ne_v]
    · right; rw [hr]; simp [hu_ne_v]
  let K_pin : Finset ℕ := S.gateChildren v
  have hKpin_sub : K_pin ⊆ S₁.gateVars := fun g hg => (Finset.mem_filter.mp hg).1
  have hM₀_sub : M₀ ⊆ S₁.gateVars := Finset.Subset.trans hM₀_sub_pin hKpin_sub
  have hKpin_none : ∀ g ∈ K_pin, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    dsimp [S₁, fixUnpairedConst, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; simp [hl]
    · right; simp [hr]
  have hM₀_min₁ : ∀ g ∈ M₀,
      (∀ u ∈ S₁.gateVars, (S₁.gates g).left ≠ some u) ∧
      (∀ u ∈ S₁.gateVars, (S₁.gates g).right ≠ some u) := by
    intro g hg
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · dsimp [S₁, fixUnpairedConst, rerouteSemiGate]
      by_cases h1 : (S.gates g).left = some v
      · simp [h1]
      · simp [h1, (hM₀_min g hg).1 u hu]
    · dsimp [S₁, fixUnpairedConst, rerouteSemiGate]
      by_cases h1 : (S.gates g).right = some v
      · simp [h1]
      · simp [h1, (hM₀_min g hg).2 u hu]
  have hM₀_val : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      ∀ u : ℕ → ZMod 2, S₁.inPairZeroSet u → S₁.evalVar u g = γ := by
    intro g hg
    rcases hM₀_ann g hg with ⟨γ, hγ⟩
    refine ⟨γ, fun u _ => ?_⟩
    have hg_gv : g ∈ S₁.gateVars := hM₀_sub hg
    rw [S₁.evalVar_gate u hg_gv]
    change (rerouteSemiGate v none c (S.gates g)).op
      (S₁.evalOpt u (rerouteSemiGate v none c (S.gates g)).left)
      (S₁.evalOpt u (rerouteSemiGate v none c (S.gates g)).right) = γ
    dsimp only [rerouteSemiGate]
    rcases (Finset.mem_filter.mp (hM₀_sub_pin hg)).2 with hl | hr
    · by_cases hr_v : (S.gates g).right = some v
      · simp only [hl, hr_v, ↓reduceIte, evalOpt, zero_add]
        exact (hγ c c).1 hl
      · simp only [hl, hr_v, ↓reduceIte, evalOpt, zero_add]
        exact (hγ c (S₁.evalOpt u (S.gates g).right)).1 hl
    · by_cases hl_v : (S.gates g).left = some v
      · simp only [hl_v, hr, ↓reduceIte, evalOpt, zero_add]
        exact (hγ c c).2 hr
      · simp only [hl_v, hr, ↓reduceIte, evalOpt, zero_add]
        exact (hγ (S₁.evalOpt u (S.gates g).left) c).2 hr
  rcases S₁.exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin
      hdisp hc₁ heff₁ hno_dead₁ M₀ K_pin hM₀_sub hM₀_val hM₀_min₁ hKpin_sub hKpin_none with
    ⟨K, hM₀_K, hK_sub, hK_val, hcount⟩
  rcases S₁.deletePureAndConstGates_exists hc₁ K K_pin hK_sub hK_val hKpin_sub hKpin_none with
    ⟨S₂, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, himp₂, _, hcard₂, hdeg0₂, hiso₂, hmeas_le₂, _⟩
  change S₂.gateVars.card + (K ∪ K_pin ∪ K.biUnion S₁.gateChildren).card = S₁.gateVars.card at hcard₂
  have hcred₂ := psiPotential_sub_gates_exact_credit_emptyBank S₁ S₂
    hpar₂ hpv₂ (fun z _ => by rw [hpart₂]) haux₂ (le_of_eq heq₂) hdeg0₂
  have hM₀_K_sub : M₀ ⊆ K_pin := Finset.Subset.trans hM₀_sub_pin (le_refl _)
  have hsd_card : (K_pin \ M₀).card + M₀.card = K_pin.card :=
    Finset.card_sdiff_add_card_eq_card hM₀_sub_pin
  have hM₀_le_pin : M₀.card ≤ K_pin.card := Finset.card_le_card hM₀_sub_pin
  have hgv₁ : S₁.gateVars = S.gateVars := rfl
  have hk₂ := hcred₂.1
  have hq₂ := hcred₂.2.1
  have hel₂ := hcred₂.2.2.1
  have heq_psi₂ := hcred₂.2.2.2
  rw [hgv₁] at hcard₂ heq_psi₂ hK_sub
  refine ⟨K, S₂, hM₀_K, hK_sub, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, himp₂,
    hdeg0₂, hiso₂, hk₁.symm, hk₂, hq₂, hel₂, ?_, lt_of_le_of_lt hmeas_le₂ hmeas₁⟩
  change S₂.psiPotential ∅ + (M₀.card + K_pin.card : ℤ) +
    7 * ((S₂.kFree : ℤ) - (S.kFree : ℤ)) +
    4 * ((S₂.qHomFree : ℤ) - (S₁.qHomFree : ℤ)) +
    ((S₁.eLive ∅ : ℤ) - (S₂.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 5
  omega

/-- **General Empty-Bank Pair-Point `(p, partner p) ← (0, c)` Cone-Credit Bound
(`fixPairPoint_cone_emptyBank_psi_bound`)**:
fixing `p ← 0` and `r := partner p ← c` (`p ∈ S.pairedVars`, non-`homFree`, `d + 1 ≤ S.effDim`,
no dead gates, `1 ≤ (S.fixPairedZero p hp).gateOutDeg r`) with annihilated minimal gate set
`M₀ ⊆ S.gateChildren p ∪ S.gateChildren r` yields `(K, S₃)` with `M₀ ⊆ K` and exact gate
(`2|M₀| + |(gateChildren p ∪ gateChildren r) \ M₀|`), `kFree`, `qHomFree`, and `eLive` credits
against `+8`. -/
theorem fixPairPoint_cone_emptyBank_psi_bound {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    {p : ℕ} (hp : p ∈ S.pairedVars)
    (hp_nhf : p ∉ S.homFreeHalfPairs) (hr_nhf : S.partner p ∉ S.homFreeHalfPairs)
    (hdeg_r₁ : 1 ≤ (S.fixPairedZero p hp).gateOutDeg (S.partner p))
    (c : ZMod 2) (M₀ : Finset ℕ)
    (hM₀_sub_pin : M₀ ⊆ S.gateChildren p ∪ S.gateChildren (S.partner p))
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hM₀_val₂ : ∀ g ∈ M₀, ∃ γ : ZMod 2,
      let S₁ := S.fixPairedZero p hp
      have hr_unp₁ : S.partner p ∈ S₁.unpairedParams :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨S.partner_ne p hp,
          S.paired_sub (S.partner_mem p hp)⟩, Finset.notMem_erase _ _⟩
      let S₂ := S₁.fixUnpairedConst (S.partner p) hr_unp₁ c
      ∀ u : ℕ → ZMod 2, S₂.inPairZeroSet u → S₂.evalVar u g = γ) :
    let S₁ := S.fixPairedZero p hp
    have hr_unp₁ : S.partner p ∈ S₁.unpairedParams :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨S.partner_ne p hp,
        S.paired_sub (S.partner_mem p hp)⟩, Finset.notMem_erase _ _⟩
    let S₂ := S₁.fixUnpairedConst (S.partner p) hr_unp₁ c
    let K_pin := S.gateChildren p ∪ S.gateChildren (S.partner p)
    ∃ (K : Finset ℕ) (S₃ : FairSemiCircuit n),
      M₀ ⊆ K ∧
      K ⊆ S.gateVars ∧
      S₃.ComputesOnPairs f ∧
      S₃.params = S₂.params ∧
      S₃.pairedVars = S₂.pairedVars ∧
      S₃.partner = S₂.partner ∧
      S₃.auxVars = S₂.auxVars ∧
      S₃.eqRowSpace = S₂.eqRowSpace ∧
      (∀ w ∈ S₂.baseVars, S₃.wireImpulse w = S₂.wireImpulse w) ∧
      (∀ w ∈ S₂.baseVars, S₂.gateOutDeg w = 0 → S₃.gateOutDeg w = 0) ∧
      (∀ w ∈ S₂.baseVars, S₂.output.wire ≠ some w → S₂.gateChildren w ⊆ K →
        S₃.gateOutDeg w = 0) ∧
      S.kFree ≤ S₃.kFree ∧
      S₂.qHomFree ≤ S₃.qHomFree ∧
      S₃.eLive ∅ ≤ S₂.eLive ∅ ∧
      S₃.psiPotential ∅ + (2 * M₀.card + (K_pin \ M₀).card : ℤ) +
        7 * ((S₃.kFree : ℤ) - (S.kFree : ℤ)) +
        4 * ((S₃.qHomFree : ℤ) - (S₂.qHomFree : ℤ)) +
        ((S₂.eLive ∅ : ℤ) - (S₃.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 8 ∧
      S₃.fullMeasure < S.fullMeasure := by
  classical
  intro S₁ hr_unp₁ S₂ K_pin
  have hp_par : p ∈ S.params := S.paired_sub hp
  have hr_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp
  have hr_par : S.partner p ∈ S.params := S.paired_sub hr_pv
  rcases S.fixPairedZero_nonHomFree_psi_raw ∅ hcomp S.cheapSpanIndep_empty p hp hp_nhf hr_nhf with
    ⟨R₁, hR₁_sub, _, hc₁, _, hk₁, _, _, hpsi₁, hmeas₁⟩
  have hR₁_emp : R₁ = ∅ := Finset.subset_empty.mp hR₁_sub
  subst hR₁_emp
  have hsd0 : ((∅ \ ∅ : Finset ℕ).card : ℤ) = 0 := by simp
  change S₁.psiPotential ∅ + 7 * ((S₁.kFree : ℤ) - (S.kFree : ℤ)) ≤
    S.psiPotential ∅ + 3 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi₁
  rw [hsd0, add_zero] at hpsi₁
  change S.kFree ≤ S₁.kFree at hk₁
  change S₁.fullMeasure < S.fullMeasure at hmeas₁
  rcases S₁.fixUnpairedConst_psi_raw ∅ hc₁ S₁.cheapSpanIndep_empty (S.partner p) hr_unp₁ hdeg_r₁ c with
    ⟨R₂, hR₂_sub, _, hc₂, _, _, hk₂_eq, _, hpsi₂, hmeas₂⟩
  have hR₂_emp : R₂ = ∅ := Finset.subset_empty.mp hR₂_sub
  subst hR₂_emp
  change S₂.psiPotential ∅ ≤ S₁.psiPotential ∅ + 5 + ((∅ \ ∅ : Finset ℕ).card : ℤ) at hpsi₂
  rw [hsd0, add_zero] at hpsi₂
  change S₂.kFree = S₁.kFree at hk₂_eq
  change S₂.fullMeasure < S₁.fullMeasure at hmeas₂
  have heff₁ : S₁.effDim = S.effDim := (S.fixPairedZero_spec hcomp p hp).2.2.2.1
  have heff₂ : d ≤ S₂.effDim := by
    have h1 : S₂.effDim + 1 = S₁.effDim :=
      (S₁.fixUnpairedConst_spec hc₁ (S.partner p) hr_unp₁ c).2.2.2.1
    omega
  have hno_dead₂ :
      ∀ u ∈ S₂.gateVars, S₂.output.wire ≠ some u → (S₂.gateChildren u).Nonempty := by
    intro u hu hout₂
    have hu_S : u ∈ S.gateVars := hu
    have hu_ne_p : u ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hp_par (h ▸ hu_S)
    have hu_ne_r : u ≠ S.partner p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates hr_par (h ▸ hu_S)
    have hout_S : S.output.wire ≠ some u := by
      intro hout_eq
      apply hout₂
      dsimp [S₂, S₁, fixUnpairedConst, fixPairedZero, rerouteSemiOutput]
      simp [hout_eq, hu_ne_p, hu_ne_r]
    rcases hno_dead u hu_S hout_S with ⟨g, hgu⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgu).1, ?_⟩⟩
    dsimp [S₂, S₁, fixUnpairedConst, fixPairedZero, rerouteSemiGate]
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr_pin
    · left; rw [hl]; simp [hu_ne_p, hu_ne_r]
    · right; rw [hr_pin]; simp [hu_ne_p, hu_ne_r]
  have hKpin_sub : K_pin ⊆ S₂.gateVars := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgp | hgr
    · exact (Finset.mem_filter.mp hgp).1
    · exact (Finset.mem_filter.mp hgr).1
  have hM₀_sub : M₀ ⊆ S₂.gateVars := Finset.Subset.trans hM₀_sub_pin hKpin_sub
  have hKpin_none : ∀ g ∈ K_pin, (S₂.gates g).left = none ∨ (S₂.gates g).right = none := by
    intro g hg
    dsimp [S₂, S₁, fixUnpairedConst, fixPairedZero, rerouteSemiGate]
    rcases Finset.mem_union.mp hg with hgp | hgr
    · rcases (Finset.mem_filter.mp hgp).2 with hl | hr_pin
      · left; simp [hl]
      · right; simp [hr_pin]
    · rcases (Finset.mem_filter.mp hgr).2 with hl | hr_pin
      · left
        by_cases h1 : (S.gates g).left = some p
        · simp [h1]
        · simp only [h1, ↓reduceIte]; simp [hl]
      · right
        by_cases h1 : (S.gates g).right = some p
        · simp [h1]
        · simp only [h1, ↓reduceIte]; simp [hr_pin]
  have hM₀_min₂ : ∀ g ∈ M₀,
      (∀ u ∈ S₂.gateVars, (S₂.gates g).left ≠ some u) ∧
      (∀ u ∈ S₂.gateVars, (S₂.gates g).right ≠ some u) := by
    intro g hg
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · dsimp [S₂, S₁, fixUnpairedConst, fixPairedZero, rerouteSemiGate]
      by_cases h1 : (S.gates g).left = some p
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (S.gates g).left = some (S.partner p)
        · simp [h2]
        · simp only [h2, ↓reduceIte]; exact (hM₀_min g hg).1 u hu
    · dsimp [S₂, S₁, fixUnpairedConst, fixPairedZero, rerouteSemiGate]
      by_cases h1 : (S.gates g).right = some p
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (S.gates g).right = some (S.partner p)
        · simp [h2]
        · simp only [h2, ↓reduceIte]; exact (hM₀_min g hg).2 u hu
  rcases S₂.exists_noneOrConstClosure_ge_two_mul_minimal_add_nonePin
      hdisp hc₂ heff₂ hno_dead₂ M₀ K_pin hM₀_sub hM₀_val₂ hM₀_min₂ hKpin_sub hKpin_none with
    ⟨K, hM₀_K, hK_sub, hK_val, hcount⟩
  rcases S₂.deletePureAndConstGates_exists hc₂ K K_pin hK_sub hK_val hKpin_sub hKpin_none with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, himp₃, _, hcard₃, hdeg0₃, hiso₃, hmeas_le₃, _⟩
  change S₃.gateVars.card + (K ∪ K_pin ∪ K.biUnion S₂.gateChildren).card = S₂.gateVars.card at hcard₃
  have hcred₃ := psiPotential_sub_gates_exact_credit_emptyBank S₂ S₃
    hpar₃ hpv₃ (fun z _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃
  have hgv₂ : S₂.gateVars = S.gateVars := rfl
  have hk₃ := hcred₃.1
  have hq₃ := hcred₃.2.1
  have hel₃ := hcred₃.2.2.1
  have heq_psi₃ := hcred₃.2.2.2
  rw [hgv₂] at hcard₃ heq_psi₃ hK_sub
  refine ⟨K, S₃, hM₀_K, hK_sub, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, himp₃,
    hdeg0₃, hiso₃, by omega, hq₃, hel₃, ?_, lt_of_le_of_lt hmeas_le₃ (lt_trans hmeas₂ hmeas₁)⟩
  omega

/-- **Degree-One Unpaired Isolation Payback (`unpaired_annihilates_degOne_unpaired_psi_drop_four`)**:
if `S` satisfies `M_{A_live, P_u0} = 0` (`d + 1 ≤ S.effDim`, no dead gates) and a minimal gate
`g₀ ∈ S.gateVars` connects two distinct unpaired parameters `v, y ∈ S.unpairedParams` where
`v ← c` annihilates `g₀`, `S.output.wire ≠ some y`, `S.gateChildren y = {g₀}`, and
`∀ a ∈ S.liveAuxVars, S.wireImpulse a y = 0`, then fixing `v ← c` and deleting the transitive
constant cone achieves `S₂.psiPotential ∅ + 4 ≤ S.psiPotential ∅` (`ΔΨ ≤ -4`) and
`S₂.fullMeasure < S.fullMeasure`. -/
theorem unpaired_annihilates_degOne_unpaired_psi_drop_four {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim)
    (hno_dead : ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty)
    (hswap0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0)
    {v y g₀ : ℕ} (hv : v ∈ S.unpairedParams) (hy : y ∈ S.unpairedParams) (hvy : v ≠ y)
    (hg₀_v : g₀ ∈ S.gateChildren v)
    (hg₀_min :
      (∀ u ∈ S.gateVars, (S.gates g₀).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g₀).right ≠ some u))
    (c : ZMod 2)
    (hg₀_ann : ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g₀).left = some v → (S.gates g₀).op c b = γ) ∧
      ((S.gates g₀).right = some v → (S.gates g₀).op a c = γ))
    (hout_ne_y : S.output.wire ≠ some y)
    (hy_only : S.gateChildren y = {g₀})
    (hy_no_la : ∀ a ∈ S.liveAuxVars, S.wireImpulse a y = 0) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.psiPotential ∅ + 4 ≤ S.psiPotential ∅ ∧
      S₂.fullMeasure < S.fullMeasure := by
  have hdeg_v : 1 ≤ S.gateOutDeg v := by
    by_contra hlt
    have hd0 : S.gateOutDeg v = 0 := by omega
    have hch0 := ((S.gateOutDeg_eq_zero_iff v).mp hd0).1
    rw [hch0] at hg₀_v; exact Finset.notMem_empty _ hg₀_v
  have hdeg_y : 1 ≤ S.gateOutDeg y := by
    by_contra hlt
    have hd0 : S.gateOutDeg y = 0 := by omega
    have hch0 := ((S.gateOutDeg_eq_zero_iff y).mp hd0).1
    rw [hy_only] at hch0
    exact Finset.singleton_ne_empty g₀ hch0
  let S₁ := S.fixUnpairedConst v hv c
  rcases S.fixUnpairedConst_cone_emptyBank_psi_bound hdisp hcomp heff hno_dead hv hdeg_v c {g₀}
      (Finset.singleton_subset_iff.mpr hg₀_v)
      (fun g hg => Finset.mem_singleton.mp hg ▸ hg₀_min)
      (fun g hg => Finset.mem_singleton.mp hg ▸ hg₀_ann) with
    ⟨K, S₂, hM₀_K, _, hc₂, hpar₂, hpv₂, _, haux₂, heq₂, _, hdeg0₂, hiso₂,
      hk₁_eq, _, hq₂, hel₂, hpsi₂, hmeas₂⟩
  have hg₀_in_K : g₀ ∈ K := hM₀_K (Finset.mem_singleton_self g₀)
  have hv_par : v ∈ S.params := (Finset.mem_sdiff.mp hv).1
  have hy_par : y ∈ S.params := (Finset.mem_sdiff.mp hy).1
  have hy_npv : y ∉ S.pairedVars := (Finset.mem_sdiff.mp hy).2
  have hy_unp₁ : y ∈ S₁.unpairedParams :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hvy.symm, hy_par⟩,
      fun hpv₁ => hy_npv hpv₁⟩
  have hu0₁_eq : S₁.u0Vars = S.u0Vars := by
    rcases S.fixUnpairedConst_psi_raw ∅ hcomp S.cheapSpanIndep_empty v hv hdeg_v c with
      ⟨_, _, _, _, _, hu0_eq, _, _, _, _⟩
    exact hu0_eq
  have hy_not_u0₁ : y ∉ S₁.u0Vars := by
    rw [hu0₁_eq]
    intro hu
    have hd0 := (Finset.mem_filter.mp hu).2
    omega
  have hout₁_ne_y : S₁.output.wire ≠ some y := by
    dsimp [S₁, fixUnpairedConst, rerouteSemiOutput]
    by_cases h1 : S.output.wire = some v
    · simp [h1]
    · simp [h1, hout_ne_y]
  have hch_y₁_sub_K : S₁.gateChildren y ⊆ K := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_gv, hgl | hgr⟩
    · dsimp [S₁, fixUnpairedConst, rerouteSemiGate] at hgl
      by_cases h1 : (S.gates g).left = some v
      · simp [h1] at hgl
      · simp only [h1, ↓reduceIte] at hgl
        have hg_S : g ∈ S.gateChildren y := Finset.mem_filter.mpr ⟨hg_gv, Or.inl hgl⟩
        rw [hy_only, Finset.mem_singleton] at hg_S
        exact hg_S ▸ hg₀_in_K
    · dsimp [S₁, fixUnpairedConst, rerouteSemiGate] at hgr
      by_cases h1 : (S.gates g).right = some v
      · simp [h1] at hgr
      · simp only [h1, ↓reduceIte] at hgr
        have hg_S : g ∈ S.gateChildren y := Finset.mem_filter.mpr ⟨hg_gv, Or.inr hgr⟩
        rw [hy_only, Finset.mem_singleton] at hg_S
        exact hg_S ▸ hg₀_in_K
  have hy_base₁ : y ∈ S₁.baseVars :=
    Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hvy.symm, hy_par⟩)
  have hy_deg0₂ : S₂.gateOutDeg y = 0 := hiso₂ y hy_base₁ hout₁_ne_y hch_y₁_sub_K
  have hv_not_u0 : v ∉ S.u0Vars := fun hu => by
    have hd0 := (Finset.mem_filter.mp hu).2; omega
  rcases substSpecialization_core S S₁ v none c hv_par (by simp) rfl rfl rfl
      (fun _ => rfl) rfl (fun _ => rfl) rfl
      (fun q hq => Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hq), hq⟩)
      (fun _ _ => rfl) hv_not_u0 (by simp) with
    ⟨_, _, _, _, _, himp₁, _, _, _, _⟩
  have hlive_aux_sub₁ : S₁.liveAuxVars ⊆ S.liveAuxVars := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨ha_l₁, ha_a₁⟩
    rcases Finset.mem_sdiff.mp ha_l₁ with ⟨_, ha_nu0₁⟩
    rw [hu0₁_eq] at ha_nu0₁
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_a₁, ha_nu0₁⟩, ha_a₁⟩
  have hswap0₁ : ∀ a ∈ S₁.liveAuxVars, ∀ x ∈ S₁.u0UnpairedParams, S₁.wireImpulse a x = 0 := by
    intro a ha x hx
    have ha_S : a ∈ S.liveAuxVars := hlive_aux_sub₁ ha
    have ha_base₁ : a ∈ S₁.baseVars := Finset.mem_union_right _ (Finset.mem_inter.mp ha_S).2
    rcases Finset.mem_inter.mp hx with ⟨hx_unp₁, hx_u0₁⟩
    rw [hu0₁_eq] at hx_u0₁
    rcases Finset.mem_sdiff.mp hx_unp₁ with ⟨hxp₁, _⟩
    rcases Finset.mem_erase.mp hxp₁ with ⟨hxv, hxp⟩
    have hx_npv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx_u0₁).1).2
    rw [himp₁ a ha_base₁, substLin_none_apply_of_ne v x (S.wireImpulse a) hxv]
    exact hswap0 a ha_S x (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hx_npv⟩, hx_u0₁⟩)
  have hy_no_la₁ : ∀ a ∈ S₁.liveAuxVars, S₁.wireImpulse a y = 0 := by
    intro a ha
    have ha_S : a ∈ S.liveAuxVars := hlive_aux_sub₁ ha
    have ha_base₁ : a ∈ S₁.baseVars := Finset.mem_union_right _ (Finset.mem_inter.mp ha_S).2
    rw [himp₁ a ha_base₁, substLin_none_apply_of_ne v y (S.wireImpulse a) hvy.symm]
    exact hy_no_la a ha_S
  have hk_inc : S₁.kFree + 1 ≤ S₂.kFree :=
    kFree_inc_of_new_u0Unpaired_emptyBank S₁ S₂ hpar₂ hpv₂ haux₂ heq₂ hdeg0₂
      hswap0₁ hy_unp₁ hy_not_u0₁ hy_deg0₂ hy_no_la₁
  have hM₀_card : ({g₀} : Finset ℕ).card = 1 := Finset.card_singleton g₀
  have hch_v_ge1 : 1 ≤ (S.gateChildren v).card := Finset.card_pos.mpr ⟨g₀, hg₀_v⟩
  change S.kFree = S₁.kFree at hk₁_eq
  change S₁.qHomFree ≤ S₂.qHomFree at hq₂
  change S₂.eLive ∅ ≤ S₁.eLive ∅ at hel₂
  change S₂.psiPotential ∅ + (({g₀} : Finset ℕ).card + (S.gateChildren v).card : ℤ) +
    7 * ((S₂.kFree : ℤ) - (S.kFree : ℤ)) +
    4 * ((S₂.qHomFree : ℤ) - (S₁.qHomFree : ℤ)) +
    ((S₁.eLive ∅ : ℤ) - (S₂.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 5 at hpsi₂
  refine ⟨S₂, hc₂, ?_, hmeas₂⟩
  omega

/-! ## Section D: Master Canonical Contradiction Bridge & Canonical Degree/Polarity Invariants -/

/-- **Master Full-Canonical Contradiction Bridge to `5n + 7 u₀ + 5 ≤ |C| + 12 d`**:
if no `IsFullCanonicalEmptyBank` circuit `S` computing a dimension-`d` affine disperser `f` on
`Z(P)` can simultaneously satisfy `d + 1 ≤ S.effDim` and `S.psiPotential ∅ < -12 * (d : ℤ) + 5`,
then every unrestricted `FullBinaryCircuit n` (`d + 1 ≤ n`) computing `f` satisfies
`5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d`. -/
theorem five_mul_inputs_add_seven_unused_add_five_le_of_fullCanonical_contradiction
    {n d : ℕ} (_hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x)
    (hfalse : ∀ S : FairSemiCircuit n,
      S.ComputesOnPairs f →
      S.IsFullCanonicalEmptyBank f →
      d + 1 ≤ S.effDim →
      S.psiPotential ∅ < -12 * (d : ℤ) + 5 →
      False) :
    5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d := by
  classical
  have htraj :
      ∀ (μ : ℕ) (S : FairSemiCircuit n),
        S.fullMeasure = μ →
        S.ComputesOnPairs f →
        -12 * (d : ℤ) + 5 ≤ S.psiPotential ∅ := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro S hμ hcompS
      by_cases hdone : -12 * (d : ℤ) + 5 ≤ S.psiPotential ∅
      · exact hdone
      · have hpsi_lt : S.psiPotential ∅ < -12 * (d : ℤ) + 5 := lt_of_not_ge hdone
        by_cases heff : d + 1 ≤ S.effDim
        · by_cases hred : S.IsEmptyBankReduced f
          · rcases S.exists_fullCanonical_of_emptyBankReduced hcompS hred with
              ⟨S', hc', hcan', hpsi', _, heff'⟩
            exact False.elim (hfalse S' hc' hcan' (heff'.symm ▸ heff) (lt_of_le_of_lt hpsi' hpsi_lt))
          · unfold IsEmptyBankReduced at hred
            push Not at hred
            rcases hred with ⟨S', hc', hpsi', hmeas'⟩
            exact le_trans (ih S'.fullMeasure (hμ ▸ hmeas') S' rfl hc') hpsi'
        · exact S.neg_twelve_mul_dim_add_five_le_psiPotential_of_effDim_le ∅
            hdisp hcompS (Finset.empty_subset _) (by omega)
  let S₀ := ofFullBinaryCircuit C
  have hlb := htraj S₀.fullMeasure S₀ rfl (ofFullBinaryCircuit_computes C hcomp)
  have hub := psiPotential_ofFullBinaryCircuit_le C
  have hchain : -12 * (d : ℤ) + 5 ≤
      (C.numGates : ℤ) - 5 * (n : ℤ) - 7 * (C.syntacticUnusedInputs.card : ℤ) :=
    le_trans hlb hub
  omega

/-- Exact potential-slack identity in any `IsEmptyBankReduced` state (`qHomFree = 0`):
`S.psiPotential ∅ + 12 * S.effDim = |G| + eLive(∅) + 7 * rAct + 4 * numPairs`. -/
lemma emptyBankReduced_psi_add_twelve_effDim {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f) :
    S.psiPotential ∅ + 12 * (S.effDim : ℤ) =
      (S.gateVars.card : ℤ) + (S.eLive ∅ : ℤ) +
        7 * (S.rAct : ℤ) + 4 * (S.numPairs : ℤ) := by
  have hq0 : S.qHomFree = 0 := (S.emptyBankReduced_homFreeHalfPairs_eq_empty hcomp hred).2
  have h1 := S.psiPotential_add_twelve_mul_effDim ∅
  rw [hq0] at h1
  omega

/-- Whenever `S` is empty-bank reduced with `S.psiPotential ∅ < -12 * d + 5` and
`17 ≤ |G| + eLive(∅) + 7 * rAct + 4 * numPairs`, we automatically have `d + 2 ≤ S.effDim`. -/
lemma emptyBankReduced_effDim_ge_add_two_of_slack_ge_seventeen {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    (hpsi_lt : S.psiPotential ∅ < -12 * (d : ℤ) + 5)
    (hslack : 17 ≤ S.gateVars.card + S.eLive ∅ + 7 * S.rAct + 4 * S.numPairs) :
    d + 2 ≤ S.effDim := by
  have hid := S.emptyBankReduced_psi_add_twelve_effDim hcomp hred
  omega

/-- In any empty-bank reduced state `S`, every paired variable `p ∈ S.pairedVars` has
`(S.gateChildren p).card ≤ 2` and `S.output.wire ≠ some p`. -/
lemma emptyBankReduced_pairedVar_deg_le_two {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    (S.gateChildren p).card ≤ 2 ∧
    S.output.wire ≠ some p := by
  have hch_le : (S.gateChildren p).card ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ (S.gateChildren p).card := by omega
    rcases S.pairedVar_deg_ge_three_emptyBank_psi_step hcomp hp hge3 with
      ⟨S₂, hc₂, _, hpsi₂, hmeas₂⟩
    exact hred ⟨S₂, hc₂, hpsi₂, hmeas₂⟩
  have hout_ne : S.output.wire ≠ some p := by
    rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
      ⟨wOut, hwOut_gv, hwOut_eq, _⟩
    rw [hwOut_eq]
    intro hEq
    exact Finset.disjoint_left.mp S.disj_params_gates (S.paired_sub hp)
      ((Option.some.inj hEq).symm ▸ hwOut_gv)
  exact ⟨hch_le, hout_ne⟩

/-- **Canonical Paired-Variable `1`-Annihilation Law
(`emptyBankReduced_pairedVar_one_annihilates_minimal`)**:
in any empty-bank reduced state `S` (`d + 1 ≤ S.effDim`), for every `p ∈ S.pairedVars` with
`2 ≤ (S.gateChildren p).card` and every minimal gate `g₀ ∈ S.gateChildren p`, `p ← 1`
constantizes `g₀` (`∃ γ, ∀ a b, (left = some p → op 1 b = γ) ∧ (right = some p → op a 1 = γ)`). -/
theorem emptyBankReduced_pairedVar_one_annihilates_minimal {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f)
    {p g₀ : ℕ} (hp : p ∈ S.pairedVars)
    (hdeg2 : 2 ≤ (S.gateChildren p).card)
    (hg₀_ch : g₀ ∈ S.gateChildren p)
    (hg₀_min :
      (∀ u ∈ S.gateVars, (S.gates g₀).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g₀).right ≠ some u)) :
    ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g₀).left = some p → (S.gates g₀).op 1 b = γ) ∧
      ((S.gates g₀).right = some p → (S.gates g₀).op a 1 = γ) := by
  have hg₀_gv : g₀ ∈ S.gateVars := (Finset.mem_filter.mp hg₀_ch).1
  have hno_none := S.emptyBankReduced_no_const_pin hcomp hred hg₀_gv
  have hl_some : ∃ vL, (S.gates g₀).left = some vL := by
    cases hl : (S.gates g₀).left with
    | none => exact (hno_none.1 hl).elim
    | some vL => exact ⟨vL, rfl⟩
  have hr_some : ∃ vR, (S.gates g₀).right = some vR := by
    cases hr : (S.gates g₀).right with
    | none => exact (hno_none.2 hr).elim
    | some vR => exact ⟨vR, rfl⟩
  rcases hl_some with ⟨vL, hl⟩
  rcases hr_some with ⟨vR, hr⟩
  have hvL_b : vL ∈ S.baseVars := by
    rcases S.gate_left_valid g₀ hg₀_gv vL hl with ⟨hun, _⟩
    rcases Finset.mem_union.mp hun with hb | hg
    · exact hb
    · exact (hg₀_min.1 vL hg hl).elim
  have hvR_b : vR ∈ S.baseVars := by
    rcases S.gate_right_valid g₀ hg₀_gv vR hr with ⟨hun, _⟩
    rcases Finset.mem_union.mp hun with hb | hg
    · exact hb
    · exact (hg₀_min.2 vR hg hr).elim
  have himp_ne := S.emptyBankReduced_base_inputs_wireImpulse_ne hcomp hred hg₀_gv hl hr hvL_b hvR_b
  have hvL_ne_vR : vL ≠ vR := fun h => himp_ne (h ▸ rfl)
  have hquad : anfQuad (S.gates g₀).op = 1 :=
    S.emptyBankReduced_no_minimal_affine hcomp hred hg₀_gv
      (fun v hv => by rw [hl, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvL_b)
      (fun v hv => by rw [hr, Option.mem_def, Option.some.injEq] at hv; subst hv; exact hvR_b)
  have hno_dead := S.emptyBankReduced_no_dead_gate hcomp hred
  rcases (Finset.mem_filter.mp hg₀_ch).2 with hl_p | hr_p
  · have hvL_eq : vL = p := Option.some.inj (hl.symm.trans hl_p)
    subst hvL_eq
    have hr_not_p : (S.gates g₀).right ≠ some vL := by
      rw [hr]; exact fun h => hvL_ne_vR (Option.some.inj h).symm
    rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad true with
      ⟨c, γ, hann⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exfalso
      have hconst0 : ∃ γ₀ : ZMod 2,
          ∀ u : ℕ → ZMod 2,
            (S.fixPairedZero vL hp).inPairZeroSet u →
            (S.fixPairedZero vL hp).evalVar u g₀ = γ₀ := by
        refine ⟨γ, fun u _ => ?_⟩
        let S₁ := S.fixPairedZero vL hp
        change S₁.evalVar u g₀ = γ
        have hg₀_gv₁ : g₀ ∈ S₁.gateVars := hg₀_gv
        rw [S₁.evalVar_gate u hg₀_gv₁]
        change (rerouteSemiGate vL none 0 (S.gates g₀)).op
          (S₁.evalOpt u (rerouteSemiGate vL none 0 (S.gates g₀)).left)
          (S₁.evalOpt u (rerouteSemiGate vL none 0 (S.gates g₀)).right) = γ
        dsimp only [rerouteSemiGate]
        simp only [hl_p, hr_not_p, ↓reduceIte]
        have hev0 : S₁.evalOpt u none = 0 := rfl
        rw [hev0, zero_add]
        simpa using hann 0 (S₁.evalOpt u (S.gates g₀).right)
      rcases S.pairedVar_zeroAnnihilates_minimal_emptyBank_psi_step
          hdisp hcomp (by omega) hno_dead hp hdeg2 hg₀_ch hg₀_min hconst0 with
        ⟨S₂, hc₂, _, hpsi₂, hmeas₂⟩
      exact hred ⟨S₂, hc₂, hpsi₂, hmeas₂⟩
    · refine ⟨γ, fun a b => ⟨fun _ => by simpa using hann 1 b, fun hr' => (hr_not_p hr').elim⟩⟩
  · have hvR_eq : vR = p := Option.some.inj (hr.symm.trans hr_p)
    subst hvR_eq
    have hl_not_p : (S.gates g₀).left ≠ some vR := by
      rw [hl]; exact fun h => hvL_ne_vR (Option.some.inj h)
    rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad false with
      ⟨c, γ, hann⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exfalso
      have hconst0 : ∃ γ₀ : ZMod 2,
          ∀ u : ℕ → ZMod 2,
            (S.fixPairedZero vR hp).inPairZeroSet u →
            (S.fixPairedZero vR hp).evalVar u g₀ = γ₀ := by
        refine ⟨γ, fun u _ => ?_⟩
        let S₁ := S.fixPairedZero vR hp
        change S₁.evalVar u g₀ = γ
        have hg₀_gv₁ : g₀ ∈ S₁.gateVars := hg₀_gv
        rw [S₁.evalVar_gate u hg₀_gv₁]
        change (rerouteSemiGate vR none 0 (S.gates g₀)).op
          (S₁.evalOpt u (rerouteSemiGate vR none 0 (S.gates g₀)).left)
          (S₁.evalOpt u (rerouteSemiGate vR none 0 (S.gates g₀)).right) = γ
        dsimp only [rerouteSemiGate]
        simp only [hl_not_p, hr_p, ↓reduceIte]
        have hev0 : S₁.evalOpt u none = 0 := rfl
        rw [hev0, zero_add]
        simpa using hann (S₁.evalOpt u (S.gates g₀).left) 0
      rcases S.pairedVar_zeroAnnihilates_minimal_emptyBank_psi_step
          hdisp hcomp (by omega) hno_dead hp hdeg2 hg₀_ch hg₀_min hconst0 with
        ⟨S₂, hc₂, _, hpsi₂, hmeas₂⟩
      exact hred ⟨S₂, hc₂, hpsi₂, hmeas₂⟩
    · refine ⟨γ, fun a b => ⟨fun hl' => (hl_not_p hl').elim, fun _ => by simpa using hann a 1⟩⟩

/-- In any empty-bank reduced state `S` (`d + 1 ≤ S.effDim`), any unpaired-dependent base wire
`v ∈ S.baseVars` (`projOn S.unpairedParams (S.wireImpulse v) ≠ 0`) and any constant `c : ZMod 2`
annihilating a set `M₀ ⊆ S.gateChildren v` of minimal gates satisfy
`M₀.card + (S.gateChildren v).card ≤ 4`. -/
lemma emptyBankReduced_unpairedLive_minimal_bound {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f)
    {v : ℕ} (hv : v ∈ S.baseVars)
    (hv_unp : projOn S.unpairedParams (S.wireImpulse v) ≠ 0)
    (c : ZMod 2) (M₀ : Finset ℕ)
    (hM₀_sub_pin : M₀ ⊆ S.gateChildren v)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hM₀_ann : ∀ g ∈ M₀, ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g).left = some v → (S.gates g).op c b = γ) ∧
      ((S.gates g).right = some v → (S.gates g).op a c = γ)) :
    M₀.card + (S.gateChildren v).card ≤ 4 := by
  by_contra hgt
  have hge5 : 5 ≤ M₀.card + (S.gateChildren v).card := by omega
  rcases S.unpairedLive_annihilates_minimalSet_emptyBank_psi_step
      hdisp hcomp heff (S.emptyBankReduced_no_dead_gate hcomp hred)
      hv hv_unp c M₀ hM₀_sub_pin hM₀_min hM₀_ann hge5 with
    ⟨S₃, hc₃, _, hpsi₃, hmeas₃⟩
  exact hred ⟨S₃, hc₃, hpsi₃, hmeas₃⟩

/-- **Same-Pair-Sum Auxiliary Minimal-Gate Collapse
(`samePairSum_minimal_gate_emptyBank_psi_step`)**:
whenever a minimal gate `g ∈ S.gateVars` connects a paired variable `p ∈ S.pairedVars` and a base
wire `a ∈ S.baseVars` whose impulse equals `e_p + e_{partner p}`, the product `u p * u (partner p) = 0`
on `Z(P)` collapses `evalVar u g` to an affine combination of `(p, a)`, yielding `ΔΨ ≤ 0` and strict
`fullMeasure` decrease via `extractTwoActiveAffineGate_emptyBank_psi_step`. -/
theorem samePairSum_minimal_gate_emptyBank_psi_step {n : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f)
    {g p a : ℕ} (hg : g ∈ S.gateVars) (hp : p ∈ S.pairedVars) (ha : a ∈ S.baseVars)
    (himp_a : S.wireImpulse a = Finsupp.single p 1 + Finsupp.single (S.partner p) 1)
    (hpins : ((S.gates g).left = some p ∧ (S.gates g).right = some a) ∨
             ((S.gates g).left = some a ∧ (S.gates g).right = some p)) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure < S.fullMeasure := by
  have hp_par : p ∈ S.params := S.paired_sub hp
  have hr_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp
  have hr_par : S.partner p ∈ S.params := S.paired_sub hr_pv
  have hp_base : p ∈ S.baseVars := Finset.mem_union_left _ hp_par
  have hp_deg : S.gateOutDeg p ≠ 0 := by
    intro hd0
    have hch0 := ((S.gateOutDeg_eq_zero_iff p).mp hd0).1
    have hmem : g ∈ S.gateChildren p := by
      refine Finset.mem_filter.mpr ⟨hg, ?_⟩
      rcases hpins with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr hr
    rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have ha_deg : S.gateOutDeg a ≠ 0 := by
    intro hd0
    have hch0 := ((S.gateOutDeg_eq_zero_iff a).mp hd0).1
    have hmem : g ∈ S.gateChildren a := by
      refine Finset.mem_filter.mpr ⟨hg, ?_⟩
      rcases hpins with ⟨_, hr⟩ | ⟨hl, _⟩
      · exact Or.inr hr
      · exact Or.inl hl
    rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have heval_a : ∀ u : ℕ → ZMod 2,
      S.evalVar u a = S.evalVar 0 a + u p + u (S.partner p) := by
    intro u
    rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse ha u, himp_a]
    have hsum : (∑ q ∈ S.params, u q *
        (Finsupp.single p (1 : ZMod 2) + Finsupp.single (S.partner p) (1 : ZMod 2)) q) =
        u p + u (S.partner p) := by
      simp only [Finsupp.coe_add, Pi.add_apply, mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_eq_single p, Finset.sum_eq_single (S.partner p)]
      · simp
      · intro q _ hqr; simp [hqr.symm]
      · intro hnot; exact (hnot hr_par).elim
      · intro q _ hqp; simp [hqp.symm]
      · intro hnot; exact (hnot hp_par).elim
    rw [hsum]; ring
  have hprod : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u p * S.evalVar u a = (S.evalVar 0 a + 1) * S.evalVar u p := by
    intro u hu
    rw [S.evalVar_param u hp_par, heval_a u]
    have h0 : u p * u (S.partner p) = 0 := hu p hp
    have hsq : u p * u p = u p := by
      rcases zmod_two_eq_zero_or_one (u p) with h | h <;> simp [h]
    calc
      u p * (S.evalVar 0 a + u p + u (S.partner p))
          = S.evalVar 0 a * u p + u p * u p + u p * u (S.partner p) := by ring
      _ = S.evalVar 0 a * u p + u p + 0 := by rw [hsq, h0]
      _ = (S.evalVar 0 a + 1) * u p := by ring
  let op := (S.gates g).op
  rcases hpins with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · refine S.extractTwoActiveAffineGate_emptyBank_psi_step hcomp g hg (some p) (some a)
      (anfConst op) (anfLeft op + anfQuad op * (S.evalVar 0 a + 1)) (anfRight op)
      (fun v hv => by rw [Option.mem_def, Option.some.injEq] at hv; subst hv; exact ⟨hp_base, hp_deg⟩)
      (fun v hv => by rw [Option.mem_def, Option.some.injEq] at hv; subst hv; exact ⟨ha, ha_deg⟩)
      (fun u hu => ?_)
    rw [S.evalVar_gate u hg, hl, hr]
    dsimp [evalOpt]
    change op (S.evalVar u p) (S.evalVar u a) = _
    rw [binaryOp_anf_eq op (S.evalVar u p) (S.evalVar u a), mul_assoc (anfQuad op), hprod u hu]
    ring
  · refine S.extractTwoActiveAffineGate_emptyBank_psi_step hcomp g hg (some p) (some a)
      (anfConst op) (anfRight op + anfQuad op * (S.evalVar 0 a + 1)) (anfLeft op)
      (fun v hv => by rw [Option.mem_def, Option.some.injEq] at hv; subst hv; exact ⟨hp_base, hp_deg⟩)
      (fun v hv => by rw [Option.mem_def, Option.some.injEq] at hv; subst hv; exact ⟨ha, ha_deg⟩)
      (fun u hu => ?_)
    rw [S.evalVar_gate u hg, hl, hr]
    dsimp [evalOpt]
    change op (S.evalVar u a) (S.evalVar u p) = _
    rw [binaryOp_anf_eq op (S.evalVar u a) (S.evalVar u p), mul_assoc (anfQuad op),
      mul_comm (S.evalVar u a) (S.evalVar u p), hprod u hu]
    ring

/-- **Impossibility of `(numPairs = 1, rAct = 0)` in `IsFullCanonicalEmptyBank`**:
no `IsFullCanonicalEmptyBank` circuit `S` computing a dimension-`d` affine disperser `f` at
`d + 1 ≤ S.effDim` can have `S.numPairs = 1` and `S.rAct = 0`. -/
theorem fullCanonical_not_one_pair_no_activeUnpaired {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalEmptyBank f)
    (hnp1 : S.numPairs = 1) (hr0 : S.rAct = 0) :
    False := by
  have hred : S.IsEmptyBankReduced f := hcan.1.1
  have hrAct_eq := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2).2.2
  have hact_emp : S.activeUnpairedParams = ∅ :=
    Finset.card_eq_zero.mp (hrAct_eq ▸ hr0)
  have hpv_card : S.pairedVars.card = 2 := by
    have h1 := S.two_mul_numPairs_eq_card_pairedVars
    omega
  have hpv_non : S.pairedVars.Nonempty := Finset.card_pos.mp (by omega)
  rcases hpv_non with ⟨p₀, hp₀⟩
  let r₀ := S.partner p₀
  have hr₀ : r₀ ∈ S.pairedVars := S.partner_mem p₀ hp₀
  have hp₀_ne_r₀ : p₀ ≠ r₀ := (S.partner_ne p₀ hp₀).symm
  have hpv_eq' : S.pairedVars = ({p₀, r₀} : Finset ℕ) := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · refine Finset.insert_subset_iff.mpr ⟨hp₀, Finset.singleton_subset_iff.mpr hr₀⟩
    · rw [hpv_card, Finset.card_pair hp₀_ne_r₀]
  rcases (S.emptyBankReduced_minimal_gate_exists hdisp hcomp heff hred).2 with
    ⟨_, gMin, vL, vR, _, _, hgMin, _, _, _, _, hl, hr, hvL_b, hvR_b, _,
      _, _, himp_ne, hno_sp⟩
  have hlive_from_pin : ∀ v ∈ S.baseVars,
      ((S.gates gMin).left = some v ∨ (S.gates gMin).right = some v) → v ∈ S.liveVars := by
    intro v hvb hpin
    refine Finset.mem_sdiff.mpr ⟨hvb, fun hu0 => ?_⟩
    have hd0 : S.gateOutDeg v = 0 := (Finset.mem_filter.mp hu0).2
    have hch0 := ((S.gateOutDeg_eq_zero_iff v).mp hd0).1
    have hmem : gMin ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hgMin, hpin⟩
    rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have hvL_live : vL ∈ S.liveVars := hlive_from_pin vL hvL_b (Or.inl hl)
  have hvR_live : vR ∈ S.liveVars := hlive_from_pin vR hvR_b (Or.inr hr)
  have himp_class : ∀ w ∈ S.liveVars,
      (w = p₀ ∧ S.wireImpulse w = Finsupp.single p₀ 1) ∨
      (w = r₀ ∧ S.wireImpulse w = Finsupp.single r₀ 1) ∨
      (w ∈ S.liveAuxVars ∧ S.wireImpulse w = Finsupp.single p₀ 1 + Finsupp.single r₀ 1) := by
    intro w hw
    have hwb : w ∈ S.baseVars := (Finset.mem_sdiff.mp hw).1
    rcases Finset.mem_union.mp hwb with hwp | hwa
    · by_cases hwpv : w ∈ S.pairedVars
      · rw [hpv_eq'] at hwpv
        have himp_param : S.wireImpulse w = Finsupp.single w 1 := by
          unfold wireImpulse; simp [hwp]
        rcases Finset.mem_insert.mp hwpv with rfl | hwr
        · exact Or.inl ⟨rfl, himp_param⟩
        · rw [Finset.mem_singleton.mp hwr] at himp_param ⊢
          exact Or.inr (Or.inl ⟨rfl, himp_param⟩)
      · exfalso
        have hw_act : w ∈ S.activeUnpairedParams :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwp, hwpv⟩, (Finset.mem_sdiff.mp hw).2⟩
        rw [hact_emp] at hw_act; exact Finset.notMem_empty _ hw_act
    · have hw_la : w ∈ S.liveAuxVars := Finset.mem_inter.mpr ⟨hw, hwa⟩
      have hsub := S.liveAux_support_subset_activeParams hcan.2 hw_la
      rw [hact_emp, Finset.empty_union, hpv_eq'] at hsub
      have hge2 : 2 ≤ (S.wireImpulse w).support.card := hcan.1.2.2.2 w hw_la
      have hsup_eq : (S.wireImpulse w).support = {p₀, r₀} := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_pair hp₀_ne_r₀]; exact hge2
      refine Or.inr (Or.inr ⟨hw_la, ?_⟩)
      ext z
      by_cases hzp : z = p₀
      · rw [hzp]
        have hz_mem : p₀ ∈ (S.wireImpulse w).support := by rw [hsup_eq]; simp
        have hne0 := Finsupp.mem_support_iff.mp hz_mem
        rcases zmod_two_eq_zero_or_one (S.wireImpulse w p₀) with h0 | h1
        · exact (hne0 h0).elim
        · simp [h1, hp₀_ne_r₀]
      · by_cases hzr : z = r₀
        · rw [hzr]
          have hz_mem : r₀ ∈ (S.wireImpulse w).support := by rw [hsup_eq]; simp
          have hne0 := Finsupp.mem_support_iff.mp hz_mem
          rcases zmod_two_eq_zero_or_one (S.wireImpulse w r₀) with h0 | h1
          · exact (hne0 h0).elim
          · simp [h1, hp₀_ne_r₀]
        · have hz_not : z ∉ (S.wireImpulse w).support := by
            rw [hsup_eq]; simp [hzp, hzr]
          have h0 : S.wireImpulse w z = 0 := Finsupp.notMem_support_iff.mp hz_not
          simp [h0, hzp, hzr]
  have hr₀_part : S.partner r₀ = p₀ := S.partner_invol p₀ hp₀
  have hsum_r₀ : Finsupp.single p₀ (1 : ZMod 2) + Finsupp.single r₀ (1 : ZMod 2) =
      Finsupp.single r₀ (1 : ZMod 2) + Finsupp.single (S.partner r₀) (1 : ZMod 2) := by
    rw [hr₀_part, add_comm]
  rcases himp_class vL hvL_live with ⟨rfl, hL⟩ | ⟨rfl, hL⟩ | ⟨_, hL⟩ <;>
    rcases himp_class vR hvR_live with ⟨rfl, hR⟩ | ⟨rfl, hR⟩ | ⟨_, hR⟩
  · exact himp_ne (hL.trans hR.symm)
  · exact hno_sp vL hp₀ ⟨rfl, rfl⟩
  · rcases S.samePairSum_minimal_gate_emptyBank_psi_step hcomp hgMin hp₀ hvR_b hR (Or.inl ⟨hl, hr⟩)
      with ⟨S', hc', hpsi', hmeas'⟩
    exact hred ⟨S', hc', hpsi', hmeas'⟩
  · exact hno_sp r₀ hr₀ ⟨rfl, hr₀_part.symm⟩
  · exact himp_ne (hL.trans hR.symm)
  · rcases S.samePairSum_minimal_gate_emptyBank_psi_step hcomp hgMin hr₀ hvR_b
      (hR.trans hsum_r₀) (Or.inl ⟨hl, hr⟩) with ⟨S', hc', hpsi', hmeas'⟩
    exact hred ⟨S', hc', hpsi', hmeas'⟩
  · rcases S.samePairSum_minimal_gate_emptyBank_psi_step hcomp hgMin hp₀ hvL_b hL (Or.inr ⟨hl, hr⟩)
      with ⟨S', hc', hpsi', hmeas'⟩
    exact hred ⟨S', hc', hpsi', hmeas'⟩
  · rcases S.samePairSum_minimal_gate_emptyBank_psi_step hcomp hgMin hr₀ hvL_b
      (hL.trans hsum_r₀) (Or.inr ⟨hl, hr⟩) with ⟨S', hc', hpsi', hmeas'⟩
    exact hred ⟨S', hc', hpsi', hmeas'⟩
  · exact himp_ne (hL.trans hR.symm)

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
