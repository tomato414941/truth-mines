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

/-! ## Section E: Semantic Base-Gate Collapse, Active-Dimension Floor, and Universal `d + 2 ≤ S.effDim` -/

/-- **Semantic Single-Base-Wire Gate Deletion (`deleteSemanticBaseGate_emptyBank_psi_step`)**:
whenever a gate `g ∈ S.gateVars` evaluates on all valid pair assignments `u ∈ Z(P)` to
`S.evalOpt u target + offset` for an optional gate-active base wire `target`
(`∀ v ∈ target, v ∈ S.baseVars ∧ S.gateOutDeg v ≠ 0`), rewiring `g` and deleting it as a
single-input gate strictly decreases `psiPotential ∅` by at least `1` and strictly decreases
`fullMeasure`. -/
theorem deleteSemanticBaseGate_emptyBank_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (g : ℕ) (hg : g ∈ S.gateVars)
    (target : Option ℕ) (offset : ZMod 2)
    (htarget_act : ∀ v ∈ target, v ∈ S.baseVars ∧ S.gateOutDeg v ≠ 0)
    (hsem : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u g = S.evalOpt u target + offset) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential ∅ + 1 ≤ S.psiPotential ∅ ∧
      S'.fullMeasure < S.fullMeasure := by
  have hl_base : ∀ v ∈ target, v ∈ S.params ∪ S.auxVars := fun v hv => (htarget_act v hv).1
  have hr_base : ∀ v ∈ (none : Option ℕ), v ∈ S.params ∪ S.auxVars := by intro _ h; simp at h
  let S₁ := S.rewireTwoLiveAffineGate g target none offset 1 0 hl_base hr_base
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
  have hgate_eq₁ : ∀ (u : ℕ → ZMod 2), S.inPairZeroSet u →
      ∀ (h : ℕ) (z : ℕ), z ∈ S.gateVars → S.topo z = h →
        S₁.evalVar u z = S.evalVar u z := by
    intro u hu h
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
            { op := fun a b => offset + 1 * a + 0 * b
              left := target
              right := none } := by
          dsimp [S₁, rewireTwoLiveAffineGate]; simp
        rw [hgz]
        dsimp only
        rw [hopt_base₁ u target hl_base]
        ring
      · rw [S₁.evalVar_gate u hzg, S.evalVar_gate u hzg]
        have hgz : S₁.gates z = S.gates z := by
          dsimp [S₁, rewireTwoLiveAffineGate]; simp [hzg_eq]
        rw [hgz, hpin_eq _ (S.gate_left_valid z hzg), hpin_eq _ (S.gate_right_valid z hzg)]
  have hcomp₁ : S₁.ComputesOnPairs f := by
    intro u hu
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
        · exact hgate_eq₁ u hu (S.topo w) w hwg rfl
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
          { op := fun a b => offset + 1 * a + 0 * b
            left := target
            right := none } := by
        dsimp [S₁, rewireTwoLiveAffineGate]; simp
      rw [hgz] at hlr
      rcases hlr with hl_v | hr_v
      · exact (htarget_act v hl_v).2 hd0
      · simp at hr_v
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
  have hleft₁ : target = (S₁.gates g).left := by
    dsimp [S₁, rewireTwoLiveAffineGate]; simp
  have hsem₁ : ∀ u : ℕ → ZMod 2, S₁.inPairZeroSet u →
      S₁.evalVar u g = S₁.evalOpt u target + offset := by
    intro u hu
    rw [hgate_eq₁ u hu (S.topo g) g hg rfl, hsem u hu, hopt_base₁ u target hl_base]
  rcases S₁.deleteSingleInputGate_psi_step ∅ hcomp₁ S₁.cheapSpanIndep_empty g hg target
      (Or.inr (Or.inl hleft₁)) offset hsem₁ with
    ⟨hc₂, _, hpsi₂, hmeas₂⟩
  exact ⟨_, hc₂, by omega, hmeas₁ ▸ hmeas₂⟩

/-- Under `M_{A_live, P_u0} = 0`, `S.eval u` is completely independent of all coordinates in
`S.u0UnpairedParams`. -/
lemma eval_eq_of_eq_outside_u0Unpaired {n : ℕ} (S : FairSemiCircuit n)
    (hswap0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0)
    {u₁ u₂ : ℕ → ZMod 2}
    (hagree : ∀ q ∈ S.params \ S.u0UnpairedParams, u₁ q = u₂ q) :
    S.eval u₁ = S.eval u₂ := by
  have hlive_eq : ∀ v ∈ S.liveVars, S.evalVar u₁ v = S.evalVar u₂ v := by
    intro v hv
    rcases Finset.mem_sdiff.mp hv with ⟨hvb, hv_nu0⟩
    rcases Finset.mem_union.mp hvb with hvp | hva
    · rw [S.evalVar_param u₁ hvp, S.evalVar_param u₂ hvp]
      apply hagree v
      exact Finset.mem_sdiff.mpr ⟨hvp, fun hxu0 => hv_nu0 (Finset.mem_inter.mp hxu0).2⟩
    · have hv_la : v ∈ S.liveAuxVars := Finset.mem_inter.mpr ⟨hv, hva⟩
      rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hvb u₁,
        S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hvb u₂]
      congr 1
      refine Finset.sum_congr rfl fun q hq => ?_
      by_cases hqu0 : q ∈ S.u0UnpairedParams
      · rw [hswap0 v hv_la q hqu0, mul_zero, mul_zero]
      · rw [hagree q (Finset.mem_sdiff.mpr ⟨hq, hqu0⟩)]
  have hgate_eq : ∀ (h : ℕ) (z : ℕ), z ∈ S.gateVars → S.topo z = h →
      S.evalVar u₁ z = S.evalVar u₂ z := by
    intro h
    induction h using Nat.strongRecOn with
    | ind h ih =>
      intro z hzg htop
      rw [S.evalVar_gate u₁ hzg, S.evalVar_gate u₂ hzg]
      have hpin : ∀ (pin : Option ℕ),
          (pin = (S.gates z).left ∨ pin = (S.gates z).right) →
          (∀ w ∈ pin, w ∈ S.params ∪ S.auxVars ∪ S.gateVars ∧
            (w ∈ S.gateVars → S.topo w < S.topo z)) →
          S.evalOpt u₁ pin = S.evalOpt u₂ pin := by
        intro pin hlr hval
        cases hpo : pin with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (hval w hpo).1 with hwb | hwg
            · apply hlive_eq w
              refine Finset.mem_sdiff.mpr ⟨hwb, fun hwu0 => ?_⟩
              have hd0 : S.gateOutDeg w = 0 := (Finset.mem_filter.mp hwu0).2
              have hch0 := ((S.gateOutDeg_eq_zero_iff w).mp hd0).1
              have hmem : z ∈ S.gateChildren w := by
                refine Finset.mem_filter.mpr ⟨hzg, ?_⟩
                rcases hlr with hl | hr
                · exact Or.inl (hl.symm.trans hpo)
                · exact Or.inr (hr.symm.trans hpo)
              rw [hch0] at hmem
              exact Finset.notMem_empty _ hmem
            · exact ih (S.topo w) (htop ▸ (hval w hpo).2 hwg) w hwg rfl
      rw [hpin _ (Or.inl rfl) (S.gate_left_valid z hzg),
        hpin _ (Or.inr rfl) (S.gate_right_valid z hzg)]
  unfold eval
  congr 1
  cases hout : S.output.wire with
  | none => rfl
  | some w =>
      dsimp [evalOpt]
      rcases Finset.mem_union.mp (S.output_valid w hout) with hwb | hwg
      · apply hlive_eq w
        refine Finset.mem_sdiff.mpr ⟨hwb, fun hwu0 => ?_⟩
        have hd0 : S.gateOutDeg w = 0 := (Finset.mem_filter.mp hwu0).2
        exact ((S.gateOutDeg_eq_zero_iff w).mp hd0).2 hout
      · exact hgate_eq (S.topo w) w hwg rfl

/-- In any `IsFullCanonicalEmptyBank` circuit `S` computing a dimension-`d` affine disperser `f`,
`S.kFree + 1 ≤ d` (in particular `1 ≤ d`). -/
lemma fullCanonical_kFree_add_one_le_dim {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hcan : S.IsFullCanonicalEmptyBank f) :
    S.kFree + 1 ≤ d := by
  classical
  have hk_eq := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2).2.1
  by_contra hnot
  have hd_le : d ≤ S.u0UnpairedParams.card := by omega
  rcases Finset.exists_subset_card_eq hd_le with ⟨D, hD_sub, hD_card⟩
  let equivD : Fin d ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun w q => if hq : q ∈ D then w (equivD.symm ⟨q, hq⟩) else 0
      map_add' := fun wa wb => by ext q; by_cases hq : q ∈ D <;> simp [hq]
      map_smul' := fun c w => by ext q; by_cases hq : q ∈ D <;> simp [hq] }
  have hD_par : D ⊆ S.params := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hq)).1).1
  have hD_not_half : ∀ q ∈ S.halfPairs, q ∉ D := fun q hq hqD =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hqD)).1).2 (Finset.mem_filter.mp hq).1
  have hMinj : Function.Injective M := by
    intro wa wb hEq
    ext i
    have hi := congrFun hEq (equivD i).1
    have hmem : (equivD i).1 ∈ D := (equivD i).2
    simpa [M, hmem] using hi
  exact S.false_of_constant_on_param_subspace hdisp hcomp 0 M
    (fun _ _ => rfl)
    (fun w p hp => by
      have hpD : p ∉ D := fun h => hp (hD_par h)
      simp [M, hpD])
    hMinj
    (fun w => S.inPairZeroSet_of_zero_on_halfPairs fun p hp => by
      have hpD : p ∉ D := hD_not_half p hp
      simp [M, hpD])
    (S.eval 0)
    (fun w => by
      apply S.eval_eq_of_eq_outside_u0Unpaired hcan.2
      intro q hq
      have hqD : q ∉ D := fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h)
      simp [M, hqD])

/-- **Active-Dimension Floor (`3 ≤ S.numPairs + S.rAct`)**:
in every `IsFullCanonicalEmptyBank` circuit `S` computing a dimension-`d` affine disperser `f` at
`d + 1 ≤ S.effDim`, `3 ≤ S.numPairs + S.rAct`. -/
theorem fullCanonical_three_le_numPairs_add_rAct {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalEmptyBank f) :
    3 ≤ S.numPairs + S.rAct := by
  classical
  have hk_lt : S.kFree + 1 ≤ d := S.fullCanonical_kFree_add_one_le_dim hdisp hcomp hcan
  have heff_id := S.kFree_add_rAct_add_numPairs
  have hrk := S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2
  by_contra hlt3
  have hsum2 : S.numPairs + S.rAct = 2 := by omega
  have hd_pos : 1 ≤ d := by omega
  have hd_sub_le : d - 1 ≤ S.u0UnpairedParams.card := by omega
  let V_free : Finset ℕ := (S.pairedVars \ S.halfPairs) ∪ S.activeUnpairedParams
  have hhalf_sub_pv : S.halfPairs ⊆ S.pairedVars := Finset.filter_subset _ _
  have hhalf_card : S.halfPairs.card = S.numPairs := rfl
  have hpv_two := S.two_mul_numPairs_eq_card_pairedVars
  have hsd_pv_card : (S.pairedVars \ S.halfPairs).card = S.numPairs := by
    have h1 := Finset.card_sdiff_add_card_eq_card hhalf_sub_pv
    omega
  have hdisj_vf : Disjoint (S.pairedVars \ S.halfPairs) S.activeUnpairedParams := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq2).1).2 (Finset.mem_sdiff.mp hq1).1
  have hV_card : V_free.card = 2 := by
    dsimp [V_free]
    rw [Finset.card_union_of_disjoint hdisj_vf, hsd_pv_card, ← hrk.2.2]
    exact hsum2
  have hV_sub_par : V_free ⊆ S.params := by
    intro q hq
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · exact S.paired_sub (Finset.mem_sdiff.mp hq1).1
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq2).1).1
  have hV_disj_half : Disjoint V_free S.halfPairs := by
    rw [Finset.disjoint_left]
    intro q hq hqh
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · exact (Finset.mem_sdiff.mp hq1).2 hqh
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq2).1).2 (hhalf_sub_pv hqh)
  have hV_disj_u0 : Disjoint V_free S.u0UnpairedParams := by
    rw [Finset.disjoint_left]
    intro q hq hqu0
    rcases Finset.mem_union.mp hq with hq1 | hq2
    · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hqu0).1).2 (Finset.mem_sdiff.mp hq1).1
    · exact (Finset.mem_sdiff.mp hq2).2 (Finset.mem_inter.mp hqu0).2
  have hpar_decomp : ∀ q ∈ S.params \ S.u0UnpairedParams, q ∈ S.halfPairs ∨ q ∈ V_free := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqp, hq_nu0⟩
    by_cases hqpv : q ∈ S.pairedVars
    · by_cases hqh : q ∈ S.halfPairs
      · exact Or.inl hqh
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hqpv, hqh⟩))
    · apply Or.inr (Finset.mem_union_right _ _)
      have hqunp : q ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hqp, hqpv⟩
      exact Finset.mem_sdiff.mpr ⟨hqunp, fun hu0 => hq_nu0 (Finset.mem_inter.mpr ⟨hqunp, hu0⟩)⟩
  rcases Finset.card_eq_two.mp hV_card with ⟨v₁, v₂, hv₁₂, hV_eq⟩
  let a₀ : ℕ → ZMod 2 := fun _ => 0
  let a₁ : ℕ → ZMod 2 := fun q => if q = v₁ then 1 else 0
  let a₂ : ℕ → ZMod 2 := fun q => if q = v₂ then 1 else 0
  have ha₀₁ : a₀ ≠ a₁ := fun h => by
    have h1 := congrFun h v₁; simp [a₀, a₁] at h1
  have ha₀₂ : a₀ ≠ a₂ := fun h => by
    have h1 := congrFun h v₂; simp [a₀, a₂] at h1
  have ha₁₂ : a₁ ≠ a₂ := fun h => by
    have h1 := congrFun h v₁; simp [a₁, a₂, hv₁₂] at h1
  have ha₀_supp : ∀ q, q ∉ V_free → a₀ q = 0 := fun _ _ => rfl
  have ha₁_supp : ∀ q, q ∉ V_free → a₁ q = 0 := fun q hq => by
    have hqv₁ : q ≠ v₁ := fun h => hq (hV_eq ▸ by simp [h])
    simp [a₁, hqv₁]
  have ha₂_supp : ∀ q, q ∉ V_free → a₂ q = 0 := fun q hq => by
    have hqv₂ : q ≠ v₂ := fun h => hq (hV_eq ▸ by simp [h])
    simp [a₂, hqv₂]
  have hex_pair : ∃ uA uB : ℕ → ZMod 2,
      uA ≠ uB ∧
      (∀ q, q ∉ V_free → uA q = 0) ∧
      (∀ q, q ∉ V_free → uB q = 0) ∧
      S.eval uA = S.eval uB := by
    rcases zmod_two_eq_zero_or_one (S.eval a₀) with e0 | e0 <;>
      rcases zmod_two_eq_zero_or_one (S.eval a₁) with e1 | e1 <;>
        rcases zmod_two_eq_zero_or_one (S.eval a₂) with e2 | e2
    · exact ⟨a₀, a₁, ha₀₁, ha₀_supp, ha₁_supp, e0.trans e1.symm⟩
    · exact ⟨a₀, a₁, ha₀₁, ha₀_supp, ha₁_supp, e0.trans e1.symm⟩
    · exact ⟨a₀, a₂, ha₀₂, ha₀_supp, ha₂_supp, e0.trans e2.symm⟩
    · exact ⟨a₁, a₂, ha₁₂, ha₁_supp, ha₂_supp, e1.trans e2.symm⟩
    · exact ⟨a₁, a₂, ha₁₂, ha₁_supp, ha₂_supp, e1.trans e2.symm⟩
    · exact ⟨a₀, a₂, ha₀₂, ha₀_supp, ha₂_supp, e0.trans e2.symm⟩
    · exact ⟨a₀, a₁, ha₀₁, ha₀_supp, ha₁_supp, e0.trans e1.symm⟩
    · exact ⟨a₀, a₁, ha₀₁, ha₀_supp, ha₁_supp, e0.trans e1.symm⟩
  rcases hex_pair with ⟨uA, uB, huAB, huA_supp, huB_supp, heval_AB⟩
  rcases Finset.exists_subset_card_eq hd_sub_le with ⟨D, hD_sub, hD_card⟩
  let equivD : Fin (d - 1) ≃ D := (Fintype.equivFinOfCardEq (by simp [hD_card])).symm
  let i₀ : Fin d := ⟨0, hd_pos⟩
  let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun w q =>
        w i₀ * (uB q - uA q) +
          if hqD : q ∈ D then
            w ⟨(equivD.symm ⟨q, hqD⟩).val + 1, by omega⟩
          else 0
      map_add' := fun wa wb => by
        ext q; by_cases hqD : q ∈ D <;> simp [hqD, add_mul, add_add_add_comm]
      map_smul' := fun c w => by
        ext q; by_cases hqD : q ∈ D <;> simp [hqD, mul_add, mul_assoc] }
  have hD_par : D ⊆ S.params := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hq)).1).1
  have hD_disj_V : Disjoint V_free D :=
    Finset.disjoint_of_subset_right hD_sub hV_disj_u0
  have hD_disj_half : Disjoint D S.halfPairs := by
    rw [Finset.disjoint_left]
    intro q hqD hqh
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hqD)).1).2 (hhalf_sub_pv hqh)
  have hMinj : Function.Injective M := by
    intro wa wb hEq
    have hdiff : ∀ q, M (wa - wb) q = 0 := fun q => by
      have h1 : (M wa - M wb) q = 0 := by rw [hEq]; simp
      rw [← LinearMap.map_sub] at h1; exact h1
    have htail : ∀ j : Fin (d - 1), (wa - wb) ⟨j.val + 1, by omega⟩ = 0 := by
      intro j
      let q := (equivD j).1
      have hqD : q ∈ D := (equivD j).2
      have hq_not_V : q ∉ V_free := Finset.disjoint_right.mp hD_disj_V hqD
      have h0 := hdiff q
      dsimp [M] at h0
      rw [huA_supp q hq_not_V, huB_supp q hq_not_V, sub_self, mul_zero, zero_add] at h0
      simp only [hqD, ↓reduceDIte] at h0
      have hidx : equivD.symm ⟨q, hqD⟩ = j := Equiv.symm_apply_apply equivD j
      change wa ⟨(equivD.symm ⟨q, hqD⟩).val + 1, _⟩ - wb ⟨(equivD.symm ⟨q, hqD⟩).val + 1, _⟩ = 0 at h0
      simpa [Pi.sub_apply, hidx] using h0
    have hhead : (wa - wb) i₀ = 0 := by
      by_contra hne0
      have h1 : wa i₀ - wb i₀ = 1 := by
        rcases zmod_two_eq_zero_or_one ((wa - wb) i₀) with h0 | h1
        · exact (hne0 h0).elim
        · exact h1
      apply huAB
      ext q
      by_cases hqD : q ∈ D
      · have hq_not_V : q ∉ V_free := Finset.disjoint_right.mp hD_disj_V hqD
        rw [huA_supp q hq_not_V, huB_supp q hq_not_V]
      · have h0 := hdiff q
        dsimp [M] at h0
        simp only [hqD, ↓reduceDIte, add_zero] at h0
        change (wa i₀ - wb i₀) * (uB q - uA q) = 0 at h0
        rw [h1, one_mul] at h0
        exact (sub_eq_zero.mp h0).symm
    ext ⟨k, hk⟩
    cases k with
    | zero => exact sub_eq_zero.mp hhead
    | succ k' => exact sub_eq_zero.mp (htail ⟨k', by omega⟩)
  exact S.false_of_constant_on_param_subspace hdisp hcomp uA M
    (fun p hp => huA_supp p fun hV => hp (hV_sub_par hV))
    (fun w p hp => by
      have hpV : p ∉ V_free := fun h => hp (hV_sub_par h)
      have hpD : p ∉ D := fun h => hp (hD_par h)
      dsimp [M]
      simp [huA_supp p hpV, huB_supp p hpV, hpD])
    hMinj
    (fun w => S.inPairZeroSet_of_zero_on_halfPairs fun p hp => by
      have hpV : p ∉ V_free := Finset.disjoint_right.mp hV_disj_half hp
      have hpD : p ∉ D := Finset.disjoint_right.mp hD_disj_half hp
      dsimp [M]
      simp [huA_supp p hpV, huB_supp p hpV, hpD])
    (S.eval uA)
    (fun w => by
      rcases zmod_two_eq_zero_or_one (w i₀) with hw0 | hw1
      · apply S.eval_eq_of_eq_outside_u0Unpaired hcan.2
        intro q hq
        have hqD : q ∉ D := fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h)
        dsimp [M]
        simp [hw0, hqD]
      · rw [heval_AB]
        apply S.eval_eq_of_eq_outside_u0Unpaired hcan.2
        intro q hq
        have hqD : q ∉ D := fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h)
        dsimp [M]
        change uA q + (w i₀ * (uB q - uA q) + if hqD : q ∈ D then _ else 0) = uB q
        simp only [hw1, one_mul, hqD, ↓reduceDIte, add_zero]
        ring)

/-- In any empty-bank reduced state `S`, every gate `g ∈ S.gateVars` reads two distinct non-`none`
wires (`(S.gates g).left ≠ (S.gates g).right`). -/
lemma emptyBankReduced_no_dup_gate_pins {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars) :
    (S.gates g).left ≠ (S.gates g).right := by
  intro hEq
  have hno_none := S.emptyBankReduced_no_const_pin hcomp hred hg
  cases hl : (S.gates g).left with
  | none => exact hno_none.1 hl
  | some w =>
      have hr : (S.gates g).right = some w := hEq ▸ hl
      let op := (S.gates g).op
      let cSlope : ZMod 2 := anfLeft op + anfRight op + anfQuad op
      let cOff : ZMod 2 := anfConst op
      have heval_g : ∀ u : ℕ → ZMod 2,
          S.evalVar u g = cSlope * S.evalOpt u (S.gates g).left + cOff := by
        intro u
        rw [S.evalVar_gate u hg, hl, hr]
        dsimp only [evalOpt]
        rw [binaryOp_anf_eq (S.gates g).op]
        have hsq : S.evalVar u w * S.evalVar u w = S.evalVar u w := by
          rcases zmod_two_eq_zero_or_one (S.evalVar u w) with h | h <;> simp [h]
        dsimp only [op, cSlope, cOff]
        calc
          anfConst (S.gates g).op + anfLeft (S.gates g).op * S.evalVar u w +
              anfRight (S.gates g).op * S.evalVar u w +
              anfQuad (S.gates g).op * S.evalVar u w * S.evalVar u w
              = anfConst (S.gates g).op + anfLeft (S.gates g).op * S.evalVar u w +
                  anfRight (S.gates g).op * S.evalVar u w +
                  anfQuad (S.gates g).op * (S.evalVar u w * S.evalVar u w) := by ring
          _ = (anfLeft (S.gates g).op + anfRight (S.gates g).op + anfQuad (S.gates g).op) *
                S.evalVar u w + anfConst (S.gates g).op := by rw [hsq]; ring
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

/-- Global pin-counting bound in any empty-bank reduced state `S` (`d + 1 ≤ S.effDim`):
`(∑ v ∈ S.liveVars, (S.gateChildren v).card) ≤ S.gateVars.card + 1`. -/
lemma emptyBankReduced_sum_liveVars_gateChildren_le {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f) :
    (∑ v ∈ S.liveVars, (S.gateChildren v).card) ≤ S.gateVars.card + 1 := by
  classical
  have hdisj_lg : Disjoint S.liveVars S.gateVars := by
    rw [Finset.disjoint_left]
    intro v hv hg
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hv).1 with hvp | hva
    · exact Finset.disjoint_left.mp S.disj_params_gates hvp hg
    · exact Finset.disjoint_left.mp S.disj_aux_gates hva hg
  let W : Finset ℕ := S.liveVars ∪ S.gateVars
  have hsum_W : (∑ w ∈ W, (S.gateChildren w).card) = 2 * S.gateVars.card := by
    have hpin_in_W : ∀ g ∈ S.gateVars, ∀ w : ℕ,
        ((S.gates g).left = some w ∨ (S.gates g).right = some w) → w ∈ W := by
      intro g hg w hlr
      have hun : w ∈ S.params ∪ S.auxVars ∪ S.gateVars := by
        rcases hlr with hl | hr
        · exact (S.gate_left_valid g hg w hl).1
        · exact (S.gate_right_valid g hg w hr).1
      rcases Finset.mem_union.mp hun with hwb | hwg
      · apply Finset.mem_union_left
        refine Finset.mem_sdiff.mpr ⟨hwb, fun hwu0 => ?_⟩
        have hd0 : S.gateOutDeg w = 0 := (Finset.mem_filter.mp hwu0).2
        have hch0 := ((S.gateOutDeg_eq_zero_iff w).mp hd0).1
        have hm : g ∈ S.gateChildren w := Finset.mem_filter.mpr ⟨hg, hlr⟩
        rw [hch0] at hm
        exact Finset.notMem_empty _ hm
      · exact Finset.mem_union_right _ hwg
    have hcard_g : ∀ g ∈ S.gateVars,
        (W.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w).card = 2 := by
      intro g hg
      have hno_none := S.emptyBankReduced_no_const_pin hcomp hred hg
      have hne_lr := S.emptyBankReduced_no_dup_gate_pins hcomp hred hg
      rcases Option.ne_none_iff_exists'.mp hno_none.1 with ⟨wL, hl⟩
      rcases Option.ne_none_iff_exists'.mp hno_none.2 with ⟨wR, hr⟩
      have hwL_ne_wR : wL ≠ wR := fun h => hne_lr (hl.trans (h ▸ hr.symm))
      have hfilt :
          (W.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w) =
            ({wL, wR} : Finset ℕ) := by
        ext w
        simp only [Finset.mem_filter, hl, hr, Option.some.injEq, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hpin_in_W g hg w (Or.inl hl), Or.inl rfl⟩
          · exact ⟨hpin_in_W g hg w (Or.inr hr), Or.inr rfl⟩
      rw [hfilt, Finset.card_pair hwL_ne_wR]
    calc
      (∑ w ∈ W, (S.gateChildren w).card)
          = ∑ w ∈ W, ∑ g ∈ S.gateVars,
              if (S.gates g).left = some w ∨ (S.gates g).right = some w then 1 else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            unfold gateChildren
            rw [Finset.card_filter]
      _ = ∑ g ∈ S.gateVars, ∑ w ∈ W,
            if (S.gates g).left = some w ∨ (S.gates g).right = some w then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ g ∈ S.gateVars,
            (W.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w).card := by
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.card_filter]
      _ = ∑ _g ∈ S.gateVars, 2 := Finset.sum_congr rfl hcard_g
      _ = 2 * S.gateVars.card := by simp [Nat.mul_comm]
  rw [Finset.sum_union hdisj_lg] at hsum_W
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gv, hwOut_eq, _⟩
  have hno_dead := S.emptyBankReduced_no_dead_gate hcomp hred
  have hgate_lb : S.gateVars.card - 1 ≤ ∑ u ∈ S.gateVars, (S.gateChildren u).card := by
    have her_card : (S.gateVars.erase wOut).card = S.gateVars.card - 1 :=
      Finset.card_erase_of_mem hwOut_gv
    rw [← her_card]
    calc
      (S.gateVars.erase wOut).card
          = ∑ _u ∈ S.gateVars.erase wOut, 1 := by simp
      _ ≤ ∑ u ∈ S.gateVars.erase wOut, (S.gateChildren u).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            rcases Finset.mem_erase.mp hu with ⟨hu_ne, hu_gv⟩
            have hout_ne : S.output.wire ≠ some u := by
              rw [hwOut_eq]; exact fun h => hu_ne (Option.some.inj h).symm
            exact Finset.card_pos.mpr (hno_dead u hu_gv hout_ne)
      _ ≤ ∑ u ∈ S.gateVars, (S.gateChildren u).card :=
            Finset.sum_le_sum_of_subset (Finset.erase_subset wOut S.gateVars)
  have hgv_pos : 1 ≤ S.gateVars.card := Finset.card_pos.mpr ⟨wOut, hwOut_gv⟩
  omega

/-- Elementary spanning-subset extraction over `ZMod 2`: for any finite index set `I` and vectors
`g : α → (ℕ →₀ ZMod 2)`, there exists `E₀ ⊆ I` spanning the same `ZMod 2`-submodule with
`E₀.card ≤ finrank(span (g '' I))`. -/
private lemma exists_subfinset_span_eq_card_le_finrank {α : Type*} [DecidableEq α]
    (C : Finset ℕ) (I : Finset α) (g : α → (ℕ →₀ ZMod 2))
    (hsupp : ∀ i ∈ I, g i ∈ LinearMap.range (projOn C)) :
    ∃ E₀ : Finset α,
      E₀ ⊆ I ∧
      Submodule.span (ZMod 2) ((E₀.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
        Submodule.span (ZMod 2) ((I.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) ∧
      E₀.card ≤ Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2) ((I.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
  classical
  have hrec : ∀ (m : ℕ) (J : Finset α),
      J.card = m → (∀ i ∈ J, g i ∈ LinearMap.range (projOn C)) →
      ∃ E₀ : Finset α,
        E₀ ⊆ J ∧
        Submodule.span (ZMod 2) ((E₀.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
          Submodule.span (ZMod 2) ((J.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) ∧
        E₀.card ≤ Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2) ((J.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro J hJ_card hJ_supp
      let W := Submodule.span (ZMod 2) ((J.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))
      by_cases hle : J.card ≤ Module.finrank (ZMod 2) W
      · exact ⟨J, Finset.Subset.refl J, rfl, hle⟩
      · have hgt : Module.finrank (ZMod 2) W < J.card := lt_of_not_ge hle
        have hex_red : ∃ i₀ ∈ J,
            g i₀ ∈ Submodule.span (ZMod 2)
              (((J.erase i₀).image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
          by_contra hno
          push Not at hno
          let b : J → (ℕ →₀ ZMod 2) := fun x => g x.1
          have hli : LinearIndependent (ZMod 2) b := by
            rw [Fintype.linearIndependent_iff]
            intro c hc x
            by_contra hcx
            have hcx1 : c x = 1 := by
              rcases zmod_two_eq_zero_or_one (c x) with h0 | h1
              · exact (hcx h0).elim
              · exact h1
            have hx_eq : g x.1 = ∑ y ∈ (Finset.univ : Finset J).erase x, c y • g y.1 := by
              have hsplit := Finset.add_sum_erase (Finset.univ : Finset J)
                (fun y : J => c y • g y.1) (Finset.mem_univ x)
              change (∑ y : J, c y • g y.1) = 0 at hc
              rw [← hsplit, hcx1, one_smul] at hc
              ext z
              have hz := congrArg (fun v : ℕ →₀ ZMod 2 => v z) hc
              simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at hz
              have h2 := congrArg
                (fun t : ZMod 2 => t + (∑ y ∈ (Finset.univ : Finset J).erase x, c y • g y.1) z) hz
              dsimp at h2
              rw [add_assoc, zmod_two_add_self, add_zero, zero_add] at h2
              exact h2
            apply hno x.1 x.2
            rw [hx_eq]
            refine Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            have hy_ne : y.1 ≠ x.1 := fun h => (Finset.mem_erase.mp hy).1 (Subtype.ext h)
            exact Finset.mem_coe.mpr
              (Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hy_ne, y.2⟩))
          have hrange : Set.range b =
              ((J.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
            ext v
            simp [b]
          have hW_eq : W = Submodule.span (ZMod 2) (Set.range b) := by
            dsimp [W]
            rw [hrange]
          have hrank : Module.finrank (ZMod 2) W = J.card := by
            rw [hW_eq, finrank_span_eq_card hli, Fintype.card_coe]
          omega
        rcases hex_red with ⟨i₀, hi₀, hg_mem⟩
        have hspan_eq :
            Submodule.span (ZMod 2)
              (((J.erase i₀).image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) = W := by
          apply le_antisymm
          · exact Submodule.span_mono (Finset.coe_subset.mpr
              (Finset.image_subset_image (Finset.erase_subset i₀ J)))
          · dsimp [W]
            rw [Submodule.span_le]
            intro v hv
            rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨j, hj, rfl⟩
            by_cases hji : j = i₀
            · exact hji ▸ hg_mem
            · exact Submodule.subset_span (Finset.mem_coe.mpr
                (Finset.mem_image_of_mem g (Finset.mem_erase.mpr ⟨hji, hj⟩)))
        have hcard_lt : (J.erase i₀).card < m := by
          rw [← hJ_card]; exact Finset.card_erase_lt_of_mem hi₀
        rcases ih (J.erase i₀).card hcard_lt (J.erase i₀) rfl
            (fun i hi => hJ_supp i (Finset.erase_subset i₀ J hi)) with
          ⟨E₀, hE₀_sub, hE₀_span, hE₀_card⟩
        rw [hspan_eq] at hE₀_span hE₀_card
        exact ⟨E₀, Finset.Subset.trans hE₀_sub (Finset.erase_subset i₀ J), hE₀_span, hE₀_card⟩
  exact hrec I.card I rfl hsupp

/-- In any circuit satisfying `M_{A_live, P_u0} = 0`, the union of parameter supports across all
`a ∈ S.liveAuxVars` has size at most `2 * S.eLive ∅`. -/
lemma card_biUnion_liveAux_support_le_two_mul_eLive {n : ℕ} (S : FairSemiCircuit n)
    (hswap0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0) :
    (S.liveAuxVars.biUnion fun a => (S.wireImpulse a).support).card ≤ 2 * S.eLive ∅ := by
  classical
  let g : ℕ → (ℕ →₀ ZMod 2) := fun e => projOn S.liveVars (S.eqRow e)
  have hquot_eq : S.quotLiveSpace ∅ =
      Submodule.span (ZMod 2) ((S.eqIds.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
    unfold quotLiveSpace eqRowSpace
    have hker_top : LinearMap.ker (projOn (∅ : Finset ℕ)) = ⊤ := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      ext z; simp [projOn_apply]
    rw [hker_top, inf_top_eq, Submodule.map_span]
    congr 1
    ext v; simp [g]
  rcases exists_subfinset_span_eq_card_le_finrank S.liveVars S.eqIds g
      (fun _ _ => ⟨_, rfl⟩) with
    ⟨E₀, hE₀_sub, hE₀_span, hE₀_card⟩
  have heLive_eq : Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) ((S.eqIds.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) =
      S.eLive ∅ := by
    unfold eLive; rw [hquot_eq]
  rw [heLive_eq] at hE₀_card
  have hsub_union :
      (S.liveAuxVars.biUnion fun a => (S.wireImpulse a).support) ⊆
        E₀.biUnion (fun e => S.eqTerms e ∩ S.params) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨a, ha_la, hp_supp⟩
    have ha_aux : a ∈ S.auxVars := (Finset.mem_inter.mp ha_la).2
    have hact_sub := S.liveAux_support_subset_activeParams hswap0 ha_la hp_supp
    have hp_par : p ∈ S.params := by
      rcases Finset.mem_union.mp hact_sub with h1 | h2
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1).1).1
      · exact S.paired_sub h2
    have hp_live : p ∈ S.liveVars := by
      rcases Finset.mem_union.mp hact_sub with h1 | h2
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ hp_par, (Finset.mem_sdiff.mp h1).2⟩
      · exact Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ hp_par,
            fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 h2⟩
    have hrow_mem : projOn S.liveVars (S.auxImpulseRow a) ∈
        Submodule.span (ZMod 2) ((E₀.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
      rw [hE₀_span, ← hquot_eq]
      refine ⟨S.auxImpulseRow a, ⟨S.auxImpulseRow_mem_eqRowSpace ha_aux, ?_⟩, rfl⟩
      change S.auxImpulseRow a ∈ LinearMap.ker (projOn (∅ : Finset ℕ))
      rw [LinearMap.mem_ker]
      ext z; simp [projOn_apply]
    have hne0 : (projOn S.liveVars (S.auxImpulseRow a)) p ≠ 0 := by
      rw [projOn_apply]
      simp only [hp_live, ↓reduceIte]
      have hpa : p ≠ a := fun h =>
        Finset.disjoint_left.mp S.disj_params_aux hp_par (h ▸ ha_aux)
      have ha_np : a ∉ S.params := fun h =>
        Finset.disjoint_left.mp S.disj_params_aux h ha_aux
      have himp_ne := Finsupp.mem_support_iff.mp hp_supp
      rw [S.wireImpulse_apply] at himp_ne
      have hhom_ne : S.homImpulse p a ≠ 0 := by simpa [hp_par, ha_np, ha_aux] using himp_ne
      rw [S.auxImpulseRow_apply ha_aux p]
      simpa [hpa, hp_par] using hhom_ne
    by_contra hnot_in
    have hker : Submodule.span (ZMod 2) ((E₀.image g : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) ≤
        LinearMap.ker (projOn {p}) := by
      rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨e, heE₀, rfl⟩
      change g e ∈ LinearMap.ker (projOn {p})
      rw [mem_ker_projOn_iff]
      intro q hq
      rw [Finset.mem_singleton.mp hq]
      dsimp [g]
      rw [projOn_apply, eqRow, finsetVec_apply]
      simp only [hp_live, ↓reduceIte]
      have hp_not_e : p ∉ S.eqTerms e := fun hpe =>
        hnot_in (Finset.mem_biUnion.mpr ⟨e, heE₀, Finset.mem_inter.mpr ⟨hpe, hp_par⟩⟩)
      simp [hp_not_e]
    have h0 := (mem_ker_projOn_iff {p} _).mp (hker hrow_mem) p (Finset.mem_singleton_self p)
    exact hne0 h0
  have hterm_le2 : ∀ e ∈ E₀, (S.eqTerms e ∩ S.params).card ≤ 2 := by
    intro e heE₀
    have he : e ∈ S.eqIds := hE₀_sub heE₀
    rcases S.exists_auxVar_in_equation he with ⟨v, hv, _⟩
    rcases Finset.mem_inter.mp hv with ⟨hv_in, hv_aux⟩
    have hv_np : v ∉ S.params := fun hp =>
      Finset.disjoint_left.mp S.disj_params_aux hp hv_aux
    have hsub_er : S.eqTerms e ∩ S.params ⊆ (S.eqTerms e).erase v := by
      intro q hq
      rcases Finset.mem_inter.mp hq with ⟨hq_in, hq_par⟩
      exact Finset.mem_erase.mpr ⟨fun hqv => hv_np (hqv ▸ hq_par), hq_in⟩
    have hle_er := Finset.card_le_card hsub_er
    have her_add := Finset.card_erase_add_one hv_in
    have hle3 := S.eqTerms_card e he
    omega
  calc
    (S.liveAuxVars.biUnion fun a => (S.wireImpulse a).support).card
        ≤ (E₀.biUnion fun e => S.eqTerms e ∩ S.params).card := Finset.card_le_card hsub_union
    _ ≤ ∑ e ∈ E₀, (S.eqTerms e ∩ S.params).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E₀, 2 := Finset.sum_le_sum hterm_le2
    _ = 2 * E₀.card := by simp [Nat.mul_comm]
    _ ≤ 2 * S.eLive ∅ := Nat.mul_le_mul_left 2 hE₀_card

/-- **Universal Two-Dimension Budget Theorem (`fullCanonical_effDim_ge_add_two`)**:
every `IsFullCanonicalEmptyBank` circuit `S` computing a dimension-`d` affine disperser `f` with
`d + 1 ≤ S.effDim` and `S.psiPotential ∅ < -12 * (d : ℤ) + 5` satisfies
`17 ≤ S.gateVars.card + S.eLive ∅ + 7 * S.rAct + 4 * S.numPairs` and therefore
`d + 2 ≤ S.effDim`. -/
theorem fullCanonical_effDim_ge_add_two {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalEmptyBank f)
    (hpsi_lt : S.psiPotential ∅ < -12 * (d : ℤ) + 5) :
    d + 2 ≤ S.effDim := by
  classical
  have hred : S.IsEmptyBankReduced f := hcan.1.1
  apply S.emptyBankReduced_effDim_ge_add_two_of_slack_ge_seventeen hcomp hred hpsi_lt
  have hnp_pos : 1 ≤ S.numPairs :=
    S.emptyBankReduced_numPairs_pos_of_effDim_gt hdisp hcomp heff hred
  have hge3 : 3 ≤ S.numPairs + S.rAct :=
    S.fullCanonical_three_le_numPairs_add_rAct hdisp hcomp heff hcan
  have hgv_ge2 : 2 ≤ S.gateVars.card :=
    (S.emptyBankReduced_minimal_gate_exists hdisp hcomp heff hred).1
  by_cases hfast : 1 ≤ S.rAct ∨ 4 ≤ S.numPairs
  · omega
  · push Not at hfast
    have hr0 : S.rAct = 0 := by omega
    have hnp3 : S.numPairs = 3 := by omega
    -- Remaining case: `(numPairs = 3, rAct = 0)`; prove `5 ≤ S.gateVars.card + S.eLive ∅`!
    by_contra hlt17
    have hge_le4 : S.gateVars.card + S.eLive ∅ ≤ 4 := by omega
    have hpv_card6 : S.pairedVars.card = 6 := by
      have h1 := S.two_mul_numPairs_eq_card_pairedVars
      omega
    have hhf_emp := (S.emptyBankReduced_homFreeHalfPairs_eq_empty hcomp hred).1
    let P_zero : Finset ℕ := S.pairedVars.filter fun p => (S.gateChildren p).card = 0
    let P_pos : Finset ℕ := S.pairedVars.filter fun p => 1 ≤ (S.gateChildren p).card
    have hpv_part : P_zero.card + P_pos.card = 6 := by
      have h1 : P_pos = S.pairedVars \ P_zero := by
        ext p
        simp only [P_pos, P_zero, Finset.mem_filter, Finset.mem_sdiff]
        constructor
        · rintro ⟨hp, hge1⟩; exact ⟨hp, by omega⟩
        · rintro ⟨hp, hnot0⟩
          have h1 : ¬ (S.gateChildren p).card = 0 := fun h0 => hnot0 ⟨hp, h0⟩
          exact ⟨hp, by omega⟩
      rw [h1, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hpv_card6]
    have hPzero_in_supp :
        P_zero ⊆ S.liveAuxVars.biUnion (fun a => (S.wireImpulse a).support) := by
      intro p hpz
      rcases Finset.mem_filter.mp hpz with ⟨hp_pv, hch0⟩
      have hout_ne_p := (S.emptyBankReduced_pairedVar_deg_le_two hdisp hcomp heff hred hp_pv).2
      have hdeg_p0 : S.gateOutDeg p = 0 :=
        (S.gateOutDeg_eq_zero_iff p).mpr ⟨Finset.card_eq_zero.mp hch0, hout_ne_p⟩
      by_contra hnot_supp
      have hno_la : ∀ a ∈ S.liveVars ∩ S.auxVars, S.wireImpulse a p = 0 := by
        intro a ha
        by_contra hne0
        exact hnot_supp (Finset.mem_biUnion.mpr ⟨a, ha, Finsupp.mem_support_iff.mpr hne0⟩)
      rcases S.liveAuxFree_unused_pairedVar_psi_drop_four_emptyBank hcomp hp_pv hdeg_p0 hno_la with
        hhf | ⟨S', hc', _, hp', hm'⟩
      · rw [hhf_emp] at hhf
        rcases hhf with h | h <;> exact Finset.notMem_empty _ h
      · exact hred ⟨S', hc', by omega, hm'⟩
    have hz_le_supp : P_zero.card ≤ 2 * S.eLive ∅ :=
      le_trans (Finset.card_le_card hPzero_in_supp)
        (S.card_biUnion_liveAux_support_le_two_mul_eLive hcan.2)
    have hdisj_pa : Disjoint P_pos S.liveAuxVars := by
      rw [Finset.disjoint_left]
      intro p hp ha
      exact Finset.disjoint_left.mp S.disj_params_aux
        (S.paired_sub (Finset.mem_filter.mp hp).1) (Finset.mem_inter.mp ha).2
    have hsub_live : P_pos ∪ S.liveAuxVars ⊆ S.liveVars := by
      intro w hw
      rcases Finset.mem_union.mp hw with hwp | hwa
      · have hp_pv : w ∈ S.pairedVars := (Finset.mem_filter.mp hwp).1
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hp_pv),
          fun hu => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp_pv⟩
      · exact (Finset.mem_inter.mp hwa).1
    have hout_gate := S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff
    rcases hout_gate with ⟨wOut, hwOut_gv, hwOut_eq, _⟩
    have hla_ch_pos : ∀ a ∈ S.liveAuxVars, 1 ≤ (S.gateChildren a).card := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨ha_live, ha_aux⟩
      have ha_nu0 : a ∉ S.u0Vars := (Finset.mem_sdiff.mp ha_live).2
      by_contra hlt1
      have hch0 : S.gateChildren a = ∅ := Finset.card_eq_zero.mp (by omega)
      have hout_ne_a : S.output.wire ≠ some a := by
        rw [hwOut_eq]
        intro hEq
        exact Finset.disjoint_left.mp S.disj_aux_gates ha_aux
          ((Option.some.inj hEq) ▸ hwOut_gv)
      have hd0 : S.gateOutDeg a = 0 := (S.gateOutDeg_eq_zero_iff a).mpr ⟨hch0, hout_ne_a⟩
      exact ha_nu0 (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux,
          fun hpv => Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) ha_aux⟩, hd0⟩)
    have hpos_add_la :
        P_pos.card + S.liveAuxVars.card ≤ S.gateVars.card + 1 := by
      calc
        P_pos.card + S.liveAuxVars.card
            = (P_pos ∪ S.liveAuxVars).card := (Finset.card_union_of_disjoint hdisj_pa).symm
        _ = ∑ _w ∈ P_pos ∪ S.liveAuxVars, 1 := by simp
        _ ≤ ∑ w ∈ P_pos ∪ S.liveAuxVars, (S.gateChildren w).card := by
              refine Finset.sum_le_sum fun w hw => ?_
              rcases Finset.mem_union.mp hw with hwp | hwa
              · exact (Finset.mem_filter.mp hwp).2
              · exact hla_ch_pos w hwa
        _ ≤ ∑ w ∈ S.liveVars, (S.gateChildren w).card :=
              Finset.sum_le_sum_of_subset hsub_live
        _ ≤ S.gateVars.card + 1 :=
              S.emptyBankReduced_sum_liveVars_gateChildren_le hdisp hcomp heff hred
    -- Notice `P_zero.card = 0` whenever `S.liveAuxVars.card = 0`!
    by_cases hla0 : S.liveAuxVars.card = 0
    · have hla_emp : S.liveAuxVars = ∅ := Finset.card_eq_zero.mp hla0
      have hpz_emp : P_zero = ∅ := by
        apply Finset.subset_empty.mp
        simpa [hla_emp] using hPzero_in_supp
      have hpz0 : P_zero.card = 0 := by simp [hpz_emp]
      omega
    · -- Only remaining arithmetic corner is `(|G| = 2, eLive = 2, |A_live| = 1, P_zero.card ≥ 4)`!
      have hg2 : S.gateVars.card = 2 := by omega
      have hel2 : S.eLive ∅ = 2 := by omega
      have hla1 : S.liveAuxVars.card = 1 := by omega
      have hpz_ge4 : 4 ≤ P_zero.card := by omega
      rcases Finset.card_eq_one.mp hla1 with ⟨a₀, ha₀_eq⟩
      -- Out of 3 half-pairs `S.halfPairs` (`card = 3`), at least one `p ∈ S.halfPairs` has both
      -- `p ∈ P_zero` and `S.partner p ∈ P_zero`:
      have hex_both_zero : ∃ p ∈ S.halfPairs, p ∈ P_zero ∧ S.partner p ∈ P_zero := by
        by_contra hno_pair
        push Not at hno_pair
        have hpart_inj : ∀ x ∈ S.halfPairs.filter (fun q => S.partner q ∈ P_zero),
            ∀ y ∈ S.halfPairs.filter (fun q => S.partner q ∈ P_zero),
            S.partner x = S.partner y → x = y := by
          intro x hx y hy hEq
          have hx_pv := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
          have hy_pv := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
          calc
            x = S.partner (S.partner x) := (S.partner_invol x hx_pv).symm
            _ = S.partner (S.partner y) := by rw [hEq]
            _ = y := S.partner_invol y hy_pv
        have hPzero_sub :
            P_zero ⊆ (S.halfPairs ∩ P_zero) ∪
              (S.halfPairs.filter (fun q => S.partner q ∈ P_zero)).image S.partner := by
          intro z hz
          have hz_pv : z ∈ S.pairedVars := (Finset.mem_filter.mp hz).1
          rcases lt_or_gt_of_ne (S.partner_ne z hz_pv) with hlt | hgt
          · apply Finset.mem_union_right
            refine Finset.mem_image.mpr ⟨S.partner z, ?_, S.partner_invol z hz_pv⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨S.partner_mem z hz_pv, ?_⟩, ?_⟩
            · rw [S.partner_invol z hz_pv]; exact hlt
            · rw [S.partner_invol z hz_pv]; exact hz
          · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hz_pv, hgt⟩, hz⟩)
        have hfilt_sub :
            S.halfPairs.filter (fun q => S.partner q ∈ P_zero) ⊆ S.halfPairs \ (S.halfPairs ∩ P_zero) := by
          intro q hq
          rcases Finset.mem_filter.mp hq with ⟨hqh, hr_pz⟩
          exact Finset.mem_sdiff.mpr ⟨hqh, fun hqi =>
            hno_pair q hqh (Finset.mem_inter.mp hqi).2 hr_pz⟩
        have hcard_img :
            ((S.halfPairs.filter (fun q => S.partner q ∈ P_zero)).image S.partner).card ≤
              (S.halfPairs \ (S.halfPairs ∩ P_zero)).card := by
          rw [Finset.card_image_of_injOn fun x hx y hy h => hpart_inj x hx y hy h]
          exact Finset.card_le_card hfilt_sub
        have hsum_half := Finset.card_sdiff_add_card_eq_card
          (Finset.inter_subset_left : S.halfPairs ∩ P_zero ⊆ S.halfPairs)
        have hhalf3 : S.halfPairs.card = 3 := hnp3
        have hub := le_trans (Finset.card_le_card hPzero_sub)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hcard_img _))
        omega
      rcases hex_both_zero with ⟨p, hp_half, hp_pz, hr_pz⟩
      have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_half).1
      let r := S.partner p
      have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp_pv
      have hp_supp := hPzero_in_supp hp_pz
      have hr_supp := hPzero_in_supp hr_pz
      rw [ha₀_eq, Finset.singleton_biUnion] at hp_supp hr_supp
      have himp_p1 : S.wireImpulse a₀ p = 1 := by
        rcases zmod_two_eq_zero_or_one (S.wireImpulse a₀ p) with h0 | h1
        · exact ((Finsupp.mem_support_iff.mp hp_supp) h0).elim
        · exact h1
      have himp_r1 : S.wireImpulse a₀ r = 1 := by
        rcases zmod_two_eq_zero_or_one (S.wireImpulse a₀ r) with h0 | h1
        · exact ((Finsupp.mem_support_iff.mp hr_supp) h0).elim
        · exact h1
      -- Apply `fixPairedComplement p`: `p ← r + 1` cancels `p + r` in `a₀` and isolates `r` (`-7`)!
      have hp_nhf : p ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty p
      have hr_nhf : r ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty r
      rcases S.fixPairedComplement_emptyBank_psi_raw hcomp p hp_pv hp_nhf hr_nhf with
        ⟨hc₁, _, hpsi₁, hmeas₁⟩
      let S₁ := S.fixPairedComplement p hp_pv
      have hp_par : p ∈ S.params := S.paired_sub hp_pv
      have hr_par : r ∈ S.params := S.paired_sub hr_pv
      have hr_ne_p : r ≠ p := S.partner_ne p hp_pv
      have hr_er : r ∈ S.params.erase p := Finset.mem_erase.mpr ⟨hr_ne_p, hr_par⟩
      have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp_pv
      have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
      have hpv_sub₁ : S₁.pairedVars ⊆ S.pairedVars.erase p :=
        Finset.erase_subset r (S.pairedVars.erase p)
      rcases substSpecialization_core S S₁ p (some r) 1 hp_par
          (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_er)
          rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub₁ (fun _ _ => rfl) hp_not_u0
          (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_not_u0) with
        ⟨hbase₁, _, hu0_sub₁, _, _, himp₁, _, _, _, _⟩
      have hr_deg0_S : S.gateOutDeg r = 0 :=
        (S.gateOutDeg_eq_zero_iff r).mpr
          ⟨Finset.card_eq_zero.mp (Finset.mem_filter.mp hr_pz).2,
            (S.emptyBankReduced_pairedVar_deg_le_two hdisp hcomp heff hred hr_pv).2⟩
      have hp_deg0_S : S.gateOutDeg p = 0 :=
        (S.gateOutDeg_eq_zero_iff p).mpr
          ⟨Finset.card_eq_zero.mp (Finset.mem_filter.mp hp_pz).2,
            (S.emptyBankReduced_pairedVar_deg_le_two hdisp hcomp heff hred hp_pv).2⟩
      have hr_deg0₁ : S₁.gateOutDeg r = 0 := by
        rcases (S.gateOutDeg_eq_zero_iff r).mp hr_deg0_S with ⟨hr_ch0, hr_out0⟩
        rcases (S.gateOutDeg_eq_zero_iff p).mp hp_deg0_S with ⟨hp_ch0, hp_out0⟩
        apply (S₁.gateOutDeg_eq_zero_iff r).mpr
        refine ⟨?_, ?_⟩
        · ext g
          simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hgv hlr
          dsimp [S₁, fixPairedComplement, rerouteSemiGate] at hlr
          rcases hlr with hl | hr_pin
          · by_cases h1 : (S.gates g).left = some p
            · have hm : g ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hgv, Or.inl h1⟩
              rw [hp_ch0] at hm; exact Finset.notMem_empty _ hm
            · simp only [h1, ↓reduceIte] at hl
              have hm : g ∈ S.gateChildren r := Finset.mem_filter.mpr ⟨hgv, Or.inl hl⟩
              rw [hr_ch0] at hm; exact Finset.notMem_empty _ hm
          · by_cases h1 : (S.gates g).right = some p
            · have hm : g ∈ S.gateChildren p := Finset.mem_filter.mpr ⟨hgv, Or.inr h1⟩
              rw [hp_ch0] at hm; exact Finset.notMem_empty _ hm
            · simp only [h1, ↓reduceIte] at hr_pin
              have hm : g ∈ S.gateChildren r := Finset.mem_filter.mpr ⟨hgv, Or.inr hr_pin⟩
              rw [hr_ch0] at hm; exact Finset.notMem_empty _ hm
        · intro hout_r
          dsimp [S₁, fixPairedComplement, rerouteSemiOutput] at hout_r
          by_cases h1 : S.output.wire = some p
          · exact hp_out0 h1
          · simp only [h1, ↓reduceIte] at hout_r
            exact hr_out0 hout_r
      have hr_unp₁ : r ∈ S₁.unpairedParams :=
        Finset.mem_sdiff.mpr ⟨hr_er, Finset.notMem_erase r _⟩
      have hr_u0₁ : r ∈ S₁.u0Vars :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ hr_er, Finset.notMem_erase r _⟩, hr_deg0₁⟩
      -- Show `S.kFree + 1 ≤ S₁.kFree` via `U := insert r S.u0Vars ⊆ S₁.u0Vars`:
      let U : Finset ℕ := insert r S.u0Vars
      have hU_sub₁ : U ⊆ S₁.u0Vars := Finset.insert_subset_iff.mpr ⟨hr_u0₁, hu0_sub₁⟩
      have hla_sub₁ : S₁.liveAuxVars ⊆ S.liveAuxVars := by
        intro a ha
        rcases Finset.mem_inter.mp ha with ⟨ha_l₁, ha_a₁⟩
        exact Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_a₁,
            fun hu => (Finset.mem_sdiff.mp ha_l₁).2 (hu0_sub₁ hu)⟩, ha_a₁⟩
      have hrkU_le : S₁.rkOn U ≤ S₁.u0AuxVars.card := by
        unfold rkOn
        rw [S₁.eqRowSpace_eq_span_auxImpulseRow.1, Submodule.map_span]
        have himg_sub :
            (projOn U) '' ((S₁.auxVars.image S₁.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
              Set (ℕ →₀ ZMod 2)) ⊆
            insert (0 : ℕ →₀ ZMod 2)
              (((S₁.u0AuxVars.image (fun w => projOn U (S₁.auxImpulseRow w)) :
                Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
          rintro _ ⟨_, hm, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨w, hw_aux, rfl⟩
          by_cases hw_u0₁ : w ∈ S₁.u0Vars
          · right
            exact Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hw_u0₁, hw_aux⟩))
          · left
            have hw_la₁ : w ∈ S₁.liveAuxVars :=
              Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw_aux, hw_u0₁⟩, hw_aux⟩
            have hw_eq_a₀ : w = a₀ :=
              Finset.mem_singleton.mp (ha₀_eq ▸ hla_sub₁ hw_la₁)
            subst hw_eq_a₀
            have hw_base₁ : w ∈ S₁.baseVars := Finset.mem_union_right _ hw_aux
            have hw_np₁ : w ∉ S₁.params := fun h =>
              Finset.disjoint_left.mp S₁.disj_params_aux h hw_aux
            ext x
            rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
            by_cases hxU : x ∈ U
            · simp only [hxU, ↓reduceIte]
              rcases Finset.mem_insert.mp hxU with hxr_eq | hxu0
              · rw [hxr_eq]
                have hrw : r ≠ w := fun h => hw_np₁ (h ▸ hr_er)
                rw [S₁.auxImpulseRow_apply hw_aux r]
                simp only [hrw, ↓reduceIte]
                have h0 : S₁.wireImpulse w r = 0 := by
                  rw [himp₁ w hw_base₁]
                  change (S.wireImpulse w) r + (S.wireImpulse w p) * substTargetVec p (some r) r = 0
                  have htv : substTargetVec p (some r) r = 1 := by
                    simp [substTargetVec, hr_ne_p.symm]
                  rw [htv, himp_r1, himp_p1, mul_one]
                  exact zmod_two_add_self 1
                rw [S₁.wireImpulse_apply] at h0
                simpa [hr_er, hw_np₁, hw_aux] using h0
              · have hxw : x ≠ w := fun h => hw_u0₁ (h ▸ hu0_sub₁ hxu0)
                rw [S₁.auxImpulseRow_apply hw_aux x]
                simp only [hxw, ↓reduceIte]
                by_cases hxp₁ : x ∈ S₁.params
                · simp only [hxp₁, ↓reduceIte]
                  rcases Finset.mem_erase.mp hxp₁ with ⟨hxp_ne, hxp⟩
                  have hxr_ne : x ≠ r := fun h => hr_not_u0 (h ▸ hxu0)
                  have hx_u0unp : x ∈ S.u0UnpairedParams :=
                    Finset.mem_inter.mpr
                      ⟨Finset.mem_sdiff.mpr ⟨hxp, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxu0).1).2⟩,
                        hxu0⟩
                  have h0 : S₁.wireImpulse w x = 0 := by
                    rw [himp₁ w hw_base₁]
                    change (S.wireImpulse w) x + (S.wireImpulse w p) * substTargetVec p (some r) x = 0
                    have htv0 : substTargetVec p (some r) x = 0 :=
                      substTargetVec_apply_of_ne p (some r) hxp_ne (fun t ht => by
                        simp only [Option.mem_def, Option.some.injEq] at ht
                        subst ht; exact hxr_ne)
                    rw [htv0, mul_zero, add_zero]
                    exact hcan.2 w (hla_sub₁ hw_la₁) x hx_u0unp
                  rw [S₁.wireImpulse_apply] at h0
                  simpa [hxp₁, hw_np₁, hw_aux] using h0
                · simp [hxp₁]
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
        have hfd₁ : Module.Finite (ZMod 2)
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
      have hu0_aux_eq : S₁.u0AuxVars = S.u0AuxVars := by
        apply Finset.Subset.antisymm
        · intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw_u0₁, hw_aux⟩
          by_cases hw_u0 : w ∈ S.u0Vars
          · exact Finset.mem_inter.mpr ⟨hw_u0, hw_aux⟩
          · exfalso
            have hw_la : w ∈ S.liveAuxVars :=
              Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw_aux, hw_u0⟩, hw_aux⟩
            have hweq : w = a₀ := Finset.mem_singleton.mp (ha₀_eq ▸ hw_la)
            subst hweq
            -- Wait: if `a₀` became `u0Vars` in `S₁`, that's ONLY possible if `a₀` only read `p`, impossible since `a₀` is not a gate!
            have hd0₁ : S₁.gateOutDeg w = 0 := (Finset.mem_filter.mp hw_u0₁).2
            rcases (S₁.gateOutDeg_eq_zero_iff w).mp hd0₁ with ⟨hch0₁, _⟩
            rcases Finset.card_pos.mp (hla_ch_pos w hw_la) with ⟨g, hgw⟩
            rcases Finset.mem_filter.mp hgw with ⟨hgv, hgl | hgr⟩
            · have hwp : w ≠ p := fun h =>
                Finset.disjoint_left.mp S.disj_params_aux hp_par (h ▸ hw_aux)
              have hm₁ : g ∈ S₁.gateChildren w := by
                refine Finset.mem_filter.mpr ⟨hgv, Or.inl ?_⟩
                dsimp [S₁, fixPairedComplement, rerouteSemiGate]
                simp [hgl, hwp]
              rw [hch0₁] at hm₁; exact Finset.notMem_empty _ hm₁
            · have hwp : w ≠ p := fun h =>
                Finset.disjoint_left.mp S.disj_params_aux hp_par (h ▸ hw_aux)
              have hm₁ : g ∈ S₁.gateChildren w := by
                refine Finset.mem_filter.mpr ⟨hgv, Or.inr ?_⟩
                dsimp [S₁, fixPairedComplement, rerouteSemiGate]
                simp [hgr, hwp]
              rw [hch0₁] at hm₁; exact Finset.notMem_empty _ hm₁
        · intro w hw
          rcases Finset.mem_inter.mp hw with ⟨hw_u0, hw_aux⟩
          exact Finset.mem_inter.mpr ⟨hu0_sub₁ hw_u0, hw_aux⟩
      have hrk0_S := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2).1
      have hunion : U ∪ S₁.u0Vars = S₁.u0Vars := Finset.union_eq_right.mpr hU_sub₁
      have hrk_u1 := S₁.rkOn_union_le U S₁.u0Vars
      rw [hunion] at hrk_u1
      have hcard_sd := Finset.card_sdiff_add_card_eq_card hU_sub₁
      have hcard_U : U.card = S.u0Vars.card + 1 := Finset.card_insert_of_notMem hr_not_u0
      have hrk_le_S : S.rk0 ≤ S.u0Vars.card := S.rk0_le_card_u0Vars
      have hk_inc : S.kFree + 1 ≤ S₁.kFree := by
        unfold kFree rk0 at *
        rw [hu0_aux_eq] at hrkU_le
        omega
      change S₁.psiPotential ∅ + 7 * ((S₁.kFree : ℤ) - (S.kFree : ℤ)) ≤
        S.psiPotential ∅ + 3 at hpsi₁
      exact hred ⟨S₁, hc₁, by omega, hmeas₁⟩

/-- **Exact Rank-Deficiency `rAct` Bound (`rAct_le_active_add_finrank_u0UnpairedImpulse`)**:
on any `S' : FairSemiCircuit n`,
`S'.rAct ≤ S'.activeUnpairedParams.card + finrank(span_{a ∈ S'.liveAuxVars} projOn S'.u0UnpairedParams (S'.wireImpulse a))`. -/
theorem rAct_le_active_add_finrank_u0UnpairedImpulse {n : ℕ} (S' : FairSemiCircuit n) :
    S'.rAct ≤
      S'.activeUnpairedParams.card +
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            (((S'.liveAuxVars.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) :
              Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
  classical
  let A_img : Finset (ℕ →₀ ZMod 2) :=
    S'.u0AuxVars.image fun b => projOn S'.u0Vars (S'.auxImpulseRow b)
  let L_img : Finset (ℕ →₀ ZMod 2) :=
    S'.liveAuxVars.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)
  let W_A := Submodule.span (ZMod 2) (A_img : Set (ℕ →₀ ZMod 2))
  let W_L := Submodule.span (ZMod 2) (L_img : Set (ℕ →₀ ZMod 2))
  have himg_sub :
      (projOn S'.u0Vars) '' ((S'.auxVars.image S'.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
        Set (ℕ →₀ ZMod 2)) ⊆
      ((A_img ∪ L_img : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
    rintro _ ⟨_, hm, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm) with ⟨w, hw_aux, rfl⟩
    by_cases hw_u0 : w ∈ S'.u0Vars
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hw_u0, hw_aux⟩)))
    · apply Finset.mem_coe.mpr (Finset.mem_union_right _ _)
      have hw_la : w ∈ S'.liveAuxVars :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw_aux, hw_u0⟩, hw_aux⟩
      have hw_np : w ∉ S'.params := fun h =>
        Finset.disjoint_left.mp S'.disj_params_aux h hw_aux
      have hproj_eq :
          projOn S'.u0Vars (S'.auxImpulseRow w) =
            projOn S'.u0UnpairedParams (S'.wireImpulse w) := by
        ext z
        rw [projOn_apply, projOn_apply]
        by_cases hzu0 : z ∈ S'.u0Vars
        · have hzw : z ≠ w := fun h => hw_u0 (h ▸ hzu0)
          rw [S'.auxImpulseRow_apply hw_aux z]
          simp only [hzu0, hzw, ↓reduceIte]
          by_cases hzp : z ∈ S'.params
          · have hz_unp : z ∈ S'.u0UnpairedParams :=
              Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨hzp, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzu0).1).2⟩,
                  hzu0⟩
            rw [S'.wireImpulse_apply]
            simp [hzp, hz_unp, hw_np, hw_aux]
          · have hz_not_unp : z ∉ S'.u0UnpairedParams := fun h =>
              hzp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).1).1
            simp [hzp, hz_not_unp]
        · have hz_not_unp : z ∉ S'.u0UnpairedParams := fun h =>
            hzu0 (Finset.mem_inter.mp h).2
          simp [hzu0, hz_not_unp]
      rw [hproj_eq]
      exact Finset.mem_image_of_mem _ hw_la
  rcases exists_subfinset_span_eq_card_le_finrank S'.u0UnpairedParams S'.liveAuxVars
      (fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a))
      (fun _ _ => ⟨_, rfl⟩) with
    ⟨E_L, _, hEL_span, hEL_card⟩
  let B_img : Finset (ℕ →₀ ZMod 2) :=
    E_L.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)
  change Submodule.span (ZMod 2) (B_img : Set (ℕ →₀ ZMod 2)) = W_L at hEL_span
  change E_L.card ≤ Module.finrank (ZMod 2) W_L at hEL_card
  have hfd_AB : Module.Finite (ZMod 2)
      (Submodule.span (ZMod 2) (((A_img ∪ B_img : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)))) :=
    Module.Finite.span_of_finite _ (Finset.finite_toSet _)
  have hrk0_le : S'.rk0 ≤ S'.u0AuxVars.card + Module.finrank (ZMod 2) W_L := by
    unfold rk0 rkOn
    rw [S'.eqRowSpace_eq_span_auxImpulseRow.1, Submodule.map_span]
    have hspan_sub :
        Submodule.span (ZMod 2)
          ((projOn S'.u0Vars) '' ((S'.auxVars.image S'.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
            Set (ℕ →₀ ZMod 2))) ≤
        Submodule.span (ZMod 2) (((A_img ∪ B_img : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) := by
      refine le_trans (Submodule.span_mono himg_sub) ?_
      rw [Finset.coe_union, Finset.coe_union, Submodule.span_union, Submodule.span_union]
      change W_A ⊔ W_L ≤ W_A ⊔ Submodule.span (ZMod 2) (B_img : Set (ℕ →₀ ZMod 2))
      rw [hEL_span]
    calc
      Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            ((projOn S'.u0Vars) '' ((S'.auxVars.image S'.auxImpulseRow : Finset (ℕ →₀ ZMod 2)) :
              Set (ℕ →₀ ZMod 2))))
          ≤ Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2)
                (((A_img ∪ B_img : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)))) :=
            Submodule.finrank_mono hspan_sub
      _ ≤ (A_img ∪ B_img).card := finrank_span_finset_le_card _
      _ ≤ A_img.card + B_img.card := Finset.card_union_le _ _
      _ ≤ S'.u0AuxVars.card + E_L.card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ S'.u0AuxVars.card + Module.finrank (ZMod 2) W_L :=
            Nat.add_le_add_left hEL_card _
  have hu0_card : S'.u0Vars.card = S'.u0UnpairedParams.card + S'.u0AuxVars.card := by
    have h1 := S'.card_u0Vars_eq
    have hc : S'.auxVars ∩ S'.u0Vars = S'.u0AuxVars := Finset.inter_comm _ _
    rw [hc] at h1; exact h1
  have hunp_part := S'.card_u0Unpaired_add_activeUnpaired
  have hkf_ract := S'.kFree_add_rAct
  have hrk_le_u0 := S'.rk0_le_card_u0Vars
  unfold kFree at hkf_ract
  dsimp only [W_L, L_img] at hrk0_le
  omega

/-- **Exact Overlap-Cancellation Identity for Deferred Multi-Specialization
(`overlap_cancellation_nonePin_card_eq`)**:
whenever a specialized circuit `T` has `T.gateVars = S.gateVars` and a set `W_none` of base wires
such that every gate `g ∈ S.gateVars` (with no `none` pins and `left ≠ right` in `S`) has
`(T.gates g).left = none ↔ ∃ w ∈ W_none, (S.gates g).left = some w` and
`(T.gates g).right = none ↔ ∃ w ∈ W_none, (S.gates g).right = some w`, setting
`K_pin := W_none.biUnion S.gateChildren` and
`M₀_in := S.gateVars.filter (fun g => (T.gates g).left = none ∧ (T.gates g).right = none)` gives:
1. `M₀_in ⊆ K_pin`, every `g ∈ M₀_in` is minimal in `T` and constant `(T.gates g).op 0 0`, and
2. `M₀_in.card + K_pin.card = ∑ w ∈ W_none, (S.gateChildren w).card`, so for any external
   `M₀_ext ⊆ K_pin \ M₀_in`, `(M₀_in ∪ M₀_ext)` satisfies
   `2 * (M₀_in ∪ M₀_ext).card + (K_pin \ (M₀_in ∪ M₀_ext)).card = M₀_ext.card + ∑ w ∈ W_none, (S.gateChildren w).card`. -/
theorem overlap_cancellation_nonePin_card_eq {n : ℕ}
    (S T : FairSemiCircuit n)
    (hgv : T.gateVars = S.gateVars)
    (_hno_none_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none)
    (hno_dup_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ (S.gates g).right)
    (W_none : Finset ℕ)
    (hl_none : ∀ g ∈ S.gateVars,
      ((T.gates g).left = none ↔ ∃ w ∈ W_none, (S.gates g).left = some w))
    (hr_none : ∀ g ∈ S.gateVars,
      ((T.gates g).right = none ↔ ∃ w ∈ W_none, (S.gates g).right = some w)) :
    let K_pin := W_none.biUnion S.gateChildren
    let M₀_in := S.gateVars.filter fun g => (T.gates g).left = none ∧ (T.gates g).right = none
    M₀_in ⊆ K_pin ∧
    (∀ g ∈ M₀_in,
      ((∀ u ∈ T.gateVars, (T.gates g).left ≠ some u) ∧
        (∀ u ∈ T.gateVars, (T.gates g).right ≠ some u)) ∧
      ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ) ∧
    M₀_in.card + K_pin.card = (∑ w ∈ W_none, (S.gateChildren w).card) ∧
    ∀ M₀_ext : Finset ℕ, M₀_ext ⊆ K_pin \ M₀_in →
      2 * (M₀_in ∪ M₀_ext).card + (K_pin \ (M₀_in ∪ M₀_ext)).card =
        M₀_ext.card + ∑ w ∈ W_none, (S.gateChildren w).card := by
  classical
  intro K_pin M₀_in
  have hKpin_sub : K_pin ⊆ S.gateVars := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨w, _, hgw⟩
    exact (Finset.mem_filter.mp hgw).1
  have hM₀_sub : M₀_in ⊆ K_pin := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_gv, hgl, _⟩
    rcases (hl_none g hg_gv).mp hgl with ⟨w, hwW, hlw⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_filter.mpr ⟨hg_gv, Or.inl hlw⟩⟩
  have hM₀_prop : ∀ g ∈ M₀_in,
      ((∀ u ∈ T.gateVars, (T.gates g).left ≠ some u) ∧
        (∀ u ∈ T.gateVars, (T.gates g).right ≠ some u)) ∧
      ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ := by
    intro g hg
    rcases Finset.mem_filter.mp hg with ⟨hg_gv, hgl, hgr⟩
    refine ⟨⟨fun _ _ => by simp [hgl], fun _ _ => by simp [hgr]⟩,
      (T.gates g).op 0 0, fun u _ => ?_⟩
    rw [T.evalVar_gate u (hgv.symm ▸ hg_gv), hgl, hgr]
    rfl
  have hsum_eq : M₀_in.card + K_pin.card = ∑ w ∈ W_none, (S.gateChildren w).card := by
    have hch_sub : ∀ w ∈ W_none, S.gateChildren w ⊆ K_pin := fun w hw =>
      Finset.subset_biUnion_of_mem S.gateChildren hw
    have hfiber : ∀ g ∈ K_pin,
        (W_none.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w).card =
          if g ∈ M₀_in then 2 else 1 := by
      intro g hgK
      have hg_gv : g ∈ S.gateVars := hKpin_sub hgK
      by_cases hgM : g ∈ M₀_in
      · simp only [hgM, ↓reduceIte]
        rcases Finset.mem_filter.mp hgM with ⟨_, hgl0, hgr0⟩
        rcases (hl_none g hg_gv).mp hgl0 with ⟨wL, hwL, hlwL⟩
        rcases (hr_none g hg_gv).mp hgr0 with ⟨wR, hwR, hrwR⟩
        have hne : wL ≠ wR := fun h => hno_dup_S g hg_gv (hlwL.trans (h ▸ hrwR.symm))
        have hfilt :
            (W_none.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w) =
              ({wL, wR} : Finset ℕ) := by
          ext w
          simp only [Finset.mem_filter, hlwL, hrwR, Option.some.injEq, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hwL, Or.inl rfl⟩
            · exact ⟨hwR, Or.inr rfl⟩
        rw [hfilt, Finset.card_pair hne]
      · simp only [hgM, ↓reduceIte]
        rcases Finset.mem_biUnion.mp hgK with ⟨w₀, hw₀W, hgw₀⟩
        rcases (Finset.mem_filter.mp hgw₀).2 with hlw₀ | hrw₀
        · have hr_not : ∀ w ∈ W_none, (S.gates g).right ≠ some w := by
            intro w hw hrw
            apply hgM
            exact Finset.mem_filter.mpr ⟨hg_gv,
              (hl_none g hg_gv).mpr ⟨w₀, hw₀W, hlw₀⟩,
              (hr_none g hg_gv).mpr ⟨w, hw, hrw⟩⟩
          have hfilt :
              (W_none.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w) =
                ({w₀} : Finset ℕ) := by
            ext w
            simp only [Finset.mem_filter, hlw₀, Option.some.injEq, Finset.mem_singleton]
            constructor
            · rintro ⟨hwW, rfl | hrw⟩
              · rfl
              · exact (hr_not w hwW hrw).elim
            · rintro rfl
              exact ⟨hw₀W, Or.inl rfl⟩
          rw [hfilt, Finset.card_singleton]
        · have hl_not : ∀ w ∈ W_none, (S.gates g).left ≠ some w := by
            intro w hw hlw
            apply hgM
            exact Finset.mem_filter.mpr ⟨hg_gv,
              (hl_none g hg_gv).mpr ⟨w, hw, hlw⟩,
              (hr_none g hg_gv).mpr ⟨w₀, hw₀W, hrw₀⟩⟩
          have hfilt :
              (W_none.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w) =
                ({w₀} : Finset ℕ) := by
            ext w
            simp only [Finset.mem_filter, hrw₀, Option.some.injEq, Finset.mem_singleton]
            constructor
            · rintro ⟨hwW, hlw | rfl⟩
              · exact (hl_not w hwW hlw).elim
              · rfl
            · rintro rfl
              exact ⟨hw₀W, Or.inr rfl⟩
          rw [hfilt, Finset.card_singleton]
    have h1 :
        (∑ w ∈ W_none, (S.gateChildren w).card) =
          ∑ g ∈ K_pin, if g ∈ M₀_in then 2 else 1 := by
      calc
        (∑ w ∈ W_none, (S.gateChildren w).card)
            = ∑ w ∈ W_none, ∑ g ∈ K_pin,
                if (S.gates g).left = some w ∨ (S.gates g).right = some w then 1 else 0 := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have hsub_eq : K_pin.filter
                  (fun g => (S.gates g).left = some w ∨ (S.gates g).right = some w) =
                  S.gateChildren w := by
                ext g
                simp only [Finset.mem_filter, gateChildren]
                constructor
                · rintro ⟨hgK, hlr⟩; exact ⟨hKpin_sub hgK, hlr⟩
                · rintro ⟨hgv', hlr⟩
                  exact ⟨hch_sub w hw (Finset.mem_filter.mpr ⟨hgv', hlr⟩), hlr⟩
              rw [← hsub_eq, Finset.card_filter]
        _ = ∑ g ∈ K_pin, ∑ w ∈ W_none,
              if (S.gates g).left = some w ∨ (S.gates g).right = some w then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ g ∈ K_pin,
              (W_none.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w).card := by
              refine Finset.sum_congr rfl fun g _ => ?_
              rw [Finset.card_filter]
        _ = ∑ g ∈ K_pin, if g ∈ M₀_in then 2 else 1 := Finset.sum_congr rfl hfiber
    have hdisj_part : Disjoint M₀_in (K_pin \ M₀_in) := Finset.disjoint_sdiff
    have hun_part : M₀_in ∪ (K_pin \ M₀_in) = K_pin := Finset.union_sdiff_of_subset hM₀_sub
    rw [← hun_part, Finset.sum_union hdisj_part] at h1
    have hs1 : (∑ g ∈ M₀_in, if g ∈ M₀_in then 2 else 1) = 2 * M₀_in.card := by
      calc (∑ g ∈ M₀_in, if g ∈ M₀_in then 2 else 1)
          = ∑ _g ∈ M₀_in, 2 := Finset.sum_congr rfl fun g hg => by simp [hg]
        _ = 2 * M₀_in.card := by simp [Nat.mul_comm]
    have hs2 : (∑ g ∈ K_pin \ M₀_in, if g ∈ M₀_in then 2 else 1) = (K_pin \ M₀_in).card := by
      calc (∑ g ∈ K_pin \ M₀_in, if g ∈ M₀_in then 2 else 1)
          = ∑ _g ∈ K_pin \ M₀_in, 1 :=
            Finset.sum_congr rfl fun g hg => by simp [(Finset.mem_sdiff.mp hg).2]
        _ = (K_pin \ M₀_in).card := by simp
    rw [hs1, hs2] at h1
    have hsd := Finset.card_sdiff_add_card_eq_card hM₀_sub
    omega
  refine ⟨hM₀_sub, hM₀_prop, hsum_eq, fun M₀_ext hExt_sub => ?_⟩
  have hdisj_ext : Disjoint M₀_in M₀_ext :=
    Finset.disjoint_of_subset_right hExt_sub Finset.disjoint_sdiff
  have hun_sub : M₀_in ∪ M₀_ext ⊆ K_pin :=
    Finset.union_subset hM₀_sub (Finset.Subset.trans hExt_sub Finset.sdiff_subset)
  have hcard_u : (M₀_in ∪ M₀_ext).card = M₀_in.card + M₀_ext.card :=
    Finset.card_union_of_disjoint hdisj_ext
  have hsd_u := Finset.card_sdiff_add_card_eq_card hun_sub
  omega

/-! ## Section F: Zero-Cost Unpaired Swap, Dead-Gate & Zero-Impulse Cascades, and Multi-Specialization Engine -/

/-- **Full-Canonical Preservation under Unpaired-Bearing Auxiliary Swap
(`swapLiveAuxToActiveUnpaired_fullCanonical`)**:
whenever `S` is `IsFullCanonicalEmptyBank f` and a live wire `w ∈ S.liveVars` has
`projOn S.unpairedParams (S.wireImpulse w) ≠ 0`, there exists `S₁ : FairSemiCircuit n` with
`S₁.ComputesOnPairs f`, `S₁.IsFullCanonicalEmptyBank f`, `S₁.psiPotential ∅ = S.psiPotential ∅`,
`S₁.fullMeasure = S.fullMeasure`, `S₁.effDim = S.effDim`, `S₁.pairedVars = S.pairedVars`,
`S₁.partner = S.partner`, `S₁.gateVars = S.gateVars`, `S₁.gates = S.gates`,
`S₁.output = S.output`, `S₁.liveVars = S.liveVars`, `S₁.u0Vars = S.u0Vars`, and
`w ∈ S₁.activeUnpairedParams` (furthermore preserving `x₀ ∈ S₁.activeUnpairedParams` for any
`x₀ ∈ S.activeUnpairedParams` whenever `∃ x ∈ S.activeUnpairedParams.erase x₀, S.wireImpulse w x = 1`). -/
theorem swapLiveAuxToActiveUnpaired_fullCanonical {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hcan : S.IsFullCanonicalEmptyBank f)
    {w : ℕ} (hw_live : w ∈ S.liveVars)
    (hw_unp : projOn S.unpairedParams (S.wireImpulse w) ≠ 0) :
    ∃ S₁ : FairSemiCircuit n,
      S₁.ComputesOnPairs f ∧
      S₁.IsFullCanonicalEmptyBank f ∧
      S₁.psiPotential ∅ = S.psiPotential ∅ ∧
      S₁.fullMeasure = S.fullMeasure ∧
      S₁.effDim = S.effDim ∧
      S₁.pairedVars = S.pairedVars ∧
      S₁.partner = S.partner ∧
      S₁.gateVars = S.gateVars ∧
      S₁.gates = S.gates ∧
      S₁.output = S.output ∧
      S₁.liveVars = S.liveVars ∧
      S₁.u0Vars = S.u0Vars ∧
      w ∈ S₁.activeUnpairedParams := by
  classical
  have hw_base : w ∈ S.baseVars := (Finset.mem_sdiff.mp hw_live).1
  have hw_nu0 : w ∉ S.u0Vars := (Finset.mem_sdiff.mp hw_live).2
  by_cases hwp : w ∈ S.params
  · have hw_npv : w ∉ S.pairedVars := by
      intro hpv
      apply hw_unp
      ext z; rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hzu : z ∈ S.unpairedParams
      · have hzw : z ≠ w := fun h => (Finset.mem_sdiff.mp hzu).2 (h ▸ hpv)
        rw [S.wireImpulse_apply]
        simp [hzu, (Finset.mem_sdiff.mp hzu).1, hwp, hzw]
      · simp [hzu]
    exact ⟨S, hcomp, hcan, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwp, hw_npv⟩, hw_nu0⟩⟩
  · have hw_aux : w ∈ S.auxVars := by
      rcases Finset.mem_union.mp hw_base with hp | ha
      · exact (hwp hp).elim
      · exact ha
    have hw_la : w ∈ S.liveAuxVars := Finset.mem_inter.mpr ⟨hw_live, hw_aux⟩
    have hex_x : ∃ x ∈ S.unpairedParams, S.wireImpulse w x = 1 := by
      by_contra hno; push Not at hno; apply hw_unp
      ext z; rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hzu : z ∈ S.unpairedParams
      · simp only [hzu, ↓reduceIte]
        rcases zmod_two_eq_zero_or_one (S.wireImpulse w z) with h0 | h1
        · exact h0
        · exact (hno z hzu h1).elim
      · simp [hzu]
    rcases hex_x with ⟨x, hx_unp, hwx1⟩
    have hx_nu0 : x ∉ S.u0Vars := fun hu0 => by
      have h0 := hcan.2 w hw_la x (Finset.mem_inter.mpr ⟨hx_unp, hu0⟩)
      rw [hwx1] at h0; exact one_ne_zero h0
    have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp hx_unp).1
    have hx_live : x ∈ S.liveVars :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx_par, hx_nu0⟩
    have hhom : S.homImpulse x w = 1 := by
      have h := hwx1
      rw [S.wireImpulse_apply] at h
      simpa [hx_par, hwp, hw_aux] using h
    let S₁ := S.swapParamAux x w hx_unp hw_aux hhom
    have hspec₁ := S.swapParamAux_spec hcomp x w hx_unp hw_aux hhom
    rcases S.swapParamAux_psi_eq ∅ hcomp x w hx_unp hw_aux hhom with
      ⟨hc₁, _, hpsi₁, hmeas₁⟩
    have hu0_live := S.u0Vars_swapParamAux x w hx_unp hw_aux hhom
    have hu0₁ : S₁.u0Vars = S.u0Vars := hu0_live.1
    have hlive₁ : S₁.liveVars = S.liveVars := hu0_live.2
    have hred₁ : S₁.IsEmptyBankReduced f :=
      IsEmptyBankReduced.of_le hcan.1.1 (le_of_eq hpsi₁) (le_of_eq hmeas₁)
    have hbase₁ : S₁.baseVars = S.baseVars := by
      ext z
      simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
      by_cases hzx : z = x
      · subst hzx; simp [hx_par]
      · by_cases hzw : z = w
        · subst hzw; simp [hw_aux]
        · simp [hzx, hzw]
    -- Relate `S₁.wireImpulse z` to `S.wireImpulse z` via `hspec₁`:
    have himp_rel : ∀ z ∈ S.baseVars, ∀ q ∈ S₁.params,
        S₁.wireImpulse z q =
          if q = w then S.wireImpulse z x
          else S.wireImpulse z q + S.wireImpulse z x * S.wireImpulse w q := by
      intro z hz q hq₁
      have hz₁ : z ∈ S₁.baseVars := hbase₁.symm ▸ hz
      have hz_all : z ∈ S.params ∪ S.auxVars ∪ S.gateVars := Finset.mem_union_left _ hz
      let uq : ℕ → ZMod 2 := fun t => if t = q then 1 else 0
      have hev_q := hspec₁.2.2.2.2.2.2.2 uq z hz_all
      have hev_0 := hspec₁.2.2.2.2.2.2.2 0 z hz_all
      rw [S₁.evalVar_eq_evalVar_zero_add_sum_wireImpulse hz₁ uq] at hev_q
      have hsum₁ : (∑ r ∈ S₁.params, uq r * S₁.wireImpulse z r) = S₁.wireImpulse z q := by
        rw [Finset.sum_eq_single q]
        · simp [uq]
        · intro r _ hrq; simp [uq, hrq]
        · intro hnot; exact (hnot hq₁).elim
      rw [hsum₁, hev_0] at hev_q
      rw [S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hz (S.swapParamAuxBackMap x w uq),
        S.evalVar_eq_evalVar_zero_add_sum_wireImpulse hz (S.swapParamAuxBackMap x w 0)] at hev_q
      have hdiff : S₁.wireImpulse z q =
          ∑ r ∈ S.params,
            (S.swapParamAuxBackMap x w uq r + S.swapParamAuxBackMap x w 0 r) *
              S.wireImpulse z r := by
        have hadd := congrArg (fun t => S.evalVar 0 z +
          (∑ r ∈ S.params, S.swapParamAuxBackMap x w 0 r * S.wireImpulse z r) + t) hev_q
        have hcancel_l :
            ∀ a b c : ZMod 2, a + b + (a + b + c) = c := by
          intro a b c
          calc a + b + (a + b + c) = (a + a) + (b + b) + c := by ring
            _ = c := by rw [zmod_two_add_self, zmod_two_add_self]; ring
        have hcancel_r :
            ∀ a b c : ZMod 2, a + b + (a + c) = b + c := by
          intro a b c
          calc a + b + (a + c) = (a + a) + b + c := by ring
            _ = b + c := by rw [zmod_two_add_self, zero_add]
        rw [hcancel_l, hcancel_r, ← Finset.sum_add_distrib] at hadd
        refine hadd.trans (Finset.sum_congr rfl fun r _ => ?_)
        ring
      rw [hdiff]
      dsimp [S₁, swapParamAux] at hq₁
      rcases Finset.mem_insert.mp hq₁ with hqw_eq | hq_er
      · simp only [hqw_eq, ↓reduceIte]
        rw [Finset.sum_eq_single x]
        · have hbx : S.swapParamAuxBackMap x w uq x + S.swapParamAuxBackMap x w 0 x = 1 := by
            have hsum0 : (∑ r ∈ S.params.erase x, uq r * S.homImpulse r w) = 0 := by
              refine Finset.sum_eq_zero fun r hr => ?_
              have hrq : r ≠ q := by
                rw [hqw_eq]
                exact fun h => hwp (Finset.erase_subset x S.params (h ▸ hr))
              simp [uq, hrq]
            dsimp [swapParamAuxBackMap]
            rw [hsum0]
            simp only [↓reduceIte, uq, hqw_eq, zero_mul, Finset.sum_const_zero, add_zero]
            calc S.solveAux 0 w + 1 + S.solveAux 0 w
                = (S.solveAux 0 w + S.solveAux 0 w) + 1 := by ring
              _ = 1 := by rw [zmod_two_add_self, zero_add]
          rw [hbx, one_mul]
        · intro r hr hrx
          have hrq : r ≠ q := by
            rw [hqw_eq]
            exact fun h => hwp (h ▸ hr)
          dsimp [swapParamAuxBackMap]
          simp [hr, hrx, uq, hrq]
        · intro hnot; exact (hnot hx_par).elim
      · rcases Finset.mem_erase.mp hq_er with ⟨hqx, hq_par⟩
        have hqw : q ≠ w := fun h => hwp (h ▸ hq_par)
        have hwq : w ≠ q := Ne.symm hqw
        simp only [hqw, ↓reduceIte]
        have hhom_qw : S.homImpulse q w = S.wireImpulse w q := by
          rw [S.wireImpulse_apply]
          simp [hq_par, hwp, hw_aux]
        rw [← Finset.add_sum_erase S.params
          (fun r => (S.swapParamAuxBackMap x w uq r + S.swapParamAuxBackMap x w 0 r) *
            S.wireImpulse z r) hx_par]
        have hbx : S.swapParamAuxBackMap x w uq x + S.swapParamAuxBackMap x w 0 x =
            S.wireImpulse w q := by
          have hsum_q : (∑ r ∈ S.params.erase x, uq r * S.homImpulse r w) =
              S.homImpulse q w := by
            rw [Finset.sum_eq_single q]
            · simp [uq]
            · intro r _ hrq; simp [uq, hrq]
            · intro hnot; exact (hnot hq_er).elim
          dsimp [swapParamAuxBackMap]
          rw [hsum_q]
          simp only [↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero, uq, hwq, hhom_qw]
          calc S.solveAux 0 w + S.wireImpulse w q + S.solveAux 0 w
              = (S.solveAux 0 w + S.solveAux 0 w) + S.wireImpulse w q := by ring
            _ = S.wireImpulse w q := by rw [zmod_two_add_self, zero_add]
        have hrest : (∑ r ∈ S.params.erase x,
            (S.swapParamAuxBackMap x w uq r + S.swapParamAuxBackMap x w 0 r) *
              S.wireImpulse z r) = S.wireImpulse z q := by
          rw [Finset.sum_eq_single q]
          · dsimp [swapParamAuxBackMap]
            simp [hq_par, hqx, uq]
          · intro r hr hrq
            rcases Finset.mem_erase.mp hr with ⟨hrx, hr_par⟩
            dsimp [swapParamAuxBackMap]
            simp [hr_par, hrx, uq, hrq]
          · intro hnot; exact (hnot hq_er).elim
        rw [hbx, hrest]
        ring
    -- Deduce `S₁.wireImpulse` injectivity & non-vanishing on `S₁.liveVars = S.liveVars`:
    have himp_map_inj : ∀ z₁ ∈ S.baseVars, ∀ z₂ ∈ S.baseVars,
        S₁.wireImpulse z₁ = S₁.wireImpulse z₂ → S.wireImpulse z₁ = S.wireImpulse z₂ := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have hw_in_p₁ : w ∈ S₁.params := Finset.mem_insert_self w _
      have h_at_w := congrArg (fun f : ℕ →₀ ZMod 2 => f w) hEq
      rw [himp_rel z₁ hz₁ w hw_in_p₁, himp_rel z₂ hz₂ w hw_in_p₁] at h_at_w
      simp only [↓reduceIte] at h_at_w
      ext q
      by_cases hqp : q ∈ S.params
      · by_cases hqx : q = x
        · exact hqx ▸ h_at_w
        · have hq₁ : q ∈ S₁.params :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqx, hqp⟩)
          have hqw : q ≠ w := fun h => hwp (h ▸ hqp)
          have h_at_q := congrArg (fun f : ℕ →₀ ZMod 2 => f q) hEq
          rw [himp_rel z₁ hz₁ q hq₁, himp_rel z₂ hz₂ q hq₁] at h_at_q
          simp only [hqw, ↓reduceIte, h_at_w] at h_at_q
          have hadd := congrArg (fun t => t + S.wireImpulse z₂ x * S.wireImpulse w q) h_at_q
          rw [add_assoc, zmod_two_add_self, add_zero, add_assoc, zmod_two_add_self, add_zero] at hadd
          exact hadd
      · rw [S.wireImpulse_apply, S.wireImpulse_apply]
        simp [hqp]
    have hno_zero₁ : ∀ v ∈ S₁.liveVars, S₁.wireImpulse v ≠ 0 := by
      intro v hv h0
      have hvS : v ∈ S.liveVars := hlive₁ ▸ hv
      have hvb : v ∈ S.baseVars := (Finset.mem_sdiff.mp hvS).1
      apply hcan.1.2.1 v hvS
      ext q
      by_cases hqp : q ∈ S.params
      · by_cases hqx : q = x
        · subst hqx
          have hw_p₁ : w ∈ S₁.params := Finset.mem_insert_self w _
          have h1 : S₁.wireImpulse v w = 0 := by rw [h0]; rfl
          rw [himp_rel v hvb w hw_p₁] at h1
          simpa using h1
        · have hq₁ : q ∈ S₁.params :=
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqx, hqp⟩)
          have hqw : q ≠ w := fun h => hwp (h ▸ hqp)
          have h1 : S₁.wireImpulse v q = 0 := by rw [h0]; rfl
          have h2 : S₁.wireImpulse v w = 0 := by rw [h0]; rfl
          rw [himp_rel v hvb w (Finset.mem_insert_self w _)] at h2
          simp only [↓reduceIte] at h2
          rw [himp_rel v hvb q hq₁] at h1
          simp only [hqw, ↓reduceIte, h2, zero_mul, add_zero] at h1
          simpa using h1
      · rw [S.wireImpulse_apply]; simp [hqp]
    have hinj₁ : ∀ v₁ ∈ S₁.liveVars, ∀ v₂ ∈ S₁.liveVars,
        S₁.wireImpulse v₁ = S₁.wireImpulse v₂ → v₁ = v₂ := by
      intro v₁ hv₁ v₂ hv₂ hEq
      have hv₁S : v₁ ∈ S.liveVars := hlive₁ ▸ hv₁
      have hv₂S : v₂ ∈ S.liveVars := hlive₁ ▸ hv₂
      exact hcan.1.2.2.1 v₁ hv₁S v₂ hv₂S
        (himp_map_inj v₁ (Finset.mem_sdiff.mp hv₁S).1 v₂ (Finset.mem_sdiff.mp hv₂S).1 hEq)
    have hsupp2₁ : ∀ a ∈ S₁.liveVars ∩ S₁.auxVars, 2 ≤ (S₁.wireImpulse a).support.card := by
      intro a ha
      rcases Finset.mem_inter.mp ha with ⟨ha_l₁, ha_a₁⟩
      have ha_np₁ : a ∉ S₁.params := fun h =>
        Finset.disjoint_left.mp S₁.disj_params_aux h ha_a₁
      have hne0 := hno_zero₁ a ha_l₁
      have hpos : 1 ≤ (S₁.wireImpulse a).support.card :=
        Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne0)
      by_contra hlt2
      have hcard1 : (S₁.wireImpulse a).support.card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard1 with ⟨q₀, hq₀_eq⟩
      have hq₀_mem : q₀ ∈ (S₁.wireImpulse a).support := by rw [hq₀_eq]; simp
      have hq₀_ne0 := Finsupp.mem_support_iff.mp hq₀_mem
      have hq₀_par₁ : q₀ ∈ S₁.params := by
        by_contra hnot
        apply hq₀_ne0
        rw [S₁.wireImpulse_apply]; simp [hnot]
      -- `q₀` cannot be in `S₁.u0Vars` (let's verify `S₁.wireImpulse a z = 0` on `S₁.u0UnpairedParams` first!):
      have ha_lS : a ∈ S.liveVars := hlive₁ ▸ ha_l₁
      have ha_bS : a ∈ S.baseVars := (Finset.mem_sdiff.mp ha_lS).1
      have hq₀_live₁ : q₀ ∈ S₁.liveVars := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hq₀_par₁, fun hqu0 => ?_⟩
        have hqu0S : q₀ ∈ S.u0Vars := hu0₁ ▸ hqu0
        have hqw : q₀ ≠ w := fun h => hw_nu0 (h ▸ hqu0S)
        have hqpS : q₀ ∈ S.params := by
          dsimp [S₁, swapParamAux] at hq₀_par₁
          rcases Finset.mem_insert.mp hq₀_par₁ with rfl | her
          · exact (hqw rfl).elim
          · exact (Finset.mem_erase.mp her).2
        have hq_u0unp : q₀ ∈ S.u0UnpairedParams :=
          Finset.mem_inter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hqpS, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hqu0S).1).2⟩,
              hqu0S⟩
        have h0w : S.wireImpulse w q₀ = 0 := hcan.2 w hw_la q₀ hq_u0unp
        have h0a : S.wireImpulse a q₀ = 0 := by
          by_cases hax : a = x
          · subst hax
            rw [S.wireImpulse_apply]
            have hqx : q₀ ≠ a := fun h => hx_nu0 (h ▸ hqu0S)
            simp [hqpS, hx_par, hqx]
          · have ha_aS : a ∈ S.auxVars := by
              dsimp [S₁, swapParamAux] at ha_a₁
              rcases Finset.mem_insert.mp ha_a₁ with rfl | her
              · exact (hax rfl).elim
              · exact (Finset.mem_erase.mp her).2
            exact hcan.2 a (Finset.mem_inter.mpr ⟨ha_lS, ha_aS⟩) q₀ hq_u0unp
        have h1 := himp_rel a ha_bS q₀ hq₀_par₁
        simp only [hqw, ↓reduceIte, h0a, h0w, mul_zero, add_zero] at h1
        exact hq₀_ne0 h1
      -- Then `S₁.wireImpulse a = Finsupp.single q₀ 1 = S₁.wireImpulse q₀`, contradicting `hinj₁`!
      have heq_imp : S₁.wireImpulse a = S₁.wireImpulse q₀ := by
        ext z
        by_cases hzq : z = q₀
        · subst hzq
          have h1 : S₁.wireImpulse a z = 1 := by
            rcases zmod_two_eq_zero_or_one (S₁.wireImpulse a z) with h0 | h1
            · exact (hq₀_ne0 h0).elim
            · exact h1
          rw [h1, S₁.wireImpulse_apply]
          simp [hq₀_par₁]
        · have hz_not : z ∉ (S₁.wireImpulse a).support := by
            rw [hq₀_eq]; simp [hzq]
          rw [Finsupp.notMem_support_iff.mp hz_not, S₁.wireImpulse_apply]
          by_cases hzp₁ : z ∈ S₁.params
          · simp [hzp₁, hq₀_par₁, hzq]
          · simp [hzp₁]
      exact ha_np₁ ((hinj₁ a ha_l₁ q₀ hq₀_live₁ heq_imp) ▸ hq₀_par₁)
    have hswap0₁ : ∀ a ∈ S₁.liveAuxVars, ∀ z ∈ S₁.u0UnpairedParams, S₁.wireImpulse a z = 0 := by
      intro a ha z hz
      rcases Finset.mem_inter.mp ha with ⟨ha_l₁, ha_a₁⟩
      rcases Finset.mem_inter.mp hz with ⟨hz_unp₁, hz_u0₁⟩
      have hz_par₁ : z ∈ S₁.params := (Finset.mem_sdiff.mp hz_unp₁).1
      have hz_u0S : z ∈ S.u0Vars := hu0₁ ▸ hz_u0₁
      have hzw : z ≠ w := fun h => hw_nu0 (h ▸ hz_u0S)
      have hz_parS : z ∈ S.params := by
        dsimp [S₁, swapParamAux] at hz_par₁
        rcases Finset.mem_insert.mp hz_par₁ with rfl | her
        · exact (hzw rfl).elim
        · exact (Finset.mem_erase.mp her).2
      have hz_u0unp : z ∈ S.u0UnpairedParams :=
        Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hz_parS, (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz_u0S).1).2⟩,
            hz_u0S⟩
      have ha_lS : a ∈ S.liveVars := hlive₁ ▸ ha_l₁
      have ha_bS : a ∈ S.baseVars := (Finset.mem_sdiff.mp ha_lS).1
      rw [himp_rel a ha_bS z hz_par₁]
      simp only [hzw, ↓reduceIte, hcan.2 w hw_la z hz_u0unp, mul_zero, add_zero]
      by_cases hax : a = x
      · subst hax
        have hzx : z ≠ a := fun h => hx_nu0 (h ▸ hz_u0S)
        rw [S.wireImpulse_apply]
        simp [hz_parS, hx_par, hzx]
      · have ha_aS : a ∈ S.auxVars := by
          dsimp [S₁, swapParamAux] at ha_a₁
          rcases Finset.mem_insert.mp ha_a₁ with rfl | her
          · exact (hax rfl).elim
          · exact (Finset.mem_erase.mp her).2
        exact hcan.2 a (Finset.mem_inter.mpr ⟨ha_lS, ha_aS⟩) z hz_u0unp
    have hw_act₁ : w ∈ S₁.activeUnpairedParams := by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self w _, ?_⟩, ?_⟩
      · intro hpv
        exact hwp (S.paired_sub hpv)
      · rw [hu0₁]; exact hw_nu0
    exact ⟨S₁, hc₁, ⟨⟨hred₁, hno_zero₁, hinj₁, hsupp2₁⟩, hswap0₁⟩,
      hpsi₁, hmeas₁, hspec₁.2.2.2.1, rfl, rfl, rfl, rfl, rfl, hlive₁, hu0₁, hw_act₁⟩

/-- **All-Affine or `none`-Pin Gate Rejection at `d + 1 ≤ T.effDim`
(`false_of_all_gates_affine_or_nonePin_of_effDim_gt`)**:
if `T` computes a dimension-`d` affine disperser `f` on `Z(P)` at `d + 1 ≤ T.effDim`, it is
impossible for every gate `g ∈ T.gateVars` to satisfy
`anfQuad (T.gates g).op = 0 ∨ (T.gates g).left = none ∨ (T.gates g).right = none`. -/
theorem false_of_all_gates_affine_or_nonePin_of_effDim_gt {n d : ℕ} (T : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : T.ComputesOnPairs f)
    (heff : d + 1 ≤ T.effDim)
    (hall : ∀ g ∈ T.gateVars,
      anfQuad (T.gates g).op = 0 ∨
      (T.gates g).left = none ∨
      (T.gates g).right = none) :
    False := by
  let T' : FairSemiCircuit n :=
    { T with
      gates := fun g =>
        if (T.gates g).left = none then
          { op := fun _ b => (T.gates g).op 0 b
            left := none
            right := (T.gates g).right }
        else if (T.gates g).right = none then
          { op := fun a _ => (T.gates g).op a 0
            left := (T.gates g).left
            right := none }
        else T.gates g
      gate_left_valid := by
        intro g hg v hv
        by_cases hl : (T.gates g).left = none
        · simp [hl] at hv
        · by_cases hr : (T.gates g).right = none
          · simp only [hl, hr, ↓reduceIte] at hv
            exact T.gate_left_valid g hg v hv
          · simp only [hl, hr, ↓reduceIte] at hv
            exact T.gate_left_valid g hg v hv
      gate_right_valid := by
        intro g hg v hv
        by_cases hl : (T.gates g).left = none
        · simp only [hl, ↓reduceIte] at hv
          exact T.gate_right_valid g hg v hv
        · by_cases hr : (T.gates g).right = none
          · simp [hl, hr] at hv
          · simp only [hl, hr, ↓reduceIte] at hv
            exact T.gate_right_valid g hg v hv }
  have hsolve' : ∀ u : ℕ → ZMod 2, T'.solveAux u = T.solveAux u := fun u => by
    symm
    exact T'.solveAux_unique u (T.solveAux u) (T.solveAux_spec u).1 (T.solveAux_spec u).2
  have hbase_eq : ∀ (u : ℕ → ZMod 2) (v : ℕ), v ∈ T.params ∪ T.auxVars →
      T'.evalVar u v = T.evalVar u v := by
    intro u v hv
    rcases Finset.mem_union.mp hv with hvp | hva
    · rw [T'.evalVar_param u hvp, T.evalVar_param u hvp]
    · rw [T'.evalVar_aux u hva, T.evalVar_aux u hva, hsolve' u]
  have hgate_eq : ∀ (u : ℕ → ZMod 2) (h z : ℕ), z ∈ T.gateVars → T.topo z = h →
      T'.evalVar u z = T.evalVar u z := by
    intro u h
    induction h using Nat.strong_induction_on with
    | h h ih =>
      intro z hzg htop
      have hpin : ∀ (pin : Option ℕ),
          (∀ w ∈ pin, w ∈ T.params ∪ T.auxVars ∪ T.gateVars ∧
            (w ∈ T.gateVars → T.topo w < T.topo z)) →
          T'.evalOpt u pin = T.evalOpt u pin := by
        intro pin hval
        cases hpo : pin with
        | none => rfl
        | some w =>
            dsimp [evalOpt]
            rcases Finset.mem_union.mp (hval w hpo).1 with hwb | hwg
            · exact hbase_eq u w hwb
            · exact ih (T.topo w) (htop ▸ (hval w hpo).2 hwg) w hwg rfl
      rw [T'.evalVar_gate u hzg, T.evalVar_gate u hzg]
      by_cases hl : (T.gates z).left = none
      · have hgz : T'.gates z =
            { op := fun _ b => (T.gates z).op 0 b, left := none, right := (T.gates z).right } := by
          dsimp [T']; simp [hl]
        rw [hgz]
        change (T.gates z).op 0 (T'.evalOpt u (T.gates z).right) =
          (T.gates z).op (T.evalOpt u (T.gates z).left) (T.evalOpt u (T.gates z).right)
        rw [hpin _ (T.gate_right_valid z hzg), hl]
        rfl
      · by_cases hr : (T.gates z).right = none
        · have hgz : T'.gates z =
              { op := fun a _ => (T.gates z).op a 0, left := (T.gates z).left, right := none } := by
            dsimp [T']; simp [hl, hr]
          rw [hgz]
          change (T.gates z).op (T'.evalOpt u (T.gates z).left) 0 =
            (T.gates z).op (T.evalOpt u (T.gates z).left) (T.evalOpt u (T.gates z).right)
          rw [hpin _ (T.gate_left_valid z hzg), hr]
          rfl
        · have hgz : T'.gates z = T.gates z := by dsimp [T']; simp [hl, hr]
          rw [hgz, hpin _ (T.gate_left_valid z hzg), hpin _ (T.gate_right_valid z hzg)]
  have hcomp' : T'.ComputesOnPairs f := by
    intro u hu
    change T'.eval u = f (T.phi u)
    rw [← hcomp u hu]
    unfold eval
    change T'.evalOpt u T.output.wire + T.output.neg = T.evalOpt u T.output.wire + T.output.neg
    congr 1
    cases hout : T.output.wire with
    | none => rfl
    | some w =>
        dsimp [evalOpt]
        rcases Finset.mem_union.mp (T.output_valid w hout) with hwb | hwg
        · exact hbase_eq u w hwb
        · exact hgate_eq u (T.topo w) w hwg rfl
  refine T'.false_of_all_gates_affine_of_effDim_gt hdisp hcomp' heff fun g hg => ?_
  by_cases hl : (T.gates g).left = none
  · have hgz : (T'.gates g).op = fun _ b => (T.gates g).op 0 b := by dsimp [T']; simp [hl]
    rw [hgz]
    rcases zmod_two_eq_zero_or_one ((T.gates g).op 0 0) with h | h <;>
      (rcases zmod_two_eq_zero_or_one ((T.gates g).op 0 1) with k | k <;>
        simp only [anfQuad, h, k, zero_add, add_zero, zmod_two_add_self])
  · by_cases hr : (T.gates g).right = none
    · have hgz : (T'.gates g).op = fun a _ => (T.gates g).op a 0 := by dsimp [T']; simp [hl, hr]
      rw [hgz]
      rcases zmod_two_eq_zero_or_one ((T.gates g).op 0 0) with h | h <;>
        (rcases zmod_two_eq_zero_or_one ((T.gates g).op 1 0) with k | k <;>
          simp only [anfQuad, h, k, zero_add, add_zero, zmod_two_add_self])
    · have hgz : (T'.gates g).op = (T.gates g).op := by dsimp [T']; simp [hl, hr]
      rw [hgz]
      rcases hall g hg with hq | h1 | h2
      · exact hq
      · exact (hl h1).elim
      · exact (hr h2).elim

/-- **Iterated Backward Dead-Gate Pruning (`deleteDeadGatesAll_emptyBank_exists`)**:
for any `T : FairSemiCircuit n` computing `f` on `Z(P)`, iteratively deleting dead non-output gates
produces a dead-gate-free descendant `T'` (`D := T.gateVars \ T'.gateVars`) with exact empty-bank
gate, `kFree`, `qHomFree`, and `eLive` credits. -/
theorem deleteDeadGatesAll_emptyBank_exists {n : ℕ} (T : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : T.ComputesOnPairs f) :
    ∃ (D : Finset ℕ) (T' : FairSemiCircuit n),
      D ⊆ T.gateVars ∧
      T'.ComputesOnPairs f ∧
      T'.params = T.params ∧
      T'.pairedVars = T.pairedVars ∧
      T'.partner = T.partner ∧
      T'.auxVars = T.auxVars ∧
      T'.eqRowSpace = T.eqRowSpace ∧
      (∀ w ∈ T.baseVars, T'.wireImpulse w = T.wireImpulse w) ∧
      T'.gateVars = T.gateVars \ D ∧
      (∀ g ∈ T'.gateVars, T'.gates g = T.gates g) ∧
      T'.output = T.output ∧
      (∀ u ∈ T'.gateVars, T'.output.wire ≠ some u → (T'.gateChildren u).Nonempty) ∧
      (∀ w ∈ T.baseVars, T.gateOutDeg w = 0 → T'.gateOutDeg w = 0) ∧
      (∀ w ∈ T.baseVars, T.output.wire ≠ some w → T.gateChildren w ⊆ D → T'.gateOutDeg w = 0) ∧
      T'.fullMeasure ≤ T.fullMeasure := by
  classical
  have hrec :
      ∀ (m : ℕ) (S : FairSemiCircuit n),
        S.gateVars.card = m →
        S.ComputesOnPairs f →
        ∃ (D : Finset ℕ) (T' : FairSemiCircuit n),
          D ⊆ S.gateVars ∧
          T'.ComputesOnPairs f ∧
          T'.params = S.params ∧
          T'.pairedVars = S.pairedVars ∧
          T'.partner = S.partner ∧
          T'.auxVars = S.auxVars ∧
          T'.eqRowSpace = S.eqRowSpace ∧
          (∀ w ∈ S.baseVars, T'.wireImpulse w = S.wireImpulse w) ∧
          T'.gateVars = S.gateVars \ D ∧
          (∀ g ∈ T'.gateVars, T'.gates g = S.gates g) ∧
          T'.output = S.output ∧
          (∀ u ∈ T'.gateVars, T'.output.wire ≠ some u → (T'.gateChildren u).Nonempty) ∧
          (∀ w ∈ S.baseVars, S.gateOutDeg w = 0 → T'.gateOutDeg w = 0) ∧
          (∀ w ∈ S.baseVars, S.output.wire ≠ some w → S.gateChildren w ⊆ D →
            T'.gateOutDeg w = 0) ∧
          T'.fullMeasure ≤ S.fullMeasure := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro S hm hcS
      by_cases hdead : ∃ u ∈ S.gateVars, S.output.wire ≠ some u ∧ S.gateChildren u = ∅
      · rcases hdead with ⟨u, hu_gv, hout_u, hch_u⟩
        let S₁ := S.deleteUnusedGate u hu_gv hch_u hout_u
        have hstep := S.deleteUnusedGate_psi_step ∅ hcS S.cheapSpanIndep_empty u hu_gv hch_u hout_u
        have hcard₁ : S₁.gateVars.card < m := by
          rw [← hm]; exact Finset.card_erase_lt_of_mem hu_gv
        have himp₁ : ∀ w ∈ S.baseVars, S₁.wireImpulse w = S.wireImpulse w := by
          intro w _
          have hhom : ∀ p ∈ S.params, S₁.homImpulse p = S.homImpulse p := fun p _ => by
            unfold homImpulse
            exact ((Classical.choose_spec (S.existsUnique_auxSolution_for_rhs (fun _ => 0)
              (fun q => if q = p then 1 else 0))).2
              (Classical.choose (S₁.existsUnique_auxSolution_for_rhs (fun _ => 0)
                (fun q => if q = p then 1 else 0)))
              (Classical.choose_spec (S₁.existsUnique_auxSolution_for_rhs (fun _ => 0)
                (fun q => if q = p then 1 else 0))).1)
          have hpar₁ : S₁.params = S.params := rfl
          have haux₁ : S₁.auxVars = S.auxVars := rfl
          ext p
          rw [S₁.wireImpulse_apply, S.wireImpulse_apply, hpar₁, haux₁]
          by_cases hpp : p ∈ S.params
          · simp [hpp, congrFun (hhom p hpp) w]
          · simp [hpp]
        rcases ih S₁.gateVars.card hcard₁ S₁ rfl hstep.1 with
          ⟨D₁, T', hD₁_sub, hc', hpar', hpv', hpart', haux', heq', himp', hgv', hgates',
            hout', hnodead', hdeg0', hiso', hmeas'⟩
        let D : Finset ℕ := insert u D₁
        have hD_sub : D ⊆ S.gateVars :=
          Finset.insert_subset hu_gv (Finset.Subset.trans hD₁_sub (Finset.erase_subset u S.gateVars))
        have hgv_eq : S₁.gateVars \ D₁ = S.gateVars \ D := by
          ext g
          simp only [S₁, deleteUnusedGate, D, Finset.mem_sdiff, Finset.mem_erase,
            Finset.mem_insert, not_or]
          tauto
        refine ⟨D, T', hD_sub, hc', hpar', hpv', hpart', haux', heq',
          fun w hw => (himp' w hw).trans (himp₁ w hw),
          hgv'.trans hgv_eq, hgates', hout', hnodead',
          fun w hw hd0 => hdeg0' w hw (by
            rcases (S.gateOutDeg_eq_zero_iff w).mp hd0 with ⟨hc0, ho0⟩
            apply (S₁.gateOutDeg_eq_zero_iff w).mpr
            refine ⟨?_, ho0⟩
            ext g
            simp only [S₁, deleteUnusedGate, gateChildren, Finset.mem_filter, Finset.mem_erase,
              Finset.notMem_empty, iff_false, not_and]
            intro hge hlr
            have hm' : g ∈ S.gateChildren w := Finset.mem_filter.mpr ⟨hge.2, hlr⟩
            rw [hc0] at hm'; exact Finset.notMem_empty _ hm'),
          fun w hw ho_ne hsubD => hiso' w hw ho_ne (by
            intro g hg₁
            rcases Finset.mem_filter.mp hg₁ with ⟨hg_er, hlr⟩
            rcases Finset.mem_erase.mp hg_er with ⟨hgu, hg_gv⟩
            have hgD : g ∈ D := hsubD (Finset.mem_filter.mpr ⟨hg_gv, hlr⟩)
            rcases Finset.mem_insert.mp hgD with rfl | hgD₁
            · exact (hgu rfl).elim
            · exact hgD₁),
          le_of_lt (lt_of_le_of_lt hmeas' hstep.2.2.2)⟩
      · push Not at hdead
        refine ⟨∅, S, Finset.empty_subset _, hcS, rfl, rfl, rfl, rfl, rfl,
          fun _ _ => rfl, by simp, fun _ _ => rfl, rfl,
          fun u hu ho => hdead u hu ho,
          fun _ _ h => h,
          fun w _ ho hsub => (S.gateOutDeg_eq_zero_iff w).mpr ⟨Finset.subset_empty.mp hsub, ho⟩,
          le_refl _⟩
  exact hrec T.gateVars.card T rfl hcomp

/-- **Single Zero-Impulse Live Auxiliary Rerouting with Strict `eLive ∅` Drop
(`rerouteZeroImpulseLive_eLive_step`)**:
when `src ∈ S.liveVars ∩ S.auxVars` has `S.wireImpulse src = 0`, rerouting `src` to
`(none, S.evalVar 0 src)` via `rerouteBasePin` moves `src` to `u0Vars`, preserves `params`,
`pairedVars`, `auxVars`, `eqRowSpace`, `wireImpulse`, `gateVars`, `fullMeasure`, and strictly
decreases `eLive ∅` by at least `1` (`S'.eLive ∅ + 1 ≤ S.eLive ∅`). -/
theorem rerouteZeroImpulseLive_eLive_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {src : ℕ} (hsrc_live : src ∈ S.liveVars) (hsrc_aux : src ∈ S.auxVars)
    (himp0 : S.wireImpulse src = 0) :
    let htar : ∀ w ∈ (none : Option ℕ), w ∈ S.params ∪ S.auxVars := by intro _ h; simp at h
    let S' := S.rerouteBasePin src none (S.evalVar 0 src) htar
    S'.ComputesOnPairs f ∧
    S'.eLive ∅ + 1 ≤ S.eLive ∅ ∧
    src ∈ S'.u0Vars ∧
    S.u0Vars ⊆ S'.u0Vars ∧
    S'.liveVars = S.liveVars.erase src ∧
    (∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w) ∧
    S'.fullMeasure = S.fullMeasure := by
  classical
  intro htar S'
  have hsrc_base : src ∈ S.baseVars := Finset.mem_union_right _ hsrc_aux
  have hres := S.rerouteBasePin_liveAux_emptyBank_psi_le hcomp src hsrc_live hsrc_aux
    none (S.evalVar 0 src)
    (by intro _ h; simp at h)
    (by intro _ h; simp at h)
    (by intro _ _; exact ⟨by intro _ h; simp at h, by intro _ h; simp at h⟩)
    (fun u _ => by
      dsimp [evalOpt]; rw [zero_add]
      exact S.evalVar_eq_const_of_wireImpulse_eq_zero hsrc_base himp0 u)
  change S'.ComputesOnPairs f ∧ _ at hres
  have hsrc_npv : src ∉ S.pairedVars := fun hpv =>
    Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) hsrc_aux
  have hsrc_u0' : src ∈ S'.u0Vars := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsrc_base, hsrc_npv⟩, ?_⟩
    exact S.gateOutDeg_rerouteBasePin_src src none (S.evalVar 0 src) htar
      (by intro _ h; simp at h)
  have hu0_sub : S.u0Vars ⊆ S'.u0Vars := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hz_bp, hz_deg0⟩
    refine Finset.mem_filter.mpr ⟨hz_bp, ?_⟩
    exact S.gateOutDeg_rerouteBasePin_eq_zero_of_ne_target src none (S.evalVar 0 src) htar
      hz_deg0 (by intro _ h; simp at h)
  have hu0_eq : S'.u0Vars = insert src S.u0Vars := by
    apply Finset.Subset.antisymm
    · intro z hz'
      by_cases hzs : z = src
      · subst hzs; exact Finset.mem_insert_self z _
      · apply Finset.mem_insert_of_mem
        rcases Finset.mem_filter.mp hz' with ⟨hz_bp, hz_deg0'⟩
        refine Finset.mem_filter.mpr ⟨hz_bp, ?_⟩
        rcases (S'.gateOutDeg_eq_zero_iff z).mp hz_deg0' with ⟨hch0', hout0'⟩
        apply (S.gateOutDeg_eq_zero_iff z).mpr
        refine ⟨?_, ?_⟩
        · ext g
          simp only [gateChildren, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hgv hlr
          have hm' : g ∈ S'.gateChildren z := by
            refine Finset.mem_filter.mpr ⟨hgv, ?_⟩
            dsimp [S', rerouteBasePin, rerouteSemiGate]
            rcases hlr with hl | hr
            · left; rw [hl]; simp [hzs]
            · right; rw [hr]; simp [hzs]
          rw [hch0'] at hm'; exact Finset.notMem_empty _ hm'
        · intro hout_z
          apply hout0'
          dsimp [S', rerouteBasePin, rerouteSemiOutput]
          simp [hout_z, hzs]
    · exact Finset.insert_subset hsrc_u0' hu0_sub
  have hlive_eq : S'.liveVars = S.liveVars.erase src := by
    ext z
    simp only [liveVars, Finset.mem_sdiff, Finset.mem_erase]
    change (z ∈ S.baseVars ∧ z ∉ S'.u0Vars) ↔ z ≠ src ∧ z ∈ S.baseVars ∧ z ∉ S.u0Vars
    rw [hu0_eq, Finset.mem_insert, not_or]
    tauto
  have himp_eq : ∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w := by
    intro w _
    have hhom : ∀ p ∈ S.params, S'.homImpulse p = S.homImpulse p := fun p _ => by
      unfold homImpulse
      exact ((Classical.choose_spec (S.existsUnique_auxSolution_for_rhs (fun _ => 0)
        (fun q => if q = p then 1 else 0))).2
        (Classical.choose (S'.existsUnique_auxSolution_for_rhs (fun _ => 0)
          (fun q => if q = p then 1 else 0)))
        (Classical.choose_spec (S'.existsUnique_auxSolution_for_rhs (fun _ => 0)
          (fun q => if q = p then 1 else 0))).1)
    have hpar' : S'.params = S.params := rfl
    have haux' : S'.auxVars = S.auxVars := rfl
    ext p
    rw [S'.wireImpulse_apply, S.wireImpulse_apply, hpar', haux']
    by_cases hpp : p ∈ S.params
    · simp [hpp, congrFun (hhom p hpp) w]
    · simp [hpp]
  -- Prove `S'.eLive ∅ + 1 ≤ S.eLive ∅` via `finrank_map_add_finrank_inf_ker`:
  have helive_drop : S'.eLive ∅ + 1 ≤ S.eLive ∅ := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    unfold eLive
    have hlive_sub : S'.liveVars ⊆ S.liveVars := hlive_eq ▸ Finset.erase_subset src S.liveVars
    have hmap : S'.quotLiveSpace ∅ = (S.quotLiveSpace ∅).map (projOn S'.liveVars) := by
      ext y
      simp only [quotLiveSpace, Submodule.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨projOn S.liveVars v, ⟨v, hv, rfl⟩, ?_⟩
        ext z; rw [projOn_apply, projOn_apply, projOn_apply]
        by_cases hz : z ∈ S'.liveVars
        · simp [hz, hlive_sub hz]
        · simp [hz]
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        refine ⟨v, hv, ?_⟩
        ext z; rw [projOn_apply, projOn_apply, projOn_apply]
        by_cases hz : z ∈ S'.liveVars
        · simp [hz, hlive_sub hz]
        · simp [hz]
    have hker_top : LinearMap.ker (projOn (∅ : Finset ℕ)) = ⊤ := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
      ext z; simp [projOn_apply]
    have hquot_fin : Module.Finite (ZMod 2) (S.quotLiveSpace ∅) :=
      finiteDimensional_of_le_range_projOn S.liveVars _ (by
        rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    let K := S.quotLiveSpace ∅ ⊓ LinearMap.ker (projOn S'.liveVars)
    have hK_fin : Module.Finite (ZMod 2) K :=
      finiteDimensional_of_le_range_projOn S.liveVars _ (by
        rintro _ ⟨⟨v, _, rfl⟩, _⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker (S.quotLiveSpace ∅) (projOn S'.liveVars)
    rw [← hmap] at hrn
    -- Show `v₀ := projOn S.liveVars (S.auxImpulseRow src) ∈ K` and `v₀ ≠ 0`:
    let v₀ : ℕ →₀ ZMod 2 := projOn S.liveVars (S.auxImpulseRow src)
    have hv₀_mem : v₀ ∈ S.quotLiveSpace ∅ :=
      ⟨S.auxImpulseRow src, ⟨S.auxImpulseRow_mem_eqRowSpace hsrc_aux, by
        rw [hker_top]; trivial⟩, rfl⟩
    have hv₀_src : v₀ src = 1 := by
      dsimp [v₀]
      rw [projOn_apply, S.auxImpulseRow_apply hsrc_aux src]
      simp [hsrc_live]
    have hv₀_ne_src : ∀ z, z ≠ src → v₀ z = 0 := by
      intro z hzs
      dsimp [v₀]
      rw [projOn_apply]
      by_cases hzl : z ∈ S.liveVars
      · simp only [hzl, ↓reduceIte]
        rw [S.auxImpulseRow_apply hsrc_aux z]
        simp only [hzs, ↓reduceIte]
        by_cases hzp : z ∈ S.params
        · simp only [hzp, ↓reduceIte]
          have hsrc_np : src ∉ S.params := fun h =>
            Finset.disjoint_left.mp S.disj_params_aux h hsrc_aux
          have h0 : S.wireImpulse src z = 0 := by rw [himp0]; rfl
          rw [S.wireImpulse_apply] at h0
          simpa [hzp, hsrc_np, hsrc_aux] using h0
        · simp [hzp]
      · simp [hzl]
    have hsrc_not_l' : src ∉ S'.liveVars := by rw [hlive_eq]; simp
    have hv₀_ker : v₀ ∈ LinearMap.ker (projOn S'.liveVars) := by
      rw [LinearMap.mem_ker]
      ext z
      rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hzs : z = src
      · subst hzs; simp [hsrc_not_l']
      · simp [hv₀_ne_src z hzs]
    have hv₀_K : v₀ ∈ K := ⟨hv₀_mem, hv₀_ker⟩
    have hK_pos : 1 ≤ Module.finrank (ZMod 2) K := by
      by_contra hlt
      have h0 : Module.finrank (ZMod 2) K = 0 := by omega
      have hbot : K = ⊥ := Submodule.finrank_eq_zero.mp h0
      rw [hbot, Submodule.mem_bot] at hv₀_K
      have h1 : v₀ src = 0 := by rw [hv₀_K]; rfl
      rw [hv₀_src] at h1
      exact one_ne_zero h1
    change Module.finrank (ZMod 2) (S'.quotLiveSpace ∅) + Module.finrank (ZMod 2) K =
      Module.finrank (ZMod 2) (S.quotLiveSpace ∅) at hrn
    omega
  exact ⟨hres.1, helive_drop, hsrc_u0', hu0_sub, hlive_eq, himp_eq, hres.2.2.2.1⟩

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
