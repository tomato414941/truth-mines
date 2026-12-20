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

/-- Tracks exact pin replacement and constant-offset semantics across any sequence of distinct
`rerouteSemiGate src none (val src)` steps for `src ∈ W` starting from an original header `g₀`. -/
def GateSpecializedFrom (W : Finset ℕ) (val : ℕ → ZMod 2) (g₀ g : SemiGate) : Prop :=
  ((g.left = none ∧ ∃ w ∈ W, g₀.left = some w) ∨
    (g.left = g₀.left ∧ ∀ w ∈ W, g₀.left ≠ some w)) ∧
  ((g.right = none ∧ ∃ w ∈ W, g₀.right = some w) ∨
    (g.right = g₀.right ∧ ∀ w ∈ W, g₀.right ≠ some w)) ∧
  ∀ a b : ZMod 2,
    g.op a b =
      g₀.op
        (match g₀.left with
         | some w => if w ∈ W then a + val w else a
         | none => a)
        (match g₀.right with
         | some w => if w ∈ W then b + val w else b
         | none => b)

lemma GateSpecializedFrom.empty (val : ℕ → ZMod 2) (g₀ : SemiGate) :
    GateSpecializedFrom ∅ val g₀ g₀ :=
  ⟨Or.inr ⟨rfl, by simp⟩, Or.inr ⟨rfl, by simp⟩, fun a b => by
    cases g₀.left <;> cases g₀.right <;> simp⟩

lemma GateSpecializedFrom.step {W : Finset ℕ} {val : ℕ → ZMod 2} {g₀ g : SemiGate}
    {src : ℕ} (hnot : src ∉ W) (h : GateSpecializedFrom W val g₀ g) :
    GateSpecializedFrom (insert src W) val g₀ (rerouteSemiGate src none (val src) g) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rcases h.1 with ⟨hgl_none, w, hwW, hgl₀⟩ | ⟨hgl_eq, hall⟩
    · left
      refine ⟨by dsimp [rerouteSemiGate]; simp [hgl_none],
        w, Finset.mem_insert_of_mem hwW, hgl₀⟩
    · by_cases hsrc : g₀.left = some src
      · left
        refine ⟨by dsimp [rerouteSemiGate]; simp [hgl_eq, hsrc],
          src, Finset.mem_insert_self src W, hsrc⟩
      · right
        refine ⟨by dsimp [rerouteSemiGate]; simp [hgl_eq, hsrc], fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwW
        · exact hsrc
        · exact hall w hwW
  · rcases h.2.1 with ⟨hgr_none, w, hwW, hgr₀⟩ | ⟨hgr_eq, hall⟩
    · left
      refine ⟨by dsimp [rerouteSemiGate]; simp [hgr_none],
        w, Finset.mem_insert_of_mem hwW, hgr₀⟩
    · by_cases hsrc : g₀.right = some src
      · left
        refine ⟨by dsimp [rerouteSemiGate]; simp [hgr_eq, hsrc],
          src, Finset.mem_insert_self src W, hsrc⟩
      · right
        refine ⟨by dsimp [rerouteSemiGate]; simp [hgr_eq, hsrc], fun w hw => ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwW
        · exact hsrc
        · exact hall w hwW
  · intro a b
    dsimp only [rerouteSemiGate]
    rw [h.2.2]
    congr 1
    · rcases h.1 with ⟨hgl_none, w, hwW, hgl₀⟩ | ⟨hgl_eq, hall⟩
      · rw [hgl_none, hgl₀]
        simp [hwW, Finset.mem_insert_of_mem hwW]
      · rw [hgl_eq]
        cases hgl₀ : g₀.left with
        | none => simp
        | some w =>
            by_cases hws : w = src
            · subst hws; simp [hnot]
            · by_cases hwW : w ∈ W
              · exact (hall w hwW hgl₀).elim
              · simp [hws, hwW]
    · rcases h.2.1 with ⟨hgr_none, w, hwW, hgr₀⟩ | ⟨hgr_eq, hall⟩
      · rw [hgr_none, hgr₀]
        simp [hwW, Finset.mem_insert_of_mem hwW]
      · rw [hgr_eq]
        cases hgr₀ : g₀.right with
        | none => simp
        | some w =>
            by_cases hws : w = src
            · subst hws; simp [hnot]
            · by_cases hwW : w ∈ W
              · exact (hall w hwW hgr₀).elim
              · simp [hws, hwW]

lemma GateSpecializedFrom.left_eq_none_iff {W : Finset ℕ} {val : ℕ → ZMod 2} {g₀ g : SemiGate}
    (hno : g₀.left ≠ none) (h : GateSpecializedFrom W val g₀ g) :
    g.left = none ↔ ∃ w ∈ W, g₀.left = some w := by
  rcases h.1 with ⟨hnone, hex⟩ | ⟨heq, hall⟩
  · exact ⟨fun _ => hex, fun _ => hnone⟩
  · refine ⟨fun hnone => (hno (heq ▸ hnone)).elim, ?_⟩
    rintro ⟨w, hwW, hlw⟩
    exact (hall w hwW hlw).elim

lemma GateSpecializedFrom.right_eq_none_iff {W : Finset ℕ} {val : ℕ → ZMod 2} {g₀ g : SemiGate}
    (hno : g₀.right ≠ none) (h : GateSpecializedFrom W val g₀ g) :
    g.right = none ↔ ∃ w ∈ W, g₀.right = some w := by
  rcases h.2.1 with ⟨hnone, hex⟩ | ⟨heq, hall⟩
  · exact ⟨fun _ => hex, fun _ => hnone⟩
  · refine ⟨fun hnone => (hno (heq ▸ hnone)).elim, ?_⟩
    rintro ⟨w, hwW, hrw⟩
    exact (hall w hwW hrw).elim

lemma anfQuad_shift_eq (op : ZMod 2 → ZMod 2 → ZMod 2) (cL cR : ZMod 2) :
    anfQuad (fun a b => op (a + cL) (b + cR)) = anfQuad op := by
  have h01 : (0 : ZMod 2) + 1 = 1 := zero_add 1
  have h11 : (1 : ZMod 2) + 1 = 0 := zmod_two_add_self 1
  rcases zmod_two_eq_zero_or_one cL with rfl | rfl <;>
    (rcases zmod_two_eq_zero_or_one cR with rfl | rfl <;>
      (unfold anfQuad; simp only [add_zero, h01, h11]; try abel))

lemma GateSpecializedFrom.anfQuad_eq {W : Finset ℕ} {val : ℕ → ZMod 2} {g₀ g : SemiGate}
    (h : GateSpecializedFrom W val g₀ g) :
    anfQuad g.op = anfQuad g₀.op := by
  classical
  let cL : ZMod 2 :=
    match g₀.left with
    | some w => if w ∈ W then val w else 0
    | none => 0
  let cR : ZMod 2 :=
    match g₀.right with
    | some w => if w ∈ W then val w else 0
    | none => 0
  have hop : g.op = fun a b => g₀.op (a + cL) (b + cR) := by
    funext a b
    rw [h.2.2]
    congr 1
    · dsimp only [cL]
      cases g₀.left with
      | none => simp
      | some w => by_cases hw : w ∈ W <;> simp [hw]
    · dsimp only [cR]
      cases g₀.right with
      | none => simp
      | some w => by_cases hw : w ∈ W <;> simp [hw]
  rw [hop]
  exact anfQuad_shift_eq g₀.op cL cR

/-- **Three-Phase Pure-Constant, Backward-Dead, and `none`-Pin Gate Cascade
(`deletePureDeadAndConstGates_exists`)**:
first deletes `K₀` with `target = none`, then prunes all backward dead non-output gates `D ⊆ T.gateVars \ K₀`
before any 1-input bypass can rewire onto dead-subtree inputs, and finally deletes all remaining
`none`-pin gates `(K₀ ∪ K_pin ∪ K₀.biUnion T.gateChildren) \ (K₀ ∪ D)`. -/
theorem deletePureDeadAndConstGates_exists {n : ℕ} (T : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : T.ComputesOnPairs f)
    (K₀ K_pin : Finset ℕ)
    (hK₀_sub : K₀ ⊆ T.gateVars)
    (hK₀_val : ∀ g ∈ K₀, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ)
    (hKpin_sub : K_pin ⊆ T.gateVars)
    (hKpin_none : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none) :
    let K_all := K₀ ∪ K_pin ∪ K₀.biUnion T.gateChildren
    ∃ (D : Finset ℕ) (S' : FairSemiCircuit n),
      D ⊆ T.gateVars \ K₀ ∧
      S'.ComputesOnPairs f ∧
      S'.params = T.params ∧
      S'.pairedVars = T.pairedVars ∧
      S'.partner = T.partner ∧
      S'.auxVars = T.auxVars ∧
      S'.eqRowSpace = T.eqRowSpace ∧
      (∀ w ∈ T.baseVars, S'.wireImpulse w = T.wireImpulse w) ∧
      S'.gateVars = T.gateVars \ (K_all ∪ D) ∧
      S'.gateVars.card + (K_all ∪ D).card = T.gateVars.card ∧
      (∀ u ∈ T.gateVars \ K₀, T.output.wire ≠ some u → T.gateChildren u ⊆ K₀ ∪ D → u ∈ D) ∧
      (∀ v ∈ T.baseVars, T.gateOutDeg v = 0 → S'.gateOutDeg v = 0) ∧
      (∀ v ∈ T.baseVars, T.output.wire ≠ some v → T.gateChildren v ⊆ K₀ ∪ D →
        S'.gateOutDeg v = 0) ∧
      S'.fullMeasure ≤ T.fullMeasure ∧
      ((K_all ∪ D).Nonempty → S'.fullMeasure < T.fullMeasure) := by
  classical
  intro K_all
  have hbi_sub : K₀.biUnion T.gateChildren ⊆ T.gateVars := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨u, _, hgu⟩
    exact (Finset.mem_filter.mp hgu).1
  have hKall_sub : K_all ⊆ T.gateVars :=
    Finset.union_subset (Finset.union_subset hK₀_sub hKpin_sub) hbi_sub
  rcases T.deletePureConstGates_exists hcomp K₀ hK₀_sub hK₀_val with
    ⟨T₁, hc₁, hpar₁, hpv₁, hpart₁, haux₁, heq₁, hgv₁, hch_sub₁, hout_ne₁, hdeg0₁,
      hbi_none₁, hpres₁, hmeas_le₁, hmeas_lt₁⟩
  have hbase₁ : T₁.baseVars = T.baseVars := by unfold baseVars; rw [hpar₁, haux₁]
  rcases T₁.deleteDeadGatesAll_emptyBank_exists hc₁ with
    ⟨D, T₂, hD_sub₁, hc₂, hpar₂, hpv₂, hpart₂, haux₂, heq₂, _, hgv₂, hgates₂,
      hout₂, hnodead₂, hdeg0₂, hiso₂, hmeas_le₂⟩
  have hD_sub : D ⊆ T.gateVars \ K₀ := hgv₁ ▸ hD_sub₁
  have hbase₂ : T₂.baseVars = T.baseVars := by
    unfold baseVars; rw [hpar₂, haux₂, hpar₁, haux₁]
  let K_rem : Finset ℕ := K_all \ (K₀ ∪ D)
  have hKrem_sub : K_rem ⊆ T₂.gateVars := by
    rw [hgv₂, hgv₁]
    intro g hg
    rcases Finset.mem_sdiff.mp hg with ⟨hg_all, hg_not⟩
    rw [Finset.mem_union, not_or] at hg_not
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hKall_sub hg_all, hg_not.1⟩, hg_not.2⟩
  have hKrem_none : ∀ g ∈ K_rem, (T₂.gates g).left = none ∨ (T₂.gates g).right = none := by
    intro g hg
    rw [hgates₂ g (hKrem_sub hg)]
    rcases Finset.mem_sdiff.mp hg with ⟨hg_all, hg_not⟩
    rw [Finset.mem_union, not_or] at hg_not
    rcases Finset.mem_union.mp hg_all with hg_0p | hg_bi
    · rcases Finset.mem_union.mp hg_0p with hg_0 | hg_pin
      · exact (hg_not.1 hg_0).elim
      · exact hpres₁ g (hKpin_none g hg_pin)
    · exact hbi_none₁ g (Finset.mem_sdiff.mpr ⟨hg_bi, hg_not.1⟩)
  rcases T₂.deleteConstGates_exists hc₂ K_rem hKrem_sub hKrem_none with
    ⟨S', hc', hpar₃, hpv₃, hpart₃, haux₃, heq₃, _, hgv₃, _, hdeg0₃, _, hmeas_le₃, hmeas_lt₃⟩
  have hpar_all : S'.params = T.params := hpar₃.trans (hpar₂.trans hpar₁)
  have hpv_all : S'.pairedVars = T.pairedVars := hpv₃.trans (hpv₂.trans hpv₁)
  have hpart_all : S'.partner = T.partner := hpart₃.trans (hpart₂.trans hpart₁)
  have haux_all : S'.auxVars = T.auxVars := haux₃.trans (haux₂.trans haux₁)
  have heq_all : S'.eqRowSpace = T.eqRowSpace := heq₃.trans (heq₂.trans heq₁)
  have himp_all : ∀ w ∈ T.baseVars, S'.wireImpulse w = T.wireImpulse w :=
    wireImpulse_eq_of_eqRowSpace_mono T S' hpar_all
      (by rw [haux_all]) (fun _ h1 h2 => (h2 (haux_all ▸ h1)).elim) (by rw [heq_all])
  have hKD_sub : K_all ∪ D ⊆ T.gateVars :=
    Finset.union_subset hKall_sub (Finset.Subset.trans hD_sub Finset.sdiff_subset)
  have hgv_all : S'.gateVars = T.gateVars \ (K_all ∪ D) := by
    rw [hgv₃, hgv₂, hgv₁]
    ext g
    have hK₀_in : g ∈ K₀ → g ∈ K_all := fun h =>
      Finset.mem_union_left _ (Finset.mem_union_left _ h)
    simp only [K_rem, Finset.mem_sdiff, Finset.mem_union]
    tauto
  have hcard_all : S'.gateVars.card + (K_all ∪ D).card = T.gateVars.card := by
    rw [hgv_all]
    exact Finset.card_sdiff_add_card_eq_card hKD_sub
  have hdead_cert :
      ∀ u ∈ T.gateVars \ K₀, T.output.wire ≠ some u → T.gateChildren u ⊆ K₀ ∪ D → u ∈ D := by
    intro u hu hout_u hsub_u
    by_contra hu_not_D
    have hu₂ : u ∈ T₂.gateVars := by
      rw [hgv₂, hgv₁]
      exact Finset.mem_sdiff.mpr ⟨hu, hu_not_D⟩
    have hout₂_u : T₂.output.wire ≠ some u := by
      rw [hout₂]; exact hout_ne₁ u hout_u
    rcases hnodead₂ u hu₂ hout₂_u with ⟨g, hgu₂⟩
    rcases Finset.mem_filter.mp hgu₂ with ⟨hg₂, hlr₂⟩
    rw [hgates₂ g hg₂] at hlr₂
    have hg₁ : g ∈ T₁.gateVars := by
      rw [hgv₂] at hg₂; exact (Finset.mem_sdiff.mp hg₂).1
    have hg_not_D : g ∉ D := by
      rw [hgv₂] at hg₂; exact (Finset.mem_sdiff.mp hg₂).2
    have hg_ch₁ : g ∈ T₁.gateChildren u := Finset.mem_filter.mpr ⟨hg₁, hlr₂⟩
    have hg_sdiff : g ∈ T.gateChildren u \ K₀ := hch_sub₁ u hg_ch₁
    rcases Finset.mem_sdiff.mp hg_sdiff with ⟨hg_chT, hg_not_K₀⟩
    rcases Finset.mem_union.mp (hsub_u hg_chT) with hK | hD
    · exact hg_not_K₀ hK
    · exact hg_not_D hD
  have hdeg0_all : ∀ v ∈ T.baseVars, T.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v hv hd0
    exact hdeg0₃ v (hbase₂ ▸ hv) (hdeg0₂ v (hbase₁ ▸ hv) (hdeg0₁ v hv hd0))
  have hiso_all :
      ∀ v ∈ T.baseVars, T.output.wire ≠ some v → T.gateChildren v ⊆ K₀ ∪ D →
        S'.gateOutDeg v = 0 := by
    intro v hv hout_v hsub_v
    have hd₂ : T₂.gateOutDeg v = 0 := by
      refine hiso₂ v (hbase₁ ▸ hv) (hout_ne₁ v hout_v) fun g hg₁ => ?_
      rcases Finset.mem_sdiff.mp (hch_sub₁ v hg₁) with ⟨hgT, hg_not_K₀⟩
      rcases Finset.mem_union.mp (hsub_v hgT) with hK | hD
      · exact (hg_not_K₀ hK).elim
      · exact hD
    exact hdeg0₃ v (hbase₂ ▸ hv) hd₂
  have hmeas_le_all : S'.fullMeasure ≤ T.fullMeasure :=
    le_trans hmeas_le₃ (le_trans hmeas_le₂ hmeas_le₁)
  have hmeas_lt_all : (K_all ∪ D).Nonempty → S'.fullMeasure < T.fullMeasure := by
    intro hne
    by_cases h0 : K₀.Nonempty
    · exact lt_of_le_of_lt (le_trans hmeas_le₃ hmeas_le₂) (hmeas_lt₁ h0)
    · by_cases hD_ne : D.Nonempty
      · rcases hD_ne with ⟨u, huD⟩
        have hlt₂ : T₂.fullMeasure < T₁.fullMeasure := by
          have hcard_add := Finset.card_sdiff_add_card_eq_card hD_sub₁
          have hD_pos : 1 ≤ D.card := Finset.card_pos.mpr ⟨u, huD⟩
          have hcard_lt : T₂.gateVars.card < T₁.gateVars.card := by
            rw [hgv₂]; omega
          have heff₂ : T₂.effDim = T₁.effDim := by
            unfold effDim numPairs halfPairs
            simp only [hpar₂, hpv₂, hpart₂]
          unfold fullMeasure stepMeasure semiSize
          rw [heff₂, hpar₂, T₂.eq_card, T₁.eq_card, haux₂]
          omega
        exact lt_of_le_of_lt hmeas_le₃ (lt_of_lt_of_le hlt₂ hmeas_le₁)
      · have hrem_ne : K_rem.Nonempty := by
          rcases hne with ⟨g, hg⟩
          refine ⟨g, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
          · rcases Finset.mem_union.mp hg with hgA | hgD
            · exact hgA
            · exact (hD_ne ⟨g, hgD⟩).elim
          · rw [Finset.mem_union, not_or]
            exact ⟨fun h => h0 ⟨g, h⟩, fun h => hD_ne ⟨g, h⟩⟩
        exact lt_of_lt_of_le (hmeas_lt₃ hrem_ne) (le_trans hmeas_le₂ hmeas_le₁)
  exact ⟨D, S', hD_sub, hc', hpar_all, hpv_all, hpart_all, haux_all, heq_all, himp_all,
    hgv_all, hcard_all, hdead_cert, hdeg0_all, hiso_all, hmeas_le_all, hmeas_lt_all⟩

/-- **Batch Zero-Impulse Live Auxiliary Rerouting (`rerouteZeroImpulseLiveFinset_exists`)**:
reroutes any `A ⊆ S.liveVars ∩ S.auxVars` with `∀ a ∈ A, S.wireImpulse a = 0` to `(none, val a)`
(where `val a = S.evalVar 0 a`), dropping `eLive ∅` by at least `A.card`, moving `A` into `u0Vars`,
and advancing `GateSpecializedFrom W₀ val` to `GateSpecializedFrom (W₀ ∪ A) val`. -/
theorem rerouteZeroImpulseLiveFinset_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (origGates : ℕ → SemiGate) (W₀ : Finset ℕ) (val : ℕ → ZMod 2)
    (hgates₀ : ∀ g ∈ S.gateVars, GateSpecializedFrom W₀ val (origGates g) (S.gates g))
    (A : Finset ℕ)
    (hA_sub : A ⊆ S.liveVars ∩ S.auxVars)
    (hA_imp0 : ∀ a ∈ A, S.wireImpulse a = 0)
    (hdisj : Disjoint A W₀)
    (hval_A : ∀ a ∈ A, val a = S.evalVar 0 a) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.params = S.params ∧
      S'.pairedVars = S.pairedVars ∧
      S'.partner = S.partner ∧
      S'.auxVars = S.auxVars ∧
      S'.eqRowSpace = S.eqRowSpace ∧
      S'.gateVars = S.gateVars ∧
      S'.effDim = S.effDim ∧
      S'.numPairs = S.numPairs ∧
      S'.eLive ∅ + A.card ≤ S.eLive ∅ ∧
      A ⊆ S'.u0Vars ∧
      S.u0Vars ⊆ S'.u0Vars ∧
      S'.liveVars = S.liveVars \ A ∧
      (∀ w ∈ S.baseVars, S'.wireImpulse w = S.wireImpulse w) ∧
      (∀ g ∈ S.gateVars, GateSpecializedFrom (W₀ ∪ A) val (origGates g) (S'.gates g)) ∧
      (∀ v, v ∉ A → (S'.output.wire = some v ↔ S.output.wire = some v)) ∧
      S'.fullMeasure = S.fullMeasure := by
  classical
  induction A using Finset.induction_on generalizing S W₀ with
  | empty =>
      refine ⟨S, hcomp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp,
        Finset.empty_subset _, Finset.Subset.refl _, by simp,
        fun _ _ => rfl, ?_, fun _ _ => Iff.rfl, rfl⟩
      intro g hg; simpa using hgates₀ g hg
  | @insert a₀ A₀ ha₀_not ih =>
      have ha₀_in : a₀ ∈ insert a₀ A₀ := Finset.mem_insert_self a₀ A₀
      rcases Finset.mem_inter.mp (hA_sub ha₀_in) with ⟨ha₀_live, ha₀_aux⟩
      have ha₀_imp0 : S.wireImpulse a₀ = 0 := hA_imp0 a₀ ha₀_in
      have htar : ∀ w ∈ (none : Option ℕ), w ∈ S.params ∪ S.auxVars := by intro _ h; simp at h
      let S₁ := S.rerouteBasePin a₀ none (S.evalVar 0 a₀) htar
      have hstep := S.rerouteZeroImpulseLive_eLive_step hcomp ha₀_live ha₀_aux ha₀_imp0
      change S₁.ComputesOnPairs f ∧
        S₁.eLive ∅ + 1 ≤ S.eLive ∅ ∧
        a₀ ∈ S₁.u0Vars ∧
        S.u0Vars ⊆ S₁.u0Vars ∧
        S₁.liveVars = S.liveVars.erase a₀ ∧
        (∀ w ∈ S.baseVars, S₁.wireImpulse w = S.wireImpulse w) ∧
        S₁.fullMeasure = S.fullMeasure at hstep
      rcases hstep with ⟨hc₁, hel₁, ha₀_u0₁, hu0_sub₁, hlive₁, himp₁, hmeas₁⟩
      have ha₀_not_W₀ : a₀ ∉ W₀ := Finset.disjoint_left.mp hdisj ha₀_in
      have hval_a₀ : S.evalVar 0 a₀ = val a₀ := (hval_A a₀ ha₀_in).symm
      have hgates₁ : ∀ g ∈ S₁.gateVars,
          GateSpecializedFrom (insert a₀ W₀) val (origGates g) (S₁.gates g) := by
        intro g hg
        change GateSpecializedFrom (insert a₀ W₀) val (origGates g)
          (rerouteSemiGate a₀ none (S.evalVar 0 a₀) (S.gates g))
        rw [hval_a₀]
        exact GateSpecializedFrom.step ha₀_not_W₀ (hgates₀ g hg)
      have hA₀_sub₁ : A₀ ⊆ S₁.liveVars ∩ S₁.auxVars := by
        intro a ha
        rcases Finset.mem_inter.mp (hA_sub (Finset.mem_insert_of_mem ha)) with ⟨hal, haa⟩
        refine Finset.mem_inter.mpr ⟨?_, haa⟩
        rw [hlive₁]
        exact Finset.mem_erase.mpr ⟨fun h => ha₀_not (h ▸ ha), hal⟩
      have hA₀_imp0₁ : ∀ a ∈ A₀, S₁.wireImpulse a = 0 := by
        intro a ha
        have ha_aux : a ∈ S.auxVars := (Finset.mem_inter.mp (hA_sub (Finset.mem_insert_of_mem ha))).2
        rw [himp₁ a (Finset.mem_union_right _ ha_aux)]
        exact hA_imp0 a (Finset.mem_insert_of_mem ha)
      have hdisj₁ : Disjoint A₀ (insert a₀ W₀) := by
        rw [Finset.disjoint_left]
        intro a ha hmem
        rcases Finset.mem_insert.mp hmem with rfl | hw
        · exact ha₀_not ha
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem ha) hw
      have hval_A₀₁ : ∀ a ∈ A₀, val a = S₁.evalVar 0 a := by
        intro a ha
        have ha_aux : a ∈ S.auxVars := (Finset.mem_inter.mp (hA_sub (Finset.mem_insert_of_mem ha))).2
        have hsolve₁ : S₁.solveAux 0 = S.solveAux 0 := by
          symm
          exact S₁.solveAux_unique 0 (S.solveAux 0) (S.solveAux_spec 0).1 (S.solveAux_spec 0).2
        rw [hval_A a (Finset.mem_insert_of_mem ha), S₁.evalVar_aux 0 ha_aux,
          S.evalVar_aux 0 ha_aux, hsolve₁]
      rcases ih S₁ hc₁ (insert a₀ W₀) hgates₁ hA₀_sub₁ hA₀_imp0₁ hdisj₁ hval_A₀₁ with
        ⟨S', hc', hpar', hpv', hpart', haux', heq', hgv', heff', hnp', hel',
          hA₀_u0', hu0_sub', hlive', himp', hgates', hout', hmeas'⟩
      have hW_eq : insert a₀ W₀ ∪ A₀ = W₀ ∪ insert a₀ A₀ := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro ((rfl | h) | h); exacts [Or.inr (Or.inl rfl), Or.inl h, Or.inr (Or.inr h)],
               by rintro (h | (rfl | h)); exacts [Or.inl (Or.inr h), Or.inl (Or.inl rfl), Or.inr h]⟩
      have hlive_eq : (S.liveVars.erase a₀) \ A₀ = S.liveVars \ insert a₀ A₀ := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      have hcard_ins : (insert a₀ A₀).card = A₀.card + 1 := Finset.card_insert_of_notMem ha₀_not
      refine ⟨S', hc', hpar', hpv', hpart', haux', heq', hgv', heff', hnp',
        by omega,
        Finset.insert_subset (hu0_sub' ha₀_u0₁) hA₀_u0',
        Finset.Subset.trans hu0_sub₁ hu0_sub',
        by rw [hlive', hlive₁, hlive_eq],
        fun w hw => (himp' w hw).trans (himp₁ w hw),
        fun g hg => hW_eq ▸ hgates' g hg,
        fun v hv_not => (hout' v (fun h => hv_not (Finset.mem_insert_of_mem h))).trans (by
          have hva₀ : v ≠ a₀ := fun h => hv_not (h ▸ ha₀_in)
          dsimp [S₁, rerouteBasePin, rerouteSemiOutput]
          by_cases hc : S.output.wire = some a₀ <;> simp [hc, hva₀.symm]),
        hmeas'.trans hmeas₁⟩

/-- **Batch `fixPairedZero` Specialization with Full `eLive`, `u0Vars`, and `GateSpecializedFrom`
Tracking (`fixPairedZeroFinset_full_exists`)**:
specializes an independent subset `U ⊆ S.pairedVars` (`∀ z ∈ U, S.partner z ∉ U`) to `0`
(`∀ z ∈ U, val z = 0`), preserving `effDim`, shrinking `numPairs` by `U.card`, preserving `eLive ∅`
monotonically (`S₁.eLive ∅ ≤ S.eLive ∅`), preserving `u0Vars` (`S.u0Vars ⊆ S₁.u0Vars`), and
recording `GateSpecializedFrom U val (S.gates g) (S₁.gates g)`. -/
theorem fixPairedZeroFinset_full_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (origGates : ℕ → SemiGate) (W₀ : Finset ℕ) (val : ℕ → ZMod 2)
    (hgates₀ : ∀ g ∈ S.gateVars, GateSpecializedFrom W₀ val (origGates g) (S.gates g))
    (U : Finset ℕ)
    (hU_sub : U ⊆ S.pairedVars)
    (hU_indep : ∀ z ∈ U, S.partner z ∉ U)
    (hdisj : Disjoint U W₀)
    (hval_U : ∀ u ∈ U, val u = 0) :
    ∃ S₁ : FairSemiCircuit n,
      S₁.ComputesOnPairs f ∧
      S₁.effDim = S.effDim ∧
      S₁.numPairs + U.card = S.numPairs ∧
      S₁.params = S.params \ U ∧
      S₁.auxVars = S.auxVars ∧
      S₁.gateVars = S.gateVars ∧
      S₁.pairedVars = S.pairedVars \ (U ∪ U.image S.partner) ∧
      (∀ z ∈ S₁.pairedVars, S₁.partner z = S.partner z) ∧
      S.u0Vars ⊆ S₁.u0Vars ∧
      S₁.eLive ∅ ≤ S.eLive ∅ ∧
      (∀ v, v ∉ U → S₁.gateOutDeg v = S.gateOutDeg v) ∧
      (∀ v, v ∉ U → (S₁.output.wire = some v ↔ S.output.wire = some v)) ∧
      (∀ g ∈ S.gateVars, GateSpecializedFrom (W₀ ∪ U) val (origGates g) (S₁.gates g)) ∧
      (∀ w ∈ S₁.baseVars, S₁.wireImpulse w = projOn (S.params \ U) (S.wireImpulse w)) ∧
      S₁.fullMeasure ≤ S.fullMeasure ∧
      (U.Nonempty → S₁.fullMeasure < S.fullMeasure) := by
  classical
  induction U using Finset.induction_on generalizing S W₀ with
  | empty =>
      refine ⟨S, hcomp, rfl, by simp, by simp, rfl, rfl, by simp, fun _ _ => rfl,
        Finset.Subset.refl _, le_refl _, fun _ _ => rfl, fun _ _ => Iff.rfl, ?_, ?_, le_refl _,
        fun hne => (Finset.not_nonempty_empty hne).elim⟩
      · intro g hg; simpa using hgates₀ g hg
      · intro w hw
        ext x
        rw [projOn_apply]
        simp only [Finset.sdiff_empty]
        by_cases hxp : x ∈ S.params
        · simp [hxp]
        · rw [S.wireImpulse_apply]; simp [hxp]
  | @insert z₀ U₀ hz₀_not ih =>
      have hz₀_in : z₀ ∈ insert z₀ U₀ := Finset.mem_insert_self z₀ U₀
      have hz₀_pv : z₀ ∈ S.pairedVars := hU_sub hz₀_in
      have hz₀_par : z₀ ∈ S.params := S.paired_sub hz₀_pv
      let r₀ := S.partner z₀
      have hr₀_not_U₀ : r₀ ∉ U₀ := fun hr =>
        hU_indep z₀ hz₀_in (Finset.mem_insert_of_mem hr)
      let S_step := S.fixPairedZero z₀ hz₀_pv
      have hspec := S.fixPairedZero_spec hcomp z₀ hz₀_pv
      have hpv_step : S_step.pairedVars = (S.pairedVars.erase z₀).erase r₀ := rfl
      have hpart_step : ∀ q ∈ S_step.pairedVars, S_step.partner q = S.partner q := fun _ _ => rfl
      have hz₀_not_u0 : z₀ ∉ S.u0Vars := fun hu =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hz₀_pv
      have hpv_sub_er : S_step.pairedVars ⊆ S.pairedVars.erase z₀ :=
        Finset.erase_subset r₀ (S.pairedVars.erase z₀)
      rcases substSpecialization_core S S_step z₀ none 0 hz₀_par (by simp) rfl rfl rfl
          (fun _ => rfl) rfl (fun _ => rfl) rfl hpv_sub_er (fun _ _ => rfl) hz₀_not_u0 (by simp) with
        ⟨_, hdeg_step, hu0_step, _, _, himp_step, _, _, helive_step, _⟩
      have hmeas_step : S_step.fullMeasure < S.fullMeasure := by
        unfold fullMeasure
        have heff_s : S_step.effDim = S.effDim := hspec.2.2.2.1
        have hsm_s : S_step.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2.2
        omega
      have hU₀_sub : U₀ ⊆ S_step.pairedVars := by
        intro q hq
        rw [hpv_step]
        refine Finset.mem_erase.mpr ⟨fun hqr => hr₀_not_U₀ (hqr ▸ hq),
          Finset.mem_erase.mpr ⟨fun hqz => hz₀_not (hqz ▸ hq),
            hU_sub (Finset.mem_insert_of_mem hq)⟩⟩
      have hU₀_indep : ∀ q ∈ U₀, S_step.partner q ∉ U₀ := by
        intro q hq hmem
        rw [hpart_step q (hU₀_sub hq)] at hmem
        exact hU_indep q (Finset.mem_insert_of_mem hq) (Finset.mem_insert_of_mem hmem)
      have hz₀_not_W₀ : z₀ ∉ W₀ := Finset.disjoint_left.mp hdisj hz₀_in
      have hval_z₀ : (0 : ZMod 2) = val z₀ := (hval_U z₀ hz₀_in).symm
      have hgates_step : ∀ g ∈ S_step.gateVars,
          GateSpecializedFrom (insert z₀ W₀) val (origGates g) (S_step.gates g) := by
        intro g hg
        change GateSpecializedFrom (insert z₀ W₀) val (origGates g)
          (rerouteSemiGate z₀ none 0 (S.gates g))
        rw [hval_z₀]
        exact GateSpecializedFrom.step hz₀_not_W₀ (hgates₀ g hg)
      have hdisj_U₀ : Disjoint U₀ (insert z₀ W₀) := by
        rw [Finset.disjoint_left]
        intro u hu hmem
        rcases Finset.mem_insert.mp hmem with rfl | hw
        · exact hz₀_not hu
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hu) hw
      rcases ih S_step hspec.1 (insert z₀ W₀) hgates_step hU₀_sub hU₀_indep hdisj_U₀
          (fun u hu => hval_U u (Finset.mem_insert_of_mem hu)) with
        ⟨S₁, hc₁, heff₁, hnp₁, hpar₁, haux₁, hgv₁, hpv₁, hpart₁, hu0₁, hel₁,
          hdeg₁, hout₁, hgates₁, himp₁, hmeas_le₁, _⟩
      have hW_eq : insert z₀ W₀ ∪ U₀ = W₀ ∪ insert z₀ U₀ := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro ((rfl | h) | h); exacts [Or.inr (Or.inl rfl), Or.inl h, Or.inr (Or.inr h)],
               by rintro (h | (rfl | h)); exacts [Or.inl (Or.inr h), Or.inl (Or.inl rfl), Or.inr h]⟩
      have hcard_ins : (insert z₀ U₀).card = U₀.card + 1 := Finset.card_insert_of_notMem hz₀_not
      have hnp_s : S_step.numPairs + 1 = S.numPairs := hspec.2.2.1
      refine ⟨S₁, hc₁, heff₁.trans hspec.2.2.2.1, by omega, ?_, haux₁, hgv₁, ?_,
        fun z hz => hpart₁ z hz,
        Finset.Subset.trans hu0_step hu0₁,
        le_trans hel₁ (helive_step ∅ (Finset.empty_subset _)),
        fun v hv_not => (hdeg₁ v (fun h => hv_not (Finset.mem_insert_of_mem h))).trans
          (hdeg_step v (fun h => hv_not (h ▸ hz₀_in)) (by simp)),
        fun v hv_not => (hout₁ v (fun h => hv_not (Finset.mem_insert_of_mem h))).trans (by
          have hvz₀ : v ≠ z₀ := fun h => hv_not (h ▸ hz₀_in)
          dsimp [S_step, fixPairedZero, rerouteSemiOutput]
          by_cases hc : S.output.wire = some z₀ <;> simp [hc, hvz₀.symm]),
        fun g hg => hW_eq ▸ hgates₁ g hg,
        ?_,
        le_of_lt (lt_of_le_of_lt hmeas_le₁ hmeas_step),
        fun _ => lt_of_le_of_lt hmeas_le₁ hmeas_step⟩
      · rw [hpar₁]
        change (S.params.erase z₀) \ U₀ = S.params \ insert z₀ U₀
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      · rw [hpv₁, hpv_step]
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
          · exact hnot (Or.inr ⟨y, hyU₀, hpart_step y (hU₀_sub hyU₀)⟩)
        · rintro ⟨hxpv, hnot⟩
          refine ⟨⟨fun hxr₀ => hnot (Or.inr ⟨z₀, Or.inl rfl, hxr₀.symm⟩),
            fun hxz₀ => hnot (Or.inl (Or.inl hxz₀)), hxpv⟩, fun h => ?_⟩
          rcases h with hxU₀ | ⟨y, hyU₀, hy_eq⟩
          · exact hnot (Or.inl (Or.inr hxU₀))
          · rw [hpart_step y (hU₀_sub hyU₀)] at hy_eq
            exact hnot (Or.inr ⟨y, Or.inr hyU₀, hy_eq⟩)
      · intro w hw₁
        have hw_step : w ∈ S_step.baseVars := by
          rcases Finset.mem_union.mp hw₁ with hwp₁ | hwa₁
          · rw [hpar₁] at hwp₁
            exact Finset.mem_union_left _ (Finset.sdiff_subset hwp₁)
          · rw [haux₁] at hwa₁
            exact Finset.mem_union_right _ hwa₁
        rw [himp₁ w hw₁, himp_step w hw_step]
        have hpar_s : S_step.params = S.params.erase z₀ := rfl
        have hset : S_step.params \ U₀ = S.params \ insert z₀ U₀ := by
          rw [hpar_s]
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        ext x
        rw [projOn_apply, projOn_apply, hset]
        by_cases hx_in : x ∈ S.params \ insert z₀ U₀
        · have hxz₀ : x ≠ z₀ := fun h =>
            (Finset.mem_sdiff.mp hx_in).2 (h ▸ Finset.mem_insert_self z₀ U₀)
          simp only [hx_in, ↓reduceIte]
          exact substLin_none_apply_of_ne z₀ x (S.wireImpulse w) hxz₀
        · simp [hx_in]

/-- **Batch `fixUnpairedConst` Specialization with Unrestricted `V ⊆ S.unpairedParams`
(`fixUnpairedConstFinset_full_exists`)**:
specializes any `V ⊆ S.unpairedParams` to `val v` (`v ∈ V`), reducing `effDim` by `V.card`,
preserving `numPairs`, `pairedVars`, `partner`, `auxVars`, `gateVars`, preserving `eLive ∅`
monotonically (`S₂.eLive ∅ ≤ S.eLive ∅`), preserving `S.u0Vars \ V ⊆ S₂.u0Vars`, and recording
`GateSpecializedFrom (W₀ ∪ V) val`. -/
theorem fixUnpairedConstFinset_full_exists {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (origGates : ℕ → SemiGate) (W₀ : Finset ℕ) (val : ℕ → ZMod 2)
    (hgates₀ : ∀ g ∈ S.gateVars, GateSpecializedFrom W₀ val (origGates g) (S.gates g))
    (V : Finset ℕ)
    (hV_sub : V ⊆ S.unpairedParams)
    (hdisj : Disjoint V W₀) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.effDim + V.card = S.effDim ∧
      S₂.numPairs = S.numPairs ∧
      S₂.params = S.params \ V ∧
      S₂.auxVars = S.auxVars ∧
      S₂.gateVars = S.gateVars ∧
      S₂.pairedVars = S.pairedVars ∧
      S₂.partner = S.partner ∧
      S.u0Vars \ V ⊆ S₂.u0Vars ∧
      S₂.eLive ∅ ≤ S.eLive ∅ ∧
      (∀ v, v ∉ V → S₂.gateOutDeg v = S.gateOutDeg v) ∧
      (∀ v, v ∉ V → (S₂.output.wire = some v ↔ S.output.wire = some v)) ∧
      (∀ g ∈ S.gateVars, GateSpecializedFrom (W₀ ∪ V) val (origGates g) (S₂.gates g)) ∧
      (∀ w ∈ S₂.baseVars, S₂.wireImpulse w = projOn (S.params \ V) (S.wireImpulse w)) ∧
      S₂.fullMeasure ≤ S.fullMeasure ∧
      (V.Nonempty → S₂.fullMeasure < S.fullMeasure) := by
  classical
  induction V using Finset.induction_on generalizing S W₀ with
  | empty =>
      refine ⟨S, hcomp, by simp, rfl, by simp, rfl, rfl, rfl, rfl,
        by simp, le_refl _, fun _ _ => rfl, fun _ _ => Iff.rfl, ?_, ?_, le_refl _,
        fun hne => (Finset.not_nonempty_empty hne).elim⟩
      · intro g hg; simpa using hgates₀ g hg
      · intro w hw
        ext x
        rw [projOn_apply]
        simp only [Finset.sdiff_empty]
        by_cases hxp : x ∈ S.params
        · simp [hxp]
        · rw [S.wireImpulse_apply]; simp [hxp]
  | @insert x₀ V₀ hx₀_not ih =>
      have hx₀_in : x₀ ∈ insert x₀ V₀ := Finset.mem_insert_self x₀ V₀
      have hx₀_unp : x₀ ∈ S.unpairedParams := hV_sub hx₀_in
      have hx₀_par : x₀ ∈ S.params := (Finset.mem_sdiff.mp hx₀_unp).1
      let S_step := S.fixUnpairedConst x₀ hx₀_unp (val x₀)
      have hspec := S.fixUnpairedConst_spec hcomp x₀ hx₀_unp (val x₀)
      have hmeas_step : S_step.fullMeasure < S.fullMeasure := by
        unfold fullMeasure
        have heff_s : S_step.effDim + 1 = S.effDim := hspec.2.2.2.1
        have hsm_s : S_step.stepMeasure < S.stepMeasure := hspec.2.2.2.2.2.2.2.2
        have hsemi_s : S_step.semiSize = S.semiSize := hspec.2.2.2.2.1
        omega
      have hdeg_step : ∀ v, v ≠ x₀ → S_step.gateOutDeg v = S.gateOutDeg v := by
        intro v hvx
        have hl_eq :
            (S_step.gateVars.filter fun g => (S_step.gates g).left = some v) =
              (S.gateVars.filter fun g => (S.gates g).left = some v) := by
          ext g
          simp only [S_step, fixUnpairedConst, Finset.mem_filter, rerouteSemiGate]
          by_cases hl : (S.gates g).left = some x₀ <;> simp [hl, hvx.symm]
        have hr_eq :
            (S_step.gateVars.filter fun g => (S_step.gates g).right = some v) =
              (S.gateVars.filter fun g => (S.gates g).right = some v) := by
          ext g
          simp only [S_step, fixUnpairedConst, Finset.mem_filter, rerouteSemiGate]
          by_cases hr : (S.gates g).right = some x₀ <;> simp [hr, hvx.symm]
        have hout_iff : (S_step.output.wire = some v) ↔ (S.output.wire = some v) := by
          dsimp [S_step, fixUnpairedConst, rerouteSemiOutput]
          by_cases ho : S.output.wire = some x₀ <;> simp [ho, hvx.symm]
        unfold gateOutDeg
        rw [hl_eq, hr_eq]
        by_cases ho : S.output.wire = some v
        · simp [ho, hout_iff.mpr ho]
        · have ho' : S_step.output.wire ≠ some v := fun h => ho (hout_iff.mp h)
          simp [ho, ho']
      have hu0_step : S.u0Vars.erase x₀ ⊆ S_step.u0Vars := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hzx, hzu0⟩
        rcases Finset.mem_filter.mp hzu0 with ⟨hz_bp, hzd0⟩
        rcases Finset.mem_sdiff.mp hz_bp with ⟨hz_base, hz_npv⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, hz_npv⟩, ?_⟩
        · rcases Finset.mem_union.mp hz_base with hzp | hza
          · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hzx, hzp⟩)
          · exact Finset.mem_union_right _ hza
        · rw [hdeg_step z hzx]; exact hzd0
      have hlive_sub_step : S_step.liveVars ⊆ S.liveVars.erase x₀ := by
        intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hz_base', hz_nu0'⟩
        have hzx : z ≠ x₀ := by
          intro hEq; subst hEq
          rcases Finset.mem_union.mp hz_base' with hzp' | hza'
          · exact (Finset.mem_erase.mp hzp').1 rfl
          · exact Finset.disjoint_left.mp S.disj_params_aux hx₀_par hza'
        have hz_base : z ∈ S.baseVars := by
          rcases Finset.mem_union.mp hz_base' with hzp' | hza'
          · exact Finset.mem_union_left _ (Finset.mem_erase.mp hzp').2
          · exact Finset.mem_union_right _ hza'
        refine Finset.mem_erase.mpr ⟨hzx, Finset.mem_sdiff.mpr ⟨hz_base, fun hzu0 => ?_⟩⟩
        exact hz_nu0' (hu0_step (Finset.mem_erase.mpr ⟨hzx, hzu0⟩))
      have helive_step : S_step.eLive ∅ ≤ S.eLive ∅ := by
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        unfold eLive
        have hker_top : LinearMap.ker (projOn (∅ : Finset ℕ)) = ⊤ := by
          ext v
          simp only [LinearMap.mem_ker, Submodule.mem_top, iff_true]
          ext z; simp [projOn_apply]
        have hquot_fin : Module.Finite (ZMod 2) (S.quotLiveSpace ∅) :=
          finiteDimensional_of_le_range_projOn S.liveVars _ (by
            rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
        have hsub_map : S_step.quotLiveSpace ∅ ≤ (S.quotLiveSpace ∅).map (projOn S_step.liveVars) := by
          have hq_eq : S_step.quotLiveSpace ∅ =
              Submodule.span (ZMod 2)
                (((S_step.eqIds.image fun e => projOn S_step.liveVars (S_step.eqRow e)) :
                  Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
            unfold quotLiveSpace eqRowSpace
            rw [hker_top, inf_top_eq, Submodule.map_span]
            congr 1; ext v; simp
          rw [hq_eq, Submodule.span_le]
          intro y hy
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
          refine Submodule.mem_map.mpr ⟨projOn S.liveVars (S.eqRow e),
            ⟨S.eqRow e, ⟨Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he)),
              by rw [hker_top]; trivial⟩, rfl⟩, ?_⟩
          ext z
          rw [projOn_apply, projOn_apply, projOn_apply]
          by_cases hzl : z ∈ S_step.liveVars
          · have hzlS : z ∈ S.liveVars := (Finset.mem_erase.mp (hlive_sub_step hzl)).2
            have hzx : z ≠ x₀ := (Finset.mem_erase.mp (hlive_sub_step hzl)).1
            simp only [hzl, hzlS, ↓reduceIte]
            unfold eqRow
            rw [finsetVec_apply, finsetVec_apply]
            have hmem_iff : z ∈ S_step.eqTerms e ↔ z ∈ S.eqTerms e := by
              change z ∈ substEqTerms x₀ none (S.eqTerms e) ↔ z ∈ S.eqTerms e
              unfold substEqTerms
              by_cases hx_in : x₀ ∈ S.eqTerms e <;> simp [hx_in, hzx]
            by_cases hze : z ∈ S.eqTerms e
            · simp [hze, hmem_iff.mpr hze]
            · have hnze : z ∉ S_step.eqTerms e := fun h => hze (hmem_iff.mp h)
              simp [hze, hnze]
          · simp [hzl]
        have hrn := finrank_map_add_finrank_inf_ker (S.quotLiveSpace ∅) (projOn S_step.liveVars)
        have hle1 := Submodule.finrank_mono hsub_map
        omega
      have himp_step : ∀ w ∈ S_step.baseVars,
          S_step.wireImpulse w = projOn (S.params.erase x₀) (S.wireImpulse w) := by
        have hx₀_na : x₀ ∉ S.auxVars :=
          Finset.disjoint_left.mp S.disj_params_aux hx₀_par
        have hhom_eq : ∀ p ∈ S.params.erase x₀, S_step.homImpulse p = S.homImpulse p := by
          intro p hp_er
          rcases Finset.mem_erase.mp hp_er with ⟨hpx, hp_par⟩
          have hspec_p := S.homImpulse_spec p
          unfold homImpulse
          symm
          apply (Classical.choose_spec (S_step.existsUnique_auxSolution_for_rhs (fun _ => 0)
            (fun q => if q = p then 1 else 0))).2 (S.homImpulse p)
          refine ⟨hspec_p.1, fun e he => ?_⟩
          rw [zero_add]
          have haux_inter : S_step.eqTerms e ∩ S_step.auxVars = S.eqTerms e ∩ S.auxVars := by
            ext z
            change z ∈ substEqTerms x₀ none (S.eqTerms e) ∩ S.auxVars ↔ z ∈ S.eqTerms e ∩ S.auxVars
            unfold substEqTerms
            by_cases hx_in : x₀ ∈ S.eqTerms e
            · simp only [hx_in, ↓reduceIte, Finset.mem_inter, Finset.mem_erase]
              exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩,
                fun ⟨h1, h2⟩ => ⟨⟨fun hEq => hx₀_na (hEq ▸ h2), h1⟩, h2⟩⟩
            · simp [hx_in]
          have hpar_sum :
              (∑ z ∈ S_step.eqTerms e ∩ S_step.params, (if z = p then (1 : ZMod 2) else 0)) =
                if p ∈ S.eqTerms e ∩ S.params then 1 else 0 := by
            have hmem_p : p ∈ S_step.eqTerms e ∩ S_step.params ↔ p ∈ S.eqTerms e ∩ S.params := by
              change p ∈ substEqTerms x₀ none (S.eqTerms e) ∩ S.params.erase x₀ ↔
                p ∈ S.eqTerms e ∩ S.params
              unfold substEqTerms
              by_cases hx_in : x₀ ∈ S.eqTerms e <;>
                simp [hx_in, hpx, hp_par]
            by_cases hp_in : p ∈ S.eqTerms e ∩ S.params
            · simp only [hp_in, ↓reduceIte]
              rw [Finset.sum_eq_single p]
              · simp
              · intro q _ hqp; simp [hqp]
              · intro hnot; exact (hnot (hmem_p.mpr hp_in)).elim
            · simp only [hp_in, ↓reduceIte]
              refine Finset.sum_eq_zero fun q hq => ?_
              have hqp : q ≠ p := fun hEq => hp_in (hmem_p.mp (hEq ▸ hq))
              simp [hqp]
          rw [haux_inter, hpar_sum]
          exact hspec_p.2 e he
        intro w hw'
        ext p
        rw [projOn_apply]
        by_cases hp_er : p ∈ S.params.erase x₀
        · rcases Finset.mem_erase.mp hp_er with ⟨hpx, hp_par⟩
          simp only [hp_er, ↓reduceIte]
          rw [S_step.wireImpulse_apply, S.wireImpulse_apply]
          have hp_par' : p ∈ S_step.params := hp_er
          have haux_s : S_step.auxVars = S.auxVars := rfl
          simp only [hp_par', hp_par, ↓reduceIte, haux_s]
          by_cases hwp' : w ∈ S_step.params
          · have hwp : w ∈ S.params := (Finset.mem_erase.mp hwp').2
            simp [hwp', hwp]
          · have hwp : w ∉ S.params := by
              intro h
              rcases Finset.mem_union.mp hw' with h1 | h2
              · exact hwp' h1
              · exact Finset.disjoint_left.mp S.disj_params_aux h h2
            simp [hwp', hwp, congrFun (hhom_eq p hp_er) w]
        · simp only [hp_er, ↓reduceIte]
          rw [S_step.wireImpulse_apply]
          have hp_np' : p ∉ S_step.params := hp_er
          simp [hp_np']
      have hV₀_sub : V₀ ⊆ S_step.unpairedParams := by
        intro v hv
        have hv_unp : v ∈ S.unpairedParams := hV_sub (Finset.mem_insert_of_mem hv)
        rcases Finset.mem_sdiff.mp hv_unp with ⟨hvp, hvnpv⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨fun h => hx₀_not (h ▸ hv), hvp⟩, hvnpv⟩
      have hx₀_not_W₀ : x₀ ∉ W₀ := Finset.disjoint_left.mp hdisj hx₀_in
      have hgates_step : ∀ g ∈ S_step.gateVars,
          GateSpecializedFrom (insert x₀ W₀) val (origGates g) (S_step.gates g) := by
        intro g hg
        exact GateSpecializedFrom.step hx₀_not_W₀ (hgates₀ g hg)
      have hdisj_V₀ : Disjoint V₀ (insert x₀ W₀) := by
        rw [Finset.disjoint_left]
        intro v hv hmem
        rcases Finset.mem_insert.mp hmem with rfl | hw
        · exact hx₀_not hv
        · exact Finset.disjoint_left.mp hdisj (Finset.mem_insert_of_mem hv) hw
      rcases ih S_step hspec.1 (insert x₀ W₀) hgates_step hV₀_sub hdisj_V₀ with
        ⟨S₂, hc₂, heff₂, hnp₂, hpar₂, haux₂, hgv₂, hpv₂, hpart₂, hu0₂, hel₂,
          hdeg₂, hout₂, hgates₂, himp₂, hmeas_le₂, _⟩
      have hW_eq : insert x₀ W₀ ∪ V₀ = W₀ ∪ insert x₀ V₀ := by
        ext z; simp only [Finset.mem_union, Finset.mem_insert]
        exact ⟨by rintro ((rfl | h) | h); exacts [Or.inr (Or.inl rfl), Or.inl h, Or.inr (Or.inr h)],
               by rintro (h | (rfl | h)); exacts [Or.inl (Or.inr h), Or.inl (Or.inl rfl), Or.inr h]⟩
      have hcard_ins : (insert x₀ V₀).card = V₀.card + 1 := Finset.card_insert_of_notMem hx₀_not
      have heff_s : S_step.effDim + 1 = S.effDim := hspec.2.2.2.1
      refine ⟨S₂, hc₂, by omega, hnp₂.trans hspec.2.2.1, ?_, haux₂, hgv₂, hpv₂, hpart₂,
        ?_, le_trans hel₂ helive_step,
        fun v hv_not => (hdeg₂ v (fun h => hv_not (Finset.mem_insert_of_mem h))).trans
          (hdeg_step v (fun h => hv_not (h ▸ hx₀_in))),
        fun v hv_not => (hout₂ v (fun h => hv_not (Finset.mem_insert_of_mem h))).trans (by
          have hvx₀ : v ≠ x₀ := fun h => hv_not (h ▸ hx₀_in)
          dsimp [S_step, fixUnpairedConst, rerouteSemiOutput]
          by_cases hc : S.output.wire = some x₀ <;> simp [hc, hvx₀.symm]),
        fun g hg => hW_eq ▸ hgates₂ g hg,
        ?_,
        le_of_lt (lt_of_le_of_lt hmeas_le₂ hmeas_step),
        fun _ => lt_of_le_of_lt hmeas_le₂ hmeas_step⟩
      · rw [hpar₂]
        change (S.params.erase x₀) \ V₀ = S.params \ insert x₀ V₀
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      · intro z hz
        rcases Finset.mem_sdiff.mp hz with ⟨hzu0, hz_not⟩
        rw [Finset.mem_insert, not_or] at hz_not
        exact hu0₂ (Finset.mem_sdiff.mpr ⟨hu0_step (Finset.mem_erase.mpr ⟨hz_not.1, hzu0⟩), hz_not.2⟩)
      · intro w hw₂
        have hw_step : w ∈ S_step.baseVars := by
          rcases Finset.mem_union.mp hw₂ with hwp₂ | hwa₂
          · rw [hpar₂] at hwp₂
            exact Finset.mem_union_left _ (Finset.sdiff_subset hwp₂)
          · rw [haux₂] at hwa₂
            exact Finset.mem_union_right _ hwa₂
        rw [himp₂ w hw₂, himp_step w hw_step]
        have hset : S_step.params \ V₀ = S.params \ insert x₀ V₀ := by
          change (S.params.erase x₀) \ V₀ = S.params \ insert x₀ V₀
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        ext p
        rw [projOn_apply, projOn_apply, projOn_apply, hset]
        by_cases hp_in : p ∈ S.params \ insert x₀ V₀
        · have hp_er : p ∈ S.params.erase x₀ := by
            rcases Finset.mem_sdiff.mp hp_in with ⟨hpp, hnot⟩
            exact Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ Finset.mem_insert_self x₀ V₀), hpp⟩
          simp [hp_in, hp_er]
        · simp [hp_in]

lemma GateSpecializedFrom.congr_val {W : Finset ℕ} {val₁ val₂ : ℕ → ZMod 2}
    {g₀ g : SemiGate} (hval : ∀ w ∈ W, val₁ w = val₂ w)
    (h : GateSpecializedFrom W val₁ g₀ g) :
    GateSpecializedFrom W val₂ g₀ g := by
  refine ⟨h.1, h.2.1, fun a b => ?_⟩
  rw [h.2.2]
  congr 1
  · cases g₀.left with
    | none => rfl
    | some w =>
        by_cases hw : w ∈ W
        · simp [hw, hval w hw]
        · simp [hw]
  · cases g₀.right with
    | none => rfl
    | some w =>
        by_cases hw : w ∈ W
        · simp [hw, hval w hw]
        · simp [hw]

lemma GateSpecializedFrom.gateChildren_eq_of_notMem {n : ℕ}
    (S T : FairSemiCircuit n) (hgv : T.gateVars = S.gateVars)
    {W : Finset ℕ} {val : ℕ → ZMod 2}
    (hgates : ∀ g ∈ S.gateVars, GateSpecializedFrom W val (S.gates g) (T.gates g))
    {x : ℕ} (hx : x ∉ W) :
    T.gateChildren x = S.gateChildren x := by
  ext g
  simp only [gateChildren, Finset.mem_filter, hgv]
  refine ⟨fun ⟨hg, hlr⟩ => ⟨hg, ?_⟩, fun ⟨hg, hlr⟩ => ⟨hg, ?_⟩⟩
  · rcases hgates g hg with ⟨hL, hR, _⟩
    rcases hlr with hl | hr
    · left
      rcases hL with ⟨hnone, _⟩ | ⟨heq, _⟩
      · rw [hnone] at hl; simp at hl
      · exact heq ▸ hl
    · right
      rcases hR with ⟨hnone, _⟩ | ⟨heq, _⟩
      · rw [hnone] at hr; simp at hr
      · exact heq ▸ hr
  · rcases hgates g hg with ⟨hL, hR, _⟩
    rcases hlr with hl | hr
    · left
      rcases hL with ⟨_, w, hwW, hlw⟩ | ⟨heq, _⟩
      · exact (hx ((Option.some.inj (hl.symm.trans hlw)) ▸ hwW)).elim
      · exact heq.symm ▸ hl
    · right
      rcases hR with ⟨_, w, hwW, hrw⟩ | ⟨heq, _⟩
      · exact (hx ((Option.some.inj (hr.symm.trans hrw)) ▸ hwW)).elim
      · exact heq.symm ▸ hr

/-- Canonical set of all gates in `T.gateVars` that evaluate to a constant across all valid
pair assignments `u ∈ T.inPairZeroSet` (capturing two-pin constant propagation, single-pin value
annihilation such as `OR(1, ·) = 1`, and algebraic cancellations on `Z(P)` simultaneously). -/
noncomputable def semConstGates {n : ℕ} (T : FairSemiCircuit n) : Finset ℕ :=
  @Finset.filter ℕ
    (fun g => ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ)
    (fun _ => Classical.propDecidable _)
    T.gateVars

lemma mem_semConstGates_iff {n : ℕ} (T : FairSemiCircuit n) (g : ℕ) :
    g ∈ T.semConstGates ↔
      g ∈ T.gateVars ∧
      ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ := by
  unfold semConstGates
  exact @Finset.mem_filter ℕ _ (fun _ => Classical.propDecidable _) T.gateVars g

/-- **Semantic Constant-Gate Closure + `none`-Pin Cascade Lower Bound
(`semConstGates_ge_two_mul_minimal_add_nonePin`)**:
for any set `M₀ ⊆ T.semConstGates` of minimal gates and any set `K_pin ⊆ T.gateVars` of `none`-pin
gates (`d ≤ T.effDim`, no dead non-output gates), the full semantic constant set
`K := T.semConstGates` satisfies
`2 * M₀.card + (K_pin \ M₀).card ≤ (K ∪ K_pin ∪ K.biUnion T.gateChildren).card`. -/
theorem semConstGates_ge_two_mul_minimal_add_nonePin {n d : ℕ}
    (T : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : T.ComputesOnPairs f)
    (heff : d ≤ T.effDim)
    (hno_dead : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty)
    (M₀ K_pin : Finset ℕ)
    (hM₀_K : M₀ ⊆ T.semConstGates)
    (hM₀_min : ∀ g ∈ M₀,
      (∀ u ∈ T.gateVars, (T.gates g).left ≠ some u) ∧
      (∀ u ∈ T.gateVars, (T.gates g).right ≠ some u))
    (hKpin_sub : K_pin ⊆ T.gateVars)
    (hKpin_none : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none) :
    let K := T.semConstGates
    2 * M₀.card + (K_pin \ M₀).card ≤
      (K ∪ K_pin ∪ K.biUnion T.gateChildren).card := by
  classical
  intro K
  have hK_sub : K ⊆ T.gateVars := fun g hg => ((T.mem_semConstGates_iff g).mp hg).1
  have hK_val : ∀ g ∈ K, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ :=
    fun g hg => ((T.mem_semConstGates_iff g).mp hg).2
  have hK_closed :
      ∀ g ∈ T.gateVars \ K,
        ¬ (((T.gates g).left = none ∨ ∃ u ∈ K, (T.gates g).left = some u) ∧
           ((T.gates g).right = none ∨ ∃ u ∈ K, (T.gates g).right = some u)) := by
    intro g hg ⟨hL, hR⟩
    rcases Finset.mem_sdiff.mp hg with ⟨hg_gv, hg_not_K⟩
    have hL_c : ∃ γL : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u →
        T.evalOpt u (T.gates g).left = γL := by
      rcases hL with hl0 | ⟨uL, huL, hlu⟩
      · exact ⟨0, fun u _ => by simp [hl0, evalOpt]⟩
      · rcases hK_val uL huL with ⟨γL, hγL⟩
        exact ⟨γL, fun u hu => by rw [hlu]; exact hγL u hu⟩
    have hR_c : ∃ γR : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u →
        T.evalOpt u (T.gates g).right = γR := by
      rcases hR with hr0 | ⟨uR, huR, hru⟩
      · exact ⟨0, fun u _ => by simp [hr0, evalOpt]⟩
      · rcases hK_val uR huR with ⟨γR, hγR⟩
        exact ⟨γR, fun u hu => by rw [hru]; exact hγR u hu⟩
    rcases hL_c with ⟨γL, hγL⟩
    rcases hR_c with ⟨γR, hγR⟩
    apply hg_not_K
    refine (T.mem_semConstGates_iff g).mpr ⟨hg_gv, (T.gates g).op γL γR, fun u hu => ?_⟩
    rw [T.evalVar_gate u hg_gv, hγL u hu, hγR u hu]
  have hK_nondead : ∀ u ∈ K, (T.gateChildren u).Nonempty := by
    intro u huK
    refine hno_dead u (hK_sub huK) fun hout_u => ?_
    rcases hK_val u huK with ⟨γ, hγ⟩
    exact T.output_not_constant_on_inPairZeroSet hdisp hcomp heff hout_u γ hγ
  let K_ext : Finset ℕ := K ∪ K.biUnion T.gateChildren
  have hK_ext_sub_gv : K_ext ⊆ T.gateVars := by
    refine Finset.union_subset hK_sub ?_
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨u, _, hgu⟩
    exact (Finset.mem_filter.mp hgu).1
  let leftFromK : ℕ → ℕ := fun g => (K.filter fun u => (T.gates g).left = some u).card
  let rightFromK : ℕ → ℕ := fun g => (K.filter fun u => (T.gates g).right = some u).card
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
        ∑ u ∈ K, (K_ext.filter fun g => (T.gates g).left = some u).card := by
      simp only [leftFromK, Finset.card_filter]; exact Finset.sum_comm
    have hswR : (∑ g ∈ K_ext, rightFromK g) =
        ∑ u ∈ K, (K_ext.filter fun g => (T.gates g).right = some u).card := by
      simp only [rightFromK, Finset.card_filter]; exact Finset.sum_comm
    rw [hswL, hswR, ← Finset.sum_add_distrib]
    have hone : K.card = ∑ _u ∈ K, (1 : ℕ) := by simp
    rw [hone]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases hK_nondead u hu with ⟨g, hgu⟩
    have hg_ext : g ∈ K_ext := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hgu⟩)
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · have hpos : 0 < (K_ext.filter fun g => (T.gates g).left = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hl⟩⟩
      omega
    · have hpos : 0 < (K_ext.filter fun g => (T.gates g).right = some u).card :=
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
    · have hL0 : leftFromK g = 0 := Finset.card_eq_zero.mpr (by ext u; simp [hl0])
      have := hright_le1 g; dsimp [pinCount]; omega
    · have hR0 : rightFromK g = 0 := Finset.card_eq_zero.mpr (by ext u; simp [hr0])
      have := hleft_le1 g; dsimp [pinCount]; omega
  have hpin_ext_sdiff : ∀ g ∈ K_ext \ K, pinCount g ≤ 1 := by
    intro g hg
    rcases Finset.mem_sdiff.mp hg with ⟨hg_ext, hg_not_K⟩
    have hg_gv : g ∈ T.gateVars := hK_ext_sub_gv hg_ext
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
    ext z; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exacts [h1, h1],
           fun h1 => if h2 : z ∈ K_pin then Or.inl ⟨h1, h2⟩ else Or.inr ⟨h1, h2⟩⟩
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
  have hdisj_pin_ext : Disjoint (K_pin \ K) K_ext := by
    rw [Finset.disjoint_left]
    intro g hg_pk hg_ext
    rcases Finset.mem_sdiff.mp hg_pk with ⟨hg_pin, hg_not_K⟩
    rcases Finset.mem_union.mp hg_ext with hg_K | hg_ch
    · exact hg_not_K hg_K
    · rcases Finset.mem_biUnion.mp hg_ch with ⟨u, huK, hgu⟩
      have hg_gv : g ∈ T.gateVars := hKpin_sub hg_pin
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
      · rintro (⟨⟨_, hgM⟩, hgP⟩ | ⟨hgP, hgNK⟩)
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
  have hsub_final : (K_pin \ K) ∪ K_ext ⊆ K ∪ K_pin ∪ K.biUnion T.gateChildren := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg1 | hg2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hg1).1)
    · rcases Finset.mem_union.mp hg2 with hgK | hgB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hgK)
      · exact Finset.mem_union_right _ hgB
  have hcard_union : ((K_pin \ K) ∪ K_ext).card = (K_pin \ K).card + K_ext.card :=
    Finset.card_union_of_disjoint hdisj_pin_ext
  have hle_final : ((K_pin \ K) ∪ K_ext).card ≤
      (K ∪ K_pin ∪ K.biUnion T.gateChildren).card :=
    Finset.card_le_card hsub_final
  omega

/-- Live auxiliary variables of `S` whose impulse support is completely contained in `U ∪ V`
(and hence collapse to constant zero-impulse wires upon specializing `U` and `V`). -/
noncomputable def specZeroAux {n : ℕ} (S : FairSemiCircuit n) (U V : Finset ℕ) : Finset ℕ :=
  S.liveAuxVars.filter fun a => (S.wireImpulse a).support ⊆ U ∪ V

/-- Total set of base wires `U ∪ V ∪ S.specZeroAux U V` specialized/rerouted to `none` pins. -/
noncomputable def specNoneWires {n : ℕ} (S : FairSemiCircuit n) (U V : Finset ℕ) : Finset ℕ :=
  U ∪ V ∪ S.specZeroAux U V

/-- Gates of `S` incident to at least one wire in `S.specNoneWires U V`. -/
noncomputable def specPinGates {n : ℕ} (S : FairSemiCircuit n) (U V : Finset ℕ) : Finset ℕ :=
  (S.specNoneWires U V).biUnion S.gateChildren

/-- Gates of `S` whose left and right pins both lie in `S.specNoneWires U V`. -/
noncomputable def specBothNoneGates {n : ℕ} (S : FairSemiCircuit n) (U V : Finset ℕ) : Finset ℕ :=
  S.gateVars.filter fun g =>
    (∃ w ∈ S.specNoneWires U V, (S.gates g).left = some w) ∧
    (∃ w ∈ S.specNoneWires U V, (S.gates g).right = some w)

/-- Residual `𝔽₂`-rank of live-auxiliary impulses `a ∈ S.liveAuxVars \ S.specZeroAux U V`
projected onto a candidate isolated-parameter subset `I`. -/
noncomputable def aliasRankOn {n : ℕ} (S : FairSemiCircuit n) (U V I : Finset ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      (((((S.liveAuxVars \ S.specZeroAux U V).image fun a => projOn I (S.wireImpulse a)) :
          Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))))

/-- **Unified Multi-Specialization, Overlap-Cancelled Semantic Cone, Backward-Dead Cascade, and
Alias-Rank Discharging Engine (`multiSpec_cone_dead_emptyBank_psi_bound`)**:
specializing any partner-independent `U_zero ⊆ S.pairedVars` to `0` (`+3 |U_zero|`) and any
`V_const ⊆ S.activeUnpairedParams ∪ U_zero.image S.partner` to `val_V` (`+5 |V_const|`, with
`d + |V_const| ≤ S.effDim`), rerouting all collapsed zero-impulse live auxiliaries
`A_zero := S.specZeroAux U_zero V_const` (`-|A_zero|` on `eLive ∅`), and running the 3-phase
cascade `deletePureDeadAndConstGates_exists` on the full semantic constant closure
`K := T.semConstGates` yields `(T, S', D)` with exact overlap-cancelled gate, `eLive ∅`,
dead-gate `D \ K_all`, isolated-parameter `-7 (|I_iso| - aliasRankOn)`, and `-4 qHomFree` credits. -/
theorem multiSpec_cone_dead_emptyBank_psi_bound {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (hcan : S.IsFullCanonicalEmptyBank f)
    (heff : d + 1 ≤ S.effDim)
    (U_zero : Finset ℕ)
    (hU_sub : U_zero ⊆ S.pairedVars)
    (hU_indep : ∀ z ∈ U_zero, S.partner z ∉ U_zero)
    (V_const : Finset ℕ)
    (hV_sub : V_const ⊆ S.activeUnpairedParams ∪ U_zero.image S.partner)
    (heff_V : d + V_const.card ≤ S.effDim)
    (val_V : ℕ → ZMod 2)
    (M₀_ext : Finset ℕ)
    (hExt_sub : M₀_ext ⊆ S.specPinGates U_zero V_const \ S.specBothNoneGates U_zero V_const)
    (hExt_min : ∀ g ∈ M₀_ext,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hExt_ann : ∀ g ∈ M₀_ext,
      ∃ w ∈ U_zero ∪ V_const, ∃ γ : ZMod 2,
        let c := if w ∈ U_zero then (0 : ZMod 2) else val_V w
        ((S.gates g).left = some w ∧ ∀ b : ZMod 2, (S.gates g).op c b = γ) ∨
        ((S.gates g).right = some w ∧ ∀ a : ZMod 2, (S.gates g).op a c = γ)) :
    ∃ (T S' : FairSemiCircuit n) (D : Finset ℕ),
      let K := T.semConstGates
      let K_all := K ∪ S.specPinGates U_zero V_const ∪ K.biUnion S.gateChildren
      T.ComputesOnPairs f ∧
      T.effDim + V_const.card = S.effDim ∧
      T.gateVars = S.gateVars ∧
      T.output.wire = S.output.wire ∧
      (∃ val_T : ℕ → ZMod 2,
        (∀ u ∈ U_zero, val_T u = 0) ∧
        (∀ v ∈ V_const, val_T v = val_V v) ∧
        ∀ g ∈ S.gateVars,
          GateSpecializedFrom (S.specNoneWires U_zero V_const) val_T (S.gates g) (T.gates g)) ∧
      S.specBothNoneGates U_zero V_const ∪ M₀_ext ⊆ K ∧
      K ⊆ S.gateVars ∧
      D ⊆ S.gateVars \ K ∧
      (∀ u ∈ S.gateVars \ K, S.output.wire ≠ some u → S.gateChildren u ⊆ K ∪ D → u ∈ D) ∧
      S'.ComputesOnPairs f ∧
      S'.fullMeasure ≤ S.fullMeasure ∧
      (U_zero.Nonempty ∨ V_const.Nonempty ∨ (K_all ∪ D).Nonempty →
        S'.fullMeasure < S.fullMeasure) ∧
      ∀ I_iso : Finset ℕ,
        I_iso ⊆ (S.activeUnpairedParams ∪ U_zero.image S.partner) \ V_const →
        (∀ v ∈ I_iso, S.gateChildren v ⊆ K ∪ D) →
        S.aliasRankOn U_zero V_const I_iso ≤ I_iso.card ∧
        S'.psiPotential ∅ +
          ((M₀_ext.card + (∑ w ∈ S.specNoneWires U_zero V_const, (S.gateChildren w).card) +
              (D \ K_all).card) : ℤ) +
          ((S.specZeroAux U_zero V_const).card : ℤ) +
          7 * ((I_iso.card : ℤ) - (S.aliasRankOn U_zero V_const I_iso : ℤ)) +
          4 * (S'.qHomFree : ℤ) ≤
        S.psiPotential ∅ + 3 * (U_zero.card : ℤ) + 5 * (V_const.card : ℤ) := by
  classical
  have hred : S.IsEmptyBankReduced f := hcan.1.1
  let Pool : Finset ℕ := S.activeUnpairedParams ∪ U_zero.image S.partner
  have hdisj_UV : Disjoint U_zero V_const := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rcases Finset.mem_union.mp (hV_sub hv) with hva | hvp
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 (hU_sub hu)
    · rcases Finset.mem_image.mp hvp with ⟨z, hz, hEq⟩
      exact hU_indep z hz (hEq ▸ hu)
  have hPool_par : Pool ⊆ S.params := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxa | hxp
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxa).1).1
    · rcases Finset.mem_image.mp hxp with ⟨z, hz, rfl⟩
      exact S.paired_sub (S.partner_mem z (hU_sub hz))
  have hU_par : U_zero ⊆ S.params := Finset.Subset.trans hU_sub S.paired_sub
  have hV_par : V_const ⊆ S.params := Finset.Subset.trans hV_sub hPool_par
  let val₀ : ℕ → ZMod 2 := fun z => if z ∈ U_zero then 0 else val_V z
  rcases S.fixPairedZeroFinset_full_exists hcomp S.gates ∅ val₀
      (fun g _ => GateSpecializedFrom.empty val₀ (S.gates g))
      U_zero hU_sub hU_indep (Finset.disjoint_empty_right U_zero)
      (fun u hu => by simp [val₀, hu]) with
    ⟨S₁, hc₁, heff₁, hnp₁, hpar₁, haux₁, hgv₁, hpv₁, hpart₁, hu0₁, hel₁,
      hdeg₁, hout₁, hgates₁, himp₁, hmeas_le₁, hmeas_lt₁⟩
  have hgates₁' : ∀ g ∈ S₁.gateVars, GateSpecializedFrom U_zero val₀ (S.gates g) (S₁.gates g) := by
    intro g hg; simpa [hgv₁] using hgates₁ g (hgv₁ ▸ hg)
  have hV_sub₁ : V_const ⊆ S₁.unpairedParams := by
    intro v hv
    have hv_not_U : v ∉ U_zero := Finset.disjoint_right.mp hdisj_UV hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hpar₁]; exact Finset.mem_sdiff.mpr ⟨hV_par hv, hv_not_U⟩
    · rw [hpv₁]
      intro hpv
      rcases Finset.mem_sdiff.mp hpv with ⟨hvpvS, hv_not_uu⟩
      rcases Finset.mem_union.mp (hV_sub hv) with hva | hvp
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 hvpvS
      · exact hv_not_uu (Finset.mem_union_right _ hvp)
  rcases S₁.fixUnpairedConstFinset_full_exists hc₁ S.gates U_zero val₀
      hgates₁' V_const hV_sub₁ hdisj_UV.symm with
    ⟨S₂, hc₂, heff₂, hnp₂, hpar₂, haux₂, hgv₂, hpv₂, hpart₂, hu0₂, hel₂,
      hdeg₂, hout₂, hgates₂, himp₂, hmeas_le₂, hmeas_lt₂⟩
  have hpar₂_eq : S₂.params = S.params \ (U_zero ∪ V_const) := by
    rw [hpar₂, hpar₁]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  let A_zero : Finset ℕ := S.specZeroAux U_zero V_const
  have hA_aux : A_zero ⊆ S.auxVars := fun a ha =>
    (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
  have hdisj_A_UV : Disjoint A_zero (U_zero ∪ V_const) := by
    rw [Finset.disjoint_left]
    intro a ha huv
    exact Finset.disjoint_right.mp S.disj_params_aux (hA_aux ha)
      (Finset.union_subset hU_par hV_par huv)
  have hA_sub₂ : A_zero ⊆ S₂.liveVars ∩ S₂.auxVars := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_la, _⟩
    rcases Finset.mem_inter.mp ha_la with ⟨ha_live, ha_aux⟩
    have ha_not_UV : a ∉ U_zero ∪ V_const := Finset.disjoint_left.mp hdisj_A_UV ha
    have ha_not_U : a ∉ U_zero := fun h => ha_not_UV (Finset.mem_union_left _ h)
    have ha_not_V : a ∉ V_const := fun h => ha_not_UV (Finset.mem_union_right _ h)
    have hdeg_a₂ : S₂.gateOutDeg a = S.gateOutDeg a :=
      (hdeg₂ a ha_not_V).trans (hdeg₁ a ha_not_U)
    have ha_aux₂ : a ∈ S₂.auxVars := by rw [haux₂, haux₁]; exact ha_aux
    refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux₂, ?_⟩, ha_aux₂⟩
    intro hu0_a₂
    have hd0 : S.gateOutDeg a = 0 := hdeg_a₂ ▸ (Finset.mem_filter.mp hu0_a₂).2
    exact (Finset.mem_sdiff.mp ha_live).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux,
        fun hpv => Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) ha_aux⟩, hd0⟩)
  have hA_imp0₂ : ∀ a ∈ A_zero, S₂.wireImpulse a = 0 := by
    intro a ha
    have ha_supp : (S.wireImpulse a).support ⊆ U_zero ∪ V_const := (Finset.mem_filter.mp ha).2
    have ha_aux : a ∈ S.auxVars := hA_aux ha
    have ha_b₂ : a ∈ S₂.baseVars := Finset.mem_union_right _ (by rw [haux₂, haux₁]; exact ha_aux)
    have ha_b₁ : a ∈ S₁.baseVars := Finset.mem_union_right _ (by rw [haux₁]; exact ha_aux)
    rw [himp₂ a ha_b₂, himp₁ a ha_b₁]
    ext p
    rw [projOn_apply, projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hp₂ : p ∈ S₁.params \ V_const
    · have hp_par₂ : p ∈ S.params \ (U_zero ∪ V_const) := by
        rw [← hpar₂_eq, hpar₂]; exact hp₂
      have hp_not_UV : p ∉ U_zero ∪ V_const := (Finset.mem_sdiff.mp hp_par₂).2
      have hp_not_supp : p ∉ (S.wireImpulse a).support := fun hs => hp_not_UV (ha_supp hs)
      have h0 : S.wireImpulse a p = 0 := Finsupp.notMem_support_iff.mp hp_not_supp
      have hp₁ : p ∈ S.params \ U_zero := by rw [← hpar₁]; exact (Finset.mem_sdiff.mp hp₂).1
      simp [hp₂, hp₁, h0]
    · simp [hp₂]
  let val : ℕ → ZMod 2 := fun z =>
    if z ∈ U_zero then 0 else if z ∈ V_const then val_V z else S₂.evalVar 0 z
  have hval_UV : ∀ w ∈ U_zero ∪ V_const, val₀ w = val w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwu | hwv
    · simp [val₀, val, hwu]
    · have hnotu : w ∉ U_zero := Finset.disjoint_right.mp hdisj_UV hwv
      simp [val₀, val, hnotu, hwv]
  have hgates₂' : ∀ g ∈ S₂.gateVars,
      GateSpecializedFrom (U_zero ∪ V_const) val (S.gates g) (S₂.gates g) := by
    intro g hg
    have hg₁ : g ∈ S₁.gateVars := hgv₂ ▸ hg
    exact GateSpecializedFrom.congr_val hval_UV (hgates₂ g hg₁)
  have hval_A : ∀ a ∈ A_zero, val a = S₂.evalVar 0 a := by
    intro a ha
    have ha_not_UV : a ∉ U_zero ∪ V_const := Finset.disjoint_left.mp hdisj_A_UV ha
    have hnu : a ∉ U_zero := fun h => ha_not_UV (Finset.mem_union_left _ h)
    have hnv : a ∉ V_const := fun h => ha_not_UV (Finset.mem_union_right _ h)
    simp [val, hnu, hnv]
  rcases S₂.rerouteZeroImpulseLiveFinset_exists hc₂ S.gates (U_zero ∪ V_const) val
      hgates₂' A_zero hA_sub₂ hA_imp0₂ hdisj_A_UV hval_A with
    ⟨T, hc₃, hpar₃, hpv₃, hpart₃, haux₃, _, hgv₃, heff₃, hnp₃, hel₃,
      hA_u0₃, hu0_sub₃, _, himp₃, hgates₃, hout₃, hmeas₃⟩
  let W_none : Finset ℕ := S.specNoneWires U_zero V_const
  have hgvT : T.gateVars = S.gateVars := hgv₃.trans (hgv₂.trans hgv₁)
  have hgatesT : ∀ g ∈ S.gateVars, GateSpecializedFrom W_none val (S.gates g) (T.gates g) := by
    intro g hg
    exact hgates₃ g ((hgv₂.trans hgv₁).symm ▸ hg)
  have hW_base : W_none ⊆ S.baseVars := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.Subset.trans hU_par Finset.subset_union_left
    · exact Finset.Subset.trans hV_par Finset.subset_union_left
    · exact Finset.Subset.trans hA_aux Finset.subset_union_right
  have hW_not_gate : ∀ u ∈ S.gateVars, u ∉ W_none := by
    intro u hu hw
    rcases Finset.mem_union.mp (hW_base hw) with hp | ha
    · exact Finset.disjoint_left.mp S.disj_params_gates hp hu
    · exact Finset.disjoint_left.mp S.disj_aux_gates ha hu
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gv, hwOut_eq, _⟩
  have hwOut_not_W : wOut ∉ W_none := hW_not_gate wOut hwOut_gv
  have houtT_eq : T.output.wire = S.output.wire := by
    have hnu : wOut ∉ U_zero := fun h => hwOut_not_W (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnv : wOut ∉ V_const := fun h => hwOut_not_W (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hna : wOut ∉ A_zero := fun h => hwOut_not_W (Finset.mem_union_right _ h)
    have h1 : T.output.wire = some wOut :=
      (hout₃ wOut hna).mpr ((hout₂ wOut hnv).mpr ((hout₁ wOut hnu).mpr hwOut_eq))
    exact h1.trans hwOut_eq.symm
  have hchT_gate : ∀ u ∈ S.gateVars, T.gateChildren u = S.gateChildren u := fun u hu =>
    GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT (hW_not_gate u hu)
  have hno_dead_S := S.emptyBankReduced_no_dead_gate hcomp hred
  have hno_deadT : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty := by
    intro u hu hout_u
    have huS : u ∈ S.gateVars := hgvT ▸ hu
    rw [hchT_gate u huS]
    exact hno_dead_S u huS (houtT_eq ▸ hout_u)
  have hno_none_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none :=
    fun g hg => S.emptyBankReduced_no_const_pin hcomp hred hg
  have hno_dup_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ (S.gates g).right :=
    fun g hg => S.emptyBankReduced_no_dup_gate_pins hcomp hred hg
  have hl_none : ∀ g ∈ S.gateVars,
      ((T.gates g).left = none ↔ ∃ w ∈ W_none, (S.gates g).left = some w) :=
    fun g hg => GateSpecializedFrom.left_eq_none_iff (hno_none_S g hg).1 (hgatesT g hg)
  have hr_none : ∀ g ∈ S.gateVars,
      ((T.gates g).right = none ↔ ∃ w ∈ W_none, (S.gates g).right = some w) :=
    fun g hg => GateSpecializedFrom.right_eq_none_iff (hno_none_S g hg).2 (hgatesT g hg)
  have hov := overlap_cancellation_nonePin_card_eq S T hgvT hno_none_S hno_dup_S W_none hl_none hr_none
  let K_pin : Finset ℕ := S.specPinGates U_zero V_const
  let M₀_in : Finset ℕ := S.specBothNoneGates U_zero V_const
  have hM₀_in_eq :
      (S.gateVars.filter fun g => (T.gates g).left = none ∧ (T.gates g).right = none) = M₀_in := by
    ext g
    simp only [M₀_in, specBothNoneGates, Finset.mem_filter]
    exact ⟨fun ⟨hg, h1, h2⟩ => ⟨hg, (hl_none g hg).mp h1, (hr_none g hg).mp h2⟩,
           fun ⟨hg, h1, h2⟩ => ⟨hg, (hl_none g hg).mpr h1, (hr_none g hg).mpr h2⟩⟩
  change _ ∧ _ ∧ _ ∧ _ at hov
  rw [hM₀_in_eq] at hov
  rcases hov with ⟨hM₀_in_sub, hM₀_in_prop, _, hov_card⟩
  let M₀ : Finset ℕ := M₀_in ∪ M₀_ext
  let K : Finset ℕ := T.semConstGates
  have hK_sub_S : K ⊆ S.gateVars := fun g hg => hgvT ▸ ((T.mem_semConstGates_iff g).mp hg).1
  have hK_sub_T : K ⊆ T.gateVars := fun g hg => ((T.mem_semConstGates_iff g).mp hg).1
  have hK_val : ∀ g ∈ K, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ :=
    fun g hg => ((T.mem_semConstGates_iff g).mp hg).2
  have hKpin_sub_S : K_pin ⊆ S.gateVars := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨w, _, hgw⟩
    exact (Finset.mem_filter.mp hgw).1
  have hKpin_sub_T : K_pin ⊆ T.gateVars := hgvT.symm ▸ hKpin_sub_S
  have hKpin_none : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none := by
    intro g hg
    have hgS : g ∈ S.gateVars := hKpin_sub_S hg
    rcases Finset.mem_biUnion.mp hg with ⟨w, hwW, hgw⟩
    rcases (Finset.mem_filter.mp hgw).2 with hl | hr
    · exact Or.inl ((hl_none g hgS).mpr ⟨w, hwW, hl⟩)
    · exact Or.inr ((hr_none g hgS).mpr ⟨w, hwW, hr⟩)
  have hM₀_K : M₀ ⊆ K := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgin | hgext
    · have hgT : g ∈ T.gateVars := hKpin_sub_T (hM₀_in_sub hgin)
      exact (T.mem_semConstGates_iff g).mpr ⟨hgT, (hM₀_in_prop g hgin).2⟩
    · have hgS : g ∈ S.gateVars := hKpin_sub_S (Finset.mem_sdiff.mp (hExt_sub hgext)).1
      have hgT : g ∈ T.gateVars := hgvT.symm ▸ hgS
      rcases hExt_ann g hgext with ⟨w, hwUV, γ, hann⟩
      have hwW : w ∈ W_none := Finset.mem_union_left _ hwUV
      have hval_w : val w = if w ∈ U_zero then 0 else val_V w := (hval_UV w hwUV).symm
      refine (T.mem_semConstGates_iff g).mpr ⟨hgT, γ, fun u _ => ?_⟩
      rw [T.evalVar_gate u hgT]
      have hg_sp := hgatesT g hgS
      rcases hann with ⟨hlw, hL_ann⟩ | ⟨hrw, hR_ann⟩
      · have hln : (T.gates g).left = none := (hl_none g hgS).mpr ⟨w, hwW, hlw⟩
        rw [hln]
        change (T.gates g).op 0 (T.evalOpt u (T.gates g).right) = γ
        rw [hg_sp.2.2 0 (T.evalOpt u (T.gates g).right), hlw]
        simp only [hwW, ↓reduceIte, zero_add, hval_w]
        exact hL_ann _
      · have hrn : (T.gates g).right = none := (hr_none g hgS).mpr ⟨w, hwW, hrw⟩
        rw [hrn]
        change (T.gates g).op (T.evalOpt u (T.gates g).left) 0 = γ
        rw [hg_sp.2.2 (T.evalOpt u (T.gates g).left) 0, hrw]
        simp only [hwW, ↓reduceIte, zero_add, hval_w]
        exact hR_ann _
  have hM₀_minT : ∀ g ∈ M₀,
      (∀ u ∈ T.gateVars, (T.gates g).left ≠ some u) ∧
      (∀ u ∈ T.gateVars, (T.gates g).right ≠ some u) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgin | hgext
    · exact (hM₀_in_prop g hgin).1
    · have hgS : g ∈ S.gateVars := hKpin_sub_S (Finset.mem_sdiff.mp (hExt_sub hgext)).1
      refine ⟨fun u huT hlu => ?_, fun u huT hru => ?_⟩
      · have huS : u ∈ S.gateVars := hgvT ▸ huT
        have hm : g ∈ T.gateChildren u := Finset.mem_filter.mpr ⟨hgvT.symm ▸ hgS, Or.inl hlu⟩
        rw [hchT_gate u huS] at hm
        rcases (Finset.mem_filter.mp hm).2 with hlS | hrS
        · exact (hExt_min g hgext).1 u huS hlS
        · rcases (hgatesT g hgS).1 with ⟨hln, _⟩ | ⟨heq, _⟩
          · rw [hln] at hlu; simp at hlu
          · exact (hExt_min g hgext).1 u huS (heq ▸ hlu)
      · have huS : u ∈ S.gateVars := hgvT ▸ huT
        have hm : g ∈ T.gateChildren u := Finset.mem_filter.mpr ⟨hgvT.symm ▸ hgS, Or.inr hru⟩
        rw [hchT_gate u huS] at hm
        rcases (Finset.mem_filter.mp hm).2 with hlS | hrS
        · rcases (hgatesT g hgS).2.1 with ⟨hrn, _⟩ | ⟨heq, _⟩
          · rw [hrn] at hru; simp at hru
          · exact (hExt_min g hgext).2 u huS (heq ▸ hru)
        · exact (hExt_min g hgext).2 u huS hrS
  have heffT_add : T.effDim + V_const.card = S.effDim := by
    rw [heff₃]; exact heff₂.trans heff₁
  have heffT_ge : d ≤ T.effDim := by omega
  have hbi_eq : K.biUnion T.gateChildren = K.biUnion S.gateChildren := by
    ext g
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨u, huK, hgu⟩ => ⟨u, huK, (hchT_gate u (hK_sub_S huK)) ▸ hgu⟩,
           fun ⟨u, huK, hgu⟩ => ⟨u, huK, (hchT_gate u (hK_sub_S huK)).symm ▸ hgu⟩⟩
  let K_all : Finset ℕ := K ∪ K_pin ∪ K.biUnion S.gateChildren
  have hcone_card : M₀_ext.card + (∑ w ∈ W_none, (S.gateChildren w).card) ≤ K_all.card := by
    have h1 := T.semConstGates_ge_two_mul_minimal_add_nonePin hdisp hc₃ heffT_ge hno_deadT
      M₀ K_pin hM₀_K hM₀_minT hKpin_sub_T hKpin_none
    change 2 * M₀.card + (K_pin \ M₀).card ≤ (K ∪ K_pin ∪ K.biUnion T.gateChildren).card at h1
    rw [hbi_eq] at h1
    change 2 * M₀.card + (K_pin \ M₀).card ≤ K_all.card at h1
    have h2 := hov_card M₀_ext hExt_sub
    change 2 * M₀.card + (K_pin \ M₀).card =
      M₀_ext.card + ∑ w ∈ W_none, (S.gateChildren w).card at h2
    omega
  rcases T.deletePureDeadAndConstGates_exists hc₃ K K_pin hK_sub_T hK_val hKpin_sub_T hKpin_none with
    ⟨D, S', hD_subT, hc', hpar₄, hpv₄, hpart₄, haux₄, heq₄, himp₄, hgv₄, hcard₄,
      hdead_certT, hdeg0₄, hiso₄, hmeas_le₄, hmeas_lt₄⟩
  rw [hbi_eq] at hcard₄ hmeas_lt₄
  change S'.gateVars.card + (K_all ∪ D).card = T.gateVars.card at hcard₄
  rw [hgvT] at hcard₄
  have hD_subS : D ⊆ S.gateVars \ K := hgvT ▸ hD_subT
  have hKD_card : (K_all ∪ D).card = K_all.card + (D \ K_all).card := by
    have hun : K_all ∪ (D \ K_all) = K_all ∪ D := Finset.union_sdiff_self_eq_union
    have hdj : Disjoint K_all (D \ K_all) := Finset.disjoint_sdiff
    rw [← hun, Finset.card_union_of_disjoint hdj]
  have hcred₄ := psiPotential_sub_gates_exact_credit_emptyBank T S'
    hpar₄ hpv₄ (fun _ _ => by rw [hpart₄]) haux₄ (le_of_eq heq₄) hdeg0₄
  have hel_all : S'.eLive ∅ + A_zero.card ≤ S.eLive ∅ := by
    have h4 := hcred₄.2.2.1
    omega
  have hmeas_le_all : S'.fullMeasure ≤ S.fullMeasure :=
    le_trans hmeas_le₄ (hmeas₃ ▸ le_trans hmeas_le₂ hmeas_le₁)
  have hmeas_lt_all :
      U_zero.Nonempty ∨ V_const.Nonempty ∨ (K_all ∪ D).Nonempty →
        S'.fullMeasure < S.fullMeasure := by
    rintro (hU_ne | hV_ne | hKD_ne)
    · exact lt_of_le_of_lt (le_trans hmeas_le₄ (hmeas₃ ▸ hmeas_le₂)) (hmeas_lt₁ hU_ne)
    · exact lt_of_le_of_lt (hmeas₃ ▸ hmeas_le₄) (lt_of_lt_of_le (hmeas_lt₂ hV_ne) hmeas_le₁)
    · exact lt_of_lt_of_le (hmeas_lt₄ hKD_ne) (hmeas₃ ▸ le_trans hmeas_le₂ hmeas_le₁)
  have hval_T_ex :
      ∃ val_T : ℕ → ZMod 2,
        (∀ u ∈ U_zero, val_T u = 0) ∧
        (∀ v ∈ V_const, val_T v = val_V v) ∧
        ∀ g ∈ S.gateVars, GateSpecializedFrom W_none val_T (S.gates g) (T.gates g) := by
    refine ⟨val, fun u hu => by simp [val, hu], fun v hv => ?_, hgatesT⟩
    have hnu : v ∉ U_zero := Finset.disjoint_right.mp hdisj_UV hv
    simp [val, hnu, hv]
  have hdead_certS :
      ∀ u ∈ S.gateVars \ K, S.output.wire ≠ some u → S.gateChildren u ⊆ K ∪ D → u ∈ D := by
    intro u hu hout_u hsub_u
    exact hdead_certT u (hgvT.symm ▸ hu) (houtT_eq.symm ▸ hout_u)
      ((hchT_gate u (Finset.mem_sdiff.mp hu).1).symm ▸ hsub_u)
  refine ⟨T, S', D, hc₃, heffT_add, hgvT, houtT_eq, hval_T_ex, hM₀_K, hK_sub_S, hD_subS,
    hdead_certS, hc', hmeas_le_all, hmeas_lt_all, ?_⟩
  intro I_iso hI_sub hI_ch
  -- Structural parameter/pair/effDim identities between `S'` and `S`:
  have hpar'_eq : S'.params = S.params \ (U_zero ∪ V_const) :=
    hpar₄.trans (hpar₃.trans hpar₂_eq)
  have hpv'_eq : S'.pairedVars = S.pairedVars \ (U_zero ∪ U_zero.image S.partner) :=
    hpv₄.trans (hpv₃.trans (hpv₂.trans hpv₁))
  have haux'_eq : S'.auxVars = S.auxVars :=
    haux₄.trans (haux₃.trans (haux₂.trans haux₁))
  have hhalf'_eq : S'.halfPairs = S₂.halfPairs := by
    unfold halfPairs
    rw [hpv₄, hpv₃, hpart₄, hpart₃]
  have hnp'_add : S'.numPairs + U_zero.card = S.numPairs := by
    have h1 : S'.numPairs = S₂.numPairs := congrArg Finset.card hhalf'_eq
    rw [h1, hnp₂]; exact hnp₁
  have heff'_add : S'.effDim + V_const.card = S.effDim := by
    have h1 : S'.effDim = S₂.effDim := by
      unfold effDim numPairs
      rw [hpar₄, hpar₃, hhalf'_eq]
    rw [h1]; exact heff₂.trans heff₁
  -- Exact decomposition of `S'.unpairedParams`:
  have hdisj_act_img : Disjoint S.activeUnpairedParams (U_zero.image S.partner) := by
    rw [Finset.disjoint_left]
    intro x hxa hxp
    rcases Finset.mem_image.mp hxp with ⟨z, hz, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxa).1).2 (S.partner_mem z (hU_sub hz))
  have himg_card : (U_zero.image S.partner).card = U_zero.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hEq => ?_
    calc
      x = S.partner (S.partner x) := (S.partner_invol x (hU_sub hx)).symm
      _ = S.partner (S.partner y) := by rw [hEq]
      _ = y := S.partner_invol y (hU_sub hy)
  have hPool_card : Pool.card = S.activeUnpairedParams.card + U_zero.card := by
    dsimp [Pool]
    rw [Finset.card_union_of_disjoint hdisj_act_img, himg_card]
  have hPool_sd_card : (Pool \ V_const).card + V_const.card = Pool.card :=
    Finset.card_sdiff_add_card_eq_card hV_sub
  have hdisj_u0_Pool : Disjoint S.u0UnpairedParams Pool := by
    rw [Finset.disjoint_left]
    intro x hxu0 hxP
    rcases Finset.mem_inter.mp hxu0 with ⟨hx_unp, hx_u0⟩
    rcases Finset.mem_union.mp hxP with hxa | hxp
    · exact (Finset.mem_sdiff.mp hxa).2 hx_u0
    · rcases Finset.mem_image.mp hxp with ⟨z, hz, rfl⟩
      exact (Finset.mem_sdiff.mp hx_unp).2 (S.partner_mem z (hU_sub hz))
  have hunp'_eq : S'.unpairedParams = S.u0UnpairedParams ∪ (Pool \ V_const) := by
    ext x
    simp only [unpairedParams, hpar'_eq, hpv'_eq, Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hxp, hxnU, hxnV⟩, hnot_pv'⟩
      by_cases hxpv : x ∈ S.pairedVars
      · right
        have hxu_img : x ∈ U_zero.image S.partner := by
          by_contra hni
          exact hnot_pv' ⟨hxpv, hxnU, hni⟩
        exact ⟨Finset.mem_union_right _ hxu_img, hxnV⟩
      · by_cases hxu0 : x ∈ S.u0Vars
        · left
          exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hxpv⟩, hxu0⟩
        · right
          exact ⟨Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hxpv⟩, hxu0⟩), hxnV⟩
    · rintro (hxu0 | ⟨hxP, hxnV⟩)
      · rcases Finset.mem_inter.mp hxu0 with ⟨hx_unp, _⟩
        rcases Finset.mem_sdiff.mp hx_unp with ⟨hxp, hxpv⟩
        have hxnU : x ∉ U_zero := fun h => hxpv (hU_sub h)
        have hxnV' : x ∉ V_const := fun h =>
          Finset.disjoint_left.mp hdisj_u0_Pool hxu0 (hV_sub h)
        exact ⟨⟨hxp, hxnU, hxnV'⟩, fun h => hxpv h.1⟩
      · have hxp : x ∈ S.params := hPool_par hxP
        rcases Finset.mem_union.mp hxP with hxa | hxp_img
        · have hx_unp : x ∈ S.unpairedParams := (Finset.mem_sdiff.mp hxa).1
          have hxpv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx_unp).2
          exact ⟨⟨hxp, fun h => hxpv (hU_sub h), hxnV⟩, fun h => hxpv h.1⟩
        · rcases Finset.mem_image.mp hxp_img with ⟨z, hz, rfl⟩
          have hznU : S.partner z ∉ U_zero := hU_indep z hz
          exact ⟨⟨hxp, hznU, hxnV⟩, fun h => h.2.2 hxp_img⟩
  -- Every old `x ∈ S.u0UnpairedParams` stays in `S'.u0UnpairedParams`:
  have hu0_sub_S' : S.u0Vars \ V_const ⊆ S'.u0Vars := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzu0, hznV⟩
    have hzu0_T : z ∈ T.u0Vars := hu0_sub₃ (hu0₂ (Finset.mem_sdiff.mpr ⟨hu0₁ hzu0, hznV⟩))
    rcases Finset.mem_filter.mp hzu0_T with ⟨hz_bpT, hzd0_T⟩
    rcases Finset.mem_sdiff.mp hz_bpT with ⟨hz_bT, hz_npvT⟩
    have hz_b' : z ∈ S'.baseVars := by
      unfold baseVars at hz_bT ⊢; rw [hpar₄, haux₄]; exact hz_bT
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_b', by rw [hpv₄]; exact hz_npvT⟩, ?_⟩
    exact hdeg0₄ z hz_bT hzd0_T
  have hu0Unp_old_sub : S.u0UnpairedParams ⊆ S'.u0UnpairedParams := by
    intro x hx
    have hxnV : x ∉ V_const := fun h =>
      Finset.disjoint_left.mp hdisj_u0_Pool hx (hV_sub h)
    have hxu0' : x ∈ S'.u0Vars :=
      hu0_sub_S' (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hxnV⟩)
    exact Finset.mem_inter.mpr ⟨hunp'_eq ▸ Finset.mem_union_left _ hx, hxu0'⟩
  let I_all : Finset ℕ := S'.u0UnpairedParams \ S.u0UnpairedParams
  have hI_all_sub : I_all ⊆ Pool \ V_const := by
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxu0', hxn_old⟩
    have hx_unp' : x ∈ S'.unpairedParams := (Finset.mem_inter.mp hxu0').1
    rw [hunp'_eq] at hx_unp'
    rcases Finset.mem_union.mp hx_unp' with h1 | h2
    · exact (hxn_old h1).elim
    · exact h2
  have hact'_eq : S'.activeUnpairedParams = (Pool \ V_const) \ I_all := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_sdiff.mp hx with ⟨hx_unp', hx_nu0'⟩
      rw [hunp'_eq] at hx_unp'
      rcases Finset.mem_union.mp hx_unp' with h1 | h2
      · exact (hx_nu0' (Finset.mem_inter.mp (hu0Unp_old_sub h1)).2).elim
      · refine Finset.mem_sdiff.mpr ⟨h2, fun hI => ?_⟩
        exact hx_nu0' (Finset.mem_inter.mp (Finset.mem_sdiff.mp hI).1).2
    · intro hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxPV, hnot_I⟩
      have hx_unp' : x ∈ S'.unpairedParams := hunp'_eq ▸ Finset.mem_union_right _ hxPV
      refine Finset.mem_sdiff.mpr ⟨hx_unp', fun hxu0' => hnot_I ?_⟩
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hx_unp', hxu0'⟩, ?_⟩
      intro hx_old
      exact Finset.disjoint_left.mp hdisj_u0_Pool hx_old (Finset.mem_sdiff.mp hxPV).1
  have hact'_card : S'.activeUnpairedParams.card + I_all.card = (Pool \ V_const).card := by
    rw [hact'_eq]
    exact Finset.card_sdiff_add_card_eq_card hI_all_sub
  -- Verify `I_iso ⊆ I_all`:
  have hI_iso_sub_all : I_iso ⊆ I_all := by
    intro v hv
    have hvPV : v ∈ Pool \ V_const := hI_sub hv
    have hv_unp' : v ∈ S'.unpairedParams := hunp'_eq ▸ Finset.mem_union_right _ hvPV
    have hv_not_old : v ∉ S.u0UnpairedParams := fun ho =>
      Finset.disjoint_left.mp hdisj_u0_Pool ho (Finset.mem_sdiff.mp hvPV).1
    have hv_not_W : v ∉ W_none := by
      intro hwW
      rcases Finset.mem_union.mp hwW with hwUV | hwA
      · rcases Finset.mem_union.mp hwUV with hwU | hwV
        · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hvPV).1 with hva | hvp
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 (hU_sub hwU)
          · rcases Finset.mem_image.mp hvp with ⟨z, hz, hEq⟩
            exact hU_indep z hz (hEq ▸ hwU)
        · exact (Finset.mem_sdiff.mp hvPV).2 hwV
      · exact Finset.disjoint_left.mp S.disj_params_aux
          (hPool_par (Finset.mem_sdiff.mp hvPV).1) (hA_aux hwA)
    have hv_bT : v ∈ T.baseVars := by
      have hv_p' : v ∈ S'.params := (Finset.mem_sdiff.mp hv_unp').1
      rw [hpar₄] at hv_p'
      exact Finset.mem_union_left _ hv_p'
    have hout_ne_v : T.output.wire ≠ some v := by
      rw [houtT_eq, hwOut_eq]
      intro hEq
      exact Finset.disjoint_left.mp S.disj_params_gates
        (hPool_par (Finset.mem_sdiff.mp hvPV).1) ((Option.some.inj hEq).symm ▸ hwOut_gv)
    have hch_vT : T.gateChildren v ⊆ K ∪ D := by
      rw [GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT hv_not_W]
      exact hI_ch v hv
    have hd0' : S'.gateOutDeg v = 0 := hiso₄ v hv_bT hout_ne_v hch_vT
    have hv_u0' : v ∈ S'.u0Vars :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv_unp').1,
            (Finset.mem_sdiff.mp hv_unp').2⟩,
          hd0'⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hv_unp', hv_u0'⟩, hv_not_old⟩
  -- Alias-rank projection comparison between `S'.liveAuxVars` on `I_all` and `L₀` on `I_iso`:
  let L' : Finset ℕ := S'.liveAuxVars
  let L₀ : Finset ℕ := S.liveAuxVars \ A_zero
  have hL'_sub : L' ⊆ L₀ := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨ha_l', ha_a'⟩
    have ha_aS : a ∈ S.auxVars := haux'_eq ▸ ha_a'
    have ha_nu0' : a ∉ S'.u0Vars := (Finset.mem_sdiff.mp ha_l').2
    have ha_nu0T : a ∉ T.u0Vars := fun huT => by
      rcases Finset.mem_filter.mp huT with ⟨ha_bpT, had0T⟩
      rcases Finset.mem_sdiff.mp ha_bpT with ⟨ha_bT, ha_npvT⟩
      have ha_b' : a ∈ S'.baseVars := by
        unfold baseVars at ha_bT ⊢; rw [hpar₄, haux₄]; exact ha_bT
      exact ha_nu0' (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ha_b', by rw [hpv₄]; exact ha_npvT⟩, hdeg0₄ a ha_bT had0T⟩)
    have ha_not_A : a ∉ A_zero := fun hA => ha_nu0T (hA_u0₃ hA)
    have ha_not_V : a ∉ V_const := fun hV =>
      Finset.disjoint_left.mp S.disj_params_aux (hV_par hV) ha_aS
    have ha_nu0S : a ∉ S.u0Vars := fun huS =>
      ha_nu0T (hu0_sub₃ (hu0₂ (Finset.mem_sdiff.mpr ⟨hu0₁ huS, ha_not_V⟩)))
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aS, ha_nu0S⟩, ha_aS⟩,
        ha_not_A⟩
  have hproj_a_eq : ∀ a ∈ L',
      projOn S'.u0UnpairedParams (S'.wireImpulse a) = projOn I_all (S.wireImpulse a) := by
    intro a ha
    have ha_laS : a ∈ S.liveAuxVars := (Finset.mem_sdiff.mp (hL'_sub ha)).1
    have ha_aS : a ∈ S.auxVars := (Finset.mem_inter.mp ha_laS).2
    have ha_bT : a ∈ T.baseVars :=
      Finset.mem_union_right _ (by rw [haux₃, haux₂, haux₁]; exact ha_aS)
    have ha_b₂ : a ∈ S₂.baseVars :=
      Finset.mem_union_right _ (by rw [haux₂, haux₁]; exact ha_aS)
    have ha_b₁ : a ∈ S₁.baseVars :=
      Finset.mem_union_right _ (by rw [haux₁]; exact ha_aS)
    have himp_a' : S'.wireImpulse a =
        projOn (S₁.params \ V_const) (projOn (S.params \ U_zero) (S.wireImpulse a)) := by
      rw [himp₄ a ha_bT, himp₃ a ha_b₂, himp₂ a ha_b₂, himp₁ a ha_b₁]
    ext z
    rw [projOn_apply, projOn_apply]
    by_cases hzu' : z ∈ S'.u0UnpairedParams
    · by_cases hz_old : z ∈ S.u0UnpairedParams
      · have hz_not_I : z ∉ I_all := fun h => (Finset.mem_sdiff.mp h).2 hz_old
        simp only [hzu', hz_not_I, ↓reduceIte, himp_a', projOn_apply]
        rw [hcan.2 a ha_laS z hz_old]
        simp
      · have hz_I : z ∈ I_all := Finset.mem_sdiff.mpr ⟨hzu', hz_old⟩
        have hz_par' : z ∈ S'.params := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzu').1).1
        have hz_p₂ : z ∈ S₁.params \ V_const := by
          rw [← hpar₂, ← hpar₃, ← hpar₄]; exact hz_par'
        have hz_p₁ : z ∈ S.params \ U_zero := by
          rw [← hpar₁]; exact (Finset.mem_sdiff.mp hz_p₂).1
        simp [hzu', hz_I, himp_a', projOn_apply, hz_p₂, hz_p₁]
    · have hz_not_I : z ∉ I_all := fun h => hzu' (Finset.mem_sdiff.mp h).1
      simp [hzu', hz_not_I]
  let img' : Finset (ℕ →₀ ZMod 2) := L'.image fun a => projOn I_all (S.wireImpulse a)
  let img₀ : Finset (ℕ →₀ ZMod 2) := L₀.image fun a => projOn I_iso (S.wireImpulse a)
  let W' : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := Submodule.span (ZMod 2) (img' : Set (ℕ →₀ ZMod 2))
  let W₀ : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := Submodule.span (ZMod 2) (img₀ : Set (ℕ →₀ ZMod 2))
  have _ : Module.Finite (ZMod 2) W' := Module.Finite.span_of_finite (ZMod 2) img'.finite_toSet
  have _ : Module.Finite (ZMod 2) W₀ := Module.Finite.span_of_finite (ZMod 2) img₀.finite_toSet
  have himg_eq :
      (L'.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) = img' :=
    Finset.image_congr hproj_a_eq
  have hrAct'_le : S'.rAct ≤ S'.activeUnpairedParams.card + Module.finrank (ZMod 2) W' := by
    have h1 := S'.rAct_le_active_add_finrank_u0UnpairedImpulse
    change S'.rAct ≤
      S'.activeUnpairedParams.card +
        Module.finrank (ZMod 2)
          (Submodule.span (ZMod 2)
            (((L'.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) :
              Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) at h1
    rw [himg_eq] at h1
    exact h1
  have hW₀_range : W₀ ≤ LinearMap.range (projOn I_iso) := by
    dsimp [W₀]
    rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, _, rfl⟩
    exact ⟨S.wireImpulse a, rfl⟩
  have hfd_iso := finiteDimensional_range_projOn I_iso
  have _ : Module.Finite (ZMod 2) (LinearMap.range (projOn I_iso)) := hfd_iso.1
  have halias_le_card : S.aliasRankOn U_zero V_const I_iso ≤ I_iso.card := by
    change Module.finrank (ZMod 2) W₀ ≤ I_iso.card
    exact le_trans (Submodule.finrank_mono hW₀_range) hfd_iso.2
  have hmap_le_W₀ : W'.map (projOn I_iso) ≤ W₀ := by
    dsimp [W']
    rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, haL', rfl⟩
    have hcomp_eq : projOn I_iso (projOn I_all (S.wireImpulse a)) =
        projOn I_iso (S.wireImpulse a) := by
      ext z
      rw [projOn_apply, projOn_apply, projOn_apply]
      by_cases hz : z ∈ I_iso
      · simp [hz, hI_iso_sub_all hz]
      · simp [hz]
    rw [hcomp_eq]
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hL'_sub haL')))
  have hW'_range : W' ≤ LinearMap.range (projOn I_all) := by
    dsimp [W']
    rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, _, rfl⟩
    exact ⟨S.wireImpulse a, rfl⟩
  have hker_le_sd : W' ⊓ LinearMap.ker (projOn I_iso) ≤ LinearMap.range (projOn (I_all \ I_iso)) := by
    rintro v ⟨hvW', hvKer⟩
    rcases hW'_range hvW' with ⟨w, rfl⟩
    refine ⟨projOn I_all w, ?_⟩
    ext z
    rw [projOn_apply, projOn_apply]
    by_cases hz_all : z ∈ I_all
    · by_cases hz_iso : z ∈ I_iso
      · have h0 := (mem_ker_projOn_iff I_iso (projOn I_all w)).mp hvKer z hz_iso
        have hnot : z ∉ I_all \ I_iso := fun h => (Finset.mem_sdiff.mp h).2 hz_iso
        rw [projOn_apply] at h0
        simp only [hz_all, ↓reduceIte] at h0
        simp [hnot, h0]
      · have hin : z ∈ I_all \ I_iso := Finset.mem_sdiff.mpr ⟨hz_all, hz_iso⟩
        simp [hin, hz_all]
    · have hnot : z ∉ I_all \ I_iso := fun h => hz_all (Finset.mem_sdiff.mp h).1
      simp [hnot, hz_all]
  have hfd_sd := finiteDimensional_range_projOn (I_all \ I_iso)
  have _ : Module.Finite (ZMod 2) (LinearMap.range (projOn (I_all \ I_iso))) := hfd_sd.1
  have hrn_W' := finrank_map_add_finrank_inf_ker W' (projOn I_iso)
  have hmap_rk_le : Module.finrank (ZMod 2) (W'.map (projOn I_iso)) ≤
      S.aliasRankOn U_zero V_const I_iso := Submodule.finrank_mono hmap_le_W₀
  have hker_rk_le : Module.finrank (ZMod 2) ↥(W' ⊓ LinearMap.ker (projOn I_iso)) ≤
      (I_all \ I_iso).card :=
    le_trans (Submodule.finrank_mono hker_le_sd) hfd_sd.2
  have hI_sd_card : (I_all \ I_iso).card + I_iso.card = I_all.card :=
    Finset.card_sdiff_add_card_eq_card hI_iso_sub_all
  have hrAct_S : S.rAct = S.activeUnpairedParams.card :=
    (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2).2.2
  have hpsi_S := S.emptyBankReduced_psi_add_twelve_effDim hcomp hred
  have hpsi_S' := S'.psiPotential_add_twelve_mul_effDim ∅
  have hq_le_np' : S'.qHomFree ≤ S'.numPairs := S'.qHomFree_le_numPairs
  refine ⟨halias_le_card, ?_⟩
  change S'.psiPotential ∅ +
    ((M₀_ext.card + (∑ w ∈ W_none, (S.gateChildren w).card) + (D \ K_all).card) : ℤ) +
    (A_zero.card : ℤ) +
    7 * ((I_iso.card : ℤ) - (S.aliasRankOn U_zero V_const I_iso : ℤ)) +
    4 * (S'.qHomFree : ℤ) ≤
    S.psiPotential ∅ + 3 * (U_zero.card : ℤ) + 5 * (V_const.card : ℤ)
  omega

/-! ## Section G: Canonical Arity-3, Doubly-Isolated Pair Bound, Dickson's Theorem & Pure-XOR-Spine Proof -/

/-- Unified empty-bank (`R = ∅`) `≤ 2`-term equation elimination step:
every equation `e ∈ S.eqIds` with `(S.eqTerms e).card ≤ 2` can be deleted while preserving
`ComputesOnPairs f`, `effDim`, `params`, `pairedVars`, `partner`, and `gateVars`, non-increasing in
`psiPotential ∅` (and strictly decreasing `psiPotential ∅` by at least `1` whenever the eliminated
pivot `v ∈ S.eqTerms e ∩ S.auxVars` has `1 ≤ S.gateOutDeg v` and `(S.eqTerms e).erase v ⊆ S.liveVars`
avoiding `(0, ≥ 1)` half-pair targets), and strictly decreasing `fullMeasure`. -/
theorem deleteShortEquation_emptyBank_any_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {e : ℕ} (he : e ∈ S.eqIds) (hshort : (S.eqTerms e).card ≤ 2) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential ∅ ≤ S.psiPotential ∅ ∧
      S'.fullMeasure < S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.eqIds = S.eqIds.erase e := by
  classical
  rcases S.exists_auxVar_in_equation he with ⟨v, hv, _⟩
  rcases S.short_equation_target_exists he hshort hv with ⟨target, htarget_mem, htarget_eq⟩
  by_cases hdeg0 : S.gateOutDeg v = 0
  · rcases S.deleteShortEquation_u0_psi_step ∅ hcomp S.cheapSpanIndep_empty e v he hv target
        htarget_mem htarget_eq hdeg0 with
      ⟨hc', _, hp', hm'⟩
    have her0 : (∅ : Finset ℕ).erase v = ∅ := rfl
    rw [her0] at hp'
    have hspec := S.deleteShortEquation_spec hcomp e v he hv target htarget_mem htarget_eq
    exact ⟨_, hc', hp', hm', hspec.2.1, rfl⟩
  · have hdeg1 : 1 ≤ S.gateOutDeg v := by omega
    cases htar : target with
    | none =>
        rcases S.deleteShortEquation_live_strict_psi_step ∅ hcomp S.cheapSpanIndep_empty e v he hv
            none (htar ▸ htarget_mem) (htar ▸ htarget_eq) hdeg1 (by simp) with
          ⟨hc', _, _, hp', hm'⟩
        have hspec := S.deleteShortEquation_spec hcomp e v he hv none
          (htar ▸ htarget_mem) (htar ▸ htarget_eq)
        exact ⟨_, hc', by omega, hm', hspec.2.1, rfl⟩
    | some p =>
        have hmem' : ∀ w ∈ (some p : Option ℕ), w ∈ (S.eqTerms e).erase v := htar ▸ htarget_mem
        have heq' : (S.eqTerms e).erase v = optToFinset (some p) := htar ▸ htarget_eq
        have hp_er : p ∈ (S.eqTerms e).erase v := hmem' p rfl
        have hp_base : p ∈ S.baseVars := S.eqTerms_sub e he (Finset.erase_subset _ _ hp_er)
        by_cases hp_u0 : p ∈ S.u0Vars
        · rcases S.deleteShortEquation_live_u0Target_psi_step ∅ hcomp S.cheapSpanIndep_empty
              e v p he hv hmem' heq' hdeg1 hp_u0 with
            ⟨hc', _, hp', hm'⟩
          have her0 : (∅ : Finset ℕ).erase p = ∅ := rfl
          rw [her0] at hp'
          have hspec := S.deleteShortEquation_spec hcomp e v he hv (some p) hmem' heq'
          exact ⟨_, hc', hp', hm', hspec.2.1, rfl⟩
        · have hp_live : p ∈ S.liveVars := Finset.mem_sdiff.mpr ⟨hp_base, hp_u0⟩
          by_cases halias :
              p ∈ S.pairedVars ∧ S.gateOutDeg p = 0 ∧ 1 ≤ S.gateOutDeg (S.partner p)
          · rcases halias with ⟨hp_pv, hdp0, hdr1⟩
            have hnb : ¬ (Finsupp.single p (1 : ZMod 2) ∈ S.cheapSpanSpace ∅ ∧
                Finsupp.single (S.partner p) (1 : ZMod 2) ∈ S.cheapSpanSpace ∅) := by
              rintro ⟨h1, _⟩
              rw [S.cheapSpanSpace_empty, Submodule.mem_bot] at h1
              exact Finsupp.single_ne_zero.mpr one_ne_zero h1
            rcases S.deleteShortEquation_alias_psi_step ∅ hcomp S.cheapSpanIndep_empty
                e v p he hv hmem' heq' hdeg1 hp_pv hdp0 hdr1 hnb with
              ⟨R₀, hR₀_sub, _, hc', _, _, hp', hm'⟩
            have hR₀_emp : R₀ = ∅ := Finset.subset_empty.mp hR₀_sub
            subst hR₀_emp
            have hspec := S.deleteShortEquation_spec hcomp e v he hv (some p) hmem' heq'
            exact ⟨_, hc', hp', hm', hspec.2.1, rfl⟩
          · rcases S.deleteShortEquation_live_strict_psi_step ∅ hcomp S.cheapSpanIndep_empty
                e v he hv (some p) hmem' heq' hdeg1 (fun t ht => by
                  simp only [Option.mem_def, Option.some.injEq] at ht
                  subst ht; exact ⟨hp_live, halias⟩) with
              ⟨hc', _, _, hp', hm'⟩
            have hspec := S.deleteShortEquation_spec hcomp e v he hv (some p) hmem' heq'
            exact ⟨_, hc', by omega, hm', hspec.2.1, rfl⟩

/-- Every equation `e ∈ S.eqIds` in an `IsEmptyBankReduced` state has exact arity `3`. -/
lemma emptyBankReduced_eqTerms_card_three {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsEmptyBankReduced f)
    {e : ℕ} (he : e ∈ S.eqIds) :
    (S.eqTerms e).card = 3 := by
  have hle3 : (S.eqTerms e).card ≤ 3 := S.eqTerms_card e he
  by_contra hne3
  have hshort : (S.eqTerms e).card ≤ 2 := by omega
  rcases S.deleteShortEquation_emptyBank_any_step hcomp he hshort with
    ⟨S', hc', hp', hm', _, _⟩
  exact hred ⟨S', hc', hp', hm'⟩

/-- Global budget inequalities in any `IsFullCanonicalEmptyBank` counterexample `S`:
`S.gateVars.card + S.eLive ∅ + 7 * S.rAct + 4 * S.numPairs ≤ 12 * (S.effDim - d) + 4` and
`S.gateVars.card + S.eLive ∅ + 8 ≤ 8 * S.numPairs + 5 * S.rAct`. -/
lemma fullCanonical_global_budget_le {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (_heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalEmptyBank f)
    (hpsi_lt : S.psiPotential ∅ < -12 * (d : ℤ) + 5) :
    S.gateVars.card + S.eLive ∅ + 7 * S.rAct + 4 * S.numPairs ≤ 12 * (S.effDim - d) + 4 ∧
    S.gateVars.card + S.eLive ∅ + 8 ≤ 8 * S.numPairs + 5 * S.rAct := by
  have hred : S.IsEmptyBankReduced f := hcan.1.1
  have hid := S.emptyBankReduced_psi_add_twelve_effDim hcomp hred
  have hk_le := S.fullCanonical_kFree_add_one_le_dim hdisp hcomp hcan
  have heff_decomp := S.kFree_add_rAct_add_numPairs
  omega

/-- Canonical half-pairs `{p ∈ S.halfPairs | gateOutDeg p = 0 ∧ gateOutDeg (partner p) = 0}`
where both halves are gate-isolated. -/
def doublyIsolatedHalfPairs {n : ℕ} (S : FairSemiCircuit n) : Finset ℕ :=
  S.halfPairs.filter fun p => S.gateOutDeg p = 0 ∧ S.gateOutDeg (S.partner p) = 0

/-- **Doubly-Gate-Isolated Pair Density Bound (`fullCanonical_doublyIsolatedPairs_bound`)**:
in any `IsFullCanonicalEmptyBank` state `S` (`d + 1 ≤ S.effDim`), if
`1 ≤ S.doublyIsolatedHalfPairs.card`, then
`4 * S.doublyIsolatedHalfPairs.card + 1 ≤ 7 * S.liveAuxVars.card`. -/
theorem fullCanonical_doublyIsolatedPairs_bound {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalEmptyBank f)
    (hz_pos : 1 ≤ S.doublyIsolatedHalfPairs.card) :
    4 * S.doublyIsolatedHalfPairs.card + 1 ≤ 7 * S.liveAuxVars.card := by
  classical
  have hred : S.IsEmptyBankReduced f := hcan.1.1
  let Z₂ : Finset ℕ := S.doublyIsolatedHalfPairs
  have hZ₂_card : Z₂.card = S.doublyIsolatedHalfPairs.card := rfl
  have hemp_card : (∅ : Finset ℕ).card = 0 := rfl
  have hZ₂_sub_hp : Z₂ ⊆ S.halfPairs := Finset.filter_subset _ _
  have hZ₂_sub_pv : Z₂ ⊆ S.pairedVars :=
    Finset.Subset.trans hZ₂_sub_hp (Finset.filter_subset _ _)
  have hZ₂_indep : ∀ z ∈ Z₂, S.partner z ∉ Z₂ := by
    intro z hz hr_in
    have hlt1 : z < S.partner z := (Finset.mem_filter.mp (hZ₂_sub_hp hz)).2
    have hlt2 : S.partner z < S.partner (S.partner z) :=
      (Finset.mem_filter.mp (hZ₂_sub_hp hr_in)).2
    rw [S.partner_invol z (hZ₂_sub_pv hz)] at hlt2
    omega
  let I_iso : Finset ℕ := Z₂.image S.partner
  have hI_card : I_iso.card = Z₂.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hEq => ?_
    have := congrArg S.partner hEq
    rwa [S.partner_invol x (hZ₂_sub_pv hx), S.partner_invol y (hZ₂_sub_pv hy)] at this
  have hI_sub : I_iso ⊆ (S.activeUnpairedParams ∪ Z₂.image S.partner) \ ∅ := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hv, Finset.notMem_empty v⟩
  have heff_emp : d + (∅ : Finset ℕ).card ≤ S.effDim := by rw [hemp_card]; omega
  rcases S.multiSpec_cone_dead_emptyBank_psi_bound hdisp hcomp hcan heff
      Z₂ hZ₂_sub_pv hZ₂_indep ∅ (Finset.empty_subset _) heff_emp (fun _ => 0)
      ∅ (Finset.empty_subset _) (by intro _ h; exact (Finset.notMem_empty _ h).elim)
      (by intro _ h; exact (Finset.notMem_empty _ h).elim) with
    ⟨T, S', D, _, _, _, _, _, _, _, _, _, hc', _, hmeas_lt, hbound⟩
  have hI_ch : ∀ v ∈ I_iso, S.gateChildren v ⊆ T.semConstGates ∪ D := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨p, hpZ, rfl⟩
    have hrd0 : S.gateOutDeg (S.partner p) = 0 := (Finset.mem_filter.mp hpZ).2.2
    rw [((S.gateOutDeg_eq_zero_iff (S.partner p)).mp hrd0).1]
    exact Finset.empty_subset _
  have hZ_non : Z₂.Nonempty := Finset.card_pos.mp (by omega)
  have hm_lt : S'.fullMeasure < S.fullMeasure := hmeas_lt (Or.inl hZ_non)
  rcases hbound I_iso hI_sub hI_ch with ⟨_, hpsi_ineq⟩
  have hA_sub : S.specZeroAux Z₂ ∅ ⊆ S.liveAuxVars := Finset.filter_subset _ _
  have halias_le_la : S.aliasRankOn Z₂ ∅ I_iso ≤ (S.liveAuxVars \ S.specZeroAux Z₂ ∅).card := by
    unfold aliasRankOn
    exact le_trans (finrank_span_finset_le_card _) Finset.card_image_le
  have hA_add :
      (S.liveAuxVars \ S.specZeroAux Z₂ ∅).card + (S.specZeroAux Z₂ ∅).card =
        S.liveAuxVars.card :=
    Finset.card_sdiff_add_card_eq_card hA_sub
  by_contra hnot
  have hpsi_le : S'.psiPotential ∅ ≤ S.psiPotential ∅ := by
    rw [hI_card, hemp_card] at hpsi_ineq
    omega
  exact hred ⟨S', hc', hpsi_le, hm_lt⟩

/-- Embeds `Fin k → ZMod 2` injectively into any submodule `W ≤ (Fin r → ZMod 2)` of
`finrank ≥ k`. -/
lemma exists_inj_linearMap_into_submodule {r k : ℕ}
    (W : Submodule (ZMod 2) (Fin r → ZMod 2))
    (hle : k ≤ Module.finrank (ZMod 2) W) :
    ∃ ι : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2),
      Function.Injective ι ∧ ∀ z : Fin k → ZMod 2, ι z ∈ W := by
  classical
  let Bw := Module.finBasis (ZMod 2) W
  let ιW : (Fin k → ZMod 2) →ₗ[ZMod 2] W :=
    { toFun := fun z => ∑ l : Fin k, z l • Bw (Fin.castLE hle l)
      map_add' := fun z₁ z₂ => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c z => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  refine ⟨W.subtype.comp ιW, ?_, fun z => (ιW z).2⟩
  intro z₁ z₂ hEq
  have hW : ιW z₁ = ιW z₂ := Subtype.ext hEq
  ext l₀
  have hrepr := congrArg (fun v : W => Bw.repr v (Fin.castLE hle l₀)) hW
  dsimp [ιW] at hrepr
  simp only [map_sum, map_smul, Module.Basis.repr_self] at hrepr
  rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply] at hrepr
  rw [Finset.sum_eq_single l₀, Finset.sum_eq_single l₀] at hrepr
  · simpa using hrepr
  · intro l _ hne
    have hne_c : Fin.castLE hle l ≠ Fin.castLE hle l₀ := fun h =>
      hne (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hne_c]
  · intro hnot; exact (hnot (Finset.mem_univ l₀)).elim
  · intro l _ hne
    have hne_c : Fin.castLE hle l ≠ Fin.castLE hle l₀ := fun h =>
      hne (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hne_c]
  · intro hnot; exact (hnot (Finset.mem_univ l₀)).elim

/-- Polar identity over `𝔽₂` for degree-`≤ 2` polynomials on `Fin r → ZMod 2`. -/
lemma zmod2_quad_poly_add {r : ℕ} (c₀ : ZMod 2) (lin : Fin r → ZMod 2)
    (quad : Fin r → Fin r → ZMod 2) (x y : Fin r → ZMod 2) :
    (c₀ + (∑ i, lin i * (x i + y i)) +
        ∑ i, ∑ j, quad i j * ((x i + y i) * (x j + y j))) =
      (c₀ + (∑ i, lin i * x i) + ∑ i, ∑ j, quad i j * (x i * x j)) +
      (c₀ + (∑ i, lin i * y i) + ∑ i, ∑ j, quad i j * (y i * y j)) +
      c₀ +
      ∑ i, ∑ j, (quad i j + quad j i) * (x i * y j) := by
  have hc₀ : c₀ + c₀ = 0 := zmod_two_add_self c₀
  have hlin : (∑ i, lin i * (x i + y i)) =
      (∑ i, lin i * x i) + ∑ i, lin i * y i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hquad_exp :
      (∑ i, ∑ j, quad i j * ((x i + y i) * (x j + y j))) =
        (∑ i, ∑ j, quad i j * (x i * x j)) +
        (∑ i, ∑ j, quad i j * (y i * y j)) +
        ((∑ i, ∑ j, quad i j * (x i * y j)) +
         (∑ i, ∑ j, quad i j * (y i * x j))) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hswap :
      (∑ i, ∑ j, quad i j * (y i * x j)) =
        ∑ i, ∑ j, quad j i * (x i * y j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have hcomb :
      (∑ i, ∑ j, quad i j * (x i * y j)) + (∑ i, ∑ j, quad j i * (x i * y j)) =
        ∑ i, ∑ j, (quad i j + quad j i) * (x i * y j) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, hquad_exp, hswap, hcomb]
  have h1 : (c₀ + ((∑ i, lin i * x i) + ∑ i, lin i * y i) +
      ((∑ i, ∑ j, quad i j * (x i * x j)) + (∑ i, ∑ j, quad i j * (y i * y j)) +
        ∑ i, ∑ j, (quad i j + quad j i) * (x i * y j))) =
      ((c₀ + (∑ i, lin i * x i) + ∑ i, ∑ j, quad i j * (x i * x j)) +
       (c₀ + (∑ i, lin i * y i) + ∑ i, ∑ j, quad i j * (y i * y j)) +
       c₀ + ∑ i, ∑ j, (quad i j + quad j i) * (x i * y j)) - (c₀ + c₀) := by ring
  rw [h1, hc₀, sub_zero]

/-- **Dickson's Quadratic Constant-Subspace Theorem over `𝔽₂`
(`dickson_degree_two_const_subspace`)**:
every degree-`≤ 2` polynomial on `Fin r → ZMod 2` is constant on an affine subspace of dimension
`r / 2`. -/
theorem dickson_degree_two_const_subspace :
    ∀ (r : ℕ) (c₀ : ZMod 2) (lin : Fin r → ZMod 2) (quad : Fin r → Fin r → ZMod 2),
      ∃ (b : Fin r → ZMod 2)
        (M : (Fin (r / 2) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2)),
        Function.Injective M ∧
        ∃ γ : ZMod 2, ∀ y : Fin (r / 2) → ZMod 2,
          (c₀ + (∑ i : Fin r, lin i * (b + M y) i) +
            ∑ i : Fin r, ∑ j : Fin r, quad i j * ((b + M y) i * (b + M y) j)) = γ := by
  classical
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro c₀ lin quad
    let F : (Fin r → ZMod 2) → ZMod 2 := fun x =>
      c₀ + (∑ i, lin i * x i) + ∑ i, ∑ j, quad i j * (x i * x j)
    by_cases hr2 : r < 2
    · have hdiv0 : r / 2 = 0 := by omega
      let M₀ : (Fin (r / 2) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := 0
      have hinj₀ : Function.Injective M₀ := by
        intro y₁ y₂ _
        ext idx
        exact absurd idx.isLt (by omega)
      refine ⟨0, M₀, hinj₀, F 0, fun y => ?_⟩
      change F (0 + M₀ y) = F 0
      simp [M₀]
    · have hr_ge2 : 2 ≤ r := by omega
      let B : Fin r → Fin r → ZMod 2 := fun i j => quad i j + quad j i
      by_cases hB0 : ∀ i j : Fin r, B i j = 0
      · -- Purely affine case (`F(x + y) = F(x) + F(y) + c₀`):
        let φ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => F x + c₀
            map_add' := fun x y => by
              have hp := zmod2_quad_poly_add c₀ lin quad x y
              change F (x + y) = F x + F y + c₀ +
                ∑ i, ∑ j, (quad i j + quad j i) * (x i * y j) at hp
              have hsumB : (∑ i, ∑ j, (quad i j + quad j i) * (x i * y j)) = 0 :=
                Finset.sum_eq_zero fun i _ =>
                  Finset.sum_eq_zero fun j _ => by
                    rw [show quad i j + quad j i = B i j from rfl, hB0 i j, zero_mul]
              rw [hp, hsumB, add_zero]
              have hc2 : c₀ + c₀ = 0 := zmod_two_add_self c₀
              calc
                F x + F y + c₀ + c₀ = F x + F y + (c₀ + c₀) := by ring
                _ = F x + F y := by rw [hc2, add_zero]
                _ = (F x + F y) + (c₀ + c₀) := by rw [hc2, add_zero]
                _ = (F x + c₀) + (F y + c₀) := by ring
            map_smul' := fun a x => by
              rcases zmod_two_eq_zero_or_one a with rfl | rfl
              · simp [F, zmod_two_add_self]
              · simp }
        have hrn := LinearMap.finrank_range_add_finrank_ker φ
        have hfin_dom : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by
          rw [Module.finrank_pi (R := ZMod 2), Fintype.card_fin]
        have hfin_cod : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 1 := by
          have h1 : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
          exact (Submodule.finrank_le (LinearMap.range φ)).trans h1.le
        have hker_ge : r / 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker φ) := by omega
        rcases exists_inj_linearMap_into_submodule (LinearMap.ker φ) hker_ge with
          ⟨M, hMinj, hM_ker⟩
        refine ⟨0, M, hMinj, c₀, fun y => ?_⟩
        change F (0 + M y) = c₀
        rw [zero_add]
        have h0 : F (M y) + c₀ = 0 := LinearMap.mem_ker.mp (hM_ker y)
        have hadd := congrArg (fun z => z + c₀) h0
        simpa [add_assoc, zmod_two_add_self] using hadd
      · push Not at hB0
        rcases hB0 with ⟨i₀, j₀, hBij_ne⟩
        have hBij1 : B i₀ j₀ = 1 := by
          rcases zmod_two_eq_zero_or_one (B i₀ j₀) with h0 | h1
          · exact (hBij_ne h0).elim
          · exact h1
        have hij_ne : i₀ ≠ j₀ := by
          intro hEq; subst hEq
          have : B i₀ i₀ = 0 := zmod_two_add_self (quad i₀ i₀)
          rw [this] at hBij1; exact zero_ne_one hBij1
        let φ₁ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => x j₀
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let φ₂ : (Fin r → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun x => ∑ i, B i j₀ * x i
            map_add' := fun x y => by
              simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun c x => by
              simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring }
        let W : Submodule (ZMod 2) (Fin r → ZMod 2) := LinearMap.ker φ₁ ⊓ LinearMap.ker φ₂
        let ψ : (Fin r → ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) := LinearMap.prod φ₁ φ₂
        have hker_ψ : LinearMap.ker ψ = W := LinearMap.ker_prod φ₁ φ₂
        have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
        have hfin_dom : Module.finrank (ZMod 2) (Fin r → ZMod 2) = r := by
          rw [Module.finrank_pi (R := ZMod 2), Fintype.card_fin]
        have hfin_cod : Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ 2 := by
          have h2 : Module.finrank (ZMod 2) (ZMod 2 × ZMod 2) = 2 := by
            rw [Module.finrank_prod, Module.finrank_self]
          exact (Submodule.finrank_le (LinearMap.range ψ)).trans h2.le
        let k : ℕ := r - 2
        have hk_lt : k < r := by omega
        have hk_le_W : k ≤ Module.finrank (ZMod 2) W := by
          rw [← hker_ψ] at *; omega
        rcases exists_inj_linearMap_into_submodule W hk_le_W with ⟨ι, hι_inj, hι_W⟩
        let ej₀ : Fin r → ZMod 2 := Pi.single j₀ 1
        let ei₀ : Fin r → ZMod 2 := Pi.single i₀ 1
        let α : ZMod 2 := F ej₀ + c₀
        let b₀ : Fin r → ZMod 2 := α • ei₀
        have hφ₂_b₀ : φ₂ b₀ = α := by
          dsimp [φ₂, b₀, ei₀]
          rw [Finset.sum_eq_single i₀]
          · simp [hBij1]
          · intro i _ hne; simp [Pi.single_eq_of_ne hne]
          · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
        have hinv_ej₀ : ∀ z : Fin k → ZMod 2, F (b₀ + ι z + ej₀) = F (b₀ + ι z) := by
          intro z
          have hp := zmod2_quad_poly_add c₀ lin quad (b₀ + ι z) ej₀
          change F (b₀ + ι z + ej₀) = F (b₀ + ι z) + F ej₀ + c₀ +
            ∑ i, ∑ j, B i j * ((b₀ + ι z) i * ej₀ j) at hp
          have hsum_ej₀ :
              (∑ i, ∑ j, B i j * ((b₀ + ι z) i * ej₀ j)) = φ₂ (b₀ + ι z) := by
            dsimp [φ₂]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single j₀]
            · simp [ej₀]
            · intro j _ hne; simp [ej₀, Pi.single_eq_of_ne hne]
            · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
          have hφ₂_z : φ₂ (ι z) = 0 := LinearMap.mem_ker.mp (hι_W z).2
          rw [hp, hsum_ej₀, map_add, hφ₂_b₀, hφ₂_z, add_zero]
          dsimp [α]
          have h1 : F (b₀ + ι z) + F ej₀ + c₀ + (F ej₀ + c₀) =
              F (b₀ + ι z) + ((F ej₀ + c₀) + (F ej₀ + c₀)) := by ring
          rw [h1, zmod_two_add_self, add_zero]
        let el : Fin k → (Fin k → ZMod 2) := fun l => Pi.single l 1
        let c₀' : ZMod 2 := F b₀
        let lin' : Fin k → ZMod 2 := fun l =>
          (∑ i, lin i * (ι (el l)) i) +
            ∑ i, ∑ j, quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)
        let quad' : Fin k → Fin k → ZMod 2 := fun l₁ l₂ =>
          ∑ i, ∑ j, quad i j * ((ι (el l₁)) i * (ι (el l₂)) j)
        have hι_decomp : ∀ z : Fin k → ZMod 2, ∀ i : Fin r,
            (ι z) i = ∑ l : Fin k, z l * (ι (el l)) i := by
          intro z i
          have hz_eq : z = ∑ l : Fin k, z l • el l := by
            ext m
            simp [el, Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hz_eq, map_sum]
          simp [Finset.sum_apply]
        have hF_pull : ∀ z : Fin k → ZMod 2,
            F (b₀ + ι z) =
              c₀' + (∑ l, lin' l * z l) + ∑ l₁, ∑ l₂, quad' l₁ l₂ * (z l₁ * z l₂) := by
          intro z
          have hlin_p :
              (∑ i, lin i * (b₀ i + (ι z) i)) =
                (∑ i, lin i * b₀ i) + ∑ l, (∑ i, lin i * (ι (el l)) i) * z l := by
            have h1 : (∑ i, lin i * (b₀ i + (ι z) i)) =
                (∑ i, lin i * b₀ i) + ∑ i, ∑ l, z l * (lin i * (ι (el l)) i) := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [hι_decomp z i, mul_add, Finset.mul_sum]
              congr 1; refine Finset.sum_congr rfl fun l _ => by ring
            rw [h1, Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun l _ => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
          have hquad_p :
              (∑ i, ∑ j, quad i j * ((b₀ i + (ι z) i) * (b₀ j + (ι z) j))) =
                (∑ i, ∑ j, quad i j * (b₀ i * b₀ j)) +
                (∑ l, (∑ i, ∑ j, quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)) * z l) +
                (∑ l₁, ∑ l₂, (∑ i, ∑ j, quad i j * ((ι (el l₁)) i * (ι (el l₂)) j)) * (z l₁ * z l₂)) := by
            have hstep1 :
                (∑ i, ∑ j, quad i j * ((b₀ i + (ι z) i) * (b₀ j + (ι z) j))) =
                  (∑ i, ∑ j, quad i j * (b₀ i * b₀ j)) +
                  (∑ i, ∑ j, quad i j * (b₀ i * (ι z) j + (ι z) i * b₀ j)) +
                  (∑ i, ∑ j, quad i j * ((ι z) i * (ι z) j)) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun j _ => by ring
            have hmid :
                (∑ i, ∑ j, quad i j * (b₀ i * (ι z) j + (ι z) i * b₀ j)) =
                  ∑ l, (∑ i, ∑ j, quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)) * z l := by
              have hm1 :
                  (∑ i, ∑ j, quad i j * (b₀ i * (ι z) j + (ι z) i * b₀ j)) =
                    ∑ i, ∑ j, ∑ l, (quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)) * z l := by
                refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => ?_
                rw [hι_decomp z i, hι_decomp z j]
                simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun l _ => by ring
              rw [hm1]
              trans (∑ i, ∑ l, ∑ j, (quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)) * z l)
              · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ => by simp only [Finset.sum_mul]
            have htop :
                (∑ i, ∑ j, quad i j * ((ι z) i * (ι z) j)) =
                  ∑ l₁, ∑ l₂, (∑ i, ∑ j, quad i j * ((ι (el l₁)) i * (ι (el l₂)) j)) * (z l₁ * z l₂) := by
              have ht1 :
                  (∑ i, ∑ j, quad i j * ((ι z) i * (ι z) j)) =
                    ∑ i, ∑ j, ∑ l₁, ∑ l₂,
                      (quad i j * ((ι (el l₁)) i * (ι (el l₂)) j)) * (z l₁ * z l₂) := by
                refine Finset.sum_congr rfl fun i _ =>
                  Finset.sum_congr rfl fun j _ => ?_
                rw [hι_decomp z i, hι_decomp z j]
                have hprod :
                    (∑ l₁ : Fin k, z l₁ * (ι (el l₁)) i) *
                      (∑ l₂ : Fin k, z l₂ * (ι (el l₂)) j) =
                    ∑ l₁ : Fin k, ∑ l₂ : Fin k,
                      (z l₁ * (ι (el l₁)) i) * (z l₂ * (ι (el l₂)) j) := by
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun l₁ _ => Finset.mul_sum _ _ _
                rw [hprod, Finset.mul_sum]
                refine Finset.sum_congr rfl fun l₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun l₂ _ => by ring
              rw [ht1]
              trans (∑ l₁, ∑ l₂, ∑ i, ∑ j, (quad i j * ((ι (el l₁)) i * (ι (el l₂)) j)) * (z l₁ * z l₂))
              · trans (∑ i, ∑ l₁, ∑ l₂, ∑ j, (quad i j * ((ι (el l₁)) i * (ι (el l₂)) j)) * (z l₁ * z l₂))
                · refine Finset.sum_congr rfl fun i _ => ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_comm
                · rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun l₁ _ => Finset.sum_comm
              · refine Finset.sum_congr rfl fun l₁ _ =>
                  Finset.sum_congr rfl fun l₂ _ => by simp only [Finset.sum_mul]
            rw [hstep1, hmid, htop]
          dsimp [F, c₀', lin', quad']
          rw [hlin_p, hquad_p]
          have hlin_split :
              (∑ l, ((∑ i, lin i * (ι (el l)) i) +
                ∑ i, ∑ j, quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)) * z l) =
              (∑ l, (∑ i, lin i * (ι (el l)) i) * z l) +
              (∑ l, (∑ i, ∑ j, quad i j * (b₀ i * (ι (el l)) j + (ι (el l)) i * b₀ j)) * z l) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hlin_split]
          ring
        rcases ih k hk_lt c₀' lin' quad' with ⟨b₁, M₁, hM₁_inj, γ, hγ⟩
        have hdiv_eq : k / 2 + 1 = r / 2 := by omega
        let initY : (Fin (r / 2) → ZMod 2) →ₗ[ZMod 2] (Fin (k / 2) → ZMod 2) :=
          { toFun := fun y s => y (Fin.cast hdiv_eq s.castSucc)
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        let lastIdx : Fin (r / 2) := Fin.cast hdiv_eq (Fin.last (k / 2))
        let M : (Fin (r / 2) → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) :=
          { toFun := fun y => ι (M₁ (initY y)) + (y lastIdx) • ej₀
            map_add' := fun y₁ y₂ => by
              simp only [map_add, Pi.add_apply, add_smul]
              abel
            map_smul' := fun c y => by
              simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
        have hMinj : Function.Injective M := by
          intro y₁ y₂ hEq
          have hsub : M (y₁ - y₂) = 0 := by rw [map_sub, hEq, sub_self]
          have hj₀ : (M (y₁ - y₂)) j₀ = 0 := by rw [hsub]; rfl
          have hι_j₀ : (ι (M₁ (initY (y₁ - y₂)))) j₀ = 0 :=
            LinearMap.mem_ker.mp (hι_W (M₁ (initY (y₁ - y₂)))).1
          have hj₀' : y₁ lastIdx - y₂ lastIdx = 0 := by
            change (ι (M₁ (initY (y₁ - y₂)))) j₀ + ((y₁ - y₂) lastIdx) * (ej₀ j₀) = 0 at hj₀
            rw [hι_j₀, zero_add] at hj₀
            simpa [ej₀] using hj₀
          have hι0 : ι (M₁ (initY (y₁ - y₂))) = 0 := by
            have hm := hsub
            dsimp [M] at hm
            rw [hj₀', zero_smul, add_zero] at hm
            exact hm
          have hinit0 : initY (y₁ - y₂) = 0 :=
            hM₁_inj (hι_inj (by rw [hι0, map_zero, map_zero]))
          ext idx
          by_cases hlast : idx.val = k / 2
          · have hEq_idx : idx = lastIdx := Fin.ext (by dsimp [lastIdx]; omega)
            rw [hEq_idx]
            exact sub_eq_zero.mp hj₀'
          · let s : Fin (k / 2) := ⟨idx.val, by omega⟩
            have hEq_idx : idx = Fin.cast hdiv_eq s.castSucc := Fin.ext rfl
            rw [hEq_idx]
            exact sub_eq_zero.mp (congrFun hinit0 s)
        refine ⟨b₀ + ι b₁, M, hMinj, γ, fun y => ?_⟩
        change F ((b₀ + ι b₁) + M y) = γ
        have harg : (b₀ + ι b₁) + M y =
            (b₀ + ι (b₁ + M₁ (initY y))) + (y lastIdx) • ej₀ := by
          dsimp [M]; rw [map_add]; abel
        rw [harg]
        rcases zmod_two_eq_zero_or_one (y lastIdx) with hy0 | hy1
        · rw [hy0, zero_smul, add_zero, hF_pull]; exact hγ (initY y)
        · rw [hy1, one_smul, hinv_ej₀, hF_pull]; exact hγ (initY y)

/-! ## Section H: `K`-Minimal Semantic Cone Bounds, Non-Minimal Shield Polarity & Wavefront Discharging -/

/-- **`K`-Minimal Semantic Constant-Gate Closure + `none`-Pin Lower Bound
(`semConstGates_ge_two_mul_kMin_add_nonePin`)**:
strengthens `semConstGates_ge_two_mul_minimal_add_nonePin` from circuit-minimal gates to arbitrary
`K`-minimal gates `M₀ ⊆ T.semConstGates` (including annihilated non-minimal shield gates whose
other gate input is outside `T.semConstGates`). -/
theorem semConstGates_ge_two_mul_kMin_add_nonePin {n d : ℕ}
    (T : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : T.ComputesOnPairs f)
    (heff : d ≤ T.effDim)
    (hno_dead : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty)
    (M₀ K_pin : Finset ℕ)
    (hM₀_K : M₀ ⊆ T.semConstGates)
    (hM₀_kmin : ∀ g ∈ M₀,
      (∀ u ∈ T.semConstGates, (T.gates g).left ≠ some u) ∧
      (∀ u ∈ T.semConstGates, (T.gates g).right ≠ some u))
    (hKpin_sub : K_pin ⊆ T.gateVars)
    (hKpin_none : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none) :
    let K := T.semConstGates
    2 * M₀.card + (K_pin \ M₀).card ≤
      (K ∪ K_pin ∪ K.biUnion T.gateChildren).card := by
  classical
  intro K
  have hK_sub : K ⊆ T.gateVars := fun g hg => ((T.mem_semConstGates_iff g).mp hg).1
  have hK_val : ∀ g ∈ K, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ :=
    fun g hg => ((T.mem_semConstGates_iff g).mp hg).2
  have hK_closed :
      ∀ g ∈ T.gateVars \ K,
        ¬ (((T.gates g).left = none ∨ ∃ u ∈ K, (T.gates g).left = some u) ∧
           ((T.gates g).right = none ∨ ∃ u ∈ K, (T.gates g).right = some u)) := by
    intro g hg ⟨hL, hR⟩
    rcases Finset.mem_sdiff.mp hg with ⟨hg_gv, hg_not_K⟩
    have hL_c : ∃ γL : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u →
        T.evalOpt u (T.gates g).left = γL := by
      rcases hL with hl0 | ⟨uL, huL, hlu⟩
      · exact ⟨0, fun u _ => by simp [hl0, evalOpt]⟩
      · rcases hK_val uL huL with ⟨γL, hγL⟩
        exact ⟨γL, fun u hu => by rw [hlu]; exact hγL u hu⟩
    have hR_c : ∃ γR : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u →
        T.evalOpt u (T.gates g).right = γR := by
      rcases hR with hr0 | ⟨uR, huR, hru⟩
      · exact ⟨0, fun u _ => by simp [hr0, evalOpt]⟩
      · rcases hK_val uR huR with ⟨γR, hγR⟩
        exact ⟨γR, fun u hu => by rw [hru]; exact hγR u hu⟩
    rcases hL_c with ⟨γL, hγL⟩
    rcases hR_c with ⟨γR, hγR⟩
    apply hg_not_K
    refine (T.mem_semConstGates_iff g).mpr ⟨hg_gv, (T.gates g).op γL γR, fun u hu => ?_⟩
    rw [T.evalVar_gate u hg_gv, hγL u hu, hγR u hu]
  have hK_nondead : ∀ u ∈ K, (T.gateChildren u).Nonempty := by
    intro u huK
    refine hno_dead u (hK_sub huK) fun hout_u => ?_
    rcases hK_val u huK with ⟨γ, hγ⟩
    exact T.output_not_constant_on_inPairZeroSet hdisp hcomp heff hout_u γ hγ
  let K_ext : Finset ℕ := K ∪ K.biUnion T.gateChildren
  have hK_ext_sub_gv : K_ext ⊆ T.gateVars := by
    refine Finset.union_subset hK_sub ?_
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨u, _, hgu⟩
    exact (Finset.mem_filter.mp hgu).1
  let leftFromK : ℕ → ℕ := fun g => (K.filter fun u => (T.gates g).left = some u).card
  let rightFromK : ℕ → ℕ := fun g => (K.filter fun u => (T.gates g).right = some u).card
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
        ∑ u ∈ K, (K_ext.filter fun g => (T.gates g).left = some u).card := by
      simp only [leftFromK, Finset.card_filter]; exact Finset.sum_comm
    have hswR : (∑ g ∈ K_ext, rightFromK g) =
        ∑ u ∈ K, (K_ext.filter fun g => (T.gates g).right = some u).card := by
      simp only [rightFromK, Finset.card_filter]; exact Finset.sum_comm
    rw [hswL, hswR, ← Finset.sum_add_distrib]
    have hone : K.card = ∑ _u ∈ K, (1 : ℕ) := by simp
    rw [hone]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases hK_nondead u hu with ⟨g, hgu⟩
    have hg_ext : g ∈ K_ext := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨u, hu, hgu⟩)
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · have hpos : 0 < (K_ext.filter fun g => (T.gates g).left = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hl⟩⟩
      omega
    · have hpos : 0 < (K_ext.filter fun g => (T.gates g).right = some u).card :=
        Finset.card_pos.mpr ⟨g, Finset.mem_filter.mpr ⟨hg_ext, hr⟩⟩
      omega
  have hpin_M₀ : ∀ g ∈ M₀, pinCount g = 0 := by
    intro g hg
    have hL0 : leftFromK g = 0 := Finset.card_eq_zero.mpr (by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huK hl; exact (hM₀_kmin g hg).1 u huK hl)
    have hR0 : rightFromK g = 0 := Finset.card_eq_zero.mpr (by
      ext u; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro huK hr; exact (hM₀_kmin g hg).2 u huK hr)
    dsimp [pinCount]; omega
  have hpin_none : ∀ g ∈ K_pin, pinCount g ≤ 1 := by
    intro g hg
    rcases hKpin_none g hg with hl0 | hr0
    · have hL0 : leftFromK g = 0 := Finset.card_eq_zero.mpr (by ext u; simp [hl0])
      have := hright_le1 g; dsimp [pinCount]; omega
    · have hR0 : rightFromK g = 0 := Finset.card_eq_zero.mpr (by ext u; simp [hr0])
      have := hleft_le1 g; dsimp [pinCount]; omega
  have hpin_ext_sdiff : ∀ g ∈ K_ext \ K, pinCount g ≤ 1 := by
    intro g hg
    rcases Finset.mem_sdiff.mp hg with ⟨hg_ext, hg_not_K⟩
    have hg_gv : g ∈ T.gateVars := hK_ext_sub_gv hg_ext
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
    ext z; simp only [A, B, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨by rintro (⟨h1, _⟩ | ⟨h1, _⟩); exacts [h1, h1],
           fun h1 => if h2 : z ∈ K_pin then Or.inl ⟨h1, h2⟩ else Or.inr ⟨h1, h2⟩⟩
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
  have hdisj_pin_ext : Disjoint (K_pin \ K) K_ext := by
    rw [Finset.disjoint_left]
    intro g hg_pk hg_ext
    rcases Finset.mem_sdiff.mp hg_pk with ⟨hg_pin, hg_not_K⟩
    rcases Finset.mem_union.mp hg_ext with hg_K | hg_ch
    · exact hg_not_K hg_K
    · rcases Finset.mem_biUnion.mp hg_ch with ⟨u, huK, hgu⟩
      have hg_gv : g ∈ T.gateVars := hKpin_sub hg_pin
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
      · rintro (⟨⟨_, hgM⟩, hgP⟩ | ⟨hgP, hgNK⟩)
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
  have hsub_final : (K_pin \ K) ∪ K_ext ⊆ K ∪ K_pin ∪ K.biUnion T.gateChildren := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg1 | hg2
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mp hg1).1)
    · rcases Finset.mem_union.mp hg2 with hgK | hgB
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hgK)
      · exact Finset.mem_union_right _ hgB
  have hcard_union : ((K_pin \ K) ∪ K_ext).card = (K_pin \ K).card + K_ext.card :=
    Finset.card_union_of_disjoint hdisj_pin_ext
  have hle_final : ((K_pin \ K) ∪ K_ext).card ≤
      (K ∪ K_pin ∪ K.biUnion T.gateChildren).card :=
    Finset.card_le_card hsub_final
  omega

/-- Whenever `T.semConstGates` is nonempty (e.g. any single gate minimal or non-minimal becomes
semantically constant on `Z(P)`), the full closure `K ∪ K_pin ∪ K.biUnion T.gateChildren` contains
at least `K_pin.card + 1` gates. -/
theorem semConstGates_ge_card_nonePin_add_one_of_nonempty {n d : ℕ}
    (T : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : T.ComputesOnPairs f)
    (heff : d ≤ T.effDim)
    (hno_dead : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty)
    (K_pin : Finset ℕ)
    (hKpin_sub : K_pin ⊆ T.gateVars)
    (hKpin_none : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none)
    (hnon : T.semConstGates.Nonempty) :
    let K := T.semConstGates
    K_pin.card + 1 ≤ (K ∪ K_pin ∪ K.biUnion T.gateChildren).card := by
  classical
  intro K
  rcases exists_min_topo_mem K T.topo hnon with ⟨gMin, hgMin_K, hmin_topo⟩
  have hgMin_gv : gMin ∈ T.gateVars := ((T.mem_semConstGates_iff gMin).mp hgMin_K).1
  have hkmin : ∀ g ∈ ({gMin} : Finset ℕ),
      (∀ u ∈ T.semConstGates, (T.gates g).left ≠ some u) ∧
      (∀ u ∈ T.semConstGates, (T.gates g).right ≠ some u) := by
    intro g hg
    rw [Finset.mem_singleton] at hg
    rw [hg]
    refine ⟨fun u huK hlu => ?_, fun u huK hru => ?_⟩
    · have hu_gv : u ∈ T.gateVars := ((T.mem_semConstGates_iff u).mp huK).1
      exact Nat.not_lt_of_ge (hmin_topo u huK) ((T.gate_left_valid gMin hgMin_gv u hlu).2 hu_gv)
    · have hu_gv : u ∈ T.gateVars := ((T.mem_semConstGates_iff u).mp huK).1
      exact Nat.not_lt_of_ge (hmin_topo u huK) ((T.gate_right_valid gMin hgMin_gv u hru).2 hu_gv)
  have hle : 2 * ({gMin} : Finset ℕ).card + (K_pin \ {gMin}).card ≤
      (K ∪ K_pin ∪ K.biUnion T.gateChildren).card :=
    T.semConstGates_ge_two_mul_kMin_add_nonePin hdisp hcomp heff hno_dead
      {gMin} K_pin (Finset.singleton_subset_iff.mpr hgMin_K) hkmin hKpin_sub hKpin_none
  have hsd_ge : K_pin.card - 1 ≤ (K_pin \ {gMin}).card := by
    by_cases hmem : gMin ∈ K_pin
    · have h1 := Finset.card_sdiff_add_card_eq_card (Finset.singleton_subset_iff.mpr hmem)
      rw [Finset.card_singleton] at h1; omega
    · have heq : K_pin \ {gMin} = K_pin :=
        Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_singleton_right.mpr hmem)
      rw [heq]; omega
  rw [Finset.card_singleton] at hle
  omega

/-- **Universal Paired-Variable `1`-Annihilation Law (Minimal AND Non-Minimal Quadratic Gates)**:
in any `IsEmptyBankReduced` state `S` (`d + 1 ≤ S.effDim`), for every `p ∈ S.pairedVars` with
`2 ≤ (S.gateChildren p).card` and every quadratic gate `g₀ ∈ S.gateChildren p`
(`anfQuad (S.gates g₀).op = 1`, whether minimal or a non-minimal shield gate!), `p ← 1`
constantizes `g₀`. -/
theorem emptyBankReduced_pairedVar_one_annihilates_any_quadratic {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsEmptyBankReduced f)
    {p g₀ : ℕ} (hp : p ∈ S.pairedVars)
    (hdeg2 : 2 ≤ (S.gateChildren p).card)
    (hg₀_ch : g₀ ∈ S.gateChildren p)
    (hquad : anfQuad (S.gates g₀).op = 1) :
    ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g₀).left = some p → (S.gates g₀).op 1 b = γ) ∧
      ((S.gates g₀).right = some p → (S.gates g₀).op a 1 = γ) := by
  classical
  have hg₀_gv : g₀ ∈ S.gateVars := (Finset.mem_filter.mp hg₀_ch).1
  have hdup := S.emptyBankReduced_no_dup_gate_pins hcomp hred hg₀_gv
  have hno_dead := S.emptyBankReduced_no_dead_gate hcomp hred
  have hhf_emp := (S.emptyBankReduced_homFreeHalfPairs_eq_empty hcomp hred).1
  have hp_nhf : p ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty _
  have hr_nhf : S.partner p ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty _
  let S₁ := S.fixPairedZero p hp
  have hspec₁ := S.fixPairedZero_spec hcomp p hp
  have hc₁ : S₁.ComputesOnPairs f := hspec₁.1
  have heff₁ : d ≤ S₁.effDim := by rw [hspec₁.2.2.2.1]; omega
  have hno_dead₁ : ∀ u ∈ S₁.gateVars, S₁.output.wire ≠ some u → (S₁.gateChildren u).Nonempty := by
    intro u hu hout_u
    have hu_S : u ∈ S.gateVars := hu
    have hout_S : S.output.wire ≠ some u := by
      intro hEq
      apply hout_u
      dsimp [S₁, fixPairedZero, rerouteSemiOutput]
      have hpu : u ≠ p := fun h =>
        Finset.disjoint_left.mp S.disj_params_gates (h ▸ S.paired_sub hp) hu_S
      simp [hEq, hpu]
    rcases hno_dead u hu_S hout_S with ⟨g, hgu⟩
    refine ⟨g, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hgu).1, ?_⟩⟩
    have hpu : u ≠ p := fun h =>
      Finset.disjoint_left.mp S.disj_params_gates (h ▸ S.paired_sub hp) hu_S
    rcases (Finset.mem_filter.mp hgu).2 with hl | hr
    · left; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hl, hpu]
    · right; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hr, hpu]
  let K_pin : Finset ℕ := S.gateChildren p
  have hKpin_sub : K_pin ⊆ S₁.gateVars := fun _ hg => (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ K_pin, (S₁.gates g).left = none ∨ (S₁.gates g).right = none := by
    intro g hg
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · left; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hl]
    · right; dsimp [S₁, fixPairedZero, rerouteSemiGate]; simp [hr]
  rcases (Finset.mem_filter.mp hg₀_ch).2 with hl_p | hr_p
  · have hr_not_p : (S.gates g₀).right ≠ some p := fun hr' => hdup (hl_p.trans hr'.symm)
    rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad true with
      ⟨c, γ, hann⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exfalso
      have hg₀_K : g₀ ∈ S₁.semConstGates := by
        refine (S₁.mem_semConstGates_iff g₀).mpr ⟨hg₀_gv, γ, fun u _ => ?_⟩
        rw [S₁.evalVar_gate u hg₀_gv]
        change (rerouteSemiGate p none 0 (S.gates g₀)).op
          (S₁.evalOpt u (rerouteSemiGate p none 0 (S.gates g₀)).left)
          (S₁.evalOpt u (rerouteSemiGate p none 0 (S.gates g₀)).right) = γ
        dsimp only [rerouteSemiGate]
        simp only [hl_p, hr_not_p, ↓reduceIte]
        have hev0 : S₁.evalOpt u none = 0 := rfl
        rw [hev0, zero_add]
        simpa using hann 0 (S₁.evalOpt u (S.gates g₀).right)
      have hcard_ge : (S.gateChildren p).card + 1 ≤
          (S₁.semConstGates ∪ K_pin ∪ S₁.semConstGates.biUnion S₁.gateChildren).card :=
        S₁.semConstGates_ge_card_nonePin_add_one_of_nonempty
          hdisp hc₁ heff₁ hno_dead₁ K_pin hKpin_sub hKpin_none ⟨g₀, hg₀_K⟩
      have hK_sub₁ : S₁.semConstGates ⊆ S₁.gateVars :=
        fun g hg => ((S₁.mem_semConstGates_iff g).mp hg).1
      have hK_val₁ : ∀ g ∈ S₁.semConstGates, ∃ γ' : ZMod 2,
          ∀ u : ℕ → ZMod 2, S₁.inPairZeroSet u → S₁.evalVar u g = γ' :=
        fun g hg => ((S₁.mem_semConstGates_iff g).mp hg).2
      rcases S.fixPairedZero_cone_emptyBank_psi_bound hcomp p hp hp_nhf hr_nhf
          S₁.semConstGates K_pin hK_sub₁ hK_val₁ hKpin_sub hKpin_none with
        ⟨S₂, hc₂, _, _, _, _, _, _, _, _, _, hk₁, hk₂, hq₂, hel₂, hpsi₂, hmeas₂⟩
      change S₁.qHomFree ≤ S₂.qHomFree at hq₂
      change S₂.eLive ∅ ≤ S₁.eLive ∅ at hel₂
      change S₂.psiPotential ∅ +
          ((S₁.semConstGates ∪ K_pin ∪ S₁.semConstGates.biUnion S₁.gateChildren).card : ℤ) +
          7 * ((S₂.kFree : ℤ) - (S.kFree : ℤ)) +
          4 * ((S₂.qHomFree : ℤ) - (S₁.qHomFree : ℤ)) +
          ((S₁.eLive ∅ : ℤ) - (S₂.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 3 at hpsi₂
      exact hred ⟨S₂, hc₂, by omega, hmeas₂⟩
    · refine ⟨γ, fun a b => ⟨fun _ => by simpa using hann 1 b, fun hr' => (hr_not_p hr').elim⟩⟩
  · have hl_not_p : (S.gates g₀).left ≠ some p := fun hl' => hdup (hl'.trans hr_p.symm)
    rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad false with
      ⟨c, γ, hann⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exfalso
      have hg₀_K : g₀ ∈ S₁.semConstGates := by
        refine (S₁.mem_semConstGates_iff g₀).mpr ⟨hg₀_gv, γ, fun u _ => ?_⟩
        rw [S₁.evalVar_gate u hg₀_gv]
        change (rerouteSemiGate p none 0 (S.gates g₀)).op
          (S₁.evalOpt u (rerouteSemiGate p none 0 (S.gates g₀)).left)
          (S₁.evalOpt u (rerouteSemiGate p none 0 (S.gates g₀)).right) = γ
        dsimp only [rerouteSemiGate]
        simp only [hl_not_p, hr_p, ↓reduceIte]
        have hev0 : S₁.evalOpt u none = 0 := rfl
        rw [hev0, zero_add]
        simpa using hann (S₁.evalOpt u (S.gates g₀).left) 0
      have hcard_ge : (S.gateChildren p).card + 1 ≤
          (S₁.semConstGates ∪ K_pin ∪ S₁.semConstGates.biUnion S₁.gateChildren).card :=
        S₁.semConstGates_ge_card_nonePin_add_one_of_nonempty
          hdisp hc₁ heff₁ hno_dead₁ K_pin hKpin_sub hKpin_none ⟨g₀, hg₀_K⟩
      have hK_sub₁ : S₁.semConstGates ⊆ S₁.gateVars :=
        fun g hg => ((S₁.mem_semConstGates_iff g).mp hg).1
      have hK_val₁ : ∀ g ∈ S₁.semConstGates, ∃ γ' : ZMod 2,
          ∀ u : ℕ → ZMod 2, S₁.inPairZeroSet u → S₁.evalVar u g = γ' :=
        fun g hg => ((S₁.mem_semConstGates_iff g).mp hg).2
      rcases S.fixPairedZero_cone_emptyBank_psi_bound hcomp p hp hp_nhf hr_nhf
          S₁.semConstGates K_pin hK_sub₁ hK_val₁ hKpin_sub hKpin_none with
        ⟨S₂, hc₂, _, _, _, _, _, _, _, _, _, hk₁, hk₂, hq₂, hel₂, hpsi₂, hmeas₂⟩
      change S₁.qHomFree ≤ S₂.qHomFree at hq₂
      change S₂.eLive ∅ ≤ S₁.eLive ∅ at hel₂
      change S₂.psiPotential ∅ +
          ((S₁.semConstGates ∪ K_pin ∪ S₁.semConstGates.biUnion S₁.gateChildren).card : ℤ) +
          7 * ((S₂.kFree : ℤ) - (S.kFree : ℤ)) +
          4 * ((S₂.qHomFree : ℤ) - (S₁.qHomFree : ℤ)) +
          ((S₁.eLive ∅ : ℤ) - (S₂.eLive ∅ : ℤ)) ≤ S.psiPotential ∅ + 3 at hpsi₂
      exact hred ⟨S₂, hc₂, by omega, hmeas₂⟩
    · refine ⟨γ, fun a b => ⟨fun hl' => (hl_not_p hl').elim, fun _ => by simpa using hann a 1⟩⟩

/-! ### Exact `u0AuxVars` Live-Rank Identity (`eLive S.u0AuxVars = S.liveAuxVars.card`) & Master Bridge -/

lemma u0AuxVars_subset_u0Vars {n : ℕ} (S : FairSemiCircuit n) :
    S.u0AuxVars ⊆ S.u0Vars :=
  Finset.inter_subset_left

lemma disjoint_u0AuxVars_liveVars {n : ℕ} (S : FairSemiCircuit n) :
    Disjoint S.u0AuxVars S.liveVars := by
  rw [Finset.disjoint_left]
  intro x hx hxl
  exact (Finset.mem_sdiff.mp hxl).2 (S.u0AuxVars_subset_u0Vars hx)

lemma auxVars_subset_liveVars_union_u0AuxVars {n : ℕ} (S : FairSemiCircuit n) :
    S.auxVars ⊆ S.liveVars ∪ S.u0AuxVars := by
  intro w hw
  by_cases hwu : w ∈ S.u0Vars
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hwu, hw⟩)
  · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hw, hwu⟩)

lemma card_liveAuxVars_add_u0AuxVars {n : ℕ} (S : FairSemiCircuit n) :
    S.liveAuxVars.card + S.u0AuxVars.card = S.auxVars.card := by
  have hdisj : Disjoint S.liveAuxVars S.u0AuxVars := by
    rw [Finset.disjoint_left]
    intro w hwl hwu
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwl).1).2 (Finset.mem_inter.mp hwu).1
  have hunion : S.liveAuxVars ∪ S.u0AuxVars = S.auxVars := by
    ext w
    simp only [liveAuxVars, u0AuxVars, liveVars, Finset.mem_union, Finset.mem_inter,
      Finset.mem_sdiff]
    constructor
    · rintro (⟨_, hw⟩ | ⟨_, hw⟩) <;> exact hw
    · intro hw
      by_cases hwu : w ∈ S.u0Vars
      · exact Or.inr ⟨hwu, hw⟩
      · exact Or.inl ⟨⟨Finset.mem_union_right _ hw, hwu⟩, hw⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Exact full-rank theorem on `S.u0AuxVars`: for every `S : FairSemiCircuit n`,
`S.rkOn S.u0AuxVars = S.u0AuxVars.card`. -/
theorem rkOn_u0AuxVars_eq_card {n : ℕ} (S : FairSemiCircuit n) :
    S.rkOn S.u0AuxVars = S.u0AuxVars.card := by
  apply le_antisymm (S.rkOn_le_card_cols S.u0AuxVars)
  let b0 : S.u0AuxVars → ℕ →₀ ZMod 2 := fun w => projOn S.u0AuxVars (S.auxImpulseRow w.1)
  have hli : LinearIndependent (ZMod 2) b0 := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hval : (∑ j ∈ s, g j • b0 j) i.1 = 0 := by rw [hsum]; rfl
    simp only [b0, Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hval
    rw [Finset.sum_eq_single i] at hval
    · rw [projOn_apply] at hval
      simp only [i.2, ↓reduceIte] at hval
      rw [S.auxImpulseRow_apply (Finset.mem_inter.mp i.2).2 i.1] at hval
      simpa using hval
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      have hi_aux : i.1 ∈ S.auxVars := (Finset.mem_inter.mp i.2).2
      have hi_not_p : i.1 ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp hi_aux
      rw [projOn_apply, S.auxImpulseRow_apply (Finset.mem_inter.mp j.2).2 i.1]
      simp [i.2, hne, hi_not_p]
    · intro hnot; exact (hnot hi).elim
  have hle : Submodule.span (ZMod 2) (Set.range b0) ≤ S.eqRowSpace.map (projOn S.u0AuxVars) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨S.auxImpulseRow w.1, S.auxImpulseRow_mem_eqRowSpace (Finset.mem_inter.mp w.2).2, rfl⟩
  have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn S.u0AuxVars)) :=
    finiteDimensional_of_le_range_projOn S.u0AuxVars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  calc
    S.u0AuxVars.card = Fintype.card S.u0AuxVars := (Fintype.card_coe _).symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range b0)) :=
          (finrank_span_eq_card hli).symm
    _ ≤ S.rkOn S.u0AuxVars := Submodule.finrank_mono hle

/-- Exact full-rank theorem on `S.liveVars ∪ S.u0AuxVars`: for every `S : FairSemiCircuit n`,
`S.rkOn (S.liveVars ∪ S.u0AuxVars) = S.auxVars.card`. -/
theorem rkOn_liveVars_union_u0AuxVars_eq_card_auxVars {n : ℕ} (S : FairSemiCircuit n) :
    S.rkOn (S.liveVars ∪ S.u0AuxVars) = S.auxVars.card := by
  apply le_antisymm (S.eq_card ▸ S.rkOn_le_card_eqIds (S.liveVars ∪ S.u0AuxVars))
  let C := S.liveVars ∪ S.u0AuxVars
  let bAll : S.auxVars → ℕ →₀ ZMod 2 := fun w => projOn C (S.auxImpulseRow w.1)
  have hli : LinearIndependent (ZMod 2) bAll := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    have hval : (∑ j ∈ s, g j • bAll j) i.1 = 0 := by rw [hsum]; rfl
    simp only [bAll, Finsupp.finsetSum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at hval
    have hi_C : i.1 ∈ C := S.auxVars_subset_liveVars_union_u0AuxVars i.2
    rw [Finset.sum_eq_single i] at hval
    · rw [projOn_apply] at hval
      simp only [hi_C, ↓reduceIte] at hval
      rw [S.auxImpulseRow_apply i.2 i.1] at hval
      simpa using hval
    · intro j _ hji
      have hne : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
      have hi_not_p : i.1 ∉ S.params := fun hp =>
        Finset.disjoint_left.mp S.disj_params_aux hp i.2
      rw [projOn_apply, S.auxImpulseRow_apply j.2 i.1]
      simp [hi_C, hne, hi_not_p]
    · intro hnot; exact (hnot hi).elim
  have hle : Submodule.span (ZMod 2) (Set.range bAll) ≤ S.eqRowSpace.map (projOn C) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    exact ⟨S.auxImpulseRow w.1, S.auxImpulseRow_mem_eqRowSpace w.2, rfl⟩
  have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn C)) :=
    finiteDimensional_of_le_range_projOn C _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
  calc
    S.auxVars.card = Fintype.card S.auxVars := (Fintype.card_coe _).symm
    _ = Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range bAll)) :=
          (finrank_span_eq_card hli).symm
    _ ≤ S.rkOn C := Submodule.finrank_mono hle

/-- **Universal Exact Live-Rank Identity at `R = S.u0AuxVars`**:
for **every** `S : FairSemiCircuit n` (with zero invariants or structural assumptions),
`S.eLive S.u0AuxVars = S.liveAuxVars.card`. -/
theorem eLive_u0AuxVars_eq_card_liveAuxVars {n : ℕ} (S : FairSemiCircuit n) :
    S.eLive S.u0AuxVars = S.liveAuxVars.card := by
  have hrn := S.eLive_add_rkOn_eq S.u0AuxVars S.disjoint_u0AuxVars_liveVars
  rw [S.rkOn_u0AuxVars_eq_card, S.rkOn_liveVars_union_u0AuxVars_eq_card_auxVars,
    ← S.card_liveAuxVars_add_u0AuxVars] at hrn
  omega

/-- Closed-form algebraic expression for `S.psiPotential S.u0AuxVars`. -/
theorem psiPotential_u0AuxVars_eq {n : ℕ} (S : FairSemiCircuit n) :
    S.psiPotential S.u0AuxVars =
      (S.gateVars.card : ℤ) + (S.liveAuxVars.card : ℤ) -
        5 * (S.rAct : ℤ) -
        12 * ((S.kFree : ℤ) + (S.qHomFree : ℤ)) -
        8 * ((S.numPairs : ℤ) - (S.qHomFree : ℤ)) := by
  unfold psiPotential
  rw [S.eLive_u0AuxVars_eq_card_liveAuxVars]

lemma psiPotential_u0AuxVars_le_empty {n : ℕ} (S : FairSemiCircuit n) :
    S.psiPotential S.u0AuxVars ≤ S.psiPotential ∅ := by
  have hle : S.eLive S.u0AuxVars ≤ S.eLive ∅ :=
    S.eLive_antitone (Finset.empty_subset _)
  unfold psiPotential
  omega

lemma u0AuxVars_ofFullBinaryCircuit_eq_empty {n : ℕ} (C : FullBinaryCircuit n) :
    (ofFullBinaryCircuit C).u0AuxVars = ∅ := by
  ext w
  simp [u0AuxVars, ofFullBinaryCircuit]

/-- **Invariant-Free `u0AuxVars` Master Monotone-Trajectory Bridge to
`5n + 7 u₀ + 5 ≤ |C| + 12 d`**:
eliminates `CheapSpanIndep` and dead-`u0AuxVars` rank inflation simultaneously by setting the
quotient bank deterministically to `R(S) := S.u0AuxVars`, where
`S.eLive S.u0AuxVars = S.liveAuxVars.card` holds identically for every `S : FairSemiCircuit n`. -/
theorem five_mul_inputs_add_seven_unused_add_five_le_of_u0AuxVars_step
    {n d : ℕ} (hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x)
    (hstep : ∀ S : FairSemiCircuit n,
      S.ComputesOnPairs f →
      d + 1 ≤ S.effDim →
      ∃ S' : FairSemiCircuit n,
        S'.ComputesOnPairs f ∧
        S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
        S'.fullMeasure < S.fullMeasure) :
    5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d := by
  refine five_mul_inputs_add_seven_unused_add_five_le_of_inv_step hd C hdisp hcomp
    (fun S R => R = S.u0AuxVars)
    (u0AuxVars_ofFullBinaryCircuit_eq_empty C).symm
    (fun S R hR => hR ▸ S.u0AuxVars_subset_u0Vars)
    ?_
  intro S R hcompS hR heff
  subst hR
  rcases hstep S hcompS heff with ⟨S', hc', hpsi', hmeas'⟩
  exact ⟨S', S'.u0AuxVars, hc', rfl, hpsi', hmeas'⟩

/-- Any parameter-auxiliary swap `S.swapParamAux p w` with `w ∈ S.liveAuxVars` is non-increasing
in `psiPotential (·.u0AuxVars)` (and strictly decreases `psiPotential (·.u0AuxVars)` by `1`
whenever `p ∈ S.u0UnpairedParams`), while preserving `fullMeasure` and `effDim`. -/
theorem swapParamAux_liveAux_u0AuxVars_psi_le {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {p w : ℕ} (hp : p ∈ S.unpairedParams) (hw_la : w ∈ S.liveAuxVars)
    (hsolv : S.homImpulse p w = 1) :
    let S₁ := S.swapParamAux p w hp (Finset.mem_inter.mp hw_la).2 hsolv
    S₁.ComputesOnPairs f ∧
    S₁.psiPotential S₁.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
    (p ∈ S.u0Vars → S₁.psiPotential S₁.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars) ∧
    S₁.fullMeasure = S.fullMeasure ∧
    S₁.effDim = S.effDim := by
  intro S₁
  have hw_live : w ∈ S.liveVars := (Finset.mem_inter.mp hw_la).1
  have hw_aux : w ∈ S.auxVars := (Finset.mem_inter.mp hw_la).2
  have hp_par : p ∈ S.params := (Finset.mem_sdiff.mp hp).1
  have hw_np : w ∉ S.params := fun h =>
    Finset.disjoint_left.mp S.disj_params_aux h hw_aux
  rcases S.swapParamAux_psi_eq ∅ hcomp p w hp hw_aux hsolv with
    ⟨hc₁, _, hpsi_emp, hmeas₁⟩
  change S₁.psiPotential ∅ = S.psiPotential ∅ at hpsi_emp
  change S₁.fullMeasure = S.fullMeasure at hmeas₁
  have hu0₁ : S₁.u0Vars = S.u0Vars := (S.u0Vars_swapParamAux p w hp hw_aux hsolv).1
  have hbase₁ : S₁.baseVars = S.baseVars := by
    ext z
    simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hzp : z = p
    · subst hzp; simp [hp_par]
    · by_cases hzw : z = w
      · subst hzw; simp [hw_aux]
      · simp [hzp, hzw]
  have hlive₁ : S₁.liveVars = S.liveVars := by
    unfold liveVars; rw [hbase₁, hu0₁]
  have hel_emp : S₁.eLive ∅ = S.eLive ∅ := by
    unfold eLive quotLiveSpace
    have heq₁ : S₁.eqRowSpace = S.eqRowSpace := rfl
    rw [heq₁, hlive₁]
  have hw_not_er : w ∉ S.params.erase p := fun h => hw_np (Finset.erase_subset p S.params h)
  have hpar_card₁ : S₁.params.card = S.params.card := by
    dsimp [S₁, swapParamAux]
    rw [Finset.card_insert_of_notMem hw_not_er]
    have h1 := Finset.card_erase_add_one hp_par
    omega
  have heff₁ : S₁.effDim = S.effDim := by
    unfold effDim
    have hnp₁ : S₁.numPairs = S.numPairs := rfl
    rw [hpar_card₁, hnp₁]
  have hla_sub : S₁.liveAuxVars ⊆ insert p (S.liveAuxVars.erase w) := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzl, hza₁⟩
    rw [hlive₁] at hzl
    dsimp [S₁, swapParamAux] at hza₁
    rcases Finset.mem_insert.mp hza₁ with hzp | hza_er
    · rw [hzp]; exact Finset.mem_insert_self p _
    · rcases Finset.mem_erase.mp hza_er with ⟨hne, hza⟩
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hzl, hza⟩⟩)
  have hla_pos : 1 ≤ S.liveAuxVars.card := Finset.card_pos.mpr ⟨w, hw_la⟩
  have hcard_er : (S.liveAuxVars.erase w).card + 1 = S.liveAuxVars.card :=
    Finset.card_erase_add_one hw_la
  have hla_le : S₁.liveAuxVars.card ≤ S.liveAuxVars.card := by
    have h1 := Finset.card_le_card hla_sub
    have h2 := Finset.card_insert_le p (S.liveAuxVars.erase w)
    omega
  have hdiff_eq :
      (S₁.psiPotential S₁.u0AuxVars - (S₁.liveAuxVars.card : ℤ)) =
      (S.psiPotential S.u0AuxVars - (S.liveAuxVars.card : ℤ)) := by
    have hA := S₁.psiPotential_u0AuxVars_eq
    have hB := S.psiPotential_u0AuxVars_eq
    unfold psiPotential at hpsi_emp
    omega
  refine ⟨hc₁, by omega, ?_, hmeas₁, heff₁⟩
  intro hp_u0
  have hp_not_live : p ∉ S.liveVars := fun hl => (Finset.mem_sdiff.mp hl).2 hp_u0
  have hla_sub_strict : S₁.liveAuxVars ⊆ S.liveAuxVars.erase w := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzl, hza₁⟩
    rw [hlive₁] at hzl
    dsimp [S₁, swapParamAux] at hza₁
    rcases Finset.mem_insert.mp hza₁ with rfl | hza_er
    · exact (hp_not_live hzl).elim
    · rcases Finset.mem_erase.mp hza_er with ⟨hne, hza⟩
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hzl, hza⟩⟩
  have hlt := Finset.card_le_card hla_sub_strict
  omega

/-- **Unrestricted Two-Unpaired-Independent Base-Pin Pair Creation (`Step C`) under `u0AuxVars`**:
for **any** non-output quadratic gate `g ∈ S.gateVars` (`(S.gateChildren g).Nonempty`,
`anfQuad (S.gates g).op = 1`) reading two distinct base wires `vL, vR ∈ S.baseVars` whose
`unpairedParams`-impulses are `𝔽₂`-linearly independent — **with zero fanout-`1` restriction on
`vL` or `vR` and zero `CheapSpanIndep` hypothesis** — pin-swapping `(vL, vR)` into
`unpairedParams`, polarity-normalizing `g`, creating the pair `(vL, vR)`, and deleting
`insert g (S.gateChildren g)` (`≥ 2` gates) produces `S₃` preserving `ComputesOnPairs f`,
strictly decreasing `fullMeasure`, and satisfying
`S₃.psiPotential S₃.u0AuxVars + ((insert g (S.gateChildren g)).card : ℤ) ≤
  S.psiPotential S.u0AuxVars + 2`
(in particular `S₃.psiPotential S₃.u0AuxVars ≤ S.psiPotential S.u0AuxVars`). -/
theorem unrestrictedCreatePair_u0AuxVars_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars) (hch_ne : (S.gateChildren g).Nonempty)
    (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) (hne : vL ≠ vR)
    (hL_ne0 : projOn S.unpairedParams (S.wireImpulse vL) ≠ 0)
    (hR_ne0 : projOn S.unpairedParams (S.wireImpulse vR) ≠ 0)
    (hLR_ne :
      projOn S.unpairedParams (S.wireImpulse vL) ≠ projOn S.unpairedParams (S.wireImpulse vR)) :
    ∃ S₃ : FairSemiCircuit n,
      S₃.ComputesOnPairs f ∧
      S₃.psiPotential S₃.u0AuxVars + ((insert g (S.gateChildren g)).card : ℤ) ≤
        S.psiPotential S.u0AuxVars + 2 ∧
      S₃.psiPotential S₃.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
      S₃.fullMeasure < S.fullMeasure := by
  classical
  have hvL_live : vL ∈ S.liveVars := by
    refine Finset.mem_sdiff.mpr ⟨hvL, fun hu0 => ?_⟩
    have hch0 := ((S.gateOutDeg_eq_zero_iff vL).mp (Finset.mem_filter.mp hu0).2).1
    have hm : g ∈ S.gateChildren vL := Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
    rw [hch0] at hm; exact Finset.notMem_empty _ hm
  have hvR_live : vR ∈ S.liveVars := by
    refine Finset.mem_sdiff.mpr ⟨hvR, fun hu0 => ?_⟩
    have hch0 := ((S.gateOutDeg_eq_zero_iff vR).mp (Finset.mem_filter.mp hu0).2).1
    have hm : g ∈ S.gateChildren vR := Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
    rw [hch0] at hm; exact Finset.notMem_empty _ hm
  -- Step 1: swap `vL, vR` into `unpairedParams` with `psiPotential (·.u0AuxVars)` non-increasing
  rcases S.twoUnpairedIndep_swapToPins_exists ∅ hcomp S.cheapSpanIndep_empty hvL hvR hne
      hL_ne0 hR_ne0 hLR_ne with
    ⟨S₂, hc₂, _, hpsi₂_emp, hmeas₂, hgv₂, hgates₂, _, hbase₂, hpar_sub₂, hpv₂, _, _,
      heq₂, hu0₂, hvL_unp₂, hvR_unp₂⟩
  have hlive₂ : S₂.liveVars = S.liveVars := by
    unfold liveVars; rw [hbase₂, hu0₂]
  have hel₂_emp : S₂.eLive ∅ = S.eLive ∅ := by
    unfold eLive quotLiveSpace; rw [heq₂, hlive₂]
  -- Count `liveAuxVars`: `S₂.params.card = S.params.card` and `(S.liveVars ∩ S.params).card ≤ (S₂.liveVars ∩ S₂.params).card`!
  have haux_card₂ : S₂.auxVars.card = S.auxVars.card := by
    rw [← S₂.eqRowSpace_eq_span_auxImpulseRow.2, heq₂, S.eqRowSpace_eq_span_auxImpulseRow.2]
  have hbase_card₂ : S₂.params.card + S₂.auxVars.card = S.params.card + S.auxVars.card := by
    rw [← Finset.card_union_of_disjoint S₂.disj_params_aux,
      ← Finset.card_union_of_disjoint S.disj_params_aux]
    exact congrArg Finset.card hbase₂
  have hpar_card₂ : S₂.params.card = S.params.card := by omega
  have hu0_par_sub₂ : S₂.u0Vars ∩ S₂.params ⊆ S.u0Vars ∩ S.params := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzu₂, hzp₂⟩
    rw [hu0₂] at hzu₂
    have hzl_not : z ∉ S.liveVars := fun hl => (Finset.mem_sdiff.mp hl).2 hzu₂
    have hzvL : z ≠ vL := fun h => hzl_not (h ▸ hvL_live)
    have hzvR : z ≠ vR := fun h => hzl_not (h ▸ hvR_live)
    have hzp : z ∈ S.params := by
      have h1 := hpar_sub₂ hzp₂
      simp only [Finset.mem_insert, hzvL, hzvR, false_or] at h1
      exact h1
    exact Finset.mem_inter.mpr ⟨hzu₂, hzp⟩
  have hu0_split : ∀ T : FairSemiCircuit n,
      T.u0Vars.card = (T.u0Vars ∩ T.params).card + T.u0AuxVars.card := by
    intro T
    have hdisj : Disjoint (T.u0Vars ∩ T.params) T.u0AuxVars := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact Finset.disjoint_left.mp T.disj_params_aux
        (Finset.mem_inter.mp hz1).2 (Finset.mem_inter.mp hz2).2
    have hun : (T.u0Vars ∩ T.params) ∪ T.u0AuxVars = T.u0Vars := by
      ext z
      simp only [u0AuxVars, Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
      · intro hz
        rcases Finset.mem_union.mp (T.u0Vars_subset_baseVars hz) with hp | ha
        · exact Or.inl ⟨hz, hp⟩
        · exact Or.inr ⟨hz, ha⟩
    rw [← Finset.card_union_of_disjoint hdisj, hun]
  have hla₂_le : S₂.liveAuxVars.card ≤ S.liveAuxVars.card := by
    have h1 := hu0_split S
    have h2 := hu0_split S₂
    have h3 := Finset.card_le_card hu0_par_sub₂
    rw [hu0₂] at h2 h3
    have h4 := S.card_liveAuxVars_add_u0AuxVars
    have h5 := S₂.card_liveAuxVars_add_u0AuxVars
    omega
  have hpsi₂_le : S₂.psiPotential S₂.u0AuxVars ≤ S.psiPotential S.u0AuxVars := by
    have hA := S₂.psiPotential_u0AuxVars_eq
    have hB := S.psiPotential_u0AuxVars_eq
    unfold psiPotential at hpsi₂_emp
    omega
  have hg₂ : g ∈ S₂.gateVars := hgv₂ ▸ hg
  have hquad₂ : anfQuad (S₂.gates g).op = 1 := by rw [hgates₂]; exact hquad
  have hl₂ : (S₂.gates g).left = some vL := by rw [hgates₂]; exact hl
  have hr₂ : (S₂.gates g).right = some vR := by rw [hgates₂]; exact hr
  have hch_g₂ : S₂.gateChildren g = S.gateChildren g := by
    ext w; simp [gateChildren, hgv₂, hgates₂]
  rcases S₂.complementUnpairedToPureAnd_exists ∅ hc₂ S₂.cheapSpanIndep_empty hg₂ hquad₂ hl₂ hr₂
      hvL_unp₂ hvR_unp₂ hne with
    ⟨S_norm, γ, hc_n, _, hp_n_emp, hm_n, hpar_n, hpv_n, _, haux_n, heq_n, hgv_n, hpins_n,
      _, hch_n, hdeg_n, hop_n⟩
  have hu0_n : S_norm.u0Vars = S₂.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff, baseVars, Finset.mem_union,
      hpar_n, haux_n, hpv_n, hdeg_n]
  have hlive_n : S_norm.liveVars = S₂.liveVars := by
    unfold liveVars baseVars; rw [hpar_n, haux_n, hu0_n]
  have hel_n_emp : S_norm.eLive ∅ = S₂.eLive ∅ := by
    unfold eLive quotLiveSpace; rw [heq_n, hlive_n]
  have hla_n : S_norm.liveAuxVars = S₂.liveAuxVars := by
    unfold liveAuxVars; rw [hlive_n, haux_n]
  have hpsi_n_eq : S_norm.psiPotential S_norm.u0AuxVars = S₂.psiPotential S₂.u0AuxVars := by
    have hA := S_norm.psiPotential_u0AuxVars_eq
    have hB := S₂.psiPotential_u0AuxVars_eq
    rw [hla_n] at hA
    unfold psiPotential at hp_n_emp
    omega
  have hvL_n : vL ∈ S_norm.unpairedParams := by unfold unpairedParams; rwa [hpar_n, hpv_n]
  have hvR_n : vR ∈ S_norm.unpairedParams := by unfold unpairedParams; rwa [hpar_n, hpv_n]
  have hg_n : g ∈ S_norm.gateVars := hgv_n ▸ hg₂
  have hl_n : (S_norm.gates g).left = some vL := (hpins_n g).1.trans hl₂
  have hr_n : (S_norm.gates g).right = some vR := (hpins_n g).2.trans hr₂
  have hvL_deg_n : 1 ≤ S_norm.gateOutDeg vL := by
    by_contra h0
    have hd0 : S_norm.gateOutDeg vL = 0 := by omega
    have hm : g ∈ S_norm.gateChildren vL := Finset.mem_filter.mpr ⟨hg_n, Or.inl hl_n⟩
    rw [((S_norm.gateOutDeg_eq_zero_iff vL).mp hd0).1] at hm
    exact Finset.notMem_empty _ hm
  have hvR_deg_n : 1 ≤ S_norm.gateOutDeg vR := by
    by_contra h0
    have hd0 : S_norm.gateOutDeg vR = 0 := by omega
    have hm : g ∈ S_norm.gateChildren vR := Finset.mem_filter.mpr ⟨hg_n, Or.inr hr_n⟩
    rw [((S_norm.gateOutDeg_eq_zero_iff vR).mp hd0).1] at hm
    exact Finset.notMem_empty _ hm
  let S_pair := S_norm.createPair vL vR hvL_n hvR_n hne
  have hspec_p := S_norm.createPair_spec hc_n vL vR hvL_n hvR_n hne
  have hnp_p : S_pair.numPairs = S_norm.numPairs + 1 := hspec_p.2.2.2.2.1
  have heff_p : S_pair.effDim + 1 = S_norm.effDim := hspec_p.2.2.2.2.2.1
  have hmeas_p : S_pair.fullMeasure < S_norm.fullMeasure := by
    unfold fullMeasure
    have hstep_eq : S_pair.stepMeasure = S_norm.stepMeasure := rfl
    omega
  have hu0_p : S_pair.u0Vars = S_norm.u0Vars := by
    ext z
    simp only [u0Vars, Finset.mem_filter, Finset.mem_sdiff]
    have hbase : S_pair.baseVars = S_norm.baseVars := rfl
    have hdeg : S_pair.gateOutDeg z = S_norm.gateOutDeg z := rfl
    have hpv' : S_pair.pairedVars = insert vL (insert vR S_norm.pairedVars) := rfl
    rw [hbase, hdeg, hpv']
    simp only [Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨hzb, _, _, hz_np⟩, hzd⟩; exact ⟨⟨hzb, hz_np⟩, hzd⟩
    · rintro ⟨⟨hzb, hz_np⟩, hzd⟩
      have hzL : z ≠ vL := fun h => by rw [h] at hzd; omega
      have hzR : z ≠ vR := fun h => by rw [h] at hzd; omega
      exact ⟨⟨hzb, hzL, hzR, hz_np⟩, hzd⟩
  have hlive_p : S_pair.liveVars = S_norm.liveVars := by
    unfold liveVars
    have hbase : S_pair.baseVars = S_norm.baseVars := rfl
    rw [hbase, hu0_p]
  have hu0aux_p : S_pair.u0AuxVars = S_norm.u0AuxVars := by
    unfold u0AuxVars
    have haux_p : S_pair.auxVars = S_norm.auxVars := rfl
    rw [hu0_p, haux_p]
  have helive_p : S_pair.eLive S_pair.u0AuxVars = S_norm.eLive S_norm.u0AuxVars := by
    rw [S_pair.eLive_u0AuxVars_eq_card_liveAuxVars, S_norm.eLive_u0AuxVars_eq_card_liveAuxVars]
    unfold liveAuxVars
    have haux_p : S_pair.auxVars = S_norm.auxVars := rfl
    rw [hlive_p, haux_p]
  have hkfree_p : S_pair.kFree = S_norm.kFree := by
    unfold kFree rk0 rkOn
    have heq_p : S_pair.eqRowSpace = S_norm.eqRowSpace := rfl
    rw [hu0_p, heq_p]
  have hqhf_p : S_norm.qHomFree ≤ S_pair.qHomFree := by
    have hvL_npv_n : vL ∉ S_norm.pairedVars := (Finset.mem_sdiff.mp hvL_n).2
    have hvR_npv_n : vR ∉ S_norm.pairedVars := (Finset.mem_sdiff.mp hvR_n).2
    unfold qHomFree
    refine Finset.card_le_card ?_
    intro q hq
    unfold homFreeHalfPairs at hq ⊢
    rcases Finset.mem_filter.mp hq with ⟨hq_hp, hd1, hd2, hq0⟩
    have hq_pv : q ∈ S_norm.pairedVars := (Finset.mem_filter.mp hq_hp).1
    have hqlt : q < S_norm.partner q := (Finset.mem_filter.mp hq_hp).2
    have hqL : q ≠ vL := fun h => hvL_npv_n (h ▸ hq_pv)
    have hqR : q ≠ vR := fun h => hvR_npv_n (h ▸ hq_pv)
    have hpart_q : S_pair.partner q = S_norm.partner q := by
      dsimp [S_pair, createPair]; simp [hqL, hqR]
    have hq_hp' : q ∈ S_pair.halfPairs := by
      refine Finset.mem_filter.mpr ⟨?_, hpart_q.symm ▸ hqlt⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hq_pv)
    have hqls : S_pair.quotLiveSpace S_pair.u0Vars = S_norm.quotLiveSpace S_norm.u0Vars := by
      unfold quotLiveSpace
      have heq_p : S_pair.eqRowSpace = S_norm.eqRowSpace := rfl
      rw [heq_p, hu0_p, hlive_p]
    refine Finset.mem_filter.mpr ⟨hq_hp', hd1, hpart_q.symm ▸ hd2, ?_⟩
    rw [hpart_q, hqls]; exact hq0
  have hpsi_p : S_pair.psiPotential S_pair.u0AuxVars ≤
      S_norm.psiPotential S_norm.u0AuxVars + 2 := by
    have hgv_p : S_pair.gateVars.card = S_norm.gateVars.card := rfl
    have hpart1 := S_norm.kFree_add_rAct_add_numPairs
    have hpart2 := S_pair.kFree_add_rAct_add_numPairs
    have hqb1 := S_norm.qHomFree_le_numPairs
    have hqb2 := S_pair.qHomFree_le_numPairs
    unfold psiPotential
    omega
  have hg_const_p :
      ∀ g' ∈ ({g} : Finset ℕ), ∃ γ' : ZMod 2,
        ∀ u : ℕ → ZMod 2, S_pair.inPairZeroSet u → S_pair.evalVar u g' = γ' := by
    intro g' hg'
    rw [Finset.mem_singleton] at hg'
    subst hg'
    refine ⟨γ, fun u hu_pz => ?_⟩
    have hvL_pv_p : vL ∈ S_pair.pairedVars := Finset.mem_insert_self vL _
    have hpart_vL_p : S_pair.partner vL = vR := by dsimp [S_pair, createPair]; simp
    have hmul0 : u vL * u vR = 0 := by
      have h0 := hu_pz vL hvL_pv_p
      rwa [hpart_vL_p] at h0
    have hg_p : g' ∈ S_pair.gateVars := hg_n
    rw [S_pair.evalVar_gate u hg_p]
    have hl_p : (S_pair.gates g').left = some vL := hl_n
    have hr_p : (S_pair.gates g').right = some vR := hr_n
    have hvL_par_p : vL ∈ S_pair.params := (Finset.mem_sdiff.mp hvL_n).1
    have hvR_par_p : vR ∈ S_pair.params := (Finset.mem_sdiff.mp hvR_n).1
    rw [hl_p, hr_p]
    dsimp [evalOpt]
    rw [S_pair.evalVar_param u hvL_par_p, S_pair.evalVar_param u hvR_par_p]
    change (S_norm.gates g').op (u vL) (u vR) = γ
    rw [hop_n (u vL) (u vR), hmul0, zero_add]
  rcases S_pair.deletePureAndConstGates_exists hspec_p.1 {g} ∅
      (Finset.singleton_subset_iff.mpr hg_n) hg_const_p (Finset.empty_subset _)
      (fun _ h => (Finset.notMem_empty _ h).elim) with
    ⟨S₃, hc₃, hpar₃, hpv₃, hpart₃, haux₃, heq₃, _, _, hcard₃, hdeg0₃, _, hmeas_le₃, _⟩
  have hKall_eq :
      ({g} ∪ ∅ ∪ ({g} : Finset ℕ).biUnion S_pair.gateChildren) =
        insert g (S.gateChildren g) := by
    have hch_p : S_pair.gateChildren g = S.gateChildren g := (hch_n g).trans hch_g₂
    ext z
    simp [hch_p]
  rw [hKall_eq] at hcard₃
  have hg_not_ch : g ∉ S.gateChildren g := by
    intro hmem
    rcases Finset.mem_filter.mp hmem with ⟨_, hlr⟩
    rcases hlr with hlg | hrg
    · exact Nat.lt_irrefl _ ((S.gate_left_valid g hg g hlg).2 hg)
    · exact Nat.lt_irrefl _ ((S.gate_right_valid g hg g hrg).2 hg)
  have hcard_ins : (insert g (S.gateChildren g)).card = (S.gateChildren g).card + 1 :=
    Finset.card_insert_of_notMem hg_not_ch
  have hch_pos : 1 ≤ (S.gateChildren g).card := Finset.card_pos.mpr hch_ne
  rcases S_pair.psiPotential_sub_gates_le_of_same_base_sub_eqRow S₃ S_pair.u0AuxVars
      hpar₃ hpv₃ (fun p _ => by rw [hpart₃]) haux₃ (le_of_eq heq₃) hdeg0₃ with
    ⟨hu0_sub₃, _, _, _, _, _, hpsi_diff₃⟩
  have hu0aux_sub₃ : S_pair.u0AuxVars ⊆ S₃.u0AuxVars := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzu, hza⟩
    exact Finset.mem_inter.mpr ⟨hu0_sub₃ hzu, haux₃.symm ▸ hza⟩
  have hel₃_le : S₃.eLive S₃.u0AuxVars ≤ S₃.eLive S_pair.u0AuxVars :=
    S₃.eLive_antitone hu0aux_sub₃
  have hpsi₃_mono : S₃.psiPotential S₃.u0AuxVars ≤ S₃.psiPotential S_pair.u0AuxVars := by
    unfold psiPotential; omega
  have hgv_p_eq : S_pair.gateVars = S_norm.gateVars := rfl
  have hpsi_bound :
      S₃.psiPotential S₃.u0AuxVars + ((insert g (S.gateChildren g)).card : ℤ) ≤
        S.psiPotential S.u0AuxVars + 2 := by
    omega
  refine ⟨S₃, hc₃, hpsi_bound, by omega, ?_⟩
  have hm_all : S_norm.fullMeasure = S.fullMeasure := hm_n.trans hmeas₂
  exact hm_all ▸ lt_of_le_of_lt hmeas_le₃ hmeas_p

/-! ### `IsU0AuxReduced` & `IsFullCanonicalU0Aux` Normal Form, Exact Credits, and Global Budget -/

/-- **Universal Exact Credit Law under `u0AuxVars` for Same-Base Sub-Equation Reductions**:
whenever `S'` preserves `params`, `pairedVars`, `partner` on `pairedVars`, and `auxVars`, has
`S'.eqRowSpace ≤ S.eqRowSpace`, and preserves `gateOutDeg = 0` on `S.baseVars`, we have
`S.u0Vars ⊆ S'.u0Vars`, `S'.liveAuxVars ⊆ S.liveAuxVars`, `S.kFree ≤ S'.kFree`,
`S.qHomFree ≤ S'.qHomFree`, and the exact `psiPotential (·.u0AuxVars)` credit inequality
`S'.psiPotential S'.u0AuxVars + (|G| - |G'|) + (|A_live| - |A'_live|) + 7 ΔkFree + 4 ΔqHomFree ≤
  S.psiPotential S.u0AuxVars`. -/
theorem psiPotential_u0AuxVars_exact_credit_of_same_base_sub_eqRow {n : ℕ}
    (S S' : FairSemiCircuit n)
    (hparams : S'.params = S.params)
    (hpaired : S'.pairedVars = S.pairedVars)
    (hpartner : ∀ p ∈ S.pairedVars, S'.partner p = S.partner p)
    (haux : S'.auxVars = S.auxVars)
    (heq_le : S'.eqRowSpace ≤ S.eqRowSpace)
    (hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0) :
    S.u0Vars ⊆ S'.u0Vars ∧
    S'.liveAuxVars ⊆ S.liveAuxVars ∧
    S.kFree ≤ S'.kFree ∧
    S.qHomFree ≤ S'.qHomFree ∧
    S'.psiPotential S'.u0AuxVars +
      ((S.gateVars.card : ℤ) - (S'.gateVars.card : ℤ)) +
      ((S.liveAuxVars.card : ℤ) - (S'.liveAuxVars.card : ℤ)) +
      7 * ((S'.kFree : ℤ) - (S.kFree : ℤ)) +
      4 * ((S'.qHomFree : ℤ) - (S.qHomFree : ℤ)) ≤
      S.psiPotential S.u0AuxVars := by
  rcases psiPotential_sub_gates_le_of_same_base_sub_eqRow S S' ∅
      hparams hpaired hpartner haux heq_le hdeg0 with
    ⟨hu0_sub, _, _, hkfree_le, hqhf_le, _, _⟩
  have hbase_eq : S'.baseVars = S.baseVars := by
    unfold baseVars; rw [hparams, haux]
  have hla_sub : S'.liveAuxVars ⊆ S.liveAuxVars := by
    intro a ha'
    rcases Finset.mem_inter.mp ha' with ⟨hal', haa'⟩
    rcases Finset.mem_sdiff.mp hal' with ⟨hab', hanu'⟩
    rw [hbase_eq] at hab'
    rw [haux] at haa'
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hab', fun hu => hanu' (hu0_sub hu)⟩, haa'⟩
  have hhalf_eq : S'.halfPairs = S.halfPairs := by
    ext p
    simp only [halfPairs, Finset.mem_filter, hpaired]
    constructor
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp] at hlt; exact ⟨hp, hlt⟩
    · rintro ⟨hp, hlt⟩; rw [hpartner p hp]; exact ⟨hp, hlt⟩
  have hnp_eq : S'.numPairs = S.numPairs := by
    unfold numPairs; rw [hhalf_eq]
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := by
    unfold unpairedParams; rw [hparams, hpaired]
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hqb1 := S.qHomFree_le_numPairs
  have hqb2 := S'.qHomFree_le_numPairs
  have hA := S.psiPotential_u0AuxVars_eq
  have hB := S'.psiPotential_u0AuxVars_eq
  refine ⟨hu0_sub, hla_sub, hkfree_le, hqhf_le, ?_⟩
  omega

theorem deleteUnusedGate_u0AuxVars_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (hno_ch : S.gateChildren gElim = ∅)
    (hnot_out : S.output.wire ≠ some gElim) :
    let S' := S.deleteUnusedGate gElim hg hno_ch hnot_out
    S'.ComputesOnPairs f ∧
    S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  have hspec := S.deleteUnusedGate_spec hcomp gElim hg hno_ch hnot_out
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout0⟩
    ext g
    simp only [S', deleteUnusedGate, gateChildren, Finset.mem_filter, Finset.mem_erase,
      Finset.notMem_empty, iff_false, not_and]
    intro hge hlr
    have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, hlr⟩
    rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  rcases S.psiPotential_u0AuxVars_exact_credit_of_same_base_sub_eqRow S'
      rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0 with
    ⟨_, hla_sub, hk_le, hq_le, hpsi_ineq⟩
  have hgates : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
  have hla_le : S'.liveAuxVars.card ≤ S.liveAuxVars.card := Finset.card_le_card hla_sub
  rcases S.deleteUnusedGate_psi_step ∅ hcomp S.cheapSpanIndep_empty gElim hg hno_ch hnot_out with
    ⟨_, _, _, hmeas'⟩
  exact ⟨hspec.1, by omega, hmeas'⟩

theorem deleteSingleInputGate_u0AuxVars_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gElim : ℕ) (hg : gElim ∈ S.gateVars)
    (target : Option ℕ)
    (htarget : target = none ∨ target = (S.gates gElim).left ∨ target = (S.gates gElim).right)
    (offset : ZMod 2)
    (hsem : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u gElim = S.evalOpt u target + offset) :
    let S' := S.deleteSingleInputGate gElim hg target htarget offset
    S'.ComputesOnPairs f ∧
    S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  rcases S.deleteSingleInputGate_psi_step ∅ hcomp S.cheapSpanIndep_empty
      gElim hg target htarget offset hsem with
    ⟨hc', _, _, hmeas'⟩
  have htarget_ne : ∀ v : ℕ, S.gateOutDeg v = 0 → target ≠ some v := by
    intro v h0 ht_eq
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, _⟩
    rcases htarget with rfl | hleft | hright
    · simp at ht_eq
    · have hmem : gElim ∈ S.gateChildren v :=
        Finset.mem_filter.mpr ⟨hg, Or.inl (hleft.symm.trans ht_eq)⟩
      rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    · have hmem : gElim ∈ S.gateChildren v :=
        Finset.mem_filter.mpr ⟨hg, Or.inr (hright.symm.trans ht_eq)⟩
      rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    have ht_ne : target ≠ some v := htarget_ne v h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, ?_⟩
    · ext g
      simp only [S', deleteSingleInputGate, gateChildren, rerouteSemiGate, Finset.mem_filter,
        Finset.mem_erase, Finset.notMem_empty, iff_false, not_and]
      intro hge hlr
      rcases hlr with hl | hr
      · by_cases heq : (S.gates g).left = some gElim
        · simp only [heq, ↓reduceIte] at hl; exact ht_ne hl
        · simp only [heq, ↓reduceIte] at hl
          have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, Or.inl hl⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
      · by_cases heq : (S.gates g).right = some gElim
        · simp only [heq, ↓reduceIte] at hr; exact ht_ne hr
        · simp only [heq, ↓reduceIte] at hr
          have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, Or.inr hr⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    · dsimp [S', deleteSingleInputGate, rerouteSemiOutput]
      by_cases heq : S.output.wire = some gElim
      · simp [heq, ht_ne]
      · simp [heq, hout0]
  rcases S.psiPotential_u0AuxVars_exact_credit_of_same_base_sub_eqRow S'
      rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0 with
    ⟨_, hla_sub, hk_le, hq_le, hpsi_ineq⟩
  have hgates : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
  have hla_le : S'.liveAuxVars.card ≤ S.liveAuxVars.card := Finset.card_le_card hla_sub
  exact ⟨hc', by omega, hmeas'⟩

theorem moveAffineGate_u0AuxVars_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gMove : ℕ) (hg : gMove ∈ S.gateVars)
    (haff : anfQuad (S.gates gMove).op = 0)
    (hl_base : ∀ v ∈ (S.gates gMove).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates gMove).right, v ∈ S.params ∪ S.auxVars) :
    let S' := S.moveAffineGate gMove hg hl_base hr_base
    S'.ComputesOnPairs f ∧
    S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  rcases S.moveAffineGate_psi_step ∅ hcomp S.cheapSpanIndep_empty gMove hg haff hl_base hr_base with
    ⟨hc', _, _, hmeas'⟩
  let eNew : ℕ := (S.eqIds.sup id) + 1
  have he_not : eNew ∉ S.eqIds := by
    intro hmem
    have hle : eNew ≤ S.eqIds.sup id := Finset.le_sup (f := id) hmem
    dsimp [eNew] at hle; omega
  have hg_not_base : gMove ∉ S.baseVars := by
    intro hgb
    rcases Finset.mem_union.mp hgb with hgp | hga
    · exact Finset.disjoint_left.mp S.disj_params_gates hgp hg
    · exact Finset.disjoint_left.mp S.disj_aux_gates hga hg
  have hu0_sub : S.u0Vars ⊆ S'.u0Vars := S.u0Vars_subset_moveAffineGate gMove hg hl_base hr_base
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S'.gateOutDeg v = 0 := by
    intro v _ h0
    rcases (S.gateOutDeg_eq_zero_iff v).mp h0 with ⟨hch0, hout0⟩
    apply (S'.gateOutDeg_eq_zero_iff v).mpr
    refine ⟨?_, hout0⟩
    ext g
    simp only [S', moveAffineGate, gateChildren, Finset.mem_filter, Finset.mem_erase,
      Finset.notMem_empty, iff_false, not_and]
    intro hge hlr
    have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hge.2, hlr⟩
    rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
  let vNew : ℕ →₀ ZMod 2 := S'.eqRow eNew
  have heqRow_sup :
      S'.eqRowSpace =
        S.eqRowSpace ⊔
          Submodule.span (ZMod 2) (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) := by
    apply le_antisymm
    · rw [eqRowSpace, Submodule.span_le]
      intro y hy
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he, rfl⟩
      rcases Finset.mem_insert.mp he with rfl | he_old
      · exact Submodule.mem_sup_right
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self _)))
      · have hne : e ≠ eNew := fun h => he_not (h ▸ he_old)
        have hrow : S'.eqRow e = S.eqRow e := by
          change finsetVec (if e = eNew then _ else S.eqTerms e) = finsetVec (S.eqTerms e)
          simp [hne]
        rw [hrow]
        exact Submodule.mem_sup_left
          (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ he_old)))
    · rw [sup_le_iff]
      refine ⟨?_, ?_⟩
      · rw [eqRowSpace, Submodule.span_le]
        intro y hy
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨e, he_old, rfl⟩
        have hne : e ≠ eNew := fun h => he_not (h ▸ he_old)
        have hrow : S.eqRow e = S'.eqRow e := by
          change finsetVec (S.eqTerms e) = finsetVec (if e = eNew then _ else S.eqTerms e)
          simp [hne]
        rw [hrow]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem S'.eqRow (Finset.mem_insert_of_mem he_old)))
      · rw [Submodule.span_le]
        intro y hy
        rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hy)]
        exact Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem S'.eqRow (Finset.mem_insert_self eNew S.eqIds)))
  have hvNew_zero_of_deg0 : ∀ x ∈ S.baseVars, S.gateOutDeg x = 0 → vNew x = 0 := by
    intro x hx_base hx_deg0
    dsimp [vNew, eqRow]
    rw [finsetVec_apply]
    have hx_not : x ∉ S'.eqTerms eNew := by
      intro hxin
      dsimp [S', moveAffineGate, eNew] at hxin
      simp only [↓reduceIte] at hxin
      rcases (S.gateOutDeg_eq_zero_iff x).mp hx_deg0 with ⟨hch0, _⟩
      rcases mem_toggleOptTerm_or _ _ _ hxin with hxin1 | hr_eq
      · rcases mem_toggleOptTerm_or _ _ _ hxin1 with hx_sing | hl_eq
        · rw [Finset.mem_singleton.mp hx_sing] at hx_base
          exact hg_not_base hx_base
        · have hmem : gMove ∈ S.gateChildren x := Finset.mem_filter.mpr ⟨hg, Or.inl hl_eq⟩
          rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
      · have hmem : gMove ∈ S.gateChildren x := Finset.mem_filter.mpr ⟨hg, Or.inr hr_eq⟩
        rw [hch0] at hmem; exact Finset.notMem_empty _ hmem
    simp [hx_not]
  have hvNew_proj_u0 : projOn S.u0Vars vNew = 0 := by
    ext x
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hxu0 : x ∈ S.u0Vars
    · simp [hxu0, hvNew_zero_of_deg0 x (S.u0Vars_subset_baseVars hxu0)
        (Finset.mem_filter.mp hxu0).2]
    · simp [hxu0]
  have hkfree_le : S.kFree ≤ S'.kFree := by
    have hmap_u0 : S'.eqRowSpace.map (projOn S.u0Vars) = S.eqRowSpace.map (projOn S.u0Vars) := by
      rw [heqRow_sup, Submodule.map_sup, Submodule.map_span]
      have himg0 :
          (projOn S.u0Vars) '' (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) = {0} := by
        simp [hvNew_proj_u0]
      rw [himg0]; simp
    have hrk_eq : S'.rkOn S.u0Vars = S.rkOn S.u0Vars := by unfold rkOn; rw [hmap_u0]
    have hunion : S.u0Vars ∪ S'.u0Vars = S'.u0Vars := Finset.union_eq_right.mpr hu0_sub
    have hrk_u := S'.rkOn_union_le S.u0Vars S'.u0Vars
    rw [hunion, hrk_eq] at hrk_u
    have hcard_u : (S'.u0Vars \ S.u0Vars).card + S.u0Vars.card = S'.u0Vars.card :=
      Finset.card_sdiff_add_card_eq_card hu0_sub
    have hrk0_bound := S.rk0_le_card_u0Vars
    unfold kFree rk0 at hrk0_bound ⊢
    omega
  have hqhf_le : S.qHomFree ≤ S'.qHomFree := by
    unfold qHomFree
    apply Finset.card_le_card
    intro p hp
    unfold homFreeHalfPairs at hp ⊢
    classical
    rcases Finset.mem_filter.mp hp with ⟨hp_half, hd1, hd2, hquot0⟩
    have hp_pv : p ∈ S.pairedVars := (Finset.mem_filter.mp hp_half).1
    have hr_pv : S.partner p ∈ S.pairedVars := S.partner_mem p hp_pv
    have hp_b : p ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hp_pv)
    have hr_b : S.partner p ∈ S.baseVars := Finset.mem_union_left _ (S.paired_sub hr_pv)
    refine Finset.mem_filter.mpr ⟨hp_half, hdeg0 p hp_b hd1, hdeg0 (S.partner p) hr_b hd2, ?_⟩
    rintro _ ⟨w, ⟨hw_eq', hw_ker'⟩, rfl⟩
    rw [heqRow_sup] at hw_eq'
    rcases Submodule.mem_sup.mp hw_eq' with ⟨v, hv_eq, z, hz_span, rfl⟩
    have hspan_sing :
        Submodule.span (ZMod 2) (({vNew} : Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2)) =
        Submodule.span (ZMod 2) ({vNew} : Set (ℕ →₀ ZMod 2)) := by simp
    rw [hspan_sing, Submodule.mem_span_singleton] at hz_span
    rcases hz_span with ⟨c, rfl⟩
    have hv_ker : v ∈ LinearMap.ker (projOn S.u0Vars) := by
      rw [mem_ker_projOn_iff]
      intro x hx
      have hwx0 : (v + c • vNew) x = 0 :=
        (mem_ker_projOn_iff S'.u0Vars _).mp hw_ker' x (hu0_sub hx)
      have hvNew_x : vNew x = 0 :=
        hvNew_zero_of_deg0 x (S.u0Vars_subset_baseVars hx) (Finset.mem_filter.mp hx).2
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        hvNew_x, mul_zero, add_zero] at hwx0
      exact hwx0
    have hy_old : projOn S.liveVars v ∈ S.quotLiveSpace S.u0Vars := ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
    rcases hquot0 _ hy_old with ⟨hyp, hyr⟩
    have hp_live : p ∈ S.liveVars :=
      Finset.mem_sdiff.mpr ⟨hp_b, fun hu0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0).1).2 hp_pv⟩
    have hr_live : S.partner p ∈ S.liveVars :=
      Finset.mem_sdiff.mpr ⟨hr_b, fun hu0 => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0).1).2 hr_pv⟩
    have hp_live' : p ∈ S'.liveVars :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hp_pv),
        fun hu0' => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2 hp_pv⟩
    have hr_live' : S.partner p ∈ S'.liveVars :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (S.paired_sub hr_pv),
        fun hu0' => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu0').1).2 hr_pv⟩
    rw [projOn_apply] at hyp hyr
    simp only [hp_live, hr_live, ↓reduceIte] at hyp hyr
    have hvNew_p : vNew p = 0 := hvNew_zero_of_deg0 p hp_b hd1
    have hvNew_r : vNew (S.partner p) = 0 := hvNew_zero_of_deg0 (S.partner p) hr_b hd2
    have hpart_eq : S'.partner p = S.partner p := rfl
    rw [hpart_eq, projOn_apply, projOn_apply]
    exact ⟨by simp [hp_live', hyp, hvNew_p], by simp [hr_live', hyr, hvNew_r]⟩
  have hla_sub : S'.liveAuxVars ⊆ insert gMove S.liveAuxVars := by
    intro a ha'
    rcases Finset.mem_inter.mp ha' with ⟨hal', haa'⟩
    dsimp [S', moveAffineGate] at haa'
    rcases Finset.mem_insert.mp haa' with hag | ha_old
    · rw [hag]; exact Finset.mem_insert_self gMove _
    · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_old,
          fun hu => (Finset.mem_sdiff.mp hal').2 (hu0_sub hu)⟩, ha_old⟩)
  have hla_le : S'.liveAuxVars.card ≤ S.liveAuxVars.card + 1 :=
    le_trans (Finset.card_le_card hla_sub) (Finset.card_insert_le gMove S.liveAuxVars)
  have hgates : S'.gateVars.card + 1 = S.gateVars.card := Finset.card_erase_add_one hg
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hunp_eq : S'.unpairedParams.card = S.unpairedParams.card := rfl
  have hnp_eq : S'.numPairs = S.numPairs := rfl
  have hqb1 := S.qHomFree_le_numPairs
  have hqb2 := S'.qHomFree_le_numPairs
  have hA := S.psiPotential_u0AuxVars_eq
  have hB := S'.psiPotential_u0AuxVars_eq
  exact ⟨hc', by omega, hmeas'⟩

theorem moveSamePairGate_u0AuxVars_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (gPair p : ℕ) (hg : gPair ∈ S.gateVars) (hp : p ∈ S.pairedVars)
    (hl : (S.gates gPair).left = some p)
    (hr : (S.gates gPair).right = some (S.partner p)) :
    let S' := S.moveSamePairGate gPair p hg hp hl hr
    S'.ComputesOnPairs f ∧
    S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
    S'.fullMeasure < S.fullMeasure := by
  intro S'
  dsimp only [S', moveSamePairGate]
  let S₁ := S.samePairLinearize gPair
  have hcomp₁ : S₁.ComputesOnPairs f := S.samePairLinearize_computes hcomp gPair p hp hl hr
  have hdeg0 : ∀ v ∈ S.baseVars, S.gateOutDeg v = 0 → S₁.gateOutDeg v = 0 := by
    intro v _ h0
    rw [S.gateOutDeg_eq_zero_iff] at h0
    rw [S₁.gateOutDeg_eq_zero_iff]
    refine ⟨?_, h0.2⟩
    ext g
    simp only [S₁, samePairLinearize, gateChildren, Finset.mem_filter, Finset.notMem_empty,
      iff_false, not_and]
    intro hg' hlr
    have hlr_old : (S.gates g).left = some v ∨ (S.gates g).right = some v := by
      by_cases hgp : g = gPair <;> simpa [hgp] using hlr
    have hmem : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hg', hlr_old⟩
    rw [h0.1] at hmem; exact Finset.notMem_empty _ hmem
  rcases S.psiPotential_u0AuxVars_exact_credit_of_same_base_sub_eqRow S₁
      rfl rfl (fun _ _ => rfl) rfl le_rfl hdeg0 with
    ⟨_, hla_sub₁, hk_le₁, hq_le₁, hpsi₁_ineq⟩
  have hgates₁ : S₁.gateVars.card = S.gateVars.card := rfl
  rw [hgates₁] at hpsi₁_ineq
  have hla_le₁ : S₁.liveAuxVars.card ≤ S.liveAuxVars.card := Finset.card_le_card hla_sub₁
  have hmeas₁ : S₁.fullMeasure = S.fullMeasure := rfl
  have haff₁ : anfQuad (S₁.gates gPair).op = 0 := by
    simp [S₁, samePairLinearize, anfQuad_affinePartOp]
  rcases S₁.moveAffineGate_u0AuxVars_psi_step hcomp₁ gPair hg haff₁
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hl, Option.mem_def, Option.some.injEq] at hv
      subst hv; exact Finset.mem_union_left _ (S.paired_sub hp))
    (by
      intro v hv
      simp only [S₁, samePairLinearize, ↓reduceIte, hr, Option.mem_def, Option.some.injEq] at hv
      subst hv; exact Finset.mem_union_left _ (S.paired_sub (S.partner_mem p hp))) with
    ⟨hc', hpsi₂, hmeas₂⟩
  exact ⟨hc', le_trans hpsi₂ (by omega), hmeas₁ ▸ hmeas₂⟩

theorem homFreeHalfPair_u0AuxVars_psi_step {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    {p : ℕ} (hp : p ∈ S.homFreeHalfPairs) :
    let hp_pv : p ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hp).1
    let S' := S.fixPairedZero p hp_pv
    S'.ComputesOnPairs f ∧
    S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
    S'.fullMeasure < S.fullMeasure := by
  intro hp_pv S'
  rcases S.homFreeHalfPair_fixPairedZero_emptyBank_psi_step hcomp hp with
    ⟨hc', _, _, hmeas'⟩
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
    ⟨hbase', hdeg_other, hu0_sub, _, _, _, _, _, helive_mono, hhf_pres⟩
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
    · rintro (hzr | hz)
      · rw [hzr]
        have hr_base' : r ∈ S'.baseVars := by
          rw [hbase']; exact Finset.mem_erase.mpr ⟨hr_ne_p, Finset.mem_union_left _ hr_param⟩
        have hr_not_pv' : r ∉ S'.pairedVars := Finset.notMem_erase r _
        exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hr_base', hr_not_pv'⟩,
          (hdeg_other r hr_ne_p (by simp)).trans hr_deg0⟩
      · exact hu0_sub hz
  -- Note: `helive_mono S.u0AuxVars S.u0AuxVars_subset_u0Vars` gives
  -- `S'.eLive S.u0AuxVars ≤ S.eLive S.u0AuxVars`, and `S.u0AuxVars ⊆ S'.u0AuxVars`!
  have hu0aux_sub : S.u0AuxVars ⊆ S'.u0AuxVars := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzu, hza⟩
    exact Finset.mem_inter.mpr ⟨hu0_sub hzu, hza⟩
  have hel_le : S'.eLive S'.u0AuxVars ≤ S.eLive S.u0AuxVars :=
    le_trans (S'.eLive_antitone hu0aux_sub)
      (helive_mono S.u0AuxVars S.u0AuxVars_subset_u0Vars)
  -- Recover `S.kFree + 1 ≤ S'.kFree` and `S.qHomFree ≤ S'.qHomFree + 1`:
  -- Wait: even simpler, from `homFreeHalfPair_fixPairedZero_emptyBank_psi_step`:
  -- `S'.liveAuxVars = S.liveAuxVars` directly! Let's prove `hrk0_le : S'.rk0 ≤ S.rk0` via
  -- `homFreeHalfPair` definition in 20 lines:
  have hrk0_le : S'.rk0 ≤ S.rk0 := by
    have hdisj_r_u0 : Disjoint ({r} : Finset ℕ) S.u0Vars :=
      Finset.disjoint_singleton_left.mpr hr_not_u0
    -- Every `v' ∈ S'.eqRowSpace` vanishing on `S.u0Vars` also vanishes on `r`!
    let W' := S'.eqRowSpace.map (projOn S'.u0Vars)
    have hker_bot : W' ⊓ LinearMap.ker (projOn S.u0Vars) = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rcases hy with ⟨⟨v', hv'_eq, rfl⟩, hy_ker⟩
      rw [Submodule.mem_bot]
      ext z
      rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
      by_cases hzu' : z ∈ S'.u0Vars
      · rw [hu0'] at hzu'
        rcases Finset.mem_insert.mp hzu' with hzr | hzu
        · rw [hzr]
          -- Reconstruct `v ∈ S.eqRowSpace` matching `v'` outside `p`:
          have hex_v : ∃ v ∈ S.eqRowSpace, ∀ q ≠ p, v q = v' q := by
            have hspan : ∀ x ∈ S'.eqRowSpace, ∃ v ∈ S.eqRowSpace, ∀ q ≠ p, v q = x q := by
              intro x hx
              refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
              · intro w hw
                rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨e, he, rfl⟩
                refine ⟨S.eqRow e, Submodule.subset_span (Finset.mem_coe.mpr
                  (Finset.mem_image_of_mem _ he)), fun q hqp => ?_⟩
                change finsetVec (S.eqTerms e) q = finsetVec (S'.eqTerms e) q
                rw [finsetVec_apply, finsetVec_apply]
                dsimp [S', fixPairedZero, substEqTerms]
                by_cases hpe : p ∈ S.eqTerms e
                · simp [hpe, hqp]
                · simp [hpe]
              · exact ⟨0, Submodule.zero_mem _, fun _ _ => rfl⟩
              · rintro x₁ x₂ _ _ ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩
                exact ⟨v₁ + v₂, Submodule.add_mem _ hv₁ hv₂, fun q hqp => by
                  simp [h₁ q hqp, h₂ q hqp]⟩
              · rintro c x₁ _ ⟨v₁, hv₁, h₁⟩
                exact ⟨c • v₁, Submodule.smul_mem _ c hv₁, fun q hqp => by
                  simp [h₁ q hqp]⟩
            exact hspan v' hv'_eq
          rcases hex_v with ⟨v, hv_eq, hv_match⟩
          have hv_ker : v ∈ LinearMap.ker (projOn S.u0Vars) := by
            rw [mem_ker_projOn_iff]
            intro q hq
            have hqp : q ≠ p := fun h => hp_not_u0 (h ▸ hq)
            rw [hv_match q hqp]
            have h1 := (mem_ker_projOn_iff S.u0Vars _).mp hy_ker q hq
            rw [projOn_apply] at h1
            simpa [hu0_sub hq] using h1
          have hquot0 := by
            have hp' := hp; unfold homFreeHalfPairs at hp'; classical
            exact (Finset.mem_filter.mp hp').2.2.2 _ ⟨v, ⟨hv_eq, hv_ker⟩, rfl⟩
          have hr_live : r ∈ S.liveVars :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hr_param, hr_not_u0⟩
          have hvr0 : v r = 0 := by
            have h2 := hquot0.2
            rw [projOn_apply] at h2
            simpa [r, hr_live] using h2
          have h1 := hvr0
          rw [hv_match r hr_ne_p] at h1
          simpa [hu0'] using h1
        · have h1 := (mem_ker_projOn_iff S.u0Vars _).mp hy_ker z hzu
          rw [projOn_apply] at h1
          simpa [hu0', hzu] using h1
      · simp [hzu']
    have hW'_fd : Module.Finite (ZMod 2) W' :=
      finiteDimensional_of_le_range_projOn S'.u0Vars W' (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
    have hrn := finrank_map_add_finrank_inf_ker W' (projOn S.u0Vars)
    rw [hker_bot, finrank_bot, add_zero] at hrn
    have hmap_eq : W'.map (projOn S.u0Vars) = S'.eqRowSpace.map (projOn S.u0Vars) := by
      dsimp [W']
      rw [← Submodule.map_comp, projOn_comp, Finset.inter_eq_left.mpr hu0_sub]
    rw [hmap_eq] at hrn
    have hrk_old : S'.rkOn S.u0Vars ≤ S.rkOn S.u0Vars := by
      -- Every row of `S'.eqRowSpace` agrees with a row of `S.eqRowSpace` on `S.u0Vars` (since `p ∉ S.u0Vars`)!
      have hmap_sub : S'.eqRowSpace.map (projOn S.u0Vars) ≤ S.eqRowSpace.map (projOn S.u0Vars) := by
        rintro _ ⟨v', hv'_eq, rfl⟩
        -- Use span_induction as above:
        refine Submodule.span_induction
          (p := fun v' _ => projOn S.u0Vars v' ∈ S.eqRowSpace.map (projOn S.u0Vars)) ?_ ?_ ?_ ?_ hv'_eq
        · intro w hw
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hw) with ⟨e, he, rfl⟩
          refine ⟨S.eqRow e, Submodule.subset_span (Finset.mem_coe.mpr
            (Finset.mem_image_of_mem _ he)), ?_⟩
          ext q
          rw [projOn_apply, projOn_apply]
          by_cases hqu : q ∈ S.u0Vars
          · have hqp : q ≠ p := fun h => hp_not_u0 (h ▸ hqu)
            change (if q ∈ S.u0Vars then finsetVec (S.eqTerms e) q else 0) =
              (if q ∈ S.u0Vars then finsetVec (S'.eqTerms e) q else 0)
            simp only [hqu, ↓reduceIte, finsetVec_apply]
            dsimp [S', fixPairedZero, substEqTerms]
            by_cases hpe : p ∈ S.eqTerms e <;> simp [hpe, hqp]
          · simp [hqu]
        · rw [map_zero]; exact Submodule.zero_mem _
        · intro x₁ x₂ _ _ h₁ h₂; rw [map_add]; exact Submodule.add_mem _ h₁ h₂
        · intro c x₁ _ h₁; rw [map_smul]; exact Submodule.smul_mem _ c h₁
      have : Module.Finite (ZMod 2) (S.eqRowSpace.map (projOn S.u0Vars)) :=
        finiteDimensional_of_le_range_projOn S.u0Vars _ (by rintro _ ⟨v, _, rfl⟩; exact ⟨v, rfl⟩)
      exact Submodule.finrank_mono hmap_sub
    unfold rk0 rkOn at hrk_old ⊢
    dsimp [W'] at hrn
    omega
  have hkfree_inc : S.kFree + 1 ≤ S'.kFree := by
    have hcard_u0 : S'.u0Vars.card = S.u0Vars.card + 1 := by
      rw [hu0', Finset.card_insert_of_notMem hr_not_u0]
    have hb := S.rk0_le_card_u0Vars
    unfold kFree; omega
  have hqhf_er : S.qHomFree ≤ S'.qHomFree + 1 := by
    have hsub : S.homFreeHalfPairs.erase p ⊆ S'.homFreeHalfPairs := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqp, hq_hf⟩
      have hq_pv : q ∈ S.pairedVars := (S.mem_homFreeHalfPairs_sub hq_hf).1
      have hqr : q ≠ r := by
        intro hEq
        have hlt_p : p < r := by
          have hp' := hp; unfold homFreeHalfPairs at hp'; classical
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
        have hlt_q : q < S.partner q := by
          have hq' := hq_hf; unfold homFreeHalfPairs at hq'; classical
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2
        rw [hEq, S.partner_invol p hp_pv] at hlt_q
        omega
      exact hhf_pres q hq_hf (Finset.mem_erase.mpr ⟨hqr, Finset.mem_erase.mpr ⟨hqp, hq_pv⟩⟩)
        (by simp)
    have h1 : (S.homFreeHalfPairs.erase p).card + 1 = S.qHomFree := Finset.card_erase_add_one hp
    have h2 : (S.homFreeHalfPairs.erase p).card ≤ S'.qHomFree := Finset.card_le_card hsub
    omega
  have hnp : S'.numPairs + 1 = S.numPairs := hspec.2.2.1
  have heff : S'.effDim = S.effDim := hspec.2.2.2.1
  have hpart1 := S.kFree_add_rAct_add_numPairs
  have hpart2 := S'.kFree_add_rAct_add_numPairs
  have hqb1 := S.qHomFree_le_numPairs
  have hqb2 := S'.qHomFree_le_numPairs
  have hgv : S'.gateVars.card = S.gateVars.card := rfl
  have hd1 := S.psiPotential_add_twelve_mul_effDim S.u0AuxVars
  have hd2 := S'.psiPotential_add_twelve_mul_effDim S'.u0AuxVars
  exact ⟨hc', by omega, hmeas'⟩

/-- **`u0AuxVars` Irreducibility (`IsU0AuxReduced`)**:
no strictly smaller-`fullMeasure` state `S'` computing `f` on `Z(P')` satisfies
`S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars`. -/
def IsU0AuxReduced {n : ℕ} (S : FairSemiCircuit n)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ¬ ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
      S'.fullMeasure < S.fullMeasure

lemma IsU0AuxReduced.of_le {n : ℕ} {S S₁ : FairSemiCircuit n}
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hred : S.IsU0AuxReduced f)
    (hpsi : S₁.psiPotential S₁.u0AuxVars ≤ S.psiPotential S.u0AuxVars)
    (hmeas : S₁.fullMeasure ≤ S.fullMeasure) :
    S₁.IsU0AuxReduced f := by
  rintro ⟨S', hc', hp', hm'⟩
  exact hred ⟨S', hc', le_trans hp' hpsi, lt_of_lt_of_le hm' hmeas⟩

lemma u0AuxReduced_homFreeHalfPairs_eq_empty {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f) :
    S.homFreeHalfPairs = ∅ ∧ S.qHomFree = 0 := by
  have hemp : S.homFreeHalfPairs = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
    rcases S.homFreeHalfPair_u0AuxVars_psi_step hcomp hp with ⟨hc', hp', hm'⟩
    exact hred ⟨_, hc', hp', hm'⟩
  exact ⟨hemp, by unfold qHomFree; rw [hemp]; rfl⟩

/-- Rerouting a live auxiliary wire `src ∈ S.liveAuxVars` (`S.qHomFree = 0`) to any live/constant
`target` (`∀ w ∈ target, w ∈ S.liveVars ∧ w ≠ src`) strictly decreases `psiPotential (·.u0AuxVars)`
by at least `1` and strictly decreases `auxLiveMeasure` while preserving `fullMeasure` and
`effDim`. -/
theorem rerouteBasePin_liveAux_u0AuxVars_psi_lt {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hqhf0 : S.qHomFree = 0)
    (src : ℕ) (hsrc_la : src ∈ S.liveAuxVars)
    (target : Option ℕ) (offset : ZMod 2)
    (htarget_live : ∀ w ∈ target, w ∈ S.liveVars)
    (hne_src : ∀ w ∈ target, w ≠ src)
    (heq_val : ∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
      S.evalVar u src = S.evalOpt u target + offset) :
    have htarget_base : ∀ w ∈ target, w ∈ S.params ∪ S.auxVars :=
      fun w hw => (Finset.mem_sdiff.mp (htarget_live w hw)).1
    let S' := S.rerouteBasePin src target offset htarget_base
    S'.ComputesOnPairs f ∧
    S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
    S'.fullMeasure = S.fullMeasure ∧
    S'.effDim = S.effDim ∧
    S'.auxLiveMeasure < S.auxLiveMeasure := by
  intro htarget_base S'
  rcases Finset.mem_inter.mp hsrc_la with ⟨hsrc_live, hsrc_aux⟩
  have hhf_emp : S.homFreeHalfPairs = ∅ := Finset.card_eq_zero.mp hqhf0
  have hres := S.rerouteBasePin_liveAux_emptyBank_psi_le hcomp src hsrc_live hsrc_aux
    target offset htarget_live hne_src
    (fun _ hp => by rw [hhf_emp] at hp; exact (Finset.notMem_empty _ hp).elim)
    heq_val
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
  have hkfree_le : S.kFree ≤ S'.kFree := by
    have hunion : S.u0Vars ∪ S'.u0Vars = S'.u0Vars := Finset.union_eq_right.mpr hu0_sub
    have hrk_le : S'.rk0 ≤ (S'.u0Vars \ S.u0Vars).card + S.rk0 := by
      unfold rk0
      have h1 : S'.rkOn S'.u0Vars = S.rkOn (S.u0Vars ∪ S'.u0Vars) := by rw [hunion]; rfl
      rw [h1]
      have h2 := S.rkOn_union_le S.u0Vars S'.u0Vars
      omega
    have hcard_sd : (S'.u0Vars \ S.u0Vars).card + S.u0Vars.card = S'.u0Vars.card :=
      Finset.card_sdiff_add_card_eq_card hu0_sub
    have hb := S.rk0_le_card_u0Vars
    unfold kFree at hb ⊢
    omega
  have hla_lt : S'.liveAuxVars.card < S.liveAuxVars.card := hres.2.2.2.2
  have hgv : S'.gateVars.card = S.gateVars.card := rfl
  have hunp : S'.unpairedParams.card = S.unpairedParams.card := rfl
  have hnp : S'.numPairs = S.numPairs := rfl
  have hpart1 := S.kFree_add_rAct
  have hpart2 := S'.kFree_add_rAct
  have hqb2 := S'.qHomFree_le_numPairs
  have hA := S.psiPotential_u0AuxVars_eq
  have hB := S'.psiPotential_u0AuxVars_eq
  exact ⟨hres.1, by omega, hres.2.2.2.1, rfl, hres.2.2.2.2⟩

theorem rerouteZeroImpulseLive_u0AuxVars_psi_lt {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hqhf0 : S.qHomFree = 0)
    {v : ℕ} (hv_live : v ∈ S.liveVars) (himp0 : S.wireImpulse v = 0) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  have hv_base : v ∈ S.baseVars := (Finset.mem_sdiff.mp hv_live).1
  have hv_aux : v ∈ S.auxVars := by
    rcases Finset.mem_union.mp hv_base with hvp | hva
    · exfalso
      have h1 : S.wireImpulse v v = 0 := by rw [himp0]; rfl
      rw [S.wireImpulse_apply] at h1; simp [hvp] at h1
    · exact hva
  have hres := S.rerouteBasePin_liveAux_u0AuxVars_psi_lt hcomp hqhf0 v
    (Finset.mem_inter.mpr ⟨hv_live, hv_aux⟩) none (S.evalVar 0 v)
    (by intro _ h; simp at h) (by intro _ h; simp at h)
    (fun u _ => by
      dsimp [evalOpt]; rw [zero_add]
      exact S.evalVar_eq_const_of_wireImpulse_eq_zero hv_base himp0 u)
  exact ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩

theorem rerouteDupImpulseLive_u0AuxVars_psi_lt {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hqhf0 : S.qHomFree = 0)
    {v₁ v₂ : ℕ} (hv₁ : v₁ ∈ S.liveVars) (hv₂ : v₂ ∈ S.liveVars)
    (hne : v₁ ≠ v₂) (himp : S.wireImpulse v₁ = S.wireImpulse v₂) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  have hb₁ : v₁ ∈ S.baseVars := (Finset.mem_sdiff.mp hv₁).1
  have hb₂ : v₂ ∈ S.baseVars := (Finset.mem_sdiff.mp hv₂).1
  have haux_or :
      (v₁ ∈ S.auxVars ∧ v₂ ∈ S.liveVars ∧ v₂ ≠ v₁ ∧ S.wireImpulse v₂ = S.wireImpulse v₁) ∨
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
        S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
        S'.fullMeasure = S.fullMeasure ∧
        S'.effDim = S.effDim ∧
        S'.auxLiveMeasure < S.auxLiveMeasure := by
    intro src dst hsrc_l hsrc_a hdst_l hne_ds himp_ds
    have hsrc_b : src ∈ S.baseVars := (Finset.mem_sdiff.mp hsrc_l).1
    have hdst_b : dst ∈ S.baseVars := (Finset.mem_sdiff.mp hdst_l).1
    have hres := S.rerouteBasePin_liveAux_u0AuxVars_psi_lt hcomp hqhf0 src
      (Finset.mem_inter.mpr ⟨hsrc_l, hsrc_a⟩) (some dst)
      (S.evalVar 0 dst + S.evalVar 0 src)
      (fun w hw => by simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hdst_l)
      (fun w hw => by simp only [Option.mem_def, Option.some.injEq] at hw; subst hw; exact hne_ds)
      (fun u _ => S.evalVar_eq_add_const_of_wireImpulse_eq hdst_b hsrc_b himp_ds u)
    exact ⟨_, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, hres.2.2.2.2⟩
  rcases haux_or with ⟨ha₁, hv₂', hne', himp'⟩ | ⟨ha₂, hv₁', hne', himp'⟩
  · exact hdo v₁ v₂ hv₁ ha₁ hv₂' hne' himp'
  · exact hdo v₂ v₁ hv₂ ha₂ hv₁' hne' himp'

theorem swapUnitSupportLiveAux_u0AuxVars_psi_lt {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp : S.ComputesOnPairs f)
    (hinj : ∀ v₁ ∈ S.liveVars, ∀ v₂ ∈ S.liveVars,
      S.wireImpulse v₁ = S.wireImpulse v₂ → v₁ = v₂)
    {a : ℕ} (ha_la : a ∈ S.liveAuxVars)
    (hcard1 : (S.wireImpulse a).support.card = 1) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.psiPotential S'.u0AuxVars + 1 ≤ S.psiPotential S.u0AuxVars ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim ∧
      S'.auxLiveMeasure < S.auxLiveMeasure := by
  rcases Finset.mem_inter.mp ha_la with ⟨ha_live, ha_aux⟩
  rcases Finset.card_eq_one.mp hcard1 with ⟨x, hsupp_eq⟩
  have hx_mem_supp : x ∈ (S.wireImpulse a).support := by
    rw [hsupp_eq]; exact Finset.mem_singleton_self x
  have hxa_ne0 : S.wireImpulse a x ≠ 0 := Finsupp.mem_support_iff.mp hx_mem_supp
  have ha_np : a ∉ S.params := fun hp =>
    Finset.disjoint_left.mp S.disj_params_aux hp ha_aux
  have hx_par : x ∈ S.params := by
    by_contra hx_np
    rw [S.wireImpulse_apply] at hxa_ne0; simp [hx_np] at hxa_ne0
  have hxa1 : S.wireImpulse a x = 1 := by
    rcases zmod_two_eq_zero_or_one (S.wireImpulse a x) with h0 | h1
    · exact (hxa_ne0 h0).elim
    · exact h1
  have hhom1 : S.homImpulse x a = 1 := by
    have h := hxa1; rw [S.wireImpulse_apply] at h; simpa [hx_par, ha_np, ha_aux] using h
  have himp_eq_x : S.wireImpulse a = S.wireImpulse x := by
    ext z
    by_cases hzx : z = x
    · subst hzx; rw [hxa1, S.wireImpulse_apply]; simp [hx_par]
    · have hz_not_supp : z ∉ (S.wireImpulse a).support := by rw [hsupp_eq]; simp [hzx]
      have hza0 : S.wireImpulse a z = 0 := Finsupp.notMem_support_iff.mp hz_not_supp
      rw [hza0, S.wireImpulse_apply]
      by_cases hzp : z ∈ S.params <;> simp [hzp, hx_par, hzx]
  have hx_not_live : x ∉ S.liveVars := by
    intro hx_live
    exact ha_np (hinj a ha_live x hx_live himp_eq_x ▸ hx_par)
  have hx_u0 : x ∈ S.u0Vars := by
    by_contra hx_nu0
    exact hx_not_live (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hx_par, hx_nu0⟩)
  have hx_npv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx_u0).1).2
  have hx_unp : x ∈ S.unpairedParams := Finset.mem_sdiff.mpr ⟨hx_par, hx_npv⟩
  rcases S.swapParamAux_liveAux_u0AuxVars_psi_le hcomp hx_unp ha_la hhom1 with
    ⟨hc₁, _, hstrict, hmeas₁, heff₁⟩
  rcases S.swapLiveAuxWithU0Param_emptyBank_psi_eq hcomp ha_la
      (Finset.mem_inter.mpr ⟨hx_unp, hx_u0⟩) hxa1 with
    ⟨_, _, _, _, _, _⟩
  let S₁ := S.swapParamAux x a hx_unp ha_aux hhom1
  have hu0₁ : S₁.u0Vars = S.u0Vars := (S.u0Vars_swapParamAux x a hx_unp ha_aux hhom1).1
  have hbase₁ : S₁.baseVars = S.baseVars := by
    ext z
    simp only [S₁, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
    by_cases hzx : z = x
    · subst hzx; simp [hx_par]
    · by_cases hza : z = a
      · subst hza; simp [ha_aux]
      · simp [hzx, hza]
  have hlive₁ : S₁.liveVars = S.liveVars := by unfold liveVars; rw [hbase₁, hu0₁]
  have haux_lt : S₁.auxLiveMeasure < S.auxLiveMeasure := by
    unfold auxLiveMeasure
    rw [hlive₁]
    have hsub_er : S.liveVars ∩ S₁.auxVars ⊆ (S.liveVars ∩ S.auxVars).erase a := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzl, hza₁⟩
      dsimp [S₁, swapParamAux] at hza₁
      rcases Finset.mem_insert.mp hza₁ with hzx | hza_er
      · exact (hx_not_live (hzx ▸ hzl)).elim
      · rcases Finset.mem_erase.mp hza_er with ⟨hne, hza⟩
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hzl, hza⟩⟩
    exact lt_of_le_of_lt (Finset.card_le_card hsub_er)
      (Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨ha_live, ha_aux⟩))
  exact ⟨S₁, hc₁, hstrict hx_u0, hmeas₁, heff₁, haux_lt⟩

/-- **Full Canonical `u0AuxVars` Normal Form (`IsFullCanonicalU0Aux`)**:
`IsU0AuxReduced` strengthened with non-zero, pairwise-distinct live impulses, support `≥ 2` on
`liveAuxVars`, and `M_{A_live, P_{u_0}} = 0`. -/
def IsFullCanonicalU0Aux {n : ℕ} (S : FairSemiCircuit n)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  S.IsU0AuxReduced f ∧
  (∀ v ∈ S.liveVars, S.wireImpulse v ≠ 0) ∧
  (∀ v₁ ∈ S.liveVars, ∀ v₂ ∈ S.liveVars,
    S.wireImpulse v₁ = S.wireImpulse v₂ → v₁ = v₂) ∧
  (∀ a ∈ S.liveAuxVars, 2 ≤ (S.wireImpulse a).support.card) ∧
  (∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0)

/-- **Well-Founded Normalization to `IsFullCanonicalU0Aux`**:
every `IsU0AuxReduced` state `S` computing `f` on `Z(P)` admits an `IsFullCanonicalU0Aux`
descendant `S'` with `S'.ComputesOnPairs f`,
`S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars`, `S'.fullMeasure = S.fullMeasure`, and
`S'.effDim = S.effDim`. -/
theorem exists_fullCanonicalU0Aux_of_u0AuxReduced {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f) :
    ∃ S' : FairSemiCircuit n,
      S'.ComputesOnPairs f ∧
      S'.IsFullCanonicalU0Aux f ∧
      S'.psiPotential S'.u0AuxVars ≤ S.psiPotential S.u0AuxVars ∧
      S'.fullMeasure = S.fullMeasure ∧
      S'.effDim = S.effDim := by
  classical
  have hgo :
      ∀ (α : ℕ) (S₁ : FairSemiCircuit n),
        S₁.auxLiveMeasure = α →
        S₁.ComputesOnPairs f →
        S₁.IsU0AuxReduced f →
        ∃ S' : FairSemiCircuit n,
          S'.ComputesOnPairs f ∧
          S'.IsFullCanonicalU0Aux f ∧
          S'.psiPotential S'.u0AuxVars ≤ S₁.psiPotential S₁.u0AuxVars ∧
          S'.fullMeasure = S₁.fullMeasure ∧
          S'.effDim = S₁.effDim := by
    intro α
    induction α using Nat.strong_induction_on with
    | h α ih =>
      intro S₁ hα₁ hcomp₁ hred₁
      have hqhf0 := (S₁.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp₁ hred₁).2
      by_cases hzero : ∃ v ∈ S₁.liveVars, S₁.wireImpulse v = 0
      · rcases hzero with ⟨v, hvl, himp0⟩
        rcases S₁.rerouteZeroImpulseLive_u0AuxVars_psi_lt hcomp₁ hqhf0 hvl himp0 with
          ⟨S₂, hc₂, hpsi₂, hmeas₂, heff₂, haux₂⟩
        have hpsi_le₂ : S₂.psiPotential S₂.u0AuxVars ≤ S₁.psiPotential S₁.u0AuxVars := by omega
        rcases ih S₂.auxLiveMeasure (hα₁ ▸ haux₂) S₂ rfl hc₂
            (hred₁.of_le hpsi_le₂ (le_of_eq hmeas₂)) with
          ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
        exact ⟨S', hc', hcan', le_trans hpsi' hpsi_le₂, hmeas'.trans hmeas₂, heff'.trans heff₂⟩
      · push Not at hzero
        by_cases hdup : ∃ v₁ ∈ S₁.liveVars, ∃ v₂ ∈ S₁.liveVars,
            v₁ ≠ v₂ ∧ S₁.wireImpulse v₁ = S₁.wireImpulse v₂
        · rcases hdup with ⟨v₁, hv₁, v₂, hv₂, hne, himpEq⟩
          rcases S₁.rerouteDupImpulseLive_u0AuxVars_psi_lt hcomp₁ hqhf0 hv₁ hv₂ hne himpEq with
            ⟨S₂, hc₂, hpsi₂, hmeas₂, heff₂, haux₂⟩
          have hpsi_le₂ : S₂.psiPotential S₂.u0AuxVars ≤ S₁.psiPotential S₁.u0AuxVars := by omega
          rcases ih S₂.auxLiveMeasure (hα₁ ▸ haux₂) S₂ rfl hc₂
              (hred₁.of_le hpsi_le₂ (le_of_eq hmeas₂)) with
            ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
          exact ⟨S', hc', hcan', le_trans hpsi' hpsi_le₂, hmeas'.trans hmeas₂, heff'.trans heff₂⟩
        · have hinj : ∀ v₁ ∈ S₁.liveVars, ∀ v₂ ∈ S₁.liveVars,
              S₁.wireImpulse v₁ = S₁.wireImpulse v₂ → v₁ = v₂ := by
            intro v₁ hv₁ v₂ hv₂ hEq
            by_contra hne
            exact hdup ⟨v₁, hv₁, v₂, hv₂, hne, hEq⟩
          by_cases hunit : ∃ a ∈ S₁.liveAuxVars, (S₁.wireImpulse a).support.card = 1
          · rcases hunit with ⟨a, ha_la, hcard1⟩
            rcases S₁.swapUnitSupportLiveAux_u0AuxVars_psi_lt hcomp₁ hinj ha_la hcard1 with
              ⟨S₂, hc₂, hpsi₂, hmeas₂, heff₂, haux₂⟩
            have hpsi_le₂ : S₂.psiPotential S₂.u0AuxVars ≤ S₁.psiPotential S₁.u0AuxVars := by omega
            rcases ih S₂.auxLiveMeasure (hα₁ ▸ haux₂) S₂ rfl hc₂
                (hred₁.of_le hpsi_le₂ (le_of_eq hmeas₂)) with
              ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
            exact ⟨S', hc', hcan', le_trans hpsi' hpsi_le₂, hmeas'.trans hmeas₂, heff'.trans heff₂⟩
          · push Not at hunit
            have hge2 : ∀ a ∈ S₁.liveAuxVars, 2 ≤ (S₁.wireImpulse a).support.card := by
              intro a ha_la
              have hne0 : S₁.wireImpulse a ≠ 0 := hzero a (Finset.mem_inter.mp ha_la).1
              have hpos : 0 < (S₁.wireImpulse a).support.card :=
                Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne0)
              have hne1 := hunit a ha_la
              omega
            by_cases hcoupl : ∃ a ∈ S₁.liveAuxVars, ∃ x ∈ S₁.u0UnpairedParams,
                S₁.wireImpulse a x = 1
            · rcases hcoupl with ⟨a, ha_la, x, hx_u0unp, hax1⟩
              rcases Finset.mem_inter.mp hx_u0unp with ⟨hx_unp, hx_u0⟩
              rcases Finset.mem_inter.mp ha_la with ⟨ha_live, ha_aux⟩
              have hx_par : x ∈ S₁.params := (Finset.mem_sdiff.mp hx_unp).1
              have ha_np : a ∉ S₁.params := fun hp =>
                Finset.disjoint_left.mp S₁.disj_params_aux hp ha_aux
              have hhom1 : S₁.homImpulse x a = 1 := by
                have h := hax1; rw [S₁.wireImpulse_apply] at h
                simpa [hx_par, ha_np, ha_aux] using h
              rcases S₁.swapParamAux_liveAux_u0AuxVars_psi_le hcomp₁ hx_unp ha_la hhom1 with
                ⟨hc₂, hpsi_le₂, _, hmeas₂, heff₂⟩
              let S₂ := S₁.swapParamAux x a hx_unp ha_aux hhom1
              have hu0₂ : S₂.u0Vars = S₁.u0Vars :=
                (S₁.u0Vars_swapParamAux x a hx_unp ha_aux hhom1).1
              have hbase₂ : S₂.baseVars = S₁.baseVars := by
                ext z
                simp only [S₂, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
                  Finset.mem_erase]
                by_cases hzx : z = x
                · subst hzx; simp [hx_par]
                · by_cases hza : z = a
                  · subst hza; simp [ha_aux]
                  · simp [hzx, hza]
              have hlive₂ : S₂.liveVars = S₁.liveVars := by unfold liveVars; rw [hbase₂, hu0₂]
              have hx_not_live : x ∉ S₁.liveVars := fun hl => (Finset.mem_sdiff.mp hl).2 hx_u0
              have haux₂ : S₂.auxLiveMeasure < S₁.auxLiveMeasure := by
                unfold auxLiveMeasure
                rw [hlive₂]
                have hsub_er : S₁.liveVars ∩ S₂.auxVars ⊆ (S₁.liveVars ∩ S₁.auxVars).erase a := by
                  intro z hz
                  rcases Finset.mem_inter.mp hz with ⟨hzl, hza₂⟩
                  dsimp [S₂, swapParamAux] at hza₂
                  rcases Finset.mem_insert.mp hza₂ with hzx | hza_er
                  · exact (hx_not_live (hzx ▸ hzl)).elim
                  · rcases Finset.mem_erase.mp hza_er with ⟨hne, hza⟩
                    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hzl, hza⟩⟩
                exact lt_of_le_of_lt (Finset.card_le_card hsub_er)
                  (Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨ha_live, ha_aux⟩))
              rcases ih S₂.auxLiveMeasure (hα₁ ▸ haux₂) S₂ rfl hc₂
                  (hred₁.of_le hpsi_le₂ (le_of_eq hmeas₂)) with
                ⟨S', hc', hcan', hpsi', hmeas', heff'⟩
              exact ⟨S', hc', hcan', le_trans hpsi' hpsi_le₂,
                hmeas'.trans hmeas₂, heff'.trans heff₂⟩
            · push Not at hcoupl
              have hM0 : ∀ a ∈ S₁.liveAuxVars, ∀ x ∈ S₁.u0UnpairedParams,
                  S₁.wireImpulse a x = 0 := by
                intro a ha x hx
                rcases zmod_two_eq_zero_or_one (S₁.wireImpulse a x) with h0 | h1
                · exact h0
                · exact (hcoupl a ha x hx h1).elim
              exact ⟨S₁, hcomp₁, ⟨hred₁, hzero, hinj, hge2, hM0⟩, le_rfl, rfl, rfl⟩
  exact hgo S.auxLiveMeasure S rfl hcomp hred

/-- **Master `IsFullCanonicalU0Aux` Contradiction Bridge to
`5n + 7 u₀ + 5 ≤ |C| + 12 d`**:
if no `IsFullCanonicalU0Aux` circuit `S` computing a dimension-`d` affine disperser `f` on `Z(P)`
can simultaneously satisfy `d + 1 ≤ S.effDim` and
`S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5`, then every unrestricted `FullBinaryCircuit n`
(`d + 1 ≤ n`) computing `f` satisfies
`5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d`. -/
theorem five_mul_inputs_add_seven_unused_add_five_le_of_fullCanonicalU0Aux_contradiction
    {n d : ℕ} (_hd : d + 1 ≤ n)
    (C : FullBinaryCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : ∀ x : Fin n → ZMod 2, C.eval x = f x)
    (hfalse : ∀ S : FairSemiCircuit n,
      S.ComputesOnPairs f →
      S.IsFullCanonicalU0Aux f →
      d + 1 ≤ S.effDim →
      S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5 →
      False) :
    5 * n + 7 * C.syntacticUnusedInputs.card + 5 ≤ C.numGates + 12 * d := by
  classical
  have htraj :
      ∀ (μ : ℕ) (S : FairSemiCircuit n),
        S.fullMeasure = μ →
        S.ComputesOnPairs f →
        -12 * (d : ℤ) + 5 ≤ S.psiPotential S.u0AuxVars := by
    intro μ
    induction μ using Nat.strong_induction_on with
    | h μ ih =>
      intro S hμ hcompS
      by_cases hdone : -12 * (d : ℤ) + 5 ≤ S.psiPotential S.u0AuxVars
      · exact hdone
      · have hpsi_lt : S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5 := lt_of_not_ge hdone
        by_cases heff : d + 1 ≤ S.effDim
        · by_cases hred : S.IsU0AuxReduced f
          · rcases S.exists_fullCanonicalU0Aux_of_u0AuxReduced hcompS hred with
              ⟨S', hc', hcan', hpsi', _, heff'⟩
            exact False.elim
              (hfalse S' hc' hcan' (heff'.symm ▸ heff) (lt_of_le_of_lt hpsi' hpsi_lt))
          · unfold IsU0AuxReduced at hred
            push Not at hred
            rcases hred with ⟨S', hc', hpsi', hmeas'⟩
            exact le_trans (ih S'.fullMeasure (hμ ▸ hmeas') S' rfl hc') hpsi'
        · exact S.neg_twelve_mul_dim_add_five_le_psiPotential_of_effDim_le S.u0AuxVars
            hdisp hcompS S.u0AuxVars_subset_u0Vars (by omega)
  let S₀ := ofFullBinaryCircuit C
  have hlb := htraj S₀.fullMeasure S₀ rfl (ofFullBinaryCircuit_computes C hcomp)
  have hu0₀ : S₀.u0AuxVars = ∅ := u0AuxVars_ofFullBinaryCircuit_eq_empty C
  rw [hu0₀] at hlb
  have hub := psiPotential_ofFullBinaryCircuit_le C
  have hchain : -12 * (d : ℤ) + 5 ≤
      (C.numGates : ℤ) - 5 * (n : ℤ) - 7 * (C.syntacticUnusedInputs.card : ℤ) :=
    le_trans hlb hub
  omega

/-- Any circuit `S` computing a dimension-`d` affine disperser `f` with `M_{A_live, P_{u_0}} = 0`
satisfies `S.kFree + 1 ≤ d`. -/
lemma kFree_add_one_le_dim_of_u0Unpaired_impulse_zero {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hM0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0) :
    S.kFree + 1 ≤ d := by
  classical
  have hk_eq := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hM0).2.1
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
    (fun w p hp => by have hpD : p ∉ D := fun h => hp (hD_par h); simp [M, hpD])
    hMinj
    (fun w => S.inPairZeroSet_of_zero_on_halfPairs fun p hp => by
      have hpD : p ∉ D := hD_not_half p hp; simp [M, hpD])
    (S.eval 0)
    (fun w => by
      apply S.eval_eq_of_eq_outside_u0Unpaired hM0
      intro q hq
      have hqD : q ∉ D := fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h)
      simp [M, hqD])

/-- Global budget inequalities in any `IsFullCanonicalU0Aux` counterexample `S`:
`S.gateVars.card + S.liveAuxVars.card + 7 * S.rAct + 4 * S.numPairs ≤ 12 * (S.effDim - d) + 4` and
`S.gateVars.card + S.liveAuxVars.card + 8 ≤ 8 * S.numPairs + 5 * S.rAct`. -/
lemma fullCanonicalU0Aux_global_budget_le {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (_heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    (hpsi_lt : S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5) :
    S.gateVars.card + S.liveAuxVars.card + 7 * S.rAct + 4 * S.numPairs ≤
      12 * (S.effDim - d) + 4 ∧
    S.gateVars.card + S.liveAuxVars.card + 8 ≤ 8 * S.numPairs + 5 * S.rAct := by
  have hq0 : S.qHomFree = 0 := (S.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp hcan.1).2
  have hid := S.psiPotential_add_twelve_mul_effDim S.u0AuxVars
  rw [S.eLive_u0AuxVars_eq_card_liveAuxVars, hq0] at hid
  have hk_le := S.kFree_add_one_le_dim_of_u0Unpaired_impulse_zero hdisp hcomp hcan.2.2.2.2
  have heff_decomp := S.kFree_add_rAct_add_numPairs
  omega

/-! ### Component 2: Universal `u0UnpairedParams` Decoupling (`+6 ρ`), `IsU0AuxReduced` Local Laws,
`1 ≤ numPairs`, and Unified `multiSpec_cone_dead_u0AuxVars_psi_bound` -/

/-- **Universal `u0UnpairedParams` Decoupling (`decoupleU0Unpaired_u0AuxVars_exists`)**:
for **any** `S₁ : FairSemiCircuit n` computing `f` on `Z(P₁)`, iteratively swapping coupled pairs
`(x, a) ∈ S_t.u0UnpairedParams × S_t.liveAuxVars` (`S_t.wireImpulse a x = 1`) yields a state `S₂`
with `S₂.ComputesOnPairs f`, `S₂.fullMeasure = S₁.fullMeasure`, `S₂.effDim = S₁.effDim`,
`M_{A_live(S₂), P_{u_0}(S₂)} = 0`, exact swap-count credit
`S₂.psiPotential S₂.u0AuxVars + ((S₁.u0UnpairedParams.card : ℤ) - (S₁.kFree : ℤ)) ≤
  S₁.psiPotential S₁.u0AuxVars`, and closed-form `+6 ρ` bound
`S₂.psiPotential S₂.u0AuxVars ≤ |G(S₁)| + |A_live(S₁)| - 5 |unpairedParams(S₁)| -
  7 |u0UnpairedParams(S₁)| + 6 ρ - 8 numPairs(S₁) - 4 qHomFree(S₁)`. -/
theorem decoupleU0Unpaired_u0AuxVars_exists {n : ℕ} (S₁ : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2} (hcomp₁ : S₁.ComputesOnPairs f) :
    ∃ S₂ : FairSemiCircuit n,
      S₂.ComputesOnPairs f ∧
      S₂.fullMeasure = S₁.fullMeasure ∧
      S₂.effDim = S₁.effDim ∧
      (∀ a ∈ S₂.liveAuxVars, ∀ x ∈ S₂.u0UnpairedParams, S₂.wireImpulse a x = 0) ∧
      S₂.psiPotential S₂.u0AuxVars + ((S₁.u0UnpairedParams.card : ℤ) - (S₁.kFree : ℤ)) ≤
        S₁.psiPotential S₁.u0AuxVars ∧
      S₂.psiPotential S₂.u0AuxVars ≤
        (S₁.gateVars.card : ℤ) + (S₁.liveAuxVars.card : ℤ) -
          5 * (S₁.unpairedParams.card : ℤ) -
          7 * (S₁.u0UnpairedParams.card : ℤ) +
          6 * (Module.finrank (ZMod 2)
            (Submodule.span (ZMod 2)
              (((S₁.liveAuxVars.image fun a => projOn S₁.u0UnpairedParams (S₁.wireImpulse a)) :
                Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) : ℤ) -
          8 * (S₁.numPairs : ℤ) -
          4 * (S₁.qHomFree : ℤ) := by
  classical
  have hgo :
      ∀ (α : ℕ) (T : FairSemiCircuit n),
        T.auxLiveMeasure = α →
        T.ComputesOnPairs f →
        ∃ S₂ : FairSemiCircuit n,
          S₂.ComputesOnPairs f ∧
          S₂.fullMeasure = T.fullMeasure ∧
          S₂.effDim = T.effDim ∧
          S₂.kFree = T.kFree ∧
          (∀ a ∈ S₂.liveAuxVars, ∀ x ∈ S₂.u0UnpairedParams, S₂.wireImpulse a x = 0) ∧
          S₂.psiPotential S₂.u0AuxVars +
            ((T.u0UnpairedParams.card : ℤ) - (S₂.u0UnpairedParams.card : ℤ)) ≤
            T.psiPotential T.u0AuxVars := by
    intro α
    induction α using Nat.strong_induction_on with
    | h α ih =>
      intro T hα hcT
      by_cases hcoupl : ∃ a ∈ T.liveAuxVars, ∃ x ∈ T.u0UnpairedParams, T.wireImpulse a x = 1
      · rcases hcoupl with ⟨a, ha_la, x, hx_u0unp, hax1⟩
        rcases Finset.mem_inter.mp hx_u0unp with ⟨hx_unp, hx_u0⟩
        rcases Finset.mem_inter.mp ha_la with ⟨ha_live, ha_aux⟩
        have hx_par : x ∈ T.params := (Finset.mem_sdiff.mp hx_unp).1
        have ha_np : a ∉ T.params := fun hp =>
          Finset.disjoint_left.mp T.disj_params_aux hp ha_aux
        have hhom1 : T.homImpulse x a = 1 := by
          have h := hax1; rw [T.wireImpulse_apply] at h
          simpa [hx_par, ha_np, ha_aux] using h
        rcases T.swapParamAux_liveAux_u0AuxVars_psi_le hcT hx_unp ha_la hhom1 with
          ⟨hc_n, _, hstrict_n, hmeas_n, heff_n⟩
        let Tn := T.swapParamAux x a hx_unp ha_aux hhom1
        have hpsi_step : Tn.psiPotential Tn.u0AuxVars + 1 ≤ T.psiPotential T.u0AuxVars :=
          hstrict_n hx_u0
        have hu0_n : Tn.u0Vars = T.u0Vars := (T.u0Vars_swapParamAux x a hx_unp ha_aux hhom1).1
        have hk_n : Tn.kFree = T.kFree := by
          unfold kFree rk0 rkOn
          have heq_n : Tn.eqRowSpace = T.eqRowSpace := rfl
          rw [hu0_n, heq_n]
        have hbase_n : Tn.baseVars = T.baseVars := by
          ext z
          simp only [Tn, swapParamAux, baseVars, Finset.mem_union, Finset.mem_insert,
            Finset.mem_erase]
          by_cases hzx : z = x
          · subst hzx; simp [hx_par]
          · by_cases hza : z = a
            · subst hza; simp [ha_aux]
            · simp [hzx, hza]
        have hlive_n : Tn.liveVars = T.liveVars := by unfold liveVars; rw [hbase_n, hu0_n]
        have hx_not_live : x ∉ T.liveVars := fun hl => (Finset.mem_sdiff.mp hl).2 hx_u0
        have ha_not_u0 : a ∉ T.u0Vars := (Finset.mem_sdiff.mp ha_live).2
        have haux_lt : Tn.auxLiveMeasure < T.auxLiveMeasure := by
          unfold auxLiveMeasure
          rw [hlive_n]
          have hsub_er : T.liveVars ∩ Tn.auxVars ⊆ (T.liveVars ∩ T.auxVars).erase a := by
            intro z hz
            rcases Finset.mem_inter.mp hz with ⟨hzl, hza_n⟩
            dsimp [Tn, swapParamAux] at hza_n
            rcases Finset.mem_insert.mp hza_n with hzx | hza_er
            · exact (hx_not_live (hzx ▸ hzl)).elim
            · rcases Finset.mem_erase.mp hza_er with ⟨hne, hza⟩
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_inter.mpr ⟨hzl, hza⟩⟩
          exact lt_of_le_of_lt (Finset.card_le_card hsub_er)
            (Finset.card_erase_lt_of_mem (Finset.mem_inter.mpr ⟨ha_live, ha_aux⟩))
        have hu0unp_n : Tn.u0UnpairedParams = T.u0UnpairedParams.erase x := by
          ext z
          simp only [u0UnpairedParams, unpairedParams, hu0_n, Finset.mem_inter, Finset.mem_sdiff,
            Finset.mem_erase]
          dsimp [Tn, swapParamAux]
          simp only [Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨⟨hza | ⟨hzx, hzp⟩, hznpv⟩, hzu0⟩
            · exact (ha_not_u0 (hza ▸ hzu0)).elim
            · exact ⟨hzx, ⟨hzp, hznpv⟩, hzu0⟩
          · rintro ⟨hzx, ⟨hzp, hznpv⟩, hzu0⟩
            exact ⟨⟨Or.inr ⟨hzx, hzp⟩, hznpv⟩, hzu0⟩
        have hcard_u0unp : Tn.u0UnpairedParams.card + 1 = T.u0UnpairedParams.card := by
          rw [hu0unp_n]; exact Finset.card_erase_add_one hx_u0unp
        rcases ih Tn.auxLiveMeasure (hα ▸ haux_lt) Tn rfl hc_n with
          ⟨S₂, hc₂, hm₂, he₂, hk₂, hM0₂, hpsi₂⟩
        refine ⟨S₂, hc₂, hm₂.trans hmeas_n, he₂.trans heff_n, hk₂.trans hk_n, hM0₂, by omega⟩
      · push Not at hcoupl
        have hM0 : ∀ a ∈ T.liveAuxVars, ∀ x ∈ T.u0UnpairedParams, T.wireImpulse a x = 0 := by
          intro a ha x hx
          rcases zmod_two_eq_zero_or_one (T.wireImpulse a x) with h0 | h1
          · exact h0
          · exact (hcoupl a ha x hx h1).elim
        exact ⟨T, hcT, rfl, rfl, rfl, hM0, by omega⟩
  rcases hgo S₁.auxLiveMeasure S₁ rfl hcomp₁ with
    ⟨S₂, hc₂, hm₂, he₂, hk₂, hM0₂, hpsi₂⟩
  have hk_S₂ : S₂.kFree = S₂.u0UnpairedParams.card :=
    (S₂.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hM0₂).2.1
  have hstep_exact :
      S₂.psiPotential S₂.u0AuxVars + ((S₁.u0UnpairedParams.card : ℤ) - (S₁.kFree : ℤ)) ≤
        S₁.psiPotential S₁.u0AuxVars := by
    omega
  have hrAct_le := S₁.rAct_le_active_add_finrank_u0UnpairedImpulse
  have hpart_unp := S₁.card_u0Unpaired_add_activeUnpaired
  have hpart_kr := S₁.kFree_add_rAct
  have hpsi_S₁ := S₁.psiPotential_u0AuxVars_eq
  have hq_le_np := S₁.qHomFree_le_numPairs
  refine ⟨S₂, hc₂, hm₂, he₂, hM0₂, hstep_exact, ?_⟩
  omega

lemma u0AuxReduced_no_dead_gate {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f) :
    ∀ u ∈ S.gateVars, S.output.wire ≠ some u → (S.gateChildren u).Nonempty := by
  intro u hu hout
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  rcases S.deleteUnusedGate_u0AuxVars_psi_step hcomp u hu hemp hout with ⟨hc', hp', hm'⟩
  exact hred ⟨_, hc', by omega, hm'⟩

lemma u0AuxReduced_no_const_pin {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars) :
    (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none := by
  have hnot : ∀ hconst : (S.gates g).left = none ∨ (S.gates g).right = none, False := by
    intro hconst
    rcases S.deleteConstInputGate_raw hcomp hg hconst with
      ⟨S', hc', hpar, hpv, hpart, haux, heq, hgv, hdeg0, _, hm', _⟩
    rcases S.psiPotential_u0AuxVars_exact_credit_of_same_base_sub_eqRow S'
        hpar hpv (fun p _ => by rw [hpart]) haux (le_of_eq heq) hdeg0 with
      ⟨_, hla_sub, hk_le, hq_le, hpsi_ineq⟩
    have hgates : S'.gateVars.card + 1 = S.gateVars.card := by
      rw [hgv]; exact Finset.card_erase_add_one hg
    have hla_le : S'.liveAuxVars.card ≤ S.liveAuxVars.card := Finset.card_le_card hla_sub
    exact hred ⟨S', hc', by omega, hm'⟩
  exact ⟨fun hl => hnot (Or.inl hl), fun hr => hnot (Or.inr hr)⟩

lemma u0AuxReduced_no_dup_gate_pins {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars) :
    (S.gates g).left ≠ (S.gates g).right := by
  intro hEq
  have hno_none := S.u0AuxReduced_no_const_pin hcomp hred hg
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
      · rcases S.deleteSingleInputGate_u0AuxVars_psi_step hcomp g hg none
            (Or.inl rfl) cOff
            (fun u _ => by rw [heval_g u, hs0]; dsimp [evalOpt]; ring) with
          ⟨hc', hp', hm'⟩
        exact hred ⟨_, hc', by omega, hm'⟩
      · rcases S.deleteSingleInputGate_u0AuxVars_psi_step hcomp g hg
            (S.gates g).left (Or.inr (Or.inl rfl)) cOff
            (fun u _ => by rw [heval_g u, hs1]; ring) with
          ⟨hc', hp', hm'⟩
        exact hred ⟨_, hc', by omega, hm'⟩

lemma u0AuxReduced_no_minimal_affine {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars)
    (hl_base : ∀ v ∈ (S.gates g).left, v ∈ S.params ∪ S.auxVars)
    (hr_base : ∀ v ∈ (S.gates g).right, v ∈ S.params ∪ S.auxVars) :
    anfQuad (S.gates g).op = 1 := by
  rcases zmod_two_eq_zero_or_one (anfQuad (S.gates g).op) with h0 | h1
  · rcases S.moveAffineGate_u0AuxVars_psi_step hcomp g hg h0 hl_base hr_base with
      ⟨hc', hp', hm'⟩
    exact (hred ⟨_, hc', hp', hm'⟩).elim
  · exact h1

lemma u0AuxReduced_no_minimal_samePair {n : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f)
    {g p : ℕ} (hg : g ∈ S.gateVars) (hp : p ∈ S.pairedVars) :
    ¬ ((S.gates g).left = some p ∧ (S.gates g).right = some (S.partner p)) := by
  rintro ⟨hl, hr⟩
  rcases S.moveSamePairGate_u0AuxVars_psi_step hcomp g p hg hp hl hr with ⟨hc', hp', hm'⟩
  exact hred ⟨_, hc', hp', hm'⟩

/-- Every `IsFullCanonicalU0Aux` state computing a dimension-`d` affine disperser at
`d + 1 ≤ S.effDim` has `2 ≤ S.gateVars.card`, a non-minimal output gate `wOut`, and at least one
`topo`-minimal quadratic gate `gMin ≠ wOut` reading two distinct live base wires
`vL, vR ∈ S.liveVars` that do not form a partner pair. -/
theorem fullCanonicalU0Aux_minimal_gate_exists {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f) :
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
      vL ∈ S.liveVars ∧
      vR ∈ S.liveVars ∧
      vL ≠ vR ∧
      (∀ p ∈ S.pairedVars, ¬ (vL = p ∧ vR = S.partner p)) := by
  have hred := hcan.1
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
    S.u0AuxReduced_no_dead_gate hcomp hred gMin hgMin hout_ne_gMin
  have hno_none := S.u0AuxReduced_no_const_pin hcomp hred hgMin
  cases hl : (S.gates gMin).left with
  | none => exact (hno_none.1 hl).elim
  | some vL =>
    cases hr : (S.gates gMin).right with
    | none => exact (hno_none.2 hr).elim
    | some vR =>
      have hvL_b : vL ∈ S.baseVars := hl_base vL hl
      have hvR_b : vR ∈ S.baseVars := hr_base vR hr
      have hvL_l : vL ∈ S.liveVars := by
        refine Finset.mem_sdiff.mpr ⟨hvL_b, fun hu0 => ?_⟩
        have hch0 := ((S.gateOutDeg_eq_zero_iff vL).mp (Finset.mem_filter.mp hu0).2).1
        have hm : gMin ∈ S.gateChildren vL := Finset.mem_filter.mpr ⟨hgMin, Or.inl hl⟩
        rw [hch0] at hm; exact Finset.notMem_empty _ hm
      have hvR_l : vR ∈ S.liveVars := by
        refine Finset.mem_sdiff.mpr ⟨hvR_b, fun hu0 => ?_⟩
        have hch0 := ((S.gateOutDeg_eq_zero_iff vR).mp (Finset.mem_filter.mp hu0).2).1
        have hm : gMin ∈ S.gateChildren vR := Finset.mem_filter.mpr ⟨hgMin, Or.inr hr⟩
        rw [hch0] at hm; exact Finset.notMem_empty _ hm
      have hne : vL ≠ vR := by
        intro hEq
        exact S.u0AuxReduced_no_dup_gate_pins hcomp hred hgMin (hl.trans (hEq ▸ hr.symm))
      have hquad : anfQuad (S.gates gMin).op = 1 :=
        S.u0AuxReduced_no_minimal_affine hcomp hred hgMin hl_base hr_base
      refine ⟨htwo, wOut, gMin, vL, vR, hwOut_gate, hwOut_wire, hgMin, hmin_topo,
        hgMin_ne_out, hch_non, hquad, hl, hr, hvL_l, hvR_l, hne, ?_⟩
      intro p hp ⟨h1, h2⟩
      exact S.u0AuxReduced_no_minimal_samePair hcomp hred hgMin hp ⟨h1 ▸ hl, h2 ▸ hr⟩

/-- In any `IsU0AuxReduced` circuit `S` (`d + 1 ≤ S.effDim`), no base-fed gate `g ∈ S.gateVars` can
have `unpairedParams`-independent pins (`u_L ≠ 0`, `u_R ≠ 0`, `u_L ≠ u_R`). -/
theorem u0AuxReduced_minimal_gate_not_unpaired_indep {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsU0AuxReduced f)
    {g vL vR : ℕ} (hg : g ∈ S.gateVars)
    (hl : (S.gates g).left = some vL) (hr : (S.gates g).right = some vR)
    (hvL : vL ∈ S.baseVars) (hvR : vR ∈ S.baseVars) :
    projOn S.unpairedParams (S.wireImpulse vL) = 0 ∨
    projOn S.unpairedParams (S.wireImpulse vR) = 0 ∨
    projOn S.unpairedParams (S.wireImpulse vL) = projOn S.unpairedParams (S.wireImpulse vR) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hL0, hR0, hLR⟩
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, _, hwOut_wire, hnot_min_out⟩
  have hl_base : ∀ v ∈ (S.gates g).left, v ∈ S.params ∪ S.auxVars := by
    intro v hv; rw [hl] at hv; simp only [Option.mem_def, Option.some.injEq] at hv; exact hv ▸ hvL
  have hr_base : ∀ v ∈ (S.gates g).right, v ∈ S.params ∪ S.auxVars := by
    intro v hv; rw [hr] at hv; simp only [Option.mem_def, Option.some.injEq] at hv; exact hv ▸ hvR
  have hg_ne_out : g ≠ wOut := fun h => hnot_min_out (h ▸ ⟨hl_base, hr_base⟩)
  have hout_ne_g : S.output.wire ≠ some g := by
    rw [hwOut_wire]; exact fun h => hg_ne_out (Option.some.inj h).symm
  have hch_ne : (S.gateChildren g).Nonempty :=
    S.u0AuxReduced_no_dead_gate hcomp hred g hg hout_ne_g
  have hquad : anfQuad (S.gates g).op = 1 :=
    S.u0AuxReduced_no_minimal_affine hcomp hred hg hl_base hr_base
  have hne : vL ≠ vR := fun hEq => hLR (by rw [hEq])
  rcases S.unrestrictedCreatePair_u0AuxVars_psi_step hcomp hg hch_ne hquad hl hr hvL hvR
      hne hL0 hR0 hLR with
    ⟨S₃, hc₃, _, hpsi₃, hmeas₃⟩
  exact hred ⟨S₃, hc₃, hpsi₃, hmeas₃⟩

/-- **Positivity of `numPairs` in `IsFullCanonicalU0Aux` (`fullCanonicalU0Aux_one_le_numPairs`)**:
every `IsFullCanonicalU0Aux` state `S` computing a dimension-`d` affine disperser at
`d + 1 ≤ S.effDim` has `1 ≤ S.numPairs`. -/
theorem fullCanonicalU0Aux_one_le_numPairs {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f) :
    1 ≤ S.numPairs := by
  by_contra h0
  have hnp0 : S.numPairs = 0 := by omega
  have hpv_emp : S.pairedVars = ∅ := by
    by_contra hne
    rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨p, hp⟩
    have hr : S.partner p ∈ S.pairedVars := S.partner_mem p hp
    have hne_pr : S.partner p ≠ p := S.partner_ne p hp
    have hmem_hp : (if p < S.partner p then p else S.partner p) ∈ S.halfPairs := by
      by_cases hlt : p < S.partner p
      · simp only [hlt, ↓reduceIte]
        exact Finset.mem_filter.mpr ⟨hp, hlt⟩
      · simp only [hlt, ↓reduceIte]
        refine Finset.mem_filter.mpr ⟨hr, ?_⟩
        rw [S.partner_invol p hp]; omega
    have hpos : 0 < S.numPairs := Finset.card_pos.mpr ⟨_, hmem_hp⟩
    omega
  have hunp_eq : S.unpairedParams = S.params := by
    unfold unpairedParams; rw [hpv_emp]; simp
  rcases S.fullCanonicalU0Aux_minimal_gate_exists hdisp hcomp heff hcan with
    ⟨_, _, gMin, vL, vR, _, _, hgMin, _, _, _, _, hl, hr, hvL_l, hvR_l, hne, _⟩
  have hproj_id : ∀ v ∈ S.baseVars, projOn S.unpairedParams (S.wireImpulse v) = S.wireImpulse v := by
    intro v _
    rw [hunp_eq]
    ext z
    rw [projOn_apply]
    by_cases hzp : z ∈ S.params
    · simp [hzp]
    · simp only [hzp, ↓reduceIte]
      rw [S.wireImpulse_apply]; simp [hzp]
  have hvL_b : vL ∈ S.baseVars := (Finset.mem_sdiff.mp hvL_l).1
  have hvR_b : vR ∈ S.baseVars := (Finset.mem_sdiff.mp hvR_l).1
  have hdep := S.u0AuxReduced_minimal_gate_not_unpaired_indep hdisp hcomp heff hcan.1
    hgMin hl hr hvL_b hvR_b
  rw [hproj_id vL hvL_b, hproj_id vR hvR_b] at hdep
  rcases hdep with hL0 | hR0 | hLR
  · exact hcan.2.1 vL hvL_l hL0
  · exact hcan.2.1 vR hvR_l hR0
  · exact hne (hcan.2.2.1 vL hvL_l vR hvR_l hLR)

/-- Residual `𝔽₂`-rank of live-auxiliary impulses `a ∈ (S.liveAuxVars \ S.specZeroAux U V) \ A_iso`
projected onto a candidate isolated-parameter subset `I`. -/
noncomputable def aliasRankRemOn {n : ℕ} (S : FairSemiCircuit n)
    (U V A_iso I : Finset ℕ) : ℕ :=
  Module.finrank (ZMod 2)
    (Submodule.span (ZMod 2)
      ((((((S.liveAuxVars \ S.specZeroAux U V) \ A_iso).image fun a =>
          projOn I (S.wireImpulse a)) :
          Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))))

/-- **Unified `u0AuxVars` Multi-Specialization, Overlap-Cancelled Semantic Cone, Backward-Dead
Cascade, Live-Aux Isolation, and `+6 ρ` Decoupling Engine
(`multiSpec_cone_dead_u0AuxVars_psi_bound`)**:
specializing any partner-independent `U_zero ⊆ S.pairedVars` to `0` (`+3 |U_zero|`) and any
`V_const ⊆ S.activeUnpairedParams ∪ U_zero.image S.partner` to `val_V` (`+5 |V_const|`, with
`d + |V_const| ≤ S.effDim`), rerouting all collapsed zero-impulse live auxiliaries
`A_zero := S.specZeroAux U_zero V_const`, running the 3-phase cascade
`deletePureDeadAndConstGates_exists` on `K := T.semConstGates` to obtain `(T, S', D)`, and
decoupling `S'` via `decoupleU0Unpaired_u0AuxVars_exists` yields `S''` with exact overlap-cancelled
gate, `A_zero`, gate-isolated live-auxiliary `A_iso`, isolated-parameter
`-7 |I_iso| + 6 aliasRankRemOn`, and `-4 qHomFree` credits under `psiPotential (·.u0AuxVars)`. -/
theorem multiSpec_cone_dead_u0AuxVars_psi_bound {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (hcan : S.IsFullCanonicalU0Aux f)
    (heff : d + 1 ≤ S.effDim)
    (U_zero : Finset ℕ)
    (hU_sub : U_zero ⊆ S.pairedVars)
    (hU_indep : ∀ z ∈ U_zero, S.partner z ∉ U_zero)
    (V_const : Finset ℕ)
    (hV_sub : V_const ⊆ S.activeUnpairedParams ∪ U_zero.image S.partner)
    (heff_V : d + V_const.card ≤ S.effDim)
    (val_V : ℕ → ZMod 2)
    (M₀_ext : Finset ℕ)
    (hExt_sub : M₀_ext ⊆ S.specPinGates U_zero V_const \ S.specBothNoneGates U_zero V_const)
    (hExt_min : ∀ g ∈ M₀_ext,
      (∀ u ∈ S.gateVars, (S.gates g).left ≠ some u) ∧
      (∀ u ∈ S.gateVars, (S.gates g).right ≠ some u))
    (hExt_ann : ∀ g ∈ M₀_ext,
      ∃ w ∈ U_zero ∪ V_const, ∃ γ : ZMod 2,
        let c := if w ∈ U_zero then (0 : ZMod 2) else val_V w
        ((S.gates g).left = some w ∧ ∀ b : ZMod 2, (S.gates g).op c b = γ) ∨
        ((S.gates g).right = some w ∧ ∀ a : ZMod 2, (S.gates g).op a c = γ)) :
    ∃ (T S' : FairSemiCircuit n) (D : Finset ℕ),
      let K := T.semConstGates
      let K_all := K ∪ S.specPinGates U_zero V_const ∪ K.biUnion S.gateChildren
      T.ComputesOnPairs f ∧
      T.effDim + V_const.card = S.effDim ∧
      T.gateVars = S.gateVars ∧
      T.output.wire = S.output.wire ∧
      (∃ val_T : ℕ → ZMod 2,
        (∀ u ∈ U_zero, val_T u = 0) ∧
        (∀ v ∈ V_const, val_T v = val_V v) ∧
        ∀ g ∈ S.gateVars,
          GateSpecializedFrom (S.specNoneWires U_zero V_const) val_T (S.gates g) (T.gates g)) ∧
      S.specBothNoneGates U_zero V_const ∪ M₀_ext ⊆ K ∧
      K ⊆ S.gateVars ∧
      D ⊆ S.gateVars \ K ∧
      (∀ u ∈ S.gateVars \ K, S.output.wire ≠ some u → S.gateChildren u ⊆ K ∪ D → u ∈ D) ∧
      S'.ComputesOnPairs f ∧
      S'.fullMeasure ≤ S.fullMeasure ∧
      (U_zero.Nonempty ∨ V_const.Nonempty ∨ (K_all ∪ D).Nonempty →
        S'.fullMeasure < S.fullMeasure) ∧
      ∀ (A_iso I_iso : Finset ℕ),
        A_iso ⊆ S.liveAuxVars \ S.specZeroAux U_zero V_const →
        (∀ a ∈ A_iso, S.gateChildren a ⊆ K ∪ D) →
        I_iso ⊆ (S.activeUnpairedParams ∪ U_zero.image S.partner) \ V_const →
        (∀ v ∈ I_iso, S.gateChildren v ⊆ K ∪ D) →
        S.aliasRankRemOn U_zero V_const A_iso I_iso ≤ I_iso.card ∧
        ∃ S'' : FairSemiCircuit n,
          S''.ComputesOnPairs f ∧
          S''.fullMeasure = S'.fullMeasure ∧
          S''.effDim = S'.effDim ∧
          S''.psiPotential S''.u0AuxVars +
            ((K_all ∪ D).card : ℤ) +
            ((S.specZeroAux U_zero V_const).card : ℤ) +
            (A_iso.card : ℤ) +
            (7 * (I_iso.card : ℤ) - 6 * (S.aliasRankRemOn U_zero V_const A_iso I_iso : ℤ)) +
            4 * (S'.qHomFree : ℤ) ≤
          S.psiPotential S.u0AuxVars + 3 * (U_zero.card : ℤ) + 5 * (V_const.card : ℤ) ∧
          S''.psiPotential S''.u0AuxVars +
            ((M₀_ext.card + (∑ w ∈ S.specNoneWires U_zero V_const, (S.gateChildren w).card) +
                (D \ K_all).card) : ℤ) +
            ((S.specZeroAux U_zero V_const).card : ℤ) +
            (A_iso.card : ℤ) +
            (7 * (I_iso.card : ℤ) - 6 * (S.aliasRankRemOn U_zero V_const A_iso I_iso : ℤ)) +
            4 * (S'.qHomFree : ℤ) ≤
          S.psiPotential S.u0AuxVars + 3 * (U_zero.card : ℤ) + 5 * (V_const.card : ℤ) := by
  classical
  have hred : S.IsU0AuxReduced f := hcan.1
  let Pool : Finset ℕ := S.activeUnpairedParams ∪ U_zero.image S.partner
  have hdisj_UV : Disjoint U_zero V_const := by
    rw [Finset.disjoint_left]
    intro u hu hv
    rcases Finset.mem_union.mp (hV_sub hv) with hva | hvp
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 (hU_sub hu)
    · rcases Finset.mem_image.mp hvp with ⟨z, hz, hEq⟩
      exact hU_indep z hz (hEq ▸ hu)
  have hPool_par : Pool ⊆ S.params := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxa | hxp
    · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxa).1).1
    · rcases Finset.mem_image.mp hxp with ⟨z, hz, rfl⟩
      exact S.paired_sub (S.partner_mem z (hU_sub hz))
  have hU_par : U_zero ⊆ S.params := Finset.Subset.trans hU_sub S.paired_sub
  have hV_par : V_const ⊆ S.params := Finset.Subset.trans hV_sub hPool_par
  let val₀ : ℕ → ZMod 2 := fun z => if z ∈ U_zero then 0 else val_V z
  rcases S.fixPairedZeroFinset_full_exists hcomp S.gates ∅ val₀
      (fun g _ => GateSpecializedFrom.empty val₀ (S.gates g))
      U_zero hU_sub hU_indep (Finset.disjoint_empty_right U_zero)
      (fun u hu => by simp [val₀, hu]) with
    ⟨S₁, hc₁, heff₁, hnp₁, hpar₁, haux₁, hgv₁, hpv₁, hpart₁, hu0₁, _,
      hdeg₁, hout₁, hgates₁, himp₁, hmeas_le₁, hmeas_lt₁⟩
  have hgates₁' : ∀ g ∈ S₁.gateVars, GateSpecializedFrom U_zero val₀ (S.gates g) (S₁.gates g) := by
    intro g hg; simpa [hgv₁] using hgates₁ g (hgv₁ ▸ hg)
  have hV_sub₁ : V_const ⊆ S₁.unpairedParams := by
    intro v hv
    have hv_not_U : v ∉ U_zero := Finset.disjoint_right.mp hdisj_UV hv
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [hpar₁]; exact Finset.mem_sdiff.mpr ⟨hV_par hv, hv_not_U⟩
    · rw [hpv₁]
      intro hpv
      rcases Finset.mem_sdiff.mp hpv with ⟨hvpvS, hv_not_uu⟩
      rcases Finset.mem_union.mp (hV_sub hv) with hva | hvp
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 hvpvS
      · exact hv_not_uu (Finset.mem_union_right _ hvp)
  rcases S₁.fixUnpairedConstFinset_full_exists hc₁ S.gates U_zero val₀
      hgates₁' V_const hV_sub₁ hdisj_UV.symm with
    ⟨S₂, hc₂, heff₂, hnp₂, hpar₂, haux₂, hgv₂, hpv₂, hpart₂, hu0₂, _,
      hdeg₂, hout₂, hgates₂, himp₂, hmeas_le₂, hmeas_lt₂⟩
  have hpar₂_eq : S₂.params = S.params \ (U_zero ∪ V_const) := by
    rw [hpar₂, hpar₁]
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
  let A_zero : Finset ℕ := S.specZeroAux U_zero V_const
  have hA_aux : A_zero ⊆ S.auxVars := fun a ha =>
    (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
  have hdisj_A_UV : Disjoint A_zero (U_zero ∪ V_const) := by
    rw [Finset.disjoint_left]
    intro a ha huv
    exact Finset.disjoint_right.mp S.disj_params_aux (hA_aux ha)
      (Finset.union_subset hU_par hV_par huv)
  have hA_sub₂ : A_zero ⊆ S₂.liveVars ∩ S₂.auxVars := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_la, _⟩
    rcases Finset.mem_inter.mp ha_la with ⟨ha_live, ha_aux⟩
    have ha_not_UV : a ∉ U_zero ∪ V_const := Finset.disjoint_left.mp hdisj_A_UV ha
    have ha_not_U : a ∉ U_zero := fun h => ha_not_UV (Finset.mem_union_left _ h)
    have ha_not_V : a ∉ V_const := fun h => ha_not_UV (Finset.mem_union_right _ h)
    have hdeg_a₂ : S₂.gateOutDeg a = S.gateOutDeg a :=
      (hdeg₂ a ha_not_V).trans (hdeg₁ a ha_not_U)
    have ha_aux₂ : a ∈ S₂.auxVars := by rw [haux₂, haux₁]; exact ha_aux
    refine Finset.mem_inter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux₂, ?_⟩, ha_aux₂⟩
    intro hu0_a₂
    have hd0 : S.gateOutDeg a = 0 := hdeg_a₂ ▸ (Finset.mem_filter.mp hu0_a₂).2
    exact (Finset.mem_sdiff.mp ha_live).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux,
        fun hpv => Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) ha_aux⟩, hd0⟩)
  have hA_imp0₂ : ∀ a ∈ A_zero, S₂.wireImpulse a = 0 := by
    intro a ha
    have ha_supp : (S.wireImpulse a).support ⊆ U_zero ∪ V_const := (Finset.mem_filter.mp ha).2
    have ha_aux : a ∈ S.auxVars := hA_aux ha
    have ha_b₂ : a ∈ S₂.baseVars := Finset.mem_union_right _ (by rw [haux₂, haux₁]; exact ha_aux)
    have ha_b₁ : a ∈ S₁.baseVars := Finset.mem_union_right _ (by rw [haux₁]; exact ha_aux)
    rw [himp₂ a ha_b₂, himp₁ a ha_b₁]
    ext p
    rw [projOn_apply, projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hp₂ : p ∈ S₁.params \ V_const
    · have hp_par₂ : p ∈ S.params \ (U_zero ∪ V_const) := by
        rw [← hpar₂_eq, hpar₂]; exact hp₂
      have hp_not_UV : p ∉ U_zero ∪ V_const := (Finset.mem_sdiff.mp hp_par₂).2
      have hp_not_supp : p ∉ (S.wireImpulse a).support := fun hs => hp_not_UV (ha_supp hs)
      have h0 : S.wireImpulse a p = 0 := Finsupp.notMem_support_iff.mp hp_not_supp
      have hp₁ : p ∈ S.params \ U_zero := by rw [← hpar₁]; exact (Finset.mem_sdiff.mp hp₂).1
      simp [hp₂, hp₁, h0]
    · simp [hp₂]
  let val : ℕ → ZMod 2 := fun z =>
    if z ∈ U_zero then 0 else if z ∈ V_const then val_V z else S₂.evalVar 0 z
  have hval_UV : ∀ w ∈ U_zero ∪ V_const, val₀ w = val w := by
    intro w hw
    rcases Finset.mem_union.mp hw with hwu | hwv
    · simp [val₀, val, hwu]
    · have hnotu : w ∉ U_zero := Finset.disjoint_right.mp hdisj_UV hwv
      simp [val₀, val, hnotu, hwv]
  have hgates₂' : ∀ g ∈ S₂.gateVars,
      GateSpecializedFrom (U_zero ∪ V_const) val (S.gates g) (S₂.gates g) := by
    intro g hg
    have hg₁ : g ∈ S₁.gateVars := hgv₂ ▸ hg
    exact GateSpecializedFrom.congr_val hval_UV (hgates₂ g hg₁)
  have hval_A : ∀ a ∈ A_zero, val a = S₂.evalVar 0 a := by
    intro a ha
    have ha_not_UV : a ∉ U_zero ∪ V_const := Finset.disjoint_left.mp hdisj_A_UV ha
    have hnu : a ∉ U_zero := fun h => ha_not_UV (Finset.mem_union_left _ h)
    have hnv : a ∉ V_const := fun h => ha_not_UV (Finset.mem_union_right _ h)
    simp [val, hnu, hnv]
  rcases S₂.rerouteZeroImpulseLiveFinset_exists hc₂ S.gates (U_zero ∪ V_const) val
      hgates₂' A_zero hA_sub₂ hA_imp0₂ hdisj_A_UV hval_A with
    ⟨T, hc₃, hpar₃, hpv₃, hpart₃, haux₃, _, hgv₃, heff₃, _, _,
      hA_u0₃, hu0_sub₃, _, himp₃, hgates₃, hout₃, hmeas₃⟩
  let W_none : Finset ℕ := S.specNoneWires U_zero V_const
  have hgvT : T.gateVars = S.gateVars := hgv₃.trans (hgv₂.trans hgv₁)
  have hgatesT : ∀ g ∈ S.gateVars, GateSpecializedFrom W_none val (S.gates g) (T.gates g) := by
    intro g hg; exact hgates₃ g ((hgv₂.trans hgv₁).symm ▸ hg)
  have hW_base : W_none ⊆ S.baseVars := by
    refine Finset.union_subset (Finset.union_subset ?_ ?_) ?_
    · exact Finset.Subset.trans hU_par Finset.subset_union_left
    · exact Finset.Subset.trans hV_par Finset.subset_union_left
    · exact Finset.Subset.trans hA_aux Finset.subset_union_right
  have hW_not_gate : ∀ u ∈ S.gateVars, u ∉ W_none := by
    intro u hu hw
    rcases Finset.mem_union.mp (hW_base hw) with hp | ha
    · exact Finset.disjoint_left.mp S.disj_params_gates hp hu
    · exact Finset.disjoint_left.mp S.disj_aux_gates ha hu
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gv, hwOut_eq, _⟩
  have hwOut_not_W : wOut ∉ W_none := hW_not_gate wOut hwOut_gv
  have houtT_eq : T.output.wire = S.output.wire := by
    have hnu : wOut ∉ U_zero :=
      fun h => hwOut_not_W (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hnv : wOut ∉ V_const :=
      fun h => hwOut_not_W (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hna : wOut ∉ A_zero := fun h => hwOut_not_W (Finset.mem_union_right _ h)
    have h1 : T.output.wire = some wOut :=
      (hout₃ wOut hna).mpr ((hout₂ wOut hnv).mpr ((hout₁ wOut hnu).mpr hwOut_eq))
    exact h1.trans hwOut_eq.symm
  have hchT_gate : ∀ u ∈ S.gateVars, T.gateChildren u = S.gateChildren u := fun u hu =>
    GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT (hW_not_gate u hu)
  have hno_dead_S := S.u0AuxReduced_no_dead_gate hcomp hred
  have hno_deadT : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty := by
    intro u hu hout_u
    have huS : u ∈ S.gateVars := hgvT ▸ hu
    rw [hchT_gate u huS]
    exact hno_dead_S u huS (houtT_eq ▸ hout_u)
  have hno_none_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none :=
    fun g hg => S.u0AuxReduced_no_const_pin hcomp hred hg
  have hno_dup_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ (S.gates g).right :=
    fun g hg => S.u0AuxReduced_no_dup_gate_pins hcomp hred hg
  have hl_none : ∀ g ∈ S.gateVars,
      ((T.gates g).left = none ↔ ∃ w ∈ W_none, (S.gates g).left = some w) :=
    fun g hg => GateSpecializedFrom.left_eq_none_iff (hno_none_S g hg).1 (hgatesT g hg)
  have hr_none : ∀ g ∈ S.gateVars,
      ((T.gates g).right = none ↔ ∃ w ∈ W_none, (S.gates g).right = some w) :=
    fun g hg => GateSpecializedFrom.right_eq_none_iff (hno_none_S g hg).2 (hgatesT g hg)
  have hov := overlap_cancellation_nonePin_card_eq S T hgvT hno_none_S hno_dup_S
    W_none hl_none hr_none
  let K_pin : Finset ℕ := S.specPinGates U_zero V_const
  let M₀_in : Finset ℕ := S.specBothNoneGates U_zero V_const
  have hM₀_in_eq :
      (S.gateVars.filter fun g => (T.gates g).left = none ∧ (T.gates g).right = none) = M₀_in := by
    ext g
    simp only [M₀_in, specBothNoneGates, Finset.mem_filter]
    exact ⟨fun ⟨hg, h1, h2⟩ => ⟨hg, (hl_none g hg).mp h1, (hr_none g hg).mp h2⟩,
           fun ⟨hg, h1, h2⟩ => ⟨hg, (hl_none g hg).mpr h1, (hr_none g hg).mpr h2⟩⟩
  change _ ∧ _ ∧ _ ∧ _ at hov
  rw [hM₀_in_eq] at hov
  rcases hov with ⟨hM₀_in_sub, hM₀_in_prop, _, hov_card⟩
  let M₀ : Finset ℕ := M₀_in ∪ M₀_ext
  let K : Finset ℕ := T.semConstGates
  have hK_sub_S : K ⊆ S.gateVars := fun g hg => hgvT ▸ ((T.mem_semConstGates_iff g).mp hg).1
  have hK_sub_T : K ⊆ T.gateVars := fun g hg => ((T.mem_semConstGates_iff g).mp hg).1
  have hK_val : ∀ g ∈ K, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ :=
    fun g hg => ((T.mem_semConstGates_iff g).mp hg).2
  have hKpin_sub_S : K_pin ⊆ S.gateVars := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨w, _, hgw⟩
    exact (Finset.mem_filter.mp hgw).1
  have hKpin_sub_T : K_pin ⊆ T.gateVars := hgvT.symm ▸ hKpin_sub_S
  have hKpin_none : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none := by
    intro g hg
    have hgS : g ∈ S.gateVars := hKpin_sub_S hg
    rcases Finset.mem_biUnion.mp hg with ⟨w, hwW, hgw⟩
    rcases (Finset.mem_filter.mp hgw).2 with hl | hr
    · exact Or.inl ((hl_none g hgS).mpr ⟨w, hwW, hl⟩)
    · exact Or.inr ((hr_none g hgS).mpr ⟨w, hwW, hr⟩)
  have hM₀_K : M₀ ⊆ K := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgin | hgext
    · have hgT : g ∈ T.gateVars := hKpin_sub_T (hM₀_in_sub hgin)
      exact (T.mem_semConstGates_iff g).mpr ⟨hgT, (hM₀_in_prop g hgin).2⟩
    · have hgS : g ∈ S.gateVars := hKpin_sub_S (Finset.mem_sdiff.mp (hExt_sub hgext)).1
      have hgT : g ∈ T.gateVars := hgvT.symm ▸ hgS
      rcases hExt_ann g hgext with ⟨w, hwUV, γ, hann⟩
      have hwW : w ∈ W_none := Finset.mem_union_left _ hwUV
      have hval_w : val w = if w ∈ U_zero then 0 else val_V w := (hval_UV w hwUV).symm
      refine (T.mem_semConstGates_iff g).mpr ⟨hgT, γ, fun u _ => ?_⟩
      rw [T.evalVar_gate u hgT]
      have hg_sp := hgatesT g hgS
      rcases hann with ⟨hlw, hL_ann⟩ | ⟨hrw, hR_ann⟩
      · have hln : (T.gates g).left = none := (hl_none g hgS).mpr ⟨w, hwW, hlw⟩
        rw [hln]
        change (T.gates g).op 0 (T.evalOpt u (T.gates g).right) = γ
        rw [hg_sp.2.2 0 (T.evalOpt u (T.gates g).right), hlw]
        simp only [hwW, ↓reduceIte, zero_add, hval_w]
        exact hL_ann _
      · have hrn : (T.gates g).right = none := (hr_none g hgS).mpr ⟨w, hwW, hrw⟩
        rw [hrn]
        change (T.gates g).op (T.evalOpt u (T.gates g).left) 0 = γ
        rw [hg_sp.2.2 (T.evalOpt u (T.gates g).left) 0, hrw]
        simp only [hwW, ↓reduceIte, zero_add, hval_w]
        exact hR_ann _
  have hM₀_minT : ∀ g ∈ M₀,
      (∀ u ∈ T.gateVars, (T.gates g).left ≠ some u) ∧
      (∀ u ∈ T.gateVars, (T.gates g).right ≠ some u) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hgin | hgext
    · exact (hM₀_in_prop g hgin).1
    · have hgS : g ∈ S.gateVars := hKpin_sub_S (Finset.mem_sdiff.mp (hExt_sub hgext)).1
      refine ⟨fun u huT hlu => ?_, fun u huT hru => ?_⟩
      · have huS : u ∈ S.gateVars := hgvT ▸ huT
        have hm : g ∈ T.gateChildren u := Finset.mem_filter.mpr ⟨hgvT.symm ▸ hgS, Or.inl hlu⟩
        rw [hchT_gate u huS] at hm
        rcases (Finset.mem_filter.mp hm).2 with hlS | hrS
        · exact (hExt_min g hgext).1 u huS hlS
        · rcases (hgatesT g hgS).1 with ⟨hln, _⟩ | ⟨heq, _⟩
          · rw [hln] at hlu; simp at hlu
          · exact (hExt_min g hgext).1 u huS (heq ▸ hlu)
      · have huS : u ∈ S.gateVars := hgvT ▸ huT
        have hm : g ∈ T.gateChildren u := Finset.mem_filter.mpr ⟨hgvT.symm ▸ hgS, Or.inr hru⟩
        rw [hchT_gate u huS] at hm
        rcases (Finset.mem_filter.mp hm).2 with hlS | hrS
        · rcases (hgatesT g hgS).2.1 with ⟨hrn, _⟩ | ⟨heq, _⟩
          · rw [hrn] at hru; simp at hru
          · exact (hExt_min g hgext).2 u huS (heq ▸ hru)
        · exact (hExt_min g hgext).2 u huS hrS
  have heffT_add : T.effDim + V_const.card = S.effDim := by
    rw [heff₃]; exact heff₂.trans heff₁
  have heffT_ge : d ≤ T.effDim := by omega
  have hbi_eq : K.biUnion T.gateChildren = K.biUnion S.gateChildren := by
    ext g
    simp only [Finset.mem_biUnion]
    exact ⟨fun ⟨u, huK, hgu⟩ => ⟨u, huK, (hchT_gate u (hK_sub_S huK)) ▸ hgu⟩,
           fun ⟨u, huK, hgu⟩ => ⟨u, huK, (hchT_gate u (hK_sub_S huK)).symm ▸ hgu⟩⟩
  let K_all : Finset ℕ := K ∪ K_pin ∪ K.biUnion S.gateChildren
  have hcone_card : M₀_ext.card + (∑ w ∈ W_none, (S.gateChildren w).card) ≤ K_all.card := by
    have h1 := T.semConstGates_ge_two_mul_minimal_add_nonePin hdisp hc₃ heffT_ge hno_deadT
      M₀ K_pin hM₀_K hM₀_minT hKpin_sub_T hKpin_none
    change 2 * M₀.card + (K_pin \ M₀).card ≤ (K ∪ K_pin ∪ K.biUnion T.gateChildren).card at h1
    rw [hbi_eq] at h1
    change 2 * M₀.card + (K_pin \ M₀).card ≤ K_all.card at h1
    have h2 := hov_card M₀_ext hExt_sub
    change 2 * M₀.card + (K_pin \ M₀).card =
      M₀_ext.card + ∑ w ∈ W_none, (S.gateChildren w).card at h2
    omega
  rcases T.deletePureDeadAndConstGates_exists hc₃ K K_pin hK_sub_T hK_val hKpin_sub_T hKpin_none with
    ⟨D, S', hD_subT, hc', hpar₄, hpv₄, hpart₄, haux₄, _, himp₄, _, hcard₄,
      hdead_certT, hdeg0₄, hiso₄, hmeas_le₄, hmeas_lt₄⟩
  rw [hbi_eq] at hcard₄ hmeas_lt₄
  change S'.gateVars.card + (K_all ∪ D).card = T.gateVars.card at hcard₄
  rw [hgvT] at hcard₄
  have hD_subS : D ⊆ S.gateVars \ K := hgvT ▸ hD_subT
  have hKD_card : (K_all ∪ D).card = K_all.card + (D \ K_all).card := by
    have hun : K_all ∪ (D \ K_all) = K_all ∪ D := Finset.union_sdiff_self_eq_union
    have hdj : Disjoint K_all (D \ K_all) := Finset.disjoint_sdiff
    rw [← hun, Finset.card_union_of_disjoint hdj]
  have hmeas_le_all : S'.fullMeasure ≤ S.fullMeasure :=
    le_trans hmeas_le₄ (hmeas₃ ▸ le_trans hmeas_le₂ hmeas_le₁)
  have hmeas_lt_all :
      U_zero.Nonempty ∨ V_const.Nonempty ∨ (K_all ∪ D).Nonempty →
        S'.fullMeasure < S.fullMeasure := by
    rintro (hU_ne | hV_ne | hKD_ne)
    · exact lt_of_le_of_lt (le_trans hmeas_le₄ (hmeas₃ ▸ hmeas_le₂)) (hmeas_lt₁ hU_ne)
    · exact lt_of_le_of_lt (hmeas₃ ▸ hmeas_le₄) (lt_of_lt_of_le (hmeas_lt₂ hV_ne) hmeas_le₁)
    · exact lt_of_lt_of_le (hmeas_lt₄ hKD_ne) (hmeas₃ ▸ le_trans hmeas_le₂ hmeas_le₁)
  have hval_T_ex :
      ∃ val_T : ℕ → ZMod 2,
        (∀ u ∈ U_zero, val_T u = 0) ∧
        (∀ v ∈ V_const, val_T v = val_V v) ∧
        ∀ g ∈ S.gateVars, GateSpecializedFrom W_none val_T (S.gates g) (T.gates g) := by
    refine ⟨val, fun u hu => by simp [val, hu], fun v hv => ?_, hgatesT⟩
    have hnu : v ∉ U_zero := Finset.disjoint_right.mp hdisj_UV hv
    simp [val, hnu, hv]
  have hdead_certS :
      ∀ u ∈ S.gateVars \ K, S.output.wire ≠ some u → S.gateChildren u ⊆ K ∪ D → u ∈ D := by
    intro u hu hout_u hsub_u
    exact hdead_certT u (hgvT.symm ▸ hu) (houtT_eq.symm ▸ hout_u)
      ((hchT_gate u (Finset.mem_sdiff.mp hu).1).symm ▸ hsub_u)
  refine ⟨T, S', D, hc₃, heffT_add, hgvT, houtT_eq, hval_T_ex, hM₀_K, hK_sub_S, hD_subS,
    hdead_certS, hc', hmeas_le_all, hmeas_lt_all, ?_⟩
  intro A_iso I_iso hA_iso_sub hA_iso_ch hI_sub hI_ch
  have hpar'_eq : S'.params = S.params \ (U_zero ∪ V_const) :=
    hpar₄.trans (hpar₃.trans hpar₂_eq)
  have hpv'_eq : S'.pairedVars = S.pairedVars \ (U_zero ∪ U_zero.image S.partner) :=
    hpv₄.trans (hpv₃.trans (hpv₂.trans hpv₁))
  have haux'_eq : S'.auxVars = S.auxVars :=
    haux₄.trans (haux₃.trans (haux₂.trans haux₁))
  have hhalf'_eq : S'.halfPairs = S₂.halfPairs := by
    unfold halfPairs; rw [hpv₄, hpv₃, hpart₄, hpart₃]
  have hnp'_add : S'.numPairs + U_zero.card = S.numPairs := by
    have h1 : S'.numPairs = S₂.numPairs := congrArg Finset.card hhalf'_eq
    rw [h1, hnp₂]; exact hnp₁
  have hdisj_act_img : Disjoint S.activeUnpairedParams (U_zero.image S.partner) := by
    rw [Finset.disjoint_left]
    intro x hxa hxp
    rcases Finset.mem_image.mp hxp with ⟨z, hz, rfl⟩
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxa).1).2 (S.partner_mem z (hU_sub hz))
  have himg_card : (U_zero.image S.partner).card = U_zero.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hEq => ?_
    calc
      x = S.partner (S.partner x) := (S.partner_invol x (hU_sub hx)).symm
      _ = S.partner (S.partner y) := by rw [hEq]
      _ = y := S.partner_invol y (hU_sub hy)
  have hPool_card : Pool.card = S.activeUnpairedParams.card + U_zero.card := by
    dsimp [Pool]; rw [Finset.card_union_of_disjoint hdisj_act_img, himg_card]
  have hPool_sd_card : (Pool \ V_const).card + V_const.card = Pool.card :=
    Finset.card_sdiff_add_card_eq_card hV_sub
  have hdisj_u0_Pool : Disjoint S.u0UnpairedParams Pool := by
    rw [Finset.disjoint_left]
    intro x hxu0 hxP
    rcases Finset.mem_inter.mp hxu0 with ⟨hx_unp, hx_u0⟩
    rcases Finset.mem_union.mp hxP with hxa | hxp
    · exact (Finset.mem_sdiff.mp hxa).2 hx_u0
    · rcases Finset.mem_image.mp hxp with ⟨z, hz, rfl⟩
      exact (Finset.mem_sdiff.mp hx_unp).2 (S.partner_mem z (hU_sub hz))
  have hunp'_eq : S'.unpairedParams = S.u0UnpairedParams ∪ (Pool \ V_const) := by
    ext x
    simp only [unpairedParams, hpar'_eq, hpv'_eq, Finset.mem_sdiff, Finset.mem_union, not_or]
    constructor
    · rintro ⟨⟨hxp, hxnU, hxnV⟩, hnot_pv'⟩
      by_cases hxpv : x ∈ S.pairedVars
      · right
        have hxu_img : x ∈ U_zero.image S.partner := by
          by_contra hni; exact hnot_pv' ⟨hxpv, hxnU, hni⟩
        exact ⟨Finset.mem_union_right _ hxu_img, hxnV⟩
      · by_cases hxu0 : x ∈ S.u0Vars
        · left; exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hxpv⟩, hxu0⟩
        · right
          exact ⟨Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hxp, hxpv⟩, hxu0⟩), hxnV⟩
    · rintro (hxu0 | ⟨hxP, hxnV⟩)
      · rcases Finset.mem_inter.mp hxu0 with ⟨hx_unp, _⟩
        rcases Finset.mem_sdiff.mp hx_unp with ⟨hxp, hxpv⟩
        have hxnU : x ∉ U_zero := fun h => hxpv (hU_sub h)
        have hxnV' : x ∉ V_const := fun h =>
          Finset.disjoint_left.mp hdisj_u0_Pool hxu0 (hV_sub h)
        exact ⟨⟨hxp, hxnU, hxnV'⟩, fun h => hxpv h.1⟩
      · have hxp : x ∈ S.params := hPool_par hxP
        rcases Finset.mem_union.mp hxP with hxa | hxp_img
        · have hx_unp : x ∈ S.unpairedParams := (Finset.mem_sdiff.mp hxa).1
          have hxpv : x ∉ S.pairedVars := (Finset.mem_sdiff.mp hx_unp).2
          exact ⟨⟨hxp, fun h => hxpv (hU_sub h), hxnV⟩, fun h => hxpv h.1⟩
        · rcases Finset.mem_image.mp hxp_img with ⟨z, hz, rfl⟩
          exact ⟨⟨hxp, hU_indep z hz, hxnV⟩, fun h => h.2.2 hxp_img⟩
  have hdisj_u0_PV : Disjoint S.u0UnpairedParams (Pool \ V_const) :=
    Disjoint.mono_right Finset.sdiff_subset hdisj_u0_Pool
  have hunp'_card : S'.unpairedParams.card = S.u0UnpairedParams.card + (Pool \ V_const).card := by
    rw [hunp'_eq, Finset.card_union_of_disjoint hdisj_u0_PV]
  have hu0_sub_S' : S.u0Vars \ V_const ⊆ S'.u0Vars := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hzu0, hznV⟩
    have hzu0_T : z ∈ T.u0Vars := hu0_sub₃ (hu0₂ (Finset.mem_sdiff.mpr ⟨hu0₁ hzu0, hznV⟩))
    rcases Finset.mem_filter.mp hzu0_T with ⟨hz_bpT, hzd0_T⟩
    rcases Finset.mem_sdiff.mp hz_bpT with ⟨hz_bT, hz_npvT⟩
    have hz_b' : z ∈ S'.baseVars := by
      unfold baseVars at hz_bT ⊢; rw [hpar₄, haux₄]; exact hz_bT
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz_b', by rw [hpv₄]; exact hz_npvT⟩, ?_⟩
    exact hdeg0₄ z hz_bT hzd0_T
  have hu0Unp_old_sub : S.u0UnpairedParams ⊆ S'.u0UnpairedParams := by
    intro x hx
    have hxnV : x ∉ V_const := fun h =>
      Finset.disjoint_left.mp hdisj_u0_Pool hx (hV_sub h)
    have hxu0' : x ∈ S'.u0Vars :=
      hu0_sub_S' (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2, hxnV⟩)
    exact Finset.mem_inter.mpr ⟨hunp'_eq ▸ Finset.mem_union_left _ hx, hxu0'⟩
  let I_all : Finset ℕ := S'.u0UnpairedParams \ S.u0UnpairedParams
  have hu0Unp'_card : S'.u0UnpairedParams.card = S.u0UnpairedParams.card + I_all.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hu0Unp_old_sub
    dsimp [I_all]; omega
  have hI_iso_sub_all : I_iso ⊆ I_all := by
    intro v hv
    have hvPV : v ∈ Pool \ V_const := hI_sub hv
    have hv_unp' : v ∈ S'.unpairedParams := hunp'_eq ▸ Finset.mem_union_right _ hvPV
    have hv_not_old : v ∉ S.u0UnpairedParams := fun ho =>
      Finset.disjoint_left.mp hdisj_u0_Pool ho (Finset.mem_sdiff.mp hvPV).1
    have hv_not_W : v ∉ W_none := by
      intro hwW
      rcases Finset.mem_union.mp hwW with hwUV | hwA
      · rcases Finset.mem_union.mp hwUV with hwU | hwV
        · rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hvPV).1 with hva | hvp
          · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 (hU_sub hwU)
          · rcases Finset.mem_image.mp hvp with ⟨z, hz, hEq⟩
            exact hU_indep z hz (hEq ▸ hwU)
        · exact (Finset.mem_sdiff.mp hvPV).2 hwV
      · exact Finset.disjoint_left.mp S.disj_params_aux
          (hPool_par (Finset.mem_sdiff.mp hvPV).1) (hA_aux hwA)
    have hv_bT : v ∈ T.baseVars := by
      have hv_p' : v ∈ S'.params := (Finset.mem_sdiff.mp hv_unp').1
      rw [hpar₄] at hv_p'
      exact Finset.mem_union_left _ hv_p'
    have hout_ne_v : T.output.wire ≠ some v := by
      rw [houtT_eq, hwOut_eq]
      intro hEq
      exact Finset.disjoint_left.mp S.disj_params_gates
        (hPool_par (Finset.mem_sdiff.mp hvPV).1) ((Option.some.inj hEq).symm ▸ hwOut_gv)
    have hch_vT : T.gateChildren v ⊆ K ∪ D := by
      rw [GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT hv_not_W]
      exact hI_ch v hv
    have hd0' : S'.gateOutDeg v = 0 := hiso₄ v hv_bT hout_ne_v hch_vT
    have hv_u0' : v ∈ S'.u0Vars :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hv_unp').1,
            (Finset.mem_sdiff.mp hv_unp').2⟩,
          hd0'⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hv_unp', hv_u0'⟩, hv_not_old⟩
  -- Live-aux subset `S'.liveAuxVars ⊆ (S.liveAuxVars \ A_zero) \ A_iso`:
  let L' : Finset ℕ := S'.liveAuxVars
  let L_rem : Finset ℕ := (S.liveAuxVars \ A_zero) \ A_iso
  have hL'_sub : L' ⊆ L_rem := by
    intro a ha
    rcases Finset.mem_inter.mp ha with ⟨ha_l', ha_a'⟩
    have ha_aS : a ∈ S.auxVars := haux'_eq ▸ ha_a'
    have ha_nu0' : a ∉ S'.u0Vars := (Finset.mem_sdiff.mp ha_l').2
    have ha_nu0T : a ∉ T.u0Vars := fun huT => by
      rcases Finset.mem_filter.mp huT with ⟨ha_bpT, had0T⟩
      rcases Finset.mem_sdiff.mp ha_bpT with ⟨ha_bT, ha_npvT⟩
      have ha_b' : a ∈ S'.baseVars := by
        unfold baseVars at ha_bT ⊢; rw [hpar₄, haux₄]; exact ha_bT
      exact ha_nu0' (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ha_b', by rw [hpv₄]; exact ha_npvT⟩, hdeg0₄ a ha_bT had0T⟩)
    have ha_not_A : a ∉ A_zero := fun hA => ha_nu0T (hA_u0₃ hA)
    have ha_not_V : a ∉ V_const := fun hV =>
      Finset.disjoint_left.mp S.disj_params_aux (hV_par hV) ha_aS
    have ha_nu0S : a ∉ S.u0Vars := fun huS =>
      ha_nu0T (hu0_sub₃ (hu0₂ (Finset.mem_sdiff.mpr ⟨hu0₁ huS, ha_not_V⟩)))
    have ha_laS : a ∈ S.liveAuxVars :=
      Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aS, ha_nu0S⟩, ha_aS⟩
    have ha_not_Aiso : a ∉ A_iso := by
      intro hAiso
      have ha_not_W : a ∉ W_none := by
        intro hwW
        rcases Finset.mem_union.mp hwW with hwUV | hwA
        · exact Finset.disjoint_right.mp S.disj_params_aux ha_aS
            (Finset.union_subset hU_par hV_par hwUV)
        · exact ha_not_A hwA
      have ha_bT : a ∈ T.baseVars :=
        Finset.mem_union_right _ (by rw [haux₃, haux₂, haux₁]; exact ha_aS)
      have hout_ne_a : T.output.wire ≠ some a := by
        rw [houtT_eq, hwOut_eq]
        intro hEq
        exact Finset.disjoint_left.mp S.disj_aux_gates ha_aS ((Option.some.inj hEq).symm ▸ hwOut_gv)
      have hch_aT : T.gateChildren a ⊆ K ∪ D := by
        rw [GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT ha_not_W]
        exact hA_iso_ch a hAiso
      have hd0' : S'.gateOutDeg a = 0 := hiso₄ a ha_bT hout_ne_a hch_aT
      have ha_npv' : a ∉ S'.pairedVars := fun hpv' =>
        Finset.disjoint_left.mp S'.disj_params_aux (S'.paired_sub hpv') ha_a'
      exact ha_nu0' (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_a', ha_npv'⟩, hd0'⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha_laS, ha_not_A⟩, ha_not_Aiso⟩
  have hA_zero_sub_la : A_zero ⊆ S.liveAuxVars := fun a ha => (Finset.mem_filter.mp ha).1
  have hla'_card_le : L'.card + A_zero.card + A_iso.card ≤ S.liveAuxVars.card := by
    have h1 : L'.card ≤ L_rem.card := Finset.card_le_card hL'_sub
    have h2 : L_rem.card + A_iso.card = (S.liveAuxVars \ A_zero).card :=
      Finset.card_sdiff_add_card_eq_card hA_iso_sub
    have h3 : (S.liveAuxVars \ A_zero).card + A_zero.card = S.liveAuxVars.card :=
      Finset.card_sdiff_add_card_eq_card hA_zero_sub_la
    omega
  have hproj_a_eq : ∀ a ∈ L',
      projOn S'.u0UnpairedParams (S'.wireImpulse a) = projOn I_all (S.wireImpulse a) := by
    intro a ha
    have ha_laS : a ∈ S.liveAuxVars := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hL'_sub ha)).1).1
    have ha_aS : a ∈ S.auxVars := (Finset.mem_inter.mp ha_laS).2
    have ha_bT : a ∈ T.baseVars :=
      Finset.mem_union_right _ (by rw [haux₃, haux₂, haux₁]; exact ha_aS)
    have ha_b₂ : a ∈ S₂.baseVars :=
      Finset.mem_union_right _ (by rw [haux₂, haux₁]; exact ha_aS)
    have ha_b₁ : a ∈ S₁.baseVars :=
      Finset.mem_union_right _ (by rw [haux₁]; exact ha_aS)
    have himp_a' : S'.wireImpulse a =
        projOn (S₁.params \ V_const) (projOn (S.params \ U_zero) (S.wireImpulse a)) := by
      rw [himp₄ a ha_bT, himp₃ a ha_b₂, himp₂ a ha_b₂, himp₁ a ha_b₁]
    ext z
    rw [projOn_apply, projOn_apply]
    by_cases hzu' : z ∈ S'.u0UnpairedParams
    · by_cases hz_old : z ∈ S.u0UnpairedParams
      · have hz_not_I : z ∉ I_all := fun h => (Finset.mem_sdiff.mp h).2 hz_old
        simp only [hzu', hz_not_I, ↓reduceIte, himp_a', projOn_apply]
        rw [hcan.2.2.2.2 a ha_laS z hz_old]
        simp
      · have hz_I : z ∈ I_all := Finset.mem_sdiff.mpr ⟨hzu', hz_old⟩
        have hz_par' : z ∈ S'.params := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hzu').1).1
        have hz_p₂ : z ∈ S₁.params \ V_const := by
          rw [← hpar₂, ← hpar₃, ← hpar₄]; exact hz_par'
        have hz_p₁ : z ∈ S.params \ U_zero := by
          rw [← hpar₁]; exact (Finset.mem_sdiff.mp hz_p₂).1
        simp [hzu', hz_I, himp_a', projOn_apply, hz_p₂, hz_p₁]
    · have hz_not_I : z ∉ I_all := fun h => hzu' (Finset.mem_sdiff.mp h).1
      simp [hzu', hz_not_I]
  let img' : Finset (ℕ →₀ ZMod 2) := L'.image fun a => projOn I_all (S.wireImpulse a)
  let img_rem : Finset (ℕ →₀ ZMod 2) := L_rem.image fun a => projOn I_iso (S.wireImpulse a)
  let W' : Submodule (ZMod 2) (ℕ →₀ ZMod 2) := Submodule.span (ZMod 2) (img' : Set (ℕ →₀ ZMod 2))
  let W_rem : Submodule (ZMod 2) (ℕ →₀ ZMod 2) :=
    Submodule.span (ZMod 2) (img_rem : Set (ℕ →₀ ZMod 2))
  have _ : Module.Finite (ZMod 2) W' := Module.Finite.span_of_finite (ZMod 2) img'.finite_toSet
  have _ : Module.Finite (ZMod 2) W_rem :=
    Module.Finite.span_of_finite (ZMod 2) img_rem.finite_toSet
  have himg_eq :
      (L'.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) = img' :=
    Finset.image_congr hproj_a_eq
  have hWrem_range : W_rem ≤ LinearMap.range (projOn I_iso) := by
    dsimp [W_rem]; rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, _, rfl⟩
    exact ⟨S.wireImpulse a, rfl⟩
  have hfd_iso := finiteDimensional_range_projOn I_iso
  have _ : Module.Finite (ZMod 2) (LinearMap.range (projOn I_iso)) := hfd_iso.1
  have halias_le_card : S.aliasRankRemOn U_zero V_const A_iso I_iso ≤ I_iso.card := by
    change Module.finrank (ZMod 2) W_rem ≤ I_iso.card
    exact le_trans (Submodule.finrank_mono hWrem_range) hfd_iso.2
  have hmap_le_Wrem : W'.map (projOn I_iso) ≤ W_rem := by
    dsimp [W']; rw [Submodule.map_span, Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, haL', rfl⟩
    have hcomp_eq : projOn I_iso (projOn I_all (S.wireImpulse a)) =
        projOn I_iso (S.wireImpulse a) := by
      ext z; rw [projOn_apply, projOn_apply, projOn_apply]
      by_cases hz : z ∈ I_iso
      · simp [hz, hI_iso_sub_all hz]
      · simp [hz]
    rw [hcomp_eq]
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (hL'_sub haL')))
  have hW'_range : W' ≤ LinearMap.range (projOn I_all) := by
    dsimp [W']; rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, _, rfl⟩
    exact ⟨S.wireImpulse a, rfl⟩
  have hker_le_sd : W' ⊓ LinearMap.ker (projOn I_iso) ≤ LinearMap.range (projOn (I_all \ I_iso)) := by
    rintro v ⟨hvW', hvKer⟩
    rcases hW'_range hvW' with ⟨w, rfl⟩
    refine ⟨projOn I_all w, ?_⟩
    ext z; rw [projOn_apply, projOn_apply]
    by_cases hz_all : z ∈ I_all
    · by_cases hz_iso : z ∈ I_iso
      · have h0 := (mem_ker_projOn_iff I_iso (projOn I_all w)).mp hvKer z hz_iso
        have hnot : z ∉ I_all \ I_iso := fun h => (Finset.mem_sdiff.mp h).2 hz_iso
        rw [projOn_apply] at h0; simp only [hz_all, ↓reduceIte] at h0
        simp [hnot, h0]
      · have hin : z ∈ I_all \ I_iso := Finset.mem_sdiff.mpr ⟨hz_all, hz_iso⟩
        simp [hin, hz_all]
    · have hnot : z ∉ I_all \ I_iso := fun h => hz_all (Finset.mem_sdiff.mp h).1
      simp [hnot, hz_all]
  have hfd_sd := finiteDimensional_range_projOn (I_all \ I_iso)
  have _ : Module.Finite (ZMod 2) (LinearMap.range (projOn (I_all \ I_iso))) := hfd_sd.1
  have hrn_W' := finrank_map_add_finrank_inf_ker W' (projOn I_iso)
  have hmap_rk_le : Module.finrank (ZMod 2) (W'.map (projOn I_iso)) ≤
      S.aliasRankRemOn U_zero V_const A_iso I_iso := Submodule.finrank_mono hmap_le_Wrem
  have hker_rk_le : Module.finrank (ZMod 2) ↥(W' ⊓ LinearMap.ker (projOn I_iso)) ≤
      (I_all \ I_iso).card :=
    le_trans (Submodule.finrank_mono hker_le_sd) hfd_sd.2
  have hI_sd_card : (I_all \ I_iso).card + I_iso.card = I_all.card :=
    Finset.card_sdiff_add_card_eq_card hI_iso_sub_all
  rcases S'.decoupleU0Unpaired_u0AuxVars_exists hc' with
    ⟨S'', hc'', hm'', he'', _, _, hpsi''_bound⟩
  change S''.psiPotential S''.u0AuxVars ≤
    (S'.gateVars.card : ℤ) + (L'.card : ℤ) -
      5 * (S'.unpairedParams.card : ℤ) -
      7 * (S'.u0UnpairedParams.card : ℤ) +
      6 * (Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2)
          (((L'.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) : ℤ) -
      8 * (S'.numPairs : ℤ) -
      4 * (S'.qHomFree : ℤ) at hpsi''_bound
  rw [himg_eq] at hpsi''_bound
  have hW'_rk_eq :
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (img' : Set (ℕ →₀ ZMod 2))) =
        Module.finrank (ZMod 2) W' := rfl
  rw [hW'_rk_eq] at hpsi''_bound
  have hkr_S := S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2.2.2.2
  have hq0_S : S.qHomFree = 0 := (S.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp hred).2
  have hpsi_S := S.psiPotential_u0AuxVars_eq
  rw [hq0_S] at hpsi_S
  refine ⟨halias_le_card, S'', hc'', hm'', he'', ?_, ?_⟩
  · change S''.psiPotential S''.u0AuxVars +
      ((K_all ∪ D).card : ℤ) +
      (A_zero.card : ℤ) +
      (A_iso.card : ℤ) +
      (7 * (I_iso.card : ℤ) - 6 * (S.aliasRankRemOn U_zero V_const A_iso I_iso : ℤ)) +
      4 * (S'.qHomFree : ℤ) ≤
      S.psiPotential S.u0AuxVars + 3 * (U_zero.card : ℤ) + 5 * (V_const.card : ℤ)
    omega
  · change S''.psiPotential S''.u0AuxVars +
      ((M₀_ext.card + (∑ w ∈ W_none, (S.gateChildren w).card) + (D \ K_all).card) : ℤ) +
      (A_zero.card : ℤ) +
      (A_iso.card : ℤ) +
      (7 * (I_iso.card : ℤ) - 6 * (S.aliasRankRemOn U_zero V_const A_iso I_iso : ℤ)) +
      4 * (S'.qHomFree : ℤ) ≤
      S.psiPotential S.u0AuxVars + 3 * (U_zero.card : ℤ) + 5 * (V_const.card : ℤ)
    omega

/-! ### Component 3: DAG Pin-Sum Bound, Single-Move `IsFullCanonicalU0Aux` Obstruction Laws,
and `fixPairedComplement` (`Acomp`) Cone-Dead-Decoupling Engine -/

/-- Three-way disjoint partition of `S.liveVars` into `S.pairedVars`, `S.activeUnpairedParams`, and
`S.liveAuxVars`. -/
lemma liveVars_eq_paired_union_activeUnpaired_union_liveAux {n : ℕ} (S : FairSemiCircuit n) :
    S.liveVars = S.pairedVars ∪ S.activeUnpairedParams ∪ S.liveAuxVars ∧
    Disjoint S.pairedVars S.activeUnpairedParams ∧
    Disjoint (S.pairedVars ∪ S.activeUnpairedParams) S.liveAuxVars := by
  refine ⟨?_, ?_, ?_⟩
  · ext z
    simp only [liveVars, baseVars, activeUnpairedParams, unpairedParams, liveAuxVars,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hzp | hza, hznu0⟩
      · by_cases hpv : z ∈ S.pairedVars
        · exact Or.inl (Or.inl hpv)
        · exact Or.inl (Or.inr ⟨⟨hzp, hpv⟩, hznu0⟩)
      · exact Or.inr ⟨⟨Or.inr hza, hznu0⟩, hza⟩
    · rintro ((hpv | ⟨⟨hzp, _⟩, hznu0⟩) | ⟨⟨_, hznu0⟩, hza⟩)
      · refine ⟨Or.inl (S.paired_sub hpv), fun hzu0 => ?_⟩
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hzu0).1).2 hpv
      · exact ⟨Or.inl hzp, hznu0⟩
      · exact ⟨Or.inr hza, hznu0⟩
  · rw [Finset.disjoint_left]
    intro z hpv hact
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hact).1).2 hpv
  · rw [Finset.disjoint_left]
    intro z hpa hla
    have hza : z ∈ S.auxVars := (Finset.mem_inter.mp hla).2
    rcases Finset.mem_union.mp hpa with hpv | hact
    · exact Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) hza
    · exact Finset.disjoint_left.mp S.disj_params_aux
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hact).1).1 hza

/-- Global DAG pin-counting bound in any `IsU0AuxReduced` state `S` (`d + 1 ≤ S.effDim`):
`(∑ v ∈ S.liveVars, (S.gateChildren v).card) ≤ S.gateVars.card + 1`. -/
lemma u0AuxReduced_sum_liveVars_gateChildren_le {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hred : S.IsU0AuxReduced f) :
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
        rw [hch0] at hm; exact Finset.notMem_empty _ hm
      · exact Finset.mem_union_right _ hwg
    have hcard_g : ∀ g ∈ S.gateVars,
        (W.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w).card = 2 := by
      intro g hg
      have hno_none := S.u0AuxReduced_no_const_pin hcomp hred hg
      have hne_lr := S.u0AuxReduced_no_dup_gate_pins hcomp hred hg
      rcases Option.ne_none_iff_exists'.mp hno_none.1 with ⟨wL, hl⟩
      rcases Option.ne_none_iff_exists'.mp hno_none.2 with ⟨wR, hr⟩
      have hwL_ne_wR : wL ≠ wR := fun h => hne_lr (hl.trans (h ▸ hr.symm))
      have hfilt :
          (W.filter fun w => (S.gates g).left = some w ∨ (S.gates g).right = some w) =
            ({wL, wR} : Finset ℕ) := by
        ext w
        simp only [Finset.mem_filter, hl, hr, Option.some.injEq, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨by rintro ⟨_, rfl | rfl⟩; exacts [Or.inl rfl, Or.inr rfl],
               by rintro (rfl | rfl); exacts [⟨hpin_in_W g hg w (Or.inl hl), Or.inl rfl⟩,
                                              ⟨hpin_in_W g hg w (Or.inr hr), Or.inr rfl⟩]⟩
      rw [hfilt, Finset.card_pair hwL_ne_wR]
    calc
      (∑ w ∈ W, (S.gateChildren w).card)
          = ∑ w ∈ W, ∑ g ∈ S.gateVars,
              if (S.gates g).left = some w ∨ (S.gates g).right = some w then 1 else 0 := by
            refine Finset.sum_congr rfl fun w _ => ?_
            unfold gateChildren; rw [Finset.card_filter]
      _ = ∑ g ∈ S.gateVars, ∑ w ∈ W,
            if (S.gates g).left = some w ∨ (S.gates g).right = some w then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ g ∈ S.gateVars, 2 := by
            refine Finset.sum_congr rfl fun g hg => ?_
            rw [← Finset.card_filter]; exact hcard_g g hg
      _ = 2 * S.gateVars.card := by simp [Nat.mul_comm]
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gv, hwOut_wire, _⟩
  have hno_dead := S.u0AuxReduced_no_dead_gate hcomp hred
  have hgate_ge : S.gateVars.card - 1 ≤ ∑ u ∈ S.gateVars, (S.gateChildren u).card := by
    have her_sub : S.gateVars.erase wOut ⊆ S.gateVars := Finset.erase_subset wOut S.gateVars
    have h1 : (S.gateVars.erase wOut).card + 1 = S.gateVars.card :=
      Finset.card_erase_add_one hwOut_gv
    have h2 : (S.gateVars.erase wOut).card ≤ ∑ u ∈ S.gateVars.erase wOut, (S.gateChildren u).card := by
      calc
        (S.gateVars.erase wOut).card = ∑ _u ∈ S.gateVars.erase wOut, 1 := by simp
        _ ≤ ∑ u ∈ S.gateVars.erase wOut, (S.gateChildren u).card := by
            refine Finset.sum_le_sum fun u hu => ?_
            have hne : u ≠ wOut := (Finset.mem_erase.mp hu).1
            have hout_ne : S.output.wire ≠ some u := by
              rw [hwOut_wire]; exact fun h => hne (Option.some.inj h).symm
            exact Finset.card_pos.mpr (hno_dead u (Finset.mem_erase.mp hu).2 hout_ne)
    have h3 : (∑ u ∈ S.gateVars.erase wOut, (S.gateChildren u).card) ≤
        ∑ u ∈ S.gateVars, (S.gateChildren u).card :=
      Finset.sum_le_sum_of_subset her_sub
    omega
  have hsplit : (∑ w ∈ W, (S.gateChildren w).card) =
      (∑ v ∈ S.liveVars, (S.gateChildren v).card) + ∑ u ∈ S.gateVars, (S.gateChildren u).card :=
    Finset.sum_union hdisj_lg
  omega

/-- In any `IsFullCanonicalU0Aux` state `S` (`d + 1 ≤ S.effDim`), single-variable specialization
`U_zero ∪ V_const` of size `1` has `S.specZeroAux U_zero V_const = ∅`. -/
lemma fullCanonicalU0Aux_specZeroAux_eq_empty_of_card_le_one {n : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hcan : S.IsFullCanonicalU0Aux f) {U V : Finset ℕ}
    (hcard : (U ∪ V).card ≤ 1) :
    S.specZeroAux U V = ∅ := by
  ext a
  simp only [specZeroAux, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro ha_la hsupp
  have hge2 := hcan.2.2.2.1 a ha_la
  have hle1 : (S.wireImpulse a).support.card ≤ 1 := le_trans (Finset.card_le_card hsupp) hcard
  omega

/-- **Paired-Variable Degree `≤ 2` Law (`fullCanonicalU0Aux_pairedVar_deg_le_two`)**:
in any `IsFullCanonicalU0Aux` state `S` (`d + 1 ≤ S.effDim`), every `p ∈ S.pairedVars` satisfies
`(S.gateChildren p).card ≤ 2`. -/
lemma fullCanonicalU0Aux_pairedVar_deg_le_two {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    (S.gateChildren p).card ≤ 2 := by
  classical
  by_contra hgt
  rcases S.multiSpec_cone_dead_u0AuxVars_psi_bound hdisp hcomp hcan heff
      {p} (Finset.singleton_subset_iff.mpr hp)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; rw [hz]
        simp [S.partner_ne p hp])
      ∅ (Finset.empty_subset _) (by simp; omega) (fun _ => 0)
      ∅ (Finset.empty_subset _) (by intro _ h; simp at h) (by intro _ h; simp at h) with
    ⟨_, S', _, _, _, _, _, _, _, _, _, _, _, _, hlt, hbound⟩
  rcases hbound ∅ ∅ (Finset.empty_subset _) (by intro _ h; simp at h)
      (Finset.empty_subset _) (by intro _ h; simp at h) with
    ⟨hrk0, S'', hc'', hm'', _, _, hpsi''⟩
  have hA0 : S.specZeroAux {p} ∅ = ∅ :=
    S.fullCanonicalU0Aux_specZeroAux_eq_empty_of_card_le_one hcan (by simp)
  have hW : S.specNoneWires {p} ∅ = {p} := by unfold specNoneWires; simp [hA0]
  rw [hW, Finset.sum_singleton] at hpsi''
  simp only [Finset.card_singleton, Finset.card_empty] at hrk0 hpsi''
  have hm_lt : S''.fullMeasure < S.fullMeasure :=
    hm'' ▸ hlt (Or.inl (Finset.singleton_nonempty p))
  exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩

/-- **Degree-`0` Paired-Variable Partner & Auxiliary-Coupling Law
(`fullCanonicalU0Aux_pairedVar_deg_zero_partner_le_one`)**:
in any `IsFullCanonicalU0Aux` state `S` (`d + 1 ≤ S.effDim`), if `p ∈ S.pairedVars` has
`S.gateOutDeg p = 0`, then `(S.gateChildren (S.partner p)).card ≤ 1` and there exists
`a ∈ S.liveAuxVars` with `S.wireImpulse a p = 1`. -/
lemma fullCanonicalU0Aux_pairedVar_deg_zero_partner_le_one {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {p : ℕ} (hp : p ∈ S.pairedVars) (hdeg0 : S.gateOutDeg p = 0) :
    (S.gateChildren (S.partner p)).card ≤ 1 ∧
    ∃ a ∈ S.liveAuxVars, S.wireImpulse a p = 1 := by
  classical
  let r := S.partner p
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hp_ch0 : S.gateChildren p = ∅ := ((S.gateOutDeg_eq_zero_iff p).mp hdeg0).1
  rcases S.multiSpec_cone_dead_u0AuxVars_psi_bound hdisp hcomp hcan heff
      {r} (Finset.singleton_subset_iff.mpr hr_pv)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; rw [hz]
        simp [(S.partner_ne r hr_pv)])
      ∅ (Finset.empty_subset _) (by simp; omega) (fun _ => 0)
      ∅ (Finset.empty_subset _) (by intro _ h; simp at h) (by intro _ h; simp at h) with
    ⟨T, S', D, _, _, _, _, _, _, _, _, _, _, _, hlt, hbound⟩
  have hp_sub : ({p} : Finset ℕ) ⊆ (S.activeUnpairedParams ∪ ({r} : Finset ℕ).image S.partner) \ ∅ := by
    rw [Finset.singleton_subset_iff]
    simp only [Finset.sdiff_empty, Finset.image_singleton, Finset.mem_union, Finset.mem_singleton]
    exact Or.inr (S.partner_invol p hp).symm
  rcases hbound ∅ {p} (Finset.empty_subset _) (by intro _ h; simp at h) hp_sub
      (fun v hv => by
        rw [Finset.mem_singleton.mp hv, hp_ch0]; exact Finset.empty_subset _) with
    ⟨hrk_le1, S'', hc'', hm'', _, _, hpsi''⟩
  have hA0 : S.specZeroAux {r} ∅ = ∅ :=
    S.fullCanonicalU0Aux_specZeroAux_eq_empty_of_card_le_one hcan (by simp)
  have hW : S.specNoneWires {r} ∅ = {r} := by unfold specNoneWires; simp [hA0]
  rw [hW, Finset.sum_singleton] at hpsi''
  simp only [Finset.card_singleton, Finset.card_empty] at hrk_le1 hpsi''
  have hm_lt : S''.fullMeasure < S.fullMeasure :=
    hm'' ▸ hlt (Or.inl (Finset.singleton_nonempty r))
  have hpsi_gt : S.psiPotential S.u0AuxVars < S''.psiPotential S''.u0AuxVars := by
    by_contra hle
    exact hcan.1 ⟨S'', hc'', not_lt.mp hle, hm_lt⟩
  have hrk_eq1 : S.aliasRankRemOn {r} ∅ ∅ {p} = 1 := by omega
  have hdeg_r_le1 : (S.gateChildren r).card ≤ 1 := by omega
  refine ⟨hdeg_r_le1, ?_⟩
  by_contra hno_a
  push Not at hno_a
  let img_rem := (((S.liveAuxVars \ S.specZeroAux {r} ∅) \ ∅).image fun a =>
    projOn ({p} : Finset ℕ) (S.wireImpulse a))
  have hspan_bot : Submodule.span (ZMod 2) (img_rem : Set (ℕ →₀ ZMod 2)) = ⊥ := by
    rw [eq_bot_iff, Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, ha_m, rfl⟩
    have ha_la : a ∈ S.liveAuxVars := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ha_m).1).1
    change projOn ({p} : Finset ℕ) (S.wireImpulse a) = 0
    ext z
    rw [projOn_apply, Finsupp.coe_zero, Pi.zero_apply]
    by_cases hzp : z = p
    · subst hzp
      rcases zmod_two_eq_zero_or_one (S.wireImpulse a z) with h0 | h1
      · simp [h0]
      · exact (hno_a a ha_la h1).elim
    · simp [hzp]
  have hrk0 : S.aliasRankRemOn {r} ∅ ∅ {p} = 0 := by
    unfold aliasRankRemOn
    change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (img_rem : Set (ℕ →₀ ZMod 2))) = 0
    rw [hspan_bot, finrank_bot]
  omega

/-- **Universal Paired-Variable `1`-Annihilation Law on `IsFullCanonicalU0Aux`**:
for every `p ∈ S.pairedVars` with `2 ≤ (S.gateChildren p).card` and every quadratic gate
`g₀ ∈ S.gateChildren p` (`anfQuad (S.gates g₀).op = 1`, minimal or non-minimal!), `p ← 1`
constantizes `g₀`. -/
theorem fullCanonicalU0Aux_pairedVar_one_annihilates_any_quadratic {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {p g₀ : ℕ} (hp : p ∈ S.pairedVars)
    (hdeg2 : 2 ≤ (S.gateChildren p).card)
    (hg₀_ch : g₀ ∈ S.gateChildren p)
    (hquad : anfQuad (S.gates g₀).op = 1) :
    ∃ γ : ZMod 2, ∀ a b : ZMod 2,
      ((S.gates g₀).left = some p → (S.gates g₀).op 1 b = γ) ∧
      ((S.gates g₀).right = some p → (S.gates g₀).op a 1 = γ) := by
  classical
  have hg₀_gv : g₀ ∈ S.gateVars := (Finset.mem_filter.mp hg₀_ch).1
  have hdup := S.u0AuxReduced_no_dup_gate_pins hcomp hcan.1 hg₀_gv
  have hno_none : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none :=
    fun g hg => S.u0AuxReduced_no_const_pin hcomp hcan.1 hg
  rcases S.multiSpec_cone_dead_u0AuxVars_psi_bound hdisp hcomp hcan heff
      {p} (Finset.singleton_subset_iff.mpr hp)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; rw [hz]
        simp [S.partner_ne p hp])
      ∅ (Finset.empty_subset _) (by simp; omega) (fun _ => 0)
      ∅ (Finset.empty_subset _) (by intro _ h; simp at h) (by intro _ h; simp at h) with
    ⟨T, S', D, hcT, heffT, hgvT, houtT, ⟨val_T, hval_p, _, hgatesT⟩,
      _, _, _, _, _, _, hlt, hbound⟩
  have hA0 : S.specZeroAux {p} ∅ = ∅ :=
    S.fullCanonicalU0Aux_specZeroAux_eq_empty_of_card_le_one hcan (by simp)
  have hW : S.specNoneWires {p} ∅ = {p} := by unfold specNoneWires; simp [hA0]
  have hval_p0 : val_T p = 0 := hval_p p (Finset.mem_singleton_self p)
  have hg_sp := hW ▸ hgatesT g₀ hg₀_gv
  have hno_deadT : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty := by
    intro u hu hout_u
    have huS : u ∈ S.gateVars := hgvT ▸ hu
    have hnotW : u ∉ S.specNoneWires {p} ∅ := by
      rw [hW, Finset.mem_singleton]
      exact fun h => Finset.disjoint_left.mp S.disj_params_gates (h ▸ S.paired_sub hp) huS
    have hch_eq := GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT hnotW
    rw [hch_eq]
    exact S.u0AuxReduced_no_dead_gate hcomp hcan.1 u huS (houtT ▸ hout_u)
  have hKpin_eq : S.specPinGates {p} ∅ = S.gateChildren p := by
    unfold specPinGates; rw [hW, Finset.singleton_biUnion]
  have hKpin_sub : S.gateChildren p ⊆ T.gateVars := fun _ hg => hgvT.symm ▸ (Finset.mem_filter.mp hg).1
  have hKpin_none : ∀ g ∈ S.gateChildren p, (T.gates g).left = none ∨ (T.gates g).right = none := by
    intro g hg
    have hgS : g ∈ S.gateVars := (Finset.mem_filter.mp hg).1
    have hsp := hW ▸ hgatesT g hgS
    rcases (Finset.mem_filter.mp hg).2 with hl | hr
    · exact Or.inl ((GateSpecializedFrom.left_eq_none_iff (hno_none g hgS).1 hsp).mpr
        ⟨p, Finset.mem_singleton_self p, hl⟩)
    · exact Or.inr ((GateSpecializedFrom.right_eq_none_iff (hno_none g hgS).2 hsp).mpr
        ⟨p, Finset.mem_singleton_self p, hr⟩)
  have hbi_eq : T.semConstGates.biUnion T.gateChildren = T.semConstGates.biUnion S.gateChildren := by
    ext g; simp only [Finset.mem_biUnion]
    refine ⟨fun ⟨u, huK, hgu⟩ => ⟨u, huK, ?_⟩, fun ⟨u, huK, hgu⟩ => ⟨u, huK, ?_⟩⟩
    · have huS : u ∈ S.gateVars := hgvT ▸ ((T.mem_semConstGates_iff u).mp huK).1
      have hnotW : u ∉ S.specNoneWires {p} ∅ := by
        rw [hW, Finset.mem_singleton]
        exact fun h => Finset.disjoint_left.mp S.disj_params_gates (h ▸ S.paired_sub hp) huS
      exact (GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT hnotW) ▸ hgu
    · have huS : u ∈ S.gateVars := hgvT ▸ ((T.mem_semConstGates_iff u).mp huK).1
      have hnotW : u ∉ S.specNoneWires {p} ∅ := by
        rw [hW, Finset.mem_singleton]
        exact fun h => Finset.disjoint_left.mp S.disj_params_gates (h ▸ S.paired_sub hp) huS
      exact (GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT hnotW).symm ▸ hgu
  have hcontradict_of_mem_K : g₀ ∈ T.semConstGates → False := by
    intro hg₀_K
    simp only [Finset.card_empty] at heffT
    have hge3 : (S.gateChildren p).card + 1 ≤
        (T.semConstGates ∪ S.gateChildren p ∪ T.semConstGates.biUnion T.gateChildren).card :=
      T.semConstGates_ge_card_nonePin_add_one_of_nonempty hdisp hcT (by omega) hno_deadT
        (S.gateChildren p) hKpin_sub hKpin_none ⟨g₀, hg₀_K⟩
    rw [hbi_eq] at hge3
    rcases hbound ∅ ∅ (Finset.empty_subset _) (by intro _ h; simp at h)
        (Finset.empty_subset _) (by intro _ h; simp at h) with
      ⟨hrk0, S'', hc'', hm'', _, hraw, _⟩
    rw [hKpin_eq] at hraw
    have hsub_KD : T.semConstGates ∪ S.gateChildren p ∪ T.semConstGates.biUnion S.gateChildren ⊆
        (T.semConstGates ∪ S.gateChildren p ∪ T.semConstGates.biUnion S.gateChildren) ∪ D :=
      Finset.subset_union_left
    have hKD_ge : (S.gateChildren p).card + 1 ≤
        ((T.semConstGates ∪ S.gateChildren p ∪ T.semConstGates.biUnion S.gateChildren) ∪ D).card :=
      le_trans hge3 (Finset.card_le_card hsub_KD)
    have hm_lt : S''.fullMeasure < S.fullMeasure :=
      hm'' ▸ hlt (Or.inl (Finset.singleton_nonempty p))
    simp only [Finset.card_singleton, Finset.card_empty] at hrk0 hraw
    exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩
  rcases (Finset.mem_filter.mp hg₀_ch).2 with hl_p | hr_p
  · have hr_not_p : (S.gates g₀).right ≠ some p := fun hr' => hdup (hl_p.trans hr'.symm)
    rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad true with
      ⟨c, γ, hann⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exfalso; apply hcontradict_of_mem_K
      refine (T.mem_semConstGates_iff g₀).mpr ⟨hgvT.symm ▸ hg₀_gv, γ, fun u _ => ?_⟩
      have hln : (T.gates g₀).left = none :=
        (GateSpecializedFrom.left_eq_none_iff (hno_none g₀ hg₀_gv).1 hg_sp).mpr
          ⟨p, Finset.mem_singleton_self p, hl_p⟩
      rw [T.evalVar_gate u (hgvT.symm ▸ hg₀_gv), hln]
      change (T.gates g₀).op 0 (T.evalOpt u (T.gates g₀).right) = γ
      rw [hg_sp.2.2 0 (T.evalOpt u (T.gates g₀).right), hl_p]
      simp only [Finset.mem_singleton, ↓reduceIte, zero_add, hval_p0]
      simpa using hann 0 _
    · exact ⟨γ, fun a b => ⟨fun _ => by simpa using hann 1 b, fun hr' => (hr_not_p hr').elim⟩⟩
  · have hl_not_p : (S.gates g₀).left ≠ some p := fun hl' => hdup (hl'.trans hr_p.symm)
    rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad false with
      ⟨c, γ, hann⟩
    rcases zmod_two_eq_zero_or_one c with rfl | rfl
    · exfalso; apply hcontradict_of_mem_K
      refine (T.mem_semConstGates_iff g₀).mpr ⟨hgvT.symm ▸ hg₀_gv, γ, fun u _ => ?_⟩
      have hrn : (T.gates g₀).right = none :=
        (GateSpecializedFrom.right_eq_none_iff (hno_none g₀ hg₀_gv).2 hg_sp).mpr
          ⟨p, Finset.mem_singleton_self p, hr_p⟩
      rw [T.evalVar_gate u (hgvT.symm ▸ hg₀_gv), hrn]
      change (T.gates g₀).op (T.evalOpt u (T.gates g₀).left) 0 = γ
      rw [hg_sp.2.2 (T.evalOpt u (T.gates g₀).left) 0, hr_p]
      simp only [Finset.mem_singleton, ↓reduceIte, zero_add, hval_p0]
      simpa using hann _ 0
    · exact ⟨γ, fun a b => ⟨fun hl' => (hl_not_p hl').elim, fun _ => by simpa using hann a 1⟩⟩

/-- **Active-Unpaired Degree Bounds (`fullCanonicalU0Aux_activeUnpaired_deg_bounds`)**:
in any `IsFullCanonicalU0Aux` state `S` (`d + 1 ≤ S.effDim`), every `x ∈ S.activeUnpairedParams`
satisfies `(S.gateChildren x).card ≤ 4`, and `(S.gateChildren x).card ≤ 3` whenever `x` feeds at
least one quadratic gate (`∃ g ∈ S.gateChildren x, anfQuad (S.gates g).op = 1`). -/
lemma fullCanonicalU0Aux_activeUnpaired_deg_bounds {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {x : ℕ} (hx : x ∈ S.activeUnpairedParams) :
    (S.gateChildren x).card ≤ 4 ∧
    ((∃ g ∈ S.gateChildren x, anfQuad (S.gates g).op = 1) → (S.gateChildren x).card ≤ 3) := by
  classical
  have hrun : ∀ c : ZMod 2,
      ∃ (T S'' : FairSemiCircuit n) (D : Finset ℕ),
        T.ComputesOnPairs f ∧
        d ≤ T.effDim ∧
        T.gateVars = S.gateVars ∧
        (∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty) ∧
        (∀ g ∈ S.gateVars, GateSpecializedFrom {x} (fun _ => c) (S.gates g) (T.gates g)) ∧
        S.gateChildren x ⊆ T.gateVars ∧
        (∀ g ∈ S.gateChildren x, (T.gates g).left = none ∨ (T.gates g).right = none) ∧
        S''.ComputesOnPairs f ∧
        S''.fullMeasure < S.fullMeasure ∧
        S''.psiPotential S''.u0AuxVars +
          (((T.semConstGates ∪ S.gateChildren x ∪ T.semConstGates.biUnion T.gateChildren) ∪ D).card : ℤ) ≤
          S.psiPotential S.u0AuxVars + 5 ∧
        S''.psiPotential S''.u0AuxVars + ((S.gateChildren x).card : ℤ) ≤
          S.psiPotential S.u0AuxVars + 5 := by
    intro c
    have hx_sub : ({x} : Finset ℕ) ⊆ S.activeUnpairedParams ∪ (∅ : Finset ℕ).image S.partner := by
      simp [hx]
    rcases S.multiSpec_cone_dead_u0AuxVars_psi_bound hdisp hcomp hcan heff
        ∅ (Finset.empty_subset _) (by intro _ h; simp at h)
        {x} hx_sub (by simp; omega) (fun _ => c)
        ∅ (Finset.empty_subset _) (by intro _ h; simp at h) (by intro _ h; simp at h) with
      ⟨T, S', D, hcT, heffT, hgvT, houtT, ⟨val_T, _, hval_x, hgatesT⟩,
        _, _, _, _, _, _, hlt, hbound⟩
    have hA0 : S.specZeroAux ∅ {x} = ∅ :=
      S.fullCanonicalU0Aux_specZeroAux_eq_empty_of_card_le_one hcan (by simp)
    have hW : S.specNoneWires ∅ {x} = {x} := by unfold specNoneWires; simp [hA0]
    have hKpin : S.specPinGates ∅ {x} = S.gateChildren x := by
      unfold specPinGates; rw [hW, Finset.singleton_biUnion]
    have hx_par : x ∈ S.params := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
    have hgatesT' : ∀ g ∈ S.gateVars,
        GateSpecializedFrom {x} (fun _ => c) (S.gates g) (T.gates g) := by
      intro g hg
      have hsp := hW ▸ hgatesT g hg
      exact GateSpecializedFrom.congr_val
        (fun w hw => by rw [Finset.mem_singleton.mp hw]; exact hval_x x (Finset.mem_singleton_self x))
        hsp
    have hno_deadT : ∀ u ∈ T.gateVars, T.output.wire ≠ some u → (T.gateChildren u).Nonempty := by
      intro u hu hout_u
      have huS : u ∈ S.gateVars := hgvT ▸ hu
      have hnotW : u ∉ ({x} : Finset ℕ) := by
        rw [Finset.mem_singleton]
        exact fun h => Finset.disjoint_left.mp S.disj_params_gates (h ▸ hx_par) huS
      rw [GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT' hnotW]
      exact S.u0AuxReduced_no_dead_gate hcomp hcan.1 u huS (houtT ▸ hout_u)
    have hbi_eq : T.semConstGates.biUnion T.gateChildren = T.semConstGates.biUnion S.gateChildren := by
      ext g; simp only [Finset.mem_biUnion]
      refine ⟨fun ⟨u, huK, hgu⟩ => ⟨u, huK, ?_⟩, fun ⟨u, huK, hgu⟩ => ⟨u, huK, ?_⟩⟩
      · have huS : u ∈ S.gateVars := hgvT ▸ ((T.mem_semConstGates_iff u).mp huK).1
        have hnotW : u ∉ ({x} : Finset ℕ) := fun h =>
          Finset.disjoint_left.mp S.disj_params_gates (Finset.mem_singleton.mp h ▸ hx_par) huS
        exact (GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT' hnotW) ▸ hgu
      · have huS : u ∈ S.gateVars := hgvT ▸ ((T.mem_semConstGates_iff u).mp huK).1
        have hnotW : u ∉ ({x} : Finset ℕ) := fun h =>
          Finset.disjoint_left.mp S.disj_params_gates (Finset.mem_singleton.mp h ▸ hx_par) huS
        exact (GateSpecializedFrom.gateChildren_eq_of_notMem S T hgvT hgatesT' hnotW).symm ▸ hgu
    have hno_none : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none :=
      fun g hg => S.u0AuxReduced_no_const_pin hcomp hcan.1 hg
    have hKpin_sub : S.gateChildren x ⊆ T.gateVars :=
      fun _ hg => hgvT.symm ▸ (Finset.mem_filter.mp hg).1
    have hKpin_none : ∀ g ∈ S.gateChildren x, (T.gates g).left = none ∨ (T.gates g).right = none := by
      intro g hg
      have hgS : g ∈ S.gateVars := (Finset.mem_filter.mp hg).1
      rcases (Finset.mem_filter.mp hg).2 with hl | hr
      · exact Or.inl ((GateSpecializedFrom.left_eq_none_iff (hno_none g hgS).1 (hgatesT' g hgS)).mpr
          ⟨x, Finset.mem_singleton_self x, hl⟩)
      · exact Or.inr ((GateSpecializedFrom.right_eq_none_iff (hno_none g hgS).2 (hgatesT' g hgS)).mpr
          ⟨x, Finset.mem_singleton_self x, hr⟩)
    rcases hbound ∅ ∅ (Finset.empty_subset _) (by intro _ h; simp at h)
        (Finset.empty_subset _) (by intro _ h; simp at h) with
      ⟨hrk0, S'', hc'', hm'', _, hraw, hov_b⟩
    rw [hW, Finset.sum_singleton] at hov_b
    rw [hKpin, ← hbi_eq] at hraw
    simp only [Finset.card_singleton, Finset.card_empty] at heffT hrk0 hraw hov_b
    have hm_lt : S''.fullMeasure < S.fullMeasure :=
      hm'' ▸ hlt (Or.inr (Or.inl (Finset.singleton_nonempty x)))
    exact ⟨T, S'', D, hcT, by omega, hgvT, hno_deadT, hgatesT', hKpin_sub, hKpin_none,
      hc'', hm_lt, by omega, by omega⟩
  refine ⟨?_, ?_⟩
  · rcases hrun 0 with ⟨_, S'', _, _, _, _, _, _, _, _, hc'', hm_lt, _, hdeg_b⟩
    by_contra hgt
    exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩
  · rintro ⟨g₀, hg₀_ch, hquad⟩
    have hg₀_gv : g₀ ∈ S.gateVars := (Finset.mem_filter.mp hg₀_ch).1
    have hno_none := S.u0AuxReduced_no_const_pin hcomp hcan.1 hg₀_gv
    rcases (Finset.mem_filter.mp hg₀_ch).2 with hl_x | hr_x
    · rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad true with
        ⟨c, γ, hann⟩
      rcases hrun c with
        ⟨T, S'', D, hcT, heffT, hgvT, hno_deadT, hgatesT', hKpin_sub, hKpin_none,
          hc'', hm_lt, hraw_b, _⟩
      have hg₀_K : g₀ ∈ T.semConstGates := by
        refine (T.mem_semConstGates_iff g₀).mpr ⟨hgvT.symm ▸ hg₀_gv, γ, fun u _ => ?_⟩
        have hsp := hgatesT' g₀ hg₀_gv
        have hln : (T.gates g₀).left = none :=
          (GateSpecializedFrom.left_eq_none_iff hno_none.1 hsp).mpr
            ⟨x, Finset.mem_singleton_self x, hl_x⟩
        rw [T.evalVar_gate u (hgvT.symm ▸ hg₀_gv), hln]
        change (T.gates g₀).op 0 (T.evalOpt u (T.gates g₀).right) = γ
        rw [hsp.2.2 0 (T.evalOpt u (T.gates g₀).right), hl_x]
        simp only [Finset.mem_singleton, ↓reduceIte, zero_add]
        simpa using hann 0 _
      have hge := T.semConstGates_ge_card_nonePin_add_one_of_nonempty hdisp hcT heffT hno_deadT
        (S.gateChildren x) hKpin_sub hKpin_none ⟨g₀, hg₀_K⟩
      have hKD_ge : (S.gateChildren x).card + 1 ≤
          ((T.semConstGates ∪ S.gateChildren x ∪ T.semConstGates.biUnion T.gateChildren) ∪ D).card :=
        le_trans hge (Finset.card_le_card Finset.subset_union_left)
      by_contra hgt
      exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩
    · rcases exists_annihilating_const_of_anfQuad_eq_one (S.gates g₀).op hquad false with
        ⟨c, γ, hann⟩
      rcases hrun c with
        ⟨T, S'', D, hcT, heffT, hgvT, hno_deadT, hgatesT', hKpin_sub, hKpin_none,
          hc'', hm_lt, hraw_b, _⟩
      have hg₀_K : g₀ ∈ T.semConstGates := by
        refine (T.mem_semConstGates_iff g₀).mpr ⟨hgvT.symm ▸ hg₀_gv, γ, fun u _ => ?_⟩
        have hsp := hgatesT' g₀ hg₀_gv
        have hrn : (T.gates g₀).right = none :=
          (GateSpecializedFrom.right_eq_none_iff hno_none.2 hsp).mpr
            ⟨x, Finset.mem_singleton_self x, hr_x⟩
        rw [T.evalVar_gate u (hgvT.symm ▸ hg₀_gv), hrn]
        change (T.gates g₀).op (T.evalOpt u (T.gates g₀).left) 0 = γ
        rw [hsp.2.2 (T.evalOpt u (T.gates g₀).left) 0, hr_x]
        simp only [Finset.mem_singleton, ↓reduceIte, zero_add]
        simpa using hann _ 0
      have hge := T.semConstGates_ge_card_nonePin_add_one_of_nonempty hdisp hcT heffT hno_deadT
        (S.gateChildren x) hKpin_sub hKpin_none ⟨g₀, hg₀_K⟩
      have hKD_ge : (S.gateChildren x).card + 1 ≤
          ((T.semConstGates ∪ S.gateChildren x ∪ T.semConstGates.biUnion T.gateChildren) ∪ D).card :=
        le_trans hge (Finset.card_le_card Finset.subset_union_left)
      by_contra hgt
      exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩

/-- Live auxiliary variables of `S` whose impulse support is contained in `{p, S.partner p}`
(collapsing to constant wires upon restricting `p ← S.partner p + 1`). -/
noncomputable def compZeroAux {n : ℕ} (S : FairSemiCircuit n) (p : ℕ) : Finset ℕ :=
  S.liveAuxVars.filter fun a => (S.wireImpulse a).support ⊆ ({p, S.partner p} : Finset ℕ)

/-- **`fixPairedComplement` (`Acomp`) Cone-Dead-Decoupling Engine under `u0AuxVars`**:
restricting `p ← S.partner p + 1` (`p ∈ S.pairedVars`), rerouting all collapsed live auxiliaries
`A_comp := S.compZeroAux p` to constant `none` pins (`T`), deleting the semantic constant closure
`K_all ∪ D` (`S'`), and decoupling `S'` (`S''`) yields
`S''.psiPotential S''.u0AuxVars + ((K_all ∪ D).card : ℤ) + (A_comp.card : ℤ) ≤
  S.psiPotential S.u0AuxVars + 3` with `S''.fullMeasure < S.fullMeasure`. -/
theorem fixPairedComplement_cone_dead_u0AuxVars_psi_bound {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (_hdisp : IsAffineDisperser d f)
    (hcomp : S.ComputesOnPairs f)
    (hcan : S.IsFullCanonicalU0Aux f)
    (_heff : d + 1 ≤ S.effDim)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    let S₁ := S.fixPairedComplement p hp
    let A_comp := S.compZeroAux p
    ∃ (T S' S'' : FairSemiCircuit n) (D : Finset ℕ),
      let K := T.semConstGates
      let K_pin := A_comp.biUnion S₁.gateChildren
      let K_all := K ∪ K_pin ∪ K.biUnion T.gateChildren
      T.ComputesOnPairs f ∧
      T.gateVars = S.gateVars ∧
      T.effDim = S.effDim ∧
      S'.ComputesOnPairs f ∧
      S''.ComputesOnPairs f ∧
      S''.fullMeasure < S.fullMeasure ∧
      S''.psiPotential S''.u0AuxVars +
        ((K_all ∪ D).card : ℤ) +
        (A_comp.card : ℤ) +
        4 * (S'.qHomFree : ℤ) ≤
      S.psiPotential S.u0AuxVars + 3 := by
  classical
  intro S₁ A_comp
  let r := S.partner p
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hp_par : p ∈ S.params := S.paired_sub hp
  have hr_par : r ∈ S.params := S.paired_sub hr_pv
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hspec₁ := S.fixPairedComplement_spec hcomp p hp
  have hc₁ : S₁.ComputesOnPairs f := hspec₁.1
  have hnp₁ : S₁.numPairs + 1 = S.numPairs := hspec₁.2.2.1
  have heff₁ : S₁.effDim = S.effDim := hspec₁.2.2.2.1
  have hhf_emp := (S.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp hcan.1).1
  have hp_nhf : p ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty _
  have hr_nhf : r ∉ S.homFreeHalfPairs := by rw [hhf_emp]; exact Finset.notMem_empty _
  have hmeas₁ : S₁.fullMeasure < S.fullMeasure :=
    (S.fixPairedComplement_emptyBank_psi_raw hcomp p hp hp_nhf hr_nhf).2.2.2
  have hp_not_u0 : p ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hp
  have hr_not_u0 : r ∉ S.u0Vars := fun hu =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2 hr_pv
  rcases substSpecialization_core S S₁ p (some r) 1 hp_par
      (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht
        exact Finset.mem_erase.mpr ⟨hr_ne_p, hr_par⟩)
      rfl rfl rfl (fun _ => rfl) rfl (fun _ => rfl) rfl
      (Finset.erase_subset r (S.pairedVars.erase p)) (fun _ _ => rfl) hp_not_u0
      (fun t ht => by simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact hr_not_u0)
    with ⟨hbase₁, hdeg_other₁, hu0_sub₁, _, _, himp₁, _, _, _, _⟩
  have hA_aux : A_comp ⊆ S.auxVars := fun a ha =>
    (Finset.mem_inter.mp (Finset.mem_filter.mp ha).1).2
  have hA_sub₁ : A_comp ⊆ S₁.liveVars ∩ S₁.auxVars := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_la, _⟩
    rcases Finset.mem_inter.mp ha_la with ⟨ha_live, ha_aux⟩
    have ha_ne_p : a ≠ p := fun h => Finset.disjoint_left.mp S.disj_params_aux (h ▸ hp_par) ha_aux
    have ha_ne_r : a ≠ r := fun h => Finset.disjoint_left.mp S.disj_params_aux (h ▸ hr_par) ha_aux
    have hdeg_a₁ : S₁.gateOutDeg a = S.gateOutDeg a :=
      hdeg_other₁ a ha_ne_p (fun t ht => by
        simp only [Option.mem_def, Option.some.injEq] at ht; subst ht; exact ha_ne_r)
    refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux, ?_⟩, ha_aux⟩
    intro hu0_a₁
    have hd0 : S.gateOutDeg a = 0 := hdeg_a₁ ▸ (Finset.mem_filter.mp hu0_a₁).2
    exact (Finset.mem_sdiff.mp ha_live).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aux,
        fun hpv => Finset.disjoint_left.mp S.disj_params_aux (S.paired_sub hpv) ha_aux⟩, hd0⟩)
  have hA_imp0₁ : ∀ a ∈ A_comp, S₁.wireImpulse a = 0 := by
    intro a ha
    rcases Finset.mem_filter.mp ha with ⟨ha_la, ha_supp⟩
    have ha_aux : a ∈ S.auxVars := (Finset.mem_inter.mp ha_la).2
    have hge2 : 2 ≤ (S.wireImpulse a).support.card := hcan.2.2.2.1 a ha_la
    have hpr_card : ({p, r} : Finset ℕ).card = 2 := Finset.card_pair hr_ne_p.symm
    have hsupp_eq : (S.wireImpulse a).support = ({p, r} : Finset ℕ) :=
      Finset.eq_of_subset_of_card_le ha_supp (by rw [hpr_card]; exact hge2)
    have hvp : S.wireImpulse a p = 1 := by
      have hm : p ∈ (S.wireImpulse a).support := by rw [hsupp_eq]; simp
      rcases zmod_two_eq_zero_or_one (S.wireImpulse a p) with h0 | h1
      · exact (Finsupp.mem_support_iff.mp hm h0).elim
      · exact h1
    have hvr : S.wireImpulse a r = 1 := by
      have hm : r ∈ (S.wireImpulse a).support := by rw [hsupp_eq]; simp
      rcases zmod_two_eq_zero_or_one (S.wireImpulse a r) with h0 | h1
      · exact (Finsupp.mem_support_iff.mp hm h0).elim
      · exact h1
    rw [himp₁ a (Finset.mem_union_right _ ha_aux)]
    ext z
    dsimp [substLin, substTargetVec]
    by_cases hzp : z = p
    · subst hzp; simp [hvp, hr_ne_p.symm, zmod_two_add_self]
    · by_cases hzr : z = r
      · subst hzr; simp [hvp, hvr, hr_ne_p, zmod_two_add_self]
      · have hz_not : z ∉ (S.wireImpulse a).support := by rw [hsupp_eq]; simp [hzp, hzr]
        have hz0 : S.wireImpulse a z = 0 := Finsupp.notMem_support_iff.mp hz_not
        simp [hz0, hzp, hzr]
  rcases S₁.rerouteZeroImpulseLiveFinset_exists hc₁ S₁.gates ∅ (fun z => S₁.evalVar 0 z)
      (fun g _ => GateSpecializedFrom.empty _ (S₁.gates g))
      A_comp hA_sub₁ hA_imp0₁ (Finset.disjoint_empty_right A_comp) (fun _ _ => rfl) with
    ⟨T, hcT, hparT, hpvT, hpartT, hauxT, _, hgvT, heffT, hnpT, _,
      hA_u0T, hu0_subT, _, himpT, hgatesT, houtT, hmeasT⟩
  have hW_eq : (∅ ∪ A_comp : Finset ℕ) = A_comp := Finset.empty_union A_comp
  rw [hW_eq] at hgatesT
  let K : Finset ℕ := T.semConstGates
  let K_pin : Finset ℕ := A_comp.biUnion S₁.gateChildren
  have hK_subT : K ⊆ T.gateVars := fun g hg => ((T.mem_semConstGates_iff g).mp hg).1
  have hK_valT : ∀ g ∈ K, ∃ γ : ZMod 2, ∀ u : ℕ → ZMod 2, T.inPairZeroSet u → T.evalVar u g = γ :=
    fun g hg => ((T.mem_semConstGates_iff g).mp hg).2
  have hKpin_subT : K_pin ⊆ T.gateVars := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨a, _, hga⟩
    exact hgvT.symm ▸ (Finset.mem_filter.mp hga).1
  have hno_none_S : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none :=
    fun g hg => S.u0AuxReduced_no_const_pin hcomp hcan.1 hg
  have hno_none₁ : ∀ g ∈ S₁.gateVars, (S₁.gates g).left ≠ none ∧ (S₁.gates g).right ≠ none := by
    intro g hg
    dsimp [S₁, fixPairedComplement, rerouteSemiGate]
    refine ⟨?_, ?_⟩
    · by_cases hl : (S.gates g).left = some p <;> simp [hl, (hno_none_S g hg).1]
    · by_cases hr : (S.gates g).right = some p <;> simp [hr, (hno_none_S g hg).2]
  have hKpin_noneT : ∀ g ∈ K_pin, (T.gates g).left = none ∨ (T.gates g).right = none := by
    intro g hg
    rcases Finset.mem_biUnion.mp hg with ⟨a, haA, hga⟩
    have hg₁ : g ∈ S₁.gateVars := (Finset.mem_filter.mp hga).1
    rcases (Finset.mem_filter.mp hga).2 with hl | hr
    · exact Or.inl ((GateSpecializedFrom.left_eq_none_iff (hno_none₁ g hg₁).1 (hgatesT g hg₁)).mpr
        ⟨a, haA, hl⟩)
    · exact Or.inr ((GateSpecializedFrom.right_eq_none_iff (hno_none₁ g hg₁).2 (hgatesT g hg₁)).mpr
        ⟨a, haA, hr⟩)
  rcases T.deletePureDeadAndConstGates_exists hcT K K_pin hK_subT hK_valT hKpin_subT hKpin_noneT with
    ⟨D, S', _, hc', hpar', hpv', hpart', haux', _, himp', _, hcard',
      _, hdeg0', _, hmeas_le', _⟩
  let K_all : Finset ℕ := K ∪ K_pin ∪ K.biUnion T.gateChildren
  change S'.gateVars.card + (K_all ∪ D).card = T.gateVars.card at hcard'
  have hgv₁_eq : S₁.gateVars = S.gateVars := rfl
  rw [hgvT, hgv₁_eq] at hcard'
  -- Bound `S'.liveAuxVars.card + A_comp.card ≤ S.liveAuxVars.card`:
  have hL'_sub : S'.liveAuxVars ⊆ S.liveAuxVars \ A_comp := by
    intro a ha'
    rcases Finset.mem_inter.mp ha' with ⟨ha_l', ha_a'⟩
    have ha_aS : a ∈ S.auxVars := hauxT ▸ (haux' ▸ ha_a')
    have ha_nu0' : a ∉ S'.u0Vars := (Finset.mem_sdiff.mp ha_l').2
    have ha_nu0T : a ∉ T.u0Vars := fun huT => by
      rcases Finset.mem_filter.mp huT with ⟨ha_bpT, had0T⟩
      rcases Finset.mem_sdiff.mp ha_bpT with ⟨ha_bT, ha_npvT⟩
      have ha_b' : a ∈ S'.baseVars := by
        unfold baseVars at ha_bT ⊢; rw [hpar', haux']; exact ha_bT
      exact ha_nu0' (Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨ha_b', by rw [hpv']; exact ha_npvT⟩, hdeg0' a ha_bT had0T⟩)
    have ha_not_A : a ∉ A_comp := fun hA => ha_nu0T (hA_u0T hA)
    have ha_nu0S : a ∉ S.u0Vars := fun huS => ha_nu0T (hu0_subT (hu0_sub₁ huS))
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ha_aS, ha_nu0S⟩, ha_aS⟩,
        ha_not_A⟩
  have hA_sub_la : A_comp ⊆ S.liveAuxVars := fun a ha => (Finset.mem_filter.mp ha).1
  have hla'_card : S'.liveAuxVars.card + A_comp.card ≤ S.liveAuxVars.card := by
    have h1 := Finset.card_le_card hL'_sub
    have h2 := Finset.card_sdiff_add_card_eq_card hA_sub_la
    omega
  -- Verify `S.u0UnpairedParams ⊆ S'.u0UnpairedParams` and decoupling bound:
  have hpar'_eq : S'.params = S.params.erase p := hpar'.trans hparT
  have hpv'_eq : S'.pairedVars = (S.pairedVars.erase p).erase r := hpv'.trans hpvT
  have hunp'_eq : S'.unpairedParams = insert r S.unpairedParams := by
    ext x
    simp only [unpairedParams, hpar'_eq, hpv'_eq, Finset.mem_sdiff, Finset.mem_erase,
      Finset.mem_insert]
    constructor
    · rintro ⟨⟨hxp, hxpar⟩, hnot_pv'⟩
      by_cases hxr : x = r
      · exact Or.inl hxr
      · right
        exact ⟨hxpar, fun hpv => hnot_pv' ⟨hxr, hxp, hpv⟩⟩
    · rintro (rfl | ⟨hxpar, hxpv⟩)
      · exact ⟨⟨hr_ne_p, hr_par⟩, fun h => h.1 rfl⟩
      · exact ⟨⟨fun h => hxpv (h ▸ hp), hxpar⟩, fun h => hxpv h.2.2⟩
  have hr_not_unpS : r ∉ S.unpairedParams := fun h => (Finset.mem_sdiff.mp h).2 hr_pv
  have hunp'_card : S'.unpairedParams.card = S.unpairedParams.card + 1 := by
    rw [hunp'_eq, Finset.card_insert_of_notMem hr_not_unpS]
  have hu0Unp_old_sub : S.u0UnpairedParams ⊆ S'.u0UnpairedParams := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hx_unp, hx_u0⟩
    have hxu0T : x ∈ T.u0Vars := hu0_subT (hu0_sub₁ hx_u0)
    rcases Finset.mem_filter.mp hxu0T with ⟨hx_bpT, hxd0T⟩
    rcases Finset.mem_sdiff.mp hx_bpT with ⟨hx_bT, hx_npvT⟩
    have hx_b' : x ∈ S'.baseVars := by
      unfold baseVars at hx_bT ⊢; rw [hpar', haux']; exact hx_bT
    have hxu0' : x ∈ S'.u0Vars := Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hx_b', by rw [hpv']; exact hx_npvT⟩, hdeg0' x hx_bT hxd0T⟩
    exact Finset.mem_inter.mpr ⟨hunp'_eq ▸ Finset.mem_insert_of_mem hx_unp, hxu0'⟩
  let I_all : Finset ℕ := S'.u0UnpairedParams \ S.u0UnpairedParams
  have hu0Unp'_card : S'.u0UnpairedParams.card = S.u0UnpairedParams.card + I_all.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hu0Unp_old_sub
    dsimp [I_all]; omega
  -- Every `a ∈ S'.liveAuxVars` still vanishes on `S.u0UnpairedParams`:
  have hvanish_old : ∀ a ∈ S'.liveAuxVars,
      projOn S'.u0UnpairedParams (S'.wireImpulse a) ∈ LinearMap.range (projOn I_all) := by
    intro a ha'
    have ha_laS : a ∈ S.liveAuxVars := (Finset.mem_sdiff.mp (hL'_sub ha')).1
    have ha_aS : a ∈ S.auxVars := (Finset.mem_inter.mp ha_laS).2
    have ha_bT : a ∈ T.baseVars := Finset.mem_union_right _ (hauxT.symm ▸ ha_aS)
    have ha_b₁ : a ∈ S₁.baseVars := Finset.mem_union_right _ ha_aS
    refine ⟨S'.wireImpulse a, ?_⟩
    ext z
    rw [projOn_apply, projOn_apply]
    by_cases hzu' : z ∈ S'.u0UnpairedParams
    · by_cases hz_old : z ∈ S.u0UnpairedParams
      · have hz_not_I : z ∉ I_all := fun h => (Finset.mem_sdiff.mp h).2 hz_old
        have hzp : z ≠ p := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz_old).1).2 (h ▸ hp)
        have hzr : z ≠ r := fun h => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hz_old).1).2 (h ▸ hr_pv)
        have himp_eq : S'.wireImpulse a z = 0 := by
          rw [himp' a ha_bT, himpT a ha_b₁, himp₁ a ha_b₁]
          dsimp [substLin, substTargetVec]
          simp [hzp, hzr, hcan.2.2.2.2 a ha_laS z hz_old]
        simp [hzu', hz_not_I, himp_eq]
      · have hz_I : z ∈ I_all := Finset.mem_sdiff.mpr ⟨hzu', hz_old⟩
        simp [hzu', hz_I]
    · have hz_not_I : z ∉ I_all := fun h => hzu' (Finset.mem_sdiff.mp h).1
      simp [hzu', hz_not_I]
  let W_all := Submodule.span (ZMod 2)
    (((S'.liveAuxVars.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) :
      Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))
  have hW_le : W_all ≤ LinearMap.range (projOn I_all) := by
    dsimp [W_all]; rw [Submodule.span_le]
    intro v hv
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hv) with ⟨a, ha', rfl⟩
    exact hvanish_old a ha'
  have hfd_I := finiteDimensional_range_projOn I_all
  have _ : Module.Finite (ZMod 2) (LinearMap.range (projOn I_all)) := hfd_I.1
  have hrk_W_le : Module.finrank (ZMod 2) W_all ≤ I_all.card :=
    le_trans (Submodule.finrank_mono hW_le) hfd_I.2
  have hnp'_eq : S'.numPairs = S₁.numPairs := by
    unfold numPairs halfPairs
    rw [hpv', hpvT, hpart', hpartT]
  rcases S'.decoupleU0Unpaired_u0AuxVars_exists hc' with
    ⟨S'', hc'', hm'', _, _, _, hpsi''_bound⟩
  have hW_rk_eq :
      Module.finrank (ZMod 2)
        (Submodule.span (ZMod 2)
          (((S'.liveAuxVars.image fun a => projOn S'.u0UnpairedParams (S'.wireImpulse a)) :
            Finset (ℕ →₀ ZMod 2)) : Set (ℕ →₀ ZMod 2))) =
        Module.finrank (ZMod 2) W_all := rfl
  rw [hW_rk_eq] at hpsi''_bound
  have hm_lt : S''.fullMeasure < S.fullMeasure :=
    hm'' ▸ lt_of_le_of_lt hmeas_le' (hmeasT ▸ hmeas₁)
  have hkr_S := S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2.2.2.2
  have hpart_unpS := S.card_u0Unpaired_add_activeUnpaired
  have hq0_S : S.qHomFree = 0 := (S.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp hcan.1).2
  have hpsi_S := S.psiPotential_u0AuxVars_eq
  rw [hq0_S] at hpsi_S
  refine ⟨T, S', S'', D, hcT, hgvT, heffT.trans heff₁, hc', hc'', hm_lt, ?_⟩
  change S''.psiPotential S''.u0AuxVars +
    ((K_all ∪ D).card : ℤ) +
    (A_comp.card : ℤ) +
    4 * (S'.qHomFree : ℤ) ≤
    S.psiPotential S.u0AuxVars + 3
  omega

/-! ### Component 4a: Strengthened `+20` Global Budget (`kFree + 2 ≤ d`), Paired `NOR`/`NAND`
Normal Form, Semantic Single-Input Exclusion, and `(0, 1)` Pair-Point Annihilation Law -/

/-- Every dimension-`d` affine disperser `f : (Fin n → ZMod 2) → ZMod 2` has `1 ≤ d`. -/
lemma one_le_dim_of_affineDisperser {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) : 1 ≤ d := by
  by_contra hnot
  have hd0 : d = 0 := by omega
  subst hd0
  let L₀ : (Fin 0 → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) := 0
  have hLinj : Function.Injective L₀ := fun wa wb _ => by
    ext i; exact Fin.elim0 i
  rcases hdisp 0 L₀ hLinj with ⟨wa, wb, hne⟩
  have hEq : wa = wb := by ext i; exact Fin.elim0 i
  exact hne (by rw [hEq])

/-- **Three-Point Pair-Zero Pigeonhole Bound (`kFree_add_two_le_dim_of_u0Unpaired_impulse_zero`)**:
in any circuit `S` with `1 ≤ S.numPairs` computing a dimension-`d` affine disperser `f` on `Z(P)`
with `M_{A_live, P_{u_0}} = 0`, at least two of the three pair-zero points `{0, e_{p₀}, e_{r₀}}` on
a pair `{p₀, r₀}` take the same value under `S.eval`, forming a `1`-dimensional affine line inside
`Z(P)` that direct-sums with `S.u0UnpairedParams` to force `S.kFree + 2 ≤ d`. -/
lemma kFree_add_two_le_dim_of_u0Unpaired_impulse_zero {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hnp : 1 ≤ S.numPairs)
    (hM0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0) :
    S.kFree + 2 ≤ d := by
  classical
  have hd_ge1 : 1 ≤ d := one_le_dim_of_affineDisperser hdisp
  have hk_eq := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hM0).2.1
  rcases Finset.card_pos.mp hnp with ⟨p₀, hp₀_half⟩
  have hp₀_pv : p₀ ∈ S.pairedVars := (Finset.mem_filter.mp hp₀_half).1
  let r₀ := S.partner p₀
  have hr₀_pv : r₀ ∈ S.pairedVars := S.partner_mem p₀ hp₀_pv
  have hp₀_par : p₀ ∈ S.params := S.paired_sub hp₀_pv
  have hr₀_par : r₀ ∈ S.params := S.paired_sub hr₀_pv
  have hr₀_ne : r₀ ≠ p₀ := S.partner_ne p₀ hp₀_pv
  let u₀ : ℕ → ZMod 2 := 0
  let u₁ : ℕ → ZMod 2 := fun q => if q = p₀ then 1 else 0
  let u₂ : ℕ → ZMod 2 := fun q => if q = r₀ then 1 else 0
  have hu₀_z : S.inPairZeroSet u₀ := fun _ _ => by simp [u₀]
  have hu₁_z : S.inPairZeroSet u₁ := by
    intro p hp
    dsimp [u₁]
    by_cases h1 : p = p₀
    · rw [h1]; simp [show S.partner p₀ ≠ p₀ from hr₀_ne]
    · simp [h1]
  have hu₂_z : S.inPairZeroSet u₂ := by
    intro p hp
    dsimp [u₂]
    by_cases h1 : p = r₀
    · rw [h1]
      have hinv : S.partner r₀ = p₀ := S.partner_invol p₀ hp₀_pv
      rw [hinv]; simp [hr₀_ne.symm]
    · simp [h1]
  have hpair :
      ∃ (a b : ℕ → ZMod 2),
        S.inPairZeroSet a ∧
        S.inPairZeroSet b ∧
        (∀ q, q ≠ p₀ → q ≠ r₀ → a q = 0) ∧
        (∀ q, q ≠ p₀ → q ≠ r₀ → b q = 0) ∧
        (a p₀ ≠ b p₀ ∨ a r₀ ≠ b r₀) ∧
        S.eval a = S.eval b := by
    by_cases h01 : S.eval u₀ = S.eval u₁
    · refine ⟨u₀, u₁, hu₀_z, hu₁_z, (fun _ _ _ => rfl),
        (fun q hqp _ => by simp [u₁, hqp]), Or.inl (by simp [u₀, u₁]), h01⟩
    · by_cases h02 : S.eval u₀ = S.eval u₂
      · refine ⟨u₀, u₂, hu₀_z, hu₂_z, (fun _ _ _ => rfl),
          (fun q _ hqr => by simp [u₂, hqr]), Or.inr (by simp [u₀, u₂]), h02⟩
      · have h12 : S.eval u₁ = S.eval u₂ := by
          rcases zmod_two_eq_zero_or_one (S.eval u₀) with h0 | h0 <;>
          rcases zmod_two_eq_zero_or_one (S.eval u₁) with h1 | h1 <;>
          rcases zmod_two_eq_zero_or_one (S.eval u₂) with h2 | h2 <;>
          simp_all
        refine ⟨u₁, u₂, hu₁_z, hu₂_z,
          (fun q hqp _ => by simp [u₁, hqp]),
          (fun q _ hqr => by simp [u₂, hqr]),
          Or.inl (by simp [u₁, u₂, hr₀_ne.symm]), h12⟩
  rcases hpair with ⟨a, b, ha_z, hb_z, ha_out, hb_out, hab_ne, heval_ab⟩
  by_contra hnot
  have hd1_le : d - 1 ≤ S.u0UnpairedParams.card := by omega
  rcases Finset.exists_subset_card_eq hd1_le with ⟨D, hD_sub, hD_card⟩
  let i₀ : Fin d := ⟨0, hd_ge1⟩
  let S_idx : Finset (Fin d) := Finset.univ.erase i₀
  have hS_idx_card : S_idx.card = D.card := by
    have h1 := Finset.card_erase_of_mem (Finset.mem_univ i₀)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    dsimp [S_idx]; omega
  let equivD : S_idx ≃ D := Fintype.equivOfCardEq (by simp [hS_idx_card])
  have hD_par : D ⊆ S.params := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hq)).1).1
  have hD_npv : ∀ q ∈ S.pairedVars, q ∉ D := fun q hqpv hqD =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hqD)).1).2 hqpv
  have hp₀_not_D : p₀ ∉ D := hD_npv p₀ hp₀_pv
  have hr₀_not_D : r₀ ∉ D := hD_npv r₀ hr₀_pv
  have ha_supp : ∀ q, q ∉ S.params → a q = 0 := fun q hq =>
    ha_out q (fun h => hq (h ▸ hp₀_par)) (fun h => hq (h ▸ hr₀_par))
  have hb_supp : ∀ q, q ∉ S.params → b q = 0 := fun q hq =>
    hb_out q (fun h => hq (h ▸ hp₀_par)) (fun h => hq (h ▸ hr₀_par))
  let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun w q =>
        w i₀ * (b q + a q) + if hq : q ∈ D then w (equivD.symm ⟨q, hq⟩).1 else 0
      map_add' := fun wa wb => by
        ext q; by_cases hq : q ∈ D <;> simp [hq] <;> ring
      map_smul' := fun c w => by
        ext q; by_cases hq : q ∈ D <;> simp [hq] <;> ring }
  have hM_supp : ∀ (w : Fin d → ZMod 2) (q : ℕ), q ∉ S.params → M w q = 0 := by
    intro w q hq
    have hqD : q ∉ D := fun h => hq (hD_par h)
    simp [M, hqD, ha_supp q hq, hb_supp q hq]
  have hMinj : Function.Injective M := by
    intro wa wb hEq
    have hi₀ : wa i₀ = wb i₀ := by
      rcases hab_ne with hp_ne | hr_ne
      · have h1 := congrFun hEq p₀
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hp₀_not_D, ↓reduceDIte, add_zero] at h1
        have hdiff1 : b p₀ + a p₀ = 1 := by
          rcases zmod_two_eq_zero_or_one (a p₀) with ha0 | ha1 <;>
          rcases zmod_two_eq_zero_or_one (b p₀) with hb0 | hb1 <;>
          simp_all
        simpa [hdiff1] using h1
      · have h1 := congrFun hEq r₀
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hr₀_not_D, ↓reduceDIte, add_zero] at h1
        have hdiff1 : b r₀ + a r₀ = 1 := by
          rcases zmod_two_eq_zero_or_one (a r₀) with ha0 | ha1 <;>
          rcases zmod_two_eq_zero_or_one (b r₀) with hb0 | hb1 <;>
          simp_all
        simpa [hdiff1] using h1
    ext j
    by_cases hj : j = i₀
    · exact hj ▸ hi₀
    · have hj_mem : j ∈ S_idx := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
      let qv := equivD ⟨j, hj_mem⟩
      have hq_mem : qv.1 ∈ D := qv.2
      have hqp : qv.1 ≠ p₀ := fun h => hp₀_not_D (h ▸ hq_mem)
      have hqr : qv.1 ≠ r₀ := fun h => hr₀_not_D (h ▸ hq_mem)
      have h1 := congrFun hEq qv.1
      have hsym : (equivD.symm ⟨qv.1, hq_mem⟩).1 = j := by
        have heq_sub : equivD.symm qv = ⟨j, hj_mem⟩ := equivD.symm_apply_apply ⟨j, hj_mem⟩
        exact congrArg Subtype.val heq_sub
      simpa [M, hq_mem, ha_out qv.1 hqp hqr, hb_out qv.1 hqp hqr, hsym] using h1
  have hval_not_D : ∀ (w : Fin d → ZMod 2) (q : ℕ), q ∉ D →
      (a + M w) q = if w i₀ = 0 then a q else b q := by
    intro w q hqD
    change a q + M w q = if w i₀ = 0 then a q else b q
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hqD, ↓reduceDIte, add_zero]
    rcases zmod_two_eq_zero_or_one (w i₀) with hw0 | hw1
    · simp [hw0]
    · simp only [hw1, one_mul, one_ne_zero, ↓reduceIte]
      have hcancel : a q + (b q + a q) = b q + (a q + a q) := by ring
      rw [hcancel, zmod_two_add_self, add_zero]
  exact S.false_of_constant_on_param_subspace hdisp hcomp a M ha_supp hM_supp hMinj
    (fun w => by
      intro p hp
      have hpD : p ∉ D := hD_npv p hp
      have hrD : S.partner p ∉ D := hD_npv (S.partner p) (S.partner_mem p hp)
      rw [hval_not_D w p hpD, hval_not_D w (S.partner p) hrD]
      by_cases hw0 : w i₀ = 0
      · simp [hw0, ha_z p hp]
      · simp [hw0, hb_z p hp])
    (S.eval a)
    (fun w => by
      rcases zmod_two_eq_zero_or_one (w i₀) with hw0 | hw1
      · apply S.eval_eq_of_eq_outside_u0Unpaired hM0
        intro q hq
        have hqD : q ∉ D := fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h)
        rw [hval_not_D w q hqD]; simp [hw0]
      · rw [heval_ab]
        apply S.eval_eq_of_eq_outside_u0Unpaired hM0
        intro q hq
        have hqD : q ∉ D := fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h)
        rw [hval_not_D w q hqD]; simp [hw1])

/-- **Strengthened `+20` Global Budget in `IsFullCanonicalU0Aux`
(`fullCanonicalU0Aux_strong_global_budget_le`)**:
upgrades `S.gateVars.card + S.liveAuxVars.card + 8 ≤ 8 * S.numPairs + 5 * S.rAct` to `+ 20` via
`S.kFree + 2 ≤ d`, immediately eliminating all `(numPairs ≤ 2, rAct = 0)` profiles and bounding
`12 * (d - S.kFree) + S.gateVars.card + S.liveAuxVars.card ≤ 8 * S.numPairs + 5 * S.rAct + 4`. -/
theorem fullCanonicalU0Aux_strong_global_budget_le {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    (hpsi_lt : S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5) :
    S.kFree + 2 ≤ d ∧
    12 * (d - S.kFree) + S.gateVars.card + S.liveAuxVars.card ≤
      8 * S.numPairs + 5 * S.rAct + 4 ∧
    S.gateVars.card + S.liveAuxVars.card + 20 ≤ 8 * S.numPairs + 5 * S.rAct := by
  have hnp : 1 ≤ S.numPairs := S.fullCanonicalU0Aux_one_le_numPairs hdisp hcomp heff hcan
  have hk2 : S.kFree + 2 ≤ d :=
    S.kFree_add_two_le_dim_of_u0Unpaired_impulse_zero hdisp hcomp hnp hcan.2.2.2.2
  have hq0 : S.qHomFree = 0 := (S.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp hcan.1).2
  have hid := S.psiPotential_add_twelve_mul_effDim S.u0AuxVars
  rw [S.eLive_u0AuxVars_eq_card_liveAuxVars, hq0] at hid
  have hkr := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2.2.2.2).2.1
  have heff_decomp := S.kFree_add_rAct_add_numPairs
  refine ⟨hk2, by omega, by omega⟩

/-- **Exact `NOR`/`NAND` Normal Form on Degree-`2` Paired-Paired Quadratic Gates
(`fullCanonicalU0Aux_paired_quad_gate_op_eq`)**:
every quadratic gate `g ∈ S.gateVars` (`anfQuad (S.gates g).op = 1`) reading two degree-`2` paired
variables `u, v ∈ S.pairedVars` satisfies `(S.gates g).op a b = (a + 1) * (b + 1) + γ` (evaluating
to `γ` whenever `a = 1` or `b = 1`, and to `1 + γ` when `a = 0` and `b = 0`). -/
lemma fullCanonicalU0Aux_paired_quad_gate_op_eq {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {g u v : ℕ} (hg : g ∈ S.gateVars) (hquad : anfQuad (S.gates g).op = 1)
    (hl : (S.gates g).left = some u) (hr : (S.gates g).right = some v)
    (hu : u ∈ S.pairedVars) (hv : v ∈ S.pairedVars)
    (hdu : 2 ≤ (S.gateChildren u).card) (hdv : 2 ≤ (S.gateChildren v).card) :
    ∃ γ : ZMod 2, ∀ a b : ZMod 2, (S.gates g).op a b = (a + 1) * (b + 1) + γ := by
  have hgu : g ∈ S.gateChildren u := Finset.mem_filter.mpr ⟨hg, Or.inl hl⟩
  have hgv : g ∈ S.gateChildren v := Finset.mem_filter.mpr ⟨hg, Or.inr hr⟩
  rcases S.fullCanonicalU0Aux_pairedVar_one_annihilates_any_quadratic hdisp hcomp heff hcan
      hu hdu hgu hquad with ⟨γ₁, hγ₁⟩
  rcases S.fullCanonicalU0Aux_pairedVar_one_annihilates_any_quadratic hdisp hcomp heff hcan
      hv hdv hgv hquad with ⟨γ₂, hγ₂⟩
  have h10 : (S.gates g).op 1 0 = γ₁ := (hγ₁ 0 0).1 hl
  have h11 : (S.gates g).op 1 1 = γ₁ := (hγ₁ 0 1).1 hl
  have h11' : (S.gates g).op 1 1 = γ₂ := (hγ₂ 1 0).2 hr
  have h01 : (S.gates g).op 0 1 = γ₁ := by
    have h := (hγ₂ 0 0).2 hr
    rw [← h11', h11] at h; exact h
  have h00 : (S.gates g).op 0 0 = 1 + γ₁ := by
    have hq := hquad
    unfold anfQuad at hq
    rw [h11, h10, h01] at hq
    rcases zmod_two_eq_zero_or_one γ₁ with hγ | hγ <;>
    rcases zmod_two_eq_zero_or_one ((S.gates g).op 0 0) with h0 | h0
    · rw [hγ, h0] at hq; exact absurd hq (by decide)
    · rw [hγ, h0]; decide
    · rw [hγ, h0]; decide
    · rw [hγ, h0] at hq; exact absurd hq (by decide)
  refine ⟨γ₁, fun a b => ?_⟩
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
  rcases zmod_two_eq_zero_or_one b with rfl | rfl <;>
  simp [h00, h01, h10, h11, zmod_two_add_self]

/-- **Semantic Single-Input Gate Exclusion on `IsU0AuxReduced`
(`u0AuxReduced_no_semSingleInputGate`)**:
no gate `g ∈ S.gateVars` in an `IsU0AuxReduced` circuit can semantically equal
`S.evalOpt u target + offset` on `Z(P)` for `target ∈ {none, (S.gates g).left, (S.gates g).right}`
(ruling out constant gates, single-input gates, duplicate-pin gates, and semantic absorption gates). -/
lemma u0AuxReduced_no_semSingleInputGate {n : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hcomp : S.ComputesOnPairs f) (hred : S.IsU0AuxReduced f)
    {g : ℕ} (hg : g ∈ S.gateVars)
    (target : Option ℕ)
    (htarget : target = none ∨ target = (S.gates g).left ∨ target = (S.gates g).right)
    (offset : ZMod 2) :
    ¬ (∀ u : ℕ → ZMod 2, S.inPairZeroSet u →
        S.evalVar u g = S.evalOpt u target + offset) := by
  intro hsem
  rcases S.deleteSingleInputGate_u0AuxVars_psi_step hcomp g hg target htarget offset hsem with
    ⟨hc', hpsi', hmeas'⟩
  exact hred ⟨_, hc', by omega, hmeas'⟩

/-- **`(0, 1)` Pair-Point Annihilation Obstruction Law
(`fullCanonicalU0Aux_pair_point_zero_one_obstruction`)**:
in any `IsFullCanonicalU0Aux` state `S` (`d + 1 ≤ S.effDim`), specializing `p ← 0` and
`r := S.partner p ← 1` (`U_zero = {p}`, `V_const = {r}`, cost `3 + 5 = 8`, valid at `d + 1 ≤ S.effDim`)
annihilates every quadratic gate in `S.gateChildren r` (whenever `2 ≤ (S.gateChildren r).card`)
into `T.semConstGates`, and `IsU0AuxReduced` forces the resulting semantic cone, dead-gate,
auxiliary-collapse, and isolated-parameter credits to be at most `7`. -/
theorem fullCanonicalU0Aux_pair_point_zero_one_obstruction {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    let r := S.partner p
    ∃ (T S' : FairSemiCircuit n) (D : Finset ℕ),
      let K := T.semConstGates
      let K_all := K ∪ S.specPinGates {p} {r} ∪ K.biUnion S.gateChildren
      T.ComputesOnPairs f ∧
      T.effDim + 1 = S.effDim ∧
      T.gateVars = S.gateVars ∧
      T.output.wire = S.output.wire ∧
      S.specBothNoneGates {p} {r} ⊆ K ∧
      (2 ≤ (S.gateChildren r).card →
        (S.gateChildren r).filter (fun g => anfQuad (S.gates g).op = 1) ⊆ K) ∧
      D ⊆ S.gateVars \ K ∧
      (∀ u ∈ S.gateVars \ K, S.output.wire ≠ some u → S.gateChildren u ⊆ K ∪ D → u ∈ D) ∧
      ∀ (A_iso I_iso : Finset ℕ),
        A_iso ⊆ S.liveAuxVars \ S.specZeroAux {p} {r} →
        (∀ a ∈ A_iso, S.gateChildren a ⊆ K ∪ D) →
        I_iso ⊆ S.activeUnpairedParams →
        (∀ v ∈ I_iso, S.gateChildren v ⊆ K ∪ D) →
        (K_all ∪ D).card +
          (S.specZeroAux {p} {r}).card +
          A_iso.card +
          (7 * I_iso.card - 6 * S.aliasRankRemOn {p} {r} A_iso I_iso) +
          4 * S'.qHomFree ≤ 7 := by
  classical
  intro r
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hr_sub : ({r} : Finset ℕ) ⊆ S.activeUnpairedParams ∪ ({p} : Finset ℕ).image S.partner := by
    rw [Finset.singleton_subset_iff, Finset.image_singleton]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self r)
  rcases S.multiSpec_cone_dead_u0AuxVars_psi_bound hdisp hcomp hcan heff
      {p} (Finset.singleton_subset_iff.mpr hp)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; rw [hz]
        exact Finset.notMem_singleton.mpr hr_ne_p)
      {r} hr_sub (by simp; omega) (fun _ => 1)
      ∅ (Finset.empty_subset _) (by intro _ h; simp at h) (by intro _ h; simp at h) with
    ⟨T, S', D, hcT, heffT, hgvT, houtT, ⟨val_T, _, hval_r, hgatesT⟩,
      hboth_K, _, hD_sub, hD_closed, _, _, hlt, hbound⟩
  simp only [Finset.card_singleton, Finset.union_empty] at heffT hboth_K
  have hval_r1 : val_T r = 1 := hval_r r (Finset.mem_singleton_self r)
  have hr_mem_W : r ∈ S.specNoneWires {p} {r} := by
    unfold specNoneWires; simp
  have hno_none : ∀ g ∈ S.gateVars, (S.gates g).left ≠ none ∧ (S.gates g).right ≠ none :=
    fun g hg => S.u0AuxReduced_no_const_pin hcomp hcan.1 hg
  have hann_K : 2 ≤ (S.gateChildren r).card →
      (S.gateChildren r).filter (fun g => anfQuad (S.gates g).op = 1) ⊆ T.semConstGates := by
    intro hdr2 g hg_f
    rcases Finset.mem_filter.mp hg_f with ⟨hg_ch, hquad⟩
    have hg_gv : g ∈ S.gateVars := (Finset.mem_filter.mp hg_ch).1
    rcases S.fullCanonicalU0Aux_pairedVar_one_annihilates_any_quadratic hdisp hcomp heff hcan
        hr_pv hdr2 hg_ch hquad with ⟨γ, hγ⟩
    have hsp := hgatesT g hg_gv
    refine (T.mem_semConstGates_iff g).mpr ⟨hgvT.symm ▸ hg_gv, γ, fun u _ => ?_⟩
    rw [T.evalVar_gate u (hgvT.symm ▸ hg_gv)]
    rcases (Finset.mem_filter.mp hg_ch).2 with hl_r | hr_r
    · have hln : (T.gates g).left = none :=
        (GateSpecializedFrom.left_eq_none_iff (hno_none g hg_gv).1 hsp).mpr ⟨r, hr_mem_W, hl_r⟩
      rw [hln]
      change (T.gates g).op 0 (T.evalOpt u (T.gates g).right) = γ
      rw [hsp.2.2 0 (T.evalOpt u (T.gates g).right), hl_r]
      simp only [hr_mem_W, ↓reduceIte, zero_add, hval_r1]
      exact (hγ 0 _).1 hl_r
    · have hrn : (T.gates g).right = none :=
        (GateSpecializedFrom.right_eq_none_iff (hno_none g hg_gv).2 hsp).mpr ⟨r, hr_mem_W, hr_r⟩
      rw [hrn]
      change (T.gates g).op (T.evalOpt u (T.gates g).left) 0 = γ
      rw [hsp.2.2 (T.evalOpt u (T.gates g).left) 0, hr_r]
      simp only [hr_mem_W, ↓reduceIte, zero_add, hval_r1]
      exact (hγ _ 0).2 hr_r
  refine ⟨T, S', D, hcT, heffT, hgvT, houtT, hboth_K, hann_K, hD_sub, hD_closed, ?_⟩
  intro A_iso I_iso hA_sub hA_iso hI_sub hI_iso
  have hI_sub' : I_iso ⊆ (S.activeUnpairedParams ∪ ({p} : Finset ℕ).image S.partner) \ {r} := by
    intro v hv
    have hva : v ∈ S.activeUnpairedParams := hI_sub hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hva, ?_⟩
    rw [Finset.mem_singleton]
    intro hvr
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 (hvr ▸ hr_pv)
  rcases hbound A_iso I_iso hA_sub hA_iso hI_sub' hI_iso with
    ⟨hrk_le, S'', hc'', hm'', _, hraw, _⟩
  simp only [Finset.card_singleton] at hraw
  have hm_lt : S''.fullMeasure < S.fullMeasure :=
    hm'' ▸ hlt (Or.inl (Finset.singleton_nonempty p))
  by_contra hgt
  exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩

/-- **`(0, 0)` Pair-Point Zeroing Obstruction Law
(`fullCanonicalU0Aux_pair_point_zero_zero_obstruction`)**:
in any `IsFullCanonicalU0Aux` state `S` (`d + 1 ≤ S.effDim`), specializing `p ← 0` and
`r := S.partner p ← 0` (`U_zero = {p}`, `V_const = {r}`, `val_V = 0`, cost `3 + 5 = 8`, valid at
`d + 1 ≤ S.effDim`) forces the resulting semantic cone, dead-gate, auxiliary-collapse, and
isolated-parameter credits to be at most `7`. -/
theorem fullCanonicalU0Aux_pair_point_zero_zero_obstruction {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    {p : ℕ} (hp : p ∈ S.pairedVars) :
    let r := S.partner p
    ∃ (T S' : FairSemiCircuit n) (D : Finset ℕ),
      let K := T.semConstGates
      let K_all := K ∪ S.specPinGates {p} {r} ∪ K.biUnion S.gateChildren
      T.ComputesOnPairs f ∧
      T.effDim + 1 = S.effDim ∧
      T.gateVars = S.gateVars ∧
      T.output.wire = S.output.wire ∧
      S.specBothNoneGates {p} {r} ⊆ K ∧
      D ⊆ S.gateVars \ K ∧
      (∀ u ∈ S.gateVars \ K, S.output.wire ≠ some u → S.gateChildren u ⊆ K ∪ D → u ∈ D) ∧
      ∀ (A_iso I_iso : Finset ℕ),
        A_iso ⊆ S.liveAuxVars \ S.specZeroAux {p} {r} →
        (∀ a ∈ A_iso, S.gateChildren a ⊆ K ∪ D) →
        I_iso ⊆ S.activeUnpairedParams →
        (∀ v ∈ I_iso, S.gateChildren v ⊆ K ∪ D) →
        (K_all ∪ D).card +
          (S.specZeroAux {p} {r}).card +
          A_iso.card +
          (7 * I_iso.card - 6 * S.aliasRankRemOn {p} {r} A_iso I_iso) +
          4 * S'.qHomFree ≤ 7 := by
  classical
  intro r
  have hr_pv : r ∈ S.pairedVars := S.partner_mem p hp
  have hr_ne_p : r ≠ p := S.partner_ne p hp
  have hr_sub : ({r} : Finset ℕ) ⊆ S.activeUnpairedParams ∪ ({p} : Finset ℕ).image S.partner := by
    rw [Finset.singleton_subset_iff, Finset.image_singleton]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self r)
  rcases S.multiSpec_cone_dead_u0AuxVars_psi_bound hdisp hcomp hcan heff
      {p} (Finset.singleton_subset_iff.mpr hp)
      (fun z hz => by
        rw [Finset.mem_singleton] at hz; rw [hz]
        exact Finset.notMem_singleton.mpr hr_ne_p)
      {r} hr_sub (by simp; omega) (fun _ => 0)
      ∅ (Finset.empty_subset _) (by intro _ h; simp at h) (by intro _ h; simp at h) with
    ⟨T, S', D, hcT, heffT, hgvT, houtT, _,
      hboth_K, _, hD_sub, hD_closed, _, _, hlt, hbound⟩
  simp only [Finset.card_singleton, Finset.union_empty] at heffT hboth_K
  refine ⟨T, S', D, hcT, heffT, hgvT, houtT, hboth_K, hD_sub, hD_closed, ?_⟩
  intro A_iso I_iso hA_sub hA_iso hI_sub hI_iso
  have hI_sub' : I_iso ⊆ (S.activeUnpairedParams ∪ ({p} : Finset ℕ).image S.partner) \ {r} := by
    intro v hv
    have hva : v ∈ S.activeUnpairedParams := hI_sub hv
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hva, ?_⟩
    rw [Finset.mem_singleton]
    intro hvr
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hva).1).2 (hvr ▸ hr_pv)
  rcases hbound A_iso I_iso hA_sub hA_iso hI_sub' hI_iso with
    ⟨_, S'', hc'', hm'', _, hraw, _⟩
  simp only [Finset.card_singleton] at hraw
  have hm_lt : S''.fullMeasure < S.fullMeasure :=
    hm'' ▸ hlt (Or.inl (Finset.singleton_nonempty p))
  by_contra hgt
  exact hcan.1 ⟨S'', hc'', by omega, hm_lt⟩

/-- **27-PointAdditive-Sidon Pigeonhole Lower Bound `S.kFree + 3 ≤ d` for `3 ≤ S.numPairs`
(`kFree_add_three_le_dim_of_u0Unpaired_impulse_zero`)**:
when `3 ≤ S.numPairs` and `M_{A_live, P_{u_0}} = 0`, the `3³ = 27` points of `Z(P)` on three
disjoint pairs contain at least `14` points with identical `S.eval` value; since `C(14, 2) = 91 > 64`,
two distinct `2`-subsets share the same `𝔽₂⁶` pair-sum, yielding four distinct points
`{a, b, c, a + (b + a) + (c + a)} ⊆ Z(P)` spanning a `2`-dimensional monochromatic affine plane
that combines with `S.u0UnpairedParams` to force `S.kFree + 3 ≤ d`. -/
lemma kFree_add_three_le_dim_of_u0Unpaired_impulse_zero {n d : ℕ}
    (S : FairSemiCircuit n) {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (hnp : 3 ≤ S.numPairs)
    (hM0 : ∀ a ∈ S.liveAuxVars, ∀ x ∈ S.u0UnpairedParams, S.wireImpulse a x = 0) :
    S.kFree + 3 ≤ d := by
  classical
  have hk2 : S.kFree + 2 ≤ d :=
    S.kFree_add_two_le_dim_of_u0Unpaired_impulse_zero hdisp hcomp (by omega) hM0
  have hd2 : 2 ≤ d := by omega
  have hk_eq := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hM0).2.1
  by_contra hnot
  have hd_sub2 : d - 2 ≤ S.u0UnpairedParams.card := by omega
  -- Extract 3 distinct half-pairs p₀, p₁, p₂ ∈ S.halfPairs
  rcases Finset.exists_subset_card_eq (show 3 ≤ S.halfPairs.card by simpa [numPairs] using hnp) with
    ⟨H₃, hH₃_sub, hH₃_card⟩
  let eqH : Fin 3 ≃ H₃ := (Fintype.equivFinOfCardEq (by simp [hH₃_card])).symm
  let pVec : Fin 3 → ℕ := fun k => (eqH k).1
  let rVec : Fin 3 → ℕ := fun k => S.partner (pVec k)
  have hp_half : ∀ k : Fin 3, pVec k ∈ S.halfPairs := fun k => hH₃_sub (eqH k).2
  have hp_pv : ∀ k : Fin 3, pVec k ∈ S.pairedVars := fun k => (Finset.mem_filter.mp (hp_half k)).1
  have hp_lt_r : ∀ k : Fin 3, pVec k < rVec k := fun k => (Finset.mem_filter.mp (hp_half k)).2
  have hr_pv : ∀ k : Fin 3, rVec k ∈ S.pairedVars := fun k => S.partner_mem (pVec k) (hp_pv k)
  have hp_inj : Function.Injective pVec := by
    intro k₁ k₂ hEq
    exact eqH.injective (Subtype.ext hEq)
  have hr_inj : Function.Injective rVec := by
    intro k₁ k₂ hEq
    have h1 := congrArg S.partner hEq
    rw [S.partner_invol (pVec k₁) (hp_pv k₁), S.partner_invol (pVec k₂) (hp_pv k₂)] at h1
    exact hp_inj h1
  have hp_ne_r : ∀ k₁ k₂ : Fin 3, pVec k₁ ≠ rVec k₂ := by
    intro k₁ k₂ hEq
    have hlt1 : pVec k₁ < rVec k₁ := hp_lt_r k₁
    have hlt2 : pVec k₂ < rVec k₂ := hp_lt_r k₂
    have hr1 : rVec k₁ = pVec k₂ := by
      dsimp [rVec] at hEq ⊢
      rw [hEq, S.partner_invol (pVec k₂) (hp_pv k₂)]
    omega
  let bitP : Fin 3 → ZMod 2 := ![0, 1, 0]
  let bitR : Fin 3 → ZMod 2 := ![0, 0, 1]
  have hbit_mul : ∀ c : Fin 3, bitP c * bitR c = 0 := by
    intro c; fin_cases c <;> decide
  have hbit_inj : ∀ c₁ c₂ : Fin 3, bitP c₁ = bitP c₂ → bitR c₁ = bitR c₂ → c₁ = c₂ := by
    intro c₁ c₂ h1 h2; fin_cases c₁ <;> fin_cases c₂ <;> simp_all [bitP, bitR]
  let pt : (Fin 3 → Fin 3) → (ℕ → ZMod 2) := fun τ q =>
    (∑ k : Fin 3, if q = pVec k then bitP (τ k) else 0) +
    (∑ k : Fin 3, if q = rVec k then bitR (τ k) else 0)
  have hpt_p : ∀ (τ : Fin 3 → Fin 3) (k : Fin 3), pt τ (pVec k) = bitP (τ k) := by
    intro τ k
    dsimp [pt]
    rw [Finset.sum_eq_single k
          (fun j _ hjk => by have hne : pVec k ≠ pVec j := fun h => hjk (hp_inj h.symm); simp [hne])
          (fun h => (h (Finset.mem_univ k)).elim),
        Finset.sum_eq_zero (fun j _ => by have hne := hp_ne_r k j; simp [hne])]
    simp
  have hpt_r : ∀ (τ : Fin 3 → Fin 3) (k : Fin 3), pt τ (rVec k) = bitR (τ k) := by
    intro τ k
    dsimp [pt]
    rw [Finset.sum_eq_zero (fun j _ => by have hne : rVec k ≠ pVec j := fun h => hp_ne_r j k h.symm; simp [hne]),
        zero_add,
        Finset.sum_eq_single k
          (fun j _ hjk => by have hne : rVec k ≠ rVec j := fun h => hjk (hr_inj h.symm); simp [hne])
          (fun h => (h (Finset.mem_univ k)).elim)]
    simp
  have hpt_out : ∀ (τ : Fin 3 → Fin 3) (q : ℕ),
      (∀ k, q ≠ pVec k) → (∀ k, q ≠ rVec k) → pt τ q = 0 := by
    intro τ q hnp_q hnr_q
    dsimp [pt]
    rw [Finset.sum_eq_zero (fun k _ => by have hne := hnp_q k; simp [hne]),
        Finset.sum_eq_zero (fun k _ => by have hne := hnr_q k; simp [hne]), add_zero]
  have hpt_inj : Function.Injective pt := by
    intro τ₁ τ₂ hEq
    funext k
    have h1 := congrFun hEq (pVec k)
    have h2 := congrFun hEq (rVec k)
    rw [hpt_p, hpt_p] at h1
    rw [hpt_r, hpt_r] at h2
    exact hbit_inj (τ₁ k) (τ₂ k) h1 h2
  have hpt_supp : ∀ (τ : Fin 3 → Fin 3) (q : ℕ), q ∉ S.params → pt τ q = 0 := by
    intro τ q hq
    exact hpt_out τ q
      (fun k h => hq (h ▸ S.paired_sub (hp_pv k)))
      (fun k h => hq (h ▸ S.paired_sub (hr_pv k)))
  have hpt_z : ∀ τ : Fin 3 → Fin 3, S.inPairZeroSet (pt τ) := by
    intro τ p hp
    by_cases hexP : ∃ k : Fin 3, p = pVec k
    · rcases hexP with ⟨k, rfl⟩
      change pt τ (pVec k) * pt τ (rVec k) = 0
      rw [hpt_p, hpt_r]; exact hbit_mul (τ k)
    · by_cases hexR : ∃ k : Fin 3, p = rVec k
      · rcases hexR with ⟨k, rfl⟩
        have hpart_r : S.partner (rVec k) = pVec k := S.partner_invol (pVec k) (hp_pv k)
        rw [hpart_r, hpt_r, hpt_p, mul_comm]; exact hbit_mul (τ k)
      · push Not at hexP hexR
        rw [hpt_out τ p hexP hexR, zero_mul]
  -- Pigeonhole on 27 points -> monochromatic subset A of size >= 14
  let U₂₇ : Finset (Fin 3 → Fin 3) := Finset.univ
  have hU₂₇_card : U₂₇.card = 27 := by simp [U₂₇]
  let A_zero_ev := U₂₇.filter (fun τ => S.eval (pt τ) = 0)
  let A_one_ev := U₂₇.filter (fun τ => S.eval (pt τ) ≠ 0)
  have hsum_27 : A_zero_ev.card + A_one_ev.card = 27 := by
    have h := Finset.card_filter_add_card_filter_not (s := U₂₇)
      (fun τ => S.eval (pt τ) = 0)
    simpa [A_zero_ev, A_one_ev, hU₂₇_card] using h
  have hex_mono : ∃ (A : Finset (Fin 3 → Fin 3)) (val₀ : ZMod 2),
      14 ≤ A.card ∧ ∀ τ ∈ A, S.eval (pt τ) = val₀ := by
    by_cases h14 : 14 ≤ A_zero_ev.card
    · exact ⟨A_zero_ev, 0, h14, fun τ hτ => (Finset.mem_filter.mp hτ).2⟩
    · refine ⟨A_one_ev, 1, by omega, fun τ hτ => ?_⟩
      have hne0 := (Finset.mem_filter.mp hτ).2
      rcases zmod_two_eq_zero_or_one (S.eval (pt τ)) with h0 | h1
      · exact (hne0 h0).elim
      · exact h1
  rcases hex_mono with ⟨A, val₀, hA_ge14, hA_eval⟩
  rcases Finset.exists_subset_card_eq hA_ge14 with ⟨A₀, hA₀_sub, hA₀_card⟩
  let P₂ : Finset (Finset (Fin 3 → Fin 3)) := A₀.powersetCard 2
  have hP₂_card : P₂.card = 91 := by
    rw [Finset.card_powersetCard, hA₀_card]; decide
  let enc : Finset (Fin 3 → Fin 3) → (Fin 3 → ZMod 2 × ZMod 2) :=
    fun s k => (∑ τ ∈ s, bitP (τ k), ∑ τ ∈ s, bitR (τ k))
  have hcod_card : (Finset.univ : Finset (Fin 3 → ZMod 2 × ZMod 2)).card = 64 := by
    rw [Finset.card_univ]; simp
  have hlt_64_91 : (Finset.univ : Finset (Fin 3 → ZMod 2 × ZMod 2)).card < P₂.card := by
    rw [hcod_card, hP₂_card]; omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_64_91
      (fun s _ => Finset.mem_univ (enc s)) with
    ⟨s₁, hs₁, s₂, hs₂, hs_ne, henc_eq⟩
  rcases Finset.mem_powersetCard.mp hs₁ with ⟨hs₁_sub, hs₁_card⟩
  rcases Finset.mem_powersetCard.mp hs₂ with ⟨hs₂_sub, hs₂_card⟩
  rcases Finset.card_eq_two.mp hs₁_card with ⟨τa, τb, hne_ab, rfl⟩
  rcases Finset.card_eq_two.mp hs₂_card with ⟨τc, τd, hne_cd, rfl⟩
  have hτa_A : τa ∈ A := hA₀_sub (hs₁_sub (Finset.mem_insert_self τa {τb}))
  have hτb_A : τb ∈ A := hA₀_sub (hs₁_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self τb)))
  have hτc_A : τc ∈ A := hA₀_sub (hs₂_sub (Finset.mem_insert_self τc {τd}))
  have hτd_A : τd ∈ A := hA₀_sub (hs₂_sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self τd)))
  let a := pt τa
  let b := pt τb
  let c := pt τc
  let d_pt := pt τd
  have hsum_eq : ∀ q : ℕ, a q + b q = c q + d_pt q := by
    intro q
    by_cases hexP : ∃ k : Fin 3, q = pVec k
    · rcases hexP with ⟨k, rfl⟩
      have hk := congrArg Prod.fst (congrFun henc_eq k)
      simp only [enc, Finset.sum_pair hne_ab, Finset.sum_pair hne_cd] at hk
      simpa [a, b, c, d_pt, hpt_p] using hk
    · by_cases hexR : ∃ k : Fin 3, q = rVec k
      · rcases hexR with ⟨k, rfl⟩
        have hk := congrArg Prod.snd (congrFun henc_eq k)
        simp only [enc, Finset.sum_pair hne_ab, Finset.sum_pair hne_cd] at hk
        simpa [a, b, c, d_pt, hpt_r] using hk
      · push Not at hexP hexR
        simp [a, b, c, d_pt, hpt_out _ q hexP hexR]
  have ha_ne_b : a ≠ b := fun h => hne_ab (hpt_inj h)
  have ha_ne_c : a ≠ c := by
    intro h
    have hτac : τa = τc := hpt_inj h
    have hbd : b = d_pt := by
      ext q
      have hsq := hsum_eq q
      rw [h] at hsq
      exact add_left_cancel hsq
    have hτbd : τb = τd := hpt_inj hbd
    exact hs_ne (by rw [hτac, hτbd])
  have hb_ne_c_or_ne : b ≠ c := by
    intro h
    have hτbc : τb = τc := hpt_inj h
    have had : a = d_pt := by
      ext q
      have hsq := hsum_eq q
      rw [← h, add_comm (a q) (b q)] at hsq
      exact add_left_cancel hsq
    have hτad : τa = τd := hpt_inj had
    apply hs_ne
    rw [hτad, hτbc, Finset.pair_comm]
  -- Build d-dimensional affine map combining {a, b, c, d_pt} with D ⊆ S.u0UnpairedParams
  rcases Finset.exists_subset_card_eq hd_sub2 with ⟨D, hD_sub, hD_card⟩
  have hD_par : D ⊆ S.params := fun q hq =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hq)).1).1
  have hD_npv : ∀ p ∈ S.pairedVars, p ∉ D := fun p hp hpD =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hD_sub hpD)).1).2 hp
  have hpt_zero_on_D : ∀ (τ : Fin 3 → Fin 3) (q : ℕ), q ∈ D → pt τ q = 0 := by
    intro τ q hqD
    exact hpt_out τ q
      (fun k h => hD_npv (pVec k) (hp_pv k) (h ▸ hqD))
      (fun k h => hD_npv (rVec k) (hr_pv k) (h ▸ hqD))
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀_ne_i₁ : i₀ ≠ i₁ := by intro h; injection h with h'; omega
  let S_idx : Finset (Fin d) := (Finset.univ.erase i₀).erase i₁
  have hS_card : S_idx.card = d - 2 := by
    have hi₁_mem : i₁ ∈ (Finset.univ : Finset (Fin d)).erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₀_ne_i₁.symm, Finset.mem_univ i₁⟩
    rw [Finset.card_erase_of_mem hi₁_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
    omega
  let equivD : S_idx ≃ D := Fintype.equivOfCardEq (by simp [hS_card, hD_card])
  let M : (Fin d → ZMod 2) →ₗ[ZMod 2] (ℕ → ZMod 2) :=
    { toFun := fun w q =>
        w i₀ * (b q + a q) + w i₁ * (c q + a q) +
        if hq : q ∈ D then w (equivD.symm ⟨q, hq⟩).1 else 0
      map_add' := fun wa wb => by
        ext q; by_cases hq : q ∈ D <;> simp [hq] <;> ring
      map_smul' := fun r w => by
        ext q; by_cases hq : q ∈ D <;> simp [hq] <;> ring }
  have hM_supp : ∀ (w : Fin d → ZMod 2) (q : ℕ), q ∉ S.params → M w q = 0 := by
    intro w q hq
    have hqD : q ∉ D := fun h => hq (hD_par h)
    simp [M, hqD, a, b, c, hpt_supp _ q hq]
  have hMinj : Function.Injective M := by
    intro wa wb hEq
    have h01 : wa i₀ = wb i₀ ∧ wa i₁ = wb i₁ := by
      by_contra hnot01
      let δ0 : ZMod 2 := wa i₀ + wb i₀
      let δ1 : ZMod 2 := wa i₁ + wb i₁
      have hlin0 : ∀ q : ℕ, δ0 * (b q + a q) + δ1 * (c q + a q) = 0 := by
        intro q
        by_cases hqD : q ∈ D
        · simp [a, b, c, hpt_zero_on_D _ q hqD]
        · have hq := congrFun hEq q
          simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hqD, ↓reduceDIte, add_zero] at hq
          have hsub : (wa i₀ * (b q + a q) + wa i₁ * (c q + a q)) +
              (wb i₀ * (b q + a q) + wb i₁ * (c q + a q)) = 0 := by
            rw [hq, zmod_two_add_self]
          dsimp [δ0, δ1]
          have hrng : (wa i₀ + wb i₀) * (b q + a q) + (wa i₁ + wb i₁) * (c q + a q) =
              (wa i₀ * (b q + a q) + wa i₁ * (c q + a q)) +
              (wb i₀ * (b q + a q) + wb i₁ * (c q + a q)) := by ring
          rw [hrng, hsub]
      have hxy_eq : ∀ x y : ZMod 2, x + y = 0 → x = y := by
        intro x y h
        rcases zmod_two_eq_zero_or_one x with rfl | rfl <;>
        rcases zmod_two_eq_zero_or_one y with rfl | rfl <;>
        first | rfl | exact absurd h (by decide)
      rcases zmod_two_eq_zero_or_one δ0 with hδ0 | hδ0 <;>
      rcases zmod_two_eq_zero_or_one δ1 with hδ1 | hδ1
      · exact hnot01 ⟨hxy_eq _ _ hδ0, hxy_eq _ _ hδ1⟩
      · apply ha_ne_c
        ext q
        have hq := hlin0 q
        rw [hδ0, hδ1, zero_mul, one_mul, zero_add] at hq
        exact (hxy_eq _ _ hq).symm
      · apply ha_ne_b
        ext q
        have hq := hlin0 q
        rw [hδ0, hδ1, one_mul, zero_mul, add_zero] at hq
        exact (hxy_eq _ _ hq).symm
      · apply hb_ne_c_or_ne
        ext q
        have hq := hlin0 q
        rw [hδ0, hδ1, one_mul, one_mul] at hq
        have hbc : b q + c q = (b q + a q) + (c q + a q) := by
          have hr : (b q + a q) + (c q + a q) = b q + c q + (a q + a q) := by ring
          rw [hr, zmod_two_add_self, add_zero]
        rw [← hbc] at hq
        exact hxy_eq _ _ hq
    ext j
    by_cases hj0 : j = i₀
    · exact hj0 ▸ h01.1
    · by_cases hj1 : j = i₁
      · exact hj1 ▸ h01.2
      · have hj_mem : j ∈ S_idx :=
          Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
        let qv := equivD ⟨j, hj_mem⟩
        have hqD : qv.1 ∈ D := qv.2
        have h1 := congrFun hEq qv.1
        have ha0 : a qv.1 = 0 := hpt_zero_on_D τa qv.1 hqD
        have hb0 : b qv.1 = 0 := hpt_zero_on_D τb qv.1 hqD
        have hc0 : c qv.1 = 0 := hpt_zero_on_D τc qv.1 hqD
        have hsym : (equivD.symm ⟨qv.1, hqD⟩).1 = j := by
          have heq_sub : equivD.symm qv = ⟨j, hj_mem⟩ := equivD.symm_apply_apply ⟨j, hj_mem⟩
          exact congrArg Subtype.val heq_sub
        change M wa qv.1 = M wb qv.1 at h1
        simp only [M, LinearMap.coe_mk, AddHom.coe_mk, ha0, hb0, hc0, add_zero, mul_zero,
          zero_add, hqD, ↓reduceDIte, hsym] at h1
        exact h1
  have hd_pt_eq : ∀ q : ℕ, d_pt q = a q + (b q + a q) + (c q + a q) := by
    intro q
    have hsq := hsum_eq q
    have h1 : c q + d_pt q = a q + b q := hsq.symm
    have h2 : d_pt q = c q + c q + d_pt q := by rw [zmod_two_add_self, zero_add]
    have h3 : c q + c q + d_pt q = c q + (c q + d_pt q) := by ring
    rw [h2, h3, h1]
    have h4 : a q + (b q + a q) + (c q + a q) = c q + (a q + b q) + (a q + a q) + (a q) - a q := by ring
    rw [h4, zmod_two_add_self]; ring
  have hval_not_D : ∀ (w : Fin d → ZMod 2) (q : ℕ), q ∉ D →
      (a + M w) q =
        if w i₀ = 0 then (if w i₁ = 0 then a q else c q)
        else (if w i₁ = 0 then b q else d_pt q) := by
    intro w q hqD
    change a q + M w q = _
    simp only [M, LinearMap.coe_mk, AddHom.coe_mk, hqD, ↓reduceDIte, add_zero]
    rcases zmod_two_eq_zero_or_one (w i₀) with hw0 | hw0 <;>
    rcases zmod_two_eq_zero_or_one (w i₁) with hw1 | hw1
    · simp [hw0, hw1]
    · simp only [hw0, hw1, zero_mul, one_mul, zero_add, one_ne_zero, ↓reduceIte]
      have hc1 : a q + (c q + a q) = c q + (a q + a q) := by ring
      rw [hc1, zmod_two_add_self, add_zero]
    · simp only [hw0, hw1, one_mul, zero_mul, add_zero, one_ne_zero, ↓reduceIte]
      have hb1 : a q + (b q + a q) = b q + (a q + a q) := by ring
      rw [hb1, zmod_two_add_self, add_zero]
    · simp only [hw0, hw1, one_mul, one_ne_zero, ↓reduceIte]
      rw [hd_pt_eq q]; ring
  exact S.false_of_constant_on_param_subspace hdisp hcomp a M (hpt_supp τa) hM_supp hMinj
    (fun w p hp => by
      have hpD : p ∉ D := hD_npv p hp
      have hrD : S.partner p ∉ D := hD_npv (S.partner p) (S.partner_mem p hp)
      rw [hval_not_D w p hpD, hval_not_D w (S.partner p) hrD]
      by_cases hw0 : w i₀ = 0 <;> by_cases hw1 : w i₁ = 0 <;>
      simp [hw0, hw1, a, b, c, d_pt, hpt_z _ p hp])
    val₀
    (fun w => by
      rcases zmod_two_eq_zero_or_one (w i₀) with hw0 | hw0 <;>
      rcases zmod_two_eq_zero_or_one (w i₁) with hw1 | hw1
      · rw [← hA_eval τa hτa_A]
        apply S.eval_eq_of_eq_outside_u0Unpaired hM0
        intro q hq; rw [hval_not_D w q (fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h))]
        simp [hw0, hw1, a]
      · rw [← hA_eval τc hτc_A]
        apply S.eval_eq_of_eq_outside_u0Unpaired hM0
        intro q hq; rw [hval_not_D w q (fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h))]
        simp [hw0, hw1, c]
      · rw [← hA_eval τb hτb_A]
        apply S.eval_eq_of_eq_outside_u0Unpaired hM0
        intro q hq; rw [hval_not_D w q (fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h))]
        simp [hw0, hw1, b]
      · rw [← hA_eval τd hτd_A]
        apply S.eval_eq_of_eq_outside_u0Unpaired hM0
        intro q hq; rw [hval_not_D w q (fun h => (Finset.mem_sdiff.mp hq).2 (hD_sub h))]
        simp [hw0, hw1, d_pt])

/-- **Upgraded `+32` Global Budget for `3 ≤ S.numPairs` in `IsFullCanonicalU0Aux`
(`fullCanonicalU0Aux_plus32_global_budget_le`)**:
when `3 ≤ S.numPairs`, `S.kFree + 3 ≤ d` upgrades the global budget from `+ 20` to `+ 32`
(`S.gateVars.card + S.liveAuxVars.card + 32 ≤ 8 * S.numPairs + 5 * S.rAct`), immediately
eliminating all `(S.rAct = 0, S.numPairs ≤ 4)` profiles (forcing `5 ≤ S.numPairs` whenever
`S.rAct = 0`). -/
theorem fullCanonicalU0Aux_plus32_global_budget_le {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (_heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    (hpsi_lt : S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5)
    (hnp3 : 3 ≤ S.numPairs) :
    S.kFree + 3 ≤ d ∧
    S.gateVars.card + S.liveAuxVars.card + 32 ≤ 8 * S.numPairs + 5 * S.rAct := by
  have hk3 : S.kFree + 3 ≤ d :=
    S.kFree_add_three_le_dim_of_u0Unpaired_impulse_zero hdisp hcomp hnp3 hcan.2.2.2.2
  have hq0 : S.qHomFree = 0 := (S.u0AuxReduced_homFreeHalfPairs_eq_empty hcomp hcan.1).2
  have hid := S.psiPotential_add_twelve_mul_effDim S.u0AuxVars
  rw [S.eLive_u0AuxVars_eq_card_liveAuxVars, hq0] at hid
  have hkr := (S.rk0_kFree_rAct_of_u0Unpaired_impulse_zero hcan.2.2.2.2).2.1
  have heff_decomp := S.kFree_add_rAct_add_numPairs
  exact ⟨hk3, by omega⟩

/-- In any `IsFullCanonicalU0Aux` counterexample state `S` with `S.rAct = 0`, at least `5` pairs
must remain (`5 ≤ S.numPairs`). -/
theorem fullCanonicalU0Aux_five_le_numPairs_of_rAct_zero {n d : ℕ} (S : FairSemiCircuit n)
    {f : (Fin n → ZMod 2) → ZMod 2}
    (hdisp : IsAffineDisperser d f) (hcomp : S.ComputesOnPairs f)
    (heff : d + 1 ≤ S.effDim) (hcan : S.IsFullCanonicalU0Aux f)
    (hpsi_lt : S.psiPotential S.u0AuxVars < -12 * (d : ℤ) + 5)
    (hr0 : S.rAct = 0) :
    5 ≤ S.numPairs := by
  have h20 := (S.fullCanonicalU0Aux_strong_global_budget_le hdisp hcomp heff hcan hpsi_lt).2.2
  have hnp3 : 3 ≤ S.numPairs := by omega
  have h32 := (S.fullCanonicalU0Aux_plus32_global_budget_le hdisp hcomp heff hcan hpsi_lt hnp3).2
  rcases S.output_is_nonminimal_gate_of_computes_affineDisperser hdisp hcomp heff with
    ⟨wOut, hwOut_gv, _, _⟩
  have hg1 : 1 ≤ S.gateVars.card := Finset.card_pos.mpr ⟨wOut, hwOut_gv⟩
  omega

end FairSemiCircuit

end TruthMines.PvsNPCircuitReductions
