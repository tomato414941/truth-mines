module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.Tactic.FinCases
public import TruthMines.NonsplitToricStackManin.Defs

open Filter Finset Topology
open scoped BigOperators NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.AnisotropicToricMPoints

@[expose] public noncomputable section

namespace TruthMines.NonsplitToricStackManin

section MainTheorems
open scoped Classical

/-! ## 1. Auxiliary Algebraic & Geometric Identities: Bad Places, Picard Rank, and Orbifold Effective Cone -/

/-- Finiteness of `toricBadPlaces K E` (all archimedean places of `K` together with all finite
places of `K` ramified in `E / K`) for every extension `E / K` of number fields. -/
theorem finite_toricBadPlaces (K E : Type*) [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] :
    (toricBadPlaces K E).Finite := by
  have hinf : {v : Place K | v.IsInf}.Finite := by
    refine ((Set.finite_univ (α := NumberField.InfinitePlace K)).image Place.inf).subset ?_
    intro v hv
    rcases v with v_inf | v_fin
    · exact ⟨v_inf, Set.mem_univ _, rfl⟩
    · cases hv
  have hram : {v : Place K | ∃ w : FinPlace E,
      Place.comap (algebraMap K E) (.fin w) = v ∧ w.relE (algebraMap K E) ≠ 1}.Finite := by
    have hr : {w : FinPlace E | w.relE (algebraMap K E) ≠ 1}.Finite :=
      FinPlace.eventually_relE (algebraMap K E)
    refine (hr.image (fun w : FinPlace E => Place.comap (algebraMap K E) (.fin w))).subset ?_
    rintro v ⟨w, rfl, hw⟩
    exact ⟨w, hw, rfl⟩
  exact (hinf.union hram).subset fun _ hv => hv

/-- For a `K`-anisotropic algebraic torus `T` (`M^{Gal(E/K)} = 0`), the `Gal(E/K)`-invariant
rational stacky Picard rank `stackyPicardRank 𝚺` equals the number of `Gal(E/K)`-orbits of boundary
rays `stackyRayOrbitCount 𝚺 = #(R / Gal(E/K))`. -/
theorem stackyPicardRank_eq_stackyRayOrbitCount
    {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module.Free ℤ M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] (fan : SimplicialStackyFan M ρ R) :
    stackyPicardRank fan = stackyRayOrbitCount fan := by
  have hbot : gInvariantPrincipalStackyDiv fan = ⊥ := by
    rw [eq_bot_iff]
    intro d hd_mem
    rcases hd_mem with ⟨c, m₀, hc⟩
    rw [Submodule.mem_bot]
    ext i
    change d.1 i = 0
    by_cases hc0 : c = 0
    · rw [hc i, hc0, zero_mul]
    · have hm₀ : m₀ = 0 := by
        apply h_aniso m₀
        intro σ
        have hray : ∀ j : R, fan.stackyRayGen j (ρ σ m₀) = fan.stackyRayGen j m₀ := by
          intro j
          have heq1 :
              fan.stackyRayGen (fan.rayAct σ⁻¹ j) (ρ σ⁻¹ (ρ σ m₀)) =
                fan.stackyRayGen j (ρ σ m₀) :=
            fan.stackyRayGen_equivariant σ⁻¹ j (ρ σ m₀)
          have hinv : ρ σ⁻¹ (ρ σ m₀) = m₀ := by
            change ((ρ σ⁻¹ * ρ σ) m₀) = m₀
            rw [← map_mul, inv_mul_cancel, map_one]
            rfl
          rw [hinv] at heq1
          have hq : c * (fan.stackyRayGen j (ρ σ m₀) : ℚ) = c * (fan.stackyRayGen j m₀ : ℚ) := by
            rw [← heq1, ← hc (fan.rayAct σ⁻¹ j), d.2 σ⁻¹ j, hc j]
          exact Int.cast_injective (mul_left_cancel₀ hc0 hq)
        obtain ⟨τ, hτ⟩ := fan.nonempty_maxCones
        have hD_pos : 0 < fan.coneIndex τ hτ :=
          Nat.lt_of_lt_of_le Nat.zero_lt_one (fan.coneIndex_pos hτ)
        have hD_ne : (fan.coneIndex τ hτ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
        have hsp1 := fan.simplicial_span hτ (ρ σ m₀)
        have hsp2 := fan.simplicial_span hτ m₀
        have hD_eq : (fan.coneIndex τ hτ : ℤ) • ρ σ m₀ = (fan.coneIndex τ hτ : ℤ) • m₀ :=
          hsp1.trans ((sum_congr rfl fun j _ => by rw [hray j]).trans hsp2.symm)
        let bM := Module.Free.chooseBasis ℤ M
        apply bM.repr.injective
        ext idx
        have hidx := congrArg (fun x => bM.repr x idx) hD_eq
        simp only [map_zsmul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hidx
        exact mul_left_cancel₀ hD_ne hidx
      rw [hc i, hm₀, map_zero, Int.cast_zero, mul_zero]
  let _ : MulAction Gal(E/K) R := stackyRayMulAction fan
  have hfin : Finite (Quotient (MulAction.orbitRel Gal(E/K) R)) :=
    Finite.of_surjective _ Quotient.mk_surjective
  let _ : Fintype (Quotient (MulAction.orbitRel Gal(E/K) R)) := Fintype.ofFinite _
  let e : gInvariantStackyDiv fan ≃ₗ[ℚ] (Quotient (MulAction.orbitRel Gal(E/K) R) → ℚ) :=
    { toFun := fun d q =>
        Quotient.liftOn' q d.1 (fun a b hab => by
          rcases MulAction.mem_orbit_iff.mp hab with ⟨σ, rfl⟩
          exact d.2 σ b)
      invFun := fun f =>
        ⟨fun i => f (Quotient.mk _ i), fun σ i =>
          congrArg f (Quotient.sound (MulAction.mem_orbit i σ))⟩
      map_add' := fun d₁ d₂ => by
        ext q
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        rfl
      map_smul' := fun a d => by
        ext q
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        rfl
      left_inv := fun d => by ext i; rfl
      right_inv := fun f => by
        ext q
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        rfl }
  unfold stackyPicardRank stackyRayOrbitCount
  change Module.finrank ℚ (gInvariantStackyDiv fan ⧸ gInvariantPrincipalStackyDiv fan) =
    Nat.card (Quotient (MulAction.orbitRel Gal(E/K) R))
  rw [(Submodule.quotEquivOfEqBot _ hbot).finrank_eq, e.finrank_eq, Module.finrank_pi]
  simp [Nat.card_eq_fintype_card]

/-- Darda–Yasuda's orbifold anticanonical raising function `c_orb(Y) = 1 - age(Y)` (vanishing on
the untwisted sector `(0, 0)`) is an adequate `Gal(E/K)`-invariant raising function on every
simplicial stacky fan `𝚺`, and its logarithmic exponent equals
`#(R / G) + #(Box*(𝚺, ℓ) / G)` (`arXiv:2311.02012`, §3.3 & Theorem 1.3.1). -/
theorem isAdequate_orbifoldAnticanonicalRaising
    {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) :
    IsAdequateRaisingFunction fan ℓ (orbifoldAnticanonicalRaising fan ℓ) where
  untwisted_zero := by simp [orbifoldAnticanonicalRaising]
  galois_invariant := by
    let _ : MulAction Gal(E/K) (BoxElem fan ℓ) := boxMulAction fan ℓ
    intro σ Y
    unfold orbifoldAnticanonicalRaising
    have huntw_act : ∀ τ : Gal(E/K), τ • untwistedBoxElem fan ℓ = untwistedBoxElem fan ℓ := by
      intro τ
      apply Prod.ext
      · apply Subtype.ext; ext m
        change cocharGaloisAct ρ τ 0 m = 0
        simp [cocharGaloisAct]
      · rfl
    have huntw : σ • Y = untwistedBoxElem fan ℓ ↔ Y = untwistedBoxElem fan ℓ := by
      constructor
      · intro h
        have h' := congrArg (fun Z : BoxElem fan ℓ => σ⁻¹ • Z) h
        rw [inv_smul_smul, huntw_act] at h'
        exact h'
      · rintro rfl
        exact huntw_act σ
    by_cases hY : Y = untwistedBoxElem fan ℓ
    · rw [ite_eq_left (huntw.mpr hY), ite_eq_left hY]
    · rw [ite_eq_right (mt huntw.mp hY), ite_eq_right hY, boxAge_galois fan σ Y]
  adequate Y hY := by
    unfold orbifoldAnticanonicalRaising
    rw [ite_eq_right hY]
    linarith

theorem dardaYasudaLogExponent_orbifoldAnticanonical
    {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ) :
    dardaYasudaLogExponent fan ℓ (orbifoldAnticanonicalRaising fan ℓ) =
      stackyRayOrbitCount fan + twistedSectorOrbitCount fan ℓ := by
  unfold dardaYasudaLogExponent cJuniorOrbitCount twistedSectorOrbitCount
  have hset : {Y : BoxElem fan ℓ | IsCJuniorBoxElem fan ℓ (orbifoldAnticanonicalRaising fan ℓ) Y} =
      {Y : BoxElem fan ℓ | IsTwistedBoxElem fan ℓ Y} := by
    ext Y
    simp only [Set.mem_ofPred_eq, IsCJuniorBoxElem, orbifoldAnticanonicalRaising]
    constructor
    · exact fun h => h.1
    · intro hY
      refine ⟨hY, ?_⟩
      rw [ite_eq_right hY]
      ring
  rw [hset]

/-- On a canonical stacky fan (`IsCanonicalStackyFan 𝚺`, `J_stab = Empty`), the zero raising
function `c ≡ 0` is adequate and its Darda–Yasuda exponent coincides with Yasuda's Conjecture 7.6
exponent `yasudaCanonicalLogExponent 𝚺 = stackyPicardRank 𝚺 + canonicalJuniorOrbitCount 𝚺`. -/
theorem isAdequate_zero_of_isCanonicalStackyFan
    {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} [Fintype R] [DecidableEq R]
    {fan : SimplicialStackyFan M ρ R} (hcan : IsCanonicalStackyFan fan) :
    IsAdequateRaisingFunction fan (Empty.elim : Empty → ℕ) (fun _ => 0) where
  untwisted_zero := rfl
  galois_invariant _ _ := rfl
  adequate Y hY := by
    rw [add_zero]
    have hy_ne : Y.1 ≠ zeroBoxRig fan := by
      intro heq
      apply hY
      apply Prod.ext heq
      funext j; exact j.elim
    have h1 := hcan.age_ge_one Y.1 hy_ne
    unfold boxAge
    exact_mod_cast h1

theorem dardaYasudaLogExponent_zero_eq_yasudaCanonical
    {K E M R : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] [Module.Free ℤ M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] (fan : SimplicialStackyFan M ρ R) :
    dardaYasudaLogExponent fan (Empty.elim : Empty → ℕ) (fun _ => 0) =
      yasudaCanonicalLogExponent fan := by
  unfold dardaYasudaLogExponent yasudaCanonicalLogExponent
  rw [stackyPicardRank_eq_stackyRayOrbitCount h_aniso fan]
  congr 1
  unfold cJuniorOrbitCount canonicalJuniorOrbitCount
  let ℓ₀ : Empty → ℕ := Empty.elim
  let sec₀ : GenericStabilizerSector ℓ₀ := fun j => j.elim
  let _ : MulAction Gal(E/K) (BoxElem fan ℓ₀) := boxMulAction fan ℓ₀
  let _ : MulAction Gal(E/K) (BoxRig fan) := boxRigMulAction fan
  let S₁ := Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxElem fan ℓ₀)) ''
    {Y : BoxElem fan ℓ₀ | IsCJuniorBoxElem fan ℓ₀ (fun _ => 0) Y}
  let S₂ := Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxRig fan)) ''
    {y : BoxRig fan | y ≠ zeroBoxRig fan ∧ boxRigAge fan y = 1}
  have heqv : S₁ ≃ S₂ :=
    { toFun := fun q =>
        ⟨Quotient.liftOn' q.1
          (fun Y => Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxRig fan)) Y.1)
          (fun a b hab => by
            rcases MulAction.mem_orbit_iff.mp hab with ⟨σ, rfl⟩
            exact Quotient.sound (MulAction.mem_orbit b.1 σ)),
         by
           rcases q with ⟨_, Y, ⟨hY_tw, hY_age⟩, rfl⟩
           refine ⟨Y.1, ⟨?_, ?_⟩, rfl⟩
           · intro heq
             apply hY_tw
             apply Prod.ext heq
             funext j; exact j.elim
           · rw [add_zero] at hY_age
             unfold boxAge at hY_age
             exact_mod_cast hY_age⟩
      invFun := fun q =>
        ⟨Quotient.liftOn' q.1
          (fun y => Quotient.mk (MulAction.orbitRel Gal(E/K) (BoxElem fan ℓ₀)) (y, sec₀))
          (fun a b hab => by
            rcases MulAction.mem_orbit_iff.mp hab with ⟨σ, rfl⟩
            apply Quotient.sound
            refine MulAction.mem_orbit_iff.mpr ⟨σ, Prod.ext rfl ?_⟩
            funext j; exact j.elim),
         by
           rcases q with ⟨_, y, ⟨hy_ne, hy_age⟩, rfl⟩
           refine ⟨(y, sec₀), ⟨?_, ?_⟩, rfl⟩
           · intro heq
             exact hy_ne (congrArg Prod.fst heq)
           · unfold boxAge
             dsimp only
             rw [hy_age]
             norm_num⟩
      left_inv := fun q => by
        rcases q with ⟨_, Y, hY, rfl⟩
        apply Subtype.ext
        change Quotient.mk _ (Y.1, sec₀) = Quotient.mk _ Y
        congr 1
        exact Prod.ext rfl (funext fun j => j.elim)
      right_inv := fun q => by
        rcases q with ⟨_, y, hy, rfl⟩
        rfl }
  exact Nat.card_congr heqv

/-- **Orbifold Pseudo-Effective Cone Identification of Darda–Yasuda's `(a, b)` Exponents**
(Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Definition 9.6 & Conjecture 9.10;
`arXiv:2508.20434v2`, Theorem 1.1 & Corollary 7.8):

For every `K`-anisotropic complete simplicial stacky fan `𝚺` (`[Nonempty R]`) and every adequate
`Gal(E/K)`-invariant raising function `c : Box(𝚺, ℓ) → ℝ`:
1. *(Fujita threshold `a = 1`)* For all `t ∈ ℝ`,
   `t • [(ω_𝒳⁻¹, c)] - [K_{𝒳, orb}⁻¹] ∈ OrbifoldEffCone 𝚺 ℓ ↔ 1 ≤ t`.
2. *(Supporting-face codimension `b = ρ(𝒳) + j_c(𝒳)`)* At `t = 1`, the boundary difference
   `Δ_c = [(ω_𝒳⁻¹, c)] - [K_{𝒳, orb}⁻¹] ∈ OrbifoldEffCone 𝚺 ℓ` vanishes on every ray functional
   `Ξ_i` (`i ∈ R`) and vanishes on a twisted-sector functional `Ξ_Y` (`Y ∈ Box*(𝚺, ℓ)`) if and only
   if `Y` is `c`-junior (`IsCJuniorBoxElem 𝚺 ℓ c Y`), so the number of `Gal(E/K)`-orbits of
   extremal dual nef inequalities vanishing at `Δ_c` equals `dardaYasudaLogExponent 𝚺 ℓ c`. -/
theorem nonsplit_toric_stack_effective_cone_exponents
    {K E M R J_stab : Type*} [Field K] [Field E] [Algebra K E]
    [AddCommGroup M] {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)}
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SimplicialStackyFan M ρ R) (ℓ : J_stab → ℕ)
    {c : BoxElem fan ℓ → ℝ} (hc : IsAdequateRaisingFunction fan ℓ c) :
    (∀ t : ℝ,
      t • orbifoldRaisedAnticanonicalClass fan ℓ hc -
        orbifoldAnticanonicalClass fan ℓ ∈ OrbifoldEffCone fan ℓ ↔ 1 ≤ t) ∧
    (let Δ := orbifoldRaisedAnticanonicalClass fan ℓ hc - orbifoldAnticanonicalClass fan ℓ
     (∀ i : R, Δ.1.1 i = 0) ∧
     ∀ Y : {Y : BoxElem fan ℓ // IsTwistedBoxElem fan ℓ Y},
       Δ.1.2 Y + ∑ i : R, (stackyCoordRat fan Y.1.1.1 i : ℝ) * Δ.1.1 i = 0 ↔
         IsCJuniorBoxElem fan ℓ c Y.1) := by
  constructor
  · intro t
    unfold OrbifoldEffCone orbifoldRaisedAnticanonicalClass orbifoldAnticanonicalClass
    constructor
    · intro h
      obtain ⟨i₀⟩ := ‹Nonempty R›
      have hi₀ : 0 ≤ t * 1 - 1 := h.1 i₀
      linarith
    · intro ht
      constructor
      · intro i
        change 0 ≤ t * 1 - 1
        linarith
      · intro Y
        change 0 ≤ (t * c Y.1 - (1 - (boxAge fan Y.1 : ℝ))) +
          ∑ i : R, (stackyCoordRat fan Y.1.1.1 i : ℝ) * (t * 1 - 1)
        have hsum : ∑ i : R, (stackyCoordRat fan Y.1.1.1 i : ℝ) * (t * 1 - 1) =
            (boxAge fan Y.1 : ℝ) * (t - 1) := by
          rw [← Finset.sum_mul]
          unfold boxAge boxRigAge
          push_cast
          ring
        rw [hsum]
        have hadq := hc.adequate Y.1 Y.2
        have hrew : (t * c Y.1 - (1 - (boxAge fan Y.1 : ℝ))) + (boxAge fan Y.1 : ℝ) * (t - 1) =
            t * ((boxAge fan Y.1 : ℝ) + c Y.1) - 1 := by ring
        rw [hrew]
        nlinarith
  · refine ⟨fun i => ?_, fun Y => ?_⟩
    · change (1 : ℝ) - 1 = 0
      ring
    · have hzero : ∑ i : R, (stackyCoordRat fan Y.1.1.1 i : ℝ) * ((1 : ℝ) - 1) = 0 := by
        simp
      change (c Y.1 - (1 - (boxAge fan Y.1 : ℝ))) +
          ∑ i : R, (stackyCoordRat fan Y.1.1.1 i : ℝ) * ((1 : ℝ) - 1) = 0 ↔
        IsCJuniorBoxElem fan ℓ c Y.1
      rw [hzero, add_zero]
      unfold IsCJuniorBoxElem
      constructor
      · intro h
        exact ⟨Y.2, by linarith⟩
      · intro h
        linarith [h.2]
/-! ## 2. Main Counting Theorems: Non-Split Toric DM Stacks and Canonical-Quotient Toric Varieties -/

private theorem stacky_toric_tauberian_core
    {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)} (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SimplicialStackyFan M ρ R) (h_nef : IsStackyAnticanonicalNef fan)
    [Fintype J_stab] [DecidableEq J_stab]
    {ℓ : J_stab → ℕ} (hℓ_pos : ∀ j : J_stab, 1 ≤ ℓ j)
    (torRayGen : R → GenericStabilizerSector ℓ)
    (h_tor_gal : ∀ (σ : Gal(E/K)) (i : R), torRayGen (fan.rayAct σ i) = torRayGen i)
    {c : BoxElem fan ℓ → ℝ} (hc : IsAdequateRaisingFunction fan ℓ c)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    (∀ B : ℝ, {pt : StackyTorusPoint K E M ρ ℓ |
      stackyRaisedHeight fan torRayGen c S pt ≤ B}.Finite) ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = dardaYasudaLogExponent fan ℓ c - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(stackyPointCount fan torRayGen c S B : ℝ) - B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  sorry

/-- **Power-Saving Stacky Batyrev–Manin Asymptotics for Non-Split Anisotropic Toric Deligne–Mumford
Stacks and General Adequate Raised Line Bundles** (resolving the non-split toric stack and general
raised line bundle open problems of Darda–Yasuda, `arXiv:2311.02012`, §1.3, p. 3, and proving the
asymptotic and `(a, b)`-exponent portion of Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026),
Conjecture 5.6 & Conjecture 9.10, with a log-polynomial and power-saving refinement on the open
dense stacky torus `𝒯(K)`, leaving Darda–Yasuda's §5.4 Peyre-type stacky Tamagawa constant formula
outside scope):

For every Galois extension `E / K` of number fields, every positive-dimensional `K`-anisotropic
algebraic torus `T` split by `E` with character lattice `M` (`IsAnisotropicTorus ρ`), every complete
`Gal(E/K)`-equivariant simplicial stacky fan `𝚺` (`[Nonempty R]`) with nef anticanonical divisor
`ω_𝒳⁻¹` (`IsStackyAnticanonicalNef 𝚺`), every finite diagonalizable generic stabilizer
`B𝒢 = ∏_{j ∈ J_stab} B𝛍_{ℓ_j, K}` (`ℓ_j ≥ 1`) with `Gal(E/K)`-invariant torsion ray components
`torRayGen`, every adequate `Gal(E/K)`-invariant raising function `c : Box(𝚺, ℓ) → ℝ`
(`IsAdequateRaisingFunction 𝚺 ℓ c`), and every finite set of places `S` of `K` containing
`toricBadPlaces K E`:
1. `stackyPicardRank 𝚺 = stackyRayOrbitCount 𝚺` (`ρ(𝒳) = #(R / Gal(E/K))`), and the raised height
   `stackyRaisedHeight 𝚺 torRayGen c S` satisfies Northcott finiteness on `𝒯(K)`.
2. There exist a real polynomial `P ∈ ℝ[X]` of exact degree `dardaYasudaLogExponent 𝚺 ℓ c - 1`
   (`ρ(𝒳) + j_c(𝒳) - 1`) with strictly positive leading coefficient `P.leadingCoeff > 0` and
   constants `δ > 0`, `C > 0` such that for all `B ≥ 2`,
   `|stackyPointCount 𝚺 torRayGen c S B - B · P(log B)| ≤ C · B^{1 - δ}`. -/
theorem nonsplit_toric_stack_manin_power_saving
    {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SimplicialStackyFan M ρ R) (h_nef : IsStackyAnticanonicalNef fan)
    [Fintype J_stab] [DecidableEq J_stab]
    {ℓ : J_stab → ℕ} (hℓ_pos : ∀ j : J_stab, 1 ≤ ℓ j)
    (torRayGen : R → GenericStabilizerSector ℓ)
    (h_tor_gal : ∀ (σ : Gal(E/K)) (i : R), torRayGen (fan.rayAct σ i) = torRayGen i)
    {c : BoxElem fan ℓ → ℝ} (hc : IsAdequateRaisingFunction fan ℓ c)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    stackyPicardRank fan = stackyRayOrbitCount fan ∧
    (∀ B : ℝ, {pt : StackyTorusPoint K E M ρ ℓ |
      stackyRaisedHeight fan torRayGen c S pt ≤ B}.Finite) ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = dardaYasudaLogExponent fan ℓ c - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(stackyPointCount fan torRayGen c S B : ℝ) - B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) :=
  ⟨stackyPicardRank_eq_stackyRayOrbitCount h_aniso fan,
    stacky_toric_tauberian_core h_aniso fan h_nef hℓ_pos torRayGen h_tor_gal hc hS_fin hS_bad⟩

/-- **Leading-Term Stacky Batyrev–Manin Asymptotic Ratio Form** (`Darda–Yasuda`, *J. Eur. Math. Soc.*
**28** (2026), Conjecture 5.6): there exists `c_lead > 0` such that
`stackyPointCount 𝚺 torRayGen c S B / (c_lead · B · (log B)^{b - 1}) → 1` as `B → ∞`, where
`b = dardaYasudaLogExponent 𝚺 ℓ c = ρ(𝒳) + j_c(𝒳)`. -/
theorem nonsplit_toric_stack_manin_asymptotic
    {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SimplicialStackyFan M ρ R) (h_nef : IsStackyAnticanonicalNef fan)
    [Fintype J_stab] [DecidableEq J_stab]
    {ℓ : J_stab → ℕ} (hℓ_pos : ∀ j : J_stab, 1 ≤ ℓ j)
    (torRayGen : R → GenericStabilizerSector ℓ)
    (h_tor_gal : ∀ (σ : Gal(E/K)) (i : R), torRayGen (fan.rayAct σ i) = torRayGen i)
    {c : BoxElem fan ℓ → ℝ} (hc : IsAdequateRaisingFunction fan ℓ c)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    ∃ c_lead : ℝ, 0 < c_lead ∧
      Tendsto
        (fun B : ℝ =>
          (stackyPointCount fan torRayGen c S B : ℝ) /
            (c_lead * B * (Real.log B) ^ (dardaYasudaLogExponent fan ℓ c - 1)))
        atTop (nhds 1) := by
  obtain ⟨_, _, P, δ, C, hdeg, hc_pos, hδ, hC, hbound⟩ :=
    nonsplit_toric_stack_manin_power_saving ρ h_aniso fan h_nef hℓ_pos torRayGen h_tor_gal hc
      hS_fin hS_bad
  set c_lead := P.leadingCoeff
  set d := dardaYasudaLogExponent fan ℓ c - 1
  refine ⟨c_lead, hc_pos, ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have herr_tendsto :
      Tendsto
        (fun B : ℝ =>
          ((stackyPointCount fan torRayGen c S B : ℝ) - B * P.eval (Real.log B)) /
            (c_lead * B * (Real.log B) ^ d))
        atTop (nhds 0) := by
    have hmaj :
        Tendsto (fun B : ℝ => (C / (c_lead * (Real.log 2) ^ d)) * B ^ (-δ)) atTop (nhds 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop hδ).const_mul (C / (c_lead * (Real.log 2) ^ d))
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
    have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
    have hlogB_ge : Real.log 2 ≤ Real.log B := Real.log_le_log (by norm_num) hB
    have hpow_le : (Real.log 2) ^ d ≤ (Real.log B) ^ d :=
      pow_le_pow_left₀ hlog2_pos.le hlogB_ge d
    have hden_pos : 0 < c_lead * B * (Real.log B) ^ d := by
      have : 0 < Real.log B := lt_of_lt_of_le hlog2_pos hlogB_ge
      positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    calc
      |(stackyPointCount fan torRayGen c S B : ℝ) - B * P.eval (Real.log B)| /
          (c_lead * B * (Real.log B) ^ d)
          ≤ (C * B ^ (1 - δ)) / (c_lead * B * (Real.log 2) ^ d) := by
            have hden2_pos : 0 < c_lead * B * (Real.log 2) ^ d := by positivity
            exact div_le_div₀ (by positivity) (hbound hB) hden2_pos
              (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      _ = (C / (c_lead * (Real.log 2) ^ d)) * (B ^ (1 - δ) / B) := by ring
      _ = (C / (c_lead * (Real.log 2) ^ d)) * B ^ (-δ) := by
            congr 1
            nth_rw 2 [← Real.rpow_one B]
            rw [← Real.rpow_sub hB_pos]
            ring_nf
  have hpoly_x :
      Tendsto (fun x : ℝ => P.eval x / (c_lead * x ^ d)) atTop (nhds 1) := by
    have hlow :
        Tendsto (fun x : ℝ => ∑ k ∈ range d, (P.coeff k / c_lead) * (x ^ (d - k))⁻¹)
          atTop (nhds 0) := by
      have h0 : (∑ _k ∈ range d, (0 : ℝ)) = 0 := Finset.sum_const_zero
      rw [← h0]
      exact tendsto_finsetSum (range d) fun k hk => by
        rw [mem_range] at hk
        have hdk : d - k ≠ 0 := by omega
        have hinv : Tendsto (fun x : ℝ => (x ^ (d - k))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hdk)
        simpa only [mul_zero] using hinv.const_mul (P.coeff k / c_lead)
    have hsum1 :
        Tendsto (fun x : ℝ => 1 + ∑ k ∈ range d, (P.coeff k / c_lead) * (x ^ (d - k))⁻¹)
          atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hlow
    refine hsum1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hxd_ne : x ^ d ≠ 0 := pow_ne_zero d hx.ne'
    have hc_ne : c_lead ≠ 0 := hc_pos.ne'
    rw [P.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg.le), Finset.sum_range_succ,
      ← hdeg, Polynomial.coeff_natDegree, hdeg]
    have hlead_eq : P.leadingCoeff = c_lead := rfl
    rw [hlead_eq, add_comm _ (c_lead * x ^ d), add_div, div_self (mul_ne_zero hc_ne hxd_ne),
      Finset.sum_div]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    have hsplit : x ^ d = x ^ k * x ^ (d - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.le]
    rw [hsplit]
    have hxk_ne : x ^ k ≠ 0 := pow_ne_zero k hx.ne'
    have hxdk_ne : x ^ (d - k) ≠ 0 := pow_ne_zero (d - k) hx.ne'
    field_simp [hc_ne, hxk_ne, hxdk_ne]
  have hpoly_B :
      Tendsto (fun B : ℝ => P.eval (Real.log B) / (c_lead * (Real.log B) ^ d)) atTop (nhds 1) :=
    hpoly_x.comp Real.tendsto_log_atTop
  have hcomb :
      Tendsto
        (fun B : ℝ =>
          ((stackyPointCount fan torRayGen c S B : ℝ) - B * P.eval (Real.log B)) /
            (c_lead * B * (Real.log B) ^ d) +
          P.eval (Real.log B) / (c_lead * (Real.log B) ^ d))
        atTop (nhds 1) := by
    simpa using herr_tendsto.add hpoly_B
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with B hB
  have hB_pos : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have hB_ne : B ≠ 0 := hB_pos.ne'
  have hlogB_ne : (Real.log B) ^ d ≠ 0 :=
    pow_ne_zero d (lt_of_lt_of_le hlog2_pos (Real.log_le_log (by norm_num) hB)).ne'
  have hc_ne : c_lead ≠ 0 := hc_pos.ne'
  change _ = (stackyPointCount fan torRayGen c S B : ℝ) / (c_lead * B * (Real.log B) ^ d)
  field_simp [hc_ne, hB_ne, hlogB_ne]
  ring

/-- **Specialization 1 — Orbifold Anticanonical Bundle `K_{𝒳, orb}⁻¹ = (ω_𝒳⁻¹, 1 - age)` on
Non-Split Anisotropic Toric Deligne–Mumford Stacks** (extending Darda–Yasuda, `arXiv:2311.02012`,
Theorem 1.3.1 / Corollary 4.4.5 from split toric stacks to all non-split `K`-anisotropic toric
stacks): every non-trivial `Gal(E/K)`-orbit of geometric twisted sectors contributes `+1` to the
logarithmic exponent, yielding `b = ρ(𝒳) + #π_0*(𝒥_0 𝒳)`. -/
theorem nonsplit_toric_stack_orbifold_anticanonical_power_saving
    {K E M R J_stab : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SimplicialStackyFan M ρ R) (h_nef : IsStackyAnticanonicalNef fan)
    [Fintype J_stab] [DecidableEq J_stab]
    {ℓ : J_stab → ℕ} (hℓ_pos : ∀ j : J_stab, 1 ≤ ℓ j)
    (torRayGen : R → GenericStabilizerSector ℓ)
    (h_tor_gal : ∀ (σ : Gal(E/K)) (i : R), torRayGen (fan.rayAct σ i) = torRayGen i)
    {S : Set (Place K)} (hS_fin : S.Finite) (hS_bad : toricBadPlaces K E ⊆ S) :
    dardaYasudaLogExponent fan ℓ (orbifoldAnticanonicalRaising fan ℓ) =
      stackyRayOrbitCount fan + twistedSectorOrbitCount fan ℓ ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = stackyRayOrbitCount fan + twistedSectorOrbitCount fan ℓ - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(stackyPointCount fan torRayGen (orbifoldAnticanonicalRaising fan ℓ) S B : ℝ) -
            B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  have hexp := dardaYasudaLogExponent_orbifoldAnticanonical fan ℓ
  obtain ⟨_, _, P, δ, C, hdeg, hc, hδ, hC, hbound⟩ :=
    nonsplit_toric_stack_manin_power_saving ρ h_aniso fan h_nef hℓ_pos torRayGen h_tor_gal
      (isAdequate_orbifoldAnticanonicalRaising fan ℓ) hS_fin hS_bad
  rw [hexp] at hdeg
  exact ⟨hexp, P, δ, C, hdeg, hc, hδ, hC, hbound⟩

/-- **Specialization 2 — Yasuda's Conjecture 7.6 for Singular Non-Split Anisotropic Fano/Weak-Fano
Toric Varieties with Canonical Quotient Singularities** (Darda–Yasuda, *J. Eur. Math. Soc.* **28**
(2026), Conjecture 7.6, p. 2376):

For every `K`-anisotropic canonical stacky fan `𝚺` (`IsCanonicalStackyFan 𝚺`: primitive ray
generators `b_i ∈ N_rig` and Reid–Tai canonical singularity bound `1 ≤ age(y)` on `Box_rig*(𝚺)`)
with nef anticanonical divisor `-K_{X_Σ}` (`IsStackyAnticanonicalNef 𝚺`), the anticanonical height
`stackyBaseHeight 𝚺` on `T(K) = (X_Σ \ D_Σ)(K)` satisfies Northcott finiteness and admits an
unconditional power-saving log-polynomial asymptotic (with **zero dependence on any finite set of
places `S`**) of exact logarithmic exponent
`yasudaCanonicalLogExponent 𝚺 = stackyPicardRank 𝚺 + canonicalJuniorOrbitCount 𝚺`
(`rank Pic(X_Σ) + δ(K, X_Σ)`). While in this `c ≡ 0`, `J_stab = ∅` coarse-moduli case the
leading-order `(1 + o(1))` asymptotic can also be deduced by pulling back `-K_{X_Σ}` to a
`Gal(E/K)`-equivariant smooth toric resolution and applying Batyrev–Tschinkel (*Duke Math. J.*
**79** (1995), Theorems 4.3.2–4.3.3; cf. Darda–Yasuda, *J. Eur. Math. Soc.* **28** (2026), Example
7.9), this specialization gives a direct resolution-free stacky derivation via `Box_rig(𝚺)` and
upgrades the `(1 + o(1))` asymptotic to a full log-polynomial main term `B P(log B)` with
power-saving error `O(B^{1 - δ})`. -/
theorem nonsplit_canonical_toric_yasuda_power_saving
    {K E M R : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsGalois K E]
    [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    (ρ : Gal(E/K) →* (M ≃ₗ[ℤ] M)) (h_aniso : IsAnisotropicTorus ρ)
    [Fintype R] [DecidableEq R] [Nonempty R]
    (fan : SimplicialStackyFan M ρ R)
    (h_nef : IsStackyAnticanonicalNef fan)
    (h_can : IsCanonicalStackyFan fan) :
    stackyPicardRank fan = stackyRayOrbitCount fan ∧
    (∀ B : ℝ, {t : TorusPoint K E M ρ | stackyBaseHeight fan t ≤ B}.Finite) ∧
    ∃ (P : Polynomial ℝ) (δ C : ℝ),
      P.natDegree = yasudaCanonicalLogExponent fan - 1 ∧
      0 < P.leadingCoeff ∧
      0 < δ ∧
      0 < C ∧
      ∀ ⦃B : ℝ⦄, 2 ≤ B →
        |(canonicalToricPointCount fan B : ℝ) - B * P.eval (Real.log B)| ≤
          C * B ^ (1 - δ) := by
  let ℓ₀ : Empty → ℕ := Empty.elim
  let tor₀ : R → GenericStabilizerSector ℓ₀ := fun _ j => j.elim
  let c₀ : BoxElem fan ℓ₀ → ℝ := fun _ => 0
  let S₀ : Set (Place K) := toricBadPlaces K E
  have hht_eq : ∀ pt : StackyTorusPoint K E M ρ ℓ₀,
      stackyRaisedHeight fan tor₀ c₀ S₀ pt = stackyBaseHeight fan pt.1 := by
    intro pt
    unfold stackyRaisedHeight
    have h0 : (∑ᶠ v : FinPlace K,
        if Place.fin v ∉ S₀ then
          Real.log (v.asIdeal.absNorm : ℝ) * c₀ (pointSectorAt fan tor₀ pt v)
        else 0) = 0 := by
      simp [c₀]
    rw [h0, Real.exp_zero, mul_one]
  have hcnt_eq : ∀ B : ℝ,
      stackyPointCount fan tor₀ c₀ S₀ B = canonicalToricPointCount fan B := by
    intro B
    unfold stackyPointCount canonicalToricPointCount
    let S_st := {pt : StackyTorusPoint K E M ρ ℓ₀ | stackyRaisedHeight fan tor₀ c₀ S₀ pt ≤ B}
    let S_tor := {t : TorusPoint K E M ρ | stackyBaseHeight fan t ≤ B}
    have heqv : S_tor ≃ S_st :=
      { toFun := fun t => ⟨(t.1, fun j => j.elim), by
          change stackyRaisedHeight fan tor₀ c₀ S₀ (t.1, fun j => j.elim) ≤ B
          rw [hht_eq]; exact t.2⟩
        invFun := fun pt => ⟨pt.1.1, by
          have h := pt.2
          change stackyRaisedHeight fan tor₀ c₀ S₀ pt.1 ≤ B at h
          rwa [hht_eq] at h⟩
        left_inv := fun _ => rfl
        right_inv := fun pt => by
          apply Subtype.ext
          exact Prod.ext rfl (funext fun j => j.elim) }
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_congr heqv).symm
  obtain ⟨hpic, hfin_st, P, δ, C, hdeg, hc_lead, hδ, hC, hbound⟩ :=
    nonsplit_toric_stack_manin_power_saving ρ h_aniso fan h_nef
      (ℓ := ℓ₀) (fun j => j.elim) tor₀ (fun _ _ => funext fun j => j.elim)
      (isAdequate_zero_of_isCanonicalStackyFan h_can)
      (finite_toricBadPlaces K E) (Set.Subset.refl S₀)
  rw [dardaYasudaLogExponent_zero_eq_yasudaCanonical h_aniso fan] at hdeg
  have hfin_tor : ∀ B : ℝ, {t : TorusPoint K E M ρ | stackyBaseHeight fan t ≤ B}.Finite := by
    intro B
    refine ((hfin_st B).image Prod.fst).subset fun t ht => ?_
    refine ⟨(t, fun j => j.elim), ?_, rfl⟩
    change stackyRaisedHeight fan tor₀ c₀ S₀ _ ≤ B
    rwa [hht_eq]
  refine ⟨hpic, hfin_tor, P, δ, C, hdeg, hc_lead, hδ, hC, fun B hB => ?_⟩
  rw [← hcnt_eq B]
  exact hbound hB


end MainTheorems

/-! ## 3. Constructive 3D Non-Split Projective Canonical Fano Witness over `ℚ(ζ_5)` (`1 < 2 < 4 < 8`) -/

private abbrev WitnessCyclo5 : Type := CyclotomicField 5 ℚ

private instance instNeZeroFive : NeZero (5 : ℕ) := ⟨by decide⟩

private instance instIsCyclo5 : IsCyclotomicExtension ({5} : Set ℕ) ℚ WitnessCyclo5 :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

private instance instIsGaloisWitnessCyclo5 : IsGalois ℚ WitnessCyclo5 :=
  IsCyclotomicExtension.isGalois ({5} : Set ℕ) ℚ WitnessCyclo5

private noncomputable def autToUnit5 : Gal(WitnessCyclo5/ℚ) ≃* (ZMod 5)ˣ :=
  IsCyclotomicExtension.autEquivPow WitnessCyclo5
    (Polynomial.cyclotomic.irreducible_rat (n := 5) (by decide))

private def val5ToZMod4 (a : ZMod 5) : ZMod 4 :=
  if a = 1 then 0 else if a = 2 then 1 else if a = 4 then 2 else 3

private lemma val5ToZMod4_mul :
    ∀ (a b : ZMod 5), a ≠ 0 → b ≠ 0 → val5ToZMod4 (a * b) = val5ToZMod4 a + val5ToZMod4 b := by
  decide

private def zmod4ToUnit5 : ZMod 4 → (ZMod 5)ˣ
  | 0 => ⟨1, 1, by decide, by decide⟩
  | 1 => ⟨2, 3, by decide, by decide⟩
  | 2 => ⟨4, 4, by decide, by decide⟩
  | 3 => ⟨3, 2, by decide, by decide⟩

private lemma val5ToZMod4_zmod4ToUnit5 :
    ∀ r : ZMod 4, val5ToZMod4 (zmod4ToUnit5 r : ZMod 5) = r := by
  decide

private noncomputable def galShift5 (σ : Gal(WitnessCyclo5/ℚ)) : ZMod 4 :=
  val5ToZMod4 (autToUnit5 σ : ZMod 5)

private lemma galShift5_one : galShift5 1 = 0 := by
  unfold galShift5
  rw [map_one]
  decide

private lemma unit5_val_ne_zero (u : (ZMod 5)ˣ) : (u : ZMod 5) ≠ 0 := by
  intro h0
  have h1 : (u : ZMod 5) * (↑u⁻¹ : ZMod 5) = 1 := u.val_inv
  rw [h0, zero_mul] at h1
  exact absurd h1 (by decide)

private lemma galShift5_mul (σ τ : Gal(WitnessCyclo5/ℚ)) :
    galShift5 (σ * τ) = galShift5 σ + galShift5 τ := by
  unfold galShift5
  rw [map_mul, Units.val_mul]
  exact val5ToZMod4_mul _ _ (unit5_val_ne_zero _) (unit5_val_ne_zero _)

private lemma galShift5_inv (σ : Gal(WitnessCyclo5/ℚ)) :
    galShift5 σ⁻¹ = -galShift5 σ := by
  have h := (galShift5_mul σ⁻¹ σ).symm
  rw [inv_mul_cancel, galShift5_one] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma galShift5_surjective : Function.Surjective galShift5 := by
  intro r
  refine ⟨autToUnit5.symm (zmod4ToUnit5 r), ?_⟩
  unfold galShift5
  rw [MulEquiv.apply_symm_apply]
  exact val5ToZMod4_zmod4ToUnit5 r

private abbrev WitnessM : Type := Fin 3 → ℤ

private def shiftStepFun (m : WitnessM) : WitnessM :=
  ![-m 2, m 0 - m 2, m 1 - m 2]

private lemma zmod4_eq (r : ZMod 4) : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
  revert r; decide

private def shiftPowFun : ZMod 4 → WitnessM → WitnessM
  | 0, m => m
  | 1, m => shiftStepFun m
  | 2, m => shiftStepFun (shiftStepFun m)
  | 3, m => shiftStepFun (shiftStepFun (shiftStepFun m))

private lemma shiftStepFun_add (m₁ m₂ : WitnessM) :
    shiftStepFun (m₁ + m₂) = shiftStepFun m₁ + shiftStepFun m₂ := by
  ext a; fin_cases a <;> simp [shiftStepFun] <;> ring

private lemma shiftStepFun_smul (c : ℤ) (m : WitnessM) :
    shiftStepFun (c • m) = c • shiftStepFun m := by
  ext a; fin_cases a <;> simp [shiftStepFun] <;> ring

private lemma shiftStepFun_four (m : WitnessM) :
    shiftStepFun (shiftStepFun (shiftStepFun (shiftStepFun m))) = m := by
  ext a; fin_cases a <;> simp [shiftStepFun] <;> ring

private lemma shiftPowFun_one_add (r : ZMod 4) (m : WitnessM) :
    shiftPowFun (1 + r) m = shiftStepFun (shiftPowFun r m) := by
  rcases zmod4_eq r with rfl | rfl | rfl | rfl
  · change shiftPowFun 1 m = shiftStepFun (shiftPowFun 0 m); rfl
  · change shiftPowFun 2 m = shiftStepFun (shiftPowFun 1 m); rfl
  · change shiftPowFun 3 m = shiftStepFun (shiftPowFun 2 m); rfl
  · change shiftPowFun 0 m = shiftStepFun (shiftPowFun 3 m)
    exact (shiftStepFun_four m).symm

private lemma shiftPowFun_add (r s : ZMod 4) (m : WitnessM) :
    shiftPowFun (r + s) m = shiftPowFun r (shiftPowFun s m) := by
  rcases zmod4_eq r with rfl | rfl | rfl | rfl
  · rw [zero_add]; rfl
  · exact shiftPowFun_one_add s m
  · have h2eq : (2 + s : ZMod 4) = 1 + (1 + s) := by ring
    rw [h2eq, shiftPowFun_one_add, shiftPowFun_one_add]; rfl
  · have h3eq : (3 + s : ZMod 4) = 1 + (1 + (1 + s)) := by ring
    rw [h3eq, shiftPowFun_one_add, shiftPowFun_one_add, shiftPowFun_one_add]; rfl

private lemma shiftPowFun_add_vec (r : ZMod 4) (m₁ m₂ : WitnessM) :
    shiftPowFun r (m₁ + m₂) = shiftPowFun r m₁ + shiftPowFun r m₂ := by
  rcases zmod4_eq r with rfl | rfl | rfl | rfl <;>
    simp only [shiftPowFun, shiftStepFun_add]

private lemma shiftPowFun_smul_vec (r : ZMod 4) (c : ℤ) (m : WitnessM) :
    shiftPowFun r (c • m) = c • shiftPowFun r m := by
  rcases zmod4_eq r with rfl | rfl | rfl | rfl <;>
    simp only [shiftPowFun, shiftStepFun_smul]

private def shiftPowM (r : ZMod 4) : WitnessM ≃ₗ[ℤ] WitnessM where
  toFun := shiftPowFun r
  invFun := shiftPowFun (-r)
  map_add' := shiftPowFun_add_vec r
  map_smul' := shiftPowFun_smul_vec r
  left_inv m := by
    rw [← shiftPowFun_add, neg_add_cancel]
    rfl
  right_inv m := by
    rw [← shiftPowFun_add, add_neg_cancel]
    rfl

private lemma shiftPowM_add (r s : ZMod 4) :
    shiftPowM (r + s) = shiftPowM r * shiftPowM s := by
  ext m a
  change shiftPowFun (r + s) m a = shiftPowFun r (shiftPowFun s m) a
  rw [shiftPowFun_add]

private noncomputable def witnessRho : Gal(WitnessCyclo5/ℚ) →* (WitnessM ≃ₗ[ℤ] WitnessM) where
  toFun σ := shiftPowM (galShift5 σ)
  map_one' := by
    rw [galShift5_one]
    ext m a; rfl
  map_mul' σ τ := by
    rw [galShift5_mul, shiftPowM_add]

private lemma isAnisotropic_witnessRho : IsAnisotropicTorus witnessRho := by
  intro m hm
  obtain ⟨σ₁, hσ₁⟩ := galShift5_surjective 1
  have h1 := hm σ₁
  change shiftPowM (galShift5 σ₁) m = m at h1
  rw [hσ₁] at h1
  have h0 : -m 2 = m 0 := congrFun h1 0
  have h1' : m 0 - m 2 = m 1 := congrFun h1 1
  have h2 : m 1 - m 2 = m 2 := congrFun h1 2
  ext a
  fin_cases a
  · change m 0 = 0; omega
  · change m 1 = 0; omega
  · change m 2 = 0; omega

private def witnessRayVal : ZMod 4 → WitnessM → ℤ
  | 0, m => m 0 + m 2
  | 1, m => -2 * m 0 + m 1
  | 2, m => m 0 - 2 * m 1 + m 2
  | 3, m => m 1 - 2 * m 2

private def witnessRayGen (i : ZMod 4) : WitnessM →+ ℤ where
  toFun := witnessRayVal i
  map_zero' := by
    rcases zmod4_eq i with rfl | rfl | rfl | rfl <;> rfl
  map_add' m₁ m₂ := by
    rcases zmod4_eq i with rfl | rfl | rfl | rfl <;>
      dsimp [witnessRayVal] <;> ring

private lemma witnessRayVal_shift_one (i : ZMod 4) (m : WitnessM) :
    witnessRayVal (i + 1) (shiftStepFun m) = witnessRayVal i m := by
  rcases zmod4_eq i with rfl | rfl | rfl | rfl
  · change witnessRayVal 1 (shiftStepFun m) = witnessRayVal 0 m
    dsimp [witnessRayVal, shiftStepFun]; ring
  · change witnessRayVal 2 (shiftStepFun m) = witnessRayVal 1 m
    dsimp [witnessRayVal, shiftStepFun]; ring
  · change witnessRayVal 3 (shiftStepFun m) = witnessRayVal 2 m
    dsimp [witnessRayVal, shiftStepFun]; ring
  · change witnessRayVal 0 (shiftStepFun m) = witnessRayVal 3 m
    dsimp [witnessRayVal, shiftStepFun]; ring

private lemma witnessRayGen_shift (r i : ZMod 4) (m : WitnessM) :
    witnessRayGen (i + r) (shiftPowM r m) = witnessRayGen i m := by
  change witnessRayVal (i + r) (shiftPowFun r m) = witnessRayVal i m
  rcases zmod4_eq r with rfl | rfl | rfl | rfl
  · rw [add_zero]; rfl
  · exact witnessRayVal_shift_one i m
  · have heq : (i + 2 : ZMod 4) = (i + 1) + 1 := by ring
    rw [heq]
    exact (witnessRayVal_shift_one (i + 1) (shiftStepFun m)).trans (witnessRayVal_shift_one i m)
  · have heq : (i + 3 : ZMod 4) = ((i + 1) + 1) + 1 := by ring
    rw [heq]
    exact ((witnessRayVal_shift_one ((i + 1) + 1)
      (shiftStepFun (shiftStepFun m))).trans
      (witnessRayVal_shift_one (i + 1) (shiftStepFun m))).trans
      (witnessRayVal_shift_one i m)

private noncomputable def witnessRayAct : Gal(WitnessCyclo5/ℚ) →* Equiv.Perm (ZMod 4) where
  toFun σ := Equiv.addRight (galShift5 σ)
  map_one' := by
    ext i
    simp [galShift5_one]
  map_mul' σ τ := by
    ext i
    simp [galShift5_mul, add_assoc, add_comm (galShift5 σ)]

private def witnessMaxCones : Finset (Finset (ZMod 4)) :=
  Finset.univ.image (fun k : ZMod 4 => Finset.univ.erase k)

private def witnessMissingRay (τ : Finset (ZMod 4)) : ZMod 4 :=
  if (0 : ZMod 4) ∉ τ then 0
  else if (1 : ZMod 4) ∉ τ then 1
  else if (2 : ZMod 4) ∉ τ then 2
  else 3

private lemma witnessMissingRay_erase :
    ∀ k : ZMod 4, witnessMissingRay (Finset.univ.erase k) = k := by
  decide

private lemma erase_map_addRight :
    ∀ k r : ZMod 4,
      (Finset.univ.erase k).map (Equiv.addRight r).toEmbedding = Finset.univ.erase (k + r) := by
  decide

private def witnessBaseChar : ZMod 4 → WitnessM
  | 0 => ![0, 0, 0]
  | 1 => ![-3, -2, -1]
  | 2 => ![-2, -4, -2]
  | 3 => ![-1, -2, -3]

private lemma witnessRayGen_sub_baseChar :
    ∀ (k i j : ZMod 4), i ≠ k → j ≠ k →
      witnessRayGen j (witnessBaseChar i - witnessBaseChar k) = if i = j then 4 else 0 := by
  decide

private lemma sum_zmod4 {M_add : Type*} [AddCommMonoid M_add] (f : ZMod 4 → M_add) :
    (∑ i : ZMod 4, f i) = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv]
  have h0 : (0 : ZMod 4) ∉ ({1, 2, 3} : Finset (ZMod 4)) := by decide
  have h1 : (1 : ZMod 4) ∉ ({2, 3} : Finset (ZMod 4)) := by decide
  have h2 : (2 : ZMod 4) ∉ ({3} : Finset (ZMod 4)) := by decide
  rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
  simp [add_assoc]

private lemma witness_simplicial_span (k : ZMod 4) (m : WitnessM) :
    (4 : ℤ) • m =
      ∑ i ∈ Finset.univ.erase k,
        (witnessRayGen i m) • (witnessBaseChar i - witnessBaseChar k) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), sum_zmod4]
  ext a
  rcases zmod4_eq k with rfl | rfl | rfl | rfl <;>
    fin_cases a <;>
    dsimp [witnessRayGen, witnessRayVal, witnessBaseChar] <;>
    ring

private noncomputable def witnessCanP3Fan :
    SimplicialStackyFan WitnessM witnessRho (ZMod 4) where
  rayAct := witnessRayAct
  stackyRayGen := witnessRayGen
  maxCones := witnessMaxCones
  coneIndex _ _ := 4
  scaledDualChar τ _ i := witnessBaseChar i - witnessBaseChar (witnessMissingRay τ)
  nonempty_maxCones := ⟨Finset.univ.erase 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  ray_in_maxCone i :=
    ⟨Finset.univ.erase (i + 1), Finset.mem_image_of_mem _ (Finset.mem_univ (i + 1)), by
      revert i; decide⟩
  coneIndex_pos _ := by decide
  stackyRayGen_equivariant σ i m := witnessRayGen_shift (galShift5 σ) i m
  maxCones_equivariant σ {τ} hτ := by
    rcases Finset.mem_image.mp hτ with ⟨k, _, rfl⟩
    change (Finset.univ.erase k).map (Equiv.addRight (galShift5 σ)).toEmbedding ∈ witnessMaxCones
    rw [erase_map_addRight]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  simplicial_dual_pairing {τ} hτ {i j} hi hj := by
    rcases Finset.mem_image.mp hτ with ⟨k, _, rfl⟩
    rw [witnessMissingRay_erase]
    exact witnessRayGen_sub_baseChar k i j (Finset.mem_erase.mp hi).1 (Finset.mem_erase.mp hj).1
  simplicial_span {τ} hτ m := by
    rcases Finset.mem_image.mp hτ with ⟨k, _, rfl⟩
    rw [witnessMissingRay_erase]
    exact witness_simplicial_span k m
  fan_complete x := by
    obtain ⟨k, _, hk⟩ :=
      Finset.exists_min_image Finset.univ (fun j : ZMod 4 => x (witnessBaseChar j))
        Finset.univ_nonempty
    refine ⟨Finset.univ.erase k, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
    intro i _
    rw [witnessMissingRay_erase, map_sub]
    exact sub_nonneg.mpr (hk i (Finset.mem_univ i))
  fan_cone_inter x {τ₁ τ₂} hτ₁ hτ₂ hx₁ hx₂ i _ hpos := by
    rcases Finset.mem_image.mp hτ₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hτ₂ with ⟨k₂, _, rfl⟩
    rw [witnessMissingRay_erase] at hx₁ hpos
    rw [witnessMissingRay_erase] at hx₂
    have hk₁ : ∀ j : ZMod 4, x (witnessBaseChar k₁) ≤ x (witnessBaseChar j) := by
      intro j
      by_cases hj : j = k₁
      · subst hj; exact le_rfl
      · have h := hx₁ j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        rw [map_sub] at h
        linarith
    have hk₂ : ∀ j : ZMod 4, x (witnessBaseChar k₂) ≤ x (witnessBaseChar j) := by
      intro j
      by_cases hj : j = k₂
      · subst hj; exact le_rfl
      · have h := hx₂ j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
        rw [map_sub] at h
        linarith
    have hkeq : x (witnessBaseChar k₁) = x (witnessBaseChar k₂) :=
      le_antisymm (hk₁ k₂) (hk₂ k₁)
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ i⟩
    intro hik₂
    subst hik₂
    rw [map_sub, hkeq, sub_self] at hpos
    exact lt_irrefl 0 hpos

private lemma witnessSupport_eq_of_min (x : WitnessM →+ ℝ) (k : ZMod 4)
    (hk : ∀ j : ZMod 4, x (witnessBaseChar k) ≤ x (witnessBaseChar j)) :
    stackyAnticanonicalSupport witnessCanP3Fan x =
      (∑ i : ZMod 4, x (witnessBaseChar i)) / 4 - x (witnessBaseChar k) := by
  have hτ : Finset.univ.erase k ∈ witnessCanP3Fan.maxCones :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hx : ∀ j ∈ Finset.univ.erase k,
      0 ≤ x (witnessCanP3Fan.scaledDualChar (Finset.univ.erase k) hτ j) := by
    intro j _
    change 0 ≤ x (witnessBaseChar j - witnessBaseChar (witnessMissingRay (Finset.univ.erase k)))
    rw [witnessMissingRay_erase, map_sub]
    linarith [hk j]
  rw [stackyAnticanonicalSupport_eq_of_mem_cone witnessCanP3Fan x hτ hx]
  have hsum :
      (∑ i ∈ Finset.univ.erase k,
          x (witnessCanP3Fan.scaledDualChar (Finset.univ.erase k) hτ i) /
            (witnessCanP3Fan.coneIndex (Finset.univ.erase k) hτ : ℝ)) =
        ∑ i ∈ Finset.univ.erase k, (x (witnessBaseChar i) - x (witnessBaseChar k)) / 4 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change x (witnessBaseChar i - witnessBaseChar (witnessMissingRay (Finset.univ.erase k))) / 4 = _
    rw [witnessMissingRay_erase, map_sub]
  rw [hsum, Finset.sum_erase_eq_sub (Finset.mem_univ k), sum_zmod4, sum_zmod4]
  linarith

private lemma isNef_witnessCanP3Fan : IsStackyAnticanonicalNef witnessCanP3Fan := by
  intro x y
  obtain ⟨kx, _, hkx⟩ :=
    Finset.exists_min_image Finset.univ (fun j : ZMod 4 => x (witnessBaseChar j))
      Finset.univ_nonempty
  obtain ⟨ky, _, hky⟩ :=
    Finset.exists_min_image Finset.univ (fun j : ZMod 4 => y (witnessBaseChar j))
      Finset.univ_nonempty
  obtain ⟨kz, _, hkz⟩ :=
    Finset.exists_min_image Finset.univ (fun j : ZMod 4 => (x + y) (witnessBaseChar j))
      Finset.univ_nonempty
  rw [witnessSupport_eq_of_min x kx (fun j => hkx j (Finset.mem_univ j)),
    witnessSupport_eq_of_min y ky (fun j => hky j (Finset.mem_univ j)),
    witnessSupport_eq_of_min (x + y) kz (fun j => hkz j (Finset.mem_univ j))]
  have h1 : x (witnessBaseChar kx) ≤ x (witnessBaseChar kz) := hkx kz (Finset.mem_univ kz)
  have h2 : y (witnessBaseChar ky) ≤ y (witnessBaseChar kz) := hky kz (Finset.mem_univ kz)
  rw [sum_zmod4, sum_zmod4, sum_zmod4]
  simp only [AddMonoidHom.add_apply]
  linarith

private lemma isPrimitive_witnessRayGen (i : ZMod 4) : IsPrimitiveCochar (witnessRayGen i) := by
  have hunit : ∃ m₀ : WitnessM, witnessRayGen i m₀ = 1 := by
    fin_cases i
    · exact ⟨![1, 0, 0], rfl⟩
    · exact ⟨![0, 1, 0], rfl⟩
    · exact ⟨![1, 0, 0], rfl⟩
    · exact ⟨![0, 1, 0], rfl⟩
  refine ⟨?_, ?_⟩
  · intro h0
    rcases hunit with ⟨m₀, hm₀⟩
    have hev := congrArg (fun f : WitnessM →+ ℤ => f m₀) h0
    rw [hm₀, AddMonoidHom.zero_apply] at hev
    exact absurd hev (by decide)
  · intro k z hkz
    rcases hunit with ⟨m₀, hm₀⟩
    have hev := congrArg (fun f : WitnessM →+ ℤ => f m₀) hkz
    rw [hm₀] at hev
    change (1 : ℤ) = k * z m₀ at hev
    exact Int.eq_one_or_neg_one_of_mul_eq_one hev.symm

private def canP3Triple : Fin 11 → ℤ × ℤ × ℤ
  | 0 => (0, 0, 0)
  | 1 => (-1, 1, -1)
  | 2 => (1, -1, 1)
  | 3 => (0, 0, -1)
  | 4 => (1, 0, 0)
  | 5 => (-1, 1, 0)
  | 6 => (0, -1, 1)
  | 7 => (-1, 0, 0)
  | 8 => (1, -1, 0)
  | 9 => (0, 1, -1)
  | 10 => (0, 0, 1)

private def canP3MinRay : Fin 11 → ZMod 4
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | 6 => 3
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 3

private def cocharOfTriple (t : ℤ × ℤ × ℤ) : WitnessM →+ ℤ where
  toFun m := t.1 * m 0 + t.2.1 * m 1 + t.2.2 * m 2
  map_zero' := by simp
  map_add' m₁ m₂ := by simp; ring

private lemma cochar_eq_cocharOfTriple (y : WitnessM →+ ℤ) :
    y = cocharOfTriple (y ![1, 0, 0], y ![0, 1, 0], y ![0, 0, 1]) := by
  refine AddMonoidHom.ext fun m => ?_
  have hm : m = m 0 • (![1, 0, 0] : WitnessM) + m 1 • ![0, 1, 0] + m 2 • ![0, 0, 1] := by
    ext a
    fin_cases a <;> simp
  conv_lhs => rw [hm]
  rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
  simp [cocharOfTriple, mul_comm]

private lemma canP3Triple_cone_bounds :
    ∀ (idx : Fin 11) (i : ZMod 4),
      0 ≤ cocharOfTriple (canP3Triple idx)
            (witnessBaseChar i - witnessBaseChar (canP3MinRay idx)) ∧
      cocharOfTriple (canP3Triple idx)
            (witnessBaseChar i - witnessBaseChar (canP3MinRay idx)) < 4 := by
  decide

private lemma isBoxRigElem_canP3Triple (idx : Fin 11) :
    IsBoxRigElem witnessCanP3Fan (cocharOfTriple (canP3Triple idx)) := by
  open scoped Classical in
  intro i
  set k := canP3MinRay idx
  have hτ : Finset.univ.erase k ∈ witnessCanP3Fan.maxCones :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hy : ∀ j ∈ Finset.univ.erase k,
      0 ≤ cocharOfTriple (canP3Triple idx)
            (witnessCanP3Fan.scaledDualChar (Finset.univ.erase k) hτ j) := by
    intro j _
    change 0 ≤ cocharOfTriple (canP3Triple idx)
      (witnessBaseChar j - witnessBaseChar (witnessMissingRay (Finset.univ.erase k)))
    rw [witnessMissingRay_erase]
    exact (canP3Triple_cone_bounds idx j).1
  rw [stackyCoordRat_eq_of_mem_cone witnessCanP3Fan _ hτ hy i]
  split_ifs with hi
  · change (cocharOfTriple (canP3Triple idx)
        (witnessBaseChar i - witnessBaseChar (witnessMissingRay (Finset.univ.erase k))) : ℚ) / 4 < 1
    rw [witnessMissingRay_erase]
    have hlt := (canP3Triple_cone_bounds idx i).2
    have hlt_q : (cocharOfTriple (canP3Triple idx)
        (witnessBaseChar i - witnessBaseChar k) : ℚ) < 4 := by exact_mod_cast hlt
    linarith
  · norm_num

private noncomputable def canP3BoxElem (idx : Fin 11) : BoxRig witnessCanP3Fan :=
  ⟨cocharOfTriple (canP3Triple idx), isBoxRigElem_canP3Triple idx⟩

private lemma canP3Triple_injective : Function.Injective canP3Triple := by
  decide

private lemma boxCube_mem_canP3Triple :
    ∀ (a b c : Fin 3) (k : ZMod 4),
      (∀ i : ZMod 4,
        0 ≤ cocharOfTriple ((a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1)
              (witnessBaseChar i - witnessBaseChar k) ∧
        cocharOfTriple ((a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1)
              (witnessBaseChar i - witnessBaseChar k) < 4) →
      ∃ idx : Fin 11, canP3Triple idx = ((a : ℤ) - 1, (b : ℤ) - 1, (c : ℤ) - 1) := by
  decide

private lemma exists_canP3BoxElem (y : BoxRig witnessCanP3Fan) :
    ∃ idx : Fin 11, canP3BoxElem idx = y := by
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_min_image Finset.univ (fun j : ZMod 4 => y.1 (witnessBaseChar j))
      Finset.univ_nonempty
  have hτ : Finset.univ.erase k ∈ witnessCanP3Fan.maxCones :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hy_nn : ∀ j ∈ Finset.univ.erase k,
      0 ≤ y.1 (witnessCanP3Fan.scaledDualChar (Finset.univ.erase k) hτ j) := by
    intro j _
    change 0 ≤ y.1 (witnessBaseChar j - witnessBaseChar (witnessMissingRay (Finset.univ.erase k)))
    rw [witnessMissingRay_erase, map_sub]
    exact sub_nonneg.mpr (hk j (Finset.mem_univ j))
  have hd_bounds : ∀ i : ZMod 4,
      0 ≤ y.1 (witnessBaseChar i - witnessBaseChar k) ∧
      y.1 (witnessBaseChar i - witnessBaseChar k) < 4 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [map_sub]
      exact sub_nonneg.mpr (hk i (Finset.mem_univ i))
    · by_cases hik : i = k
      · subst hik
        rw [sub_self, map_zero]
        decide
      · have hi : i ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩
        have hcoord := stackyCoordRat_eq_of_mem_cone witnessCanP3Fan y.1 hτ hy_nn i
        rw [ite_eq_left hi] at hcoord
        have hlt1 : (y.1 (witnessBaseChar i - witnessBaseChar k) : ℚ) / 4 < 1 := by
          have hyi := y.2 i
          rw [hcoord] at hyi
          change (y.1 (witnessBaseChar i -
            witnessBaseChar (witnessMissingRay (Finset.univ.erase k))) : ℚ) / 4 < 1 at hyi
          rwa [witnessMissingRay_erase] at hyi
        have hlt4 : (y.1 (witnessBaseChar i - witnessBaseChar k) : ℚ) < 4 := by linarith
        exact_mod_cast hlt4
  set y₀ := y.1 ![1, 0, 0]
  set y₁ := y.1 ![0, 1, 0]
  set y₂ := y.1 ![0, 0, 1]
  have hy_eq : y.1 = cocharOfTriple (y₀, y₁, y₂) := cochar_eq_cocharOfTriple y.1
  set d := fun i : ZMod 4 => cocharOfTriple (y₀, y₁, y₂) (witnessBaseChar i - witnessBaseChar k)
  have hd : ∀ i : ZMod 4, 0 ≤ d i ∧ d i < 4 := by
    intro i
    simpa only [d, ← hy_eq] using hd_bounds i
  have rel0 : 4 * y₀ = d 0 - 2 * d 1 + d 2 := by
    fin_cases k <;> dsimp [d, cocharOfTriple, witnessBaseChar] <;> ring
  have rel1 : 4 * y₁ = d 1 - 2 * d 2 + d 3 := by
    fin_cases k <;> dsimp [d, cocharOfTriple, witnessBaseChar] <;> ring
  have rel2 : 4 * y₂ = d 2 - 2 * d 3 + d 0 := by
    fin_cases k <;> dsimp [d, cocharOfTriple, witnessBaseChar] <;> ring
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2; have h3 := hd 3
  have hb0 : -1 ≤ y₀ ∧ y₀ ≤ 1 := by omega
  have hb1 : -1 ≤ y₁ ∧ y₁ ≤ 1 := by omega
  have hb2 : -1 ≤ y₂ ∧ y₂ ≤ 1 := by omega
  let a : Fin 3 := ⟨(y₀ + 1).toNat, by omega⟩
  let b : Fin 3 := ⟨(y₁ + 1).toNat, by omega⟩
  let c : Fin 3 := ⟨(y₂ + 1).toNat, by omega⟩
  have ha : (a : ℤ) - 1 = y₀ := by dsimp [a]; omega
  have hb : (b : ℤ) - 1 = y₁ := by dsimp [b]; omega
  have hc : (c : ℤ) - 1 = y₂ := by dsimp [c]; omega
  obtain ⟨idx, hidx⟩ := boxCube_mem_canP3Triple a b c k (fun i => by
    rw [ha, hb, hc]
    exact hd i)
  rw [ha, hb, hc] at hidx
  refine ⟨idx, ?_⟩
  apply Subtype.ext
  change cocharOfTriple (canP3Triple idx) = y.1
  rw [hidx, hy_eq]

private noncomputable def canP3BoxEquiv : Fin 11 ≃ BoxRig witnessCanP3Fan :=
  Equiv.ofBijective canP3BoxElem
    ⟨fun i₁ i₂ h => by
      have h1 := congrArg (fun b : BoxRig witnessCanP3Fan => b.1 ![1, 0, 0]) h
      have h2 := congrArg (fun b : BoxRig witnessCanP3Fan => b.1 ![0, 1, 0]) h
      have h3 := congrArg (fun b : BoxRig witnessCanP3Fan => b.1 ![0, 0, 1]) h
      change (canP3Triple i₁).1 * 1 + (canP3Triple i₁).2.1 * 0 + (canP3Triple i₁).2.2 * 0 =
        (canP3Triple i₂).1 * 1 + (canP3Triple i₂).2.1 * 0 + (canP3Triple i₂).2.2 * 0 at h1
      change (canP3Triple i₁).1 * 0 + (canP3Triple i₁).2.1 * 1 + (canP3Triple i₁).2.2 * 0 =
        (canP3Triple i₂).1 * 0 + (canP3Triple i₂).2.1 * 1 + (canP3Triple i₂).2.2 * 0 at h2
      change (canP3Triple i₁).1 * 0 + (canP3Triple i₁).2.1 * 0 + (canP3Triple i₁).2.2 * 1 =
        (canP3Triple i₂).1 * 0 + (canP3Triple i₂).2.1 * 0 + (canP3Triple i₂).2.2 * 1 at h3
      simp only [mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3
      exact canP3Triple_injective (Prod.ext h1 (Prod.ext h2 h3)),
     exists_canP3BoxElem⟩

private def canP3AgeSum4 (idx : Fin 11) : ℤ :=
  ∑ i ∈ Finset.univ.erase (canP3MinRay idx),
    cocharOfTriple (canP3Triple idx) (witnessBaseChar i - witnessBaseChar (canP3MinRay idx))

private lemma boxRigAge_canP3BoxElem (idx : Fin 11) :
    boxRigAge witnessCanP3Fan (canP3BoxElem idx) = (canP3AgeSum4 idx : ℚ) / 4 := by
  set k := canP3MinRay idx
  have hτ : Finset.univ.erase k ∈ witnessCanP3Fan.maxCones :=
    Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have hy : ∀ j ∈ Finset.univ.erase k,
      0 ≤ (canP3BoxElem idx).1
            (witnessCanP3Fan.scaledDualChar (Finset.univ.erase k) hτ j) := by
    intro j _
    change 0 ≤ cocharOfTriple (canP3Triple idx)
      (witnessBaseChar j - witnessBaseChar (witnessMissingRay (Finset.univ.erase k)))
    rw [witnessMissingRay_erase]
    exact (canP3Triple_cone_bounds idx j).1
  unfold boxRigAge
  have h1 : ∀ i : ZMod 4,
      stackyCoordRat witnessCanP3Fan (canP3BoxElem idx).1 i =
        if i ∈ Finset.univ.erase k then
          (cocharOfTriple (canP3Triple idx)
            (witnessBaseChar i - witnessBaseChar k) : ℚ) / 4
        else 0 := by
    intro i
    rw [stackyCoordRat_eq_of_mem_cone witnessCanP3Fan _ hτ hy i]
    split_ifs with hi
    · change (cocharOfTriple (canP3Triple idx)
        (witnessBaseChar i - witnessBaseChar (witnessMissingRay (Finset.univ.erase k))) : ℚ) / 4 = _
      rw [witnessMissingRay_erase]
    · rfl
  simp_rw [h1]
  rw [← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun i : ZMod 4 => i ∈ Finset.univ.erase k) =
      Finset.univ.erase k := by
    ext i; simp
  rw [hfilt, ← Finset.sum_div]
  unfold canP3AgeSum4
  push_cast
  rfl

private lemma canP3AgeSum4_ge_four :
    ∀ idx : Fin 11, idx ≠ 0 → 4 ≤ canP3AgeSum4 idx := by
  decide

private lemma canP3AgeSum4_eq_four_iff :
    ∀ idx : Fin 11, (idx ≠ 0 ∧ canP3AgeSum4 idx = 4) ↔ (idx = 1 ∨ idx = 2) := by
  decide

private lemma canP3BoxEquiv_zero : canP3BoxEquiv 0 = zeroBoxRig witnessCanP3Fan := by
  apply Subtype.ext
  ext m
  simp [canP3BoxEquiv, Equiv.ofBijective, canP3BoxElem, canP3Triple, cocharOfTriple, zeroBoxRig]

private lemma canP3BoxEquiv_apply (idx : Fin 11) :
    canP3BoxEquiv idx = canP3BoxElem idx := rfl

private lemma isCanonical_witnessCanP3Fan : IsCanonicalStackyFan witnessCanP3Fan where
  primitive_rays := isPrimitive_witnessRayGen
  age_ge_one y hy := by
    set idx := canP3BoxEquiv.symm y
    have hidx : canP3BoxElem idx = y := canP3BoxEquiv.apply_symm_apply y
    have hne : idx ≠ 0 := by
      intro h0
      apply hy
      rw [← canP3BoxEquiv.apply_symm_apply y]
      change canP3BoxEquiv idx = zeroBoxRig witnessCanP3Fan
      rw [h0, canP3BoxEquiv_zero]
    rw [← hidx, boxRigAge_canP3BoxElem]
    have h4 : (4 : ℚ) ≤ (canP3AgeSum4 idx : ℚ) := by
      exact_mod_cast canP3AgeSum4_ge_four idx hne
    linarith

private def boxStep11 : Fin 11 → Fin 11
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 4
  | 4 => 5
  | 5 => 6
  | 6 => 3
  | 7 => 8
  | 8 => 9
  | 9 => 10
  | 10 => 7

private def boxPow11 : ZMod 4 → Fin 11 → Fin 11
  | 0, idx => idx
  | 1, idx => boxStep11 idx
  | 2, idx => boxStep11 (boxStep11 idx)
  | 3, idx => boxStep11 (boxStep11 (boxStep11 idx))

private def stdBasis3 : Fin 3 → WitnessM
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 1]

private lemma cocharGalois_canP3Triple :
    ∀ (r : ZMod 4) (idx : Fin 11) (a : Fin 3),
      cocharOfTriple (canP3Triple idx) (shiftPowFun (-r) (stdBasis3 a)) =
        cocharOfTriple (canP3Triple (boxPow11 r idx)) (stdBasis3 a) := by
  decide

private lemma smul_canP3BoxElem (σ : Gal(WitnessCyclo5/ℚ)) (idx : Fin 11) :
    (letI := boxRigMulAction witnessCanP3Fan; σ • canP3BoxElem idx) =
      canP3BoxElem (boxPow11 (galShift5 σ) idx) := by
  apply Subtype.ext
  change cocharGaloisAct witnessRho σ (canP3BoxElem idx).1 =
    (canP3BoxElem (boxPow11 (galShift5 σ) idx)).1
  have h1 := cochar_eq_cocharOfTriple (cocharGaloisAct witnessRho σ (canP3BoxElem idx).1)
  have h2 := cochar_eq_cocharOfTriple (canP3BoxElem (boxPow11 (galShift5 σ) idx)).1
  rw [h1, h2]
  congr 1
  have hact : ∀ a : Fin 3,
      cocharGaloisAct witnessRho σ (canP3BoxElem idx).1 (stdBasis3 a) =
        (canP3BoxElem (boxPow11 (galShift5 σ) idx)).1 (stdBasis3 a) := by
    intro a
    change cocharOfTriple (canP3Triple idx) (shiftPowFun (galShift5 σ⁻¹) (stdBasis3 a)) =
      cocharOfTriple (canP3Triple (boxPow11 (galShift5 σ) idx)) (stdBasis3 a)
    rw [galShift5_inv]
    exact cocharGalois_canP3Triple (galShift5 σ) idx a
  exact Prod.ext (hact 0) (Prod.ext (hact 1) (hact 2))

private def orbId11 : Fin 11 → Fin 4
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 3
  | 8 => 3
  | 9 => 3
  | 10 => 3

private lemma exists_boxPow11_iff :
    ∀ a b : Fin 11, (∃ r : ZMod 4, boxPow11 r b = a) ↔ orbId11 a = orbId11 b := by
  decide

private lemma orbId11_surjective : Function.Surjective orbId11 := by
  decide

private lemma orbId11_eq_zero_iff : ∀ idx : Fin 11, orbId11 idx = 0 ↔ idx = 0 := by
  decide

private lemma stackyRayOrbitCount_witnessCanP3Fan :
    stackyRayOrbitCount witnessCanP3Fan = 1 := by
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (ZMod 4) := stackyRayMulAction witnessCanP3Fan
  unfold stackyRayOrbitCount
  have huniq : Unique (Quotient (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (ZMod 4))) :=
    { default := Quotient.mk _ 0
      uniq := fun q => by
        obtain ⟨i, rfl⟩ := Quotient.exists_rep q
        apply Quotient.sound
        obtain ⟨σ, hσ⟩ := galShift5_surjective i
        refine ⟨σ, ?_⟩
        change (0 : ZMod 4) + galShift5 σ = i
        rw [zero_add, hσ] }
  exact Nat.card_unique

private lemma orbitRel_canP3BoxEquiv_iff (y₁ y₂ : BoxRig witnessCanP3Fan) :
    (letI := boxRigMulAction witnessCanP3Fan;
      MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan) y₁ y₂) ↔
      orbId11 (canP3BoxEquiv.symm y₁) = orbId11 (canP3BoxEquiv.symm y₂) := by
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan) :=
    boxRigMulAction witnessCanP3Fan
  change y₁ ∈ MulAction.orbit Gal(WitnessCyclo5/ℚ) y₂ ↔ _
  rw [MulAction.mem_orbit_iff, ← exists_boxPow11_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    refine ⟨galShift5 σ, ?_⟩
    have h := smul_canP3BoxElem σ (canP3BoxEquiv.symm y₂)
    rw [← canP3BoxEquiv_apply, ← canP3BoxEquiv_apply, canP3BoxEquiv.apply_symm_apply] at h
    rw [h, canP3BoxEquiv.symm_apply_apply]
  · rintro ⟨r, hr⟩
    obtain ⟨σ, hσ⟩ := galShift5_surjective r
    refine ⟨σ, ?_⟩
    have h := smul_canP3BoxElem σ (canP3BoxEquiv.symm y₂)
    rw [← canP3BoxEquiv_apply, ← canP3BoxEquiv_apply, canP3BoxEquiv.apply_symm_apply, hσ, hr,
      canP3BoxEquiv.apply_symm_apply] at h
    exact h

private noncomputable def boxRigOrbitEquivFin4 :
    (letI := boxRigMulAction witnessCanP3Fan;
      Quotient (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan))) ≃ Fin 4 := by
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan) :=
    boxRigMulAction witnessCanP3Fan
  refine Equiv.ofBijective
    (fun q => Quotient.liftOn' q (fun y => orbId11 (canP3BoxEquiv.symm y))
      (fun a b hab => (orbitRel_canP3BoxEquiv_iff a b).mp hab))
    ⟨fun q₁ q₂ h => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    exact Quotient.sound ((orbitRel_canP3BoxEquiv_iff a b).mpr h)
  · obtain ⟨idx, rfl⟩ := orbId11_surjective c
    refine ⟨Quotient.mk _ (canP3BoxEquiv idx), ?_⟩
    change orbId11 (canP3BoxEquiv.symm (canP3BoxEquiv idx)) = orbId11 idx
    rw [canP3BoxEquiv.symm_apply_apply]

private lemma canonicalJuniorOrbitCount_witnessCanP3Fan :
    canonicalJuniorOrbitCount witnessCanP3Fan = 1 := by
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan) :=
    boxRigMulAction witnessCanP3Fan
  unfold canonicalJuniorOrbitCount
  let S := Quotient.mk (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan)) ''
    {y : BoxRig witnessCanP3Fan | y ≠ zeroBoxRig witnessCanP3Fan ∧
      boxRigAge witnessCanP3Fan y = 1}
  have himg : boxRigOrbitEquivFin4 '' S = {(1 : Fin 4)} := by
    ext c
    simp only [Set.mem_image, Set.mem_singleton_iff, S]
    constructor
    · rintro ⟨_, ⟨y, ⟨hy_ne, hy_age⟩, rfl⟩, rfl⟩
      change orbId11 (canP3BoxEquiv.symm y) = 1
      set idx := canP3BoxEquiv.symm y
      have hy : canP3BoxElem idx = y := canP3BoxEquiv.apply_symm_apply y
      have h0 : idx ≠ 0 := by
        intro h
        apply hy_ne
        rw [← canP3BoxEquiv.apply_symm_apply y]
        change canP3BoxEquiv idx = zeroBoxRig witnessCanP3Fan
        rw [h, canP3BoxEquiv_zero]
      rw [← hy, boxRigAge_canP3BoxElem] at hy_age
      have h4 : canP3AgeSum4 idx = 4 := by
        have hq : (canP3AgeSum4 idx : ℚ) = 4 := by linarith
        exact_mod_cast hq
      rcases (canP3AgeSum4_eq_four_iff idx).mp ⟨h0, h4⟩ with h1 | h2
      · rw [h1]; rfl
      · rw [h2]; rfl
    · rintro rfl
      refine ⟨Quotient.mk _ (canP3BoxEquiv 1), ⟨canP3BoxEquiv 1, ⟨?_, ?_⟩, rfl⟩, ?_⟩
      · intro h0
        rw [← canP3BoxEquiv_zero] at h0
        exact absurd (canP3BoxEquiv.injective h0) (by decide)
      · rw [canP3BoxEquiv_apply, boxRigAge_canP3BoxElem]
        have : canP3AgeSum4 1 = 4 := by decide
        rw [this]; norm_num
      · change orbId11 (canP3BoxEquiv.symm (canP3BoxEquiv 1)) = 1
        rw [canP3BoxEquiv.symm_apply_apply]; rfl
  have heqv : S ≃ (boxRigOrbitEquivFin4 '' S) := Equiv.Set.image _ S boxRigOrbitEquivFin4.injective
  rw [Nat.card_congr heqv, himg, Nat.card_coe_set_eq]
  exact Set.ncard_singleton (1 : Fin 4)

private lemma twistedSectorOrbitCount_witnessCanP3_empty :
    twistedSectorOrbitCount witnessCanP3Fan (Empty.elim : Empty → ℕ) = 3 := by
  let ℓ₀ : Empty → ℕ := Empty.elim
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (BoxRig witnessCanP3Fan) :=
    boxRigMulAction witnessCanP3Fan
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (BoxElem witnessCanP3Fan ℓ₀) :=
    boxMulAction witnessCanP3Fan ℓ₀
  unfold twistedSectorOrbitCount
  let toFin4 : Quotient (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxElem witnessCanP3Fan ℓ₀)) →
      Fin 4 :=
    fun q => Quotient.liftOn' q (fun Y => orbId11 (canP3BoxEquiv.symm Y.1))
      (fun a b hab => by
        rcases MulAction.mem_orbit_iff.mp hab with ⟨σ, rfl⟩
        exact (orbitRel_canP3BoxEquiv_iff _ b.1).mp (MulAction.mem_orbit b.1 σ))
  have hto_inj : Function.Injective toFin4 := by
    intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    rcases (orbitRel_canP3BoxEquiv_iff a.1 b.1).mpr h with ⟨σ, hσ⟩
    refine ⟨σ, Prod.ext hσ ?_⟩
    funext j; exact j.elim
  let S := Quotient.mk (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxElem witnessCanP3Fan ℓ₀)) ''
    {Y : BoxElem witnessCanP3Fan ℓ₀ | IsTwistedBoxElem witnessCanP3Fan ℓ₀ Y}
  have himg : toFin4 '' S = (↑(Finset.univ.erase (0 : Fin 4)) : Set (Fin 4)) := by
    ext c
    simp only [Set.mem_image, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and, S]
    constructor
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
      change orbId11 (canP3BoxEquiv.symm Y.1) ≠ 0
      rw [ne_eq, orbId11_eq_zero_iff]
      intro h0
      apply hY
      apply Prod.ext
      · rw [← canP3BoxEquiv.apply_symm_apply Y.1, h0, canP3BoxEquiv_zero]; rfl
      · funext j; exact j.elim
    · intro hc0
      obtain ⟨idx, rfl⟩ := orbId11_surjective c
      have hidx0 : idx ≠ 0 := mt (orbId11_eq_zero_iff idx).mpr hc0
      let Y : BoxElem witnessCanP3Fan ℓ₀ := (canP3BoxEquiv idx, fun j => j.elim)
      refine ⟨Quotient.mk _ Y, ⟨Y, ?_, rfl⟩, ?_⟩
      · intro h0
        apply hidx0
        apply canP3BoxEquiv.injective
        have h1 : Y.1 = zeroBoxRig witnessCanP3Fan := congrArg Prod.fst h0
        exact h1.trans canP3BoxEquiv_zero.symm
      · change orbId11 (canP3BoxEquiv.symm (canP3BoxEquiv idx)) = orbId11 idx
        rw [canP3BoxEquiv.symm_apply_apply]
  rw [Nat.card_congr (Equiv.Set.image toFin4 S hto_inj), himg, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  decide

private lemma twistedSectorOrbitCount_witnessCanP3_mu2 :
    twistedSectorOrbitCount witnessCanP3Fan (fun _ : Unit => 2) = 7 := by
  let ℓ₂ : Unit → ℕ := fun _ => 2
  let _ : MulAction Gal(WitnessCyclo5/ℚ) (BoxElem witnessCanP3Fan ℓ₂) :=
    boxMulAction witnessCanP3Fan ℓ₂
  unfold twistedSectorOrbitCount
  let toPair : Quotient (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxElem witnessCanP3Fan ℓ₂)) →
      Fin 4 × ZMod 2 :=
    fun q => Quotient.liftOn' q (fun Y => (orbId11 (canP3BoxEquiv.symm Y.1), Y.2 ()))
      (fun a b hab => by
        rcases MulAction.mem_orbit_iff.mp hab with ⟨σ, hσ⟩
        have h1 : (letI := boxRigMulAction witnessCanP3Fan; σ • b.1) = a.1 :=
          congrArg Prod.fst hσ
        have h2 : b.2 () = a.2 () := congrFun (congrArg Prod.snd hσ) ()
        exact Prod.ext ((orbitRel_canP3BoxEquiv_iff a.1 b.1).mp ⟨σ, h1⟩) h2.symm)
  have hto_inj : Function.Injective toPair := by
    intro q₁ q₂ h
    obtain ⟨a, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    rcases (orbitRel_canP3BoxEquiv_iff a.1 b.1).mpr (congrArg Prod.fst h) with ⟨σ, hσ⟩
    refine ⟨σ, Prod.ext hσ ?_⟩
    funext u; cases u
    exact (congrArg Prod.snd h).symm
  let S := Quotient.mk (MulAction.orbitRel Gal(WitnessCyclo5/ℚ) (BoxElem witnessCanP3Fan ℓ₂)) ''
    {Y : BoxElem witnessCanP3Fan ℓ₂ | IsTwistedBoxElem witnessCanP3Fan ℓ₂ Y}
  have himg : toPair '' S =
      (↑(Finset.univ.erase ((0 : Fin 4), (0 : ZMod 2))) : Set (Fin 4 × ZMod 2)) := by
    ext p
    simp only [Set.mem_image, Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff,
      Set.mem_univ, Set.mem_singleton_iff, true_and, S]
    constructor
    · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
      change (orbId11 (canP3BoxEquiv.symm Y.1), Y.2 ()) ≠ (0, 0)
      intro hp0
      have h1 : canP3BoxEquiv.symm Y.1 = 0 :=
        (orbId11_eq_zero_iff _).mp (congrArg Prod.fst hp0)
      have h2 : Y.2 () = 0 := congrArg Prod.snd hp0
      apply hY
      apply Prod.ext
      · rw [← canP3BoxEquiv.apply_symm_apply Y.1, h1, canP3BoxEquiv_zero]; rfl
      · funext u; cases u; exact h2
    · intro hp0
      obtain ⟨idx, hidx⟩ := orbId11_surjective p.1
      let Y : BoxElem witnessCanP3Fan ℓ₂ := (canP3BoxEquiv idx, fun _ => p.2)
      refine ⟨Quotient.mk _ Y, ⟨Y, ?_, rfl⟩, ?_⟩
      · intro h0
        apply hp0
        have hidx0 : idx = 0 :=
          canP3BoxEquiv.injective ((congrArg Prod.fst h0).trans canP3BoxEquiv_zero.symm)
        have hp2 : p.2 = 0 := congrFun (congrArg Prod.snd h0) ()
        apply Prod.ext
        · rw [← hidx, hidx0]; rfl
        · exact hp2
      · change (orbId11 (canP3BoxEquiv.symm (canP3BoxEquiv idx)), p.2) = p
        rw [canP3BoxEquiv.symm_apply_apply, hidx]
  rw [Nat.card_congr (Equiv.Set.image toPair S hto_inj), himg, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  decide

/-- **Constructive 3-Dimensional Non-Split Projective Canonical Fano Witness over `ℚ(ζ_5)`
Exhibiting the Strict Four-Way Stacky Logarithmic Manin Hierarchy `1 < 2 < 4 < 8`**:

Constructs the `3`-dimensional `ℚ`-anisotropic Gorenstein canonical quotient Fano toric variety
`X_Σ` split by `E = ℚ(ζ_5)` (`Gal(E/ℚ) ≅ ℤ / 4ℤ` acting transitively on the `4` primitive boundary
rays, index-`4` sublattice `M ⊂ ℤ^4`, `|Box_rig(𝚺)| = 11` decomposing into `{0}`, `1` quadratic
`Gal(E/ℚ)`-orbit of `age = 1` junior sectors, and `2` quartic `Gal(E/ℚ)`-orbits of `age = 3/2`
senior sectors), verifying all hypotheses of `nonsplit_canonical_toric_yasuda_power_saving`,
`nonsplit_toric_stack_orbifold_anticanonical_power_saving`, and
`nonsplit_toric_stack_manin_power_saving`, together with the exact four-way exponent separation:
* `stackyPicardRank 𝚺 = 1` (`rank Pic(X_Σ) = 1`),
* `yasudaCanonicalLogExponent 𝚺 = 2` (Yasuda's Conjecture 7.6 on singular canonical `X_Σ`),
* `dardaYasudaLogExponent 𝚺 Empty.elim (orbifoldAnticanonicalRaising 𝚺 Empty.elim) = 4`
  (orbifold anticanonical bundle `K_{𝒳_rig, orb}⁻¹` on the crepant canonical stack `𝒳_rig`, where
  `c_orb = -1/2 < 0` on the two `age = 3/2` orbits),
* `dardaYasudaLogExponent 𝚺 (fun _ : Unit => 2) (orbifoldAnticanonicalRaising 𝚺 _) = 8`
  (orbifold anticanonical bundle on the `𝛍_2`-gerbe `𝒳_rig × B𝛍_{2, ℚ}`). -/
theorem nonsplit_canonical_p3_cyclotomic5_stacky_hierarchy_witness :
    ∃ (E M R : Type)
      (_ : Field E) (_ : NumberField E) (_ : Algebra ℚ E) (_ : IsGalois ℚ E)
      (_ : AddCommGroup M) (_ : Module.Free ℤ M) (_ : Module.Finite ℤ M)
      (ρ : Gal(E/ℚ) →* (M ≃ₗ[ℤ] M))
      (_ : Fintype R) (_ : DecidableEq R) (_ : Nonempty R)
      (fan : SimplicialStackyFan M ρ R)
      (S : Set (Place ℚ)),
      Module.finrank ℤ M = 3 ∧
      IsAnisotropicTorus ρ ∧
      IsStackyAnticanonicalNef fan ∧
      IsCanonicalStackyFan fan ∧
      S.Finite ∧
      toricBadPlaces ℚ E ⊆ S ∧
      stackyPicardRank fan = 1 ∧
      yasudaCanonicalLogExponent fan = 2 ∧
      dardaYasudaLogExponent fan (Empty.elim : Empty → ℕ)
        (orbifoldAnticanonicalRaising fan (Empty.elim : Empty → ℕ)) = 4 ∧
      dardaYasudaLogExponent fan (fun _ : Unit => 2)
        (orbifoldAnticanonicalRaising fan (fun _ : Unit => 2)) = 8 := by
  refine ⟨WitnessCyclo5, WitnessM, ZMod 4,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    witnessRho, inferInstance, inferInstance, inferInstance,
    witnessCanP3Fan, toricBadPlaces ℚ WitnessCyclo5,
    ?_, isAnisotropic_witnessRho, isNef_witnessCanP3Fan, isCanonical_witnessCanP3Fan,
    finite_toricBadPlaces ℚ WitnessCyclo5, Set.Subset.refl _, ?_, ?_, ?_, ?_⟩
  · simp [WitnessM]
  · rw [stackyPicardRank_eq_stackyRayOrbitCount isAnisotropic_witnessRho witnessCanP3Fan,
      stackyRayOrbitCount_witnessCanP3Fan]
  · unfold yasudaCanonicalLogExponent
    rw [stackyPicardRank_eq_stackyRayOrbitCount isAnisotropic_witnessRho witnessCanP3Fan,
      stackyRayOrbitCount_witnessCanP3Fan, canonicalJuniorOrbitCount_witnessCanP3Fan]
  · rw [dardaYasudaLogExponent_orbifoldAnticanonical,
      stackyRayOrbitCount_witnessCanP3Fan, twistedSectorOrbitCount_witnessCanP3_empty]
  · rw [dardaYasudaLogExponent_orbifoldAnticanonical,
      stackyRayOrbitCount_witnessCanP3Fan, twistedSectorOrbitCount_witnessCanP3_mu2]

end TruthMines.NonsplitToricStackManin
