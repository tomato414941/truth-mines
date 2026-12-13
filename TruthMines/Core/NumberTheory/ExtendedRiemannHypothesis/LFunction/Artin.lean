-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math (commit 0a7d702b) for TruthMines.Core.
-- Modified for Truth Mines. Import the consolidated definitions and retain
-- the quotient map, extension and invariant dimension in the Euler model.
module

public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Orders
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors
public import TruthMines.Core.NumberTheory.Transcendence.Arith.Relative
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ArtinScalars
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Galois
import TruthMines.Core.NumberTheory.Transcendence.Arith.Local.FiniteLevel
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Transport for Artin L-functions

Identify Euler factors of an external finite-Galois representation
with those in `TruthMines.Core.NumberTheory.Transcendence.Artin`. We pass to an algebraic model
(`ArtinScalars`) and transport the Galois extension to subfields of ℂ
(`LFunction.Galois`). We match *all* finite primes and choices of
arithmetic Frobenius by choosing appropriate absolute Frobenius lifts
(`finiteLevelAt`) and checking the Euler polynomials. Thus the
meromorphic continuation and strip-divisor assertion carry over.

The inflation argument follows OpenAI's proof of `eulerWith_comp`
for Artin representations over ℚ.
-/

namespace TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis

open NumberField
open TruthMines.Core.NumberTheory.Transcendence TruthMines.Core.NumberTheory.Transcendence.Artin TruthMines.Core.NumberTheory.Transcendence.Arith Local

open scoped Classical

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsGalois K L]

private lemma eulerWith_comp {G H : Type} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] (V : Artin qbar H)
    (f : G →* H) (hf : Continuous f)
    (U : Subgroup G) (I : Subgroup H) (h : U.map f = I)
    (g : G) (hg : g ∈ Subgroup.normalizer U) :
    ∃ h', (V.comp f hf).eulerWith U g hg = V.eulerWith I (f g) h' := by
  subst I
  refine ⟨Subgroup.le_normalizer_map f ⟨_, hg, rfl⟩, ?_⟩
  have he : (V.comp f hf).invariants U = V.invariants (U.map f) := by
    ext
    rw [mem_invariants, mem_invariants]
    exact ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h _ ⟨x, hx, rfl⟩⟩
  unfold eulerWith onInvariants
  rw [← (LinearEquiv.ofEq _ _ he).charpoly_conj]
  rfl

/-- Transport to the absolute representation framework, preserving Euler polynomials. -/
private theorem exists_abs [ComplexTheory] (A : Artin qbar Gal(L/K)) :
    ∃ (k l : IntermediateField ℚ ℂ) (_ : NumberField k) (_ : NumberField l)
        (B : Artin qbar (GK k)) (t : FinPlace K ≃ FinPlace k) (f : GK k →* Gal(L/K)),
      k ≤ l ∧ Nonempty (k ≃+* K) ∧ Nonempty (l ≃+* L) ∧
      Function.Surjective f ∧ GKrel k l = f.ker ∧
      GKrel k l ≤ B.ρ.ker ∧ Module.finrank qbar B.ρ.invariants = Module.finrank qbar A.ρ.invariants ∧
      (∀ v, (t v).asIdeal.absNorm = v.asIdeal.absNorm) ∧
      ∀ (v : FinPlace K) (w : FinPlace L), w.asIdeal.LiesOver v.asIdeal →
        ∀ g : Gal(L/K), IsArithFrobAt (𝓞 K) g w.asIdeal →
          ∃ hg, B.localPoly (t v) = A.eulerWith (w.asIdeal.inertia Gal(L/K)) g hg := by
  obtain ⟨k, l, h, _, _, he⟩ := exists_square K L
  let := incAlg h
  obtain ⟨hgal, ⟨e⟩⟩ := he
  have := (normal_GKrel_iff h).mpr hgal
  let f := e.gal.toMonoidHom.comp (restrictRel h)
  have hf : Continuous f :=
    (continuous_of_discreteTopology : Continuous e.gal).comp (continuous_restrictRel h)
  have hsurj : Function.Surjective f := e.gal.surjective.comp (restrictRel_surjective h)
  have hk : f.ker = GKrel k l :=
    (MonoidHom.ker_comp_of_injective _ _ e.gal.injective).trans (ker_restrictRel h)
  refine ⟨k, l, inferInstance, inferInstance, A.comp f hf, finPlaceEquiv e.bot, f,
    h, ⟨e.bot⟩, ⟨e.top⟩, hsurj, hk.symm, ?_, ?_, absNorm_finPlaceEquiv _, ?_⟩
  · intro g hg
    change A.ρ (f g) = 1
    rw [show f g = 1 from (show g ∈ f.ker by rwa [hk]), map_one]
  · rw [← pair_triv, ← pair_triv, ← pair_comp _ _ f hf hsurj]
    exact pair_congr_left _ (by ext; simp)
  intro v w hw g hg
  -- Match both primes by a single p-adic embedding.
  obtain ⟨p, hp, ι, hl⟩ : ∃ (p : ℕ) (_ : Fact p.Prime) (ι : qbar →+* Qpbar p),
      finPlace l ι = finPlaceEquiv e.top w := ⟨_, _, exists_finPlace _ _⟩
  have hk : finPlaceEquiv e.bot v = finPlace k ι := by
    rw [← FinPlace.liesOver_iff.mp hw, ← e.below, ← hl]
    exact comap_finPlace ι h
  -- Lift the Frobenius element.
  have hi : (inertiaAt k ι).map f = w.asIdeal.inertia Gal(L/K) := by
    unfold f
    rw [← Subgroup.map_map, (finiteLevelAt h ι).inertia, hl, e.inertia]
  obtain ⟨g', rfl⟩ := e.gal.surjective g
  rw [← e.frob, ← hl, ← (finiteLevelAt h ι).frobenius] at hg
  obtain ⟨σ, hσ, rfl⟩ := hg
  -- Poly under inflation.
  obtain ⟨hn, heq⟩ := (ComplexTheory.atField k).poly (A.comp f hf) ι σ hσ
  rw [hk, heq]
  exact eulerWith_comp A f hf _ _ hi σ hn

open Polynomial in
private theorem eval_reverse_charpoly {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : Module.End ℂ V) (z : ℂ) :
    T.charpoly.reverse.eval z = LinearMap.det (1 - z • T) := by
  let b := Module.Free.chooseBasis ℂ V
  rw [← LinearMap.det_toMatrix b, ← T.charpoly_toMatrix b,
    Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_evalRingHom,
    RingHom.map_det, map_sub, map_one]
  congr 1
  ext i j
  simp
  exact mul_comm _ _

/-- Realize a complex Artin representation by an absolute representation with
matching Euler factors. Keep the extension and the dimension of invariants. -/
public theorem artinEulerModel [ComplexTheory] (V : Artin ℂ Gal(L/K)) :
    ∃ (k l : IntermediateField ℚ ℂ) (_ : NumberField k) (_ : NumberField l)
        (B : Artin qbar (GK k)) (t : FinPlace K ≃ FinPlace k) (f : GK k →* Gal(L/K)),
      k ≤ l ∧ Nonempty (k ≃+* K) ∧ Nonempty (l ≃+* L) ∧
      Function.Surjective f ∧ GKrel k l = f.ker ∧
      GKrel k l ≤ B.ρ.ker ∧ Module.finrank qbar B.ρ.invariants = Module.finrank ℂ V.ρ.invariants ∧
      HasArtinEulerFactors V.ρ (fun v => B.eulerDen (t v)) := by
  obtain ⟨A, h⟩ := exists_character_model qbar V
  obtain ⟨k, l, _, _, B, t, f, e, ha, hl, hf, hk, hb, hd, hn, hp⟩ := exists_abs A
  refine ⟨k, l, inferInstance, inferInstance, B, t, f, e, ha, hl, hf, hk, hb, ?_, ?_, ?_, ?_⟩
  · rw [hd, ← invariants_baseChange A ℂ, ← pair_triv, ← pair_triv]
    exact pair_congr_right _ h
  · intro v
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    exact ⟨w, FinPlace.liesOver_iff.mpr hw⟩
  · intro w
    have := Ideal.finiteQuotientOfFreeOfNeBot w.asIdeal w.ne_bot
    exact IsArithFrobAt.exists_of_isInvariant _ _ _
  intro v w hw g hg
  obtain ⟨hg', he⟩ := hp v w hw g hg
  let T := V.onInvariants _ g hg'
  -- Read off the inclusion needed to restrict V.ρ g.
  refine ⟨fun x hx => (T ⟨x, hx⟩).prop, fun s => ?_⟩
  change ((B.localPoly (t v)).eval₂ (algebraMap qbar ℂ)
      (((t v).asIdeal.absNorm : ℂ) ^ (-s))) = _
  rw [hn, he, ← Polynomial.eval_map, map_eulerWith h, eulerWith, eval_reverse_charpoly]
  rfl

/-- Corollary 1.2 (Artin): external transport. -/
public theorem artinCriticalStrip_of_nonvanishing [ComplexTheory]
    (h : ArtinNonvanishing) : ArtinCriticalStrip := by
  intro K L _ _ _ _ _ _ V _ _ _ ρ
  let A : Artin ℂ Gal(L/K) :=
    { V := V
      ρ := ρ
      isOpen_ker := isOpen_discrete _ }
  obtain ⟨k, _, _, _, B, t, _, _, _, _, _, _, _, _, hB⟩ := artinEulerModel A
  refine ⟨_, hB, fun S => ?_⟩
  let S' := S.map t.toEmbedding
  have hs := ((ComplexTheory.atField k).spec B S' _).mpr rfl
  refine ⟨_, ⟨hs.nf, ?_, (ComplexTheory.atField k).ne B S'⟩, ?_⟩
  · intro s h1
    simpa [Function.comp_def, S'] using (t.hasProd_iff).mpr (hs.euler s h1)
  · intro s h0 h1 hoff
    have hn := h k B S' s h0 h1 hoff
    have hf := hs.nf (Set.mem_univ s)
    exact ⟨hf.meromorphicOrderAt_nonneg_iff_analyticAt.mp
        (hf.meromorphicOrderAt_eq_zero_iff.mpr hn).ge, hn⟩

end TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
