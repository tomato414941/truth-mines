module

public import TruthMines.ZetaMultiplicity.ArtinOrder
public import TruthMines.ZetaMultiplicity.RemoveFactors
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Artin
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.Uniqueness
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticContinuation

/-!
# A criterion for regularity of complex Artin L-functions

When the zeta orders of the base and extension coincide, the order
of each Artin factor is the common order times the dimension of
invariants. This applies to every complex representation, with any
finite set of Euler factors omitted.
-/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith Artin CFT NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

namespace TruthMines.ZetaMultiplicity

variable {K M V : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] [IsGalois K M] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem exists_artin_orders (ρ : Representation ℂ Gal(M/K) V) :
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → zetaOrder K s = zetaOrder M s →
        meromorphicOrderAt L s =
          ((Module.finrank ℂ ρ.invariants : ℤ) * zetaOrder M s : ℤ) := by
  let := classFieldTheory
  let := Thesis.assemblyStepLTheory.{0}
  let := Artin.Euler.theory
  let A : Artin ℂ Gal(M/K) := { V := V, ρ := ρ, isOpen_ker := isOpen_discrete _ }
  obtain ⟨k, l, _, _, B, t, f, e, ⟨a⟩, ⟨b⟩, hf, hk, hb, hd, he⟩ := artinEulerModel A
  refine ⟨_, he, fun S => ?_⟩
  let S' := S.map t.toEmbedding
  have hs := ((ComplexTheory.atField k).spec B S' _).mpr rfl
  refine ⟨B.complexL S', ⟨hs.nf, ?_, (ComplexTheory.atField k).ne B S'⟩, ?_⟩
  · intro s h1
    simpa [Function.comp_def, S'] using (t.hasProd_iff).mpr (hs.euler s h1)
  intro s hl hu hz
  have hz' : zetaOrder k s = zetaOrder l s := by rw [zetaOrder_congr a, zetaOrder_congr b, hz]
  have hn : s ≠ 1 := by rintro rfl; simp at hu
  rw [ordL_eq, order_omit B S' hl, Heilbronn.artin_order e f hf hk hn hz' hb,
    zetaOrder_congr b, hd]

theorem artin_order_of_equal {ρ : Representation ℂ Gal(M/K) V} {D S L}
    (hd : HasArtinEulerFactors ρ D) (hL : IsLFunction D S L)
    {s : ℂ} (hl : 0 < s.re) (hu : s.re < 1) (hz : zetaOrder K s = zetaOrder M s) :
    meromorphicOrderAt L s =
      ((Module.finrank ℂ ρ.invariants : ℤ) * zetaOrder M s : ℤ) := by
  obtain ⟨D', hd', h⟩ := exists_artin_orders ρ
  obtain rfl := hd.unique hd'
  obtain ⟨L', hL', ho⟩ := h S
  rw [hL.unique hL', ho s hl hu hz]

end TruthMines.ZetaMultiplicity
