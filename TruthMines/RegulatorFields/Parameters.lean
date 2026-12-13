module

public import TruthMines.RegulatorFields.TraceLattice

/-!
# Simultaneous multiplicative and additive parameters

The determinant parameter is multiplicative in an integral lattice.
The coordinates of unit columns are linear on a rational vector space.
All logarithmic and ordinary derivatives, respectively, may be specified
at will, subject to these linear constraints.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

variable {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module ℚ V]

structure Parameters (k : Type) [Field k] [Algebra k K] (Λ : Submodule ℤ V)
    (W : Submodule ℚ K) where
  η : V → K
  χ : K →ₗ[ℚ] K
  ne : ∀ v ∈ Λ, η v ≠ 0
  add : ∀ v ∈ Λ, ∀ w ∈ Λ, η (v+w) = η v * η w
  vary : ∀ (t : V →ₗ[ℚ] K) (h : K →ₗ[ℚ] K), ∃ D : Derivation k K K,
    (∀ v ∈ Λ, D (η v) = η v * t v) ∧ ∀ x ∈ W, D (χ x) = h x

namespace Pencil

variable {k A G : Type} [Field k] [Algebra k K] {I U : A → Type}
  [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G]
  (S : Pencil k K A G I U)

/-- The total space of scalar entries of all auxiliary columns. -/
def space : Submodule ℚ K := ⨆ a, S.auxSpace a

theorem parameters [Finite A] (r : Reduction k K) (hr : ∀ a, r.Based (S.R a).det) :
    ∃ C : Parameters k S.lattice S.space,
      (∀ a, C.η (S.weight a) = (S.R a).det) ∧ S.Normalizes C.χ := by
  obtain ⟨η,he,hη⟩ := S.integrate r hr
  obtain ⟨χ,hχ⟩ := S.exists_normalization
  refine ⟨⟨η, χ, fun v hv => (hη v hv).1.ne_zero, ?_, ?_⟩, he, hχ⟩
  · intro v hv w hw
    exact (hη _ (S.lattice.add_mem hv hw)).unique ((hη v hv).mul (hη w hw))
  · intro t h
    obtain ⟨D,hD,hb⟩ := S.prescribe hχ t h
    refine ⟨D, fun v hv => (hη v hv).2 D t hD, fun x hx => ?_⟩
    exact Submodule.iSup_induction S.auxSpace (motive := fun x => D (χ x) = h x) hx
      hb (by simp) (fun _ _ ha hb => by rw [map_add, map_add, map_add, ha, hb])

end Pencil
end TruthMines.RegulatorFields
