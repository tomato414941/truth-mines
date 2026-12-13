module

public import TruthMines.RegulatorFields.Rationality
public import TruthMines.Core.NumberTheory.Transcendence.PadicLogarithms.Regulators

/-!
# Cofactors at fixed prime powers

Index the rows and columns by the actual prime ideals over p. We take
all systems of elements generating the prescribed ideals, allowing
distinct exponents at the different primes. Equality of principal ideals
identifies this set with the full family of ordinary unit variations.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence.PadicLogarithms
open NumberField IntermediateField Matrix
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {I : Type} [Fintype I] [DecidableEq I]

/-- Local norm logarithm in the common ambient field, indexed by the prime ideal. -/
def primeLog (x : F) (v : PrimeAbove F p) : ℂ_[p] :=
  algebraMap ℚ_[p] ℂ_[p] (localNormLog x v)

lemma primeLog_eq (x : F) (v : PPlace F p) :
    primeLog x (primeAboveEquiv F p v) = entry x v := by
  rw [primeLog, localNormLog_eq, entry]

/-- Scalar unit logarithms over *all* primes, independent of any deletion. -/
def unitLogs (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime] :
    Submodule ℚ ℂ_[p] :=
  Submodule.span ℚ (Set.range fun z : (𝓞 F)ˣ × PrimeAbove F p => primeLog (unitVal z.1) z.2)

omit [DecidableEq I] in
lemma Data.unitSpace_eq (D : Data F p I) : D.unitSpace = unitLogs F p := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u,i⟩,rfl⟩
    exact Submodule.subset_span ⟨(u, primeAboveEquiv F p (D.row i).val),primeLog_eq _ _⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨u,v⟩,rfl⟩
    obtain ⟨w,rfl⟩ := (primeAboveEquiv F p).surjective v
    change primeLog (unitVal u) _ ∈ D.unitSpace
    rw [primeLog_eq]
    have hi (i : I) : entry (unitVal u) (D.row i).val ∈ D.unitSpace :=
      Submodule.subset_span ⟨(u,i),rfl⟩
    by_cases hw : w = D.omitRow
    · rw [hw]
      have h := D.unitSpace.sum_mem (t := Finset.univ) fun i _ => hi i
      rw [D.sum_retained _ (sum_units u p)] at h
      exact D.unitSpace.neg_mem_iff.mp h
    · obtain ⟨i,he⟩ := D.row.surjective ⟨w,hw⟩
      simpa only [he] using hi i

/-- Order a cofactor by deleting any row and any column. -/
structure Deletion (F : Type) [Field F] [NumberField F] (p : ℕ) (I : Type) where
  r : PrimeAbove F p
  s : PrimeAbove F p
  row : I ≃ {v // v ≠ r}
  col : I ≃ {v // v ≠ s}

namespace Deletion

variable (d : Deletion F p I)

/-- All generators of the indicated prime powers, as an explicit set. -/
def generators (n : I → ℕ) : Set (I → 𝓞 F) :=
  {a | ∀ j, Ideal.span {a j} = (d.col j).val.val.asIdeal ^ n j}

def value (a : I → 𝓞 F) : ℂ_[p] :=
  (Matrix.of fun i j => primeLog (a j : F) (d.row i).val).det

/-- Take the field of the *entire* set of values at these exponents. -/
def field (n : I → ℕ) : IntermediateField (cpAlg p) ℂ_[p] :=
  adjoin (cpAlg p) (d.value '' d.generators n)

omit [Fact p.Prime] [Fintype I] [DecidableEq I] in
lemma exists_powers :
    ∃ n : I → ℕ, (∀ j, 0 < n j) ∧ (d.generators n).Nonempty := by
  choose a n h using fun j => FinPlace.exists_power_principal (d.col j).val.val
  exact ⟨n, fun j => (h j).1, a, fun j => (h j).2⟩

def remaining (r : PrimeAbove F p) :
    {v // v ≠ r} ≃ {w // w ≠ (primeAboveEquiv F p).symm r} :=
  (primeAboveEquiv F p).symm.subtypeEquiv fun _ =>
    (primeAboveEquiv F p).symm.injective.ne_iff.symm

def data {n : I → ℕ} (hn : ∀ j, 0 < n j) {a : I → 𝓞 F} (ha : a ∈ d.generators n) :
    Data F p I :=
  ⟨(primeAboveEquiv F p).symm d.r, (primeAboveEquiv F p).symm d.s,
   d.row.trans (remaining d.r), d.col.trans (remaining d.s), fun j => a j,
   fun j => ⟨a j, n j, ⟨hn j, ha j⟩, rfl⟩⟩

variable {n : I → ℕ} (hn : ∀ j, 0 < n j) {a : I → 𝓞 F} (ha : a ∈ d.generators n)

lemma value_mul (f : I → (𝓞 F)ˣ) :
    d.value (fun j => a j * (f j).val) = (d.data hn ha).cofactor f := by
  unfold value Data.cofactor
  congr 1
  refine Matrix.ext fun i j => ?_
  have he := primeLog_eq ((a j : F) * unitVal (f j)) ((primeAboveEquiv F p).symm (d.row i).val)
  rw [Equiv.apply_symm_apply] at he
  exact he

lemma all_values :
    d.value '' d.generators n = Set.range (d.data hn ha).cofactor := by
  ext z
  constructor
  · rintro ⟨b,hb,rfl⟩
    have hu (j : I) : ∃ u : (𝓞 F)ˣ, a j * u.val = b j :=
      Ideal.span_singleton_eq_span_singleton.mp ((ha j).trans (hb j).symm)
    choose f hf using hu
    exact ⟨f, (d.value_mul hn ha f).symm.trans (congrArg d.value (funext hf))⟩
  · rintro ⟨f,rfl⟩
    refine ⟨_, fun j => ?_, d.value_mul hn ha f⟩
    exact (Ideal.span_singleton_eq_span_singleton.mpr (show Associated (a j)
      (a j * (f j).val) from ⟨f j,rfl⟩)).symm.trans (ha j)

lemma field_eq : d.field n = (d.data hn ha).field := by
  rw [field, d.all_values hn ha, Data.field]

lemma value_eq : d.value a = (d.data hn ha).base.det := by
  unfold value Data.base
  congr 1
  refine Matrix.ext fun i j => ?_
  have he := primeLog_eq (a j : F) ((primeAboveEquiv F p).symm (d.row i).val)
  rw [Equiv.apply_symm_apply] at he
  exact he

variable [Nonempty I]

/-- Every admissible set of positive exponents gives a purely transcendental
field. Any one chosen cofactor can serve as the first rational generator. -/
theorem rational (hn : ∀ j, 0 < n j) (ha : a ∈ d.generators n) :
    ∃ χ : ℂ_[p] →ₗ[ℚ] ℂ_[p], ∀ {ι : Type} (b : Module.Basis ι ℚ (unitLogs F p)),
      let t := fun j : Option ι => j.elim (d.value a) (fun i => χ (b i))
      AlgebraicIndependent (cpAlg p) t ∧ d.field n = adjoin (cpAlg p) (Set.range t) := by
  let D := d.data hn ha
  rw [← D.unitSpace_eq, d.value_eq hn ha, d.field_eq hn ha]
  obtain ⟨χ,hχ⟩ := D.rational
  refine ⟨χ, fun {ι} b => ?_⟩
  have he : (fun j : Option ι => j.elim D.base.det (fun i => χ (b i))) = D.parameters χ b :=
    funext fun j => by cases j <;> rfl
  change AlgebraicIndependent (cpAlg p) (fun j : Option ι => j.elim D.base.det (fun i => χ (b i))) ∧
    D.field = adjoin (cpAlg p) (Set.range (fun j : Option ι => j.elim D.base.det (fun i => χ (b i))))
  rw [he]
  exact hχ b

/-- Count the parameters using all places, with no choice of base generators. -/
theorem trdeg (hn : ∀ j, 0 < n j) (h : (d.generators n).Nonempty) :
    Algebra.trdeg (cpAlg p) (d.field n) = Module.rank ℚ (unitLogs F p) + 1 := by
  obtain ⟨a,ha⟩ := h
  rw [d.field_eq hn ha, Data.trdeg, Data.unitSpace_eq]

end Deletion
end TruthMines.RegulatorFields
