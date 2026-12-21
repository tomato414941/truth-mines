module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Continuous first group cohomology and inflation–restriction

For a topological group acting on a discrete module, use the canonical
image of locally constant cocycles in Mathlib's first group cohomology.
Inflation–restriction on these classes is the degree-one continuous
exact sequence; cf. Conrad, Galois representations, Proposition 0.107.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

open CategoryTheory Rep Representation groupCohomology

universe u

variable {k G H : Type u} [CommRing k] [Group G] [Group H]
  [TopologicalSpace G] [TopologicalSpace H]

/-- Locally constant cocycles, with the coefficient module viewed as discrete. -/
def locallyConstantCocycles (A : Rep k G) : Submodule k (cocycles₁ A) where
  carrier := {z | IsLocallyConstant (z : G → A)}
  zero_mem' := IsLocallyConstant.zero
  add_mem' ha hb := ha.add hb
  smul_mem' a _z hz := hz.comp (fun x => a • x)

/-- Continuous degree-one cohomology, canonically inside abstract H¹. -/
def H1Continuous (A : Rep k G) : Submodule k (H1 A) :=
  (locallyConstantCocycles A).map (H1π A).hom

theorem mem_H1Continuous_iff (A : Rep k G) (x : H1 A) :
    x ∈ H1Continuous A ↔ ∃ z : cocycles₁ A, IsLocallyConstant (z : G → A) ∧ H1π A z = x :=
  Iff.rfl

theorem map_mem_H1Continuous (f : G →* H) (hf : Continuous f)
    {A : Rep k H} {B : Rep k G} (φ : res f A ⟶ B)
    {x : H1 A} (hx : x ∈ H1Continuous A) :
    groupCohomology.map f φ 1 x ∈ H1Continuous B := by
  obtain ⟨z,hz,rfl⟩ := (mem_H1Continuous_iff A x).1 hx
  refine ⟨mapCocycles₁ f φ z, ?_, ?_⟩
  · change IsLocallyConstant (mapCocycles₁ f φ z : G → B)
    rw [coe_mapCocycles₁]
    exact (hz.comp_continuous hf).comp φ.hom.toLinearMap
  · exact (H1π_comp_map_apply f φ z).symm

/-- Functoriality on continuous classes for a continuous group homomorphism. -/
def mapContinuous (f : G →* H) (hf : Continuous f)
    {A : Rep k H} {B : Rep k G} (φ : res f A ⟶ B) :
    H1Continuous A →ₗ[k] H1Continuous B :=
  ((groupCohomology.map f φ 1).hom.comp (H1Continuous A).subtype).codRestrict _
    (fun x => map_mem_H1Continuous f hf φ x.prop)

theorem coboundary_locallyConstant (A : Rep k G)
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    {z : G → A} (hz : z ∈ coboundaries₁ A) : IsLocallyConstant z := by
  obtain ⟨a,ha⟩ := hz
  subst z
  exact (horbit a).sub (IsLocallyConstant.const a)

theorem cocycle_locallyConstant_iff_class (A : Rep k G)
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    (z : cocycles₁ A) :
    H1π A z ∈ H1Continuous A ↔ IsLocallyConstant (z : G → A) := by
  constructor
  · intro h
    obtain ⟨z',hz',he⟩ := (mem_H1Continuous_iff A (H1π A z)).1 h
    have hd := coboundary_locallyConstant A horbit ((H1π_eq_iff z z').1 he.symm)
    convert hd.add hz' using 1
    ext g
    exact (sub_add_cancel _ _).symm
  · intro h
    exact ⟨z,h,rfl⟩

variable (A : Rep k G) (N : Subgroup G) [N.Normal]

/-- The inflation on continuous H¹. The quotient carries its quotient topology. -/
def inflation :
    H1Continuous (A.quotientToInvariants N) →ₗ[k] H1Continuous A :=
  mapContinuous (QuotientGroup.mk' N) QuotientGroup.continuous_mk
    (Rep.ofHom (A.ρ.quotientToInvariants_lift N))

/-- The restriction on continuous H¹ to the normal subgroup. -/
def restriction :
    H1Continuous A →ₗ[k] H1Continuous (res N.subtype A) :=
  mapContinuous N.subtype continuous_subtype_val (𝟙 _)

theorem inflation_apply_val (x : H1Continuous (A.quotientToInvariants N)) :
    (inflation A N x).val = (H1InfRes A N).f x.val :=
  rfl

theorem restriction_apply_val (x : H1Continuous A) :
    (restriction A N x).val = (H1InfRes A N).g x.val :=
  rfl

theorem inflation_injective : Function.Injective (inflation A N) := by
  intro x y h
  apply Subtype.ext
  exact (ModuleCat.mono_iff_injective (H1InfRes A N).f).1 inferInstance
    (congrArg Subtype.val h)

theorem continuous_of_inflation_continuous
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a))
    {x : H1 (A.quotientToInvariants N)}
    (hx : (H1InfRes A N).f x ∈ H1Continuous A) :
    x ∈ H1Continuous (A.quotientToInvariants N) := by
  induction x using H1_induction_on with
  | h z =>
      let φ : res (QuotientGroup.mk' N) (A.quotientToInvariants N) ⟶ A :=
        Rep.ofHom (A.ρ.quotientToInvariants_lift N)
      have e : (H1InfRes A N).f (H1π _ z) =
          H1π A (mapCocycles₁ (QuotientGroup.mk' N) φ z) :=
        H1π_comp_map_apply _ φ z
      rw [e] at hx
      have hc := (cocycle_locallyConstant_iff_class A horbit _).1 hx
      refine ⟨z, ?_, rfl⟩
      have hpre : IsLocallyConstant ((z : G ⧸ N → A.quotientToInvariants N) ∘
          (QuotientGroup.mk : G → G ⧸ N)) := by
        apply IsLocallyConstant.desc _ Subtype.val _ Subtype.val_injective
        rw [coe_mapCocycles₁] at hc
        exact hc
      intro U
      exact (QuotientGroup.isQuotientMap_mk N).isOpen_preimage.1 (hpre U)

/-- Continuous inflation–restriction in degree one, with no finiteness
restriction on the discrete coefficient module. -/
theorem inflation_restriction_exact
    (horbit : ∀ a : A, IsLocallyConstant (fun g : G => A.ρ g a)) :
    Function.Exact (inflation A N) (restriction A N) := by
  have he : Function.Exact (H1InfRes A N).f (H1InfRes A N).g :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 (H1InfRes_exact A N)
  intro x
  constructor
  · intro hx
    have hx' : (H1InfRes A N).g x.val = 0 := congrArg Subtype.val hx
    obtain ⟨y,hy⟩ := (he _).1 hx'
    refine ⟨⟨y, continuous_of_inflation_continuous A N horbit (by simpa only [hy] using x.prop)⟩, ?_⟩
    exact Subtype.ext hy
  · rintro ⟨y,rfl⟩
    exact Subtype.ext ((he _).2 ⟨y.val,rfl⟩)

end TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology
