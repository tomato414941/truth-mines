module

public import TruthMines.EDSUnitRigidity.Rectangle
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Add the representative kernel labels modulo the minimum nonconstant rank. -/

@[expose] public section

namespace TruthMines.EDSUnitRigidity

open TruthMines.EDSFixedAlphabet
open scoped BigOperators

universe u

variable {Q : Type u} [Fintype Q] [DecidableEq Q]

abbrev AtRank (M : Submonoid (Function.End Q)) (r : ℕ) :=
  {f : M // mapRank f.val = r}

noncomputable instance minRankFintype (M : Submonoid (Function.End Q)) (r : ℕ) :
    Fintype (AtRank M r) := by
  haveI : Finite (AtRank M r) := Finite.of_injective (β := Q → Q)
    (fun f : AtRank M r => (f.val.val : Q → Q))
    (fun _ _ h => Subtype.ext (Subtype.ext h))
  exact Fintype.ofFinite _

noncomputable def signature {M : Submonoid (Function.End Q)} {r : ℕ}
    (f : AtRank M r) : Finset (AtRank M r) := by
  classical
  exact Finset.univ.filter fun p => mapRank (p.val.val*f.val.val) = r

theorem mem_signature {M : Submonoid (Function.End Q)} {r : ℕ}
    {f p : AtRank M r} : p ∈ signature f ↔ mapRank (p.val.val*f.val.val) = r := by
  classical
  simp [signature]

theorem signature_nonempty {M : Submonoid (Function.End Q)} {r : ℕ}
    {G : Subgroup (Equiv.Perm Q)} (hM : Inside G M)
    (hG : Primitive G) (hr : MinNonconstantRank M r) (f : AtRank M r) :
    (signature f).Nonempty := by
  have hf : 2 ≤ mapRank f.val.val := by rw [f.property]; exact hr.1
  obtain ⟨x,y,hxy⟩ := (rank_ge_two_iff f.val.val).mp hf
  obtain ⟨g,hg⟩ := separate_in_primitive_orbit hG f.val.val ⟨x,y,hxy⟩ hxy
  let u : M := ⟨(g.val : Q → Q),hM ⟨g,rfl⟩⟩
  let p : M := f.val*u
  have hp : 2 ≤ mapRank p.val :=
    (rank_ge_two_iff p.val).mpr ⟨_,_,hg⟩
  have hpr : mapRank p.val = r := le_antisymm
    ((rank_mul_le_left f.val.val u.val).trans_eq f.property) (hr.2.2 p hp)
  have hpf : 2 ≤ mapRank (p*f.val).val :=
    (rank_ge_two_iff (p*f.val).val).mpr ⟨x,y,hg⟩
  refine ⟨⟨p,hpr⟩,mem_signature.mpr ?_⟩
  exact le_antisymm ((rank_mul_le_right p.val f.val.val).trans_eq f.property)
    (hr.2.2 (p*f.val) hpf)

theorem signature_eq_of_overlap {M : Submonoid (Function.End Q)} {r : ℕ}
    {G : Subgroup (Equiv.Perm Q)} (hEDS : IsEDS M)
    (hM : Inside G M) (hG : Primitive G) (hr : MinNonconstantRank M r)
    {f g p : AtRank M r} (hf : p ∈ signature f) (hg : p ∈ signature g) :
    signature f = signature g := by
  ext q
  simp only [mem_signature]
  constructor
  · intro h
    exact rectangular_transversals hEDS hM hG hr f.property g.property q.property
      p.property h (mem_signature.mp hf) (mem_signature.mp hg)
  · intro h
    exact rectangular_transversals hEDS hM hG hr g.property f.property q.property
      p.property h (mem_signature.mp hg) (mem_signature.mp hf)

private noncomputable def allSignatures (M : Submonoid (Function.End Q)) (r : ℕ) :
    Finset (Finset (AtRank M r)) := by
  classical
  exact Finset.univ.image signature

private noncomputable def pickKernel {M : Submonoid (Function.End Q)} {r : ℕ}
    (f₀ : AtRank M r) (U : Finset (AtRank M r)) : AtRank M r := by
  classical
  exact if h : U.Nonempty then h.choose else f₀

private theorem pick_mem {M : Submonoid (Function.End Q)} {r : ℕ}
    (f₀ : AtRank M r) (U : Finset (AtRank M r)) (h : U.Nonempty) :
    pickKernel f₀ U ∈ U := by
  classical
  simpa only [pickKernel,dite_eq_left h] using h.choose_spec

private noncomputable def readLabel {M : Submonoid (Function.End Q)} {r : ℕ}
    (f : AtRank M r) (x : Q) : Fin r := by
  let e : ↥(im f.val.val) ≃ Fin r :=
    Fintype.equivFinOfCardEq ((Fintype.card_coe (im f.val.val)).trans f.property)
  exact e ⟨f.val.val x,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩⟩

private theorem label_eq_iff {M : Submonoid (Function.End Q)} {r : ℕ}
    (f : AtRank M r) (x y : Q) : readLabel f x = readLabel f y ↔ f.val.val x = f.val.val y := by
  unfold readLabel
  simp only [Equiv.apply_eq_iff_eq,Subtype.mk.injEq]

private theorem collapse_off_signature {M : Submonoid (Function.End Q)} {r : ℕ}
    (hr : MinNonconstantRank M r) {f p : AtRank M r}
    (h : p ∉ signature f) {x y : Q} (hx : x ∈ im f.val.val) (hy : y ∈ im f.val.val) :
    p.val.val x = p.val.val y := by
  by_contra hn
  obtain ⟨x₀,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀,_,rfl⟩ := Finset.mem_image.mp hy
  have ha : 2 ≤ mapRank (p.val*f.val).val := (rank_ge_two_iff _).mpr ⟨x₀,y₀,hn⟩
  exact h (mem_signature.mpr (le_antisymm
    ((rank_mul_le_right p.val.val f.val.val).trans_eq f.property) (hr.2.2 _ ha)))

private theorem colour_min_graph {M : Submonoid (Function.End Q)} {r : ℕ}
    {G : Subgroup (Equiv.Perm Q)} (hEDS : IsEDS M)
    (hM : Inside G M) (hG : Primitive G) (hr : MinNonconstantRank M r) :
    ∃ f : Q → Fin r, ∀ x y, (minImageGraph M r).Adj x y → f x ≠ f y := by
  classical
  let f₀ : AtRank M r := ⟨hr.2.1.choose,hr.2.1.choose_spec⟩
  let U := allSignatures M r
  let label (S : Finset (AtRank M r)) (x : Q) : ℕ :=
    (readLabel (pickKernel f₀ S) x).val
  let f (x : Q) : Fin r :=
    ⟨(∑ S ∈ U, label S x) % r,Nat.mod_lt _ (by have := hr.1; omega)⟩
  refine ⟨f,?_⟩
  rintro x y ⟨hne,w,hw,hx,hy⟩ hf
  let z : AtRank M r := ⟨w,hw⟩
  let B := signature z
  have hBU : B ∈ U := Finset.mem_image.mpr ⟨z,Finset.mem_univ _,rfl⟩
  have hB : (pickKernel f₀ B) ∈ B := pick_mem f₀ B (signature_nonempty hM hG hr z)
  have other : ∀ S ∈ U.erase B, label S x = label S y := by
    intro S hS
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hS).2
    have hpt : pickKernel f₀ S ∈ signature t := by
      rw [ht]
      exact pick_mem f₀ S (ht ▸ signature_nonempty hM hG hr t)
    have hpz : pickKernel f₀ S ∉ signature z := by
      intro hpz
      exact (Finset.mem_erase.mp hS).1 (ht.symm.trans
        (signature_eq_of_overlap hEDS hM hG hr hpt hpz))
    have hxy : (pickKernel f₀ S).val.val x = (pickKernel f₀ S).val.val y :=
      collapse_off_signature hr hpz
        (by obtain ⟨p,hp⟩ := hx; exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩)
        (by obtain ⟨p,hp⟩ := hy; exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩)
    exact congrArg Fin.val ((label_eq_iff _ _ _).mpr hxy)
  have hsame : (∑ S ∈ U.erase B, label S x) = ∑ S ∈ U.erase B, label S y :=
    Finset.sum_congr rfl other
  have hx' : x ∈ im z.val.val := by
    obtain ⟨p,hp⟩ := hx
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩
  have hy' : y ∈ im z.val.val := by
    obtain ⟨p,hp⟩ := hy
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩
  have hinj : Set.InjOn (pickKernel f₀ B).val.val (im z.val.val : Set Q) :=
    (rank_eq_right_iff_injOn _ _).mp ((mem_signature.mp hB).trans z.property.symm)
  have hEq : (∑ S ∈ U, label S x) ≡ (∑ S ∈ U, label S y) [MOD r] :=
    congrArg Fin.val hf
  rw [← Finset.sum_erase_add _ _ hBU,← Finset.sum_erase_add _ _ hBU,hsame] at hEq
  have hResidue : label B x ≡ label B y [MOD r] :=
    (Nat.ModEq.refl _).add_left_cancel hEq
  have hLabel : readLabel (pickKernel f₀ B) x = readLabel (pickKernel f₀ B) y :=
    Fin.ext (hResidue.eq_of_lt_of_lt (readLabel (pickKernel f₀ B) x).isLt
      (readLabel (pickKernel f₀ B) y).isLt)
  exact hne (hinj hx' hy' ((label_eq_iff _ _ _).mp hLabel))

theorem primitive_eds_minimum_rank_graph : PrimitiveEDSMinimumRankGraph.{u} := by
  classical
  intro Q _ _ M G r hEDS hM hG hr
  let Γ := minImageGraph M r
  refine ⟨?_,?_,colour_min_graph hEDS hM hG hr⟩
  · rintro g x y ⟨hne,f,hf,⟨p,hp⟩,⟨q,hq⟩⟩
    let a : M := ⟨(g.val : Q → Q),hM ⟨g,rfl⟩⟩
    have ha : mapRank (a*f).val = mapRank f.val :=
      (rank_eq_right_iff_injOn _ _).mpr g.val.injective.injOn
    exact ⟨fun h => hne (g.val.injective h),a*f,ha.trans hf,
      ⟨p,congrArg g.val hp⟩,⟨q,congrArg g.val hq⟩⟩
  · obtain ⟨f,hf⟩ := hr.2.1
    refine ⟨im f.val,hf,?_⟩
    intro x hx y hy hne
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hx
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hy
    exact ⟨hne,f,hf,⟨p,hp⟩,⟨q,hq⟩⟩

end TruthMines.EDSUnitRigidity
