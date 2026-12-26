module

public import TruthMines.Results.GenericCayleyOrderTwo.Residue
public import TruthMines.Results.GenericCayleyOrderTwo.CokernelReduction
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-! Both directions of the corrected-fold correspondence at every precision. -/

@[expose] public section
noncomputable section
namespace TruthMines.Results.GenericCayleyOrderTwo
open scoped Classical BigOperators
open AddMonoidAlgebra

theorem exists_split (d : ℕ) (s : Vertex (d+1)) (hs : s≠0) :
    ∃ e : Vertex (d+1) ≃ₗ[ZMod 2] ZMod 2 × Vertex d, e s=(1,0) := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hs
  let e := splitLinear s f hf
  have hdim : Module.finrank (ZMod 2) (LinearMap.ker f)=d := by
    have h := e.finrank_eq
    rw [Module.finrank_prod,Module.finrank_self] at h
    have hg : Module.finrank (ZMod 2) (Vertex (d+1))=d+1 := by simp [Vertex]
    rw [hg] at h
    omega
  let k : LinearMap.ker f ≃ₗ[ZMod 2] Vertex d :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hdim]; simp [Vertex])
  refine ⟨e.trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _) k),?_⟩
  change (LinearEquiv.prodCongr (LinearEquiv.refl _ _) k) (e s) = _
  rw [show e s=(1,0) from splitLinear_apply_head s f hf]
  simp

def augCokernel_congr {R : Type*} [CommRing R] {d : ℕ} (a b : BRing R d)
    (ha : augment a=0) (hb : augment b=0) (h : a=b) : AugCokernel a ha ≃+ AugCokernel b hb := by
  subst b
  exact AddEquiv.refl _

theorem forward_precision (d n : ℕ) (w : Vertex (d+1) → ℕ) (hw : generic w) :
    ∃ q : Vertex d → ℕ, connected q ∧ q 0=0 ∧ ¬generic q ∧
      Nonempty (CriticalCokernel (Residue n) w ≃+
        CriticalCokernel (Residue n) (fun y => 2*q y)) := by
  obtain ⟨e,he⟩ := exists_split d (generatorSum w) hw
  have hs := (generator_sum_split e w).symm.trans he
  have hp : ¬generic (projectedWeights e w) := by
    rw [generic,not_not]
    exact congrArg Prod.snd hs
  let A := ringLaplacian ℤ (projectedWeights e w)
  let H := halfSquare A
  let U := reduceInt (n+1) A
  let V := (binaryCoordinates (Residue n) e (ringLaplacian (Residue n) w)).2
  have hA : augment A=0 := ringLaplacian_aug _
  have hH : augment H=0 := halfSquare_aug A hA
  have hQ : quadratic _ d (reduceInt 1 A) := by
    rw [reduceInt_laplacian]
    exact (quadratic_ringLap_iff d _).mpr hp
  have hV : augment (redPower n V)=1 := by
    dsimp [V]
    have hmap : (binaryCoordinates (ZMod 2) e (redPower n (ringLaplacian (Residue n) w))).2 = redPower n V :=
      congrArg Prod.snd (binaryCoordinates_map (redPowerCoeff n) e (ringLaplacian (Residue n) w))
    change augment (redPower n V)=1
    rw [← hmap,redPower_laplacian,ringLap_second_aug]
    have hfst : (∑ y : Vertex d, (w (e.symm (1,y)) : ZMod 2))=1 := congrArg Prod.fst hs
    rw [hfst]
    decide
  obtain ⟨v,hv⟩ := unit_of_redPower_augment_one n V hV
  have hc : binaryCoordinates (Residue n) e (ringLaplacian (Residue n) w)=(U,(v : BRing (Residue n) d)) := by
    apply Prod.ext
    · rw [ringLap_first]
      exact (reduceInt_laplacian _ _).symm
    · exact hv.symm
  let D := U-reduceInt (n+1) H*(↑v⁻¹ : BRing (Residue n) d)
  have hD : augment D=0 := by
    dsimp [D,U]
    rw [map_sub,map_mul,augment_reduceInt,augment_reduceInt,hA,hH,map_zero]
    simp
  have hDQ : quadratic _ d (redPower n D) := by
    dsimp [D,U]
    rw [map_sub,map_mul,redPower_reduceInt,redPower_reduceInt]
    have hneg : ∀ b : BRing (ZMod 2) d, -b=b := by
      intro b
      apply neg_eq_iff_add_eq_zero.mpr
      rw [← two_mul,two_zero_bring (by decide : (2:ZMod 2)=0),zero_mul]
    rw [sub_eq_add_neg,hneg]
    exact quadratic_add d _ _ hQ (quadratic_mul d _ _ (halfSquare_red_quadratic A hA hQ))
  let q := weightsOfResidue n D
  refine ⟨q,weightsOfResidue_connected _ _,weightsOfResidue_zero _ _,
    weightsOfResidue_nongeneric _ _ hD hDQ,?_⟩
  have hS : 2*U-U*U*(↑v⁻¹ : BRing (Residue n) d) = ringLaplacian (Residue n) (fun y => 2*q y) := by
    have hhalf : U*U=2*reduceInt (n+1) H := by
      change reduceInt (n+1) A * reduceInt (n+1) A = _
      rw [← map_mul,← pow_two,halfSquare_spec A hA,map_mul,map_ofNat]
    rw [ringLaplacian_twice,ringLap_weightsOfResidue _ _ hD,hhalf]
    dsimp [D]
    ring
  let E := pivotAugCokernel e (ringLaplacian (Residue n) w) (ringLaplacian_aug w) U v hc
  refine ⟨(augCokernel_laplacian w).symm.trans (E.trans ?_)⟩
  exact (augCokernel_congr _ _ _ _ hS).trans (augCokernel_laplacian _)

/-- Place one independent edge beside the projected weighted graph. -/
def cartesianWeights (d : ℕ) (p : Vertex d → ℕ) (v : Vertex (d+1)) : ℕ :=
  if (coordinateSplit d v).1=0 then p (coordinateSplit d v).2
  else if (coordinateSplit d v).2=0 then 1 else 0

@[simp] theorem cartesianWeights_zero (d : ℕ) (p : Vertex d → ℕ) (hp : p 0=0) :
    cartesianWeights d p 0=0 := by simp [cartesianWeights,hp]

@[simp] theorem cartesianWeights_zero_apply (d : ℕ) (p : Vertex d → ℕ) (y : Vertex d) :
    cartesianWeights d p ((coordinateSplit d).symm (0,y))=p y := by simp [cartesianWeights]

@[simp] theorem cartesianWeights_one_apply (d : ℕ) (p : Vertex d → ℕ) (y : Vertex d) :
    cartesianWeights d p ((coordinateSplit d).symm (1,y))=(if y=0 then 1 else 0) := by
  simp [cartesianWeights]

theorem cartesianWeights_primitive (d : ℕ) (p : Vertex d → ℕ) : primitive (cartesianWeights d p) := by
  intro m hm
  have h := hm ((coordinateSplit d).symm (1,0))
  rw [cartesianWeights_one_apply,if_pos rfl] at h
  exact Nat.dvd_one.mp h

theorem cartesianWeights_connected (d : ℕ) (p : Vertex d → ℕ) (hp : connected p) :
    connected (cartesianWeights d p) := by
  let e := coordinateSplit d
  let S := Submodule.span (ZMod 2) {v | cartesianWeights d p v ≠ 0}
  have hfirst : e.symm (1,0) ∈ S := by
    apply Submodule.subset_span
    change cartesianWeights d p ((coordinateSplit d).symm (1,0)) ≠ 0
    rw [cartesianWeights_one_apply,if_pos rfl]
    decide
  let f : Vertex d →ₗ[ZMod 2] Vertex (d+1) := e.symm.toLinearMap.comp (LinearMap.inr _ _ _)
  have hsp : Submodule.span (ZMod 2) {v | p v≠0} ≤ Submodule.comap f S := by
    apply Submodule.span_le.mpr
    intro y hy
    apply Submodule.subset_span
    change cartesianWeights d p (e.symm (0,y)) ≠ 0
    rw [show e=coordinateSplit d by rfl,cartesianWeights_zero_apply]
    exact hy
  rw [hp] at hsp
  apply top_unique
  intro v _
  have hy : e.symm (0,(e v).2) ∈ S := hsp (Submodule.mem_top)
  have hx : e.symm ((e v).1,0) ∈ S := by
    have h01 : (e v).1=0 ∨ (e v).1=1 := by
      have h : ∀ x : ZMod 2, x=0 ∨ x=1 := by decide
      exact h _
    rcases h01 with h|h
    · rw [h,show ((0,0) : ZMod 2 × Vertex d)=0 by rfl,map_zero]
      exact S.zero_mem
    · rw [h]; exact hfirst
  have hsum : e.symm ((e v).1,0)+e.symm (0,(e v).2)=v := by
    rw [← map_add]
    simp
  rw [← hsum]
  exact S.add_mem hx hy

theorem cartesian_projected_lap {R : Type*} [CommRing R] (d : ℕ) (p : Vertex d → ℕ) :
    ringLaplacian R (projectedWeights (coordinateSplit d) (cartesianWeights d p)) = ringLaplacian R p := by
  apply ringLaplacian_eq_of_weights
  intro y hy
  rw [projectedWeights,cartesianWeights_zero_apply,cartesianWeights_one_apply,if_neg hy,add_zero]

theorem cartesian_generic (d : ℕ) (p : Vertex d → ℕ) : generic (cartesianWeights d p) := by
  intro h
  have hh := congrArg (coordinateSplit d) h
  rw [map_zero,generator_sum_split] at hh
  have hf := congrArg Prod.fst hh
  simp only [cartesianWeights_one_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.sum_ite_eq'] at hf
  simpa using hf

theorem cartesian_second {R : Type*} [CommRing R] (d : ℕ) (p : Vertex d → ℕ) :
    (binaryCoordinates R (coordinateSplit d) (ringLaplacian R (cartesianWeights d p))).2 = -1 := by
  rw [ringLap_second]
  simp only [cartesianWeights_one_apply,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,AddMonoidAlgebra.one_def,neg_inj]
  ext y
  simp [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,AddMonoidAlgebra.coeff_single,Finsupp.single_apply,eq_comm]

theorem reverse_precision (d k : ℕ) (q : Vertex d → ℕ) (hq : ¬generic q) :
    ∃ w : Vertex (d+1) → ℕ, connected w ∧ primitive w ∧ w 0=0 ∧ generic w ∧
      Nonempty (CriticalCokernel (Residue (k+1)) w ≃+
        CriticalCokernel (Residue (k+1)) (fun y => 2*q y)) := by
  let A := ringLaplacian ℤ q
  have hA : augment A=0 := ringLaplacian_aug _
  have hQ : quadratic _ d (reduceInt 1 A) := by
    rw [reduceInt_laplacian]
    exact (quadratic_ringLap_iff d _).mpr hq
  obtain ⟨P,hP,hPQ,hFP⟩ := FInt_approx d k A hA hQ
  let p := weightsOfResidue k (reduceInt (k+1) P)
  have hp : reduceInt (k+1) (ringLaplacian ℤ p)=reduceInt (k+1) P := by
    rw [reduceInt_laplacian,ringLap_weightsOfResidue]
    rw [augment_reduceInt,hP,map_zero]
  let B := ringLaplacian ℤ p
  have hB : augment B=0 := ringLaplacian_aug _
  have hFB := (FInt_congr (k+1) B P hB hP hp).trans hFP
  let w := cartesianWeights d p
  refine ⟨w,cartesianWeights_connected d p (weightsOfResidue_connected _ _),cartesianWeights_primitive d p,
    cartesianWeights_zero d p (weightsOfResidue_zero _ _),cartesian_generic d p,?_⟩
  let E := coordinateSplit d
  let U := reduceInt (k+2) B
  let v : (BRing (Residue (k+1)) d)ˣ := -1
  have hc : binaryCoordinates (Residue (k+1)) E (ringLaplacian (Residue (k+1)) w)=(U,(v : BRing (Residue (k+1)) d)) := by
    apply Prod.ext
    · rw [ringLap_first,cartesian_projected_lap]
      exact (reduceInt_laplacian _ _).symm
    · exact cartesian_second d p
  have hS : 2*U-U*U*(↑v⁻¹ : BRing (Residue (k+1)) d) = ringLaplacian (Residue (k+1)) (fun y => 2*q y) := by
    have hhalf : U*U=2*reduceInt (k+2) (halfSquare B) := by
      change reduceInt (k+2) B * reduceInt (k+2) B = _
      rw [← map_mul,← pow_two,halfSquare_spec B hB,map_mul,map_ofNat]
    rw [show (↑v⁻¹ : BRing (Residue (k+1)) d)=-1 by simp [v],hhalf]
    calc
      _ = 2*reduceInt (k+2) (FInt B) := by simp [FInt,U]; ring
      _ = 2*reduceInt (k+2) A := two_mul_reduceInt_eq _ _ _ hFB
      _ = _ := by rw [ringLaplacian_twice,reduceInt_laplacian]
  let iso := pivotAugCokernel E (ringLaplacian (Residue (k+1)) w) (ringLaplacian_aug w) U v hc
  refine ⟨(augCokernel_laplacian w).symm.trans (iso.trans ?_)⟩
  exact (augCokernel_congr _ _ _ _ hS).trans (augCokernel_laplacian _)

end TruthMines.Results.GenericCayleyOrderTwo
