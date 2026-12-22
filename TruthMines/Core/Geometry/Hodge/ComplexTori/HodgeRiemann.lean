module

public import TruthMines.Core.Geometry.Hodge.ComplexTori.PrimitiveDecomposition
public import TruthMines.Core.Geometry.Hodge.ComplexTori.TopIntegration
public import Mathlib.LinearAlgebra.Alternating.DomCoprod

/-!
# Hodge–Riemann pairing for flat compact complex tori

The pairing integrates the actual wedge product of invariant smooth
representatives with the flat Kähler power. The orthogonality clause follows from the
full rotation characters. Primitive positivity is the remaining part of
Arapura, Theorem 13.1.3.
-/

@[expose] public section

namespace TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

open TruthMines.Core.Geometry.Hodge.TorusHodge
open TorusLefschetz TorusLefschetzFrame TorusIntegration
open TorusLefschetzCoefficients TorusLefschetzWedge
open TruthMines.Core.Geometry.Hodge.TorusHodge.Spectral
open Module Set Function

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E]

/-- The algebraic shuffle product of two continuous alternating covectors. -/
def wedgeAlt {k l : ℕ} (a : Alt k E) (b : Alt l E) :
    E [⋀^Fin (k+l)]→ₗ[ℝ] ℂ :=
  (LinearMap.mul' ℝ ℂ).compAlternatingMap
    ((a.toAlternatingMap.domCoprod b.toAlternatingMap).domDomCongr finSumFinEquiv)

/-- The ordinary exterior product of covectors, using the Mathlib shuffle product. -/
def wedgeCovector {k l : ℕ} (a : Alt k E) (b : Alt l E) : Alt (k+l) E :=
  { (wedgeAlt a b) with
    cont := by
      classical
      change Continuous (fun v => wedgeAlt a b v)
      simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
        AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum]
      apply continuous_finset_sum
      intro q _
      induction q using Quotient.inductionOn' with
      | _ σ =>
        simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
          MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
          LinearMap.mul'_apply, Function.comp_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
        refine Continuous.const_smul ?_ _
        apply Continuous.mul
        · exact a.cont.comp (continuous_pi fun _ => continuous_apply _)
        · exact b.cont.comp (continuous_pi fun _ => continuous_apply _) }

variable [FiniteDimensional ℝ E]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (v : Basis (Fin (n*2)) ℤ L)

/-- The actual invariant top form representing a ∧ b ∧ ω^(n-k). -/
def pairingTopForm (k : ℕ) (hk : k ≤ n) (a b : TorusDeRhamCohomology L k) :
    TorusSmoothForm L (n*2) :=
  let a₀ := (torusDeRhamEquiv L k).symm a
  let b₀ := (torusDeRhamEquiv L k).symm b
  let c := wedgeCovector a₀ (iterCov B k (n-k) b₀)
  TorusSmoothForm.constant L (n*2) (cast (congrArg (fun j => Alt j E)
    (by omega : k+(k+2*(n-k))=n*2)) c)

/-- The signed oriented integral defining the Hodge–Riemann pairing. -/
def torusHodgePairing (k : ℕ) (hk : k ≤ n) (a b : TorusDeRhamCohomology L k) : ℂ :=
  (-1 : ℂ)^(k*(k-1)/2) * topIntegral L B v (pairingTopForm B L k hk a b)

/-- The Weil-corrected square of a pure class of type (p,k-p). -/
def torusHodgeSquare (k : ℕ) (hk : k ≤ n) (p : Fin (k+1))
    (a : TorusDeRhamCohomology L k) : ℂ :=
  Complex.I ^ (2 * (p.val : ℤ) - (k : ℤ)) * torusHodgePairing B L v k hk a (torusConjCohom L a)

/-- Geometric Hodge–Riemann orthogonality and primitive positivity.
The orthogonality clause is proved below; the conjunction is still the draft target. -/
def TorusHodgeRiemannStatement : Prop :=
  (∀ (k : ℕ) (hk : k ≤ n) (p r : Fin (k+1)) (a b : TorusDeRhamCohomology L k),
    a ∈ torusPureClasses L p.val → b ∈ torusPureClasses L r.val → p.val+r.val ≠ k →
      torusHodgePairing B L v k hk a b = 0) ∧
  (∀ (k : ℕ) (hk : k ≤ n) (p : Fin (k+1)) (a : TorusDeRhamCohomology L k),
    a ∈ torusPureClasses L p.val → a ∈ torusPrimitiveSubmodule L B k → a ≠ 0 →
      (torusHodgeSquare B L v k hk p a).im = 0 ∧ 0 < (torusHodgeSquare B L v k hk p a).re)

private theorem wedge_rotation {k l : ℕ} (a : Alt k E) (b : Alt l E) (t : ℝ) (A B : ℂ)
    (ha : ∀ w, a (rotateSlots w t)=A*a w) (hb : ∀ w, b (rotateSlots w t)=B*b w)
    (v : Fin (k+l) → E) :
    wedgeCovector a b (rotateSlots v t) = (A*B) * wedgeCovector a b v := by
  classical
  change wedgeAlt a b (rotateSlots v t) = (A*B) * wedgeAlt a b v
  simp only [wedgeAlt, LinearMap.compAlternatingMap_apply, AlternatingMap.domDomCongr_apply,
    AlternatingMap.domCoprod_apply, MultilinearMap.sum_apply, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  induction q using Quotient.inductionOn' with
  | _ σ =>
    simp only [AlternatingMap.domCoprod.summand_mk'', MultilinearMap.smul_apply,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, map_zsmul_unit,
      LinearMap.mul'_apply, Function.comp_apply, ContinuousAlternatingMap.coe_toAlternatingMap]
    change Equiv.Perm.sign σ •
        (a (rotateSlots (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) t) *
         b (rotateSlots (fun i => v (finSumFinEquiv (σ (Sum.inr i)))) t)) =
       (A*B) * (Equiv.Perm.sign σ •
        (a (fun i => v (finSumFinEquiv (σ (Sum.inl i)))) *
         b (fun i => v (finSumFinEquiv (σ (Sum.inr i))))))
    rw [ha, hb]
    simp only [Units.smul_def, zsmul_eq_mul]
    ring

private theorem omega_rotate (t : ℝ) (v : Fin 2 → E) :
    flatOmega B (rotateSlots v t) = flatOmega B v := by
  have h := (hodgeWeight_iff_rotationCharacter (flatOmega B) 1).1 (flatOmega_type11 B) v t
  have hv : weight 2 1 = 0 := by norm_num [weight]
  simpa only [hv, smul_zero, Complex.exp_zero, one_mul] using h

private theorem iterCov_rotation {k : ℕ} (r : ℕ) (a : Alt k E) (t : ℝ) (A : ℂ)
    (ha : ∀ w, a (rotateSlots w t)=A*a w) (v : Fin (k+2*r) → E) :
    iterCov B k r a (rotateSlots v t) = A * iterCov B k r a v := by
  induction r with
  | zero => exact ha v
  | succ r ih =>
    change wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r)
        (iterCov B k r a) (rotateSlots v t) =
      A * wedgePairsCovector (leftCoordinate B) (rightCoordinate B) (k+2*r)
        (iterCov B k r a) v
    simp only [flatWedgeCovector_shuffle, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hΩ : ![rotateSlots v t i.castSucc, rotateSlots v t j.succ] =
        rotateSlots ![v i.castSucc, v j.succ] t := by
      funext h
      fin_cases h <;> rfl
    have hv :
        j.removeNth (i.castSucc.removeNth (rotateSlots v t)) =
          rotateSlots (j.removeNth (i.castSucc.removeNth v)) t := rfl
    rw [hΩ, omega_rotate, hv, ih]
    simp only [zsmul_eq_mul]
    ring

private theorem realFrame_apply (i : Fin n) (j : Bool) :
    realFrame B (pairIndex n (i,j)) = Complex.basisOneI (boolToFin j) • B i := by
  have h : finProdFinEquiv.symm (pairIndex n (i,j)) = (i,boolToFin j) :=
    finProdFinEquiv.symm_apply_apply (i,boolToFin j)
  rw [realFrame, Basis.reindex_apply, h, Basis.smulTower'_apply]

private theorem J_frame_left (i : Fin n) :
    Slots.J E (realFrame B (pairIndex n (i,false))) = realFrame B (pairIndex n (i,true)) := by
  rw [Slots.J_apply, realFrame_apply B i false, realFrame_apply B i true]
  simp

private theorem J_frame_right (i : Fin n) :
    Slots.J E (realFrame B (pairIndex n (i,true))) = (-1 : ℝ) • realFrame B (pairIndex n (i,false)) := by
  rw [Slots.J_apply, realFrame_apply B i false, realFrame_apply B i true]
  simp [smul_smul]

private theorem topValue_injective :
    Injective (fun a : Alt (n*2) E => a (realFrame B)) := by
  intro a b h
  apply coeffLinear_injective (realFrame B)
  funext s
  have hs : s.val = Finset.univ :=
    Finset.eq_univ_of_card s.val (s.property.trans (Fintype.card_fin _).symm)
  have he : (s.val.orderEmbOfFin s.property : Fin (n*2) → Fin (n*2)) = id :=
    (Finset.orderEmbOfFin_unique _ (fun i => hs ▸ Finset.mem_univ i) strictMono_id).symm
  simpa only [coeffLinear_apply,tuple,he,Function.comp_id] using h

include B in
private theorem topWeight_zero (a : Alt (n*2) E) : K a = 0 := by
  classical
  apply topValue_injective B
  change (K a) (realFrame B) = 0
  rw [K_apply]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨⟨i,b⟩,rfl⟩ := (pairIndex n).surjective j
  cases b
  · have hn := (pair_lt i).ne
    rw [J_frame_left]
    apply a.map_eq_zero_of_eq _ _ hn
    rw [Function.update_self, Function.update_of_ne hn.symm]
  · have hn := (pair_lt i).ne.symm
    rw [J_frame_right, a.map_update_smul]
    suffices h : a (Function.update (realFrame B) (pairIndex n (i,true))
        (realFrame B (pairIndex n (i,false)))) = 0 by rw [h, smul_zero]
    apply a.map_eq_zero_of_eq _ _ hn
    rw [Function.update_self, Function.update_of_ne hn.symm]

private theorem cast_rotate {d e : ℕ} (h : d=e) (a : Alt d E)
    (C : ℝ → ℂ) (ha : ∀ u t, a (rotateSlots u t) = C t * a u) :
    ∀ v t, (cast (congrArg (fun j => Alt j E) h) a) (rotateSlots v t) =
      C t * (cast (congrArg (fun j => Alt j E) h) a) v := by
  subst e
  exact ha

/-- The signed geometric bilinear pairing vanishes on noncomplementary Hodge types. -/
theorem torusHodgePairing_orthogonal (k : ℕ) (hk : k ≤ n) (p r : Fin (k+1))
    (a b : TorusDeRhamCohomology L k) (ha : a ∈ torusPureClasses L p.val)
    (hb : b ∈ torusPureClasses L r.val) (hpr : p.val+r.val ≠ k) :
    torusHodgePairing B L v k hk a b = 0 := by
  let a₀ := (torusDeRhamEquiv L k).symm a
  let b₀ := (torusDeRhamEquiv L k).symm b
  let m := p.val+r.val+(n-k)
  let d := wedgeCovector a₀ (iterCov B k (n-k) b₀)
  have ht : k+(k+2*(n-k))=n*2 := by omega
  let dt := cast (congrArg (fun j => Alt j E) ht) d
  have hA := (hodgeWeight_iff_rotationCharacter a₀ p.val).1 ((torusDeRham_type_iff_constant L p a).1 ha)
  have hB := (hodgeWeight_iff_rotationCharacter b₀ r.val).1 ((torusDeRham_type_iff_constant L r b).1 hb)
  have hw : weight (n*2) m = weight k p.val + weight k r.val := by
    simp only [m, weight, Nat.cast_add, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hdt := cast_rotate ht d (fun t => Complex.exp (t • weight (n*2) m)) (by
    intro x t
    rw [hw, smul_add, Complex.exp_add]
    exact wedge_rotation a₀ _ t _ _ (fun u => hA u t)
      (fun u => iterCov_rotation B (n-k) b₀ t _ (fun w => hB w t) u) x)
  have hK := (hodgeWeight_iff_rotationCharacter dt m).2 hdt
  rw [topWeight_zero B] at hK
  have hwne : weight (n*2) m ≠ 0 := by
    intro hh
    have hzero := (mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero
    have hcast : ((n*2 : ℕ) : ℂ) = 2*(n : ℂ) := by push_cast; ring
    rw [hcast] at hzero
    have hm : m = n := Nat.cast_injective
      (mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (sub_eq_zero.mp hzero))
    dsimp [m] at hm
    omega
  have hz : dt = 0 := (smul_eq_zero.mp hK.symm).resolve_left hwne
  have he : pairingTopForm B L k hk a b = TorusSmoothForm.constant L _ dt := rfl
  rw [torusHodgePairing, he, hz, map_zero, topIntegral,
    TorusDolbeaultFourier.formCoeff_zero]
  simp

end

end TruthMines.Core.Geometry.Hodge.TorusHodgeRiemann

end
