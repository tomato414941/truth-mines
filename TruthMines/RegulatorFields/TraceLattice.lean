module

public import TruthMines.RegulatorFields.Differential
public import TruthMines.RegulatorFields.Reduction

/-!
# Integrating the determinant characters

Every integral relation among the rational trace vectors lifts to an
exact multiplicative relation among the normalized determinants.
The specialization rules out a nontrivial constant, including roots
of unity. Thus the group of monomials is parametrized by the actual
integral lattice, without saturation.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Pencil

open Core.NumberTheory.Transcendence.FieldDerivation

variable {k K A G : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  {I U : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G]
  (S : Pencil k K A G I U) (r : Reduction k K)

def lattice := Submodule.span ℤ (Set.range S.weight)

lemma weight_mem (a : A) : S.weight a ∈ S.lattice :=
  Submodule.subset_span (Set.mem_range_self a)

/-- The normalized monomial of weight v has the prescribed logarithmic
derivative for every derivation and every lift of its trace functional. -/
def Lift (v : G → ℚ) (x : K) : Prop :=
  r.Based x ∧ ∀ (D : Derivation k K K) (t : (G → ℚ) →ₗ[ℚ] K),
    (∀ a, D (S.R a).det = (S.R a).det * t (S.weight a)) → D x = x * t v

lemma lift_one : S.Lift r 0 1 :=
  ⟨r.one, fun D t _ => by rw [map_zero, mul_zero, D.map_one_eq_zero]⟩

lemma lift_det (a : A) (h : r.Based (S.R a).det) : S.Lift r (S.weight a) (S.R a).det :=
  ⟨h, fun _ _ ht => ht a⟩

variable {S r} {v w : G → ℚ} {x y : K}

lemma Lift.mul (hx : S.Lift r v x) (hy : S.Lift r w y) : S.Lift r (v+w) (x*y) := by
  refine ⟨hx.1.mul hy.1, fun D t h => ?_⟩
  rw [D.leibniz, hx.2 D t h, hy.2 D t h, smul_eq_mul, smul_eq_mul, map_add]
  ring

lemma Lift.inv (hx : S.Lift r v x) : S.Lift r (-v) x⁻¹ := by
  refine ⟨hx.1.inv, fun D t h => ?_⟩
  rw [D.leibniz_inv, hx.2 D t h, smul_eq_mul, map_neg, sq, neg_mul, mul_assoc,
    inv_mul_cancel_left₀ hx.1.ne_zero, mul_neg]

lemma Lift.eq_one [Finite A] (hx : S.Lift r 0 x) : x = 1 := by
  refine hx.1.eq_one (isAlgebraic_iff_deriv_zero.mpr fun D => ?_)
  obtain ⟨t,ht⟩ := S.det_derivatives D
  rw [hx.2 D t ht, map_zero, mul_zero]

lemma Lift.unique [Finite A] (hx : S.Lift r v x) (hy : S.Lift r v y) : x = y := by
  have he := hx.mul hy.inv
  rw [add_neg_cancel] at he
  exact (div_eq_one_iff_eq hy.1.ne_zero).mp (by rw [div_eq_mul_inv]; exact he.eq_one)

variable (S r) (hr : ∀ a, r.Based (S.R a).det)

include hr in
lemma exists_lift (v : G → ℚ) (hv : v ∈ S.lattice) : ∃ x, S.Lift r v x := by
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨a,rfl⟩ := hv
    exact ⟨_, S.lift_det r a (hr a)⟩
  | zero => exact ⟨1,S.lift_one r⟩
  | add v w _ _ hv hw =>
    obtain ⟨x,hx⟩ := hv
    obtain ⟨y,hy⟩ := hw
    exact ⟨_,hx.mul hy⟩
  | smul n v _ hv =>
    obtain ⟨x,hx⟩ := hv
    induction n using Int.induction_on with
    | zero => rw [zero_smul]; exact ⟨1,S.lift_one r⟩
    | succ n ih =>
      obtain ⟨y,hy⟩ := ih
      rw [add_smul, one_smul]
      exact ⟨_,hy.mul hx⟩
    | pred n ih =>
      obtain ⟨y,hy⟩ := ih
      rw [sub_smul, one_smul, sub_eq_add_neg]
      exact ⟨_,hy.mul hx.inv⟩

include hr in
theorem integrate [Finite A] :
    ∃ η : (G → ℚ) → K, (∀ a, η (S.weight a) = (S.R a).det) ∧
      ∀ v ∈ S.lattice, S.Lift r v (η v) := by
  classical
  let η (v : G → ℚ) := if h : v ∈ S.lattice then (S.exists_lift r hr v h).choose else 1
  have he (v) (hv : v ∈ S.lattice) : S.Lift r v (η v) := by
    rw [show η v = _ from dite_eq_left hv]
    exact (S.exists_lift r hr v hv).choose_spec
  exact ⟨η, fun a => (he _ (S.weight_mem a)).unique (S.lift_det r a (hr a)), he⟩

end TruthMines.RegulatorFields.Pencil
