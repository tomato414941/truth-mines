module

public import TruthMines.RegulatorFields.SimultaneousAction
public import TruthMines.RegulatorFields.Differentiation

/-!
# Matrix pencils and their rational trace vectors

Consider a finite family of invertible linear matrix pencils in the
same scalars and auxiliary columns on which the rational row actions
can be read from scalar entries. One functional specializes every pencil
to the identity and kills the auxiliary columns. It allows us to recover
the trace vectors and split off the auxiliary variables simultaneously.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields

open Matrix

structure Pencil (k K A G : Type) [Field k] [Field K] [CharZero K] [Algebra k K]
    (I U : A → Type) [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G] where
  T : ∀ a, G → Matrix (I a) (I a) ℚ
  c : G → K
  f : G → K →ₗ[ℚ] K
  b : ∀ a, U a → I a → K
  ν : K →ₗ[ℚ] ℚ
  det_ne : ∀ a, (assemble (T a) c).det ≠ 0
  col_compat : ∀ a j, compatible (T a) f ((assemble (T a) c).col j)
  aux_compat : ∀ a u, compatible (T a) f (b a u)
  center : ∀ a, (assemble (T a) c).map ν = 1
  vanish : ∀ a u i, ν (b a u i) = 0
  extend : ∀ w : K →ₗ[ℚ] K, ∃ D : Derivation k K K,
    (∀ a, (assemble (T a) c).map D = (assemble (T a) c).map w) ∧
    ∀ a u, D ∘ b a u = w ∘ b a u

variable {k K A G : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  {I U : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G]

def rational (D : Derivation k K K) : K →ₗ[ℚ] K where
  toFun := D
  map_add' := map_add D
  map_smul' := map_rat_smul D

namespace Pencil

variable (S : Pencil k K A G I U)

/-- Rational trace vector. -/
def weight (a : A) (g : G) : ℚ := (S.T a g).trace

def R (a : A) := assemble (S.T a) S.c

def encode : (G → ℚ) →ₗ[ℚ] K :=
  ∑ g, (LinearMap.proj g).smulRight (S.c g)

def decode : K →ₗ[ℚ] (G → ℚ) :=
  LinearMap.pi fun g => S.ν.comp (S.f g)

lemma encode_weight (a : A) : S.encode (S.weight a) = (S.R a).trace := by
  simp only [encode, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    Rat.smul_def, weight, R, assemble, trace_sum, trace_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  simp only [trace, diag_apply, RingHom.mapMatrix_apply, Matrix.map_apply, eq_ratCast,
    Rat.cast_sum, smul_eq_mul, mul_comm]

lemma decode_trace (a : A) : S.decode (S.R a).trace = S.weight a := by
  funext g
  have he (i j : I a) : S.ν (S.f g (S.R a i j)) = S.T a g i j := by
    have hc := congrFun (S.col_compat a j g) i
    change ((algebraMap ℚ K).mapMatrix (S.T a g) *ᵥ (S.R a).col j) i = S.f g (S.R a i j) at hc
    rw [← hc, rational_mulVec, map_sum]
    simp only [map_rat_smul, smul_eq_mul]
    change (S.T a g * (S.R a).map S.ν) i j = _
    rw [show (S.R a).map S.ν = 1 from S.center a, Matrix.mul_one]
  change S.ν (S.f g (∑ i, S.R a i i)) = ∑ i, S.T a g i i
  simp only [map_sum, he]

def project : K →ₗ[ℚ] K :=
  combination S.c S.f ((Algebra.linearMap ℚ K).comp S.ν)

lemma project_R (a : A) : (S.R a).map S.project = S.R a := by
  refine Matrix.ext fun i j => ?_
  let w := (Algebra.linearMap ℚ K).comp S.ν
  have hc := congrFun (combination_apply (S.col_compat a j) S.c w) i
  have he : (S.R a).map w = 1 := by
    change (algebraMap ℚ K).mapMatrix ((S.R a).map S.ν) = _
    rw [show (S.R a).map S.ν = 1 from S.center a, map_one]
  change (S.R a * (S.R a).map w) i j = S.project (S.R a i j) at hc
  rw [he, Matrix.mul_one] at hc
  exact hc.symm

lemma project_b (a : A) (u : U a) (i : I a) : S.project (S.b a u i) = 0 := by
  let w := (Algebra.linearMap ℚ K).comp S.ν
  have hc := congrFun (combination_apply (S.aux_compat a u) S.c w) i
  have he : w ∘ S.b a u = 0 := by
    funext j
    simp [w, S.vanish]
  rw [he, mulVec_zero] at hc
  exact hc.symm

end Pencil
end TruthMines.RegulatorFields
