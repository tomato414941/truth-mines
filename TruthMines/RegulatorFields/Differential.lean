module

public import TruthMines.RegulatorFields.Pencil

/-!
# The simultaneous differential of the regulator invariants

The logarithmic derivatives of the determinants are exactly the evaluations of
a single rational-linear functional on the trace vectors. Independently, the
derivatives of all normalized columns can be prescribed by an arbitrary
rational-linear functional on the scalar column entries.
-/

@[expose] public noncomputable section

namespace TruthMines.RegulatorFields.Pencil

open Matrix

variable {k K A G : Type} [Field k] [Field K] [CharZero K] [Algebra k K]
  {I U : A → Type} [∀ a, Fintype (I a)] [∀ a, DecidableEq (I a)] [Fintype G]
  (S : Pencil k K A G I U)

/-- Normalization by the inverse pencils performed by one scalar operation. -/
def Normalizes (χ : K →ₗ[ℚ] K) : Prop :=
  ∀ a u, S.R a *ᵥ (χ ∘ S.b a u) = S.b a u

def auxSpace (a : A) : Submodule ℚ K :=
  Submodule.span ℚ (Set.range fun z : U a × I a => S.b a z.1 z.2)

lemma trace_deriv (D : Derivation k K K) (w : K →ₗ[ℚ] K) (a : A)
    (h : (S.R a).map D = S.R a * (S.R a).map w) :
    D (S.R a).det = (S.R a).det * w (S.encode (S.weight a)) := by
  rw [det_deriv D h, S.encode_weight]
  simp only [trace, diag_apply, Matrix.map_apply, map_sum]

theorem det_derivatives [Finite A] (D : Derivation k K K) :
    ∃ t : (G → ℚ) →ₗ[ℚ] K, ∀ a, D (S.R a).det = (S.R a).det * t (S.weight a) := by
  obtain ⟨w, hw⟩ := solve S.T S.f S.c S.det_ne (rational D)
  refine ⟨w.comp S.encode, fun a => S.trace_deriv D w a (Matrix.ext fun i j => ?_)⟩
  exact (congrFun (hw a _ (S.col_compat a j)) i).symm

theorem exists_normalization [Finite A] : ∃ χ, S.Normalizes χ := by
  obtain ⟨χ,hχ⟩ := solve S.T S.f S.c S.det_ne LinearMap.id
  exact ⟨χ, fun a u => hχ a _ (S.aux_compat a u)⟩

lemma vary (w : K →ₗ[ℚ] K) :
    ∃ D : Derivation k K K, (∀ a, (S.R a).map D = S.R a * (S.R a).map w) ∧
      ∀ a u, D ∘ S.b a u = S.R a *ᵥ (w ∘ S.b a u) := by
  obtain ⟨D,h₁,h₂⟩ := S.extend (combination S.c S.f w)
  refine ⟨D, fun a => ?_, fun a u => (h₂ a u).trans (combination_apply (S.aux_compat a u) _ _).symm⟩
  refine (h₁ a).trans (Matrix.ext fun i j => ?_)
  exact (congrFun (combination_apply (S.col_compat a j) S.c w) i).symm

lemma vary_aux {χ : K →ₗ[ℚ] K} (hχ : S.Normalizes χ) (h : K →ₗ[ℚ] K) :
    ∃ D : Derivation k K K, (∀ a, D (S.R a).det = 0) ∧
      ∀ a, ∀ x ∈ S.auxSpace a, D (χ x) = h x := by
  let w := h - h.comp S.project
  obtain ⟨D,hD,hb⟩ := S.vary w
  have hw (a : A) : (S.R a).map w = 0 := by
    refine Matrix.ext fun i j => ?_
    have he : S.project (S.R a i j) = S.R a i j := congrArg (fun M => M i j) (S.project_R a)
    simp [w, he]
  have hR (a : A) : (S.R a).map D = 0 := by rw [hD, hw, Matrix.mul_zero]
  refine ⟨D, fun a => ?_, fun a x hx => ?_⟩
  · rw [det_deriv D (hD a), hw, trace_zero, mul_zero]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u,i⟩,rfl⟩ := hx
    have hc := deriv_solution D (S.det_ne a) (hχ a u) (hR a) (hb a u)
    exact (congrFun hc i).trans (by simp [w, S.project_b])
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_rat_smul D, map_smul, hx]

/-- Joint surjectivity, with rational linearity in the original coordinates. -/
theorem prescribe {χ : K →ₗ[ℚ] K} (hχ : S.Normalizes χ) (t : (G → ℚ) →ₗ[ℚ] K)
    (h : K →ₗ[ℚ] K) :
    ∃ D : Derivation k K K,
      (∀ a, D (S.R a).det = (S.R a).det * t (S.weight a)) ∧
      ∀ a, ∀ x ∈ S.auxSpace a, D (χ x) = h x := by
  obtain ⟨D,hD,-⟩ := S.vary (t.comp S.decode)
  obtain ⟨E,hE,hx⟩ := S.vary_aux hχ (h - (rational D).comp χ)
  refine ⟨E + D, fun a => ?_, fun a x hax => ?_⟩
  · change E (S.R a).det + D (S.R a).det = _
    rw [hE, zero_add, S.trace_deriv _ _ _ (hD a), LinearMap.comp_apply, S.encode_weight,
      S.decode_trace]
  · change E (χ x) + D (χ x) = _
    rw [hx a _ hax]
    exact sub_add_cancel _ _

end TruthMines.RegulatorFields.Pencil
