-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.QuarticApproximateFunctional4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticTraceFactorization4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticAFEPointwise4

/-! # The exact completed arithmetic lattice, including the reducible boundary -/

@[expose] public noncomputable section
set_option autoImplicit false

open Polynomial NumberField Set
open scoped Classical BigOperators
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Results.HigherRankBeyondEndoscopy

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem aeval_steinberg_dilate4 (r : ℝ) (b : Fin 3→ℝ) (c : ℝ) (z : ℂ) :
    aeval ((r:ℂ)*z) (steinbergCharPoly 4 (scaledQuarticCoefficients4 r b) (r^4*c))=
      (r:ℂ)^4*aeval z (steinbergCharPoly 4 b c) := by
  rw [steinbergCharPoly4_eq,steinbergCharPoly4_eq]
  simp [scaledQuarticCoefficients4]
  push_cast
  ring

theorem quarticRealSignature_dilate4 (r : ℝ) (hr : 0<r) (b : Fin 3→ℝ) (c : ℝ) :
    quarticRealSignatureR2 (scaledQuarticCoefficients4 r b) (r^4*c)=quarticRealSignatureR2 b c := by
  have hD : quarticDiscPoly (scaledQuarticCoefficients4 r b) (r^4*c)≠0 ↔ quarticDiscPoly b c≠0 := by
    rw [quarticDiscPoly_dilate4]
    simp [hr.ne']
  have hs : IsSplitQuarticPoint (scaledQuarticCoefficients4 r b) (r^4*c) ↔ IsSplitQuarticPoint b c := by
    unfold IsSplitQuarticPoint
    rw [hD]
    constructor
    · rintro ⟨hD,h⟩
      refine ⟨hD,fun z hz=>?_⟩
      have he := aeval_steinberg_dilate4 r b c z
      rw [hz,mul_zero] at he
      have hi := h ((r:ℂ)*z) he
      simp [Complex.mul_im] at hi
      exact (mul_eq_zero.mp hi).resolve_left hr.ne'
    · rintro ⟨hD,h⟩
      refine ⟨hD,fun z hz=>?_⟩
      let w := z/(r:ℂ)
      have hz' : (r:ℂ)*w=z := by dsimp [w]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
      have he := aeval_steinberg_dilate4 r b c w
      rw [hz',hz,eq_comm,mul_eq_zero] at he
      have hw := he.resolve_left (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne'))
      have hi := h w hw
      rw [←hz',Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,hi,mul_zero,zero_mul,add_zero]
  have hm : IsMixedQuarticPoint (scaledQuarticCoefficients4 r b) (r^4*c) ↔ IsMixedQuarticPoint b c := by
    unfold IsMixedQuarticPoint
    rw [quarticDiscPoly_dilate4,mul_neg_iff_of_pos_left (pow_pos hr _)]
  unfold quarticRealSignatureR2
  rw [ite_congr hs (fun _=>rfl) (fun _=>by rw [ite_congr hm (fun _=>rfl) (fun _=>rfl)])]

theorem quarticRealSignature_rescale4 (p k : ℕ) (hp : p.Prime) (ε : ℤ) (b : Fin 3→ℝ) :
    quarticRealSignatureR2 (rescaleQuarticCoeff4 p k b) (ε:ℝ)=
      quarticRealSignatureR2 b ((ε:ℝ)*(p:ℝ)^k) := by
  rw [rescaleQuarticCoeff4_eq_dilation p k hp,←quarticRootDilation4_det p k hp (ε:ℝ)]
  exact quarticRealSignature_dilate4 _ (by positivity) b _

/-- The actual normalized regular elliptic trace plus the entire
reducible boundary is the completed integer-lattice AFE sum. -/
theorem quarticTrace_completedLattice4 (p k : ℕ) (hp : p.Prime) (f : RealGL4→ℂ)
    (hf : IsAdmissibleArchTest4 f) (α : ℝ) (hα : 0<α) (hα' : α<1) :
    regularEllipticTrace4 p hp k f+boundaryCompletionSum4 f p k α =
      ∑ ε ∈ ({(1:ℤ),(-1:ℤ)}:Finset ℤ), ∑' m : ℕ,∑' a : Fin 3→ℤ,
        ((quarticReducedCoeffZ a (ε*(p:ℤ)^k) (m+1):ℂ)/((m+1:ℕ):ℂ))*
          smoothedAFEKernel4 f p k (m+1) ε α (fun i=>(a i:ℝ)) := by
  obtain ⟨L,hL,htr⟩ := clause4_gl4_complete p hp k
  have htrace := (htr f hf).2.2
  rw [htrace,boundaryCompletionSum4,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ε he
  let c := ε*(p:ℤ)^k
  let S := contributingQuarticLocus c
  let F (ma : ℕ×(Fin 3→ℤ)) :=
    ((quarticReducedCoeffZ ma.2 c (ma.1+1):ℂ)/((ma.1+1:ℕ):ℂ))*
      smoothedAFEKernel4 f p k (ma.1+1) ε α (fun i=>(ma.2 i:ℝ))
  have he₀ : |(ε:ℝ)|=1 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl <;> norm_num
  have hF : Summable F := smoothedAFEKernel_lattice_summable4 f hf p k hp ε he₀ α hα hα'
  let G (a : S) := archNormalizedOrbital4 f (ε:ℝ)
    (rescaleQuarticCoeff4 p k (fun i=>(a.val i:ℝ)))*L ε a.val 1
  have hG (a : S) : HasSum (fun m : ℕ=>F (m,a.val)) (G a) := by
    letI : Fact (Irreducible ((steinbergCharPoly 4 a.val c).map (algebraMap ℤ ℚ))) := ⟨a.property⟩
    letI : NumberField (monogenicRationalAlgebra4 (steinbergCharPoly 4 a.val c)) :=
      monogenicRationalNumberField4 _
    obtain ⟨hd,⟨Λ,hΛ,hcomp,href⟩,hDir⟩ := hL ε he a.val a.property
    have hDir' (s : ℂ) (hs : 1<s.re) : HasSum
        (fun m : ℕ=>(quarticReducedCoeffZ a.val c (m+1):ℂ)/((m+1:ℕ):ℂ)^s) (L ε a.val s) := by
      obtain ⟨h,hEq⟩ := hDir s hs
      rw [hEq]
      exact h.hasSum
    have hAFE := (quarticYun_afe4 a.val c α (L ε a.val) Λ hd hΛ hcomp href hDir').mul_left
      (archNormalizedOrbital4 f (ε:ℝ) (rescaleQuarticCoeff4 p k (fun i=>(a.val i:ℝ))))
    apply hAFE.congr_fun
    intro m
    have hD : |quarticDiscPoly (fun i=>(a.val i:ℝ)) (c:ℝ)|≠0 :=
      abs_ne_zero.mpr (quarticFieldDiscriminant4_ne_zero a.val c)
    have hc : (c:ℝ)=(ε:ℝ)*(p:ℝ)^k := by dsimp [c]; push_cast; rfl
    dsimp [F]
    unfold smoothedAFEKernel4
    rw [←hc,ite_eq_right hD,quarticRealSignature_rescale4 p k hp ε,←hc]
    unfold quarticAFEWeight4
    ring
  have hF₁ : Summable (fun ma : ℕ×S=>F (ma.1,ma.2.val)) :=
    hF.comp_injective (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
  have hF₂ : Summable (fun ma : S×ℕ=>F (ma.2,ma.1.val)) :=
    hF₁.comp_injective (Equiv.prodComm S ℕ).injective
  have hswap : (∑' a : S, G a) = ∑' m : ℕ,∑' a : S,F (m,a.val) := by
    simp_rw [←fun a : S=>(hG a).tsum_eq]
    rw [←hF₂.tsum_prod,←(Equiv.prodComm ℕ S).tsum_eq, hF₁.tsum_prod]
    rfl
  change (∑' a : S,G a)+(∑' m : ℕ,∑' a : {a : Fin 3→ℤ // a∉S},F (m,a.val))=
    ∑' m : ℕ,∑' a : Fin 3→ℤ,F (m,a)
  rw [hswap]
  have hF₃ : Summable (fun ma : ℕ×{a : Fin 3→ℤ // a∉S}=>F (ma.1,ma.2.val)) :=
    hF.comp_injective (Function.Injective.prodMap Function.injective_id Subtype.val_injective)
  rw [←tsum_add hF₁.prod_factor hF₃.prod_factor]
  apply tsum_congr
  intro m
  have hs : Summable (fun a : Fin 3→ℤ=>F (m,a)) :=
    hF.comp_injective (fun _ _ h=>congrArg Prod.snd h)
  exact hs.tsum_subtype_add_tsum_subtype_compl S

end TruthMines.Results.GL4BeyondEndoscopy
